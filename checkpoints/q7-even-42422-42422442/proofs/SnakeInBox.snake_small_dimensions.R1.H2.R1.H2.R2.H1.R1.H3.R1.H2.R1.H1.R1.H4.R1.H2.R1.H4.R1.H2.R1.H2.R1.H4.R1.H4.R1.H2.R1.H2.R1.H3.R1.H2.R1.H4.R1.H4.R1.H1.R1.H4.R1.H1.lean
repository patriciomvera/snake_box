import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1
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
private def s41136 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440961) (lf 6124958620587021942796) (lf 57349)) (node (lf 57727112241189) (lf 112155421147203) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 9298077842039919706156) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 1130504670935449612) (lf 7449927751) (lf 7449927751))) (node (node (lf 2751537159) (lf 3449251) (lf 7674584203072756809742) (lf 2751537159)) (node (lf 61026049810471) (lf 7379472335485979164702) (lf 61026049810471) (lf 61026049810471)) (node (lf 61028331806791) (lf 9371954891426951331886) (lf 61028331806791) (lf 61028331806791)) (node (lf 16040911023) (lf 1130504671606538262) (lf 16040911023) (lf 16040911023))) (node (node (lf 14161207443) (lf 918841537642201128) (lf 8560117995003019984918) (lf 14161207443)) (node (lf 105015777091751) (lf 9298122870339612098590) (lf 105015777091751) (lf 105015777091751)) (node (lf 1108007568553951382) (lf 9298113876334496874550) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 135805995245751) (lf 138001863196740) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 1288081174635470862) (lf 98961281540148) (lf 1044936275599605816) (lf 1288081174635470862)) (node (lf 1564735) (lf 8265060171711282511912) (lf 1564735) (lf 1564735)) (node (lf 15101321431) (lf 9298167931624653324364) (lf 15101321431) (lf 15101321431)) (node (lf 3195139) (lf 5239505895649074839560) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1335431) (lf 3293515) (lf 8707601870102859120652) (lf 1335431)) (node (lf 57728185999369) (lf 117660831105102) (lf 57728185999369) (lf 57728185999369)) (node (lf 7047028745) (lf 7379508373079091216430) (lf 7047028745) (lf 7047028745)) (node (lf 15638257833) (lf 140747891376140) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624500363) (lf 3539327) (lf 882783596988366862) (lf 13624500363)) (node (lf 4362461225) (lf 8264925058224903012382) (lf 4362461225) (lf 4362461225)) (node (lf 6510223439) (lf 9371810779537410097204) (lf 6510223439) (lf 6510223439)) (node (lf 130857723298000) (lf 90170355925028) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 1237015) (lf 900814488306286627) (lf 7674593222366639472676) (lf 1237015)) (node (lf 35737953558581) (lf 9371720700947792756776) (lf 35737953558581) (lf 35737953558581)) (node (lf 761931) (lf 9298077853035035983936) (lf 761931) (lf 761931)) (node (lf 974905) (lf 127553751547974) (lf 974905) (lf 974905))) (node (node (lf 1351843) (lf 100060793167926) (lf 1153056756886061112) (lf 1351843)) (node (lf 12819292319) (lf 9372080988917983051816) (lf 12819292319) (lf 12819292319)) (node (lf 827459) (lf 9372081013107238862932) (lf 827459) (lf 827459)) (node (lf 3457297) (lf 639585918575034376) (lf 3457297) (lf 3457297)))) (node (node (node (lf 4630683653) (lf 3277145) (lf 882782497476739084) (lf 4630683653)) (node (lf 1400875) (lf 1008923970718318659) (lf 1400875) (lf 1400875)) (node (lf 15772246155) (lf 864786791201767470) (lf 15772246155) (lf 15772246155)) (node (lf 68726792429645) (lf 1130517865209397262) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 112161729912964) (lf 900806791725080606) (lf 1153052356020912142) (lf 112161729912964)) (node (lf 16308920467) (lf 8264961087021922041886) (lf 16308920467) (lf 16308920467)) (node (lf 16309215443) (lf 1144013269854961716) (lf 16309215443) (lf 16309215443)) (node (lf 8389566579) (lf 1130504672680280102) (lf 8389566579) (lf 8389566579))) (node (node (lf 100615985488019) (lf 1008913530458210348) (lf 9002947946860493013028) (lf 100615985488019)) (node (lf 106115288703145) (lf 810740297138339880) (lf 106115288703145) (lf 106115288703145)) (node (lf 2056395) (lf 9372081002112122585152) (lf 2056395) (lf 2056395)) (node (lf 14020088513050675216444) (lf 1130533262801600592) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 99517413499013) (lf 954868685058244672) (lf 1098992666072973382) (lf 99517413499013)) (node (lf 680003) (lf 7822230229749414133804) (lf 680003) (lf 680003)) (node (lf 1990851) (lf 1130493675550572552) (lf 1990851) (lf 1990851)) (node (lf 3440927) (lf 6789149491433807593480) (lf 3440927) (lf 3440927)))) (node (node (node (lf 2617319431) (lf 3178857) (lf 1153049057351761932) (lf 2617319431)) (node (lf 7315234829) (lf 6420223629252828135454) (lf 7315234829) (lf 7315234829)) (node (lf 112713566560397) (lf 8265060175009817395246) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127590605) (lf 882790749048438804) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 122893) (lf 1135014319085289502) (lf 1153022669609173012) (lf 122893)) (node (lf 134702322458773) (lf 9298059819944828796958) (lf 134702322458773) (lf 134702322458773)) (node (lf 1098999269653364884) (lf 9298023804341949300790) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1135041812513980596) (lf 1130511270958104632) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12416360585) (lf 107214061289518) (lf 8707800042780114944038) (lf 12416360585)) (node (lf 1466523) (lf 864783492666884136) (lf 1466523) (lf 1466523)) (node (lf 16980386013) (lf 9371909869724328706120) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099734106334) (lf 1130534364192292972) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 96218610196615) (lf 918844288233209928) (lf 9076897076931306881104) (lf 96218610196615)) (node (lf 117111747289221) (lf 864785691690139692) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443580645) (lf 1130534357481406472) (lf 16443580645) (lf 16443580645)) (node (lf 3326251) (lf 1153029265873731592) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 548871) (lf 3178821) (lf 7674485122781442850828) (lf 548871)) (node (lf 31338833174537) (lf 963882476215304259) (lf 31338833174537) (lf 31338833174537)) (node (lf 7047028807) (lf 1008900880974069804) (lf 7047028807) (lf 7047028807)) (node (lf 6912794663) (lf 137998105100300) (lf 6912794663) (lf 6912794663))) (node (node (lf 13490004103) (lf 3391869) (lf 747675608167006222) (lf 13490004103)) (node (lf 131403384971407) (lf 7895981169550786134046) (lf 131403384971407) (lf 131403384971407)) (node (lf 61029271330887) (lf 819754093462863924) (lf 61029271330887) (lf 61029271330887)) (node (lf 1144045712696983726) (lf 1062934734277804054) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 3556941829) (lf 1008898686447255592) (lf 936831191234428950) (lf 3556941829)) (node (lf 100617327796375) (lf 9372080983420424912926) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510272597) (lf 9371954895824997842998) (lf 6510272597) (lf 6510272597)) (node (lf 135805189939383) (lf 1130531062973005892) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 14966841503) (lf 963877534721294388) (lf 8560226100085774745656) (lf 14966841503)) (node (lf 8523358271) (lf 1008898681950814248) (lf 8523358271) (lf 8523358271)) (node (lf 14967038111) (lf 1135023662652096590) (lf 14967038111) (lf 14967038111)) (node (lf 3449251) (lf 630578719320277000) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597579) (lf 3490125) (lf 747674508655378444) (lf 1597579)) (node (lf 101716168335497) (lf 138551552344142) (lf 101716168335497) (lf 101716168335497)) (node (lf 128107132035209) (lf 8264952088618760306734) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638012073) (lf 1130485979371716622) (lf 15638012073) (lf 15638012073))) (node (node (lf 368653) (lf 774706001822973982) (lf 1044913185855422478) (lf 368653)) (node (lf 368681) (lf 7379508364282998194206) (lf 368681) (lf 368681)) (node (lf 12396644407632502292552) (lf 7896107282434980642868) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 1990771) (lf 1044925283906158628) (lf 1990771) (lf 1990771))) (node (node (lf 10256777031044682629126) (lf 918828892922937388) (lf 828752496087728164) (lf 10256777031044682629126)) (node (lf 4362543159) (lf 7379481348182792060968) (lf 4362543159) (lf 4362543159)) (node (lf 1827037) (lf 1008911876090347584) (lf 1827037) (lf 1827037)) (node (lf 860217) (lf 130852286480454) (lf 860217) (lf 860217))) (node (node (lf 1351717) (lf 1008913531129298998) (lf 140750642266180) (lf 1351717)) (node (lf 17114325151) (lf 7379481350381815316524) (lf 17114325151) (lf 17114325151)) (node (lf 1892581) (lf 9372081019704308629600) (lf 1892581) (lf 1892581)) (node (lf 3326229) (lf 9002650693891923230728) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11074084997) (lf 3490139) (lf 9002893890470824935436) (lf 11074084997)) (node (lf 11611234443) (lf 1144031961552699459) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 9298023799943902789678) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484331) (lf 1071941932995690510) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301985295) (lf 918841536971112478) (lf 8559964871516177481748) (lf 5301985295)) (node (lf 64325255864357) (lf 7527136360068471586846) (lf 64325255864357) (lf 64325255864357)) (node (lf 1744981) (lf 8265105214304626065460) (lf 1744981) (lf 1744981)) (node (lf 8389566549) (lf 137999849930790) (lf 8389566549) (lf 8389566549))) (node (node (lf 118208171532423) (lf 1144008874291871788) (lf 9076843009546522525732) (lf 118208171532423)) (node (lf 864792845495992488) (lf 9371756729744811786280) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510321749) (lf 8265060189303468556360) (lf 6510321749) (lf 6510321749)) (node (lf 9445872513900345131228) (lf 1130538760359821392) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 8412526040113757855906) (lf 963875879145463872) (lf 1108013059601662022) (lf 8412526040113757855906)) (node (lf 1613893) (lf 9371756731943835041836) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 1130504670667014152) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1153012773199069192) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4764852231) (lf 3342697) (lf 6051198666989325418510) (lf 4764852231)) (node (lf 130303739076749) (lf 7379454321087469649950) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724033677) (lf 963865983540903982) (lf 114912724033677) (lf 114912724033677)) (node (lf 9298226494919463764140) (lf 1130517865612050452) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 106505) (lf 774711497837576227) (lf 1153035863748902932) (lf 106505)) (node (lf 1098977826827436180) (lf 8265060166213724373022) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1761367) (lf 9298059833138968330294) (lf 1761367) (lf 1761367)) (node (lf 1135041811574325428) (lf 1130517868027969592) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1269907) (lf 1008901980485435427) (lf 1153035864956862502) (lf 1269907)) (node (lf 2056347) (lf 9298023796645367906344) (lf 2056347) (lf 2056347)) (node (lf 1135030266232471756) (lf 954875276826361932) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9408965512754617893054) (lf 1108015258960576620) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 100617059360903) (lf 954873077803057219) (lf 1153051262549065832) (lf 100617059360903)) (node (lf 8412634141899923931268) (lf 9298023798844391161900) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676933) (lf 1130538755527983112) (lf 15906676933) (lf 15906676933)) (node (lf 3391797) (lf 140746615734280) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293509) (lf 1152999579327774732) (lf 77978150488493595035746308)) (node (lf 2751766537) (lf 1008918479804039244) (lf 2751766537) (lf 2751766537)) (node (lf 57729796874309) (lf 9371900847131911159852) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577847527) (lf 1130531059214909452) (lf 16577847527) (lf 16577847527))) (node (node (lf 900812293645844612) (lf 3506557) (lf 1153012773601722382) (lf 900812293645844612)) (node (lf 1071961176664260774) (lf 6641611579735509680158) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 100949364644900102929465358) (lf 9297978767246163886132) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 17248936169) (lf 1130538756467507222) (lf 17248936169) (lf 17248936169))) (node (node (lf 12147925139) (lf 1144021519011135528) (lf 1153035863883120662) (lf 12147925139)) (node (lf 135801968320663) (lf 7084324435803647606824) (lf 135801968320663) (lf 135801968320663)) (node (lf 794711) (lf 7896107289032050409536) (lf 794711) (lf 794711)) (node (lf 1112522164304265398) (lf 1130534361507938372) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1843359) (lf 1135006070465912884) (lf 9076734934150581715000) (lf 1843359)) (node (lf 4228243487) (lf 8265096200508301541416) (lf 4228243487) (lf 4228243487)) (node (lf 15101321425) (lf 1144031961552699470) (lf 15101321425) (lf 15101321425)) (node (lf 3383707) (lf 9076428662987640897544) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 3457359) (lf 1153012773467504652) (lf 872488965)) (node (lf 128105521160357) (lf 963886881576763476) (lf 128105521160357) (lf 128105521160357)) (node (lf 127556839309448) (lf 7379517380278345973806) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449960523) (lf 1130494775464869902) (lf 7449960523) (lf 7449960523))) (node (node (lf 5167751181) (lf 810737553727979550) (lf 8781587005880947834894) (lf 5167751181)) (node (lf 1466419) (lf 8264952079822667284510) (lf 1466419) (lf 1466419)) (node (lf 15101206729) (lf 918833285265195060) (lf 15101206729) (lf 15101206729)) (node (lf 16577896691) (lf 1071946881670430756) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 94563235029036) (lf 9076626836764408348708) (lf 12282159251)) (node (lf 3825639465) (lf 7895990182247599030312) (lf 3825639465) (lf 3825639465)) (node (lf 1810587) (lf 8265096213702441074752) (lf 1810587) (lf 1810587)) (node (lf 1007731) (lf 135250333057094) (lf 1007731) (lf 1007731))) (node (node (lf 88255274378863047984037892) (lf 900825489529700416) (lf 9076734940747651481668) (lf 88255274378863047984037892)) (node (lf 12953575609) (lf 7895990184446622285868) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 1130480481410842632) (lf 1876131) (lf 1876131)) (node (lf 3375389) (lf 7674521149379438624776) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13221601413) (lf 3408225) (lf 1062926485121712140) (lf 13221601413)) (node (lf 15771984011) (lf 1135030259721961539) (lf 15771984011) (lf 15771984011)) (node (lf 59928551661581) (lf 7822320302841473335342) (lf 59928551661581) (lf 59928551661581)) (node (lf 139104127639725) (lf 140747891392526) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 96217938911367) (lf 954849988058832926) (lf 9002749779680795328532) (lf 96217938911367)) (node (lf 93091568025198314593337380) (lf 8265006123018195828766) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 7852433429) (lf 9371954894725486215220) (lf 7852433429) (lf 7852433429)) (node (lf 139104664576213) (lf 1062940781927301158) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1237141) (lf 819750800632234030) (lf 7674674288259443916838) (lf 1237141)) (node (lf 1007679) (lf 819747496393097256) (lf 1007679) (lf 1007679)) (node (lf 6241820749) (lf 1008916274136858696) (lf 6241820749) (lf 6241820749)) (node (lf 1139548161054703836) (lf 1130533264412213352) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1368103) (lf 1008913531800387648) (lf 140753863868486) (lf 1368103)) (node (lf 97926681115941660810297348) (lf 819749695416352812) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 137997836664840) (lf 7047258149) (lf 7047258149)) (node (lf 3309861) (lf 8560117987306438590472) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9597689991) (lf 3342701) (lf 6051207674188580175886) (lf 9597689991)) (node (lf 1062944631225090188) (lf 7895963155152276619294) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130305886822541) (lf 7896161322331974303790) (lf 130305886822541) (lf 130305886822541)) (node (lf 69826438291535) (lf 1130533258775068692) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1225023080049508360) (lf 878297596123529256) (lf 738672806958759958) (lf 1225023080049508360)) (node (lf 31339772698647) (lf 1008893184392675358) (lf 31339772698647) (lf 31339772698647)) (node (lf 5839052823) (lf 7896125297933001785398) (lf 5839052823) (lf 5839052823)) (node (lf 8523800679) (lf 1130533261190987832) (lf 8523800679) (lf 8523800679))) (node (node (lf 156136825651220) (lf 1135014320159031342) (lf 9076861025044543668262) (lf 156136825651220)) (node (lf 532541) (lf 7822320299542938452008) (lf 532541) (lf 532541)) (node (lf 8523620447) (lf 1144026463994495052) (lf 8523620447) (lf 8523620447)) (node (lf 17249067233) (lf 1130537662861443182) (lf 17249067233) (lf 17249067233))) (node (node (lf 8486322024707362447522) (lf 963880284506996808) (lf 9076870070726705397868) (lf 8486322024707362447522)) (node (lf 98531217821735768226848834) (lf 7822320301741961707564) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 15369543845) (lf 698139315498287116) (lf 15369543845) (lf 15369543845)) (node (lf 3424567) (lf 9076734907762302648328) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3227975) (lf 6125057699778824273932) (lf 1335429)) (node (lf 57727112224777) (lf 1144026468625399884) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259970569) (lf 9298167914032467279916) (lf 57729259970569) (lf 57729259970569)) (node (lf 1908841) (lf 1130534357749841932) (lf 1908841) (lf 1908841))) (node (node (lf 11476770955) (lf 3408255) (lf 8560117990604973473806) (lf 11476770955)) (node (lf 8781505959233624260750) (lf 7527055295275178770462) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 53331750412365) (lf 7822284277342989189172) (lf 53331750412365) (lf 53331750412365)) (node (lf 15906709713) (lf 828752501791981604) (lf 15906709713) (lf 15906709713))) (node (node (lf 14295408773) (lf 810742495423397932) (lf 9076897045045469675542) (lf 14295408773)) (node (lf 9076626847213796245654) (lf 7822194198753371848744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 696393) (lf 918839882334961728) (lf 696393) (lf 696393)) (node (lf 974965) (lf 140750642700356) (lf 974965) (lf 974965))) (node (node (lf 303139) (lf 864791188510081078) (lf 1153049060304551992) (lf 303139)) (node (lf 12953575599) (lf 9298122875837170237480) (lf 12953575599) (lf 12953575599)) (node (lf 17248821457) (lf 9298122900026426048596) (lf 17248821457) (lf 17248821457)) (node (lf 3293449) (lf 6051171642093026263048) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1409392645) (lf 3539285) (lf 8560117989505461846028) (lf 1409392645)) (node (lf 1044936279962468516) (lf 1135023665269669972) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 5302231115) (lf 8264961095818015064110) (lf 5302231115) (lf 5302231115)) (node (lf 16040943787) (lf 1130511268139532302) (lf 16040943787) (lf 16040943787))) (node (node (lf 112159649513604) (lf 864780749256523806) (lf 9003056021156922195982) (lf 112159649513604)) (node (lf 12148170899) (lf 7379517371482252951582) (lf 12148170899) (lf 12148170899)) (node (lf 102158438002440724053245970) (lf 954862082686828596) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 1130538757407031332) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429708439) (lf 963864889196724268) (lf 1044925280483328036) (lf 14429708439)) (node (lf 12416639157) (lf 6715425583125804515368) (lf 12416639157) (lf 12416639157)) (node (lf 1826971) (lf 9298122889031309770816) (lf 1826971) (lf 1826971)) (node (lf 2056435) (lf 17181925446) (lf 2056435) (lf 2056435))) (node (node (lf 125905692598437) (lf 918841539252813888) (lf 1153051260133146692) (lf 125905692598437)) (node (lf 1597507) (lf 7084360466799689891884) (lf 1597507) (lf 1597507)) (node (lf 1892515) (lf 1130484879457419272) (lf 1892515) (lf 1892515)) (node (lf 3490077) (lf 8560027915313891016712) (lf 3490077) (lf 3490077)))) (node (node (node (lf 7231862348606289805445) (lf 3162467) (lf 9002947933666353479692) (lf 7231862348606289805445)) (node (lf 3020251149) (lf 1144037463741677664) (lf 3020251149) (lf 3020251149)) (node (lf 114912724082885) (lf 9371846805035894243374) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676909) (lf 1130493676355878932) (lf 15906676909) (lf 15906676909))) (node (node (lf 95668115988618) (lf 1008895937332641822) (lf 9002758786880050085908) (lf 95668115988618)) (node (lf 134702322573477) (lf 900806792127774750) (lf 134702322573477) (lf 134702322573477)) (node (lf 134705007206597) (lf 864791189248278582) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461493) (lf 1130537658029604902) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1515671) (lf 900827139535339566) (lf 1153022670817132582) (lf 1515671)) (node (lf 1564843) (lf 9297978760649094119464) (lf 1564843) (lf 1564843)) (node (lf 761933) (lf 8265096218100487585864) (lf 761933) (lf 761933)) (node (lf 14093884496544902398014) (lf 1108013062084804712) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 88859811084653856798556166) (lf 1144019866924638272) (lf 8781713142954398154832) (lf 88859811084653856798556166)) (node (lf 112713432342661) (lf 9297978762848117375020) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 1130531058946473992) (lf 7852564549) (lf 7852564549)) (node (lf 3260711) (lf 882780298453483528) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11208351879) (lf 3342703) (lf 6125057700878335901710) (lf 11208351879)) (node (lf 3154436111) (lf 6420241643651337650206) (lf 3154436111) (lf 3154436111)) (node (lf 8707800064226900869260) (lf 8265105211006091182126) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13503516619794991923246) (lf 140754333892628) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3422740499) (lf 878307491728326696) (lf 747680006213517334) (lf 3422740499)) (node (lf 65424633159703) (lf 8265096195010743402526) (lf 65424633159703) (lf 65424633159703)) (node (lf 103367511432038389123694614) (lf 963870381587415094) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 65428660084791) (lf 1107986673805738040) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 52228882882575) (lf 864790088998453300) (lf 8560172056890246201400) (lf 52228882882575)) (node (lf 8389107765) (lf 9371846801737359360040) (lf 8389107765) (lf 8389107765)) (node (lf 6376054815) (lf 9371900864724097204300) (lf 6376054815) (lf 6376054815)) (node (lf 141304224555201) (lf 140754334629998) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 1384489) (lf 1135017070347386952) (lf 1384489) (lf 1384489)) (node (lf 1646665) (lf 918828887218683948) (lf 1646665) (lf 1646665)) (node (lf 7986815079) (lf 1130493675819008012) (lf 7986815079) (lf 7986815079)) (node (lf 3522875) (lf 1153055654153191432) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 155653) (lf 3506497) (lf 6789041407241773760524) (lf 155653)) (node (lf 3825541159) (lf 112163272900684) (lf 3825541159) (lf 3825541159)) (node (lf 5436416071) (lf 9371864818334892130348) (lf 5436416071) (lf 5436416071)) (node (lf 7449927719) (lf 882790748511567884) (lf 7449927719) (lf 7449927719))) (node (node (lf 4899282953) (lf 3187075) (lf 8560027918612425900046) (lf 4899282953)) (node (lf 61026049777679) (lf 7527046288075924013086) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535523106831) (lf 9372080992216517935150) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718383) (lf 1130511268676403222) (lf 17114718383) (lf 17114718383))) (node (node (lf 14161436819) (lf 107213658636328) (lf 9002839852772854530070) (lf 14161436819)) (node (lf 101717107859607) (lf 9371909846634584522782) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254360342678) (lf 8265105215404137693238) (lf 135254360342678) (lf 135254360342678)) (node (lf 140204310323415) (lf 936856485035114564) (lf 140204310323415) (lf 140204310323415))) (node (node (lf 10551960982613777367054) (lf 954862087988478004) (lf 1098979471933358136) (lf 10551960982613777367054)) (node (lf 4362592311) (lf 9298077839840896450600) (lf 4362592311) (lf 4362592311)) (node (lf 17114603743) (lf 9371954907919625748556) (lf 17114603743) (lf 17114603743)) (node (lf 3219847) (lf 6124949611188743929864) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597575) (lf 3375437) (lf 9076536751577721241612) (lf 1597575)) (node (lf 101716168335525) (lf 123151745400899) (lf 101716168335525) (lf 101716168335525)) (node (lf 128107132035269) (lf 810743595673223214) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 140754333827084) (lf 15638241481) (lf 15638241481))) (node (node (lf 7453250302387237781643) (lf 116561319460899) (lf 7674728318260832927758) (lf 7453250302387237781643)) (node (lf 385065) (lf 9297942726354516951070) (lf 385065) (lf 385065)) (node (lf 5436448841) (lf 7527172400960118521908) (lf 5436448841) (lf 5436448841)) (node (lf 140753462198480) (lf 137999715713060) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 30238650327059) (lf 900814494413422636) (lf 8560036937906308562980) (lf 30238650327059)) (node (lf 31339772813353) (lf 6641611585233067819048) (lf 31339772813353) (lf 31339772813353)) (node (lf 778315) (lf 9371864829330008408128) (lf 778315) (lf 778315)) (node (lf 958569) (lf 138004279394374) (lf 958569) (lf 958569))) (node (node (lf 1368227) (lf 963870381587324982) (lf 936856480001867844) (lf 1368227)) (node (lf 17114325175) (lf 6641611587432091074604) (lf 17114325175) (lf 17114325175)) (node (lf 876611) (lf 9298167937122211463254) (lf 876611) (lf 876611)) (node (lf 3178773) (lf 7674485120582419595272) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4630814725) (lf 3359067) (lf 7674728317161321299980) (lf 4630814725)) (node (lf 3154485291) (lf 1008923977362178134) (lf 3154485291) (lf 3154485291)) (node (lf 1053954476615417994) (lf 7822284274044454305838) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 68726792233005) (lf 1044920335231418382) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1171471) (lf 900827138461597726) (lf 1153055654555844622) (lf 1171471)) (node (lf 8929043885775664726162) (lf 9297978755151535980574) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 14430134419) (lf 8265096207105371308084) (lf 14430134419) (lf 14430134419)) (node (lf 7852679221) (lf 882796796832153638) (lf 7852679221) (lf 7852679221))) (node (node (lf 118208171532435) (lf 1135001675037114412) (lf 9076734923155465437220) (lf 118208171532435)) (node (lf 12953526453) (lf 7822230227550390878248) (lf 12953526453) (lf 12953526453)) (node (lf 1663131) (lf 918844280381472840) (lf 1663131) (lf 1663131)) (node (lf 14020088513050138345532) (lf 1071971070926241872) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 125906229502117) (lf 954868679756505152) (lf 1107999865461932102) (lf 125906229502117)) (node (lf 1614019) (lf 7896017206044386557996) (lf 1614019) (lf 1614019)) (node (lf 1990819) (lf 747682759421771784) (lf 1990819) (lf 1990819)) (node (lf 3473695) (lf 7674593206973476683784) (lf 3473695) (lf 3473695)))) (node (node (node (lf 4764803079) (lf 3211625) (lf 9076861010750892507148) (lf 4764803079)) (node (lf 59926403915789) (lf 6641584558137745408030) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886871693) (lf 9298077843139431333934) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104127590573) (lf 1130511268542185492) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 5435940877) (lf 1144003926154002462) (lf 7674728321559367811092) (lf 5435940877)) (node (lf 828761849185206420) (lf 9371846796239801221150) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1098995421161226388) (lf 9371810780636921724982) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1135041812513849524) (lf 101165472202808) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 1515657) (lf 954858784151855150) (lf 8781587019075087368230) (lf 1515657)) (node (lf 2056371) (lf 7822284270745919422504) (lf 2056371) (lf 2056371)) (node (lf 14832804045) (lf 9298167929425630068808) (lf 14832804045) (lf 14832804045)) (node (lf 9445881521099734106302) (lf 1099008061853302892) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 127005338443943) (lf 109962102161480) (lf 1153055658985029712) (lf 127005338443943)) (node (lf 125907840311429) (lf 7822284272944942678060) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 1098963530357309448) (lf 15638241477) (lf 15638241477)) (node (lf 3244337) (lf 936823494653034504) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 8559928838321111941132) (lf 548875)) (node (lf 57728185999399) (lf 963882483530252364) (lf 57728185999399) (lf 57728185999399)) (node (lf 4899528713) (lf 1135001672419491884) (lf 4899528713) (lf 4899528713)) (node (lf 16040927463) (lf 936833944040112140) (lf 16040927463) (lf 16040927463))) (node (node (lf 11342520453) (lf 3416479) (lf 7674593210272011567118) (lf 11342520453)) (node (lf 131403384938639) (lf 8264916051025648255006) (lf 131403384938639) (lf 131403384938639)) (node (lf 61028197523471) (lf 7822239241346715402292) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040960233) (lf 1130534358420930582) (lf 16040960233) (lf 16040960233))) (node (node (lf 5704425477) (lf 1008898681950724136) (lf 1044917583901933590) (lf 5704425477)) (node (lf 135801968418983) (lf 6420241649148895789096) (lf 135801968418983) (lf 135801968418983)) (node (lf 5839167561) (lf 7527172407557188288576) (lf 5839167561) (lf 5839167561)) (node (lf 1144050111280365782) (lf 1062957274601717828) (lf 1144050111280365782) (lf 1144050111280365782))) (node (node (lf 105014031999119) (lf 1008905279020490804) (lf 8707800052675719594040) (lf 105014031999119)) (node (lf 4228309039) (lf 1134999473396236328) (lf 4228309039) (lf 4228309039)) (node (lf 17114587295) (lf 1144030862041055310) (lf 17114587295) (lf 17114587295)) (node (lf 3482023) (lf 7674476113383164837896) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1597587) (lf 3539277) (lf 7674593209172499939340) (lf 1597587)) (node (lf 128105521160359) (lf 139646433083459) (lf 128105521160359) (lf 128105521160359)) (node (lf 127557309112516) (lf 9297969756748374245422) (lf 127557309112516) (lf 127557309112516)) (node (lf 1049465172316979368) (lf 738675560569667598) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 630797) (lf 878296495940796446) (lf 1107963581578133518) (lf 630797)) (node (lf 532525) (lf 810734799580200990) (lf 532525) (lf 532525)) (node (lf 123709085556937) (lf 8265042163909842763828) (lf 123709085556937) (lf 123709085556937)) (node (lf 7986913395) (lf 1130531060825522212) (lf 7986913395) (lf 7986913395))) (node (node (lf 10256777044238822162438) (lf 918828887084392492) (lf 7674674287159932289060) (lf 10256777044238822162438)) (node (lf 3825655849) (lf 7527055300772736909352) (lf 3825655849) (lf 3825655849)) (node (lf 1810643) (lf 1135012667535769664) (lf 1810643) (lf 1810643)) (node (lf 1693418338862825528) (lf 138004682096710) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 29140078370853) (lf 1135007169977540662) (lf 8560226106682844512324) (lf 29140078370853)) (node (lf 1581121) (lf 7527055302971760164908) (lf 1581121) (lf 1581121)) (node (lf 1925349) (lf 85221681618958) (lf 1925349) (lf 1925349)) (node (lf 3162391) (lf 9076437670186895654920) (lf 3162391) (lf 3162391)))) (node (node (node (lf 13221568645) (lf 3539291) (lf 1153029266142167052) (lf 13221568645)) (node (lf 15772000427) (lf 1144031966183538774) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 9371810776238875213870) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726093) (lf 1130534357884059662) (lf 15906726093) (lf 15906726093))) (node (node (lf 43432789794827) (lf 86866653634590) (lf 6125057704176870785044) (lf 43432789794827)) (node (lf 64325255864341) (lf 864777995108745246) (lf 64325255864341) (lf 64325255864341)) (node (lf 46734814781461) (lf 9298122882434240004148) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389566517) (lf 1130517866820010022) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782210711) (lf 1144008871808360492) (lf 1153049058962374692) (lf 118209782210711)) (node (lf 516157) (lf 7084369471799921393704) (lf 516157) (lf 516157)) (node (lf 6510321741) (lf 9371864833728054919240) (lf 6510321741) (lf 6510321741)) (node (lf 1153060609606975724) (lf 140751448268880) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 8412490009117514285188) (lf 963877535526600768) (lf 140753058463814) (lf 8412490009117514285188)) (node (lf 46734412161093) (lf 7084369473998944649260) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 882790748243132424) (lf 7315726437) (lf 7315726437)) (node (lf 3195173) (lf 7231952413996934955016) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617434119) (lf 3178861) (lf 6789068429939049660430) (lf 2617434119)) (node (lf 95119165653132) (lf 7527028273677414498334) (lf 95119165653132) (lf 95119165653132)) (node (lf 121510062301325) (lf 1008901980485697582) (lf 121510062301325) (lf 121510062301325)) (node (lf 1957999) (lf 1044920335634071572) (lf 1957999) (lf 1957999))) (node (node (lf 5435924489) (lf 774711505823563816) (lf 9003056024455457079316) (lf 5435924489)) (node (lf 1098979476296204436) (lf 9371864810638310735902) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 5839151175) (lf 9371846809433940754486) (lf 5839151175) (lf 5839151175)) (node (lf 2023543) (lf 1044936279022436408) (lf 2023543) (lf 2023543))) (node (node (lf 1269899) (lf 1008901984982138926) (lf 8781695105466144456742) (lf 1269899)) (node (lf 1126004372394033306) (lf 9371810772940340330536) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 1826911) (lf 963882476215320652) (lf 1826911) (lf 1826911)) (node (lf 17249067261) (lf 1130538762238869612) (lf 17249067261) (lf 17249067261))) (node (node (lf 127005875364007) (lf 954873085252239432) (lf 9076897090125446414440) (lf 127005875364007)) (node (lf 8412670170696942895236) (lf 9371810775139363586092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676901) (lf 140747891343368) (lf 15906676901) (lf 15906676901)) (node (lf 3424565) (lf 8560226073697495678984) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1106053) (lf 3342661) (lf 6051198665889813790732) (lf 1106053)) (node (lf 7046766629) (lf 1135019264605519939) (lf 7046766629) (lf 7046766629)) (node (lf 44535120437257) (lf 8265105209906579554348) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 1062934733606715404) (lf 16040911015) (lf 16040911015))) (node (node (lf 1138699) (lf 3539325) (lf 7231952417295469838350) (lf 1138699)) (node (lf 1071952929991475342) (lf 6715398556030482104350) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 100949364644900102929432590) (lf 7379562419573154644020) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040927441) (lf 140754333909014) (lf 16040927441) (lf 16040927441))) (node (node (lf 14295408787) (lf 783720904101576748) (lf 9003056025554968707094) (lf 14295408787)) (node (lf 7010591510958326464662) (lf 7379472340983537303592) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 712777) (lf 8265042170506912530496) (lf 712777) (lf 712777)) (node (lf 1144050110474928310) (lf 1130537660042870852) (lf 1144050110474928310) (lf 1144050110474928310))) (node (node (lf 15101075615) (lf 1135014320561684532) (lf 1153035866164822072) (lf 15101075615)) (node (lf 8523341871) (lf 9298113868637915480104) (lf 8523341871) (lf 8523341871)) (node (lf 17248821471) (lf 1135030259721961550) (lf 17248821471) (lf 17248821471)) (node (lf 3178761) (lf 1152998479547695112) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409359877) (lf 3539279) (lf 7231952416195958210572) (lf 1409359877)) (node (lf 128104447385737) (lf 1008922875703066708) (lf 128104447385737) (lf 128104447385737)) (node (lf 127557309112456) (lf 7527091332868290822190) (lf 127557309112456) (lf 127557309112456)) (node (lf 16040960235) (lf 828747553117241358) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835723) (lf 810734798842003486) (lf 9002947934765865107470) (lf 112711552835723)) (node (lf 3691421747) (lf 9297969747952281223198) (lf 3691421747) (lf 3691421747)) (node (lf 123159329734856) (lf 7822338320538517733428) (lf 123159329734856) (lf 123159329734856)) (node (lf 16443662547) (lf 1130534359360454692) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 107213927071788) (lf 882795691616272420) (lf 14429642899)) (node (lf 4362543145) (lf 8264925063722461151272) (lf 4362543145) (lf 4362543145)) (node (lf 1827027) (lf 9298113881832055013440) (lf 1827027) (lf 1827027)) (node (lf 1007723) (lf 138005219033158) (lf 1007723) (lf 1007723))) (node (node (lf 88255274414891845003001860) (lf 900825483422752832) (lf 1153035866970128452) (lf 88255274414891845003001860)) (node (lf 17248559295) (lf 8264925065921484406828) (lf 17248559295) (lf 17248559295)) (node (lf 1925351) (lf 698136016694919176) (lf 1925351) (lf 1925351)) (node (lf 3391773) (lf 9076473698983914684424) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11074183301) (lf 3490145) (lf 140746884169740) (lf 11074183301)) (node (lf 8633859947400709554314) (lf 1135030264486920288) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 100344237589254090412032012) (lf 7896107279136445759534) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 130307900154029) (lf 140754333843470) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 783713206178758790) (lf 954870333990141982) (lf 6789149498030877360148) (lf 783713206178758790)) (node (lf 93091568025198314593337364) (lf 9298023791147809767454) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 9372080995515052818484) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 1130533259983028262) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10134659209) (lf 864786796906020910) (lf 8560118003799113007142) (lf 10134659209)) (node (lf 417835) (lf 7822239234749645635624) (lf 417835) (lf 417835)) (node (lf 8389369941) (lf 1135017065582280776) (lf 8389369941) (lf 8389369941)) (node (lf 2089087) (lf 1071984265065775208) (lf 2089087) (lf 2089087))) (node (node (lf 30239724216359) (lf 1135012667535679552) (lf 140753998102598) (lf 30239724216359)) (node (lf 97926681115943859833552900) (lf 7822239236948668891180) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 936833943771676680) (lf 7852630117) (lf 7852630117)) (node (lf 3326245) (lf 9002839845076273135624) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10134560903) (lf 3244399) (lf 675618014128947214) (lf 10134560903)) (node (lf 129753983254668) (lf 8264898036627138740254) (lf 129753983254668) (lf 129753983254668)) (node (lf 130306960629901) (lf 8265096203806836424750) (lf 130306960629901) (lf 130306960629901)) (node (lf 69826438291503) (lf 1130537656821645332) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1204243) (lf 819747502097350696) (lf 7674584207470803320854) (lf 1204243)) (node (lf 65424767508519) (lf 1134993975838097438) (lf 65424767508519) (lf 65424767508519)) (node (lf 7986667543) (lf 8265060179407863906358) (lf 7986667543) (lf 7986667543)) (node (lf 8523800663) (lf 1071957876786708536) (lf 8523800663) (lf 8523800663))) (node (node (lf 156136825651212) (lf 1144009973803499566) (lf 1153052357631524902) (lf 156136825651212)) (node (lf 8389140541) (lf 7896107275837910876200) (lf 8389140541) (lf 8389140541)) (node (lf 6510338079) (lf 7896161338824648720460) (lf 6510338079) (lf 6510338079)) (node (lf 17249067201) (lf 1108016360619688046) (lf 17249067201) (lf 17249067201))) (node (node (lf 8486285992611741450374) (lf 1008916278633300040) (lf 9076897092324469669996) (lf 8486285992611741450374)) (node (lf 98530627489893313900199942) (lf 8265042159511796252716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003074085041038983332) (lf 1130484879725854732) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3359035) (lf 1153035862943596552) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1597573) (lf 3260743) (lf 6789140486433576091660) (lf 1597573)) (node (lf 3825541129) (lf 116553870327875) (lf 3825541129) (lf 3825541129)) (node (lf 7047094345) (lf 9371954890327439704108) (lf 7047094345) (lf 7047094345)) (node (lf 7047028777) (lf 1130537656284774412) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624254603) (lf 3441023) (lf 9002839848374808018958) (lf 13624254603)) (node (lf 3154485289) (lf 783713201815928862) (lf 3154485289) (lf 3154485289)) (node (lf 5436465229) (lf 7896071253637961613364) (lf 5436465229) (lf 5436465229)) (node (lf 17248919761) (lf 1130504672546062372) (lf 17248919761) (lf 17248919761))) (node (node (lf 14295670933) (lf 819749701120606252) (lf 1153056754604359702) (lf 14295670933)) (node (lf 9076653869361651826838) (lf 7895981175048344272936) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 794697) (lf 7822338327135587500096) (lf 794697) (lf 794697)) (node (lf 7986913337) (lf 140754334285892) (lf 7986913337) (lf 7986913337))) (node (node (lf 319523) (lf 878307492667850806) (lf 9076861034940148318264) (lf 319523)) (node (lf 12953575583) (lf 9371909852132142661672) (lf 12953575583) (lf 12953575583)) (node (lf 1153045214564942032) (lf 9371909876321398472788) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3326217) (lf 6124958618387998687240) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2483134469) (lf 3424599) (lf 8707691942095406694412) (lf 2483134469)) (node (lf 1044928033423917192) (lf 1135023662652096579) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99740291179273090748661770) (lf 9371765740242601426990) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 85221681184782) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 918828891447050372) (lf 864777994370547742) (lf 9076842997451894620174) (lf 918828891447050372)) (node (lf 16308936883) (lf 7527091324072197799966) (lf 16308936883) (lf 16308936883)) (node (lf 14430150867) (lf 963869282075787316) (lf 14430150867) (lf 14430150867)) (node (lf 16309182643) (lf 140748495478820) (lf 16309182643) (lf 16309182643))) (node (node (lf 12282159239) (lf 1008900880973791267) (lf 8560226089090658467876) (lf 12282159239)) (node (lf 106115288719529) (lf 7084360464600666636328) (lf 106115288719529) (lf 106115288719529)) (node (lf 1728715) (lf 9371909865326282195008) (lf 1728715) (lf 1728715)) (node (lf 2056427) (lf 1044949473161969744) (lf 2056427) (lf 2056427))) (node (node (lf 99517145063557) (lf 105558351306816) (lf 1153055658179723332) (lf 99517145063557)) (node (lf 565315) (lf 7379508371979579588652) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 698140414741495816) (lf 1990891) (lf 1990891)) (node (lf 3522845) (lf 9002749773083725561864) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1105927) (lf 3195235) (lf 9076734909961325903884) (lf 1105927)) (node (lf 7315234859) (lf 1144052852273938499) (lf 7315234859) (lf 7315234859)) (node (lf 130306155323595) (lf 918829986730311726) (lf 130306155323595) (lf 130306155323595)) (node (lf 16980484301) (lf 747682760227078164) (lf 16980484301) (lf 16980484301))) (node (node (lf 95668115988614) (lf 1008893184392585246) (lf 828743699994705940) (lf 95668115988614)) (node (lf 101716973625493) (lf 7822320294045380313118) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704470204565) (lf 7822284278442500816950) (lf 134704470204565) (lf 134704470204565)) (node (lf 139104664330421) (lf 1130538757541249062) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12416376969) (lf 918829992434565166) (lf 1044926379994955814) (lf 12416376969)) (node (lf 1564827) (lf 9371765736944066543656) (lf 1564827) (lf 1564827)) (node (lf 1024093) (lf 9298113886230101524552) (lf 1024093) (lf 1024093)) (node (lf 14093884496544365527102) (lf 1130538761970434152) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 88859811120682653817520134) (lf 1144021520621748288) (lf 9076861048134287851600) (lf 88859811120682653817520134)) (node (lf 117111478853765) (lf 9371765739143089799212) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 1062934733338279944) (lf 7852564517) (lf 7852564517)) (node (lf 3309863) (lf 7674728314962298044424) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 6789140487533087719438) (lf 11208417415)) (node (lf 7449468967) (lf 6641602572536254922782) (lf 7449468967) (lf 7449468967)) (node (lf 8707854109071898132620) (lf 9298122879135705120814) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114718443) (lf 747682760361295894) (lf 17114718443) (lf 17114718443))) (node (node (lf 10134659219) (lf 900812289282998307) (lf 8560036930209727168534) (lf 10134659219)) (node (lf 93696104730989123407855654) (lf 9298113863140357341214) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 135804116164759) (lf 1008906378532208694) (lf 135804116164759) (lf 135804116164759)) (node (lf 69826975031351) (lf 1130538758749208632) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 1288063580368977934) (lf 900818886352986164) (lf 8707746009480191049784) (lf 1288063580368977934)) (node (lf 499757) (lf 918826688195428392) (lf 499757) (lf 499757)) (node (lf 8523604047) (lf 8265105227498765598796) (lf 8523604047) (lf 8523604047)) (node (lf 17248821441) (lf 1130538762775740532) (lf 17248821441) (lf 17248821441))) (node (node (lf 2751782949) (lf 1144024267454660680) (lf 2751782949) (lf 2751782949)) (node (lf 44535120453701) (lf 7822338316140471222316) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274567) (lf 747682759690207244) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 1153056753664835592) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548869) (lf 3522881) (lf 7231763265011608305676) (lf 548869)) (node (lf 2751782921) (lf 954875276826345539) (lf 2751782921) (lf 2751782921)) (node (lf 57729796874311) (lf 954857684640317484) (lf 57729796874311) (lf 57729796874311)) (node (lf 7986798663) (lf 1130511268005314572) (lf 7986798663) (lf 7986798663))) (node (node (lf 9740205152082650513412) (lf 3219847) (lf 8781388847497343172622) (lf 9740205152082650513412)) (node (lf 96218744414351) (lf 774706002561171486) (lf 96218744414351) (lf 96218744414351)) (node (lf 61028331806735) (lf 7084369478396991160372) (lf 61028331806735) (lf 61028331806735)) (node (lf 140203773485231) (lf 137998776188950) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7748434236364146507923) (lf 954870334661230632) (lf 9076626829067826954262) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 9298167906335885885470) (lf 135802102669479) (lf 135802102669479)) (node (lf 135254830145686) (lf 9298122883533751631926) (lf 135254830145686) (lf 135254830145686)) (node (lf 140204310323383) (lf 1130517868833275972) (lf 140204310323383) (lf 140204310323383))) (node (node (lf 10671546511) (lf 954870335466537012) (lf 1107986671322316856) (lf 10671546511)) (node (lf 4362592303) (lf 9371864816135868874792) (lf 4362592303) (lf 4362592303)) (node (lf 15101321375) (lf 9372081008709192351820) (lf 15101321375) (lf 15101321375)) (node (lf 3260675) (lf 6789032397843495747592) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1204363) (lf 3391821) (lf 1153011673955860492) (lf 1204363)) (node (lf 92919941079177) (lf 123158389325902) (lf 92919941079177) (lf 92919941079177)) (node (lf 114912455598217) (lf 7822230230848925761582) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241449) (lf 698139315632504846) (lf 15638241449) (lf 15638241449))) (node (node (lf 1155085) (lf 878294296917508126) (lf 8560172033800502018062) (lf 1155085)) (node (lf 532527) (lf 9371729702649489375262) (lf 532527) (lf 532527)) (node (lf 6510223437) (lf 900818886755680308) (lf 6510223437) (lf 6510223437)) (node (lf 140753462165712) (lf 936838892849070116) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 47832447049751) (lf 900814488306475052) (lf 9002758795676143108132) (lf 47832447049751)) (node (lf 3825655861) (lf 6715398561528040243240) (lf 3825655861) (lf 3825655861)) (node (lf 1007711) (lf 954868679756595264) (lf 1007711) (lf 1007711)) (node (lf 7852597305) (lf 129752774836294) (lf 7852597305) (lf 7852597305))) (node (node (lf 1400995) (lf 963877534855512118) (lf 1044942872669372484) (lf 1400995)) (node (lf 12819226783) (lf 6715398563727063498796) (lf 12819226783) (lf 12819226783)) (node (lf 942147) (lf 9371954913417183887446) (lf 942147) (lf 942147)) (node (lf 3195157) (lf 8559928836122088685576) (lf 3195157) (lf 3195157)))) (node (node (node (lf 9463472261) (lf 3391835) (lf 8560172032700990390284) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 1135024762163740739) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1679437) (lf 7896071250339426730030) (lf 1679437) (lf 1679437)) (node (lf 13429788191944845590572) (lf 1130531059349127182) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 3154370575) (lf 918823944785068062) (lf 1153056754067488782) (lf 3154370575)) (node (lf 1482805) (lf 9371765731446508404766) (lf 1482805) (lf 1482805)) (node (lf 16309182611) (lf 9298113875234985246772) (lf 16309182611) (lf 16309182611)) (node (lf 68727329415253) (lf 1130511269750145062) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 118209782145171) (lf 1135014320024813612) (lf 1153035864822644772) (lf 118209782145171)) (node (lf 12416622761) (lf 8264952085320225423400) (lf 12416622761) (lf 12416622761)) (node (lf 9224371956932425629850) (lf 7822338331533634011208) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852565098911132447113276) (lf 1130534362313244752) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125906229436549) (lf 954870336271843392) (lf 140751447654470) (lf 125906229436549)) (node (lf 1663171) (lf 8264952087519248678956) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 1130494775062216712) (lf 1597603) (lf 1597603)) (node (lf 3490079) (lf 8560036922513145774088) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1543626759) (lf 3228009) (lf 1153051256375050252) (lf 1543626759)) (node (lf 95119232770189) (lf 6715371534432717832222) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301381) (lf 9371864819434403758126) (lf 121510062301381) (lf 121510062301381)) (node (lf 130307497500845) (lf 85222083837972) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 122889) (lf 1144001175226966046) (lf 1044916484390305812) (lf 122889)) (node (lf 1098979476296319140) (lf 918821190637289502) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9003002017000365523092) (lf 900819986267308086) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1103514964915290292) (lf 138001057890360) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 101165137297544) (lf 954870335063883822) (lf 9002947947960004640806) (lf 101165137297544)) (node (lf 1400987) (lf 7896071247040891846696) (lf 1400987) (lf 1400987)) (node (lf 16980353237) (lf 9371954905720602493000) (lf 16980353237) (lf 16980353237)) (node (lf 9445881521099733975230) (lf 1130537662727225452) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 100616656707719) (lf 109956397858883) (lf 1153056758496673872) (lf 100616656707719)) (node (lf 8412670172896167502018) (lf 7896071249239915102252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15638241445) (lf 1130537656016338952) (lf 15638241445) (lf 15638241445)) (node (lf 3162419) (lf 1044909887320539144) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 8707502790911056789516) (lf 286739)) (node (lf 57727112241161) (lf 1008918477656555596) (lf 57727112241161) (lf 57727112241161)) (node (lf 57729259986953) (lf 8265096202707324796972) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 1130517865075179532) (lf 16577798375) (lf 16577798375))) (node (node (lf 13490004101) (lf 3441021) (lf 8560036925811680657422) (lf 13490004101)) (node (lf 131404458745999) (lf 9297933719155262193694) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 7896026217641687826484) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17248936173) (lf 1130537656955863062) (lf 17248936173) (lf 17248936173))) (node (node (lf 5704687637) (lf 1008913530189774888) (lf 1098960780235685910) (lf 5704687637)) (node (lf 105015642742935) (lf 6641602578033813061672) (lf 105015642742935) (lf 105015642742935)) (node (lf 712789) (lf 900825483825446976) (lf 712789) (lf 712789)) (node (lf 1144050111280365750) (lf 1130533261996294212) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 8191210140077751713934) (lf 1008913530995081268) (lf 8781587028970692018232) (lf 8191210140077751713934)) (node (lf 4228309023) (lf 1144006672785195048) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 1008923970718318670) (lf 1843297) (lf 1843297)) (node (lf 3514795) (lf 8559919828922833928200) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3359055) (lf 8560036924712169029644) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 139651063988302) (lf 128104447402121) (lf 128104447402121)) (node (lf 114362699776136) (lf 9371756733043346669614) (lf 114362699776136) (lf 114362699776136)) (node (lf 7449976939) (lf 1130493675953225742) (lf 7449976939) (lf 7449976939))) (node (node (lf 5167751181) (lf 783715955963707422) (lf 8560226076996030562318) (lf 5167751181)) (node (lf 532521) (lf 7822230222052832739358) (lf 532521) (lf 532521)) (node (lf 14027432137) (lf 9298059832039456702516) (lf 14027432137) (lf 14027432137)) (node (lf 7852679251) (lf 1062939682415673380) (lf 7852679251) (lf 7852679251))) (node (node (lf 10256777044239291965446) (lf 918841537910636588) (lf 8560118002699601379364) (lf 10256777044239291965446)) (node (lf 35737953542185) (lf 783718699374067752) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810635) (lf 1144019866924728384) (lf 1810635) (lf 1810635)) (node (lf 1024123) (lf 134150821412934) (lf 1024123) (lf 1024123))) (node (node (lf 88253503491431971867082756) (lf 1135014320695902262) (lf 8707800059272789360708) (lf 88253503491431971867082756)) (node (lf 4362592313) (lf 783720898397323308) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 129752774959212) (lf 1990885) (lf 1990885)) (node (lf 3211543) (lf 1152999579059339272) (lf 3211543) (lf 3211543)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 936825693676290060) (lf 10000375941)) (node (lf 11745452171) (lf 1135030259721961507) (lf 11745452171) (lf 11745452171)) (node (lf 44535388872717) (lf 7527172397661583638574) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 1130537656418992142) (lf 15906726061) (lf 15906726061))) (node (node (lf 43433863667727) (lf 107212987547678) (lf 7674584206371291693076) (lf 43433863667727)) (node (lf 64324987297813) (lf 7822284265248361283614) (lf 64324987297813) (lf 64324987297813)) (node (lf 7852433477) (lf 9371909858729212428340) (lf 7852433477) (lf 7852433477)) (node (lf 7852433461) (lf 1044926383417786406) (lf 7852433461) (lf 7852433461))) (node (node (lf 118209782145159) (lf 1144021519279570988) (lf 9076861023945032040484) (lf 118209782145159)) (node (lf 1007677) (lf 7379517376979811090472) (lf 1007677) (lf 1007677)) (node (lf 8389402717) (lf 954873077803106376) (lf 8389402717) (lf 8389402717)) (node (lf 1153060609606975708) (lf 140754334384208) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 8412526037914533249156) (lf 1008911880586788928) (lf 1108015258624950342) (lf 8412526037914533249156)) (node (lf 97926681115943860034904130) (lf 7379517379178834346028) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7852597349) (lf 1130511267736879112) (lf 7852597349) (lf 7852597349)) (node (lf 3227941) (lf 828737102924939272) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764917767) (lf 3244397) (lf 666610814874189838) (lf 4764917767)) (node (lf 129753983303844) (lf 756691604051656734) (lf 129753983303844) (lf 129753983303844)) (node (lf 130306155323533) (lf 1135002771931119662) (lf 130306155323533) (lf 130306155323533)) (node (lf 69826438324303) (lf 1130531059751780372) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 663565) (lf 878296496611885096) (lf 1153049057888632852) (lf 663565)) (node (lf 1499191) (lf 954849988058923038) (lf 1499191) (lf 1499191)) (node (lf 5839151127) (lf 918834384776822838) (lf 5839151127) (lf 5839151127)) (node (lf 8523800691) (lf 1130531062167699512) (lf 8523800691) (lf 8523800691))) (node (node (lf 156134677839884) (lf 1008901980485607470) (lf 9003056034351061729318) (lf 156134677839884)) (node (lf 4362575925) (lf 7527172394363048755240) (lf 4362575925) (lf 4362575925)) (node (lf 6510338135) (lf 1008918473160114252) (lf 6510338135) (lf 6510338135)) (node (lf 141304359002337) (lf 140754334613612) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 127005338427527) (lf 963880282359513160) (lf 1153055660595642472) (lf 127005338427527)) (node (lf 8412670172895966150788) (lf 7527172396562072010796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443547845) (lf 140754333794312) (lf 16443547845) (lf 16443547845)) (node (lf 3522869) (lf 8707800026287440527368) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138821) (lf 3162439) (lf 7231790286609372577804) (lf 1138821)) (node (lf 31338833158153) (lf 1135019269370642508) (lf 31338833158153) (lf 31338833158153)) (node (lf 7047028805) (lf 9298122878036193493036) (lf 7047028805) (lf 7047028805)) (node (lf 16577781927) (lf 1130533258238197772) (lf 16577781927) (lf 16577781927))) (node (node (lf 1006739467) (lf 3359103) (lf 828740401459822606) (lf 1006739467)) (node (lf 1071961176664260750) (lf 7084333437505344225310) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1712209) (lf 7527136372163099492404) (lf 1712209) (lf 1712209)) (node (lf 17248936145) (lf 747687708499165220) (lf 17248936145) (lf 17248936145))) (node (node (lf 117110136283283) (lf 878297596391964716) (lf 9076843001849941131286) (lf 117110136283283)) (node (lf 9076653869361651925158) (lf 7527046293573482151976) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510256201) (lf 9298059838636526469184) (lf 6510256201) (lf 6510256201)) (node (lf 9372058511608756486326) (lf 1130538759554515012) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 1843393) (lf 1144013269854871604) (lf 9003056044246666379320) (lf 1843393)) (node (lf 8523341855) (lf 9371900844932887904296) (lf 8523341855) (lf 8523341855)) (node (lf 15101305041) (lf 1144037459110920270) (lf 15101305041) (lf 15101305041)) (node (lf 3211529) (lf 5460875831733246869512) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483101701) (lf 3178833) (lf 828739301948194828) (lf 2483101701)) (node (lf 128105521160329) (lf 1008922871206674499) (lf 128105521160329) (lf 128105521160329)) (node (lf 1044949476249731208) (lf 819750794927980590) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 15906726091) (lf 1130504671069667342) (lf 15906726091) (lf 15906726091))) (node (node (lf 112711552835717) (lf 819744752982736926) (lf 9076734911060837531662) (lf 112711552835717)) (node (lf 92487031301390908245950482) (lf 9371756724247253647390) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728595) (lf 7896125296833490157620) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 1098968479434702884) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546503) (lf 954857689941966892) (lf 7674728330355460833316) (lf 10671546503)) (node (lf 106115288719541) (lf 9297942731852075089960) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827019) (lf 9371900858127027437632) (lf 1827019) (lf 1827019)) (node (lf 2072827) (lf 17181139014) (lf 2072827) (lf 2072827))) (node (node (lf 99517413531813) (lf 900827140743299136) (lf 1153049061109858372) (lf 99517413531813)) (node (lf 17248559289) (lf 9297942734051098345516) (lf 17248559289) (lf 17248559289)) (node (lf 1990887) (lf 1130481580922486792) (lf 1990887) (lf 1990887)) (node (lf 3440925) (lf 6789140484234552836104) (lf 3440925) (lf 3440925)))) (node (node (node (lf 13221666949) (lf 3514795) (lf 8560226075896518934540) (lf 13221666949)) (node (lf 1417261) (lf 1144037461594194016) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947084) (lf 8265042160611307880494) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16980484325) (lf 698140415546802196) (lf 16980484325) (lf 16980484325))) (node (node (lf 86871016292486) (lf 963857187447791646) (lf 747678906701889556) (lf 86871016292486)) (node (lf 101716973740197) (lf 9371810767442782191646) (lf 101716973740197) (lf 101716973740197)) (node (lf 102762974726246480931749908) (lf 7379562420672666271798) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 134706483601589) (lf 1071947981182058534) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12416376981) (lf 878307492130979886) (lf 9002839861568947552294) (lf 12416376981)) (node (lf 11585104751533025017898) (lf 7896026211044618059816) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 761941) (lf 1144024264971239496) (lf 761941) (lf 761941)) (node (lf 14093884496544902529118) (lf 1130534363923857512) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 56628540153895) (lf 1135014321366990912) (lf 9003056057440805912656) (lf 56628540153895)) (node (lf 117111747322053) (lf 7896026213243641315372) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 1130517864806744072) (lf 7315693637) (lf 7315693637)) (node (lf 3162407) (lf 9076626821371245559816) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11208302727) (lf 3285391) (lf 7674521152677973508110) (lf 11208302727)) (node (lf 1433647) (lf 9297915704756752678942) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 9298113871936450363438) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438094895) (lf 1130538756333289492) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1543675923) (lf 864783491727163427) (lf 8560027923010472411158) (lf 1543675923)) (node (lf 65424767508503) (lf 1144001175227056158) (lf 65424767508503) (lf 65424767508503)) (node (lf 65426781003847) (lf 9371864823832450269238) (lf 65426781003847) (lf 65426781003847)) (node (lf 8523800631) (lf 1130534360702631992) (lf 8523800631) (lf 8523800631))) (node (node (lf 1279072875734794252) (lf 1144021519413788718) (lf 882806686732550200) (lf 1279072875734794252)) (node (lf 4094074925) (lf 8265042157312772997160) (lf 4094074925) (lf 4094074925)) (node (lf 6376054863) (lf 8265096220299510841420) (lf 6376054863) (lf 6376054863)) (node (lf 17249050849) (lf 1130538762373087342) (lf 17249050849) (lf 17249050849))) (node (node (lf 8486322021408760414342) (lf 1008916280780783688) (lf 1153056760375722092) (lf 8486322021408760414342)) (node (lf 98531217785703672605851654) (lf 9298059827641410191404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 698140415009931276) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 1153049057083326472) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1138823) (lf 3293511) (lf 738667309400621068) (lf 1138823)) (node (lf 7046897705) (lf 116561319460942) (lf 7046897705) (lf 7046897705)) (node (lf 5436416009) (lf 9372080991117006307372) (lf 5436416009) (lf 5436416009)) (node (lf 13282128667113555558440) (lf 1107970729880502284) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 3473791) (lf 9076626824669780443150) (lf 11476787339)) (node (lf 4362461229) (lf 7822203200455068467230) (lf 4362461229) (lf 4362461229)) (node (lf 53331750412361) (lf 8265006135112823734324) (lf 53331750412361) (lf 53331750412361)) (node (lf 17248886993) (lf 882795697320525860) (lf 17248886993) (lf 17248886993))) (node (node (lf 117110136283269) (lf 864785697394393132) (lf 6789149506826970382372) (lf 117110136283269)) (node (lf 9076653868811560468630) (lf 8264916056523206393896) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1549291054145634376) (lf 7896125303430559924288) (lf 1549291054145634376) (lf 1549291054145634376)) (node (lf 974953) (lf 114359611818054) (lf 974953) (lf 974953))) (node (node (lf 352291) (lf 900827140072210486) (lf 9076897063737167347768) (lf 352291)) (node (lf 17114341567) (lf 9298167911833444024360) (lf 17114341567) (lf 17114341567)) (node (lf 843877) (lf 9298167936022699835476) (lf 843877) (lf 843877)) (node (lf 3375377) (lf 6789041405042750504968) (lf 3375377) (lf 3375377)))) (node (node (node (lf 4630618117) (lf 3178841) (lf 9076626823570268815372) (lf 4630618117)) (node (lf 1044936279962468488) (lf 1135023667417153620) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 15772262603) (lf 7379562416274619760686) (lf 15772262603) (lf 15772262603)) (node (lf 1941613) (lf 137998239318030) (lf 1941613) (lf 1941613))) (node (node (lf 112161729912970) (lf 878307491057238046) (lf 1153049057485979662) (lf 112161729912970)) (node (lf 12282388627) (lf 7822239229252087496734) (lf 12282388627) (lf 12282388627)) (node (lf 16309199059) (lf 1008905279020580916) (lf 16309199059) (lf 16309199059)) (node (lf 9224480056519836713138) (lf 140754334023716) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14429642887) (lf 1008900885470511148) (lf 8707800041680603316260) (lf 14429642887)) (node (lf 12953526455) (lf 7379508369780556333096) (lf 12953526455) (lf 12953526455)) (node (lf 2056403) (lf 9298167925027583557696) (lf 2056403) (lf 2056403)) (node (lf 2072701) (lf 1130531063778312272) (lf 2072701) (lf 2072701))) (node (node (lf 125906229469349) (lf 107215269249088) (lf 1044949469739221062) (lf 125906229469349)) (node (lf 581699) (lf 7527082324569524437036) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1130485978969063432) (lf 1925315) (lf 1925315)) (node (lf 3359007) (lf 9076536749378697986056) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1006706695) (lf 3228003) (lf 1153035863212032012) (lf 1006706695)) (node (lf 3020201997) (lf 1144052856904466556) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082829) (lf 7822338317239982850094) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484269) (lf 828747553519894548) (lf 16980484269) (lf 16980484269))) (node (node (lf 783713206178758790) (lf 1008913529518686238) (lf 8560117993903508357140) (lf 783713206178758790)) (node (lf 134702591025317) (lf 7896107270340352737310) (lf 134702591025317) (lf 134702591025317)) (node (lf 1098999269653364932) (lf 7896071254737473241142) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 134705544077493) (lf 140754334040102) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1220745) (lf 918829986596020270) (lf 1098969576328708134) (lf 1220745)) (node (lf 2056383) (lf 7379562412976084877352) (lf 2056383) (lf 2056383)) (node (lf 15101305045) (lf 9371900862525073948744) (lf 15101305045) (lf 15101305045)) (node (lf 115457101795695841518534718) (lf 140754334580840) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 88859811120685952352403462) (lf 918844286085726280) (lf 1153051260938453072) (lf 88859811120685952352403462)) (node (lf 125907571875973) (lf 7379562415175108132908) (lf 125907571875973) (lf 125907571875973)) (node (lf 6778560549) (lf 1130533257969762312) (lf 6778560549) (lf 6778560549)) (node (lf 3326247) (lf 8560172030501967134728) (lf 3326247) (lf 3326247)))) (node (node (node (lf 747680011046158471) (lf 3252619) (lf 7231862345302922264590) (lf 747680011046158471)) (node (lf 7449600047) (lf 6715389548831227346974) (lf 7449600047) (lf 7449600047)) (node (lf 8707854107422429315212) (lf 9371909855430677545006) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040943791) (lf 1130494776001740822) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013707411) (lf 900812295390167080) (lf 828744799506333718) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 9371900839435329765406) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135254830145746) (lf 1135007169977630774) (lf 135254830145746) (lf 135254830145746)) (node (lf 140204310421719) (lf 140754334187576) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 1288081172555022350) (lf 900827139937992756) (lf 1153029269094957112) (lf 1288081172555022350)) (node (lf 8389107757) (lf 7822338313941447966760) (lf 8389107757) (lf 8389107757)) (node (lf 6375989279) (lf 9298122895628379537484) (lf 6375989279) (lf 6375989279)) (node (lf 1157564759124213952) (lf 140754334679156) (lf 1157564759124213952) (lf 1157564759124213952))) (node (node (lf 31338833174565) (lf 1144024264971190339) (lf 31338833174565) (lf 31338833174565)) (node (lf 4899528773) (lf 7896125292435443646508) (lf 4899528773) (lf 4899528773)) (node (lf 7047274535) (lf 1130494775330652172) (lf 7047274535) (lf 7047274535)) (node (lf 3375425) (lf 5534662810227242549260) (lf 3375425) (lf 3375425)))))) (node (node (node (node (node (lf 155655) (lf 3547567) (lf 639588117598289932) (lf 155655)) (node (lf 7046766631) (lf 954875284275494988) (lf 7046766631) (lf 7046766631)) (node (lf 44535120453641) (lf 963864884029276204) (lf 44535120453641) (lf 44535120453641)) (node (lf 7986798631) (lf 85221546967052) (lf 7986798631) (lf 7986798631))) (node (node (lf 11342520455) (lf 3375485) (lf 9076536752677232869390) (lf 11342520455)) (node (lf 131403384971431) (lf 7822194193255813709854) (lf 131403384971431) (lf 131403384971431)) (node (lf 61028197556295) (lf 7527091336166825705524) (lf 61028197556295) (lf 61028197556295)) (node (lf 140203773452463) (lf 1130531059885998102) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1220629) (lf 1008898681950502947) (lf 1153022669743390742) (lf 1220629)) (node (lf 135802102669463) (lf 9371954882630858309662) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 9298167919530025418806) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 140204310192311) (lf 1044942876092203076) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 14966579343) (lf 963869282075697204) (lf 140749836959800) (lf 14966579343)) (node (lf 4362592287) (lf 963862685006020648) (lf 4362592287) (lf 4362592287)) (node (lf 17114587351) (lf 1008922871206674510) (lf 17114587351) (lf 17114587351)) (node (lf 3350935) (lf 7231754255613330292744) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335435) (lf 3457357) (lf 7231871351402665394188) (lf 1335435)) (node (lf 128104447402149) (lf 138546787237955) (lf 128104447402149) (lf 128104447402149)) (node (lf 128106595131529) (lf 7896017207143898185774) (lf 128106595131529) (lf 128106595131529)) (node (lf 128108474212521) (lf 698140415144149006) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 106507) (lf 774708756708950046) (lf 936826793187917838) (lf 106507)) (node (lf 4362444841) (lf 7084360459103108497438) (lf 4362444841) (lf 4362444841)) (node (lf 6510223433) (lf 7822320306140008218676) (lf 6510223433) (lf 6510223433)) (node (lf 140753327947984) (lf 1130517866685792292) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 10256632915856606773254) (lf 900827139401121836) (lf 1153012775078117412) (lf 10256632915856606773254)) (node (lf 35737953558569) (lf 7084333443002902364200) (lf 35737953558569) (lf 35737953558569)) (node (lf 12765696389844770111562) (lf 963875879145553984) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 958521) (lf 138004547862598) (lf 958521) (lf 958521))) (node (node (lf 1466531) (lf 1008906378532118582) (lf 1098986069003124804) (lf 1466531)) (node (lf 17114325167) (lf 7084333445201925619756) (lf 17114325167) (lf 17114325167)) (node (lf 106994141370981130044981282) (lf 9372081014206750490710) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3277077) (lf 8781289765007005958152) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10000343173) (lf 3473755) (lf 8707745985290935238668) (lf 10000343173)) (node (lf 11745468587) (lf 1135024766928781398) (lf 11745468587) (lf 11745468587)) (node (lf 59928820162635) (lf 8265006131814288850990) (lf 59928820162635) (lf 59928820162635)) (node (lf 13429720636300764741676) (lf 1062934733740933134) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 5301854223) (lf 918821190502998046) (lf 675621312663830548) (lf 5301854223)) (node (lf 31339638464533) (lf 7379562407478526738462) (lf 31339638464533) (lf 31339638464533)) (node (lf 8929188018558074372242) (lf 9371900851529957670964) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8389566565) (lf 91269867552806) (lf 8389566565) (lf 8389566565))) (node (node (lf 100615985488007) (lf 1144008871808172067) (lf 9003056033251550101540) (lf 100615985488007)) (node (lf 12953526441) (lf 9297969753449839362088) (lf 12953526441) (lf 12953526441)) (node (lf 1810525) (lf 7896125307828606435400) (lf 1810525) (lf 1810525)) (node (lf 141304224719085) (lf 1130537660848177232) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6641602578041397330052) (lf 963875884313002048) (lf 1099005860212703302) (lf 6641602578041397330052)) (node (lf 1728707) (lf 9297969755648862617644) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 828747552714588168) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522847) (lf 9002758780282980319240) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617368583) (lf 3309929) (lf 1153056753933271052) (lf 2617368583)) (node (lf 130303739125925) (lf 7084306415907579953182) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306155323589) (lf 954858784151945262) (lf 130306155323589) (lf 130306155323589)) (node (lf 139104127393965) (lf 137998641971220) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 663567) (lf 1144021518340046878) (lf 9002947938064399990804) (lf 663567)) (node (lf 1098979476296319124) (lf 7896125284738862252062) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1098999269653250196) (lf 8265042165009354391606) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9298262528114529304756) (lf 936849887965347896) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1302683) (lf 963877534318641198) (lf 9076734924254977064998) (lf 1302683)) (node (lf 2056363) (lf 8265006128515753967656) (lf 2056363) (lf 2056363)) (node (lf 16980353229) (lf 9372081006510169096264) (lf 16980353229) (lf 16980353229)) (node (lf 9445881521099197104318) (lf 1108015261108060268) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127005875314855) (lf 109964249645128) (lf 9076861061328427384936) (lf 127005875314855)) (node (lf 7822338331541218279556) (lf 8265006130714777223212) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443613413) (lf 1107970729612066824) (lf 16443613413) (lf 16443613413)) (node (lf 3277107) (lf 1107960283043250184) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 548883) (lf 3260741) (lf 9076437672385918910476) (lf 548883)) (node (lf 3825541157) (lf 1008918473160097859) (lf 3825541157) (lf 3825541157)) (node (lf 5436416069) (lf 9298113870836938735660) (lf 5436416069) (lf 5436416069)) (node (lf 15638257831) (lf 1044920335097200652) (lf 15638257831) (lf 15638257831))) (node (node (lf 13490266249) (lf 3473789) (lf 8781397854696597929998) (lf 13490266249)) (node (lf 855780147877691534) (lf 9371720695450234617886) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 100948774286038799349235726) (lf 8264961099116549947444) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960209) (lf 1107970730551590934) (lf 16040960209) (lf 16040960209))) (node (node (lf 10182981059645083369476) (lf 1135014319756378152) (lf 9076734915458884042774) (lf 10182981059645083369476)) (node (lf 135802505322663) (lf 6715389554328785485864) (lf 135802505322663) (lf 135802505322663)) (node (lf 6510272585) (lf 7822320312737077985344) (lf 6510272585) (lf 6510272585)) (node (lf 1144050111280234678) (lf 1071964473856475204) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 1581215) (lf 1135006073083625524) (lf 9002947957855609290808) (lf 1581215)) (node (lf 8523341879) (lf 7896161319033439420456) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348688) (lf 1135024762163740750) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3547567) (lf 9002641686692668473352) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3408207) (lf 8707610877302113878028) (lf 1089541)) (node (lf 101716168319113) (lf 963886879429279828) (lf 101716168319113) (lf 101716168319113)) (node (lf 1044949476249731208) (lf 7084369475098456277038) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7315742763) (lf 747682759824424974) (lf 7315742763) (lf 7315742763))) (node (node (lf 5167489029) (lf 878297595452440606) (lf 8707800029585975410702) (lf 5167489029)) (node (lf 1369129474180087848) (lf 7896017198347805163550) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 15101206733) (lf 9371846808334429126708) (lf 15101206733) (lf 15101206733)) (node (lf 7986896947) (lf 1130533259848810532) (lf 7986896947) (lf 7986896947))) (node (node (lf 10671546515) (lf 94568939372588) (lf 9002839860469435924516) (lf 10671546515)) (node (lf 4362543157) (lf 7822203205952626606120) (lf 4362543157) (lf 4362543157)) (node (lf 2056413) (lf 7896161332227578953792) (lf 2056413) (lf 2056413)) (node (lf 1040507) (lf 138005084799046) (lf 1040507) (lf 1040507))) (node (node (lf 88255274414894044227608610) (lf 1144021519950659638) (lf 9002947964452679057476) (lf 88255274414894044227608610)) (node (lf 1441187619047702584) (lf 7822203208151649861676) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1876163) (lf 698134917183275016) (lf 1876163) (lf 1876163)) (node (lf 3277079) (lf 6789077433839769534472) (lf 3277079) (lf 3277079)))) (node (node (node (lf 11074117765) (lf 3375457) (lf 1044912086343794700) (lf 11074117765)) (node (lf 15772016811) (lf 1135030262339436640) (lf 15772016811) (lf 15772016811)) (node (lf 59928820162573) (lf 900815588220796974) (lf 59928820162573) (lf 59928820162573)) (node (lf 139104127639757) (lf 1130538755930636302) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 96217938911371) (lf 954852741804097566) (lf 8560027921910960783380) (lf 96217938911371)) (node (lf 93089501971846011145191444) (lf 7896071241543333707806) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 5704818709) (lf 9298167918430513791028) (lf 5704818709) (lf 5704818709)) (node (lf 68727329169461) (lf 1130531060959739942) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7896026205551422750854) (lf 810743601377476654) (lf 828753595599355942) (lf 7896026205551422750854)) (node (lf 516147) (lf 7527091329569755938856) (lf 516147) (lf 516147)) (node (lf 794717) (lf 963880277192065096) (lf 794717) (lf 794717)) (node (lf 1153060609606910172) (lf 1062977065811017832) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 8412526040113556504708) (lf 1008911876090257472) (lf 1108019656671526982) (lf 8412526040113556504708)) (node (lf 97926681079912863791333380) (lf 7527091331768779194412) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 85221278531592) (lf 7047258181) (lf 7047258181)) (node (lf 3260709) (lf 7674674271766769500168) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4765048839) (lf 3309933) (lf 8559955861018387841038) (lf 4765048839)) (node (lf 129753983303820) (lf 7822176178857304195102) (lf 129753983303820) (lf 129753983303820)) (node (lf 121509793800333) (lf 1144009971320078382) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076637231) (lf 1062934734143586324) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 663561) (lf 783718705078321192) (lf 9076861015148939018260) (lf 663561)) (node (lf 65424767508531) (lf 963857187447881758) (lf 65424767508531) (lf 65424767508531)) (node (lf 7986667591) (lf 7822338321638029361206) (lf 7986667591) (lf 7986667591)) (node (lf 7986896983) (lf 1062950677531951160) (lf 7986896983) (lf 7986896983))) (node (node (lf 156136825323532) (lf 1008913530592428078) (lf 1153049059096592422) (lf 156136825323532)) (node (lf 4362575917) (lf 900812289685913640) (lf 4362575917) (lf 4362575917)) (node (lf 6510338127) (lf 1135019264605536332) (lf 6510338127) (lf 6510338127)) (node (lf 141304359002305) (lf 1099009161364930670) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 6715398561535624495238) (lf 963880277192015939) (lf 1153056760107286632) (lf 6715398561535624495238)) (node (lf 47834058006599) (lf 900814488709169196) (lf 47834058006599) (lf 47834058006599)) (node (lf 16443547813) (lf 698136016963354636) (lf 16443547813) (lf 16443547813)) (node (lf 3359031) (lf 9002947931467330224136) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3211591) (lf 6051207673089068548108) (lf 1204357)) (node (lf 57728185999397) (lf 1144026463994478659) (lf 57728185999397) (lf 57728185999397)) (node (lf 4899512329) (lf 9371909854331165917228) (lf 4899512329) (lf 4899512329)) (node (lf 1108016365787996326) (lf 1071941932861472780) (lf 1108016365787996326) (lf 1108016365787996326))) (node (node (lf 9597722763) (lf 3383707) (lf 7674674275065304383502) (lf 9597722763)) (node (lf 1071961176664227982) (lf 7379481342685233922078) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 44535523156041) (lf 864790089736650804) (lf 44535523156041) (lf 44535523156041)) (node (lf 17248919785) (lf 1130494776941264932) (lf 17248919785) (lf 17248919785))) (node (node (lf 12147925125) (lf 810742501865848876) (lf 9076861016248450646038) (lf 12147925125)) (node (lf 9076653869361651925142) (lf 774711500119310376) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 794709) (lf 9371846814931498893376) (lf 794709) (lf 794709)) (node (lf 7986913385) (lf 140750642962500) (lf 7986913385) (lf 7986913385))) (node (node (lf 15033958558) (lf 864791194952532022) (lf 9076843020541638803512) (lf 15033958558)) (node (lf 12953575607) (lf 8265105207707556298792) (lf 12953575607) (lf 12953575607)) (node (lf 17248821469) (lf 1144052852273938510) (lf 17248821469) (lf 17248821469)) (node (lf 3260681) (lf 5534662808028219293704) (lf 3260681) (lf 3260681)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 7674674273965792755724) (lf 4630585349)) (node (lf 828755251310133384) (lf 1008922877850550356) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1663051) (lf 7896026214343152943150) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 882790748645785614) (lf 16040943819) (lf 16040943819))) (node (node (lf 94567463469188) (lf 819741998096760862) (lf 1153035863346249742) (lf 94567463469188)) (node (lf 12282405043) (lf 7084369466302363254814) (lf 12282405043) (lf 12282405043)) (node (lf 5839167571) (lf 8265060178308352278580) (lf 5839167571) (lf 5839167571)) (node (lf 16577880275) (lf 1130537657895387172) (lf 16577880275) (lf 16577880275))) (node (node (lf 12282224791) (lf 954857684640227372) (lf 936838887815823396) (lf 12282224791)) (node (lf 101717107974313) (lf 9371729708147047514152) (lf 101717107974313) (lf 101717107974313)) (node (lf 2056415) (lf 8265105220901695832128) (lf 2056415) (lf 2056415)) (node (lf 2089211) (lf 17180876870) (lf 2089211) (lf 2089211))) (node (node (lf 95119098552453) (lf 918839882200670272) (lf 9076861041537218084932) (lf 95119098552453)) (node (lf 140750441922744) (lf 9371729710346070769708) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892547) (lf 698139315229851656) (lf 1892547) (lf 1892547)) (node (lf 3473693) (lf 7674584199774221926408) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13221798021) (lf 3539297) (lf 8707800028486463782924) (lf 13221798021)) (node (lf 3020251173) (lf 1144037459110920259) (lf 3020251173) (lf 3020251173)) (node (lf 100344827939107644646129676) (lf 9298059828740921819182) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676941) (lf 738675560972320788) (lf 15906676941) (lf 15906676941))) (node (node (lf 95667109314694) (lf 963877533244899358) (lf 8560036929110215540756) (lf 95667109314694)) (node (lf 99517816152213) (lf 7527172388865490616350) (lf 99517816152213) (lf 99517816152213)) (node (lf 134704470319301) (lf 7527136373262611120182) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664461525) (lf 1130534359494672422) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1237129) (lf 900815593925050414) (lf 9076626837863919976486) (lf 1237129)) (node (lf 1564851) (lf 8264961092519480180776) (lf 1564851) (lf 1564851)) (node (lf 8389369933) (lf 7896161336625625464904) (lf 8389369933) (lf 8389369933)) (node (lf 14093884496544902529086) (lf 1130537662458789992) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 88858040197222780681601030) (lf 1144019869408149568) (lf 9076843033735778336848) (lf 88858040197222780681601030)) (node (lf 125907840344261) (lf 8264961094718503436332) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 1044920334828765192) (lf 7315693605) (lf 7315693605)) (node (lf 3211559) (lf 1153022668803866632) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10134610055) (lf 3309935) (lf 9076473702282449567758) (lf 10134610055)) (node (lf 3154468879) (lf 9371702681051725103134) (lf 3154468879) (lf 3154468879)) (node (lf 8117504253868195217548) (lf 9371900848231422787630) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13503584176538450182190) (lf 140747421474836) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 5570207763) (lf 864783498371137576) (lf 6789149499130388987926) (lf 5570207763)) (node (lf 65424633258007) (lf 7896161313535881281566) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 954863182198456374) (lf 65426780905495) (lf 65426780905495)) (node (lf 7986667575) (lf 1130537659237564472) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302559) (lf 864790095440904244) (lf 7674728341350577111096) (lf 1302559)) (node (lf 499765) (lf 9298059825442386935848) (lf 499765) (lf 499765)) (node (lf 8523604055) (lf 9298113888429124780108) (lf 8523604055) (lf 8523604055)) (node (lf 17249050817) (lf 140753461534830) (lf 17249050817) (lf 17249050817))) (node (node (lf 8486322024707295297670) (lf 1135017065582231619) (lf 1153056760912593012) (lf 8486322024707295297670)) (node (lf 98531217821732469624815622) (lf 9371846803936382615596) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449944167) (lf 738675560435449868) (lf 7449944167) (lf 7449944167)) (node (lf 3506491) (lf 9076861008551869251592) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204359) (lf 3342663) (lf 7674584201973245181964) (lf 1204359)) (node (lf 7046766601) (lf 117653516173379) (lf 7046766601) (lf 7046766601)) (node (lf 57729796874249) (lf 7084360467899201519662) (lf 57729796874249) (lf 57729796874249)) (node (lf 15638257865) (lf 1130538755796418572) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624270987) (lf 3506559) (lf 1153022669206519822) (lf 13624270987)) (node (lf 385069) (lf 7895990176750040891422) (lf 385069) (lf 385069)) (node (lf 5436465225) (lf 9298023803242437673012) (lf 5436465225) (lf 5436465225)) (node (lf 140753462198504) (lf 1130511269615927332) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 954862087049461892) (lf 878307491996762156) (lf 747687702794911780) (lf 954862087049461892)) (node (lf 1515577) (lf 9297933724652820332584) (lf 1515577) (lf 1515577)) (node (lf 778333) (lf 8265060184905422045248) (lf 778333) (lf 778333)) (node (lf 7986815033) (lf 138002668585030) (lf 7986815033) (lf 7986815033))) (node (node (lf 417827) (lf 918841538581725238) (lf 1153055657374416952) (lf 417827)) (node (lf 12819292335) (lf 9371954888128416448552) (lf 12819292335) (lf 12819292335)) (node (lf 876645) (lf 9371954912317672259668) (lf 876645) (lf 876645)) (node (lf 3408145) (lf 7231763262812585050120) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2483200005) (lf 3211609) (lf 1153022669072302092) (lf 2483200005)) (node (lf 1044936279962452104) (lf 1144030862041055299) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 13758980235) (lf 7527136368864564609070) (lf 13758980235) (lf 13758980235)) (node (lf 68726792478797) (lf 936833944174329870) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 918828891447050372) (lf 900809546275553310) (lf 9076861011850404134926) (lf 918828891447050372)) (node (lf 16308953267) (lf 7896026205547059920926) (lf 16308953267) (lf 16308953267)) (node (lf 14295916691) (lf 1135006070466002996) (lf 14295916691) (lf 14295916691)) (node (lf 2007157) (lf 828753601303609382) (lf 2007157) (lf 2007157))) (node (node (lf 14429905047) (lf 1008900880973979692) (lf 8781587017975575740452) (lf 14429905047)) (node (lf 12416639145) (lf 7527082322370501181480) (lf 12416639145) (lf 12416639145)) (node (lf 1728667) (lf 9371954901322555981888) (lf 1728667) (lf 1728667)) (node (lf 14020088513050675347516) (lf 1062963871671484496) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 125905424130181) (lf 954868679756480547) (lf 1062963868517138502) (lf 125905424130181)) (node (lf 614467) (lf 810742496161595436) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 738675560167014408) (lf 1925283) (lf 1925283)) (node (lf 3408159) (lf 1153011673687425032) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1543577607) (lf 3342691) (lf 9076842996352382992396) (lf 1543577607)) (node (lf 7315234853) (lf 6346436652957855711262) (lf 7315234853) (lf 7315234853)) (node (lf 130305886871749) (lf 7896125293534955274286) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906480301) (lf 1130504671472320532) (lf 15906480301) (lf 15906480301))) (node (node (lf 1006739465) (lf 1134993975838007326) (lf 9002839851673342902292) (lf 1006739465)) (node (lf 134702591025301) (lf 8265042151815214858270) (lf 134702591025301) (lf 134702591025301)) (node (lf 990909030104334484) (lf 8265006136212335362102) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1135041812513980628) (lf 882806692436803640) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1515669) (lf 918841538044854318) (lf 8560226090190170095654) (lf 1515669)) (node (lf 1466539) (lf 7527136365566029725736) (lf 1466539) (lf 1466539)) (node (lf 15101305037) (lf 9298122893429356281928) (lf 15101305037) (lf 15101305037)) (node (lf 141304358953199) (lf 1071986464089030764) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 100617059377319) (lf 918844280247222339) (lf 1153052360450097232) (lf 100617059377319)) (node (lf 125908377247941) (lf 7527136367765052981292) (lf 125908377247941) (lf 125908377247941)) (node (lf 15906709733) (lf 1071941932593037320) (lf 15906709733) (lf 15906709733)) (node (lf 3260715) (lf 9076680864566774104072) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1122313) (lf 3424633) (lf 738668408912248846) (lf 1122313)) (node (lf 7449468943) (lf 7084324430306089467934) (lf 7449468943) (lf 7449468943)) (node (lf 8707854109071898083468) (lf 9298167915131978907694) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 828747553654112278) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161191059) (lf 900827139132686376) (lf 7674674279463350894614) (lf 14161191059)) (node (lf 101717107957927) (lf 8265105202209998159902) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060220809366) (lf 8265096208204882935862) (lf 122060220809366) (lf 122060220809366)) (node (lf 140204310421687) (lf 107762541969476) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 1288081174635470870) (lf 918833285130903604) (lf 936849882932101176) (lf 1288081174635470870)) (node (lf 1024061) (lf 7896125290236420390952) (lf 1024061) (lf 1024061)) (node (lf 8523603999) (lf 9371909871923351961676) (lf 8523603999) (lf 8523603999)) (node (lf 3187075) (lf 140754334695542) (lf 3187075) (lf 3187075))) (node (node (lf 22542605918217) (lf 1144024269602144328) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 8265060173910305767468) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986864231) (lf 828747552983023628) (lf 7986864231) (lf 7986864231)) (node (lf 3408193) (lf 6051171644292049518604) (lf 3408193) (lf 3408193)))))))
set_option maxRecDepth 524288 in
private def p41136 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e36388831121e54e2e0af90cca7131ecc3df5387849e0daa432c86510154e1601b9360a707066c30481daa703183c954537f84f207629bec3bd033618240ed83f705da13a4388537b84ea03729bcc81d26da07629bbc3bd0c0a13bc1fb537580aa05929b9c81511064dc63c98084a6df497c40b536d909a1f6a9b5c53508e94da62dd8688a6cf4b54430536580660544866536384f607629b0c3bb0bb213341e853538c5210ca282c0e50a091e5e1de817710361e5c1f98085018e4d4c282d2fb2101140e28185330a094d7e25d8500a6bb1ac42f685c6a6b705748665359899e0f429abd35102551f561e187d4a6ab0134980534385f24d0a9a9c0350062407a094c3bd07ee04a49a8d33710354d3e30284f707ed4d36433934b810a0c6e426879886330c641ab831aa693011498b53478bc218aa9a2c6df05761b8a9a1c19b267d4d060cd820925d707649758084a67f17f403581daa67b066c07a82f103b64cee09593398fb24cde43a87aea66b06ec08e82eaa6671cbc2b883950eb24cc6904817ea65f04e42c485008dd3031c0648a608dc71ba42d686e2a65b12ac2af847ea6571b2c3668d32a65317c40e75327812e02da992c6b10dc14c8e35885ed0dc14c8634486a0a63f02b482b531d873e0c4a85cc5c30059426685c9098a3ab4c748ea931ea1334264391909aa63f4c748c450b98e521c9c85c51d58e4e4752131c7fb10d106c60cc803b04c606c298ec7290e46463a98dc6b1260d4c6604b80d2a62f025c05d40fb81f6025c01653158e6e1cd43be47138d621b92387c70f0b6a1c4a989c1a303ef18540fb5311873249da987c0d70492025c138530d878615742af83eca61722843fcc355100e1fe2984c89b0fe322043f853078c221d7c386530584da09cc12480b8a6071c34385831109fd4c0604b80b8a5ff05ac05c52fd897a1af297dc09701a94be60d2824900594bde17981daa5eb00842e352f38c120fd61de83f4a33b1c8c394919ca5e30ef403783f6a5df0adc1b552ed8346184c2e352eb81b61e4a974c0ed01de3e423e5c7cb10cb22143ca47e390ca21f43f152e78c3a0764972c0db10c120d696a8834a5c720544418792a53f007c94f52e1883e10146e852df848e0a3a96ecef7058e39ca96dc10d25b31b24739487f86e20eba3c4c78910fd4b5e1dd83cea02b00ec021901487e30ef41f852d5910620525a6c2f316994b4e0cc81b08e7f1cb439f46b38e721aca968c3bb0b9e10441e746b38d661512967c247013a034a966c6db0e994b2e21c854b08a54b2609c8589031903062c583a90ecd02f605e801501814b1e2b183d508ed4b1639b85870e0e1d92961c391019a0602960c6d70da2171a95fc72f0de61d5295ec37d0c861d0a95dc85310aa200a95cc39d0ecd4ade26881708e9f159c3a752b58e6a1d343a786b10bce171a959c1a1009217bc16e822f03991e0e26184fe8f0300443c18780a563163c3ad92af912a213a956c3a70ed14aae2f183e4a553068c181822b03e94a9e2e881b089b30e8c3b144d789ae13642a252a58b1a065a951c60f03e94a8604e828501a54a7e01280d4a53b0afc1b5529b8ac611ea94cc2b70629475e8eb91890e3a46428ebc7290e42475a85dd29921761ca484e52998e421c7484c47698e6e1da294bc3c30342015c016529589761512949c2d906d51e9644287a4a523392c7248544a51f4a2c431528d8be2015c1f44811909a2042945c8850f95496e0c280d88fa71ac438840fd81fa0daa3c3c7870fa51ea63c387a8814705ac051484190ea210204fc09f01a91ef692d87bca51306dc01652878ab6153c60c527ba4f61ef2942c66b05294a0e24792118f161f0a3c8c7910f7920c69088830a5031cdc0fb86130c2a1da293fc61503e949f60d181f6a4f7225c4275279822604640165277848e0a5293ac56309bd20b62b7854f091e1e4441652738abe12ac23b5271831e34f2937c76b24db1dcc69e526b89761392934c7710ee6347a933c89710591e9e43a87a690db21f443652658d621b7a3f6c65b0cbe30623c7c78f0fd9498e2b092618e6a1d3a92fc885101549763d988508f171e2c41847918f22213c2c7525b912e221a41dc78910754966408884d0fa1495e4058885107d49563f588810f691d8e39b8762a4a7202c4428862a4a3059c0b580d4a49f1b2c1bc8740a49b1fac440888ca497091c1485249848e19940dc826ca48f16a438652458f1a2242921c0a50c7a48da920c6110e1948fe08e83e109cd48f644a8886a4772224917c377245d48e60d281a706d548de123826ea46b10fc2a252338e6a199c3a848598e5a2162918c0710122005406a522f8e5a156c3658740a45b0e0c909522ba42a0eba914c7ff0f67222c3d95227836a09aa912c37306de2fd23f4c88b0fd1488e1e283c70a89488605a81c104e1487e16a9218a43b041c35f84e0a4370adc90cc24706d5485e2ad8170a42b22243ff521385660bf242cc55b0e811f562f683ea81b7220c3ea40d981b2007406d48058f1e20123bfc77f10b2169a908c87b1139483e25d84e09113222c444520d8ffa482e44b87bca413227c3e2c8550f89225644b8894a40f029413752058b4e21844418858a407225444b87fc8f1b1e343dc52018ade163a8ffc54f06e205c28fec573070e05fa8fdc43d08e947e631d83650a89) (q (ReplayFast.packedGroup 6 0x87430e533d887e11ea973c2ff06d520563088814a563066c13d92e6a4ff4b9430e512ba256058c00651458c2218cc2e3514383460c4493f513fa6ce187289dc781102d44de0d183050c2a07c289ac1a3227544861dd85cf26b143ce01b80848f2f0ef43cb50cd804a047a07fc0ff0a893ede26983d187760f420edc19b03b521f60cd908105064de240ac75f0e1507de03d81a3062207da3ccc5e7271d00367db879909d244dc0068421077a17ec031881507ed21a601980848f3300347db8421043e186489b84330bf6018c8959135224208ec0cd8b7309e213bc8799143060e45148668033010a1e6c3cc87fb109a21a43ed81d904f644fc308887ca26b018c00685fb0842087c8a290cd0066021440a879b26ee1fec8a1886922694516031800d0bf60ef42108155102a1e5c879512b801a1ca4895514183364d8a89ec5cf0bee187289dc615272144d630a830510fb1f4c30e85cd2281098e131879a902b003420685fb043e207440a884d1106219c3c98085228a44f42e5861c90f301ac99e47f38ac613823ecc57125611ebe3168678801b44dc006913b10f2102c1fe87f31f6e44d489082350b42066c03786090c1618340ad8161227e450c87990cd09de03d417c812b0f5e21d43ec827b03b921ce43e8872a6b709842ea845101014cee01280dca03f0be427b933b270521e689b800d22561fcc890840b1f6e21e4101860900de13c499e935a8fe7003489d840b07fa3edc303913489cf225c3f98354801b003489d901f02c6139a9b2c0f525d7133c020810e89cf44ec273800ca553066c102937ea5471ac438544e7a03e05642739121203e016c8798fb7226e18241de84f107ee2054441879302be433401982050109407e89b901f00ea01cc02d91210c1244ac87983bd09e20fdc40e884d0fb6080c0fa47ab89e21eaa840c60109160fd280fd137203e01ec09e813b224244ac7db820901e6450c30687110d621c9c8a047ab877a1eaa273c4e71f6d407e8798fb7225644dc1de805b09e2139c89087ab8412182480f81f489cf01e49b241f585e24e0a006c00d1f6e44ec0b18157225644dc0fa808f21e6139c278806d084e44d41de87ab26b5139e17682f109cd1eae9c6850483eb21e489587ab0122011c866804b226a006403683bd09e207d4890860904064cf20fac60f03ea18ac17685c90a091eae03687aa89cf44840d192a289c7138c29584e681e701bc07943eb87860faa80fd36d07ed3a9e29d853509f93a961af828e8f570ef40fc822d2242066c30482f10f56076a43cc15721e51eae3ee87fb103e1e5e27883f68c0f183c11685a1884e4e62282c041099e03d41e8812b10120f3e44187aa801b003489d412d87860144975400da26e00340fc80630436081407280e922564484840901f0346183c95481f521e60c14096914281e74ddc9b68606801b44dc031800d0b92167403f80e501d2420480f80970a0a44ac1e791210346183c11592a901e618aa1e7c0e9203e0394840809700c616741e788788a0b003489b80e5210203a480f809700c617242ce807f0e42450c30687972242068c2d081f50c560c44079c42d21e60f0c02884f10a0a00b40bb80f30251168630780630b923a9c7528629273e44d401b85d90b420212303c19b0c0d003600680e9203d02063168646801b00340409394a74f1ae41b5488581ea04aa040c60f034600340fc81f50102086c072912b21024aa418290f3228644dc096c60f034607e40fa82ed110a13dc40d88750f5e04b40bb92fa801b003489b53a3830a03529b2c0e5210111be2db85b900590036031800d228611bc89093a521e64d949d143cf83361e6442687db079d4e8e0068063274602129d2c3bd05f24d3c9c1936da6da20729d1d1430f361fec40f937c88df00348a181a300c63a9c75280e501d2420480f8097110a20544418793274a00bc01b8033226a43341e193a3005a11bc23080ff0a8a061c28253a580c60212442c3bd269e43cc0c292fa9017202c442938b8f2a0212975c47107d14516074901f006e00cc89a90cd08e24e8a006d1450019216e23784610a89003689b800d10b6448243cc15f010a00cc866485b81ca03a4840901f0f2e216c895479781d2407c07290810f2e1824030867704ea4d023cbc0030f2e4d9487947978c12018417884f1025604a43d788750f2d216e42d80332715216e3048061033619dc13a92ea8cef025c06b43cf83b2049e13a80d6801b44dc0d1913d0c1a0ef403183cf03e607d4176831121e60034042800309e204ac3d7887510360fdc30080e5227e0a2c840400d84ea018c1de860d0f2a1e6c3c988850ff6220c42d881f10f21eac07280e92102407c145913f0c5a180433b83f70ea613a497d870b02ee1aa4093800d0b4d4e8e02680e5260242021e7c063077a3a9c75280e501d2420480f80970c4a18a49cf9135006e02143ca888510160f3c1e88445099e43349d0c04d01714e7e04b81a3078601441f483eb005a11bc23084bf0a8a4e760c380d4a71b17548a2913ca6fb018c9bb430b86160c3c1b545a1a2821ac42d0859d0f361e643fd884d103e1f6c1fb937d09d213c49c69120a737068c0fa53998bc618aa9cbc81d0cf2213443b5395840a448297bc19b00c2181e30392f6a72709ec33c5391860a07d29c7c6b10e8e1b7a8a2c6972289) (ReplayFast.packedGroup 6 0x3d401c93ef27e6453416381ad0f9e1e9c08784c909a20fac2f691f2a7df09749f753e7a7d200f49f393f104ba45349f9c22f04664fb69f6919aa7e307e40b1815d233643bc26793eb27df453411993ed8e52479a9f5c5dd25a649641e853e980e20294048804b009246dc8a6827304ba4f9c589820f210d4f9e1fe91cca6df038485f8071222e023c9b753e5843a084c8cd914d25664f8e39191f2a6df0fe407691db27b210a40ae91cd236e479c877806d09e200f42fd936f22414f8630785e527bf4e6c0f981cd2436072a9eec5f103994f6e1ac826ea7b3012c2128090a7af17c40e5513b81ea025401c83bd22761e5a9eac041077603d49379364a777057487753918f4e1f3a9aec04b084e0242972c31f06320bc45aa52bfa5a64b5c12a93baa5471ca48cd52818bfa4b92843c163233542162fe820d03b111fe030820d10d111e623c852d08fd420e304806f04f6120495f507f8c1201bc06d812703b141f632f86a0a0f70a2c309927ca0e30a2c9405069a6ba4b2a303c4c50d720412282d2a320fe4a8c9c8860707f2023c28290850c02055c838806d09e21e5c40d933700ea05740b1906920f6221417682f5273618548434505811e0ef403a83f90c264e6c176815d02ae41a4838806d09e2221499b881b0f2e16742fd85052106109c83e479780da1e5a9e9c7bb02e54f461cb83b6a79f0adc17153cd8c2a07ca9e5c2bf25f94f2612785c6a78304140165391a546055c83890790c0e41fc304939107f213c41fb881f0fba4f040fac20303e94f1e264804107a14b4622592d0a78b0e8c1b553c38ac21d229e0c16320f54efe3fa87b0a77b157426f52b780ce4ada972d2e5268120563588814a777111405d52cb807a4b2a9dcc5d907a14ede0ed936d07ed4d4613c81d8a54f012c2f183e8a03b18343154607a54e181c0228157203a4a8c838907f09e201b40ae816320d2447483d907905e21824442935107ed4ed60209360a03b4a8c80e9082a76713c443c53b190364cdc44253a58f4a1eb2953d12b274a4a8e073912aa26731a40928c34a23b08b403a8090a02f18349514d47a54e44b4103911c8c0f181c0ab912b2266405c7ff907d20e2113483f84f11a8e057483484cf2762355a9b7d36f07ed4ec62b193af89be14ec23b460782ae405c838901d210641fc278815d02c641a483d860720f24e56304820310f140760b1872920f5405e9ca81572256407424190171a9d407680e912aa75b0fa41f385ed09c1405e07184f1202d4eae04a8780a753136c3ea5395a2564e549d2c40320fd4e7e30685a0a733162c0c6489781ea225a9cad12b08064076071901ca71f10fc05153799d423a8c2a2535da4a64c0a972d2e526054d6698185cf0082218c92f83d0a69f17ec1fa534180ce09e42fe81d8a607173c30e52cda6da4e0a965c44d25a14afe95492f2a57b17a41f452b7a72a182413c92a8a563120c2409084a553207c3ee81d8a54f08741019122a503184c0f95133881e100c899526f8f4e0042927c54f256d48fe30a9302825301b4094522d80c24d028fcc5fd2561407e2e5935890fb180443e489780de407a3d5c06f0f55222e0d1928091071cec8fc488187864e3a43dc061255121d61e1935c90bf01bc9d2485d877a4d3a0fac06f03e921560cc92a690a71cb495e484d8e6a4b32425c577257d212624c92ca908f1dc493748458ac648fa3a2c72d0e8906be0cc81ae835b06640d641b3833206ca1e6c3bb07990f4e1dd83d290870c8491641dd833607720ebc19b03ad0fde1de83f683b3066c0ec47578e5e1d5a3aec72f0eb91d6639787588eab1cbc3aa48378e5a493a3a0c72d0e810fce1de83f28e871cb43a1475b8e5e1d6a403c41526f11f1e40387c68f77201c3dd47e790aa1f9a414c85510a51fee42a88288f0b1fec3c2479b8ff61e6a21dc84d08752076426881c904f21ec41347a190f61e823f5c8810fd51f9644587e48fc3222c3f04825911620923fac8970fe91fbe44b87ee8fbf21d43ef42b591060ad22d3c85f0b4d208642e85a68a4f212c29347f7908e149a3fac8430a4d1f9e42485268fcb211429344b9906e12e221dc82108750d563fb83548fc31fd41aa42b58fca0ad23efc7e7056909163ef82448f0b1f8412240118f0a00429cac60900de120c1fa508180d242029c1c06f27054df6205937ca653068499452fd8e724bf20d8c5d703614bce03792f2a02b00fc80a52c982ce4b223a7c7350e9d4b0e2be92c2a5731cdc95c52ab87864aaa950c079254104160b481048d7b1ce435e4253834a094a3b0c7370ec11d9639b87648ecf1cdc3b341f3834607ca0f8c1a303e1110e1e28442839f06840e741cd834207320e4c1a10391072e0d081ca83df068c0f743e787860f9a1f6c3c307d918ee39d863a8e9b1cd43a6474b8e6a1d2a3a4c7350e910b0e0d382c2898f0f1c26341c78342071a0c6c16703191d4639a875090b30dfc42c43e987860fa21f2c3c307c9450e03d9142a70301ec9c052c587464b12060c73701814a361e1928ca467159c919539180d201bc83c538f88d20fa29c6c35f06b20c529bfc4bb09f94cfe097802ca67301ac0cd888526724cfa890c41522414de60209120a563081c958412d8bd204b290dc39f24351ee63dc835510aa1fda9b3c18501a54d8e03a822922691f763fd87dca6b3))) (q (ReplayFast.packedGroup 6 0x45c403093fb26e23da4a0b907122e2182431c81271fee01849fd925a9017160c3b24639824e3fdc8e6840d23ce3da40938ff7080e476a001cf69024e3fdc00191cd081a101c8ed91e6825300dc080c80b26c1000e8e680031ed2505c8389171024e3fdc09491e70bca4a4c87780332336040431c82dd23e63dac0e59367276e46dc1e1929725f2025c1375367824e3fdc019806127f6202a7b5c1271fee00cc9fd9417002a015c7b591b68c73049c7fb929321de00cc09491e70bca000c7b4941720e245c49fd81cd002a015c8db863923e63daea0393b68c733da43058127268e062e349842c8203466c0938ff7252643bc019812923ce17947b4860b282e41c48b886090006068403093fb1ed63d9c00b81cd05aa0b74080943f222d0406015802502021af42e3863906d60a340c580dca337049c7fb929321de00cc7b4941720e245c43048003233650ec9168275277200949b353b99ed2505c83891710c12049c7fb8061252643bc01993fb010a1e4c96a83f709d2036c9c182ed2876000c0c2814ea76f134c9dc52938252479c029942b282a47cc393919a9f6f13a417693b6825304a4877942b27c504a60948f69282e41c48b88609024e3fdc03093fb006602143ca87930636036c43381d904ea3edc16e91f30b9a18727dbc1271fee00cc92f8fb70006505c0e6801501ad04a67b4941720e245c43048003024e3fdc03093fb1ed63d9c8cd943b025243bc0198085245a1e543c9827524be036c96a8fb727060fdc17684e90e4a47cca1380252526062c0a75427a6ce505a949c015013a4a4c0e64129a856509a001cf69282e41c48b891cd0c12049c7fb806127f601dc88b91f523ce1034a1e87db03b209d406c81772882000c2788128a883049c7fb840d0c1201849fd943f810a1e4c96a8796a87b20743cb543b9ed2505c8389171222e049c7fb87ab233541c603c9070a873013c0e541ad858e06b295fc5f1257d476e34991daa3eb47d47b4543780a65052a1ac36b28671ad416154318be2015c9ef542f83e6486c9cd4fb78b9217c42f78fb7236d50b603d8303273550ae02985ef05c20732a14c05107cd509e39291f2a84b174401d54238be2015c1f651f58d2247d2a10c7ff075d507e31c8252a80716ec2d586e4a72317442fb931900754d3603091409ed33da4a019062a57f015c1f54f69a57e479c0938ff708423da28f8d39103653da68e681271fee018c8f892bf23ce17dc9fd8f69005e01448db85cf217f4d3430e4f69824e3fdc03191f127f63da485f9081103e1e6c04292bf283e1a82a0dc5cf2835507e95f91e7024e3fdc01a8037006645348db90ef0be211a41f693bb89b64f8a7b4c097024e3fdc7b48037236e02e423480ef23b53da604b8f69236e4eec8ed846901714eee0938ff700c647c495f91e70bee4fec240937307e944fe2fb8481227d3da60938ff700c64fec40592bf23ce173c0938ff700c602948f885f727f63da4042879325aa0fd41fb848709121204a0d53a380ee4e8a95fc1271fee03bc8ed80e920c650748db8037239a4eec9fd92bf009e01348a690ef0bba421c0938ff7006e4eec031880aa57f049c7fb80ef23b603a4831941d236e00dc8e693bb00c64fec04281271fee03bc8ed80e920c650748db8037282e47349dd8063012e4fec8f88f6b1ece1e543c9925f2516036c8a0917100f24f848a685dd257d50762f1842311014ea602a93a891030144440541b87a24b5c2a884b708aa506641387f6a7c3089c9f051418c064502a0bc1271fee039485f541584621794a09c2db0399503e164940ea823177496b540f8bb606ca92dc0db25aa07643cb827524b6445aa06c11b05cd502e21e863aa8130adc18b5407a0fe20229c8d391021d4eee0938ff72776100402891b6a80b01dc9b35403824e03a47fb4fb79f6e47ca9ddc1271fee0fe4203840127754fee0938ff7043e500c8f393fb23b5500e09380ef1fed5006202861ca27f44fc1fa53ffa5ae494c30e53fd80e2025c83f53fb8d3a47d201dc03b04ba4b4a9fcc041058e06ca9fbc06b05e2076a9fac5ef03994fce15b839f062d4fc62948500a7df046c90753e9826604129f2c60b0c554dbe2f281caa6334a2c431861ca553010c2ee9087058e204c3c381b2a54701bc3049140a10f133c1e8412782ae473488b8127217e4dbc83180452632421c8b88075223a02448f382292545421e2788065008a09e430492a923ce4f9440f87dd03ea421a9f2c4f107ee4f9c1fe93bba3b646dc2f18880a5531824204820725520fda98cc3f9222e13c485f80652632479c2fd83f7102e497c9f291db084a46dc40393baa7cb039c85f5319a17e10a407391da824f4dbc8318045222e01c4093809107f24fa48b8806b239a13c430483f7102e207c92f87dd03ea466c0b090ef01ea04a40bb931904ea07640fd93e5229a479c959842723e64ed48db53e9a39a01c4093907123e24dbc831804501220fe488b8f6b1ece01b4278860107ee205c40e925f10ce4fa48f3842727c246dc8a685dd00864b5c2229300a7d301c430c93e526061a849ec91b6824f4dbc831908700e207e404b91170e52479c8fa822d22e201ac17881270fb6207434891f10c061a748ed91cd27cf13c420183f6824f049c0eb536fa22e038485f936f27d207e49f391b70096058c0ae919b21de) (q (ReplayFast.packedGroup 6 0x36fa9a8c423084a08ec4758dad9b5a084c1038e949b5b3aa40fd8ecc8aa30d94137816b02d20f0c01685b10a8614c41f4847b02d605a41e1802d02ce229c497835b24a253c4a868695019a3942224c36504de544c2a181690a6205ac7098ed1089200b40d085b11d5a09740fd88eb1b5a3c2c792935107d211ec2a887d725165094a8b53518342384c1b2826f0a8614c4055892908f6108c212823a9b5b0d9413781a11d5a384c12e85430a620f2423e80ab125115460b581670c1201bc2a8444986ca09bca898ed11c2619ac0b5816707863c2c792803d0c1201bc2248ead04ba17740fd92d31b5a1f22224c5af039611247a782332a3936b606d8551a6a24dea224c1f91da23c94037860907863c2c01e8dad06ca0d6c1ff85cf2a42204440e83d125ae4b2c1fa83f70aa2112425b85750fca20bc24880c304f20a3c0588914aa4301bc304816b02ce1f6c9a0937b83b24dec72355138a8605a4298816b034600b41e185af08fa544c70995111d5a072ca8fc2252a3b03a46ed551184ba5442a8bc6931e9d544e2988543078611f485f825f0bae24b4a898e031c0e010ca8b8e0f0bf60ffca8dc2132a334c6442a55178a62150c1e1847d04be24b4a898e0308961a4c70555138786114422795131e0554563498f06aa270f0c34a8f16a17f16bc1e190bf04c25446055892ca17f380c7038df70baa072c0fc8225044e36bc70780370832018c2fd90beaa0b0d941378e1302d205ac70b950f0346541401681f9042616bc0e58df6aa1f385c70985cb06ca09bc0b4835b02d637ec148827b2a1a097c6fb92971c06381c03783ff23f154360b4816b122a244c01655058bee172c0b4816b034600b41e18e031c0e0ffc30e886125aa5412a85c25f1bed54260248daf2a0f05ac0b380e501aa37baa82ce0707fe4204a81d2511bdd54060f2823c909b159442654ff816205caa7ec1df067e08f2a7dc11b068a0592a7cc64b0cae171aa7bc3c709fd53d62f485e709b953ce3f88800a9e306940d1828e829312b41ec84348287050c0a4802ca9df12b432d856709760f54a6784dd23f64b02a76c5710e5e153c3f254eb8976137aa74c24d0529539e1e183c508e953962a5948ca9c7195432485c6a9c31b4c36c85c6a9bf16d42d486e4a9bb196c23e54db83be4c7411e835f0d220a42a6cc54f29954ede1c793b6a9af12842b794d58a9e534ea6594d1a4ba163aa67c61f0855533629d85350a01532e1bd80a902e553262b8857315a9531e8d58feb080246f2a62c3fb08263f32a61c1df05250a5e19f81e5046d0a4e14b83590525530632d8474a97f077c18c54bd8ee252e634194b8a9471c1ca5154bb83be4e369c68290a9730e9c3b354b79112503aa5ac2b3018e060aa59c6cb0d9a356aa58c2b30305526e2b0949aa95f19ac0e88399052152b630a81f0a957153441b54a989860412a53c52b0a01529603c81eea94704fc18b54a1872a15fc3ad549f8b0e4ae2a4ec5eb039551560839454a9371de4930549985be1b82985c72f0dea0acc9858758a50b030c94241c98bd60722a4bc895277152560ef8290a92707242f785eb0ea14ede2b893b690a7155c42954918d9e4932a47c1e10059523621c8454a91707a498e54898cb219342e35487871251862bb9460a90b0e243ac54839126503aa40c3790d9e1d0299dc579072a1bcc99d940ea8ff091c1d38294a8fb0f2426e547b856e0b9aa3cc53508f551de2f483ea90731f9c448478f85a61e3c41c547583ca0c4aa39c57f277151c629d847aa8df074417d524d86f249343a04183871a15e409286f703060bf4a36c7f10f81518e2b09462a8d717b41f454698c2607c2a33c683074e0a4403c8294a8cb12fc08254638eea513aa30c6f30eb1517e135945d8bd60732a2dc1b528b21d1c1365459836a0b92a2bc4bb09fd4c263ac930905f5515635f82e6a8a701e40165451810e08faa27c65d24c148469088490a89b0e543ac944ba4120602a24c57b087250f2a23c0a5288b18f413754438cea1d6a926d24d05a5510644c943f911220daa1ec75b10621242a1dc35f04d9509e1ac826ca82f154c3648740a82b15ec9dc540f8d922162a03d28d208d4fee91e8740a7db1f9c44f53e387320a529ddc6fb0eb14ee61c793b78dea1d62949d29308a54dc60868174a6cf4a4c0ba533ba47a1d62971c60f03e14a4e41387b6a4b71bac3ac47fb8ff622428fac5ef039147ce2218544a3cf138426e91db80aa4af28e6c39503061d648dbc1210dd60c5a8cdc1df051d45c63c5848ea29b1e843e1511780c2102c304808525c60fda01dc5dd00753da61078f68a1df1794831c04903953fde107803a9ed3010ca07925926c1000e8fa80028c7318240ec4127a5de1b92001c1271fee000c03191cc8007473431c914d23ce049c7fb8003005e00dc0198031236e43bc83185f127760faca1184690865000e0938ff723ce10342fd8f690f264b543cb8002a0f701e483d4003a3ce17ec0938ff7081a3da43c992d507ee13a406d93fb282e445c0019171270642141768275030a01dc99d814e800718e48a6800304464fb27b4d3fb024e02147fb46398006505c09381a90c7201e411d4639824e3fdc31c81270352000ca0b8f69012e08ec14580d69ed7174430e463981d2418a001d1cd1ed2505c31c81271fee000c8a6803520e2) (ReplayFast.packedGroup 6 0xf0c025802ca9335264928950901ce37baa84c0ed29313dbe1b2835b1edd541612e8e9caa070684024802ca933382c07092511c7d3d2e34b8f4aa723097475d4747868a08da131c263272252643a38dd6a9334e443a38deb01a5509609f81649bd71a5c6f5539184c63dcc70780e91bad3dde10d8eea9ee71a640694f6f8522544a796c151062d3bce34780d29c3b047c0b2486f81ca38fa131c2630e8e38746d7426384c621bc20680e91c0d21be43780d29bc716ec334486f8d3637aa3e6c2132849098e069816902d6098c3e68daf1b964a5c6df821327221e666ef868d1bd51d1e074886e84c7034c1e487290e461c743a3821f04c51d1e298853f1b8e378c6f58de70bce1e6435887472932137a131c0d30e52098ca81925f10c644f438e8723079214c429f8f6f09ba53d426f8f2d1ee63ddc77986b10e8e52627b7c0d31ede3cb6346950484c700dc38e87230b9e1e5492f83d10992098c2fd8f2c9edf3dcc7bb87991edd541e03183f6aa0b03a47105503843e00dc403950301d237faa81c0e91be20554042805f1be94d3631992ec9e5b3cc479a87991e5944861e18430a17f13c44f850b982d205ac4f689f100593b560b4816b0b8242e2732c46707d1246603182150109220e104808488df05a40b5846e8b4f1e1c2d3444981562fb2069c0d31c2603849288e4681a711241b2826f0a8614c429f80d30f9a220c48c804b0092011c23e84df1cca42fc1e9934d08523c1c76a8efea17f09842288bfb2a0603849288e249ccb14fc298804b008e137c2a1847d0092220c130912108a22feca8190bf1cc9540e1b0810d177a4d460b182e2a243012c1e99121269b03b478151219dfe545476ac5d7042617ec2048ed4a17f150c29883c907fa11f45f64ed5a63206c248cc44901a61f341b2826f123138760768dd29233220c92880e11b65220e01785430a6236bc0258049008e11f4701950b1bee37c44418e0f0d2654746f88e030a6214fc26f84cf17f5220e10988550fa22044890486f81de382a3e6c0e92a0d1aa614580dc8ce721bc40892d687a70f4c02b804b1b7d0f4e6e580491d39034e1b2835b01a6494414a40d387a61f340b5816701c219cc0698db28ce703a41e9c7cd06ca09bc22483d31daa542c29885390a8614fc441802f1bee36bc2eb821125a61f2406d90bf0ce64d346fd46738c5a37dc2eb802f04224b4c94588630f92066400c801b26a2383c307822b24fa19cc70183bb12321dfc35486250b8d24663008e068ce737fc6fb81990032006c1b080550bc637c417185c7058e1aa448c8ba30efe17fc3398e1d0dfe2f229a8c5f70842187285fc36504de05ac0b3952716151f361b2826f08920f4c76a950b0f9a37dc85f81f9042607ec7078e6b1bf542fea898def04fe022c58547cd8a62150c224804b08fa0d9413783d31daa542c0b58167217e4d440d887cd10da4d6c07080d31c6d4d46025816b02ce3a742288bab04fe034c71550bf809607e49a88e9d08a22eac13d90bf1d294d460fc804b042607ec9a884511e0e39ac761535185462eaa76ad50b0a8614c470b8eb126a2540c6ef804b08fa3c3c2288b15042607ec76a550381d2385a9a8ce1701d2022c6ef43d3889201241e98e1701d2377a76aced51ea639ae30781f287a714c42a1816b02d24a5c23e844900920d9413783d32a1205ac0b382611cd611445d590bf01ba549285fcbab0a720d6c0f986150ed2300c33a8bf887a7014c024816b02d24a5c01781bb2a120f4c735c0e91b950f4e13084510baa4d6c5d58bbd10de09ec40892d707a6043472d8db7044e1064735444986ca09bc2a1816906b614c40b584492a0606840d4929726a200b423e95052a3e098485f8e171c06381c6fd950f052209ec70782330c5236bc2008958aa3f14c42a1847d06ca0d6c7098f5f2a3e0a44768827b2a2f02c44af426384c64c0aa82c36504de540c0b581690a62150c94b847d2a4254ac1b2826f0a62150c0b581692a064a5c23e81a1005a06a4224835b217e0a44a8b550388920d94137816906b605aca81950b2a4254a414881a3005a0f0ca95951d01565414707869d1c4154ae0558e12aa53542c0b581672a1a545c7af827f01a6391aa8bd50d02d6059c06e816902d654940d1802d0786545aa93c27f01ba37baa85d5272a16384aa81c44906ca09bc2a1816906b614c40b5847d078600b40d182912a265494a8695272a06384aa93c25d04c23ab2a92d52504fe09e476a55258a8614e4298853f1c5e09ec948551382d6059c06e55039bf637bc6fb827904be54329a8c16902d64d422a8c1fb22551126224836504de544c2a181690a6205ac2a8825f04c237dc0d09297005a11f470395252a3a382c50184832a055496130816b02d2097c6fb92970a62150c23e8dfb06ca0d6c928828f1bde549413c864312bd54966fd836506b614c41478def04f21a549308970a6a3072c0d085af005915461b2826f2a2611242a885310a8611f49289350aa470e1c1d7552182d205ac494892d00595476a8e844f0896380aa8ece0b08a23c0a9a8c36502d20d6c0b58167051e5434a8b802d125e229c9a88928aa2f059c499892d11564d460668e3708a237ba2a8c36504de544c2a181690a6205ac1e19297005a24bc2a8935108f624a424d80ab1c154dee9bd81fb0422370a9bdce95040a)))) (q (q (ReplayFast.packedGroup 6 0x2440388e3309fe3b8c27886091d120f4c0968ee71bfe100c89d4e899cba14c429f84df1dbe133c1fe8d569c8f391c737c013008a00ea723ce6f02c63bac0fc8e4704063b32737c16303f2391c10e82071d7d391e0d180752a1200ec6ed8e13885602426edc46d25fd36b6141848b22662a6a434c4d318cd219632f80b681a736b47098f3f10ca376c79284291e9e17ec1fc80d310124b543cb8e890e52056c77740d39b5a384c79f88651bb610a47a78e471e16034c75685dd00860fe48438e6f02c23bca432cf2500c6391c78580d31d5a010c6d683f90a7214fc4328e8909fe21a4108808490d336b403f8e4708623c9478580d31d5a177402183f90a621e543c9925f25aa4e141e8937d0f2e3d8c2648f670c02178435890171ebe1b7c3af926090cb36b403f8e47086221940698ead03fe085476893811ddd219679280631c8e3c2c0698ead0bba010c6d683f902a239bc843886510d1034e7a98013009e034a7a9ce131e7e36b40b584ad0172098a779c7291ddd176e2ed82cd23e136b66d68f0b1c8f384c79f8f0704c536b67798dad00f201d472380e51bb536b67798f731bb600dc7688ddb1e4a08146d68e8900ee3d4a7b9ced11ee63bcc1b2853906b614fc03880731c8e0a3c7928e8909fe09e42788c529ee70ff47924ef381a63bcc7924f0780a211a497f4ef39e0e3d3c7098f3f217211a478583ff06ca14e429f816b1ee6376c02280b702ae09b474484ff217e3bca85cc36502d602e405e804f04d93c1e7838ddb1ee749447a9c0e51c8d3c1e78380d31e1f01140484f0786ca05ac119803b04da011405b4e139e1e3c1c709849506ca3c8613685430a6205ac05e80b700a211d2787cf071c2612542a181690a6205ac0278f0f1e42039c7234f2180e203bc6ed4f0fa52e11d497f4f079e0e03ac6ed4f0781c6391c052807101a53bce0b4816b2a053a6616d84e09d1f15fc0c04e558b96083430e4e2780e24942710c55b06fe1d0a70bc1250df63a3a6fdc371258637de90683ae9beb156c3a14df182ce065a6f7c205043e3b326e5c7bb11261d0a6ddc343076d36de1d581969b5f0c4c10182f1164925f6937810e92b7119c13747ab8d1e0a52131c2630f5603840728dae8f57098c01d895b1b5e37bc03c80771c0e37ec6fa820512fa37fc20587aa92fb25f46d6c4f1222d25f6019815f1be1256e13180e91b6603a4131803b1b9e01e46e1860903360ef403b8dbb01da374c02d85390a7e13fc4ad815f1b6e03d401c897d1b5a1f5c05387809b5b059c0ec827501b125f61318dc30076004c1b281f926f6081c6eb936f0d3209ba4adc0e904c636ec2788dc30c1203b46e9803b00b60d941ad83611b8e0c4c17881f50fb602a4055881d17aa33c41fb826f07fa119c6e54263807601cc03a807104c6256c278816302ba25f40708e331c5e4e54712497d9bfe37ec9ca8df090f3182443c495b9c2e381a131cdf501c2389a023ca9f01922bba01dd49904c600ec06983d3011e011a01dc0d304c652641e9804706ca00ec13581b708de06e40d08ed512b6194c2e3822f046608940da853906b60d8429f816702ae057493a8dad062613fc4f588c312fa267485c810d024a395201dc0d304c652641e9804702d205ac01d81a100920894119822f005a14e41ad83610a7e059c0ab8dad062613fc49388c3133a42e405481251be900ee6fb895b088a034c131949907a6011c0fc80e11c42399401d92511c6d39969288e2a8077010c2ee9259007538866fb80e101a6098ca4c83d324a238dc1fe8e3a9bef034c131949907a6011c7018df71c42380c0fc816302ba37fc9548df09c430ff4703495b81a6098ca4c83d3008e022c4ad4dad9c4210546d64e219dfe10247834dad87fa3c824adc0d329321a646d6816b02d2256c01680d304c652641e980471c421a3c34d8e65044a4e4405595209ccb0d941ad82912a265494a8b950c9c4336b40b5816912b600b4069826329320f4c023836506b609ac1128e651c423bfc761868f05223c3ca89827b1cc238da732c68f1e423b341b2835b05223d4ca89827b1c86398624589609c430d941ad868f0522544ca92895907fe385e0708e3a9b5b034c131949907a6011c0fc8e0707a6380c3478e170d32180470783ff0b9e187443092d50f2e055c6fa495b81a652641b2835b0342068c135868f0d360a44a8995252a1a256c0588e2087a717a402584251cc9011e7b98365008e06840d1826b1b5a23ac1e9825d24a2068c6fd835b29e237bc13c88ee87a706840548df6808f3a641b282632a2a01241358ef307a6011c01793511be239843e684150fa202ac4089410a6a314fc298804709be01249a89505082a133c0468b70a6a30d8458c810d26a22c321e9c047009201fc298853f07a637dc72b84df099e02a458c4e9984c654540248ef3043a084c0b18e98aa2b3bcc131816902d600b4a8a821d0a7214c429f815d02ae058c26f8e5d09fe39fc76f8ee3099e13c45185515a932098c0488167114a12b44809251120602ac0638dee9de754547799498aa2b3dcc707951524a23dcc7a9836506b60a54721827f1ee63d4c707826306ca544c0f98e431e4211bc245804904d63aa412e8bacaa2b0d941ad82912a2603847214f739ee65262a87c5fb2605496692c92d6aa1702ac58a5505aa0a380aa84c16902d6) (q (ReplayFast.packedGroup 6 0x3d3e2b38f4ea4230e641db479587fe1e526d9c6091b6536ae1128daa9cab17f472a488380c2220a48cc40b123144fe202913ea3f317eca005069882241a28f8c411250146761d194a2852f021c14b519b893253928a2c56729b944ee2bf944c88ff108423f41ad807e06b2899c06d27cd445e02193eaa10f010484344b9878212e215ac19f05691f7e0cf87de8f0b06743c2443b877e10ea122c19d04893cfe1bd8f3e9e4b15fc7924eff871e3bfa877c37f1d1142fe02194108c7301bc31c50858aa652027ccc41727093dde103934090bb01b442e47af8916180413f87ae9ee71c748ce4e378bd638da7b7c05727ad3d9e11990ee9ec7109c9534f5f80ae4ca27a9c39d257245143b24f4f88ce49827a5c395241622542bf8f2502fe1bac09085009e870e9c34381e324953cfe2ac94fe9e7715641d7922929fd3ca6946812d04d53c961ca87589e3b0dfc2ad87b3111205c4a2a88589e17046c36d82e69e0f077c98e4eff8aee4eea779c58307461d92777c55f095e166a775c55529953b9e2bf920b112a05fc17a87589cb7156472d4ee39da2171c39c82bb24313b7e15c8eb09da3078c340924a92fb0b8c34b8eba812b1dcc95c4039812a00e44be4ecda55e1d62763c39f23353b0e2c583a90ec93afe09b83a106253aee1af8eb5836a09b2758c291052a025ca294eada8760b9274ec373282d3a262ad81729ccb0ea41ce83a7187a2b1c7448d131a1a4b0c3df87b31d3a151c2af85611cc93a761ce83a9158e0e9c61e8d0d25861efc3d98e891a26160c3b88e9d0b3612bc685829f0ab22f740b9946306fe345274ec0a51d393aa61ac8ea18cbe09ba74ec39d07522b1c1d38c3d1a1a4b0c3df87e91d12344c1d18cd506b20a8c14f8b5d17ba489ca31826b192634540d482b306f20c9436582d09d2b02ac6854e8987520e749524e6f8cce1d3a732cd151a160dfc72dc0ab02e5395e1d386830ec539262be87650ec20e0433592110301390e1d493989c6f013c13481ce9bbf088c89a4ddb8bce4d323cac0370e67173c2fd80850f2a1e4c92f92d507a21434a8347318e621ccc3bf4dcf80c242126d9c79726da4fda6d5c0750c2a50c243ec87d043e0814846487d9f36081c7d248659f3607ec7cc479982d205ac71b41d9a4fe0762069c8c3018e279a006c00d1b56034c6e987990f57039c6d940d381a61e641b2835b0f56034c34c88650346376c0068dab0f3236cc1318dd71cde377c13f8dcf02d205ac204848b12c2313c0168051086121960068dab0f3236cc43280d31b86019c6e78e431bae102443e868f1bbd390e34c80d29c7f173c20a91f89bb7098c06980131bb51e6613180d324a2004c6ed800d1b5649446e780791b8621940698dd30806420c3cc4e3b9c763c742078efe9c770ff42018f029c67058c11c4e2f80de21f26d5c26301a601146d54e2b808617749694dab82d602dc437c65f0171003600680d304c6376c72146a980f24bea244c0ef10dd00be01192f4801b004c01d804f00a200bc006886501a60d941ad8e2f0c1e38fc72b8dab052a07cc1158e3b00c638cc24486a9010a38943c992d51c551226009803b009a1222719c0e51c653896712934b0fa138ee0728e3a9c7f003434580d29c5f38fc069800d0d16004c7b780e51c5d38fe069800d10ca395c34c868b03a2004c7b780e51c7638fc8418e489caf004c01d80510d32395c20084131e39395e77f84071e05390e00680d301de3d2a712c5dd27f100360698263001a0fe40968e25081a106477f4e378342013c016400d801a389613181671c4a004c07292fb1c85389606980ef1bb63cea354c0e51c6d12260728e2480bb17f430e400d84c61224006802f006e00d401980ef01a605ac74480bf04d23a7472b85e907da136c72d400d80fe2194069816b00ba03bc05c8ddb016e1aa412a826910263a5400646a9888a39ec744405d81a6219400986a9017a111402e925f1cf603bc74446a9809e004c432825500ba4a2c42a80e51cc901769c5816b02ce018c030805d1d8e1aa471d4e958f0e2152244c26301a6150c29c85310a7e03940778e9509124a447a18ddb1b57004c92844898bf6219406984891d124bfc05e802f00a2013c12a8e9d0ba25462244c5fb00c602944328167006e44f42e7886310c2497c96a92d707ea0fdc2228489090e4bfca0d801325f636aa74ac86501a63ca478e846d1bb63c1c05e802f009e3bfc12a8ea1227a4a3c42a4e8988da11c47814e7f913e51ca73dc5cf25ad38ae71590811d6139be34780d29bd71c1c2834dbf88ce4a32432c0d303f237ac4328dbf1bfe00ec6f780791cdd36fe10f82111d5121966f5886503f2098c6eb8dff042636fa737cdeb043e03947214e5d843e3dda6f5cdeb03f2098c6ffc04f1bfd37ae4328deb04221a5c75d4e5b8e463ad2723ce471bae370c1058dc69c8f391c775820d1d7d391e11082091d9937fe2f58269039521960ab815d1c8e39bc0b181f91bfe39ec2138e5b00ea05ac01d886525fd396e29c853f09fe3974101853f0a62137c0b4816b1cb63b1c7448ec29cf707e40b18e6f1bfe447410185df03f2083c74a81cb04d2098a72ec2031cf537fe72e911d1bfe3afa72ece5d1cfe05a429c85310a7e05ac21384df1dbe13fc7718e89899e13c45188a2f011200b26ffce7f00d6066c72e85390a7e) (ReplayFast.packedGroup 6 0x4d52a23c8890f66156c78e90ef0e860d7ca23553b8d7e2162a40d5472a760adc1b982a50ab65454ad79459020e1afca4055b58e76092c1b5553baa76551aad9d5211d1d56c6a398a8aaa5f15fca97533f818a2c1a09ac135267d56be0da873f05c6224475d878d0cbe564a1a9c55b06a556b603880908e7f06d439f55ab8c3208f2ac4c2bb05c554eea9d82a51872156c1b98329075e0d4e3ff83532b1156a61b582e303824be2ad3d329176504be0979464ab4b10348c455a389661a8a39fc2e305d63aec35f873e90e306d411c478594e656845cb46c7814a4a6a1a9c7ff11121ecc12a885921de396c1a986c7014e18bc3c288710c8d0d4e3ff87fd0e5a3c7415884e685030d4c14082faab3f0e440c0558991121d0aab3c16905724862aaac55b06fe5206acc8170a8430344ab34e898382045c17547fba2d24444178919288ab214c3fd9480815b508422a8e89015a2f9a9a0d55517cd115622a8e8926825624abd959eab4303141c893f6aae33afc09b957103e5567e15b959d832e0e8c39b81671d7e04dc1b58e430492566e03c80d6ab13508422a8e892b124d02accd24510b156266948cdf25222d9c39b832b2b322b440639539074e1a0c123958928fe519c95692510b0e486469b82b1030556662c583a92b321a0cac492acab334a44a9c55978546311aa10c4551d125084aa392912a2956161999584ab2b396c67955939cb63182ac8c4ad20f9563e0e09300ab1b0f54a75558b9e3a1efaac0c07b03e5554eaa987beaaf31b7c1735421ab024d0422a8e892842065aaa5cac119f615f4560954b030150863419411074e0aacac4953317ae18a40479565065208f4a1095430c2a11149a886b12af15626123924b0c2a4a44aa655878d06091ca3f946725f648dc913863d0cbe2e04a938b890ab61edc055882728a956161948b56ab070d7c1485581a6821154744957b2a665236314948caaff0f5423c557d85d63dbc271557b856e1a0c1d38737048e4864a3f946724a1483690681808e7f18f439f54818aae190ca405579874e1cdc49e894117fe556ca7c956b27cd55de2699358aaeb4bec913557386be0b5c135488b83ee222cab8c0791c8555be83d888b00f60632ab6c3d7085555ae1af8365279155a61af82e4aacf033c0165565837a023c11f5563822200b2ab0c2bb0d79557e15d955d85ca0b9c02981caaab724f44a085c6aab3091c9258295246e09b40d1809700f242e40da81c127be48642db9541857200b2a8fd21924720aec2e344559d124d04a8f954108aa372aa00c56307aa4e1426e4dcb97ce0a7c62340ad815a347c1be9400815b155c32180ac88ab2f9c22a863d111f0df42ad8dcb265102b60568853111e209caabd4551a5111565f3837d08aa347ca00c55b26521eec4498741282e1afc9a88d3088ab0df42ab8643015a1d0c447882708aa5004aaac2a916cd115624a8455087234a2aa9c7b32651537638294dcaaa30934016554f83c203441494d759aea214c606554d852254d414a53c9a4724f241b5554b99f6031c5605549870e0e0c5605547854a0aac5d95545809e4dbaa9dc3852a75550674483452a8150861b98bd717fe0e0c9f59420aa870dcc5eb8c0d070648ac74e5541a6823a24a8f9532aa6b01e49cd5533855a0aac58e551faa3e550431e95350d1a54ccaa155358c7a54d40609543a43e51fca9f4271848209c2aa0d51f1bbe54fe62382a32a1954f60da823aaa73311c1518b66aa3f54e4a8f553b870630e2a9cc63d2a7254cc90f834528fe5452a99c0c10d2e1a6ca99521f8e6e03641d38247243e519c97d55398d065472a9bc1591c8554d6347868b2a67058c219553185760daaa97c0c5030154b672d8d74aa5716b42d48710a54f4a9c174552986d648e412585c6aa43548463580c71541549e72d8b80aa4b070c1395521818a032457846e98dd22e22a8fcddf2a3b0d14a8a4ddf8e6e0e9c34182472496519c13682d51bbe486429c8768aa3310e4064849b0aea1242a8bc05107d9545615682a51665544e35b85c6aa1b0d145b3550980e2390aa82c07503dd487e123800d243e09aaa81c3d508e9094e04e8252a9ff031c2be8180a9cb0f5427154a384da526616a836aa823162c1d48768a7af1a1c2e34e89a682333c64e8e89282218f41b9865f196e155c3a18893100a4f5c1d3868324965264a5154dd8dfe171a744cc9d199e4d049eb94110d060e9c1b9924b2932528c3ff87b31112505c6618e5b196e12b41ea8479014a3a22a4cc33306525262a51c3af07060ab4a4ccc8f03be2d12a46c1df011e08f2a40c0ad28ab126ca4654538496502aa26c383245550c640283aea837216408386bf09c550461558bc4a8031a0c9fcc6290d414fde2bc8180a7d71ecc72d53e78d0a502a9ebc2a518514d069a08cd0a7770e841b55399836a3aec1715395849618ea9a0cda91a7e0dcc9a093990ffe4e5415682ab173e306c948c62925214e6631e8d3f06e622246fa5395863e0ebc1568383173e0cdc6845391824a4e2e2bc817ea6a30f549a853858a7611d29a8c11b09c54d2e0f18238a6834aa469f53298ab6532a97ad26f0d3d4abe15b8137062d4aa615682a505562e7c6408c1b036a49fa953c35f04e14a46047928f836a08fa940c1c324ff091c136526f8cfa1a042e35259855a2e7a3ecc72f0fb1))) (q (ReplayFast.packedGroup 6 0xa3c309961580ea4e6a936d2810cfa1a04b0a926e9e5b586c6d481b524da0adc171960b1a7a0e5c9388b052b0a31fc062913b0dd63cb2b0dd26d2c1634f41cb96198ee60edab0bc15d05c549b69388b051a0e49b4b0956158e72547ab09cda90dea44ecb08c0c71b2549b65828d07071a5844b05926cac232c140da960b1a7a0edc1ab8359073a0e6417192271b5231fc08380a52a5e1efc08d87b31b3a15540b75271ac1649c2b07c7b302dd5836940864d1dc5582e1d58352ac134824a505475a5f2051e0a39474abef0e9cafb5607899a45f2940c659250158161d286832a925532b01c14b062d57ae2ab844f0e85579e0ab84feab7b52b40f7807b0a053efe7df82011fe956161cf8247036a0cdc0ef826d24961a2c11c5559820e580a445c58b0752222aa21c3730e814aa638387689e172a2ca978bb29dbf091c32e875105ba09b21a9d5eb25520d4c76f82ab2a8e54cc1a283710712510c5ff8e5b0f661ffc1d7832917ae0adca468f071e162fcc09f8c0d0a16304aa21c345127a25042b387ed0ea21b6c36986d924de510c15b839f1e0e077ca618137062a030c54586eb2275510e1b8838917ae0ca41d787fd0ffe22543d99442a8b71bac7925443a8865814a6586f50eb251462bd8c089dbf57ac9548389055a3b7c18f83452a2a091c32e837104da0ebc16e87ff24661ecca934edf855a57ac39a92a906a6197476f8e6f0e96579caf286d30db22434484926f2bb2556276fc65d055a1cd41c48edf2bca54545c08247246e0dc472d826d009e4bfc3d9921b0ffe56f276fc65d054a48cc76f81b52bfe57e413682e328b602d405981a5049604444b794e1005a1884a284edfa4661b6436986db0cba0ab41c49515121a24245c88247246e49bc1b88555281609b4052804f1dbe05cca7087b10f6622543ff9461075e2e5cac2813f03d64c72b02c51f0aaa1d6437a8cfeac0702940b65601a71254baaffc65d1d7557f614087568c97192ca0555fb82360baa06fc0df1fad57e60da8272abd70d4caf592a90ea61df41a98df106e20a9463f95f91a0e0adc19c921b1dfa0ccc0cb954b173957e61c483290dea0ebc3fe88950eb215ec6c946878d0e4ab2afbc6870d0a547aafac65f04e557ce84f94a522b157c61cf8167026e3afc1b582851c85516e123945aabdf4e2472d47858f0a2ccaaf6d2232569576e9c494feab9f06ec171556f83760baaaa4c3a70d0e0a44a8ec6152821510e5eb8eeb19fd222e445956f28214aa61a9959d25520ce4a21951d2a9257b2acec7370e6a36a2a8ed54728864aa415b959d0e6a1974af0874b2bca1b4c36c951cab3b0d4c95482b72b3a36a2a21d2a906a64c54a2195492bd61dacae7554b83be3afaaa4cdf1243554760cb8167026e3afc1d0836b062e1854125802f03e54aa61a9951d2552341c68483710d061dac06095e12a9256549c4954aa55354741a995db255257b6ae7873f032d57a604784b2aaeb482ca7f52a9aaea4aa46d45575848e1cfc341925b28ce55d4a3f55db870654741a9837106520ebc3ff87b31cb657a4aed876b2bd70aac60c55e9848e0ab4af4876b2553197495455e99b022e7432f8eb4abcf0a94a8a954718fe5784af2c1b50cba4c1475d95e3822e0b8aaf0c65b0e9d577e32f826caa3b5474aa355dd86e2396aaedcda91836360c32d8eeb0ace367c36d8750aa3b0d4ca218197054a32044b5896f18fe030432e874b0cf619fca70544386a60a94640876b18fd487e2bd944286a7487c1a9831f06e60e241d787ff068a54741b995872a6557661d28196abaf2d5ca0a8b88a43f0d4c1a2953306a60d14aeb92591bbf1a0c6ef95d928fe18f490f55d9874a091c3419467282244d492555d7aa3a0d4aae6c38729fd56c6a1888a0aa8756c45eb5481827a140a76fc35706be3b7a1a9c353290257341c49543056e0e7c155953303be3c1c18a8ebf02421bac545857f2b934cc479251b79e4a46dc0bf5543832e0d4cae682ab17ae0e241b995430f661ffc19483aeaa8752041a995cd2b920aac3a990ef01c203a4aa155d5a57e574e295853b08f9550e5eb893d12821cf43be8329213e550c7eb95cb01165082ae8c3a525915736a4095c92b9a0adc0ef8ebf032d57361a995cd2b9f0aac60d55cda90257241a982ab032e2f5c1c1893d12821a0c1d383732a9e0ca4aa183af0ffe222442c86bf266b4cd4ae5942129d200b2ae5c11b057204baae4c3532a65571e0ab8e42ab8b055c7218196ab87069caa0525b848e0e9c3418e572a9a1854925473f8d0603021a9c73f29020ab41c4837306a60adc92d81b503be3c1c1718153046d496e1cf82b7048e561c44c87bf24b629ccae0d4a1250a3a3a92dc39f026e496c5c44353848e0dcc1a981b5244e09b4052863d2b6f156cadb55bf8f1a43ba1a9c38904ea0dcc1a995bdab0a0eba92dc3170af6496aaddc45122ed56e605295b78e864914877558791121ecc2ad90ef24861d0aabdc52928f11cfe1b9873f0ab64aa431e865f0e86360c448878d1cb51cfea40824706e61cdc1d3868328fe559c92581a3055a55ec39f958711220e0caa4878d13522d5caca9421016a489aac3c24706e61cfc44888930f1a20141d79585244e0294877473f8e7e561aad7c65f26011cfe34183a7249651fc39b824702ce504490c86152a9a1cfc9138ebb0cbe) (q (ReplayFast.packedGroup 6 0x1d1489d446f86fe396a056c46f2c1602b41c08399074e0e94568839f19be34fc3a2861a92fb086c10f820522a51d160638d2888df11bc1a2897c88df02b41ab897d036a516417186bf2c1602b4237839d06b23cb408d8e271a621eec2a9837f11261d1431e826c92fb582c056846f073a2d9cb0580ad08de0e74acb446f815a582c237897d267e0c041a28cdf226e07bc03d8d3f0a061df469b86f523a613c488d533f815a0d5c796933f036a5164a90c2e3295b389c3dd88932a754cfeb05846f2a7139fe379913a9c4f041c6efc37f242d25f6b05846f2a7e11bcb0594ad2a7111be05683b1015a0e5c237835906ae25f40da922704da0b8c32f93a1003a49f40ae860f047d25f60568f2d07360e041ac8e7f054629cc5cf96011c4d11be056835708de02b41cd839707020d64796897d18722b04684952f0f7e1ecc1bf90ef1bbe565273fcc81154239fc8acc7b1241656ca73fc37f21de377cac94e2786fe43bca938ddf814a3a824bec0ad07360ecc1c083571e5a25f46ef8e271cfe4cfc6404e7f815a0ecc73f832b22b139fe056839b07020d5c79681d3154215fcb098f1d05f25482713d0910406427a6efcddf054632026efc0c3015a0ecc1cd83971bbe0cacaf94ddf8186074cb1a8aa092fb2ccc5398b9f2b1654ba3d5d63714e511be0da9617046d02b6b05846f0f5602b471389d1139a25f46ef4e27815a0ce4b06461b9cfe3a3a056d5f72c161eac4e689d108de561c39b80ad03d25672056c46f2b0e1a0c2378247052a1eacb058cdf1e5a57dcac38e270ea627344e882c5015a25f46898b672a9a020c30d92310c1e0cac7e84e27ac62389a73fc7c51cfd561e3d5960b2bee27344e8846f2c1a0adc0f481eb03be5674ac38b67262a070cb17962cac1b1eacb058d3f08de3cb466f8d290af658e444c93b8abef1eac0cb960b0f5627444e6846f2496059c9365331872a15fc99894a08f570d0c79696310f5528960ae823e92fb091c0da826d0c7a0034b0648dd8de6340a3d5c18f08de0edc4be81a31e5a1eac0f481eb25021dccac388dd14b228941ca857f2bed561eace87390e76171a3d5c46f031e0edc79687ab0ee62c1c68495871b2957de06396390f7e060272ece5d1bae08746e347ab9e5a11bc0c783b72bee25f40d182472c7a008c03c8075052a1a4434a926d1cba1eac6e9563da7361a0430a860f2622030c97d92370d36197cb1e8af115d2126c8eb563d872a3a3cb1c87bea85f14fc29c84fe9c8f22643ac4e2782ce091c39b9549243650bca9a807b1c8525f61a1897c94ab0ffc7f1497d876e25f423783b7031e091c147924b1c4e2954011802100e21dcc348926d1c8e2e7aafbca7316ae2e24ac3c38d06fe53fcac387be94ab57dc9288a54abef091c39b80d524a24bec014826b038657da713c247051e492cb0488d911ba29cc348926d1c4e391ab04c3952c1158e61bf9586aa1b0adc1894a5594b22954936446fac1658e462382a32c1658e4a86846eaa1301cca845639868611baadfc0a52b7d56de21884b2ab6b0dfcadb496bab3243ba445c8930e8921be437826a8f0b221c44a8efe88df582c23787852a72222c0f38197056e059cada9459036a582c4e689d112d604dc11f963d062d222e23781972c1611bc6238cdf0f0a54e40da888b12d634fc11f860f24fa01e403d818d0b1234a469b80c90df61df438790c4ab73055c11b47858f0a52b60da823712d706d4796815d2b720b8a3c2d60b2a7211be796963112d63cb40c7846e8dd3372410e8dd888df0edca5682b708de0c5c37586e915423c7444c8f250ee63202374c3b7295a0adc237831705461bac15b87850dd229cc383913b173d11be15b812100f6054409f813103e60b8c3c285b703824be4237836b0e6e0a8c5508c7919023c742bc83952a431efc0bf54ada95a5294b1c8b3318720cac3b9909d99021bd4a90909cac7f1b7c172496b876e25ac4bec1b5046e25f411c563d8d6217842e35631836a0dfcadc945905c61afc0838859248a485aadcc55b06fe0d7c75d92270c7a56e24bec1b502ba25f2ad4c6210b8d25ae7969631056e0c5418986eb2c7a063c550896f12d60adc09d815102620b8c78e81c1113200b4792816b19021cdcad4563dac623cb40c782b7062604fc1518785ab161e12b1dc60d0ed158c6796818f076e58ec61c8aa10ee6320437a94732c6244eab1dc18f076e58e61518b570dd229cc3b99637973e58d637a913aac67063c06c5631913203847e4c7b321dd3efe7df8fc8ac5f070c2f082e4ac5b3bf47ae82171d79037e06f903eac571834386548386fe485c3dd9482ac47131c2a256218af20e5477f81252661584e3ac8f1d1131511e1bf9446a4e301141354f2dac1634f41a18f2d173a294c527960b1a7a584c1cb92712c4207a40f5959d0e721cec94085c6ab3b486cab3816b001a098c016863d016a42e2938d60b1a7a584c1cb83b7056e49c458283152c46567463f56238dd6091c925828f0ebe030c89d8da8ab3b584c15b960b1a7a0e5c18a86eb062649c45828a53018a44ecace8151026204ec17196232c531e64131562386d656a408b92f8ac13091c147924b018619acb048e8eac27582c69e8f2d24e22c14b118d072c26589e1cc9618ac4b183c1485623973a58861518c7eac3f51a4a568762ac3b01d49e6561b852a) (ReplayFast.packedGroup 6 0x28940c78d75050e2c14b0892e8850f098c7858399076e1eac1439531260e3e3ca47903c9f1f1c6c38b9038850f0d7c14382e702ba08f26bad5cf01ce41623d5cb9f2bae576c9944285a01e0aa47c88f0b07320edc3b98a25015a063c7c7945101861eac9748d75111e4ca431e825f0f76224c142839905221c6c38b901b044e40e26bacf0b07320edc3b982a9031e030c3d580ad111e4ca431e87bb1126408c142c35f2ad20a1417381bb037a057408d823d0c521a741f584790d9235d2811c2631e160e64a98829103c61c3481e888f04be408c113948f8e4a417aa28c39929e20a5414994e906be0b9c08381170222046ca288a53291e2e72a28d28703c200b4a418a36a50f1b245c84f8f85523c2c1cc96452b9e030c072829505263e3c1129568a01f02b47858399076e1dcc60c837f250e403c3d8817301c259040c79594a01f0e641db8773183651445eb4f919e160e641db8773144a098c35f95892c8e3e4434a868d2636000c12f82612046387c82d82d901ce0dac144900ea92f15eca4b4f919e160e641db87730d7e56240c795cf018603847c855cfab324ba6aec8d069f23063c7858399076e1afc3b9958905525914b238a2529e20a54149835f049e078c7c882e302ba046c11f962f0d3a4ba482d4f918d7e0aa4b2296470bde0894acc8a531a0e171caec86b101ca3e42ac4c0ad1832306c5eb8859110e514644a945127712896af280ad1e160e641db95892b9e4c9c05b963d29e200a40b5824d29d254c4348926f037a289417555318e7254c2ae7c04d009e0baaac4c0a51e1602b435f964312d6591cae796492b11573e1af824d016e0134ae75589817a0e641db9619047e08dc34b86210c4a1a440d1829528164c9c00d804d2b12171ab0cc39903420b642f781bb264e02dc14a802902d65864937564987320edc022815d02ae4c9c05b824d29d20a3c34a868d044a0b8c15d93070a06000c12f8504ac8f566468386f51b5125ae4b58c18ac873c2c1cc80ad2c7a004c026804f05c60d7c0c79642ac8b56645ce56439e160e6497d963a8f571eac5ab5641983658d45eb563bac760a52b1ed327016e007412694e92c770a3ca0fc61327354a562b19294813b0274a0f4f0b815a551c1a18f0aac6f1b043bf56318f66532ab17c6b1248e1b7ab16ca0d142200b2a1cd61328720b8a8dbc57f072a46dab0cc73906d546de9058895236d584e17185ef05cd051e1d08146a7770adc9dd435586aa54baaa3d5471b950d563e28354ac170b942f5955cac030df4a0b55fd913e1d72ad3c5672b4d3c2eafe8f0b2c0157f67859612ab4f196c3a85159912a3c92785d5fd053e5794afe95a722b21ddc3a685470e9618f4af080ad18360e4cb0587bf031e3c2ab05c0ad17fe02ac4129455181157f6ad391590eee1d342a3874b0c7a578442680ad17663184054952d0f6e209ca2a8c6aaadf045cab7559d811e18a411e5159ac164562ac5c38b112a1fbcafe84e6a2b302b48ac8dcaaa87041c08d948318194566af29159031e567414f80ad2b160adcaa15159815a063c8ac561386a6311ab00c29f015a0d4c5f355a7ab4e5802b06c013264d580e90a8858ac0302b41a98dcaabff0adcb0155f78ac611d2ad9c58902960632ad3c18f2b4e57dc14f95b2aa5b0dec775952cab6757dc36d8c7322363bac3d8920b154232041ca95b2abef5794056877717662a2c1c883b7072e550aaf9c6150e19569e0c795a6abb71e3444f55c9856e4672ad3d5a72bca5674aed82b72b915666acc9328abcb0e74b0c55dbab4e02b4ace829f2a8557666d496351609550e60d8f0b2412550aae4c29f2b1702b460c8c1b2b163c2aad3c6bf015a569a445c7bb1115569e63f95992b4d56761c88393160d565e9208502ab2b02a4545464b8cf6192aac9c38d2bb5555e29484deaa7f14f429784dea2b33204550839522b154ee3d88393241654ba8accc7f19022a848ac95a6aa4f197493f548b8b16488aa3ac60b2c751d1691483ae8c3718f4aab40ad8c3606d4056948b0cce49fc056948b0e8a065c1a989d10c36199c1a281b52bfe57e4171826d2a7e02d4088835928e9522e056861b068a579230dd53b0e8a186c05682470cba5764a93543d8af650f2936c07100ea0a3a744c13b2915186e3a28353139a2744a9d80ad0e6a186cab382472b263a240cb8df1284249b414a5593aa76186c3a28247015a1cd46f8921905b21974136461baa761d141d283a7073e0d4c66f8d3f0c362b42ac3c35f05b209b2a9cc7351d8603042c586112bd95456a8a9538aa771d141a995388e8b02b43a28341036a54eaa9fc1b51d7609b475682e304961b4c36c815d046e08fc307802f24f954ee3bb865d284f509c1db55278e6a528c136853105ba1d423a2c343015a1d1499fc3990eee0eda3a2c18f015a1d1488dc39d0ede0eda3a7c6d90cc61d2a3a2c74515420a8c53947458e8a1d3a84ec57f072a0adc18a950d12131bac09095c88e9f02b43bb83b7072e30e41518b568e8b02b41c6874f16662e7ca97857f0f8a227c484890d0eee1974af083b70e9649841ac86d30db214b437a875d0cd61d123a7c74f01593cb6055816e8e9f0bb43bb865d0e9e49841db874b0a5a0d6436986d904da09bc0d081c101724c0401482a306561d14920909c8e8b1a8c34f863b0b8e187c259461b8dea))))) (q (q (q (ReplayFast.packedGroup 6 0xb0c1b556eb867a0edab74c3450376022c11b56e78d720b0a17ec38d05f95b5e2bd80c92dad5b962b29260a6e30ddc2aa9370adc7159426e56538262594ab70c37728dd1eae1c787aaa19b43349d0552f872654bab6fc58926bd58f61cf963c99871b2466141c9a3ea07243a556dd85665b121b7c36d06de2f12b6dc4c10a8934261c683951a115b6612183750fc15b5e33a9680adab16d49b456d386ea51ba169c7bf0fd20b4a484c39f03be0e542bf8f0712120c52a79c2b30706573ca7982faad5f06dcb5755efabde53fa512c02700422892b68c1df067e3afab67c1b904e55b361f791c0ad9717b437256c9837208e2ad4c6252b515b161bb96c4ad8f17b40934271835209c2b62d2552bad5b0e91986670ebe1c0ca2992c0ad834e24ad0553987521cdc0b392392a724982b5fc025003e035ab5ec3e100b154e63289538ad774c8c27056b98d9a3672b5bc63d04e55ad635a86e0ad670acc3dc56b18e0e4d7ab57c0b504d51aee35d84c305855ab6333945124655aae32e94510e9558661cc9618ad531bd41a956a7ad4e32741948c8ead4f0cbc1928cdead4b0afc18a56a383be0e7cb0456a185660b42b4fc1df073e492a7c7c3891f1d5a76b4b80ed01de3e4ab4dd0b72d3303947f95697a0ba03a47f956958e720b041b55693804a005c05c5691a4162254ae0568f8aee15ec6c6568d86da59e23d5c5770f550a06140875cab170accac5568b826e159c0b3858909764d7c3848545087a4b02b44c6290d3d4216aeb924521095a161bf9684ad0f06dc045823ead0b2264450921728615a0e0d081a304715a0621c849b092149560869254acff06dc05a8272acfb035c0c6567b808a02e2ac5c72f0dea562ab3cc3892cef0cbc1d756758ffa2254a30546f8dea51bab39c38307123422b38c3c3078a553c8a2566f8c521a9ab36c1371c8551be1c78325056615fc792913b2616226c06182410fe251bc147566b8d621c32b34c3992ccf0d1c1db54558ab25152b32c3472bc94aa61d192a8acc70e5c19d83b6acc318a41ea8434ac231afcb08565f8026035aad9c3a12b65597635894df0e194e361cf81df067659743e2889f1e4a5284375866b2719597619d83950afe3a3c0bf965b81860484b2bd6571d8d5966148833f2caf0d7c78356558b12052c9af521786fe485ab29c2bd1e0d0276144809caca3030c763564f8ee61cfab20c5eb2c8159360f4828eac97091c91b964984da591e02796458bca0732b21c6a9246d590602481ccac7b482c44a91b706be5702b0cc2472c7222643df95c0ac2306a4168560da45e48f4a3055e38bca09ca3dec7bd106d55fe256957eabb31eec449922eabaf0ddc2aa810d02e152462ad810d2921573e1c183aeab830e54ae05391871a4e42a36c6cb2b3151063649598a7bb156ca2094728f6b015c9ee42cf8f6a1fac16752178f66222490b82cb10b10bf6092857905fa51b40bf432d8bc21b82191c323191e0cb466f432386460c9c64e5255a4aa0b4aa96c55b2499222e2ad837f111643baa28c26f04da4f5e02793f4a5eb084c1088fd0a2b30f1c1e184dca20f013c02682e29e171dac39f48dd8d0a237468446858dea1bdc6d2461ba7123cfa1a9d1590ff9096e34293d6815b51447858197220e02b40a0c34504b502b6a288353015a2f9c0a0873d19be186ca9695a71a3e4bd479f552d828202b45f3873d0db634c477592f59a521ec444a95ce8c373c2c8839451015a0d4c5f380a9032e050442695e11a62347ca9685550f6e209c97a861b0e954bd6af08d1f109a34c44e883a50e6a059c91c86d30db234a421c849b28aa114c31e83cb25ea18a46895107a8a202b488355cf908e505469f5595a5f601c4217558985ce014c1725551830e488ca1051a18e1e4682aa7c029003602daaa5c1bb2bc53b9e1c78ee70f61550e2bf839502fd53c636d85650ea153a69c48eeaa9b7583497d548f82ba4cd2747c3951d1d5146785839902821ddc6dd544b87c2047493a53878ac611f429d84e4a66b25ac02482e2a5d31ec444a9472a50f17942f082eaa39b0e242bd83af24064ee2883d533268105068838141015a0d4c1a29340a20f0d0c0a0509d8cd6030c14945bb8b7616cc388503d8976408e1ea9274a01f403c694501b838a0baa807c4551a3d3e4637a80c722753e3ead8875a9dff06940d182909aeb093406a4a4fa9420e542bf944a8d530a543548290944b0354a78496b85c6584c0e5481583c60a4a3d5c6fb0eb90bde39d938685df12ec2b183d509b90a16af98292828f58ec03d828e82833c2c0568141032e0d4c5f382a916ce051c66f825b856e552a0a3c0ad06a62f9c69e93290f620aa45b3837d0e5a27344e88f0b074a566444786bf04b634a40a3877d0d921a0c698954f2669051e44a873f1a7e0e3c77f857b09ce34dc3ac82ef05ee04e48834141850a0adc7858399076e1dcc3d582a912d6293c5298b9d1b52077c783909d160a20540a3818502820b9c1728ec700a655424b5cf0b073228941db48158d7e59140ef8f0712d60c540a58814944b0adc78583992b321afc173815102ba046ca6d92868f5702b43d58c1a92d73c1c0c294c28f570adc0568c191e3a1efc44c8f0b0732063caa18a8b05ce15fc8e686bf01c225aa143c38d29fd0a167858399076e1dcc80780a9050a1a4434a82a91f22) (q (ReplayFast.packedGroup 6 0x18c3ca901917da2fbc5ee84390ab2114ca4d882b17ea1eec2375019853e501c817902704be4a3480c540783b2172c8324fff895e1a5434980bd20c1064e25780bd0d263ffc0c9504f8bda483a7ffc421209d064e39884af017a1a4c34784b120a20394814904f200e081c03085cb03b209d414f82a501b2064c5ee4731895e02f434a9053096212bc34a868f0d2602f4bee9061081a17ec03183bd092a19ac07297df280e172c30e886125aa4d3ca8387310556097c14f97e11ffe1e549469004afc312c414580d9032630f2a03c07f201a41c43ca9407047d5f7e83280e5081a17ec03183bd0cd6172c30e886125aa4d3ca83873105565f7c111819516b91cc62ba861d10c224845f6873108721564b40882f0f6620943f28f2d08a612dc9ac57df8556097c14f8fff20f60a2c838833b18795f7610f906083b317f40ec55fd8afe0e4c96186750f8a57f2bedc65f0d455f6606384a12e255f5e19495cea7af00dc2ea83d08f97097c10887ca8e670b749eb4221806e08843994db383fa36cabe7c4e30976054c26e852928ad5f36be697cf1fd13fe67fc840b23a15f56bea840b083a4712beacff308063fa2be1d7c3238a103c8d457d385925f462688b42af9f105c8d457cd87fa102c7f057c388065f0abe5d05d01c242dabe4c19101b15f1e17680db27055f160fc8084a5e31824978467388a200f4339935aaf8746cc1fe91c4af83097c7155607ac0e467aad8d5b129095efe2b8972329095ef62ae84dcaf77041c27157b98a7614b426e57b78a521372bdac58128ad5ece299859aaf630dfca6881729d9b15c476657af8ac61372bd6c55f26d6166a3bcc7790e99483e2ae920eaf57510c38d83aeaf530adc19c940caf4f1ddcaf0464f8c9e502abd2c6610dae1d42bd1c39528c15e861b69676af3f0ddc0b84f2d8ab23cb2a46c33f29191e560318794923300d448c51f1840e47c2bb7c3712edd594e19f9652ad1f15c4b47556f868a55ba097c113025d4f9e12793e6a43f0e4c90f544586ca51140064eb19dfe3ac2985c38f26154b9609092e4af3b0e3c617474586e21d12b4ac1692d295e6e5b58b4b2c42299abccc389070a0e0c61d579785ca4ea4171579586fa1d02bc9c5710ae629dabb7c37b2edd357ebc98d5f0a12356abc9c50f0a2a3662bc8d79113e214244f557918a1e145451847458e8a05ca9f4c11127d15e3e2b885730ada2c0a922c5ed07d9214e9228852a40f3c74877835f240d21fe1c3887eab3f0314acf578dae7e18aa7c5c0e501c2039c7c54f8181de03b47c0578b803a004c05b5739ae72163abc4c5730f621ecc90588510302039c2c75787872a1f62a8bc4712a2d5e168a184fcaf07094431d5781831e1df2bbfcfcb07fe3f32bbed17908024602bbdc53b0a5a1382b91d723113d3b36766858eaef315c4a42577786ae0b92bbac1fb04223f0ab87c1a12e1d563e136958f04dd5dce1c487d8aee30d7c15b954caedf0dfc5f4543b81720704a1d9106aedb12fc0a753bb82ce4eea79dc37b1e755dae32e94f08dd31ba410d821f1dd923c647c82a511e15da628d8b78aecf1e44747576586e205cab87c1a504d9297eb8782ad14bd4fa626193e8aec70a945d55761a76e3072bafc25f22555d7609f950caeb7097c12e90569a8b129c25285171a895d662f682eaaeaf5cf435057558c4249f2ba9c5e10bca0b92ba8c5e307d55d3e0558d2295ef144428b8af69f0b3e140768fce91ef23ac15588f69f8353843a8497d92fa5d3c103821d1f815d3e4be8fc504063f42b11c2b92c45378e2d68de2ac470d8c15d9622ae7f0684b9f574d8ae61e440be574b85560a94489574995122c043218ae68b7f16c42df8668a7d30ae49f457478dba0b9297ec35725f95d167b784df05c21372ba1c4c10dfa1402addd5bb23155d064288df51669558e0269562ae7f068c11b573d8bd20f92a8bc5e92a2d5c2eb85833306522992b52c3a30dfe5a929e0c16102b64f02b9dc04901215ce693d817ea41b0e1c9065737809256b29e2c737056e4f12b9ac18502c95cce2f686deae435c54b90573186be0ba2b97c1c30bc209b4756835f02be0ba2b96c5110a2e34bab95c13909fd5ca603b80792a19297e1558a5eae4f0a7c622571fae025c7ab92c54d0a963482aa0d2392a820daa438c34510e15c8e414858eae4329fc14f8a94ae3f5c7c151829f16215c7e5d382a9164d5c762da85a90dbd58fe0d081a72c7d5c6e03b807102c95c6628b8afa8e8f06d43a35717ae2e0a941568a60ae2f2a541518a66ac7f170c2d8963ea4573a741b9922aae2b0aac1528a78ae2715cc1c397118b1e49ec0c0570f94ce0aa453f570d840e18e2b85ca6706562adab84c51b2e0f145c68757058a9a152c2a48d76ae070b9c3589579ac2655e2b80c2ab054a0ab458556ff8b8216dc38855c1912a482c123839f2b815bf69c49390adf7007c009811eadf317042d786e4adef1594960874cad6f043416795d69beb0dfc3d9888921de37d405296b6adeb1b34b6242ff86d60bfc14756f383ce08f2b5cc5ef0dc1330e66196b9199d330e3658cc29c4b00dc71252a1a5420c2a3e5c0850f964b4a861d09f0e4e430a85ed0bd0e52427ab78c5eb039d0c8e1918b57168a0c845b340df81be427ab2fc0152cbd5bbe00a801301a9544e91195130a891c4e3898764addb) (ReplayFast.packedGroup 6 0x3946fe8e3108d24c5c9aa94232a7a5ae4270405d845e017401881d70e4637920ebc15505e5017617981550062017406d886103ae10340fc81db0bfa38cc30e41db85e600c402e80db10c2075c206815501d239543918e1b03b638dc7b241d78062075c17946778e463c4a0ebc7390e6a075c3918f2e8c2f1c5c7a4405d8062108402e41019e5e1c5c799405d85e61ce439a81d703f20184018810100ba219c18d90f300c207e4018810101d221848a08f771b9e09d471c8e05012e185c9a18e8300ee41fc78046179e221cec39b902f1e29017671981f900b9055639c873503ad040603081f9228204040aa80ef1e8917363c992d525e213a43874155820200c481482f30e721cd430880e90cee055472a871703b6173471b96b91c35173639c87352d723d920edc5f10e761cd416e81b51eca386c238866882ab00c40fc82f30bfa01840ed90290c22185c2e6886125aa055233bc0ef1e9117362fe87390e6a1e4c18d92d510ce4bc430e86f70b9a075c7bd4617a052184439c87351e661c5c79781d785ba5ae2080c1f900c245040188f772052373c13a85fd0202218407481d70c22185c71e8f331c124d0c04b94051d09185e81481f9006217f47bb8061228204044308867063603a40eb861125aa0bcc0aac5fd0f2e11fc9be8e9102aa39d20ebd2d51c96386404b8f2b20fe1e5c03b8e8a820307e40309141205217c401882f3046208bc39d87390e6a395408086111ec2119c33487232a7a5ae47b84101a052185c34a868f1caa3db2018c2f3046208bc0fc81a11bb23b3c97b867702020f0c02b90290bea18447918f5b10be3a1c9b687db10f6391401881d6a6db20749be4fb7812e4e8a0ebc06103ae3d6c791937326f9075e39d87390e6e1844920868905da075a080c2f304623c2497b822f1bb207e41a280371d9e018439c87352d7204047ab41d784ea075a33bd2f705e608c41178dd903f2180e76780611eaa45043ed881d0c063c8c3cb86771d0d03ee7db8dd8806301dc01880331c2203ec73652b79d9e391495b8f22a5ef0bcc1188f23046208bc2058dd88cef3b3c1b3835d05223d547178e4500ee03a433b8e109f6f03bc79e42f3845e0bcc11e49598e721cdc385870d09d20bb496642f38c420bca441c6f31efd0bce0d085e51f6e2564b86822f0e761ce481485c705e63c0401b88830827104c78f922d8d3a3ce2441c1f90e721cdc9b68ec91e664bdc3ed831b11050bce1798037080256ac916836306ba0c5439b862913fe267637a899ca45b3b6c304922d1efe09ec3488f74ab571ce439b936d8e1604fc38652cda59a4bc2179c1f90e721cdc762860905e63c54385870d09d20bb4b15938326da541a179cec50c1207e41ae83630dd64bdc17983150fb6207439b89af00c61bcc78d83f7080e1a747824fb7ab56256411781a11bb2179431090291b9a0f246e88dc50e761ce42e397e71bd258ac304806f03f21ce439b870b1f6e1c32bf3cdc506ba0d8c37582f3062a5f9c314899cafcf37441fd8dd52fcb1a746f6495992b23b8481495ab0c423bb24acc22f047a08bc6e48ee5080206842f286211d821cec1b3873906ba171cbf282911dea09ec4ac57e58d223bf24acc62912b156ae11795aaafc7114496b50f3883243cabf0c40d08323c02b86c22f047a1884b8657df86ce0d7414887371d923cac179827b187730dc3798c3aafbb3ce4be4cf1b080237b2b86c1a106c60d74189822f047a1794818873b0e7240a42e3823d0a6e14f4283836306ba0c4c314970d2f925f746f48f3308023c52beec737134a0bcc17c8e80af93371476484011d8926964d786f313495c3629b853d0a0e0d8c1ae83130e6e26744f889ff0df63bec76d82f11d2158aeb158dcd08163c02b15c3fd082e3742818c7390e6e58aa117c225045e055c818836306ba0c4ca4dc5370e6e14f4a03c4ff0e1d4d9e2048ee4a06340c4117900ca633105420d8f04a0a73bf438f8f7ea0a3102420a8f00a063055c81850478bde1b7a818c233044a3b3c1178eed1d0e07e4791860902ba4ecc736502f8c221a22814c73b0e7206841e185f10b8d409e38f8f14a0431c947b250198bf617f4764500d8e52400638e8efa9fff3c8c78484011bb138ce2e785cd1e25064e25786950d2602f40c99060835f01d411480908327064c25780bd035e1a547c941d9840e01bc0ec41af895e02f4349868f0d2a12c480c81af00e238cc7ff900d20a240bc82385fb040e173c800500d817a3ffc2e59053206217ec10390018c3a218406d970d04ea5f227ffc071200238ce9468e3327b106be80c84af017a1a3c34a8fff035d40062048415208106be25780bd0962125480082130ba240842fe80670c3a4034431825f251606ba810c5d1042640bc814825f0bf64c640d75001895e12c4800902f201a4084033928d0b9e411a800c5cb200240a4803806780ce409a800c5cb0bf64d9c80082070c3a218496a81570f2e3ff29b3c5cb00d240c4813c20704f2076280cc4b1095e02f434786950e623ffc82990250bf602f424a82130ba21874431928b035e097c83241af97da2fbc0d792d31c5610e42ac8377007e4d9c2294fff8812414a398c0750092089404841938e6212bc349868f0d2a12c424a819308163ffc05e821f00c601fc3ca949b20320a94589940704764a34813549b843e))) (q (ReplayFast.packedGroup 6 0xc40a98e8b12020b845b6873b0e7214dc29e81a1085617942e3860d09fa14345bf415582a63a2c0188e690cee54fc2098b7d00621cd45c1815525b119de018844b089a39c46ff8df28827054c7458e6908261ce439a86df02a639a4018836305ce0734024804f1b7203ac6f94413806214bc39a83630a7a17ac2f796131ce239cc272844b16fa2e0c3678b3e83bb1c8473a41538cde054c33b853d0a5e13740a981dd08260b840188795101e2e3c5b8843102c21c8c2fd8e73100e202496a879702b63a325c7c4cd099e37940b08e72901f076c0a9c1dd08260b8401885370a5e14f4784866f09ba3d5c2668b710862203c653815309fe3a1c2788b8e994f3bb47ab83631cda0b9c1658b4283bb104c7bd8f091b9e10c4170852f0e6a14f433784dd1eae52cc39384cd0e32329c7768f5b05b607747364f7b9b9e1ce429b87370a7a1c8c38e866f1bca3dec106923f1db1373e33784130a5e14f426e8dcf1e123d5c40787271dd936660ae8e6c901f13342ec82e10a6e1cd429e81611cda421c40787a702b613fc74384f126ca1b2c6cc4dcf85c217ec71987231e2640043cb8e8d02b61c8c6e7500185c2205c92f90871ce605846e7c21d1ded18e696a80db0e761ce439b88ff16f2171c30a86111d8a3c4497986750c7119be2f78dce83bb3c242ec90271d9e01bc304819b077a14bc39a87370a7a041c26993b509ca202406d92d520024bc4979861109d23d5438782ed03ba19d433796371b41409e39c87370c2a0c1438650018e721cdc385870d09d20c149788ece9f332ddc5b886cf16793dde77686eb0a6e0d741b1853d1d0e141c18b84f705ea2d52104c31504122d324b2c0532825104e4b287190826259437585e51b9e1c849be881724be0b847898ef71eee50dc2678e729eef4f5c34c8e9892cb104c17089650e7214dc39b853d1e2a183491f8f991d89259629e852f0bca373c26e841305c200c439d83670e7214dc1ae873703423ddc306923f0b8e1a4c14889651db23e66102895892cb133448282a312c93dde34e8f7e9d4358dc4044e999eca1c640014dcf80621ce439a942b2a7e1b7a6d6c2051db9217613d8b2888275f942f280310e760d9c39c853706ba14f402484290d265cdc04880730e620a64017860d10b90b861fc82e11b5a373c94684131caa1a74be44e559caa101c2008f049cab37541fd8dcc88270b841fc8dcf251a36b46e884131e01373e6d682e107f2373c95f8e551d1700c42a0852f08ee37fc23a4dcf9b9e36b401880530236591273dce7d1ba2107478f4dcf9b5a00c4297853d1b9e591c73d941d09c236b41fc80310bca18ac305860d0c1e0b8429b835d06c614f416e831509fa39f479997df1dc939f620584031ba939ee6d680311b9e37fc17085410a5e11d472ac69d2fb9373e01885410a5e373c7b784770d3211f26e7c3671d4136b66d682e11b5f37642058f229b5b0b8443dc421081237423cdd7e11ba20ffc6e642f3a5c237542068f1e85c300c402482e12c8a1ed417990511e450b861ae82e100e214dc039818d00ea008c39d83670e720d8c0d082f31c7a3b24742879b1e4617942e3828f0c1a09e418e8f3305f230d40638a928f370b840398e8500ea3b240388e3d006214dc1ae83630f36063418f820b05e20c4c53280c716a10bce20482f28f370fe4297853d20a24d9c95f92b31d310bce170835d00e214dc039807500620d9c29e828f05e61e6c306860b10bb141c0b1835d06c60c7429b818d10ba39f47458e811c5209e424582031659217643d8e311c6a2174727487b90f63b0476d8ed709ee0bd413f8c3690f736b477a8f7510bb080c27b92e48f370d741b3828f1c8a3b3c13c81631d0e3b3c1ae83631b5e3bb2179c2e100461cec39c81a12052171c2f283fd1e110b861fc80312e7508be117840f07fa3c7a117cf0108063c12113c71f0e2e3b840aa8f1284471c5c6f24221910209ba042c6951e7100ce0a88e66806300cc01882271e46088c772822f010a4a3c39c87350e4a5ae47974085806602140748e09009e03949938e3c80bf017c87941db8e521c8c77b41bba5da1a82042c033045e3742019c0310446089c11780331bb21ca46e440378c261cec39b84830d120a2c6da4033881600c4113803304463bb401b902900bb18543908f5a806f00c4113803300c63c2401b97c500c61e4c96a805d1eb6181442e83f51d0e01ec0428f55210212047228f3d1eba1a6c7a885d50ce6061497d8e10810b1cec39b86130d120a2c72284831e7a1a547ae405d8e761ce439b861503ae1c3427481df2a0e18043448f5480671ca40188033205218541119000806710342fd8031044607e40ed80331dc23bdc02e81bb036a4c0c01b886324be39ec22280e901ca380498b8e34806700cc20680630441017639c87352d7100ce0ed8f13081a17ec03181f900660174a834033903e20743cd8867010a03a480f80331c0a3c3473182e11c6d01762748031081a0174741902704631ce439b861506221c5202ec4e90e721cdc42e805d1e29076e018822303b61c9477041db83f21e520ebc7390e6e017630a870a806308bc0fc803100ba37140eb8ec508324064981886324be01741178dc503ae3b1417981551f323b620ebc22f00ba37140eb80ef1d95075e02e82f3045e371402b82310e7214bc39a853d01d2) (q (ReplayFast.packedGroup 6 0x14f40d08f4107e23d14300862d07ea171c306860f1e923b2c01e8e0d052209ec10282031baa3ba40aa92b3286e39047a38e6909ca122c434403d833617541de803d10124b543bf86ef25e10fd6018801b26de01a40a98f4107e23d14316860100b617540408e8b077a0b841b3852f0e6a14f413783f51dd250dc3998e6909ca3d1c26993b5147a228c75043f58062008c1b3835d0436080c6ea8ecb02aa0a5473543f180d2054c3488f4c80d30204018806907e21a440738e5320e236b476e8ded0406058c77e43f180d202040a9803107e2039c72290711d9e08146ec842b2e6d0fc603480ed01020fc40738227043e08746da8e3526c64acc72787171c990fc60408153006241c41f8804f0b3e087c1fa8dc48b3f081c04043f580e2384a1f8c2071bf9089e72282071c6101a60188069044e3d846ff80ed1c31089e034822701de3782113c05b089618f403481531d161a84170873b06ce1ce40d085e51ece0fcc2418e4b04de0556024930080d3054c745805b00d2120404082e100621cec39c852f0e6a14f40d081551bfe17ac334822707e252244f38a03085e113410e8e0112ca4acc27286771c36134c50e43f180b600c46ff822701020fc4226821d043e081c7008db11bfa4acc30a8e1b0e2e387a1f8c48102a63a2c170842b1a85089e0768e1082ab054c745805b0d4201a6240860105c200c439d87390e6e06842f281550b8e00bc5168a0308961134034822703e609d41fa83f109d21bcc0eb800287eb112c018801b039a0b8439c8735102e206492f88730cf2167c1fa8f6528561b7c9e3867687eb1cd451482e1276a1b2433b811b1439089e1b3835d1da60a4413d896082ab120430785e505c21cec1b3873906ba068430f83f3089611340348ed3052209ec627406980622cfa02dc2271e12016c78686971e35016e0a98f0502aa3c4424081551e2218040a98069044e3c242f28f051d160b84018873b0e7206841f985d9089e21dc702881d012e4bcc1fa8ec500b601b430795351d0604dc06a415580d200c48388ec50102081410181548bb3089c78485e502a63a2c17080310e761ce40d083f30bb217d4305860f1e223b1431693928bb31cec39c87350b8e00bc514863f1e361a4478886010cf209d413d8e6b1d890fce6a18a030bb101a61138f0902a63c141708e39090601a431c881880d301a439c873707ea0fcc2fa860509d21c2c78a463990e61ebc78886911e35089e0408031043a087c1038ee11b9a3b1403a9135044d055677081631b9902060a98e8b05c200c40408f050c72398ca1581551e1217ec719866f1c0a187443092d50df24d5471c46f980d2120c9a7466f814a055401880810c72398c029815305c219bc12a8261293a3c32337c3671e3610ac3378b130d1a09ba31cc15301023c1401886391e1a37fc0768e048cdf19bc7824639820e054c0408e8b05c200c439d87390e6a1cdc0d0863d02aa3c242fd85cb0c3a21843ca88ff16ee2db43218b130d42203431c92ed1e2a1be4762480d85c200c429787350a7a17bc0e184e51f323c4a113c2271e291be696a80db077a066c9c192f10df21bec3bf8ba10c7e2e123cac15308560556040815305c200c40d085e502aa3c1439d873911fe171c305866f9e2212045b741559e0a1cec39c861f1e36171c3488f110902240a040c1531d160b84018873b0e72068433780810bca23ec04085e502aa041c0a982e1006206843ca953f0e721cd436f4795820e1cec39c852f0a7a13947a38db909a624142ec40818cde0554020810702a63a2c17080310a5e14f404085ef09ca1e542fd880d2aee3d1a406d2d124a6543a3cacf3d1eae112c2698b7c810319bc2ea81550082054c17087390e6a02042fd861d26b2218c26484d324be4b443ca40818cde175431e81550082054c74582e100621cec1b387391e7a112c5b6890125ae10bc404880d009221b40e5825501023d54976826f256e4ff4767466f82aa054c17087390e6a19bc7a085eb08263cf42fd93590992134c3cac6df1e8d19be3378155020e54fc0a982e100621e5430c842b099e2dc23cac155020e54fc0a98e8b05c200c43ca8b8f09a62dc4482842b101e00c439d8739034237fc2f585d91c211e56018844d16fa134c7b287950d163d5a653c7390e6a411a16dc7371ea2405c0014155806214bc29e81552856137416d4b8f80623d946ff8e1a91f7112c5b689010bb3187c2e342db80620554a1581531d160b8439a82db1e8e2e3c2ec8e0d11f610bc65348fb806250ac7a3873508263d042288b830d922df22ecc0312856054c7a385d91d160b8439d83670e720d7439a81a11bfe3d0447d85e51b72373c48785c70c1e182c76582911e8a09ec59a4dcf8e761ce430f85c70d9224126dcc735194f2dc43648b7691f70ef439a8f3d085e17ec5b888fb16ee2db430e86c50c7e48125c7c2db02aa05840a9803128563d1c3938ee8807b00f4bf144138d2e3d3216dc03102aa50ac209844b089a0b6c4078b3f9bfe1a5c711480f8bca0b84018873b0e7206847b2880f0b8e183c3058ed321063d82407c4cd12091e5e0778db085b71134225803128560b6c3cb8e011c361c947084797806250ac6ff8ef120423d4216dc0312856054c170873512ca0b6c2f58f6508563e62209c1531d1600c42098b7c8f2b3dc42408b7a8827) (ReplayFast.packedGroup 6 0x2ac23f904b1c06164c3014283892a0f0c2e6873d0b5e00ac011801b0b8200a43378a37050658b423f8639017202ac05686cb0dc24122337d0850c710c062af83008c7302b44c646038786412c70286028c2f164c301c597244517362e684950a2e17641418511094a282a2ecc5111461173624a83c3085a134c180852902ae53da2cfc37f0f662224af590ee89a712842528a0288271ecc444941b1bbd0fd62c4972a844f104c4fa82270942279a113c41313ea156c1fa858f044e15ac2b9856d13d6230c4f8813928ad0fd61bf83c310a21ecc4448ddf10b2041c35f84e307e911fe226844b2b69119e3d988891bbe134c42c43f387860f1c2ae83f3295a137a209c3c3078e104c4f0855f0602166423389eb09ba52b493a44678abe0c0416d829888270dfc72d87bb1126216435f83f307eb505c4f543f387860f1cbde43f187860f1c3d988891bbe216408386bf09c9089e264854d044e5e44428858f0ad615cca7b813911850c061e283c329ce11dc31e82e1814a56d216dc4cd099e555214cc3c31e2e3c6c2c8922285070f141e183c70ac61374afb84770d7e18f4052888a844f22243d983c310b2377c35f810709a2138c4f542238786107420591a28443175c3e5420986024b9a0c5c18b0c55076625d955728ad054e36d97a88203137ca3584e080d3083c8c4405d8ba2084c8fc403d80860f42019c5610ef100c601e805d006640a401887b502023ba416e8f470e461c6403441018e421ca4034cf490c1a3cf202ec031006617c47b7836702a600cc02e80310f6a0b74a15902905c2109421181010066108c21280310f6a017416e902905c201a439087290d2a3d6c6ec86e90c2a180a0ddc4f11d25054e6df822082031cdc72f8eed1b923b9480686151d8211fc1068152810b3bf4034c7291eb9017601880331ede01742f889650a5e14f4270942308d2119c042405d806600c47b7836700ba508c234895a80bb00c401987b506c6503201ec03d006640a402e8615020201a202fc7291de1017601e900d00b900f602f8069006617c4018852f0a7a4acc01e40f39e5613bc7ba405f806617c4a11805d00be00c47b787390e6a1b7c391865f1ec90176034805f006600c42f88f6f0a5e14f407984271ea20174959896509c2197ca11405d80d200cc07984271e4640a4170805c81e7017c019902900621ed47b782e1251a4afc0dd80f30cbe3c9a079c11b0a6e0d8c29e82e700ba183427e865f05b61c84778405d9dda03cc02e8ece81e7080c07990831eb618447aa41bb80664afc9468069006217c429e92b312ca1fca034c06901de3742034c0ef00d105560758e1080d3125401980692052183c02f80311ede377432f8433251901a61708033205201a4077836706ba37146ec860b05223784240827b0c3e313a034c2e100d203bc6e28de1040e420a0a9c7932f8e1732034c0ef006640a430880310f6a37a438f8dc905ba088a02fc0ef00d2374401880331ede18f41b3826f05c20f0c2f8902901de017c0348dd90b96055404b85f5037637140a9820703b2184413a8de910be50146de41bb80be00cc31e84950be20f0c39d8739037505566ec84950e761ce46da806703763712034c05f006200cc7b7863d06ce09bc81482e100d2184c0aa82091c7a3c8c76485cb00cd0826034803100663dbc31e836704de055481486110c26017c2fa82e10412120c7188e4f1c8a089c03785cb0c3a218496a9376841300cc81480690c22184c0188f6f0c7a0d9c137815502ae0d741b3828f06c60c7410480e71c6238a417c8e4e841330d41518b5080d318f402f806882ab00c401987b500ae0f0c1b1853d034201c404b92fb252e04d4ab1810480bf00c401980ef205217d402b82e10a6e0d7439b83630c1618343078153084e4afc048973700e64d7c0c6831d02aa017c24184811c9505566a78d5519ca588456c41539ba237846e2862d090209ec9cb92f2820314dc1ae873706c614f40ab8313280d02161b3826e807b25942704033807a03bc019403d80661254745803d05c21cec1b38739034202142f28f011ba23d9c0808f2704de112c0a98f2b07e6055410441538d223ce2080c03d0d2e3ce2042c03d1ba200cc01e8f011e4604047938049092a3a2c1708031010a38240a98ec923e24c0471e4153807a00cc7918101092a054c3504209890a38f20a9c03d006200cc83880e71c7902162e7867301c2021479590711c79040601e8f0100660b840188dff1c124b2c92f886301c238f404290711e5644f410e81011dc902167649019040e41a2034c4950d41017e02f8f2a806700cc034803d1e4600f491640819dca0d741b1860d0c1e3ccc1048ec8806700cc034803d010a3caa02fc0490cd60b8401883670a6e0d7439895ad01223b2471e829900e60a0c627818d018e2a5a019c069010200f41708f0102a644f4431886724be0c6c1f88dd127ae1324170805f1d0a329c79793b500650fc601e8f0105c200c41f888072856399a1f8cf011e5e4ed40ae8e6682a700f410e8207043e3b947648dd102034d8c9598100810300f4793869b1e7101a601e8f1e80b71c8c7a3403d80d2054c040803d1e7a016c7a3821f043a081c6ea8ee91d964d8c30b405b843e08746ea92b31dd100f60a9806908261794034805b0102054c74582e10e760d9c39c835d0a5e)))) (q (q (ReplayFast.packedGroup 6 0x1ddcbd395e5076e284452c8381072e3cfc39796b31351290e341829492cf23ec4b383991486599c4864a4392ce104c4c688d70b5e006c01481f9039a5e9c9088a112a4e250405f81ab0162057c8094a318eee2132510d2152a4526161c48984943b0cd49e84a0783960baa4f3d77f081a10648ba49c58aca13924c2c36d2cea59e24b3c77711f50bf615983250dee0bf24b2c6f50656074c8ab4933a24a08147dd48d7820e16bc2e083c30c7202b40868a3709c61b84469c3c3078e228e2b284de91433aeca2c4853a45205c23efc6c90d9626123d7d1b308a24172357c2b7066a0b9a337c2b7066a0e5c1894585836a0baa282c9e10162249a1f8c4a114510ee61418a3c81f302ac80440dfad02499c3d840dd894a163a069c0cb13a2088c1f889d50aca145c4e240cb81a6032c0ca83c3096210b40ae88d3138a055c451850d1395032e06984b101961dc42c185c50b0a18a411180df29722592065c0d3078612c421685850c5216bc2e080dd1142032c2b0855d0b2e1b7c141890f147a0ccc0b196068197034c1c485850c520f1c1418371019628a4487857b06660ebc3fe8895290a51843758a1d148d032e1b880d309620e241e1842d0b0a18a42db85af0046006c01494630eea214c0e5859b0ad6160447880bf12ce1a2c33787af0a0a0a4c9cd82ed073e0a54120835f0e9a5be40ae9335063e0ebc07c87fd01962254a3088d681f323b479d890081970b140cc837107121cbc1dc83c3266a405418f83af0ffa482c44a84e702fe0604a4280f90d5e01943ef82a70022032c499466f81a60f0c258866f0859259e3ba926091e30f141e194c0914324441418a5d28c60a9c4a640dd81a60f0c258842d0b0a18a4011802913ce15843ba88530b3603742b5858106e2228451688e7122225d4066833302c6427a450c3890756259c4508805075e0ccc4784967a8c21d6c4b386751441279e2c280d30c520a0c4b2c90f054225c2461c2330399214e2b08735078a0f1c429466f82ba234a245c66f09161204845466fa2c6120c84745c58ac2160c3b6859a8b0b2594069c2230b0a1714069866f0e6a037c4fc40d382ce034a2e2c2230b0a17142cc8e510b8a1664729866e8b8b16542e2802b0046006c01480d724a20354aa8873513e116161118a0701be27e4a3187750b361614461892713ce008c01480d52a9e031c0549010943b160427e4a078ac227c614189f890a7059c42949eba47a3a724b2c3c3096210aa451c3c70533160427f42238532146c11185131485088e274822302ae0574451495b85062752482c39925bd228e28d8519114523ee1418a5291a70f0c1e393bc91470f0c51b81d9148521a62b0885f8b02166a429c5850a891ebe01180292739088e1e187af1032088c34e97cc9033102c210841723491ebe11188190d3a1eba40cc3c32f991ebe1e187af101f0ff42048fdc901b28f436689928f970f0c1e396e28f5f3f643cac4151fc919be1e283c70f29185e2b9838d2e710a0e141866f05330a641e187af0c2e38ec2cc83fd1e691ebe14c83c3045e16641fe8f388c2f0f141e183c70c2e5f0c3cac5950b22151214cc3c507860f1c14c84952f86165c2c9822f1c761512337c2830a3619da111c223078619ba3c9c41914a919be3378fd908063f6a337c40f07fa3f8a111c417044515b63c6846e88270b1431c43f390a63cfa180c3392eb90b6e0ce819f0fc10a0e1f883f301be19bc51b422789961fd206fc22706020fcc06f8283003600a405c841305b6281c05584b10b2e4172209c4130ad91bbe0638e8e8adb006c0148227060202e41f98283140e02ac2588e0b20ba38342c9922288270b6c06f43f387e619dc1f8c2830ab60fc42094467878e234cb958a3087e3119c1f88227078621443d9888921de3884052863d095a11e2233c0df08ce21443d9888921de114471044678506156c209c58f0ad615cc2b6856f078e1bba1f8c2830ab60fc406f83c310a2119c209477981564a4a23fc56322b1037e141829906fe156c1e283c30cee037c23f90ef0f6e1ecc3dd882710a2224c2c78e210a4615bc31e845307e257dca0b8a1c88ff029406f8283044e1cf42d783c50b820f0c055877914064b1c36f847f14391de614182990cee037c05280ab07860dfc2ad856f0b1e21444448e21282e18f423c84138826281a06fc0df05060a6433b855b078e43bc3d988510b1e15ac2b9856d0ade1bbe466972b14410fc62c7856b0ddd037e05280df0d3602ac11384ad05060a6433b83f10a52156c39e83c30ad21bbc20988508ddf0f1c2c785110ae6282cb9588c887e30f141e1847d07e2041ca418ddf140e1eec44988590d7e45621f8c3c3078e145c26f8a0681bf0a0c14c867706fe156c1e283c31e2e3c6c06f92230ad6163c42887b311120fc48778e21014a18f423e94171cb6281a06fc3c305060a6433b855b0e7a006c01480df0826158c42880b90b1e412c2b780ab1405037e1e185170a5216bc2e080290dbe15a42ec91bb08d653dc393815702b24e8c06f42998dde16642ca82988ddf0f0c8d98f051e06185a33bc55b0e7a16bc2e083c30c7202b484288370dc228dc44884e30f1a389a23fc6c9235d0c0625583008507089c23f82828c070e241d7447f87e611fc1bf94170b9b22443c680ed21dd11fe00d8029092a0c0405c83c3140e) (q (ReplayFast.packedGroup 6 0x16bc334842f0ce51f7e2db85af0b820f0c0ad833d0686058438686e109c6140c3ef894523c119ce1f883c3231640dc8c691770bae19ca217c5bd0b5e19a41e18941041e10ba4a0d1ad20ae145c107825d222d24461e1842c89a70654269802a921f0fc42de85af0d4a1a843bb866892030e4c33a80c9287923b60188e9f099a3ada464c18f01a922f64f089270c8627e2425c0312ebd1ebebba912a8c7308440fd82131f890fc61f884f5819600aa217c901121e190c47643f18cd610bc27a854f2ee619ac1f8842f09ea18e42a789b90ae21f642c7834b131918e627a842f07e219ac42544f587e2134a248c4a5094e2782217c2a7085e276c2488777125910be153842f0c710ffe8c4917707fe45fa217c4f5054e124434883c3085e0ab404789108c73088c4ff4491854e0fc450c8491093228b2248c639054e0fc450c854b09ea19ac2c7884f10a2499c4128a2d087212443d786a70c7a03848cd47af8cd60a9c1f88a19145a10e431c854b0b1e213c933849109ea0f0c34591dd0f5e5a64014967a8c730a9c45e44f5854e13d431c88bd8ade28b231cc2a707e213d446489db0c721a3c2a788bd10a2215c3d9880512e2264c1c383850706239c4ba89af02ce091c4a0921a9327276c1b88173075e029419995f9122125c650c8f3f129922f624a858e89eb153c24a866b2f0e15c439788c907e2153c24a866b2ee61f642c789b9117a0e3c4278851133622549338755137a10e4248848d0fca030c27a95b31395232631c83f10d2a1a3c2a78495054e19ac50e88c90ae21f642c7834b071e21449f5899e919328742db85c112e2239c38688c892e30e6c6dd48c9943a26bc1e38617125a0484092926127e2292a31cc3f10d2a1a3c15389710cd60fc424a86391097063c46446398a9e1254153866b1326276c2b887d90b1e0e5442788bd112a212c3aa89cb0dd6162431c49938cd60a9c1f884950d2a1a3c2a7977312e324b450c85af003600a452a80bf039e2534058906504be40924b7d14b040e449a4b0c5710ea923fe2c684b287e30fc4478869512cd0fc615383f10cd623fa4afcfe112be3fa247fc92d0a9e0a0c3ec88ff072a063c470480d8b9e010c10993fe87e31254478828307e11f7e3ef880c92bf0ffc7fa4945934a1bd437b8a4a928300c4136479b8f363ffa496c28314b923fe4ea977314b923e6018836704d923262a785710fb2163c1a5839510a24fac4644639878e13f223ec28312e111de2068fda88cf0e9c52142a792c223fc233876b12ce0a9c29494b912be280c96188f911910a9e3b58967003600a4930865d017e280c011865d125a00ec2b7818b0e6e488c31c85871192282c1c3818125864e44061895f133e0a9c34194c31201119e47f818b06e20a0c2a783c50786285423388510f6605cc052847708fa197c481d4d9128911de141818b06e223fc50a846710ae2014beb89ad10a21ecc8ff81070e6e16dc2d780230036170429885630dbe28f423b95d7075e548c4c9838511c20adc19c89711d7e0bacb6893de88ef0a0c514828303160cbc4c9837111fe28542338857100a5f5c4d688510f6647fc08389610a62158c4b78a3d1dd62512233c18b06e20a0c2a783c50786144452389030b0e0e0c19497d70e8a1ffc05287b323fe041c233849508ee158c28b8a3c88cf14441e183c70b1e15cc28b927508cd23fe0c583710506153c28888ff12065f5c4018829128222ba4c6d3eb10a125be39b85b7056e0ce490d82e312e206d4961957111c1259e737967092c3482c3fe818b05060dc428897d7120623fe3b588fe928315bc486c4990b1d240e1e38a47135a161c09f8dea91ff062c1d5858d032e23e6761890d027204dcb7f48af850628a2452c3432bc901a6109806883e750fc428418b804600a44a0896701aa23e40c588a503e60a8c457418b8052008c06a81f30316258415189028317008c01480d5018e008c0f983c30446062c47f95e502c60cf4890842d0d2602520f9c7730d06395c14991352bc9062e2db85af00460f0c0f995e502c60cf404a818b10f923e64b38029004603544a088f90546255434188f928fe0aa448f4967831e059c0698638928359944a0822313692506314808f2241243601180290b160ea4785967c91f756e418940958ee60e7404a87630b0e5bfa470c28311c1235e1d092ae8c731cdca4541d38cba1d2a015c8fb0056008c00d802903a627441b8863911ae58b472d87b30ffe59e452c876b1219235e31c81d313a20dc447d88d7078a0f0c8a29671014a39bc0b6876b0f6629643ff967891e3159c478490d83a6274447d85bd0b6e16bc00d85c100520a94155896f2ab6091c737865d017209ba33bc9e72efa3f4223fc32f0d960dcc41b924d11260d3ca1844138dd650220e9c9410cee104c2d7802b00360f0c0e9811f02c20d1c1118a53039a27d423f8431085a1a6498241d3928219dc4b3896f0826263446b85b700462cfc4d4927d068e294c48689c503a6436259fc98d11ae16dc2d7802300360cec48681cd03e6271452990d903f64342529c5af0b821b843728a378aca28463bb944e928319dc4b38347128127161e183c70d7e1b2c3668a53138a28da4a0c94112de0a6c48646778cee294c2098a110eee295632e874b24c21594b7c4a119282259c4b782430cee294c209898d06ee) (ReplayFast.packedGroup 6 0x3d740d881f9010a178c80e8f7f0c0a170473c80311d7a1cec39c85370a7a13f427781d7063627b440d85c7266e183c76e81ff00de37b40ad8e9305f222120ebc1b11e7200c475e861b03f63b720d8c1d703763d7479c80850a6e1cdc29e81b10462102c2018ded1e9a08d47b1939f2ed212bc27e85131b4908c60188ebd06ce1cdc78d97c907f608d47a6869904da3db412f8b20836306ec7ae80850a6e14f40d88219a062085418384fe836314dc29e84fd1efe08640eb81bb1eba3ce404281b11d263dfc1ae83630816186c6f68edd063a08d417c8b548363075c0dd8f5d1e7202149c08edd0dea4e0c3eb928b081606c46f6421983763d7479c84e9042a13bc7bf42158e721cdc306870a83af06ec7ae80850e6e085427482191dba08ac0eb888316f1086600d81bb1eba085439d87390e6e08647bc860b046218942e389fb09d21ce439b870b110508c600d81bb1eba08647bc860b042a13a479c80311d7a1cec39c87350e6e23f45bb8b79268e171c7be85c90bc63c6c11887d727060bb437d87151efd086610c866b03a20d9c1ae86cf8522217210cc01b0cd607440dd8f5d0e760d9c39c835d052209ec4ab95a8842b06ec7ae8f39010a086410a8f790c020c6c40f87dd06224a8c76e43118a6e14f4188431ba5e20fdc76e806d27023a4a10ac01b043206ec7ae8f39010a00c475e873b0e7214dc39a853d0c16085447e8b77268e171c7be85c90bc63c6c118881725e23b74188d381204e141a118c04324be4a2c01e86cf0365085611a82151bd908660dd8f5d1e7202145b9822b046a3b746f6806f25e2207c3ee91411ef2085607786931e9906ee118808500623af40dd820104323b749b18dec83773ce420480850e6e409c76e82150e1e0bb418381bb2599085679c84090bf613a410a92f084631c747bf421580623af440e88671ed5021610a8efd010a40c43e542159e72006c10a81a304623bf40188ebd0e760d9c39c836306223d7430785c70bc2178c2ef97531efa5f247b6826d0592097c5dd4311842a1ce429b835d0e6e0d8c29e8311247e0c5a188c2150622414a10ac2ed1dfa00c475e82311bda085476e8f3927061f6c18d89188ce7031c61a460396720ca459d42318c063b7439c85370e6e14f4118923f09f908c679c861b0ce63bf411887cb8e423dfa339cf391dfa00c475e853706c614f474984ff09e2057473c82e3058e32a230dc01b03461cec39c840907fa3d7478d860f0bc6171a301c0311d7a3bf410781571d263ce40fa8db30fae4a2c0d8c0311d7a100c20483fd1e9a3d7478d941d07a6388c0d88f6c8bb316a4385431586ba0d8c3758315169917060188ebd0b82083c77e45c180623af410881611bd916f625092008b6f0e1c1b8854f2f1205ca2d7c4bb09b9141600d826f04da025c94444f580360e7c12382b72436559c0b59445220e00b4b94964c87e30d7c17143c7a46e3dba1aacfcd1fa210147e742a7803658a2141cd1f1b0632dc4c28d7a8317041c8ff40cba43e4824961402b86724fca00dc0cb0056006c0cb40d382ae140a015c4f500561634153816701a60dc4141851103161cd42b287cb11a6488c36d81070b1226248ff878d100659e4525418b878e0fd4523402b832200ac1aa83c707e906261b897d681a7006c0c589db07e2141439a80cb0056153c2b885af0b1e065c427885102ce22543d994d9123e034c9118187031226f490f927712a916be00d8495094a23c44dc45058036256a153c2a70055134e27b8f7e89230dc4301447d84223782014c3a30ecd008e1cc924a8037006c248819500560a9c0c788e1125a11f4a9787c5113e487c457401b80360fc4011802911924c42248c01b00521974bd3877703a6294c1a1943b27b60eda217c57101b90f16083817087871dbc95c40bf9f7e07fc10c916e81770ed411f401b832a00ac2a7801b032a00ac0c788ab29ae233200dc18f003612540ca802b01760a9c1e140bb803612540ca802b0ae6163c42887b3109e482c05d952f017e0e649058e8f01860fc42db80232d220a4c1af939b067a46da1e1c94d11ce15cca6943b99a8e083c10981fb22a50d5628b85d8817f532c48a40bb86aa02ec1cd81950056006c24a80be8177008c2db80bb06aa0e5c93e8195068e006c3bb89672b3a12ca1aac347031e0edc00d8495032a00ac3bb80bf91c215cc05f42238e5e0e541aa40bf8a9e0a0ca6889028177006c05d869d2cd102ee1a392110eee02fc04780ba817f0f0c21880bb844627c200dc1950056006caa783c501764b1cbd38517077102ee111801b2f4e27c200dc195005610bc248801a812b186c747401b885e16dc2d7890f0c560f0c269801b235a46fc487842f07e216dc2e080bb046a0cec7f680950e1a10044ff899d000502ee1e184d3003646b48df890f085e02fc11680ba817f134c00d918b078646b405f912b0bba07e41f891d9237e4584037850504f645043eb928b1fee415c9a490af05263982282c237017f134c00d91bf078646b4487842f1ece02ee7f684010175006e487842f0d2e088c00d8029017e141482e40bb93c2249c00d802901764c7a269c63d085e0fc43518777044622f2217c90f085e1ddc00d84d30b5e18a40e5912b003600a405f951120b910be00d8029017e065401582a709a60fe4488890f0c523d9c89587df0b7a))) (q (ReplayFast.packedGroup 6 0x18443678f5480cf00c439c873506c64ea42f682e30dc10176708812d1ea100060008085076a166498a403d8ab61d12000c163000100de297853d2759000601e804301b60214018806702aa00048958eab1d5e3704751841f0b96087c8fc8b130d42218411d92d50df20584716400180621cdc07d82f3042617445fb8b1304760174431886125164b5442a8001006a37546e8913f269e00dc6f0405d8426017478f85fb1ed50176109805d1ed61bc48138f3282ab019c021873b0e6a17a409686690d1a056c79e81551bb1056e00d815b00621ce439b82f30426248c5fb8b1317de53e411d85f503c63dac5d488630cea4a2c3e68e1882b700c40d740678062019c096815b035f44ac6e080eb1bf1056e12e87971c19019e03380ef02b5058639d87370c260a2c344415b8062370412f8ddc80cf212c7a0405b8062016c0ff8eae80b7097c12e8e14808700c41b3826b025a23e201ec0db007a3cf4784805b008603bc6ec404386ce00c413582551d56177402180671d9e07ec96987d110220584736840f210d016e06d803d1e123cf420780db007a016c042815b00623aac1088dd903f63b3c0b08e6d00ea068c784836706ba14bc29e84df099e2fc412e829b1c22314434681af0529056e06d803d1e1200c475585dd0086016c39d87390a5e1cd429e815b0cd2111485f88130f0e06cc16286e11eae137426682c50e721cd43738d5b0d963d5a0adc0db00623aac2ee80430a5e1cd429e85e729ea3d5c9b088130f0e52cc0d9403d80b60214018873b0e6a056c8958f0500861774109868d1e8a17dc0dd9319227a2034431844524be4a2c334803d0366179c26494b31e8d06ee018912b04263c14021825510aa4a2c43193192279056e0b1815a835f006c02283630a7a025c9e0415b810a016c0ad841101de06bc3468de0835f00c46e082130086173c39d87350bee44f44068863088a497c945803d1c5606cc12a86690bce1b346f2415b82c6056a033c045035d016e06d803106ce150429787350e6e09b423a805b1e0a3a7c7848f0d0332175c12f821303762fd45fb8bed124a2c4c31f844f1c0a019c11d8dcd204e00d478a88550bf21bb42d340678452019a0ddd3191e11019e9a48ec500ce38e202dc52f0a8211d406d8031037608542f982310432016c00d821900621cec39c844b0822075c4ee86a11d6e171c30887171d710866018836704da0862118c01b0a5e150423a803106ce09b439d87390bea171c1188eab1e7a097c22589288463068c2fe93191d96112c4ee421581b606ec297854108ea00c41b3826d046208542fc85fd263209842258bed04be3ae48138e9684c33d248138eca846300c41b3826d01b608667558f3d04be112c2078bec842b14bc2a0847500620d9c13693190baa00c40eb912b08962fb415480310e6a18749ff88630082497c72c83cd05be132437141d78baa010c12f951a837700c439a8f411d5e3d4402185dd042610440dd81d72606218c92f928b007a06cc26482c50dc5075e2fc85fd0006409c76941bb80363d44018873b0e7217cc7b281bb0bea17f42e381a31da506ee0188eaf0bba010c981886324be4a2c01e86cd0365036e00d808500621cec1b385410e7214bc06d81a30c1e08ac81385c70d2e4d1c2f186910d3a09b423a81bb03ae085474c803104323adc38c8eb88433097c5898bed0422112c2288dd52692383210acf150e323c4a0ebc52f0a8211d410a8f051e1a08649a481d7089e381210cce551e01085600d852f0a8211d439c873b0346171c2e49027081e3d047a38f490d563d14018912b03320eec31685ff0efe21ac3e4935b2f82383410893491ba9075e018852f0a7a05849a484e503ae097c0ffc2611bf1075e018836305d21cd45fd8c0125b62ef20ddc01b01b6183c115808506ce1a441ae82951cd601d434e93810a6e063439c873b0346171c2f19347204e0d9c1ae82950e6e08bc0dd81d70422379438c8de883af08bc29e852f09ba00c42a0853726f244ac47692b11a9906ee5348b791652032c5b740f386ce0d74148803104da06ec0eb80f3082e103c6ea40f383fe085412f80f310ba3b4a10ac53d0a5e13740188e9711da09ec62841ff8a7a14bc26e8b1317e203cc47641d780620d9c1368eb308fa37847a281d7083a2c4a0ddcf0502b703bc6e640f383f608446e240db810a1a44042815b01b606c411a836706ba0a4400d853d0a6e13f439d87390e6e1a7431086251cfa171c4f689fb13c6255c33a80f2836314f429b84fd00620d9c1ae86910d2e1a74148826d03623b2c76d8ed7080612042778d4e836306c40dd81d704f62ca459683ef1661075e0188eb304be3d820ddc03103f60a6c8958eb909de100c62941b1806206c40fd8eb31d7213bc13d8bb083632c5c58983ef1635036e018836706ba3a8c76480db0d221a5c1488f2b04da3c9c13d825f03f62c2a06dc0311d4607e411a8dd1006a018434b8f270bae097c96987c901b645043488f2a82b714dc29e8218810b00c475e8f3903763d740d885c11cf2056c78d85dd07fa421c40492d5010a3b7403792f126ee13a410a8f7e810b021479c81bb1eba06c42e08e7900623af40ad8f1b0bba0ff4843880925aa075c6f684cf0a7a14bc26f938106224d8c74984d31aad075e0188ebd03fe4df476e90271efd056e00d8f390376) (q (ReplayFast.packedGroup 6 0x3d647988ef9081a17ec80f87e3055d11d633585390a7e4cc4a508121113e141c3e284751c2e1bbc5a844758dde2e1a1b1c1150732559c12392392a6211d41b1826d0386013c0dd821486c70e641db812d08ea09a417582472a62179c2a1868d06c6063c97d4543852a0774147452f803a58ea23ac115048e48dc13584750a5e07042f5839927c2008c319860b045d14be1cc824704d6489c0e08115243211d490d963b0a5e065404892392ace08c416c92370bd654c41db95e50eee06ecac8869b23aa02b425084a515ca35c4b0c8d6e8a5f04541cc824704d6070490c82d9246e17ac09683b70d3610cc3bd865f07d2138c0568d4523a911d61cc9237076e1a341b1d31100f2008a096c247022a0e640969573288a0daa096c1150732559c12383b7009a08543488399048e04540269567042a0edc34a8247025a09b41cc811505ae0dac0f7853106c6150c23a926d03860134219811b07d50d8e1cc8247025a09b408a82d706d605aca1d420f901e3f620edc1db041e087410d8fb8841f076c896821f1f69076e10792f4825b0e6408a8247009a559c10a868d076d04561b187350e7200c4172812d11f2179c36f836300620b8c1cc8367025a09ac88383b7022a193a096c36300620b8c172873b06ce150439c852f07320edc3558085017a0a54147812d03b617b434a84748d9f0a5477f82308d570d8c01882e3020e0b9400087390e6a057408d86df2ea6179cab286e900b62c7ca418b188c9f00c41b388f904d61a3410a401d803a004c05c462d824a0c9437b838d2425186e6fb817e8c0b15741ea92730a76137a112c2252c2917f608d920e8bf30adc19c82e68bef156405587448beb1cb42a987e481bf037c72d44938aea127c1f784928baf0dc444c889f0f661f140b980e11d1d17561af96908ba3093c32745cf8872126c3d0882701e2114c03f83c90861172e2f092648b8f1bbc2e0d27b0b79169e18387648a6f1c0c37e80f28a2b480c24844e58ae6567a269c37110a61242254c5870ec112063d988891bbe48743a0447d8b0615843b283070ecd0f36133836a865b183435c80f286370234044802c862b10142548835269d0c461758f6f270d0c1e30892610c6603ea01ccddf007243ba17ac58126fd0bce38893c50e15006e00d952885bf006c7e042cd8036570a164c01b2a81098600d96f684bf006cb61425d80365a2a09ac01b0269096e00d825a8463006ca10422f8036547a114c01b2791088600d956a8433006ca6e421580363ac20ffc01b1dc507be00d879883bb006c9a641db8036376a0ebc01b291106ee00d926e8367006c7a941438036050a0d8c01b24f106be00d94e2835b006ca774161803653e20adc01b29c1055600d92f8825b006c976412980364b0207dc01b256903ce00d85c6805b006c01640db8092230a042c04d264d01865ae82ab1625017e02583e6806f4f3418b81ee806b221c44a921e800300dc01a80010e7214dc39b853d247e403201bc035006e21ec01a8001006200dc39a808506c640340ed805f27520b8c991405f8e5200c474d8dc91d823b842fe80611c7e075c77a868d00bd018e19095ce806f000401a815706ba0d8c189949b201900d601a803700c5020600d973f2b51018e04280010102189439a873901b60cb404085e30bbe1a4434e803106ce09b439c85370e6e14f4b1580f3247e018c7728ea31e023da479740638a7a14bc26e80311d3203ec74d8dc11d6e3a7c10d8063025103ee39a825f17762c4ca59820f1ded020600d873b0e72020206dc01b0e761ce41b197530103036c2e3860f0c1a1a7473d8621036202046e840db8b725e3201bc035000200c439c835d0e6a0d8c0ab815d05c6036c022911d062640c401b832d025900de29e85370a0200c41b182e301f605540188e9b1d023b0477d8ee5006e225a0aac35d06c60c4c0aa87211d21055601881551db63ae479980370c124eca0aac2f509e6323207dc1dd1cbd036e018836300020b8c04283670a8214bc29e826b0d2e016c06d80fb1ec6137c0aa85e1025a2eec5e083cb1e261344731412d806204b20aac53d0a5e137c39a803106c60b8c39c86e70d3a0554096c12d1d363adc1658e5882ab08bc5dd412da5ba0b241668e5e81f714bc29e854106ce00c4135836300020b8c042873500b6036c7b18c01177a137c8428bfa81b71a7423d40679ace32bc8428d5c80bb183c1169614806f083c0fd8ec0806b0004042803106c63bb401a805d2d0608e403a806701b60b8c00d80311d5639b401f820f06ce0d8c29e815701163a1c08280f5005a00dc708826b04ba06b45dd87cf01da1e9c79e810f0b3214545e24037812639b40188eab0332025c722806527aa3c2401b846901ce3cf206dc15d0069019e01a80311d56036c776405d806a00c47558eed041e017478480fb00ce036c59e406780ce00d202ec0311d563bb41078363025a5e5c02e412d80623aac16482c71eae4ea473640fb87fa3c8a06dc2c71b31019e01883632c2d00d60188eab1dda083c1b1823f006a0b947ab82c9167a1e6c02ec0311d56010c586825f04ba017201ac0311d56376411f8eed041e3c8c6d7806311fa036c0338f091c4a39b401a8f5b02a23dda01ac01b00623aac01a873b0e7218542e385e704423d4206dc0311d563bb4107836706ba3b3c18a8f5b12b2) (ReplayFast.packedGroup 6 0x56428148c5a1fa13bc88245a7808a4c0200cc0190b4d1f4600c87d08faf00643eb47db80321f6a26cc01909b10c6e00c831a8a6f006429b430780320c1a23ec01908f913d600c84f48a0b006428242df80320b7a461c0192a25098600c826084bf006412f425d8032097209ac0190269096e00c825a8463006411842198032086241ac019106907fe00c81fe83af00640eb41bb803206ea0d9c0190365050e00c8142836300640d841af803206ba0d6c0190359058600c816082b700640ad4875803221d2094c019025103ee00c80fa81e70064079402d803200b245fc05b0a76408a432c865040a084483c45db89a200fc2ed48bd8c7a56d2106c35b0a721d9a05fc0bf1f7e449c106914a91731574258859a916b15342de48b1a4161392457d3fb2f4522b61d287cc915706e493f40539ede014c27148a78ace1d42166c1c105990c3611e804904710c26186830906d5225e15e94a88bb703d42ed48838a6a14cc9639559204521ee2ab84390a4d21be2c1855d0c5612c4435c7710b35218e132830a80d301a48954861821a134a409c58710c1203e1b6881280b7158c02d43cd80620f323b4c7750ed11e4e205880e882310443c94861827e5ac242fc0311b55217601893e08dcf157442f432d8ed61b9a0d3c1a706590d8e1d383628b5f15742d748558ace5e92429c5e1264908861ac822081b7179406d484b8ca6514a41ac7352bd907fe94081fe85ff0e7c17f425d8e6a097212fc25f1cdd204e19094f290231cdcaf8436186c2588a406c3572ee120262ef972e8fc700c4a4c47df868a552a110c36704411f6e2c392ad0ba214da3ebc5870a6e1d923e8c5870b4f0e742d346bd857e1af22d3c76f0b4e0f0a3b6c76b2bc111f63b6847c806b00d491747cf84ae430413c91728f9b1cd41b547cb815656d23e4c55b0f7343bc3dd8797912620da00cc79700311e6e1d3836a8f13197c93f45b98b72548a3c3c57d0c351cae2ac874483f707ec109916e8e2f057c26f47158aaa043419784d280430ddc72d40198032008447b82ad0e2d1bb63478292804f1afc0134619a94e166a302cdf50f7d07be19b81ee8b87548417243758b060dd22dfc583297916e63fe920b112a06822d8c3210a830dcca26874087370dcc1978a21106d0dd63b88eee834b1534a2141a3ac060eba0d0ce8f213a5282013c107241d00660d2834506ea069418f802102b2006448e8977132e0accb7a89c1004e065c4e694d90f6222549db89d70b16515c28889c6804f265c4bb819111720bf4bda89c68033068c0d081a506ea058c11d815f02b20c7c1cd8619003216c40c487ff10021ecc3c480270a8212ec155893d0b02483c28086bf0dd61caa2a0c2ab1269009eaeb8eeb122d006600c8027016e16c40c485410ffa1ffc90587b30b7224e47758a2e8b734e442868a330322233a2d8c2ab123515061c181890bee1ff4400920b0f12150415589388a831bdc9c8872b0d7e144c2a08a0d29ca27ca2a0c1910f0e181445f439b86ea0aac48d81890a9e200c41485bd125d0dd619f81a5834e5cfc0ab808f034a0dd4783974a86eb0aac491891b0a3624f40c888a70706062437687fc834b5cfc04785b90342057401085c3034e24744d88375132e0e6c2a088b9144a0e9c171870d13ae25dc2bf81a48a8300840c8851b13990e6e14f895286eb5cfc0ab81a3034e068475f88fb06323c1c45c83a30dd6254c062913b13ad090ea0886911d8500860108399073a16c412183430042170c1ce83970b721c341ba839903460e6c2a0829f12ca23aa2a0c1a3034223bc37a832b22ae07ec898439bae7e090c0d081a72c2d0dd61218021072e069c0d0891b06ea23cc1a082e302ba5cfa1bac39707320a6c4a8424380420e6c2a08399115a229c458824306ea0e5c45a838105660e74471872f032a23643dc94d88a8300841cc839d0a8216c64a4829f12e51506010857f072e0e042a081950b6216fca9782b30e5e1efc3e296d9113e4edc49e45bf853e246a2d8c29f122d150601083991226253c1cb839912a20e742dc85c303421c3437a83250a8206ac4778347034915061d8913084af09fc13d9090834b1bd41ba83252616095c898405b895a540a010c021034a1c5400085b10b861cd437085410032009c05b805b015216fc70d84ad258e1e6a38ac1a50b62170c01087350dc21c547be877b034206942d885c300421cd437087151d6e068c76c81fb11d6250c39b89490002245c49e854d0ae218a441b9683110e0cec44a93b9123506960108735034e06841a182e3023658fa010c1a5034e00841b5479b8f36263c3668a388f371b2c36489828f331e6449940218032008401380b700751e6610881fb1f8d1e5e00c81a50342009c437970e8f0f0644462477f8956166a3b4c5611dde12bc32d94788e2f0aa448e4715922e1b2c4a146f98ae615fc2be8d948ddb482ca7f892e8dcf192437387670a524982373c35924c214b431d44d984321362355c7030951193e19096dc88eb022c0db823686c71a0c3b442af8db64fba0f7c1df253104b67c58f811f4603a4804411584ea0eac12a8363288a04541cc9567048e0d848838215076e04b417382e3036a1a440f7926d034213d498d82af1cba18ccaf2847516b61bdc5cd46338a7214fc27e4475a636059c23a86f514c90abe72e800d1bce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x145c468494f921a231a4a6c6ef144525262bd8a228f0f1e1c511494580160c7c194832f134e57244c5491d8cfe1aaa1a8c3511239250e3b592c492830ea438395fe927b1c1c1b148338d0620ca49bc3a9259124b6197898a923b289c250891c92470aac49f4919a41653fc5114413863e104a454c565003120ce152896c892f1a0cb4f4245815a262a005c195092e002c12289b30a26272224bc195001624644ec8497032222ec45489c30aaa26ec3fbc3c1077a0efc41980c70afa0d443fb48a99026266445489ba892f0654005891913b2125c1ba89b6892f065400582451366125c4dd4919832a002c48c89b70e5e002c12289b3032222ec251857f0ab2248a48cc00b032a26ec2bd85811dde1dd44e98245136613a428c89c30322246445d492387760f041df80ab0f45247e21e80f291530e3441947799bbe156c9df417b831e2392013c8890f66377c013885880170914005877913be0dd44fe872f07120644460857f06e205ec4f4855501c624b20bdc00b048a1de44ef837513fa05ec4f78923130a27dc4bd85fd8eea21320bdc00b048a0dc43bc89df06ea27f40c888c10afe0e2439784af0dce24b43ba80e30ab627da005c19100161de446384af0a32144c1ba88d111aa2394373872f071217f43ba88df0ab6247c47b87211c8d002e45489370a32144c50d8a1f02f61dd40058a2682f7287c2c08eee8017002c35f86cb02f524e62c0935e926f1de44548a00926b06c401683e109bd24ce2d2893189e63c92454c49f115124be3ba8eee925b230445489e4923f156c48f48f187d216ba3bcc2450ef223c44f24925900a5a322fec57f0bf9247646f8833144d22a61c38833818e20ca3bcc4a30ef121ae1f2973d0bda1d223d3d3a502550916258824489571dd42cd424590d609141e083bf0322237c2b085c511ca1cbc25588c70eea166c73785330ad622a448e892511a112ae25582450f4d249e0a587072dbd23c624d87788f4f1e9c3bc486b924e0914478819110d62392478c4ab11e2249c122819111ca234474e9085112622cc4028189116e24a615b8339233923c6493824503222354472892910d7160c2ae886a85c30f5447886bf28025ee431e82e1258d248e2ad8922924f09140c8855b0bfa249a494c50d11a1249e255838906e61cb41e083bf0fea1f943fe888711320ebc3a0871b2909248e1c4872d07820efc2bb87e51132518248fc38906e6134c01381a28ff3209c22b47a78936232a255c195095517f62bd88ca895709140c888ba848b12c412287a7095617142fe44ab848a1fe42e284950956248c063891e92470e1c419891f94021de61dd83bf2bba15643bc4833877a0efc2be88328ff31e9c51583870afa1e9c12280c729fe1f0c3c587f9142e245e3ba95e090674a0ca7f47a7848a1dd4419857f077a0efc48b84950956280406387a6922f20cc2bf83950e5e245c491891f1401248e48b82450afe1cbc1e083bf1cde248c49889258aaa4efc7754923922e15fc1ca872f123f53fc3df855511ed245e12289171cde15842cd8533032a247449b82ab138524761ea902302ba10b248bc245106615842cd8581141228140ca884d136e26144bf48338afe1cbc12283c1077e518c41980c7126215649df94ca906715fc3978e8f0f7e156447b47f9877a0efc24d848e8f4f123c41987c71d1d1e8ea0c84528b4b0f041df85270f8e05fa12cc3732a45091612c85a5048a0e1c39683c1077e156c3fa87e50f621efcbb280e1030116962be857f145615e42be856b048a0e1c3b885a524560ca450f92c51341169645c8a1a848b1694122477f8abe1dfa2d2c1950aa61cb41e083bf281e221c3fa857d1375091648b855d048a1694258859b0b0617f60ca89d88b4b06543b889d8848b0e542bf872d07820efc0ca89bb0ab609121e7c3730e5a0f041df87f50ffa221ca9187272885096651383c1077e15f412c858314b61cbc1ca81950b22274ca7f83710f7e57bc3d987e5142615544418a3a84b30964522857d032a0f3c4e98547018e15641c38a13030212ac3e2859b113e1dc4bd18a5a8b471c1c281425984b228ec2aa83cf8afa0f041df819513a6031c1c38371030257bc3df8a130fca157c255872f0b361dc452d425984b20f54509819513a60ad61c3827786e257ba12cc55d0b5e53ac08d899106ee06540ae815113a64d7c1c388532bde10d42558a1281c70f041df85270f8e1eec0c080e302e5091629387c729fd05ee2fe898080170e1c1b9872d0b4a003c0058009000a168c42c95550346221c448889306520cbc905878d021e43bc3d187a7079e0ad409587f902f6096413b8244923710fc0d849198e5a0f041df89c91376156c29387c70dde0a1c4ec881313311fde8b887f6922f06544e1491586e60e1cbd549138b12515a488c1b90c4a08fa487c6d501e5240e118818c8833091c15e826d246e013c016440d881a46d420091ca881b106420691a89203367c6d4908519a114864718521120123f646c88fba4ba0082217c557085d23de1df83c10fc923ce1cf94ba91e3158caaa8859020e2244adf93ae91df0a2c04b959a91db0e7c19d94ba91d70e241b9854d075e1c8439393fb2ef1239e2c785710ae6145c57e48e38726128433a87d891c3197c91b48d98a9610ba469c65d0d45233e27984ef21f923360568caa9193) (q (ReplayFast.packedGroup 6 0x1aac196400f860e13f2004c00b000a159432480190ae606cc28d89fd0012041cac68a1724c206cc0584009836621344ca83770aca00642a783bb07820efc0b887b10fea3c6473b84db0e9900163b587db0c92002c3c780190ae606cc2a7851b000a27f40d6858f142e12645154005870e002c264864909d200642a7800f00120014427885110ae482c3d9880523fa05c4b3b97d70f4e043a3edc76b03661ddc4ec478f8aca06cc1b883770f1e1dbc15789948f1f159415789788017002c3b5862c801700642b9854f0f1e23dc428800b0b1d1e3e1de8f368c6b17b41f2462d836618b400c400b8c9205dc00c800b032e1e1c3e885670c6a12945004787836618d4515474f8a220062324c0190a22287c31ac0190a9e12843fb41b38032153c1e083bf0e5e15c4a76889910a2163c324874f036624cc1ca8787276e268c0a98635130d1e1e1e083bf003253b444c81b30f7e52842b8854f10a2163c7478485072a19243a785650e5e0abc4c0863586ee038a0d9c6490e9e159431a80190a9e0f041df81b30f7653b44288787031e0abc459851b2f3e2304083958d11b2231a3c3c635003214443bcc18f11a91d3e31a874f031e192400c85710a9e0f041df94ed10a2163c39787e7112206cc3dd88df0a360dfc22b90ef10b257ac46081070d7e5394463474f803215c42a783c1077e53b4428858f0e5e1f9c44887bf113252847478f25090a289c327c71910b1192631a80190ae2153c1e083bf29da21442c787bf1132063c46894a11d1e121428b8a1a8c6b00642a783c1077e53b442886350b7a26ea31ac01907820efca7687ff11320dc41c497790e420eba058c0190a9e0eec1df863d0cba02c2316c517147d14562b281290e9106ce00c854f07820efc39785710a4d02c64a580b11e7e1fe43db40198016006452b8949001606cc4e7801914ae0dc41c48515063e18b428a831f001606cc4e780190c92295a28ac00b0366273c00c8a570a2a242c19986350c9319243fe84908c93002c46d81b3139e006452b83890e5e0f041df88950fea5214a3085550dd61bd45208a352caa269a31ac00b0366273c28a890b0666006452b8371071218b630d849102421ff444a948528c21bac2818a408a2b002c28a896d001606cc15289ce8a2b002c28a89a70366273c00c8a5706e20e7c0ef80ad131618b419788db1f1e5b4433595828c5b077c00581b3139e006452b8371121216e415b892c8a2b002c0d989cf0032295c19486f50a2a521222bc3c1077e1de20d9c00b0366156c52885592f4e283a0d9c00b077e0f0400c8a570e5e06cc29387c7031e253446d41b3801600644a48a568033002c00c8a350366143452042458ede1d3200cc00b048a29442b28635139e1dbc3a6884d0da2262c005824514a200642c588db0ede1d3493085e70c7a06cc52083bb077e5e9c5088649035e283c49f867f0ab202c426c8457134e208c3f7862c8c6b002c1228a510aca002c1228a510ed6513c49144d586e204942bc861a878b0e1c3a241b380160914528876b0366161c005876509520e741d389cf12da135433d83c489ab002c1228a51053a074c49f43c580160f1451a81b30b0e1d941ce89cf258a269c254824514a21afc327898b0cfe056a1e2c00b0366161c3b2835b048a294439b84bb0aca3a9c2a2432d8e6e083441a85450c6a49820d9c00b0e0e269c375832d024206cc4c5824514a2161c26a8a351152273c42187f1100206220d9c32d09f6161c005824514a21cdc0d983c5146a1594a78895729ea1f6c29b88db0c6a059c2a241b38016091452886fd0e06161c39b837106f6273c49f87d1073a1dbc298874f0366006cac3874a878b1554005824514a21c1c4d387030f0e14dc0ad878f0e96229c3b78a0f139e25141c187452b9e3cec05287ff127e1ecc1e289668f0f0cb4090800b0e0e269c2c3824514a219ec1e189cf128a20cc1c1800b0f0d20ce09c88da8f1f0eec1de85e90bbe469c39191a4865b002c38389a70dfa1c0c1228a5107760efc4198a350aaa0cb4983867b0a6e13544c5874f02b6255c49f874b0ace0dec31e8a0f0162115c9e9882a89ab15541bb82b30d9a0c94086878f09a9194615983252de90cb60058833146a155438389a70b0e091452883c3139e0dc44a28383065a14b42b38a0f03121d1479d87ff014a24fc3d995d702e2262c08389670496194431d49678e0614dc0ad866303864a9a196c00b0b0e091452883c3139e25144198a350e0e269c381832d0a6e0e0c00581890ffe1eccaeb898b05be19843318966865b002c122832d14a1259e49f8f3b141d215633d832c9067002c1228a510aca244c46d89570fb7002c2c38707134e091452888a9139e25141b895230ffa482c1c18a230afa4b0c0c0896d018651fc49f8f3b141e21543ed4245801609144e78833001602b44c5855b065e1b2c15682a505561504485896d127e5a7c4d348338016091441989ce848b002c1228a410ab61cb41e083bf031e236c2bc87f5110e02b441b898a92331c643a044d587760f0408684d4848b002c1228a351026269c0c788db071a02b44c5922f1232221a122c00b210a09124b2c3872455256e0459653010e00b20c6c589028606324acc24b049247ca4abc75f060d255628b8a3a92a7144452249518a222352499c3c1077e4fb41ca893291a3) (ReplayFast.packedGroup 6 0x2a7a1a8cc7d09ca1ef41a887be91a331f4459c5730a9a0e54bc490ef01da0384bb3487390e60a8c5aa86f51735170e2e181968f1f0dcc90b95228ef303b42c746ab89661a822e1c92b0b861aac15582ad18262c6c60388b510a2215c4448805245e06245e1814111a11aae69b868597ca535c69345c391660ab43c785c3172e369405683892d1e3324b42875b290a19acb4f86851a05170e1d281670ef2170c35588eb1b211de616286ab0ef122ce69b8d270a9a16f442887b308de22cc68e492b893224ac496cbb1054a2f92495c92b054a0ab463c8b310ab631a42de885111120f046fa492b988a0a8c4958b64885f11bc92e842e925734dc693854d0b7a21444448df5036a48bc64d48439b4e063c4218b00924b0ddc0b949238b7a4974aee40dd89ca482c42785730a9603723c3c7871b4d242e40188290b7a363a484c01d25f523de31e95d291cb57bc69347f78fee2b3a46fc1d72c85236e60b94d71b212356312895b29f9234667c94d717a9170e2a687ff1006222441488b50b85232e5d894d718d118b60c78aff041a58646d2420d8ee608322eac54d0732063c460858f109e21443d988890c5a0d0caf293291e3a305c2ea8a888c5b1534994862c918f12842528d6b11c2029487787bb1126170a22bc54d08ae163a460c56b2f1e22ee3b994b8916715343678d27193607ce0f985bc916316f493d82868833153445984191161193e062864f09c91ef62a68b03199a1ef427248b78f66481a453c6f517a910662508419180e229c27248b38ae61062458c58f29aa213c4588a889153129ca6a45c18b8213921e0c1b507811f9e4448df5245e06d455740478fce011a453d38929b1193e89d87bf1112193a439cc7d0dea30ea436d53b08dd213605580a917f91e462b9879109c9210e3778d8e900319e44398800906b2c0ca7f8d90906715ec7c748318e724a72416c389070e2c0a323c647104321b4400403984323b0a002c005007100460028010900300144104781800a1e023fcc6c91b3508ae1c38385153d08267478c7d25863642011c63d001a177c90882472622008c326822b0c1e54d4079873904111fde0658d268d9f0e940b3865f048e4a0491b953111f202d40dd95670d9d1f9e06280c718d11f6e74787c7a29a03c23d3c0ed202116de2de85b68f1f091c1d281670e6e162c1b186832a920dac92586b906161c423c3c5251b1d1de665d8b870e9f07fc0da864d24fd1abeb6b8831243d1aaeb1c88511169192625084a51ad50bcea9882f28c5b20dc5e145c3906e32ea2dbc58f0ae236422d2c4a11b1d1496250852089b70e7c66e449d8b6e0384076971289330aacb934457ac72214220cca9f053e2a221e7c2a314e10f0641b8c26877f2254a2d43bd83ae1062138c52509ce09c416843bb836a0adc2e14351836a37d2196c6751f1d0c1e2c7892510ad0836341820d074e492ca3f8e570e6e599c950925a838f1ff444383af0e4e06920d9c6f5101d014e0e391f500a505ee15b8337121104ae1b993b924065f5a08ac247073e486cb04953111f207ac0eb400faa86003c74741098eee0d0c90840e38686045200cc559072a1cac7739764801f00143658065245e555444880f502121e3409590ef27561eb2004c76b289d001600c85110366287c00280c302f500160d980190a22287c00489c906e2038c002854f1c8604dc4d1800f0b7906ce07180050366249c25d80190a36002449b80c302f626ec4d083712fae0ca41c187ff0bee1ecc50091ff020e408c4f2417b80320ef41df817a8367006428b800501c60ea41de83bf2592030c50d817b894220b2071c62d036600143a78a49016312ec1fa400fa5765f5a005c7b1109e221c87795eb0b1d0016002801912a2001400488bb0366239400c800f00162342007c0050032153c1e083bf1006201441488cb0ade2434293858f118e1cb424e88df118206b4468400b8312204c45b4009801600140c788df0012006446885110aca1f4446a400b8e5a001400c854f0016063c46884bb0a362304465856f08ae23dc08388512046253a005c74f000a1de2004c005036605ea002c787003215cc2a783c1077e002c002872d06fe149c3f388f70f8e1eec448885102e621643a1858f014a57ac927863d0012125450289c32af61dcc50d94b92586258a002c00b000a255400c400b800a00640bb800b0e5a0d42005c005003215cc2a783c1077e1f9c448800f00161afc42c80b109d2254a058c005077e0f0400c854f0ae61f9c448800f00161afc42c8a45097623dc428851b13ee408c058400f803215cc2a783bf0782149c3dd8005020e115cbcf811b1321002e00c854f0ae60efc1e085270f8e1e1c002800b06960dc41bb837f0b4a274c4c881210d5e26ac9c88a450976161c27f400b89c60efc1e080190a9e15cc3f38891000a002c31e8e21001e284c1ea87f313ee12ec2878a44801f0efc1e080190a9e15cc3f388910c7a388447b8851000a003a005c0190a9e15cc1df83c10a4e1eec0b980a52ef623dc428858f092a1f9c44880052536002c71080b19426003e4868a26801700642a78573077e0f0429387bb02e6029447b88510b1e00142278a1300160e444ae9237265224aa005c0190a9e15cc47b885101c6163a004c0190a9e15cc1e740058c92002c25d8565000a00242c3800f0952))) (q (ReplayFast.packedGroup 6 0x4edc67e47f9827e00aa3fbd7a1197d1f9e1c497a1276e3222031c36d00c51c6e45a871a826704f409947cd854a308a3dec52515d91e1e28b8d248cc7198c37247798cba48da38dc8d90d6b145c6b44685848e09aa324c357295118b625084a51a3116e628b8acc8b6f2d245918525168116961238587074e1a0c1b186fd0e06237a099c13300590f0e2d28047012a19740e9862d09320f0c91b92110e66549a24cc3972dd50f0e2db83c3008e025450885650b4a39bc2a784990b4a011c73785b70c5a0f0c38780951422159432e854f06860edc1ac958f10e616e407390c48787011c04a8a110a5216940e9839d22360f0c3b2867f067a1f4a316c5b7008e025450885650b4a1974737854f2cc6599c1ac839d04da06d424cc62d094a1262316ccf1196a19446b944998932239a302c38d0bab0ddcaf745b995ee15cc2c7884f2416139428b8c708b6f063c04a45a5808e1ddc04a4499909e214444a87b30042126466643cf837607ac14943c183760a421d8cb970552304a190c0d9025909de1d883412869025602383210eea578404a422ba9d21bba04ac0470642518c11583c1012a0aac4168bfd151209dc6034095959e349c0638d1d17ca2b3c04a8d3a8457011c19094630b7e08aa1e0c19106430c8469b8047015a33241e08d8d0b4a2bfc1c394ff24161ff41e7968d1b490f3e3b58e6f079d16961528c7909960f3a1e0c3211a6e011c6bd8d8d2bba1ec490582a518f216946d28f0b07811696aee87b30ffe02b4b468cc8879f0aac609435390ba0a4a190c19706a60c841e78753071208ac15582ad180e2c6c25083710a9e16dcbb9884f10ae19ac44a88052ef20ebc375831f11e6106222bd57f00b622fcbc5891a879f0d4c02388db1e1608aa1a9c04706a60c841e784cb032d0f3e2a783cf0cb60a9422b8c690b7a214442b87b3100a5d94b4680a52bf2309a1e7c76d079d132e91995270bde196c91b804f048e059c36783a527ea1f3476886b50376212c079435386420d4c265854f109a169446c88510f665d922d2c2ab17f9132e19083530ea6011c32e854f0c9216dc42887b3099648dc052976489970a94aee8c5e89334edc64643538642011c1a9822b11b63c2c0cb4353808e19742a786490932549c1239237009e4c0423383528933153c1528c5f124631a2190c0470642347434284991a76196c2a78d270a4a16f4622884f10a248dc90587b3014a1bbc0b98acf06ee1b3c64d44998ed639bc34243c1ab9a2bfa1a9cd7f2bba1ecc42885b68643011c693854f0b7a213c42887b3104a15bc2a780ab1cb60084796919b109210e41a68c9b0c7a1fd4a7884cb1a5d004699b8010808f011c1908353182a0f0414f8c7b05522e641a394d90f62482cb13884286a70c840ca804706420d4c0718ccb048e0e646d1820d1b4e15c40c78b010a9e0ddcb4883952f1205cc4278778841b593c106435398f60a8c5cc8353078306546d1435398f60d1caf287868643011c69c82ab054a0ab460a8c7b17320c842df8da706a606441cf81df2c122c021a9c5bf1b4e341437a819116020d461a981888643011c69c82ab182a0a9463d8247055a2e641a88da706423414b29833f1d8e077cb51847504622c02190c0471a720d446d383891b4615c41528c7b055630540cb854f06e216942c7885110ae1ecc4028e5b075e35f419086cf19950d460238d391b460aac60a82a518f60ab45cc84971a0a153c4858188808f0d440238195045616fc24c83c10baa064419f81df0c0a0dcc1558c17151205ec2dc832f178518165f28d3b159e4ca4b1e87b08bab08ac2df81910baa0aac60b841904122a222eacbe51a76337456792e92651170e69d86f519b9126615682a917c90f0658d82ab16c908ae24c892c808f0d440ca8351008e08ac15685c30b7e20b4123855b078229c45cd85d704125284a39862d0cd62d545bf839f0abe12bc32f9609052a1aa40f4809f08f50f062ad85bf105a0f042ea85d704125a8ca398cf929fe1efc90588890ffa24522eac82d106a1efc3028889036a48bc66644db865217da1e0cb030fce1ffc0c4968d157e5614557422b808e0d442df82471a76170c567822b0f62221c87792431c4108ae2bf88952d224ee426d42098ab6175c792404788ae170c2ad822b079e17541528a9f008e08243df860511120f02316c55b2bba17dc3dd871b1126510a2eac7f7188908ae1a887710b06170c22b822b07463bcc19f876701b2011c33d82190c4a42f2115c5c306fe0d442ea82a5045630dc19485f706ea317a2eac7710b06311456783911dde239468e45c383220d4222bc45716ca0a945984457855a0a8c62243cf9a760a9463e435186a20f3c60980ad28da33221e7c5c306a20f3c0c7862d0baa115c24a84a5094e566444787bd116635fc6b082e10ff11ef6ba48af705c22b72316c6830ee6175424a80ed117a1a8a22bca891166305a20cc8a7182d0f3e1e78c13053e31e21e7c8cb031e10621a8c5c306a20f3c3168c78879f0a8c5cb8347031e579457f8da52a5e02b43df923b19910d462a685c306a2038c0c788c1118e115a1a8c5c3031e0d441e787bd0b86063c1a883cf0ae6011c06c854d0ee657940b18fad01de03a4bd84351831e15341a395e511a222cc1a848d195de2a7c4718b028f7b1ef415188d08f7b22cc5cd43cf879e) (q (ReplayFast.packedGroup 6 0xd6412481c105ba5f5c0c680d72e522c921a6c54f0b7a215c40282a510a222244658491063e0ab41a6441386e2319429084912ef20e840a58412893b0a944a289292bf20ab4beb8b24869b22dc59a41ff82ce062c24e8247074a1b3c940953103760a4414a958f0cba19344a281d703fe07ac1a6884d1132214438d882c8b63362c9db8cf68a435f5c61945079b424edc680449d8a2e0b7a1a6c7b3111257746b48e9d1add0b7e1528c6684bf159c16f41ad909614da0c5c5b70316097c1a6849d035a153c2de884f10a2482c3d980212f3e041c81e8ac90b8e0a1c691881319ad06b656585730a9e141c3d988510b1e18b44cc81ad1a55141e010979f1a32041c81e449d81620d3612f818b069a1e1c250854f0b7a213c428920b0f66575c4c1896d018e0a1c69a974d19b604842d1434d84be062c2db87870a9e0ddc2de88510f662224aeb897f02e6029491781390b6234ca12fc18b192e12842b7854f0b1e213c905825f01622a9c063828702fa1bbc64281210b463282138c14b1225097e0c585171931089e2a7856f1cb602ac21c8f2d069a089c424418b8b6e062c25084a50a9e097c24e8ae51556173457981ad129d097e2db818b04be02c42a784a509420cbc2e682710f661ffcbd0834f070a5bd46338d6909963622138c54f2eca575c0528d691b1204e42d8425f8b6e062c25084a50a9e32c432f825f0ffe145c3d98cb92eca0294abf425f831612842528cb106e25f5c64495b304be23bc660838911d61fdc26587cc84bf0cfc1568b40831716340cb80b10a9e062c2de88510f665d9405295dd10ae20142db825f2bae04e428382710b625a346bc42718f66575c444854f04e248bc6d045078a9e16f442b880500c621443d995d70272577444485070b461db4677450780c648bcbd082ad1a020e145c9849718e9097e2a7818b0b7a21443d99765014a577442b880504be141c28b85208b63199c2b3923329be500c256847b08f221d4a664521998e32cc2908667246e3092283c517198e23ac662425f8a9e062c2de88510f66577442b880504be062409c85a30eda321a12fc54f0b7a214442b8805111204e42d185068317097c0c580b10a9e09c4183c5171b1509c62b88306831702c40c5825f128609c428b8cf684e30cbc1b8854f0706194415981890bee1d143fe87ff100635a405287e91052199c919858f0d7e09c20c5c93704be153c2db87e7124e0cbc2d88cfd070606242fb87ff1ade1ecc0c5903c8b6348bc3658999112216c4676878d00411f9e2c487e725521a0c477833f054a20d23f3c7e71b12194467e47e7a10a1b2c2d88cf684bf153c12f8cc10ae25dcc2c782a5055a19ac427885718462d0444a88052d3e1f9a12fc5b7133e32fc4d084bb124e32241c18329265e17dc12f8cb09343145c65c499f8a9e145c65c8999124e32c464480ab07060ca43a2499d8aca1daca9c499b854a316a4ccc2ef295a40f24cbcd97210a362a49ec587127926565558ab50a422a424c9c51b15b1262e2a7849c93072b34aeb8aa692eb25d442c8891105225462de89510b1d25d6b8c86c90a362b6a2dbc58d0b6e065a4b6cacd0b8e3492331c0c5188117362e688368b6f02c42db84a1094e145c6a644779086148423b45b7ae1225d433185b690c33f3c07290968cc70e9426595270ef2260496445b78b1a25d4331865d130612cc91994df130e5974380896d0dca5afcb2f85ef023e4c3c14b971b063e0ab415285b7165e2cdc2a78860930f04e4281498392ea198c32e83f50a5613043a886e529be500c2f093208cc71dac33183f492f7334caeb8da08a0f141c4bd48ef928a04e42c4870725524674477831892eb5c242c689830966262c4ba4983827216344c98975074a4b241fa80d1019e14ec261802d0a06261c4c1877c932704e42a7897507ea14ec28186eb13065efc0334983848e25142d186832c0a18ec4c1853693234afc139498b8272197c2c483f50f06262c05a88c0931f5bec0b2498babaa09ca4c4cd0f2bae324a331c52b09821d343319260915b091c4564987afaa012cbe149838c4a1a824bac51b0a2e25d24c0c04f260125fe010979f021a346a4bdc1891921141e283944292f312943c849779a3610bc6994975854a31424b9c2a316c525c61ed843092db24dcad9870c92cf2b8c30b8cea92c70a9462c48a7914e02cc016495f868a4a423cdc737048e1e6a4aec3872f41256e7e7820522a1255e34e897c92ab15ccb884953818a031c63349518ae6253e28b8aec929b145c621494b98da031c55148ef86be23bc1374507906e0dcc36497d71915050e13782730492070c0e080f3028613042834949a656327c3648c98928b0ea432686590a6e1f5c49fc68d282124ce33d863a925b0b0c2da939a925714ac9f846658c7603ca18ec2b70639194e332865301e5229e453802c92471a2434f402f8e121c04017491b81ce038482e4915855a0a8c625490b856e1c2400d4903a99a18ea472d0b723be4714717916891bf1a6c1374477a76e30ba208d4c7082211dc8d148db87120e4cbce48d982aa028a468c4a709423552465cc771d3a320a463c4a1094a35c2460c3a5120522f68be8fd70802461a206c40d12bd229e0aa938e90e7129c25084a51a8521762c480cf0462130c8f9484d855a2e32421d3b719b120d61568b2c905b) (ReplayFast.packedGroup 6 0x20d4488801b0c2e0fa400080fd09760ecc09692ff0c4e02e434b802504923ad41b596e728665edc27e4617802606dc05d9755046d03f6471861701fa199609f808b0cc903f630b88e301fa006c1d98835027e197c34e8695122259fc11e884b0e8e079c47f46178c2e238c07e84950036063c045808702ae057445393e929520d7c3b9877711be153c052895b91ce21443d990ef124a25ec65f85251855185e47180fd00360ecc41a87770d3a4a3c11e865f2cfe185c46f82490266263c367494fa1de2494559494586be092c18b88ff8e0203ca35ec4c10d79238e07e858d2bd203f4471869d0ccd238e47f80fc912f3c94641922f18591d1e18c8317057a07944534627803a08f428385b524f9141e1d9968701764a3c97f80b904ca0094b7644758942129465840fd80360ecc41a87730eee11d432f967f0a0e02cc099862701fa1996043889681fb006c32f967f0a0e02cc09988f90eee0ecc0b281070cca257c314811f01fa02ea332c95b0942129c6a994831a99189e32f967f016604cc30b808702ba229c9cc94a906be0b0413680db2b2e1a8230bd67f016604cc0b2896d2df606d49478ead0b0b172c2814507825a09cc23c808f257d11d600d87770ee60ecc41a97050a0e02940c78475027e161403f8045011e59ec97f80010492026c418887311ce089c4278571112a140c375870906161d540eb818b0cd619922c2c9450d2e09a405d44758a0e006c00e8777076620d423a8045011e055c0ae967b25fe000436780250492062c1b593450a061614b7344758a0e20d423a86270c2d11d600e86cf02ca11d43a390cc8c2f006c0c787772e0a1dcc090887311ce146c42789670c2e482caa188e31325141e00d87770ee604b40c781570a0e140c380870903ae253a283c12d011e022c1f3970510e6239c4278851112a1ecc281962f099a141c4ba846f0f2231724bfc52b12ef14a427f496d816a229c3678237006203f613280fc8c4f10b421980510c4e0fb24adc12d014a02d4059818d0a9e04cc4a8816510a2041cb07494f84e609bc0dc871a912f057444b88a68d7b1c0435e4945827e059402693a1260a00940da811e92871a4411e4937a1de05cc1bb8cd292470554282490b932e3302477d237130209b23ecc4a1094e2dbc1518c4e844f070c078879d0f3e1ecc41290ef1b4236141138d9683871f6406281c28fb32bd40648aa4881b10342a787d911de255457148ef9aaa032462c46bb8d761f6459b48cb804a005cb5f818c8b4b5924137421b92b6086c2d246538e72194c47c44cd91961334267815d21cd232e8d7815d09a2438a455c04b24892176123945f246d213606c8849831e006a421c24724da02440249270906b0ed400d4617952e185c618480396da2de42178b7681fb05a407e46d9836a55a491346cfa626140a35dc79114ee095e1c982570fb117ae7c682071f0516de2db8fad01d240422dbc0e501c23e4a2d2c2031f8511de13785eb04d50c26418865283ff14f435d836a8387031c6374145828a0554184418b8c4a5b220a1c8550a6e03cc33f84a881af19642d585a91156248a066c439019a392200dc58d032e02c42c6819701ae197c0ff818b0d9e006c0a181c309421e1a0e1c54f109215c4b91847682870adc0a583a12b660ce41809729006e06d4987401b8316035c00d81ff0b9a24dc1d487d70d9e197c0e1970881af16340cb81ff0036062c0b380d7048e4a043fb83a52a6206ec1a9865d1092145c4bb40d783fe200c00d818b0b1a16dc761401b8316163400d814325025dac3be858706c606b412385a501ae119a0a1c01b031616340a186cf032d050e00d8143048e07fc0c5858d0a9e4c543be95270ef219740da801d2172563c90d963b07020e94a64862d0b1e213c428920b112a1ecc4128835108625b4a7f82271591192e34d94cf03ad104e2c481391181050e00d82470316161c94083630b4a119c0d680d7928a563a00dc01b0b1a104a00dc58d00361df432e9315031621342b392330da61b640a18197095a4fa40b380d70c9659ac2b483f5063614ec059847a909b006c0ff88038a9e1e1c2de884f10a21ecc41288030a4a212628b8d348037062c2c6801b0286065c32f893701ae070c0d6414383fe5c2200dc58d262a16340c581970036050a41acd351a46089c69648039882310c1138c3e855f159415746639006198c5654803818e032454a47f78b0e52e21a9c247246e09b4ac7869f003a07041a947e78a564e120a6c14d028a229a3e6c11b20791c6e12580f28ccf10cc218869b284609cc02893048c970e8448540d7827224aca66865f095a520423d80d727d24b24453835924411736125864a838712b40e183d70c464c3ca84843481af02cc06b4143831616340cb89372822597c980867f028516de0cb8737003725146f88197126e0ea437e87032cbe563c982835f0386006a2b4c60d0865050e4a28589282219ec0a14521803a09ba24ec537095106b63af81ac882702c40cb41ff8b1a065c058858d03fe065a1a6c38907062b1216ecaed1d3a2bca0ffc54f031616340b381ff0b7a21443d99765014a0b7412383a52a621b3c94092370ef21a1432685430ad200c40e0885c85bb0dc42a781ff0b7a215c40282a510a21eccbb280a52bba213c44a818b093a104c32f95f9069a48cc156826f04e6)))) (q (q (ReplayFast.packedGroup 6 0x55600d80250932055416188c882ab006c1a1858d004a126406b946904fa161c1ce87650cfe19ec0ac86fd0a6e075c35384b309fe01f421884c303fe0f740aa41dd8c4e07742b987912e82163a0eec7b914e9035e24c8347076e0d641ce82c32daa035c0ee80d30449077630981dd0a4249f2283c8f929460eda1d9c39d0fad0b0e920861126d108f61cb883083c35a6c07780e71f59069e48d87a72f950636930874b0aca537a012c01b004a091c1cc818f031a2384354818d0036009447080b3016a04cc123865f04da23e405287770ee60784071818f07320a2c34a8691253e4bec9368225039a1ed42d681a72b2a08f419e897d0a9e5e4c41a858f082221447e48b76847b091c98382c30a0214fc1b54225868e08f20f0c0e30732091c98889050c26194c470865f016a02cc13681e1039a16b4112822783d2089c153836a844b58ec00f82c3260e18cc1b541e1848e49240f081bb2d2a229a0c6c01b004a0e64123827d044a0cf409f8831031a0ecc0eb83bc87670094112801b067a091c071818f26223b1c3b987770d2a1a4434694510765089600d802504fa038c1238399031e0ed44718225077a1ddc32c86970d36242413583cd2d6a0ece38d91d4844b238c00d83b5004a09f4071818f0732091c98889050c261ddc34a86910d1a0ecc91b88f904da0074112963b1222141cb5a86b90e36218430b871f0e4a47820c6c1eb0319192e00b81b712590ef612388ee87670e64123836b0d1a23e213ec00d04c608de31e90b8844f0afc0f583bc82df1b3457d40a3819229b2012c16f092a225c012801b0b1a0ecc325818f01b21dcc3bb84ad0a9e199403f842502ba055c04480a30a06076405286eb279a239c113884f10a215c490588950f66222411b8f2512c21d64337827d116d1996256869d076a255c0ed95bd0cce56dc09f87b5023605922d1d5bd027e168a325c01b02de1254012818f0ee61ddc34d866485b312ec451416f909a05ba164c5df2bc509963068502834f14a49b5416f912e009400d83b507661dcc3bb8903031e069c250821b0cbe05bc0ab808d0112057445384c327d224dc13681cd01b616a42d5868920f905be32f88f9025a029405980b50266059408384330d22188c30f884b01e61304216850309fe0f5435c92650e0214e42a7836b2b7a09947568799121605bc3d888950b621b24416421b894a12844638c5b1ade193c57241a78036063c48187770ee60ecc1da8897004a086c046808902ba055c0d388a7207a197c26193e90a9e254449b884f10a209bc90587b31112029411b41a78036009444b83b50766240c10d815702ba028c0d3869704d201a20d3d67b0136092444b808d25fe006c3b9802511f24c141b588630a061ae416486910c4618ec0d342c98d4210ac92083010f69028e044808d04c6236449b826b04de00c4a2e83cd2a620b64164864b01465deca11493786be04140aa421b843612246e9421b825a218410d821d0c2e188c30f86972b0207c447c894525de5922481c01b0eee1dcc012890309422cb45c68b8b031e193c536490380361ddc012854f0ee60ed40c786652f261d1c34b858f0f22475c4278a770dd622541c9875891b30224046853b0986236418d48df8b0e4aa2459c5ad248d199633283431165225e012801b0ee6063c44b854f0546146c46f47478a9e1d1a471c7730035237e6278c590b8e2a5a45bca9b1526505455242378a9e08dc4a789370dde43bc6364863ab7a218c28148b38a9e5e4c33287470b1e1e4442888b714e9225e0f388358942129c5b741e78a9e146c0f34747965a2cdc2e38a608ccb5e4c2a7858f10a2222431394ab166a1e4453a462796461e4453146179fd6039485641e796521e445344025803658cc012418d8e120c620a6c84b034d03f6260870c804b053401280fd097620d400d87770cbe59fc043815702ba199445386cf0fe64e64a54818b2d69053601280fd011e055c25d808b02ba515c2948100817301cca2b402581fa006c1d98835004a02e432f89112cfe05343a387010e122514079826f109602cc34881652a0206c205cc0fd004a158c25d883500361ddc488861703ce1a7494780b908d202cc09984dd264a140a05cc025003620d407e81e70d3a4a3c11e84950cbe185c48887770ee60ecc1378249031a02e211bc4e5132a52ac5798525161102e625d80b928ae140c2b593250fe602ee083854f0b1e02ec42887b31bbe5e7c61541e7803620d407e80250c2e1ddc3b983b3025a02cc0c6813302ca046c0839353028a079c2b9856f1325079e09680a50a9e53440b741458942129c4688d5315b232949ee8ce48177163c3c888510f66189a012c0fd00360ecc41a858d004a1dcc3bb8911046e18a405d823d006206dc0f381e5054e051444b869b0d2a2514418830b120603ca44bc2a7006256cc096886323ae1c6e25084a5118e35bc4598ae4846f08dc259812c846f04fc0008911046e079ca2b85030a721c0438d830a846f2444a868319047a08dc4a18313264a1a5c9468265034e5ee431d402581fa12ec00d8835004a1dcc3bb89110c5208f49478433092a02e4a2b8503122614a42b586eb264a1384083854f0b1e213c42888950f6622243138791112d189ebcf899483ef44ec6c240b9897607dc03d84fd24fa14a42da81510dc21382012c58d0966) (q (ReplayFast.packedGroup 6 0x22de661919e806f00dc18947d786b20d7c19f83128ca7194c44c408181e60204b7947518aca1b4418147138aca1d42360c27304de17bc1ac87128cc3198469f45158aca1d2435186d70da206ea15ec2bd0226519226cc76b10aa3b0c06086110a2904a63b5885509b204a2330c0cb1a5119565a282b316ad067e197819e84bf198412f46538fd21f8412086c08a870d5c1af82bb0a85186e42a8e57297214a407d43339ebe19da0a1c8550ed6194c0a187d70a6e1b4497e412990aa1dac28a81290caa0ccc0d742378ed6247411b43bf877e186a451c37726e21b3492a41118222045c01646538976194a25cc32909710cce10c93ca833f0ccc5a2419d833a067c27348978d960de44574839896e20e4a0b487b838200b2431c38913d651822fac4b70be92136092910e90934e24acf46498afe1cbc3248f4a90631574270471f8e3e4e4240ac493012912061bf8480805319ac01446d9836a489c36c94ad07e1200e258966e8ff71bec04a47d9ae7a4aac3534507835e498217fc59f0f7d09de12383990e6a1ddc508865d0ef2074c9088531077a141cb49945105fe09da0ecc1d9293d1f3eb54968c8f7316648c443518dea0d42142c4ff0a06130498382848ea31d44a789450841f2064107426784ce0fc23d7c0f500091eae18f82588f531b2c19781a28f4f048449c44d98b5219fc26c4799894235a23b2c0a9179d1d1ea658c008e4b0934016471f8f8a227c3d5471b866e5432360c26d2c221d421a5c34b1cb51aee9c88bca8d530934309467386be0b9a337c735243613d42988ede838f0dcc1c488eb038e1ffc44a888912325de2333c383070e2aea007d22f110e482c00746659806535c6b846538aca53d4b72464b879210b2324c4b50fe918ce1a092108c4f1a0440a461ba416185eaa181210a05184e1cf92ee8a431a0429041ed83da0a4a0ffc03103fd16de3b587f68b473d7c11d400b86fe152c005456f8b0e22ea2b5c5692cd515463b992c484ff1964a92427984f209fc13d908a823b1b7408e901a8a43187c35244418ade110213cd16304f242c226ac0130c95008e34b802289730e3426a446d8e5a21ea220c54b1219076e1da81da81c7038cade41d98ee607620a1c76b02850d361c3834c8787006c1e1440d848e3b1a0f7c39f03dd068e1b881a286b70e1c30d43038cba1d42165c38507120e1c55242378ed6215411b815b0a561d2c32a81af0a6e558212bcf3f17c108de0ad874c845b3cfc5f5410f8ade15cc56540f7853e2f8a057c859015e03dc08786c10f5212e2113c4412f050896bb7817284373d7c21841ff848e089a0f8c00d046e51120f3c08f26a5077604786290449038e89b83030a0502ee02583ec804b4a34794826c8037006c01280bb03ba079c0ff818f01c5079e0ee801b004a02ec13e884903ce1fdc9088399048e4c444828681285a1264281949b274e57ca071d21102b212640718399048e140ca4d929f03e107fe9088399048e4c444828613285a194c07184992c76140c00f81f1adce50bc1b541e7adde2424071885c83bb02ec00d80252cd1076633d83b2837319ec07941a782c65792069c4bb0ac60f7c26f40bb8036063c06c80d30176006c01281dd011a02240b1815702ba229c32483b6817707740698025003602ec32f84991cde058c0ab815d076e5794a13850306ae0d64161826f0d3e11a406d81d92e0502ee00d802501a602ec0ee865f093254140d386a70d4602d4059860b0fb204cc31585a10bc220240b1815d2f9e06e20eec84901b2034c32f884901760094737801b0b6e07842358469095a12640ee81f103ce12ec38b84df2f5e50aca1341e783fe078424a854f03ce579411641f183e251a4307869e83cf078424a854f12a221443d9884f241616dc0528343129e56f427281ff124a031c61141dd83c212540f341b9a1d2464c3fd91e3028b0b2c2688c8a81770094069801b0176063c06c8347076e0d64b57839d011e063c73785b703c20294059846d092a04cca138165037206d412b82ef03624c94a4040bb80360094b3180d31cde063c1a380d9076e0d5c1ac835b06ba0e74b5781dd0cbe3aa4a138eb5016604cc10d884b0a421a7c22e846b010213042a2856b028a02ec0b242578a9e256a10dc39d031e0514335839d070207843498469081907760ab815d010e07720fcc15702ba0776a5488a681a7006c0c7802501a6527c0ee849511a6086a0eec02501a6006ca4f818f03f2036424c81dd2b7a095c0b1854f045a42dc21490bc84af006c012849901a6527c0c781f92b7a03642a7822d03fe1f3c3a3422d838615c412b858f109e22549db8673116d07fe7d682052121077606c858d0966077435195050cba07fc2a841f981b20d1c116887303f108b604786292d1216dc134823e83f307e42c684b303ba1a941168f632f8623922a8c51b100514863518269025907fe35181a722d209a42a841dd8b1a21cc25981dc81fb03f428141dd83c25a5c0aad65f2601034e42680d281af189407940d3804a006c24c80d702aa0b0c34980d303c1055606b801b004a063c1ce83b702c60d1c1a185a30d2619ec09683b3014a591c2f0862303a621cc2a787af03b9035e00d80250932035c0b183b702ae0e74161850281af006c012849901ae51a40c7866b02aa0edc4be95e50702153c0f084950d75) (ReplayFast.packedGroup 6 0x2741a281c3831e24640d2c139121a24d204ec18f021e25040ac816302be027448c40bf90e6241204ec0b1126a02f42c6815b031e1df41d292c9013a016405f84b30fb102fe49a80bd0b1a056c0c7877d074a4b2404e805901a202fc48f815b031e16343be8819038502fe2c6877d092a108c0e18503226a02fa04ec589074a059c3f181c5049e027433481a50d3d25060c789451282045c175804902ca04e448c494582b6063c48c858902720fd425d971d01f9097e6af959917e1043e087818f04be55bc4a0c919126b4fa4209490fab9604d4016808729f521160c78918821f063c48c810f108917461558bee821f056c2e8854f031e043c0c78902821f12840878b60908b097c48795cb023621143f984e30a663dbc46081592bf5243e0c789030387153c48781c284bf063c12f89190ba3572c06e841284bf063c48c815b2e3a162409c80fc82b71cd412f82b7026e0ce474493bb263a09340f5811102b5097e0c7825f12320d141d2858902724b249f488c1022e022cb9a422d845a348a12fc18f1232063c12f85d1123f18b425284a1123b0aac5fc45d18a9e063c2e8490f90a2215c3d9880529b22c440c48b0e8ba31744157890385520ab4369c51717c517460e188510f66536458895dd1629070e2c785bd0385097e1578139031e569c12f865b0da606ec2e880f3120609943504903892a12b448182ad2e11240e48197090a9e0aacbdf86f5161d242e42887b329b1241688884f323c91d96055876487bf1a0c2b18587255a1bf4381816127ce14dc36e83df24d5239e2e38bd091cb4edc55e960114f922967b79730903344ac1088ff28f2b58543c8c6150a0516ae1d3875f0dfa1e4212fc5a90b56097a3c9c6f316b507ee0fd896e8c270adc309803105c9083e10788190f261e523dec52b28e11e46110954c8e8f0d7c392d7532ab91ad629497448ccb1c94b1d41ed8d0207b2327c35f121608822e0c69127c60a4c1af824f0c1e5d4c079411dab120474487431d8de60c720adc3a502ce0bdc0ad82e687870a2ca8e9534838715c45c641a584ca03f607e84fe81bb12eca2540afabb61eba00dc3c3003602bc02b81a5008e0d0cbd3854f2bca5e3c06e959f12f21efcb188bfc81bb2a2446b8ae6803702bc0e181a500ae03742e0801b114a094c2b888d7085e2a322e0ca31046e006c2e088510f663cfc48d45c18a96129447341c380ae1e4405781a5003622940e185c10a9e15ccacf87bf0f661d1ca6c864f1805170600d8a310cca032c35a41c380360e44bd385c10976158c3e6854f0386032c3de84810f7e13920e1c1c311a225523dec573109223922e0d7a70036153c3de864f0b820c1a3dec29f12091e460578057034a006c3c888a50a36145c3de87cd15c614944c94791853e2a0a1f9ca8d29ae2bca057c0af0129094e58483f3151d071ea238898821f145c6c481c7060d03de28b8c04815f247412980f7015e015c15797250c5a1e4207bc057003603da057c1a500365c82005c37f0e5a152c565810f0872110400587f510a21ecc4448173015e05c2129c25301292476152805684a7015c1528252920b145c6074253920a015c48e8253123e24d2129c253126b145c69280cb1a6924764828057046e247448fc54f0ac612ec3e6891f126a146c6864935a58612043df491f8a36345248ec3c301ed24160d289050129246e28b8a86920b246c4828ad30b72266428d8ac6920b246c48247bd8f7a2bf248dc01b2e29241632d94f10b711b6e2b1848080af015c48280570db5243608b816480af22d40d2890d123a247c2b9854d0e7a246c02b837f0a22146c0238ba90f9a2eac25294d11cb5015e48f891b0ae61cf428880470976046c1a194d52b32125435f95fb09c61fcc2f880571ede079c1f4491b9236145c5d7491b8a2e246a492c511008d247e48f8517153a56641f9851b0d7e2a649a88a96923f22d453c491d834a4a923d7c0650f5e05c2486c1a5123a243448f851107860bca48fc57314625e9c28885170786317446b8bae923b0694486891d1316312248ec919055e25342a78517055e5f64633490d9546144428b8a9f055e2a721a0c3412bc9069648681a5031e247445a8ba6923b535c620491ba9ae319a186c239061a5bc2486c18f034a243448cc511012924360c781390036244c07bc51701ed242e0de974691ef43bc71080a511ed170e37985c291bf2f8c9db95db29b10c4644487b306fe43bc6ef8743014a041c31e831091af1294a6a4647895a0b822e9c5d30c8d0c7620c86f717b5052e1d495b311be2504383814b063a0cdc838424984924e3a0d2c2a5034a235c482c8b51745235e15281a50db7535c61142538db6569a0d2c2a5034a22d41d5858d11ae1dac3b6825291af0aac5db8bad071212842a78ecd2e021bac37a834511ae2e920d2c2a5034a22d628883c2834b0bcc1b882ab175a22d428b8851175e1ecc4448e5b034a2eac35f93510a362ea2179cbb529ae31b2129cec301820ea405e816710aa08dc33f82f302b6094c3a595c50d1e04b2481c51b0a2e3572477c045264d23ae3be91a091cb536460548538ac624d22f5c5eb040a087c81645e790a64c942f3869e8d8f18f436348e388f24a6c1ef891e802f005c009814e88231044207841b083a3f7246ccfeb08123f8a469c05507d11c5e0af96bb0e2d))) (q (ReplayFast.packedGroup 6 0x2494088854f0ae600142c782c5002e0d14015811b029e019405783df01ee18b2057c54f0992146c08488e728e61bd444f93330f8a04840b2808f12420dfc057410997ee129481e8c0280cb16f46054005802e0d140888573109e482c44a8005008e019415b839f03be594c74483132dd200b4090824d2ca205f2032d391029603dcbd18bda800b21443d9884f112a04442a78017058a00ac08d814f039600141ef80f703890016264810910a21ecc4278895241615cc1c693b702fe06044a38065024600120e5cbe917b203dcbb041c597d211bc5ef41c38c9e1b54339410991ce2f6a04ec54d0a92303a015c02b013a012448d402b813a00ac02482ab021216e204ec98b0056145c0e181091a6a5c2400b88df291a02720e1c5b701ee5cb20a7c39f029d052e35d8be4815f02bc3758616815f4ccc89d80af1e4903de1a196268057070c2a7802b038a14440a580470732053c07b41c58056070c4c581c503960d04b9641cba9ae15bc3c341c5924a00ac0e194d71316153ca6587b10f0e0e640a78895060e20b4a2085b08387012400b8af72e32246ca6c87b10f76225444981c3073218cc0a7851711ca1dcc57e41c3923653643dd889329ae0b742dc414f83be0c020a5c98b0da5005e00b81118092042495240178056046c00b811102820d0cabe86bf0a22011cacc81478ae6535425394d729aa354c25287cd1add044600b802b0236012495283432afa021635f959907e5005e015808502820d0c00b854f023655f435f85110a36011c0888c0b11622f62088c11117de21644cc88910ada2fe2088c09f0b7a0e340a38850810b00ac04280490a9e29fc5468343029621442de8a84805700ac0a0801702221444023851729ae53642b787b1077e362a088c54f01ef04441c6809f01ed044628b8bd2802f0d0c08880168057012448d82a90055051e44487b321de21640a3876482971ecc44490ef10b202fc0a3c6bf062100c617280310349045ea078be282230adca474085810a03742a797d881bb0ab41558b16810b0eac04240bf815602a45414017802e0d0c0a0409f8942031c4aa409d8a2e336a042c04914bd01669cd860f0865005e00b858d00924cfc0cb402b8a2e29ba00bc141073200ac2c6804902964844042801702360544492809f12fa255c348814f2c5e140a00bd2110732059400b813d27d20164abe86dd0daa06ec04e81470cca170412780dd12e2096a04ec3992dde03544b581cb049a2034b1281da80b302744be869100b235d414940858282012490883990056052c2a78149124a4fa405f811b022e054404286652f16027c088812c813f140cb1795f30b5a557a042c151023605242a78049010a027c03c85032c5e04440a7868124820a2407e85392a61053e148835f0e8e582c3504111af26125434a858f052221441af8f1c813f01240889251013e0934a98811d05221a5434892410d1a24ac23d91d7094212945bd411d8f224e6a05fc049005605041cc89250292052cbc9854f02ca02fc25d957d0dba1b540dd811d028e0a4c1f886b52f09047609e80d5023a0934148411d897604f49cd97850c1e14a408e8495086620d208ec58f0902214205fc049005605041cc9211124a059409e809d017e051c149835f0d2a50e409640bf809200ac0a08399242224940b2813d2dde03544b5824d0576016434a8691037602fc7b79758817f10d4208851716e1027604e939b06be1a0402c4017802e25ac1ab82b9029d00ae0a09211017e041c08d8151034a00ac1b483670c261afc2e586e92aaa052205fc2b71d120e7c02485f9279e0594b09896b1ede0a9c09f96ef05ee02fc36a83cf023902fe02386bf2e3a070c21880be83871a74216862a834b0adc744810f0221053e00b814f12d65c6c03d8ea48297589c0a0c58d0092065a04ec96b013a0b9a09ad7530c55043e0b586a8813b5c74009939a80b3553414a85a92e3a5bbc5034049813a01640c7858d2b8a3c2c04e80592a12058c0678111021e052c49a808b0092097a087c09d00b25424067811102b6058c0878141011654ac09a8231121e181c93287110ce65522087c09d00b25424067811102b6058c087952b20c60bac1f886b10385043e04e805902c6043a0a4cb8b29ae2c7a02cc09d1e1602740d29537031e0164030c0b11231016606880cf022206941a2809d02b6108c39b8509126a1bf438181c500b2172c2874059813a1cdc0d28509126a063c0ad86fd0e06071406880cf02220d1421180591206018410787030e7e58142d585ed2e6101660ad87030e7e052405e805907ba16aa0e2c3a502ce0b540e282288a13027439f80d1019e04440d2834502b6108ca9592650a12407434e842d114a5812284c09d02b6108ca959265034a03440678111068a1424287d7312c0914260c781a5068a3dbc107843100c20ab4b83425b8cd21aaa0d2c09d02b6108c0d285091c86054412d862708ce1f4c339425b813a14247218151034a056c211952b074a450c0a386730d62096c1494509819e0344088973488470adc09b83391d12390cb9a80cf0221097e1f8960483875524388415b8b160d8a087c2b71021027604e810f056e5b4419c948e821f027419c81c2817f143c12f409d813a056c087818f0846055c047808b126a02fa12fc50904bd02fe04a858d09661df438780be8847) (q (ReplayFast.packedGroup 6 0x6ea179c683074e077c19f88f32d4a0a44382824d11aa0882177c1df2cb10b963c2874085bb00141528c9c815b001405642d5864a562a169c29f17bd0b3e00288dc857b00146e542bb800a365215cc2ad16ed0abe35f8612853b0a9456942778bfe200212bd7a7032d001645a800484a70ce40878123056e4f3c744887a8493091c91b9445061109164a580c9018a2bca114c0ab17bd086e14395cd19c507ee06387c7050d07ce05288e083b742d483a84f7214d06ae1bb82c503521ed4bdd81aa8393143462e41c18c4612b4ab641ab859e5e7a0d2c6f30dee338a0b8c8db18960e2c671410982121ffa0a4c8131a21027e32e876b031a027a0a0c33909e9048e19c81a482331d4c2e1411386ee5ada088c3c32949027e3b5861a810b070426a40238d16008a030c38704ad015ebd3827680a7059c456404980ae30a2005c0b30491001602980490a9e002c0308085000a15cc25294d108dd0016002811314f502160028a8d04a62f1a030c053001601842a7800518022ef441b8891105216f45fc400b80161594030822900a6001404287d1013e2ff45e18111180d027e114800b0aca02143b79261048a1b441ce811900a6001404f8129035e19fc30f87630c2a07740e48123092a1a92091c5730a9e163c427920b03f64e44587409f8452002c2b280850ede498412286d1073a01842c684b3035e19fc3b1860d0d49021608c857300a6018404283950a9e001404f8bf911fa2efa08cc0610092014c0028a7b1506044e542811186ee2634220406180c2144402381190a36153c0058053000a0444409811313320bbc81e8bc718162f6435f810706ee0502089cbef11622f32088c11900c2146c2a7800b00a6044c1ea85730a9e04442c785bd092a0b8460541118ac6213c428920b0f66222409181108233018428d800b0092014c54686471501044e5f785c717ed044660586ef1839003e9ee800e80c35e9c1144053822201842a780530ae60014a6b94d929aa11d425287bb0f2e35ba088c00b0aca08a403080bd00a604442b987770e9a498436881af0c3e144405494d729b2535425290611ad61ec438e87d1112a3c94463406180a60dec2a780050016044411497a708ae195c0d5810702e21ec444a920b0226046425682e10a22011c25d82ef264a1b84a4087391daa01842c394d709ca365c17982a9105a4e340a441aba9ca408c25e86e082830c9415982d3050d048e47b84808223001408894d729b21eec4498141024648bc652414180a615cc11494d52f4e21ca091d4d71aa50446029857311510276bad912a80a708a4002811100a60d1c314814080a7012404e80530356535c5364053809208a400581110246076c1f9800500a61dcc32380bd015240920edc229024602743b9839d0016044402480052f4e050c42a80bd0152098433f87630c2a07740299025035614445384123813a153c091829d106d048e091804907e5048e0058111045200143bb85650e9a498436881af0c3e048c1a38141811e086c11f41238452002c02497a7015202f43bb81db0aca0014a499025035629dc47e8a6a8223012428d94d715b1027602481da8017002c28b8111013a303c0028bc103e63012088c00b0092145c5438573000a2f0411497a717f6152c08840858282048a005c51704520124002800b010a535c6c4946d19710216bd38573010a535214ec8910f1a5362017c02f06310a2603c805884bf18c433c843b10ed096e6a08d35210a328212bc3950722312a098c1310579094e2b98111894a0442114c0492549076e0028a7b29ae2aaa0c1c2b3064a060a0e5d20b112a24c4aa141c58dd6074440740ff823e05a407f41c384ae34620bec93f1d85053eae992748297158c27084e3097e0f84460414782a2046408988c080c3158c2a2843f10a501260c78061009105062528c028247153c0028c031792044647d858e81ef443c27891c2810b12943cc40498a2e051c0248517010a0a945d74085a9ae0a7463340498a2e0124042818f17c5021628b8049031e048a024c5170092001442281390a9e0aac5e08c050b7a215c4028063055a2f4c58c87070055012628b818f0092021407b8140810b021469a4049822204e40c78517009205042a7800505562f0460284a10b7a5efc42b86eb055a201458c806300562f4a088c1110a2e051e0c7814197c6048ea6b8d2482230eac48c40f785562ebc2928c04810b304414e8c7680933044a6b8d8a80570cfca5f401b844218ea00bc6c9115d002ea6b8aec800b0b1400285110035001600283ab0281001600281111249001601582af0976001408d80490246002c04287f280170b1401582af09d200142648049002e03dc569800b1591005e0918017029e00ac15780050092051c2b8825315d5051e46b8abb15d65364aed93b88247153c00b814f00560abc25d800500922a3453f8a7d01ee2a3c2b893b9085e226436d8a82815f221c448920b0f1a02ba084c7b300c902be0bf8065a4161cb40c0819d0f5d0016024858d1b6e044449280490b1a065c2a7802b097602bc0028017068a15cc08d858f092a04241be8065110e5e543a186bf0c7a57ec17384e30fe606f415d928d03764fe2032c0f7002e0d14015811b00ca231c81e88d0821300ac0888146815f242c00240658732225490596910342078c0e140058222) (ReplayFast.packedGroup 6 0x483a06bc62101ad1b5e8bb917f08023f3a1c9c6d70b820e4c2d546d787120e142b942dd85ba012231bc72f0e5a1632298c0492bae1f1a0cfc4cf033d141632887c6898b1c1c40086510f9912963be887b1ff21292253c77d0845124e38387cd210a1d1a22ac04b26e911362269177083645e2226c415081e46221eed5dd101d0ed61da841d0836100c7f243b591b2108420591bc8747101cad24365919e46121a1c4ef09e2445219dd1550402084a18bc6f70f250c468bd918b089a40ea15fc33928490af61b28958854f131436f424b8de6090e1c495b0823304640d28d3a843334b4a308d26840f5cf44c84031856e00c4a3d417d8fe64afa03cc195040e0d1c19e83430a7214c4006863d076a058c930807902fa22ec10c4079840e0cf483d807882fb4dec0be8013054d01e61b2816b02ce0e64148807901a908660b388ae840f081c928403b80760a9c1b2800d0c7a3c82103c3650a72059c1cc807900e2484445d877b05221a444a1897d04c6198434696092f1505f69bd96451bde375c1038dc2826f0a8c154857300ae15c2094c6f50f31049ebd388e10b6e02943e480ad0ec500e619d97a7006b21143b195e50b4a16dc3658859110e225490f85bc800b02b401a8081007200141798126807300d404080ad0e0e065c1ee824b0f2e14343e68377026e1bfc38282190ebe05f441781290cf61ecc3a380391cb64ca487787430d7602940b096ce8433020401a8137015a1c1c0cb83dd01820ddc42386cb10b2566444886bb0f1a396c8778743014a1734284821882fb00d404080ad032e59b41258797057a030c38383770cd61d7c33d86170072124c06f83bf03821d0a09bc081006a02b40cb831f07ba59b412587970a1a1f34098813707463b0c18c831703ca0d7c121817d108e141422a95990d750af60408035015a0af41258094857b15d430b425da8da1aea125c70710264b143e69085108d00d60408035015a001418f819700b6049e152832f009100d601a80ad07b900d601a8081815a218201ac31f006a065c02dc39f03be04dcb6896570fae0afc067949511aa06ea01ac0ad0b820af41888137074216ac1c9870706ee0c7c2538617019215ec33a80df0e8600d4919921f113222743d9878b00b6575c36b87cc80b748cc32f88f90c2e016c37285b304ba02043cb808f09261cea02dd2330cbe0e840b380f31096092c31b812704ba016c3cb85130e7500d62d580350e8d129e15f83170e021e5c253850d0ea21f322a5c55b112d12962d884a50a9522c6261893704d922be34686690d561a1c9ee8660915b4b0c3694807884e012c1f5419f882a201c92b851c800b00140cf4655800a19521d8c005076122a60028900914b00144664315800a0c52141c00505050c8e002832290f700146614877800a3422439c0052ce5218600296a6908f001442347ed800a1fb242bc00524d1214e002893a90a30014526484f800a2eca422c005154120e60028c7e906b00144b4482d800a3602414c0051ad91476002851c9033001461c4811800a323a407c00519e520360028ce69003001466f47e3800a341a3ecc00515f11f460028cfe8f9b001469847c7800a31ca3d3c0051b391e660028d9e8f2f001469b4791800a368a3c3c00515bd1e160028ae88edf00145604763800a2ac23a6c00515a11d1e0028d3c8e87001468f473b800a344a39cc00517891c2e0028cb68e0f001464e46e9800a333a370c00519a11b760028bd68db7001460c46d5800a2a2a369c00518111b460028bfe8d7700145f346b5800a3032358c005120d1aae0028b448d53001459946a5800a2c72346c00514e51a1e0028b568cf300145b34669800a2e72330c005173d193e0028b908c8f00145c04633800a2dd2318c0051b2518b60028d868c37001467d4617800a34a22ffc005171117be0028c608b8f001463c45c3800a31aa2e0c005188d16f60028af08b73001465e45b7800a2c122d8c0051ac516ae0028d3e8b4b0014583458f800a360a2c6c0051b5115ce0028c808ae3001460d456d800a35922a7c0051aa115360028d488a9700146554549800a3152292c00517e5146e1ca857f004e22643df8f2502fe1bac3d345178aaa175a288c0ab1a41143e10b820b2249084e8b6914703fa4652108c21304223762284c6592d9d00f61c4803c89ef007478744f58ee24b1214ac7030d0d08860dd82210529139639c873b01e51356b7e846e897f02a4a8544bd89e20252259ceb52b5e489a253c0051a7e583469e44a5800a42146ac4109870e156c1b8887f06b604243fe44a18ffa21fa184c30915a505be0b78aad0d922aca0b7c6cb02dd11d622a8f73232a1c848f544558d7e1c647b98727232d11060028be7201e34f221dc42f07e110c60028cab15be339c3e78d64885f0014a994423800a1b8c45b41b3800a0aac5e28bd70366306a1f9c00524b10dbe002836e87e300149a043df9fa603bc8c743dd800a067c64e833116cd0f3e00295468787218407380ef1f390efe0028d13065e32aa1b4c36917261b2c5a143698d921b345a343458d2e16921a0c0052a290cb69ca80f2852f1b8432c9450805f0a5c19f81e50bde00ba189c57b06590c460028c470cc22b42184cac91596115453f4183818e060a183c6b90d021c2a180c55310710bde0638e7e83175a7c0ef833f0316))))) (q (q (q (ReplayFast.packedGroup 6 0x4ec04381e500f901e612381291d8e01e411e818a81831dcc02bc49900061cf40c780ad0ab6015c06981f1073a579410681a72cce0c7c06080d9009221140e9961f0d520acc17e886510fa011c0d585e103b1034e24c818f1032083403140578932063c031839d0932063cb3395e502be000c39e805705461a1a02bc2750182579418f839d2cce02b41c582a30d1a1aac02b94b10ca21734023864f01a60eca0f8c499025106363b1886d0e1506060318181031e02b4408880110e61ea40014181815a04a400281b30006060436586e10e0e47342dc41818252000c39e877d015a06cc0028063030207c40c680950ab6150417285aa831b162409c818c83e31cf405688a90bb204ac28f8540831b4d7c25d88b30e2e4c948cf41818e7a151c2a087928253063c031c0ad00c61d8c2d2876f00060e3c1bb922f0f52221c3a686f5071e1cbc19282b3112a1fbc16a84e70eae0bec4228241295d018e056887700c6204430d812929fd018e0319635015a1b8443b86f9030204a63df8889245e000a031c003018e02b403180c7110e2254a3982ba80c748bc2dc400f8a96003a02bc6ab0bfe1754323404f8eea21a2001c00300c604a4056818d0cba013c3bb8a3700ae1d2cb5586bf06b20edc18f81d305461aac32a96c50c9d074e40c85050091013e0018063025202b40c6865d06460d043bc9527048e029400e9693009e1c4ca2893010cca0c0c1c085470e8a13120d9c37706e21c1a0c6c43b015a063436887390dba063c36a838d0baa1b4a0c6c2a9015a1a9432383f10d0e1aac0c7868d071a17542ff41298006018c12b80c9af4e10ecbd384cb0681018e0018063019202b4bd3818d1e16132c0f881d3000a06cc16780b1098a21cc1d787ff0f663bac09487d083675e9c0c68f0b099607c40e982ab2f4e063478584cb03e206cc0e881d3074a001440086170b561c1c159857b01520e3c3ac930b1146227412087cd0f160a3c148815b0162030c33588150e7507c61b783770e0d06ce00281b31002185c2d58707056615ec1c7930883bb1bac4c382ce83a7001435d86dd0da647342b8418daf4e001432d8567031a00241c980ad03a6200430b85ab0b821c1c15983770e5e194c90f41d3815a001416e82a506da20642e191cd0ae50636bd383ce8193000c12b8062818310bc064884480c7000c03180ad032e1ddc1a3933f22360edc1ac80c1146e197413781d3003a0634a01927d0d120774ad140c1832e0d1c05e847f0181032606485bc8183036406081c5085e400a0eac76b0cba00240e985290aca1b020e2c6d5053e2112060c0c1053e1b74192873881832064192804880c7000c0c78063018220043a186170fae02ac24687b10f6e225441394550c7a1364a0a85aa818300140608873038a0db42fb8829239a163a0e2c8730bee203a060c76b018219fc7858855038a0a9440c41c5854a194413087c680c7063c00280ad10221c2c38383830bed000e0018063015a1ba2031c7470fc6071403185b682b712b40479660810b0ea4123815b0d060212031c74706da0acc1c1800505560a9436d8839074a091c03186f70ffa0a443f781d105f61bac37a815b0b1907163f182fd0f9e1e442c6858705561b6c1528839074e0d8c3418247010b0714148400380061f8c1a3818f010a02b43748377242202b43748325056616dc41c81d52bca16320eac38d0dea15fca9782230f821f143f8889f050102163f1818f0b6e0e343af86f50afe1d6444f87c5010a54bc41c4085873202b4b7086e8804722543ae4003815a1c1433487e306561ba4159829b0b1a1bd43fb82550fda0e64123844111461e9c0f8800304da1a14aef80230cb20074b1d80970b4e4c040d88051010a4c942714085a292087c7de40038e0a1ba414d87e30b1a1bd43fb87ed04aa091c22082b30cd20cac0f8839906ee0e3c31b8851010a38dc02781cd0b9216a4459954d000619ac318857b0eba226444d87e90fc21fc4b50862f05f61b0c32281d5104102161cc9445246e21741e680232c8202142f541f1848e0e640d4826d0d0a577c0119693003a07c4b1d85a704220dac49686388fdb1fb433447f78cd21b6c41786e90536163438287e30732063c2db86e92da61b6a14dc7e30e0a19a4195863110261b6c3fb8791053620e4b2794b50b6d1fde3b987f7105f0a6c41c48138cd208343f6c2a310711c1633482ad0e8d1bfe9ed828e8aeb1c1c1558738814302841b544978c2e03242e0449390020aac36e447f815602a436844418db60294055826f0fda20b2217c0c5018e170a1f0c18f015a24f402380d1019e056c3a887050dfe10bc2498707088204c40d886cb02c208c4acc83e10d7602d40a7442f82b61d44056893d008e10bc17982ad0d5510be34180cf074a10bc24b924b060a42142ad847f055a144c083864f2e6a18cc098831a885f0bcc217448d815a008438344418c2e1d0c24d84390aea1d1c2ad83a50e5a48bc2208887048e499c3fa84eb091a4a1424747d7815a13123e4c4390936114a3c9c7470bb2158c20c87428bb302b4249441986fe02b472d95d90e0d0c7618e84188b5b16b42ec475f8ef61dcc2c64751815a1d1c374836d000a1bdc15582ad0db65a7c33446f78cd61a0c2c688330c610fc612a82ab07e11b9695597568b5f16bc4784229815208a22d7c5af00aa) (q (ReplayFast.packedGroup 6 0x77e09580670342344439d81df03df160449741df80ce04ac39d8561072a342c3ba944f17ba0dec0ff41a18256019c0bb81a10f7e07660988d0c834304ac0338d0f0342032c2aa87b3299626245ee86f3267644ec68a80c50cde30f20e9c65f095e5eb20d0c4b70afe04ac03385550e5e1bec9c881250e3e1efc3e087e5107613e42438d0c831702aca2a412b832a04ac054837b03161efc3d990ef1cb616c4bd3854c831706540c58633031e1e1c0d0856d0a9e0a1c96180cb05e615220d0c195031e07c43c3418b832a0aa40954137871a57ba098c0670dde2b1a095c0350a49019e095806706ea0682033c067026e019c09882a500ce06840c88a968257019c095896280cf0aac09581a100ce16fc5fb4067834216fc0ef812b03422b8c0c594630256074c0d08d6700ce009c3df81d8831704ac0ef8ae30342074c00093e904a6032c0c594631acd062e1c3812b03a606840c483290ffe48ac0c541d9ab9a35520c5c0271ab904ae0c5812b03b244ec06385d083b3077c095820c8317077c37581d9031604ac912838903420eac2ad82ab17de2a0406386ef2bde293c3df920b17da19ac3d988890ffa157c25782251c4221643c780a50c7a1afc1568bbb08f61ef4ab086a1162610f406b41d9831604ac1558bf4825707640c5812b195a087c57082a518ae0d440f7421f831604ac0b381d9195a0a941568c5716ee0e943a7412b843e032c2ad8373071206841d583290256068c269922b239a15dc35f8107012a483c6a6421f843e088400082ad054a05045944221843e07641568b3c843f08440ec81a1054a30840c896a31551084619b83ba83b30e243d4818b03b2077c57041d983160a9462b87cf01965a8c15c418b86e20684a3181df03160764106c2ab150107661a882a50556032c5d4817b055a2c4a0c5c1a128c608340ef8389031607641088ca483b30e24197968d0e5607643fe4211955257bc651420d922e06820f5d21b0195077e0c881a1855602b445283ab0a4a06842d881df0ada0e241df968d0bee1ff42a6920b112a153ca7f921f0f0e132c2a441df8a4a06842d881df054a15220efc0ad013d068639e81a107060e241c28387019615b42a4878707c259b20d0c7a91149048609091ed0e3a47da090c7230e3247ba010c1df0042032c37a96211e4a025444f858109761f14aa1812109fd00860ef8021018a44ec37586f3012a04fc49c4021804204c461e402183be06840f987b100020e7c01095dd192607ac5ee402183be07cc3d8802083e715fc1ca920b112a550c3ac97a302421bac49c809483bf06843a981770a4a229416280350e76257421882a50ffa57042a441a183e622643df820d0afe567c2a494730342032c0ef82a90c6508360f987bf2a86048444c857f072a5e8c3ac94a10dd61bd4335893901960254acf8c53055223b45b941ffabde34320f9c7b31e7d07c6377854e83df032c1cf800103d7559c12941d9a41615340ec819115ad0766ae68d4283a715b40c88d6103a6345c57181d90972032a0ecc1d31a2e0a9462c81d31a2e3584571856d03b20ab45bc833f03d60cbc65782b7095e077cb2981ef1e0e3a24b748157007600b4a7e824d202e184a0f5cd17070e0a9462c81eb241612820f5d38b2cb64fda0ecc371070e352caf78d5483a706542b6406586e60e241d787fd0afe0d6c3ff87b32456156c3d48064836f342c26a8ac6836314acbd941ab8b0218620d3c0ab01522fea0c6d00709e23ff20c5c0a9089104ee285862c82630dc41c38130826f0a946264131abde0a946274129a57e5e5a093c05d0525032e0658cd5032a2032065c1291572049c0658cea825306444064127901a0a942df8c30819733940658c31101a0e24a7f87bf05562f34a31963919d1034e1f4904f07cd03068c3917d07f6464a03cc39f05dd018e1d28627044100e602b85c1065e1b2c1bc8039109e156c91781a3111a22441a787eb0f1a0b44bb2802103520294afa85ee80af015c03188190182213c2e1855b031e2114ac994ca80c7015c36585510b8e030442780a90a1a222c3e3863d0c8617bc22b85130a91015e02b88450ae620d40074057831e17041c987a8807302b4a368048806b00d40608180806b015c3b9803900c600d409b858c806b018c05686e1006a48bc448878d004243bc0f9858e80c700d41238057031e0e5c05680632c1207ac3bb807904fa08f40eb83bd262219ac52794a1018e2264b1c863080f307ac12383972bbe092405981fe80c7049c3bb8130806b015c0c7833d015a018c3bb803480c700e403182a30ae5018e02b8777015a018c065952f03161efa031c129009100e60c780c10072198405686ab00ae1a3403c80cb2a5e1efc3bb806280f31aac3548399048e5864b4886690f625ab40108646807302b402b818f00f2034c01c8049108a04a641a8777027500e609480d300f2063c05680570072032ca9787bf0eee062e2dc8063911248bc31840398072018a094c0d300f2015c0c780ad0eee04c40948049106a04ee007883882631d8c2db87852bb20082094d52f0f7e1ecc44481290dd2008441641298ab620dc0c640d3815a015c37080d30b1e00843dd88930eee48bc2c640d3831e018c03c8573031e169405686e101b20aec00592c30f7e1eccaeb87990262034c01681b1011606dc05a96bc81a7) (ReplayFast.packedGroup 6 0x2be2ad80ae83b30dfc3d741bf8ab612020dbc4e511850686272822e830f178c469417d881e00820b3c0212852014423483eb0bc60ed2019d1cf221a140c27980950066011a062d10b09e64722051c0c501462982062c0c5018e2cb20b0c7bd2af611ec280843d11fd052e0738f9682930aacbb1413b825e2c541558b5e825f0aa41568bde8223104421a80208207113cadd40eb87de008202bc0571071034636486cb198d0326348813081831a5c7774029831e02b40148021095a018c060858b06c654ac00280030e7a011c99280c901a2162c00295c5030a05740a5887b230613c488140d180061cf4256842d07aa21ec1ef40c982c64d4c1a440c180061cf438780c90efa0b3c83391e501d6058c7fd4063832203040c7806308e2197c0148021095a10b40b188ef2b8e0322060c06308c611cc014802102ce1624040861f0181020632b808102c103260db810280c7018c0688191031e02b443080c9069205f4b0282470875040e002817c81a300a401084ad01a20f643f383f481a30fd42618412818300a401080c1095a04c2060c589008a055c46084c307e9020627296da80c700a401084ad03cd00a60c8802900c6059c001873d01021cdc2c5964f06c602b41a480c1052a1bf409c83f502c2515c295853b09864f9c37188c30462035c1f181bf0be50306040858b0052593c056834906c61cfc39b80030e7a011ca9585bb264a030434e80d70d6e040c2b180d082071c5c068c87b0276127cb6640c1874a058c0b381a1041e116423288c31da2078c2d140818102000c39e83f9031e1df405681dd0182474c2058ffa81831c3c4598139264a244c252408182c600a60148191031e0202014c0290206018c06883f901820444048844d01a2033c01681490516078c350947702c20b040974149874a08e495f85f1029204ba088c04b008a0442060c02900c603441fc81872b5a4d7402280c0830f00a402e8063019e03441fc83a5011608cc312802d029204bc1f580c10f1223ba0a4c35f05820f02060c10308f21a5c060411187fe03b481c8405206900a60c88063030e040c1fc83a502ce052401485e302221cdc39f836328ea1a5c31593e701ae1adc42d81cf9f0a03bc07490368223040c088870f059e46440778fd48223018c081818702920fe401481850222183c07e412b8cbe09cc05a88b1005904462f181110c4203f2088c3a50c561a04925818f0875040e08183f90256000434d869d0d2a12bc0018063030e02b40e7964f27ce07641b183a502ce492c08886150cee244422c84651185076621d8333047d073e39e9780820704ac25780030e7a5e0425783f900c603440ae8187030a04ac000869b0d3a1a54067964f06c64f9c08181d9015a0fe40ae8187030a073c045843a839f034446080910c0e1e0ca958711039e4d2a081c16708d60114787845d118202dc7a185451186040ca54952a83b30e94925873104e504ae25780030e7a0fe439f81d9025616240008167015a108c0ef815d252a116c22c814e83bf00040b3845d031e4a540be41d99fae03a481f8469117906de39e800280530d541d1802922fd06860b183b480c70644031417d859e23aa031d5d1031e02541fc8003010206842c5873f0d06390c1b195c5052605440ac952b078618548a180630d3a1f4c35b867702fa08fa0d0c73d059e1c3c3be91d3015a0fbc15d861b0b720e3cb06416d878e09ca0a4c6d7298a3f2c2039174826310cc1da802082570b3c8d0405b867e016a065c3112066112c81b40a9841e0082033c3cb004100a620f84072301009e2b1855b06fe1ecc444848102e6388429d86c6804304ac03380291a2204c468a80211a2e343401380cb0152343c8428929192502a6033812b1a1a009c06580211a2e00a40a440278256019c0988d150e760dfc0c88ac7050e1efc4448027282e343a013c12b00ce00a468881311a2a009c39d40298256019c39d80211a2e160c0b68771005202a40958067026234541bf8e5b0f62499c0108d170e7616fc6869519187905b606580a9088a04ac03381311a2a077c0db40a980ce04ac0548d0a8263019c095873b0042345c732847c81531cec01083751a2d0086033812b0042324c0ec86bf0e7606842fe8d15015234340f88eef0a66046c3f940a98256019c39d859900ce04ac39d81a10042324c2fe8d15015207c468640a980ce04ac39d81a10042324c2fe8d150152029487787b103e607aa054c0670256008464981d90d7e0684054873b0aba11ec08d977a815304ac033873b0342008464985fd1a2a18f444787cb17ba197c685402183be04ac0338d0d0256019c1068d1503b21afc0d08ac70042342c9198bdd01520ddc39d81310f7e1ecc0b681070fe614cc497420d8d9607620f8c57b0ab6076435f806702561cec0d0855d0e5e342c74a846f08721edc3dd8527104e12d4a3e87c883b3077c033812b03b2345439d877500ce04ac0d081d91a2a2b1c0108d0b072a1cec7378bdd1a1a0dec05481310f7e1f143d9889f02da041c0f894611a2107fe257865b0a2907c63738f4f05b10766095806710b2221c90581df03b1068609580670e7606840f5c191158d077e033812b03221cea0d0c12b00ce343c39d857f034234442c081df1a2a1b24000940f210a56644438c9317ba482c44a8f4b2a5e4ee429f81eb1879))) (q (ReplayFast.packedGroup 6 0x946e98dd502623f8c1108fdb00a2059c2f183e908c2097c0adc23901290096257827d017a00942578181044208bc7ee859902b506062578fd90b32094c7f2815b8d261a641a9964a829f028c15686628227044c0778139029e055601082312141053ea0e81478462086c85441398462429a012c24708d20092089c1131f4608947d04113822604ae7cf82211f41044ea0e8fa5045e3e8206fc13d2f6902b68028253201501261178253208100d60ca80028057483cbb688308007000c0af80630226037c14f8063015a001409c833d006a053c0158147025601249c6946d0dc1012606f829f00c602b409c8048828f0bcc024402b81be0a7c0a782a900c602b409c833d00061aa435886ab0cd2003c330856f02a200aa06fc063015a001409c8003020e00d436a86db0e72377c3d8920b115a213c06f86a50da653fc3658331069e54b206fc035271a0bcc2b8400380c600d40a380ad029e037c001873d00920e640ad815505520df4355868705fa0ec42b7946f0cc10556001873d006a05520adc063068e044c06fc147029e02b40318035027201240ad938d05e6037c2c695990ae1056e03180ad028e04e4024814f006a055415486ab28da19a20aac0ad10a61ce436d800f0ae215bc3b988bb0d06395c02385330a52179c28684e10d69053e0568063006a001436a88450ec60aa43468347267e51b42db414780c600d40028275038a0a7c45687bf053e018c01a80ad0e720ddc3d988891cb61b44bd3922f0db504ae36d829f055204ac41c41398eee1262095d33f0b6e16349c68668822757940c0402b855200d40898047015a0014015868d0d56152caf286608227011c05680050dd21b6c2db82fd053e0aa43f188390cd200ae179802a81bf1b84365858c810b001404240cfadde04b2058c0b101de3f7c10f8fe6816346c48e182231fe1021606c81e0807300e4042809f01621b345b140b1a8c60aac02b8b190e2a2c8204fcb3b0556518c586408580720ab415480850d9a518c5dc408585520ab4a318be280c700140cb405b817a5a7202bc5bf2e3d00e61b482ad129100be1268247016d00ae03c802b060e3c1a014c287054a0ab45974005832200a40c780ad079e00140d982dd005e170401c88390006015c2b9824b2d1a02543ff87b3016214c202bc1d52cda1db40aa402f8052063c05682dd03660d041e782a5005e025428687cd00ae26743a384190e86056c11c4057812a14343e680ad07260af411c889902b61ecc72d8282805f02b40d98005092e185c02b81810b560e8419f95b30af619d4465965f01be1d0c32f805b0e8e02c49198923280600ba02dc73d04e2129a02bc00500ae249c962833f233a1f3442382b12921015e09c80ad12261312024c057009100a60c8802880a70464155831c805302b40c7805300b6000c01484930aea09741c187a88053063c02d80030302162c39f8363010a106442b802900c614240d64085815a063c00180050366021440895cf2c721ffa042c0ad031e000c0c0824708ce033c0c294670b1600140d986cb010a0bec0d1922f028e0d3c44688910fd61e3416883dd035204ac0144053831e02b421d809f0646001402983030cf1014e056818f0876027c0c08247000a0ab4383814f0cba549c029871303520ac408987cc829f02b438387510bb248bc3658419112255543a1878d020e197c87780a5029e09ca191c3f30b55027e123809f08ce0f84b024303815a1aac1238753071206043d485f70ea25ab432342fb902242143e8414f8f6a053a177cb53055a336a05cc5810171097e2c0929483e706c414c417baaf216d409a40a78da2029c60185bf0291029e0f980a70da20dc4b4697d7055a2ef45e78149162a06440bd8a82814f2fec36885550ffa1ffc44a87b3290e5d945fe80a70b02097c0c88a8284bf22549058389054a53fc79294a10c921bc412f41f385de077c5de832f0da20eac0c88a83092207cc3fe42ef8da230040c88a830a360824379804685cb23142788364838f0c7c0e3428b8f7e482ca2387fd0f5500ce145803285b312c402740178aa6005a16acb2b09362cb2167c43f016d068633e81a0854308441508acc84231f6415582a5150e2a7410885bf15f90b062c084af0d2e07743f395e6854306543ec42118fb2518c57d82c115f6084455e82cf1126216471086bf0c7a0b5401e80a52bf248dc53782a115390b5618f8327114229ba167c8050f761244877831f064e029436c8a6e85832ab41c487a884232bec10882ad14dd0af63cb94610b5505d61bf8557087211b43d187bb079205d408393bc857702ac564416982d605a418d42b98096034a159cd970b7e31b214dc0ab018e126c078879d0f3e482c3d98295869653fa148c291044a08848d74291a34e05f48e041018aba0402145c4f109de4462143c9731885092e2bb824a85030fe430e426187f2147212bc3f907a109561fc83f68043105c0104253882a0082041c0830041092625180208483127c010423f8a32008211ec41d004108e628980208463102c010422f88120082112c4030041088e200802084430ff4010421f87f6008210dc4210041083e20d8020805f04f4017420d8dde086a062c3430189081e19491cc83e30d9c15e41eba852081a018c339006105c6bcc817083c7245c05641df8bfa02b20eec5e3100d) (q (ReplayFast.packedGroup 6 0x1641c08293211619ac10280df013e29b453b944914d501ce01a80e501de04e4072800501b50146074807f025a039407781390abe12243bd859300e6001406d842d00a211840178131085a0f5c348861f0526502c02c81b700f65204058407388e201ca075c0bd048e14ba074c07f03c1036e03f80ef2e2e078403f877101b642b4391871d216615ac85a40dba5c61a448458279040a2c94b1a8b36818b000c2c986bf006a3eac7ca84d10ee20314387920f005103162df82850e1d010e02180e7000a007c004808925f6058c35f90c321320024213808902c61afc001803502ae05742cb859309c600e4175954505ce0b3404d83610c3e1dc407e4043800a007c004808925f6058c35f8003006a05748ea842709c600e433982e706ae586c2668028803f00140018035001212c400f80db06ea1da402180c514be03a45b08b691622554c10640e985562c3c1a88b2081b70aa4156801f000a000c01a800909620dd402180c514be2f845f58bcb02360832062c65f02da4cb2021c003000a5c7c06c865f025a002c99682730f7a02240ab815d06361ed41668104803f00140018035001212c4021971f2e2e518c06282ad054630fc00f8c40818b053c06c80df054a0b5407c8b2a8087001400185bf00860ab41a6809f14ca29b453b80b986e2081a04fc2ad06e2027c5bd8b4f040e2e1204fc371055a02acaf78b5100322e32021c003000a00d400485bf0962017402180df16c22d7c16c9463093602ac029870f20b5017652f8ab715962b2456a946301562b4c87794970f61010e0018035001216fc258802b1a46335c7c88d1880570aa42df80ab003e33646968be128c634ac97490ee803f02ac063849b053601fc1029009051240aa004c00901ce00ac021805d02c600149188157031d0026015804300ba058c004801f000600d4002809f000a48c40ab815d000a02e431585e10bbe179416484e3099a11e404e8a5f004a2c6205cc60b0c1a0a4c281814f0163076c04a409f80964d742d095ad03da053c05c40438056002400f8035000600140968043013e3f8c1108fdb0bc618ac3068ff109de02542c0937f2dde5d4204fc0e904624132021c0ef01da08947c4402b801204c4004801f000a00ac91881848057039c070904d045e4152004c009000a000c01a801f0056027c34e8043015b3f841108fe8813f00ac04f80e90042086c822409f80561664024cff504a63f82021c0e9004208c48204009800a48c40b18003006a007c01584af0012297c06280252c2a017430a84bf0b3201248cc872120bd002600184af000a48c40b18035003e00ac004946300861a6404f86852a0a053c1dc81c50159027e34c92310e621bb40a781808087000ca3180052462058c1398731026a053c0ae818104e6036c137835f02f500ae0159231023100ae257802b00ae297c01280b10ac21dd404f886a805703ac2578263008609cc0f585e923b61a6495e864d002a004cb7784430b22135c2d7802b012a1a140a781471f2e13c47d0411987a64f6403a80c504e603ae257928c818b5c7c52f8293095e009425f8192801304bc00f8009010704ac072811880130024097801f006a000cb0a805d0c2a0bd40ab8095018a01240708180801304bc001855d003e00d400281ad0106015c2df8009029e05549de84bb012a04640b1815701d606340e2c0df054a02ac595415582ba04660aa812a810706b4001855d006a020c08c809509be054414c41ad895e000a08cc0350976025400184af010704bc24a801f000600d4002809f010603840a78293026a064a041c01f000600d4002811901d6020c0b1812a826b1bb412386fe81d7020c09582ad02ae063409a80eb0156346209ad08904064252095c13501c204aa097c0c3092a007c0018035000a12bc06c92310b7e027c08c82ad010604d4055974f159234640978cd6826b3e1c1108f88825f3a3c08dc7c5113e505208cc0df069a04645358b4f170a2e0c104851b0ff504661b895dd015615643d887b72416499c3d0882701e204645368a7708721f242bd8223091d0466af78e8f1719037e5b08a6716d22d2c5af837f026d02c652f80b116c22d2c5af976f026d02c6155834d01ba0dc4af78b14813f077ca318a5f004a027c05882ab069a03742ea8b1481632d845a5860516bd009615682a9025e020c14d8be0803f00140128909004a0014b77801e80e71a5c088401f800612bc0018025264e01cc098801f0cbe074c35185e327c9007e012800500064bec0398131264e007c06c824700ee1a4410a8357074e06b40b280b101be140cb7d860d026902c60b28035012a04c438783450232046c18b9751016106b60128005000601cc97d801f01b200d4993824702621a4410a83a70702030c052831f0692518c940901d1192025408c83172f3606cc05881ad2ea106ce53b803d14e906b69fb913b0f7e009c5d04119855a020c08c8ff1044a3f9a039c0452b5900960018035000a00940b180450122007403984af0172053c0ad81a98b7e16041428eee832f29dc53a970b007902e60c2807300ea063c83a90a7044213c48518095017207720c7c225048241cc844909504060bc45a84185830a42b411290a8830b083c11790a683030604850825321510606110822f2149044e7fa822f1fd100960898003006a00140a780e701ca) (ReplayFast.packedGroup 6 0x10ec02b8beb06fe005c012813b095e2f8437780270f7d00961ca8024802f001452f843b003e00741bf805717d6025400b8be2804b57bc5f04023a41653fc5b0401f803a0aac21d8057055a2c840028a5f070e5c7c00482090ab61bac2eb88e9001e518458687f9012900760028a5f0876015c00e82ab055a0e1c5908b1f162e0dc406395ef1cfe04ec0f78094803b00740028a5f0876015cb8f800900460aa45b18b6b16d20e540a987751676007c5b04023803a001452f843b00ae5c7c0048beb17d22f8c1ca81530eea2ee45f0801f8baa07fc09d401d800a297c21d80572e3e002400e82a917d62fa439a8be10dde1efc3d995d717720adc19c81e3021e3a240918025017a035499a84b1025900760028a5f0876015c5888b6b04562d82005c0f709e613bc8844009800a007406c80030b7e007c00e800b0006002438785810046001402240238e1e01c403b856901f9007e00184b10011007600180090962002c0018005001200740b1801f2e3e053ca3180230b061dc445c90c30b9642f2011c01f00120074001971f28c600140a7971700161bac0b8870f11660b0c011809f0066037a011c03d029a564200fc009003a02340448169003e002c001802f0b7e58ec38788b306ae160401582930c2219f4011855f007a0b3c0db40238016002400e8089000616fc387802b05260b64046801f005e58ec1c080a5000a008c06f809f032d00f6046808903f100ae8a1811c8047007c001801d2cf6026c00585bf02c6002438785811166010c0448169000a1844a0f867d2cd606dc2ae802b0046080c8b2400b807a002c0028077008b4bec00f403d8012000c258800b02ae0072005c003000a0024258800b01b2053c00e81632176187c3118503012a076c172803d0056011443782ad00b100f6001971f28c60014b8b837501c201cc019d13b1229002e00480030962007c00285bf001602d404b89092dde4bec04a80b70cbe01c407080b101ba49fc03d816501b650ac8f0400b8016000c2df80090962007c002801d006602f4028803d012a014c85584f120ed00f60b180030b024d7c16090ba806700cc28180948067002400184b1003a022400f808d005e58ec1ab804300161dd42c9859702ba00cc01e9693020a51940e082a6807b0234044802d013605a4044963b06ba151427484b100661acc14b84c72502135c0dd81270855002e00185bf001212c400f80050a4206c40d5809501c200f400e816301120234021815d2c2a00bc01982e52c765c2c1ab8381020a00b400580bd013e518c06f80590406039c8b3400b8016408c48b896b0dc500f60018009096206ac04a8521003e001404b89092dde4bec94f80b70efe07040178071018a00f40588e1c80b302540708009000612c400f8005121202f402e90b520ee0074a31805909e2058c84a40e1862e0ab40d240b5800a02d404b801e81bb025400e8097000a2424b7792fb01b202dc0178077018b002421683d52a2e000c002826d0e6600cc06280ef01b7143438c82ef109a0a82062c0050a1a1c6417782a1024a3eca01ec5390b2600f4bed40b5a902035203dc495003a007c03d8009016210b41ed930081630f54216407b803e000c0158495003a03bc004800500f602c4a6d82471b8e02d421681311f9a545c97d929f1f6e5c6c7d7811f09e209b404a82d70a060a64132879b0d6e1c32058c0d9003901ee24a801d000a536c06c82470056518c32f8375000a5c2c24a801d00120a2407792fb2e3609b4a15807304061c9c7e3407381ce01ca015c0e7092a0014015807b003e169cb3d80b1013200a417782a108ce0e3404f8d250936346a058c15d20d6133c26890931156426a03dc005003a24240e7402b80060014073970b008a0ab4151802b00b216fc1958c2e80570ab424a800928c65c7c09d80bd005501661958ce319ae338417f8e8e808b0014001970b008a0162039c073169658d45b5407381ce0aac19783290c062c3c5ac8b5b05163a3a02cc003000a007c05e946301be0eb404f4045892a17142df80df054a0b5201ec28d0341008e00e909700a2091cb0d83a701c2008c1568045018e17fc5c69463007a2e2a022c023055a425c00e8051048e586c1d380e10d1a518c0d94023a12e007402882472c360e9c1ab80230e9a425c00e80e1206e055c87f804500120574044805d114e52a404a84f122fd008e00e82472c360e9c1c0909701c2055c87f80c702f2185c6968cd928c6049469580950012022408e90ef052645443d8866b05f2008a028ca5f018e03745b082a917c10076004801d0262187c001800501ce014402c83c302b201cc7f184f1029e02542df858101f9016639387211fde07847f887712cd5007600e80511f4a031439483c2803b02c40288005000601ec004861f000601440968059003a01ca062c131016201440968005000600240ac861f00e6007403dc07b03c21dc43488fa7052609ec5928b37164e0d44b8b40b181620f0c098805102b201cc0af8009000604b430f801d10ca1ccc7d48719018a078200ed2e327363e84bc5801d09e2518c0d480468163000c0048051025a080c10e8f9b1f4a4b8c307939b00b23e8400e8073035212f203dcf9b01ce3f0a039c14b1f6101660ab807b00b10146001807f025a0394077813900a200d403985bf000a02f400e80eb28c6)))) (q (q (ReplayFast.packedGroup 6 0x4ea04fc09f02fa08f47e5411181d2044434b80f1000a5a7448481e080b704fc380811880b300d4074816302be05640278059026e051c34b85df0c52043c08e811924ca05240eb805a82930464074811d0d7a378c35c834905d209a4b4e414782c604c209dd517019e0fb202cc1630262058c07486970d16040c07886e500b104e60749742826f09942194099817a020e04c826c80e301c4112808280e345dc110917e800701c4001405780ae000a01bc0370005033606680028197032c00140a18142000a09ad263000504be16c8002825705d400141298532000a080c1010005049e9de8002824b0acc00140c18182000a091d7b50005047e4188002823b1dfc001411b8362000a069c0d30005013e0278002823306ac00141178f72000a089c8030005043e45c8002820b0dd400141038dce000a07fc2f5000503ee2e2800281f3064c00140f7a41e000a078ceef000503b6a31800281d74c3400140e98b02000a073c55d000503963b8800281c3160c00140db8b36000a068c5990005030e2ca8002816f158400140ad8abe000a048c23f1a35020e0be91748043000c2cc802080f319ac0618485052644248a191c280e31584255406385425b04877405789860a6201bc13f0a061a4434b8039027e099431486230eea1c042e580f3044e0a6429d84c30c764e5418d835f06b2093c0b287252df600da024c6230d2e1a4411381b6807b02b428782128073000c01e8599007100f601e8063000500f696280710d7a04fc00181910b02065401e80db02ba140c37587091dde012202ad1d1045e47b2024c07f0572012402991d1044246ea029c16f1292014c10480d080a7014c65f86cd1b11014e063829b03ed00f609f8053007a022422a975080a704fc19f803d0a0602242f1901c809306bc9e140218092086c01091b4807304fc01c804d83e6000a01cc13f0a061c240488131009a00e403d97510bc6115419f862a809b04fc281809102621a5c348870900e21af425d94570a5214d426e84e100aa178c0c380f3005e238c11380b6807304fc281809102621a4400080e102be00e403c80030322160414c85970a76036402b80ff08aa01340414039827e140c04881310e1201c431585e3052200e40ca877700a621ea01cc13f0a061c2431580030072202400b40e1827e140c048813102ca0cfc80e85e301bf08f4112817d1fb103761b480a78eea000a048c13f00e21af40b180910116021c00197b50532130c01680a723aa083c112817d014602a639391c6814f1a4434b822701ad028e8c081dd22e902460018163027e01c40c897b50532036c0ca80a300ea024422a80a68147028c053c0390521028e91881dd00be012c3da8185012251dc3de978b0772028c1cf884280e304fc001858128ae029c0018775014e000c37180a902ba01c2054c6e30672029c0018599027e05949d485850221029e001813f0b02515c053813f01ba0ce419f940329be4d1c281887501510376053813f02ca4ea405480dd0d3207ca06ec5810a0613fc2e5852b24c1029e06e813f0a061c2438080a681bb04fc0b185030e025ed40ae86e3056e55e206dc15d0bf101c619c82b700c604fc15f93cf0b321cc418c804f2e05018e2c0813f28ad015e0c887090e020ce415b813f00c61c6c06d80572f6a029cb81812901ba5ddc2e5815d00e103760de81b501e6057403885990d2e47ec05e832081b70ce4ace406380c6035601581e680c74fa415b87df03ca00b40b5830f0e021c2405385810672000402b830b00c6094425d80d72e0604a40ae80a8814f1dd405340cd8f7a0a62065c033032202fa062c91d1a3100ce01980b58b7e000a019c02b006a056c01a8177000612bc015849509ea00cc05a8c410cc634640558559053e2f84a318d2b08de1ec43db920b0f42209cacf80f10a46008422940b5870e266c15284db186900ce00184f5095e00ccae6920b0ffa02d41528189186502d615a8032814f15842834033800613d401a84af0066029c61f8c2f18920e3411b85d5183d029e01a8003095e02d46909463014d02d696187c30f161efc41280c70afa00d40018583095e1dc40158495087203342478703018a158405a40c5887214442ac829b0446114a019c00309ea00d4257837f0ab600cc61f8137185d00ce063857d000613d401a817701b2160c257877107224b0c01995ef0f7e2f7c3d98173014a031440587670e061bf4349867b01e642f4284827f069103162c1877106b24f6c23b864d0d1e14dc3b040b590aa03ea058c371062502b619d912e814f052416940a18abe4cf204fd17700423f3a04dc2450cc648ac4a98210811302b41188021235101ee03d8fdb0462468a03dc02104423f8a03bc0a717bd01ce2aa8d1a80e3166408840638142151202ec3110206032a02cc059236608f47f0405982fa00847f940578a5604fc4bb4053856e018c31583352ea50146aeb96f50f620d3caba4045a41a21fa01ec1310b32044c118803c8087216471093290ba500f67f4821b239500ce42494ca805f075c196402b8962000a012c0e501ce3fc2011c4d72e65005e002843b00ae297c00e801f002e008c5f58be10dde1efc444851b022d008e21d801f003a001452f80570045005e00f801d000a297c21d8057002e008e1548b6b072a4ca401187b0802f007c00e800514be) (q (ReplayFast.packedGroup 6 0x4a4260853f0a7a140c091816300aa453c3ca961d061e0934b638723230501560ab8023000e0124212804d001a015c18d803d025214fc29d852b0a06048c0b1815d09d217ec02a879505da01744558723231e440c86f913300da4ec202ed61d0c2a03a41eb81b70cfa089a02ac5fb084a13a487b90d322a201b489987231036455499b88ab019a2214222809705da0c5498d848a809300f400381570046048c0ee816300721e548a7822f22a500f60ab8007024607740b1804900ba00f4112822f022e466201ec05d00921824037819b02ae008c003812303ba015c281816302ba13a4212831b04aa003440b881b1082098401e8067220100f6274860900de095440e8867084a07440ee872300aa22ac05d9423007a1724140405580de11141eb80a1012e01548ea909909060c52033c09303ba437407a84d10f02465401f88ab019a019c896405d809218240378157000e13a40358255103e1f74393872903ea048c0ee850300ba444a035c049000e055c011812303ba012c0b1815d000a13a401c822f2b5a4afc3ea82eb00d6432487a9113058e07f4be8406b85d60744178806b03fa00f40a290ce80d70bc443c8a6516a2031c8374049800e055c011812303ba012c0b1815d000a13a4024806b007256b495f87d505d601c404090e52272471c0fe85da81030bc4105933914ca2d44063906c80e3431c88590f1221a082cbe9406b8092001c0ab80230246077402b815d084a0c6c006806b0e52442a035c093084a066c09181dd09d201ac178872921ca03d444287ad0e4e1e048e3803f1156033489c806781663dba024c157000e140c091804b0792058c0ae90db21fa028c0248723230601762f68055825e4992024d2bf0faa44a48c182010bb5010607a935704a9001e011815702ba13a402a808d009210ac068805d00ce01c4267819f0082098441f925f0f4a095c2e485dd000e442c89c808126c9001e02084cf04c220fc92f82570bba17242ce883d25aa1e940cf8255000e01b497590f501030b140e640718e5243b2033c055009210ac06891b50e52017602a8049085603440b1815d09d24664870819f22f901260ab805700aa0c6c094853f0a7614ac28180e90c1a10a402480da80ab055c0118005006a03a401c805500ba03c427b81290a5603a4281805d01b6183407e862b00660b2452f405d8a061834074807080ab0154068805d041e020202ec09f044a05f48d24055813a088412991ca8047008c04780390116055c0748105035a016402a83eb0b5203f202ac00d0046055c07487e709fd014e15080c71971008e01180d1011e00e4043808b02ae03a402986250c421a64349805701fa00b4113849c80a7017401180c301a20574047808b01a603ac01c815702c6014c07680bd00ce032c07680e90a0603f4b2e8615061a1d22029c15d011e022c06980eb00ba1b8c01180d102c6001401a807f08ea1bac02a816f0066014a02ec02301a20574047808b01a603ac0ab816300ba024409a8083013245f439491b48133034404c845100ce4e6405e409da35208bc8da4099a3d2094c8dc409180ba008c068815d011e022c01c808702ae058c34c8099017a02ac033d03f0e52418202ec0870116008c068815d011e034c075803902ae058c002803500fe019c34c8091013201dc04e823700b9027604e8aeb159202e4572409d892a01fc06281fb055608a204cc65904ce06d4259887105c6150c3674091892a2aec6768033018e33d43ed90bd0eca4b3c259406781a603ac09a8067010708cc2c282ea80cf04d402ec091047e199c6778d770652068c391919880470574047808b01a603ac01c8163000a00d402e80990106008c048823f19de0ca40339176810703ac0488667009e020a04cc15d011e022c06980eb00ba00e40b18005006a013c048817d041e199c04c8083847e020a04cc00d01d6008c9cc80bd208a08fc0d340839aee1ea4659406784a6462202ec445001a035c119805d04e6020cb3d405d811e0034222805f0492035c11982350132019c01c80bd013a01745e9803506522f8a04cc445013202ac8214099813259ea06bc08f088a017c1248081011e111402f8249013f46ac11091bc810308bc12991a2804703a407b80ff004616a4943815900e20132011c0ff00b20034074804f0046039406d811b009a14b427e81590b9614dc33989328047013c07f80f727d20164074802301ae183481885cb01fa05640ab813d0222020404f40d7809e03fc07b8059001a03a428184fd1d4e056408d84c10d221b7c339863b01ae0022011c04f27d20034074861f01fa13940ac8157027a10b408884fd1d4e14fc08d84c100461a4407986730c75044607484fb0b960baca118111252d03fe07b80e902a20134281860d00e103de02c813f067200dc02640598206039402c811901ee03fc091860d027e59aa08cc1510245016625d8058822302b40b592348183062c411882b24161eec14a40598252055c098400d8182055c006869700990036006842b00b103ae25d812680b303040ab80e900b225fc06d405980b203040ab80e9007201c607280fc80b30034a6780c102ae013c02c812300e25c74040c727052100360608157006a18f4074804b0bd203ac006812307da51dc22f808f0a0602043848008818304442f4800501d204c434b80c10206) (ReplayFast.packedGroup 6 0x51841708899296e2b32009c0ad000e00d4007802b0af2004c6968beb29fe03b432f87bf1a8243bc052957f08f634d421b85f48027003c003802b006a00340078007006a03b432d84570a1a2f8a006c6f322763c9406388991a56009c0234009806a0024076800d003d0026004800d00250026006800f055a001401a801f001229dc53a857707121bccb06948706e6090c0e38a628013001c01a800f055a002400f84c9054a00ac2bc838700362e843d48015063e042200dc007006a003c1568009003e0a94015801b166a26141cf9609168e07a401d8114802b0e1c2648371166e2e843d4824705c202bc5a4827d055e2162009c005001e0ab400a80130a1a2e52009c2ad00362e4c28b801280371bcc1044015842229dc4318a7480275e8c5d0400f8002006a006c0d5000f00d40ad8001801e000405681ad000a0034010800700b2059c082933d0f7a033c01c80e907d604cc4598500800300840078001002a02d40f58013006a5c7a009c021001e000431a92ab002a039402f83e7016a004c01c812126264a3411d40158042003c0008635255600e41f288b3007a03440904001801e00bc01680350046000400a80ab009208a2011c02f005a040c0028021001e4a3407481430066012c3b3802309520d5c991812302b25e5a00ac00f005e00b405e81030976008401c80e901f2008c00a937e805f034402c402d8976008400780e9005a047c0a884fe805b03a425d80e703e2040c94685ed110209aa00ad3a902020054b3585b30c1a110c26b8e07045e383a011c4bb01ce0084007811f23ce061c34f4021801e00b40038021004500b60038023001e1a740444023801e001c01140119a562b4c14d8d20801f00440ac802b006a01640038137001a04bc017802d006e003a017c02b005e03a4078803500b20014150802d025e2b4c564837f1cb61eec4499416805f00d4015801100b2001409780e5005a003c1508ad315aa2b2ca07857b210a221c553889506724ee455b400f805e34d46928d33137e003c0638c992c6a0ce466d402f805e00fc696857f210a503c64b8887067222549dc8cd8807f00fc12d940f0672221c905820c807f0dfc06385530e5a0e543778a4f2bde1efc338866d0f66222416d87410d8a010a017c31f1a56350402880c72c6a327c19c8ce0805b00b405a80110056016418f8005009e00bc1c3803f008209643fe920b29fe01946c540418082362201fc02b009e0014008803500b200b405a802f063e259401f8041818e15f4022403f870e00340748d970aaa21fc1e285f70ffa029402087bd1e9500be18f82a1005e00fc18f922b210a0d3419c8ab4807f0e24915402f863e2bcc58483710aaa081c2698ac3021a0ce4559402d802200d40158059063e0014027800d005a0a8401780e5007e2bcc55180b1161100fe165922a805f044cb8b402d800a001c008815901b200d40158059063e013c0068387007e026c01690b701de3eb2016c387063e00ac02780e901ca0a9401685010dd644ec9158c82805b00ac09884c1098614ec01581370c4618a434880f301c604b4017822700fa02f401683d90fcd00fe1c3803f1b1237ec63a403f870e09643fe920b29fe0b7a01bc13901ca00ac35386a30c4606e2008c035009a18a4004804d0056001c30f800d00b200dc02d8623007e14b40088084809b001c0158130809706b405f80f8808f4cec69240198032011c01a80051595011e00c8047000a2b92023c2492bba0aac3d98005055a2a143ff8a6d2d1a257c5554019806a00640768047018901261558076808f00640768035049204bc04a81cb0f6257740e14019806a01041ca80ab008e34acaee82a50bee00643d88c6d063e58f467e40478ab20e542bf872f06fe11bc43687cb0b3e1ec43dd863f088e190444c819d11261fd43ad875910b21ab413b40419a3235bc10482a50ab60d441cd86eb0de6316c6768cb10ff2011a01fc0e901b500f6955805f0261008e06f807a803700d404a401181e606ec00d40078046001c0ab81230082015c18d8011007e00f409484c10a7e14f40ee850300921e54b0e830f049a5b1c39480a880931ca48ad4041802200fc01e800702ae008c09181dd0096057401c92bf0faa1e5488f915d21f2456c86a82170bb5004601f803d000e055c011812303ba012c0b1815d000a012402a80112b5a4afc3ea82eb045e4234891916d058e1344029401189d205740ab80070046048c0ee803d007e012402a80110252130402b8503006a109418d804d01261ca48af90fb00821804983916a808303d403680412266205c40d884104c20ca419588f502161e0202ac72921ad0046024803f007a055c011800702521304295812303ba015c281816302ba13a401c8709084a0c6c006804d012601549e796cb0022435c86590d9042e037202ac5f11ede508c059816080230bb49e796cb0e520042024c03f02ae008c0038129098214fc29e85030246077402b804b02ba217c03a87952c3a0c3c01682ed049a024cb63872909d2004439390ea802300443939146802300443939112802301b407a8010808301b4020403f82ae008c003805700920c6c049803d025214fc09181dd0a060f240b1815d09d20154051915321ba440442f879501ea01b489682ed002322140cc803f002101560ab8023000e015c024831b007a))) (q (q (ReplayFast.packedGroup 4 0xc0048007006a003c00680130de6005469080ed1a322f7c37795fd0f7e30fc3d994cb00e6077c64a81830552335ca468b5e802b004c0038035005602ac00a80c7003234ac00bc0a701da02f482e40159cfe003a008c7bf0f6620942ac80ab000a001c01a802b002a34ac00887c900fe192a00ac035016e03b493081c30c7a0302009c007006a5d3c6918d410ab203b4696822d018e1edc2e7862900390036006974f21de1ec43dd920b112656849c88c4b19c6216491786bf00623282006c55b06fe1cb42bc86f3072a152c99d97a32276226444f87b305b61f140ec817e800700240038035001e000c006839500263504076865b08ae143469a4013800e00d40018009001a0e54030838d19c652341a78017000e00d4a468b6b001e197c47c814119421b2c28683311a6a54b408388be801b00140038035001e00ac0068ad305c2004a006c007006a003c0028014800700240028035001e000c3d88895001a518456a401581da196c22b80138a1a2b32006c0030f6222549058009006a0004a7f8218800700240098009002a003c003802b006a4ca41bd8eeb000600346a040038012001c01a800f0056000c4418d2505ee34d200ac005000e00d4015932906f63bac5698acd1106000a009c005000e00d4007802b00262b5453f80ed15a6) (ReplayFast.packedGroup 3 0x14004800d15aa1bcc0018ac9057600ac0008acb0936004c56983090d5e2a540058e0d20b61c3c2d68141154e4c9436590588017000c0038035001e0024002800d15aa1bcc5648acb093600ac4848015216a00940ab800a802b000c0028007006a242400a8009001a0aec56a8ac91596126c00983090d5e2a5413e824700560004387948d073e299c93b828f0d220324215830510be01a200ac005001a001c01a8009001e2b542bb800315922b2c21c82bb0de6126c0098ad30e5e0dfc1808acd01ce0c243578a950056000408d905d23ca06fc09589090e1e226427684eb216e103403c87548027001c0158016801b)) (q (ReplayFast.packedGroup 2 0x4072802b01f602d4082803518923484008959e80070004001800f000e0384072810f016a001401a8009015614340318c428013001c07080e5021e041400780350a1a346a001c00f000e000407080e5021e02d408282a50392001c07080e5021e02d400780350f96143431e8113005100060078007006a) (ReplayFast.packedGroup 1 0x1400380350056000405a80fb0006002414e8aa2801300241c380030002001c01580fb016a04143a98371054a318caf781248013003c2bc8003000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41136 : (runProg 6 (evenMask 217) (s41136,get4 s41136 0) p41136).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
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
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1476 := (m.upC 28 0 [30, 60] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2901 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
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
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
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
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4269 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4396 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 42] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [31, 42] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [35, 42] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4583 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4675 := (m.poolC true [42, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4687 := (m.poolC true [42, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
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
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [6] [12, 60] 1 0 (by decide))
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
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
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
  have Z6168 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6216 := (m.poolC false [9, 53] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6231 := (m.poolC false [9, 63] [60] 0 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 27] [12] 1 0 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [12] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [12] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 58] [12] 1 0 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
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
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [60] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6684 := (m.poolC false [53, 58] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 63] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 27, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 27, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 63] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 27, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 58, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h8 h14 h24 h44 h60 h64 h76 h78 h80 h94 h99 h103 h108 h120
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u12 := (R u76 Z565 76)
  have u16 := (R u80 Z777 80)
  have u88 := (R u24 Z1201 24)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u124 := (R u60 Z3052 60)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s41136 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3616,Z6888,(R u1 Z3 1)⟩,⟨Z993,(R Z4591 u103 103),Z993,Z993⟩,⟨Z1822,Z5479,Z1822,Z1822⟩,⟨(R u49 Z2587 49),Z6060,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R u8 Z147 8),Z3861,Z7087,(R u8 Z147 8)⟩,⟨Z1161,Z5212,Z1161,Z1161⟩,⟨Z1983,Z5580,Z1983,Z1983⟩,⟨(R u120 Z2820 120),Z6252,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u65 Z447 65),Z4280,Z7347,(R u65 Z447 65)⟩,⟨Z1391,Z5301,Z1391,Z1391⟩,⟨(R Z2238 u108 108),Z5691,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3041,(R Z6536 u99 99),Z3041,Z3041⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R Z4439 u103 103),(R Z7699 u99 99),(R (R Z748 u13 13) u16 16)⟩,⟨Z1553,Z5385,Z1553,Z1553⟩,⟨(R u109 Z2409 109),Z5809,(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3319,Z6713,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3668,Z6954,(R u65 Z26 65)⟩,⟨Z1009,(R Z4628 u103 103),Z1009,Z1009⟩,⟨(R u44 Z1838 44),Z5511,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2661 120),(R Z6098 u64 64),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R u65 Z239 65),Z3886,(R Z7128 u99 99),(R u65 Z239 65)⟩,⟨(R u24 Z1206 24),Z5230,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u8 Z2039 8),Z5607,(R u8 Z2039 8),(R u8 Z2039 8)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6366 u99 99),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z512,Z4329,Z7493,Z512⟩,⟨Z1414,Z5326,Z1414,Z1414⟩,⟨(R u45 Z2299 45),Z5723,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u60 (R u44 Z3062 44) 60),(R Z6578 u99 99),(R u60 (R u44 Z3062 44) 60),(R u60 (R u44 Z3062 44) 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4483 u103 103),(R Z7732 u64 64),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u93 Z1591 93),Z5417,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u49 Z2493 49),Z5852,(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨Z3395,(R Z6739 u99 99),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3729,(R Z6992 u99 99),(R u1 Z44 1)⟩,⟨Z1042,Z4675,Z1042,Z1042⟩,⟨(R u109 Z1917 109),(R Z5534 u103 103),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2751,Z6140,Z2751,Z2751⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z4215,(R Z7169 u64 64),(R (R Z299 u72 72) u78 78)⟩,⟨(R u93 Z1299 93),Z5253,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u109 Z2121 109),(R Z5631 u103 103),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 Z2947 60),Z6408,(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z550,Z4352,Z7543,Z550⟩,⟨Z1450,(R Z5344 u103 103),Z1450,Z1450⟩,⟨(R u109 Z2325 109),Z5752,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3181 u64 64),Z6612,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z926,Z4526,(R Z7773 u99 99),Z926⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5436,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2518 113),Z5976,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3463,Z6807,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3793,(R Z7026 u64 64),(R u1 Z91 1)⟩,⟨(R u24 Z1111 24),Z5194,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z1957,Z5554,Z1957,Z1957⟩,⟨Z2777,Z6194,Z2777,Z2777⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z4248,(R Z7247 u64 64),(R u24 (R u8 Z356 8) 24)⟩,⟨Z1353,Z5275,Z1353,Z1353⟩,⟨(R Z2185 u108 108),Z5661,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R Z2994 u124 124),Z6496,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u76 Z605 76),(R Z4392 u103 103),Z7607,(R u76 Z605 76)⟩,⟨(R u93 Z1494 93),(R Z5365 u103 103),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2358 109),Z5778,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3258,Z6676,Z3258,Z3258⟩⟩,⟨⟨Z968,Z4556,Z7815,Z968⟩,⟨Z1756,(R Z5456 u103 103),Z1756,Z1756⟩,⟨(R u113 Z2550 113),Z6016,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3525,(R Z6847 u64 64),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3632,Z6893,(R u1 Z11 1)⟩,⟨Z997,Z4599,Z997,Z997⟩,⟨(R u44 Z1826 44),(R Z5483 u103 103),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u49 Z2591 49),(R Z6068 u99 99),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u76 Z176 76),Z3874,(R Z7098 u99 99),(R u76 Z176 76)⟩,⟨Z1190,Z5216,Z1190,Z1190⟩,⟨Z1994,(R Z5590 u103 103),Z1994,Z1994⟩,⟨(R Z2839 u103 103),Z6274,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨(R u14 Z476 14),Z4294,(R Z7362 u99 99),(R u14 Z476 14)⟩,⟨Z1400,Z5312,Z1400,Z1400⟩,⟨(R u44 Z2243 44),Z5701,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3045,Z6548,Z3045,Z3045⟩⟩,⟨⟨(R u80 Z760 80),Z4448,Z7706,(R u80 Z760 80)⟩,⟨(R u29 Z1557 29),(R Z5392 u103 103),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2421 109),(R Z5821 u103 103),(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨Z3333,(R Z6722 u99 99),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3677,(R Z6962 u99 99),(R u65 Z30 65)⟩,⟨Z1023,(R Z4644 u103 103),Z1023,Z1023⟩,⟨Z1863,Z5516,Z1863,Z1863⟩,⟨(R u120 Z2673 120),Z6108,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u14 (R u8 Z261 8) 14),Z4195,(R Z7139 u99 99),(R u14 (R u8 Z261 8) 14)⟩,⟨(R u24 (R u8 Z1213 8) 24),Z5237,(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨(R Z2051 u56 56),Z5611,(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨Z2893,Z6378,Z2893,Z2893⟩⟩,⟨⟨(R Z534 u12 12),Z4334,(R Z7513 u99 99),(R Z534 u12 12)⟩,⟨(R u60 Z1420 60),Z5330,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2313 109),(R Z5727 u103 103),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u60 (R u44 Z3072 44) 60),(R Z6586 u99 99),(R u60 (R u44 Z3072 44) 60),(R u60 (R u44 Z3072 44) 60)⟩⟩,⟨⟨Z883,Z4496,(R (R Z7740 u64 64) u99 99),Z883⟩,⟨(R u93 Z1595 93),Z5421,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u113 Z2506 113),Z5868,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3420,Z6745,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3739,Z6998,(R u65 Z64 65)⟩,⟨(R u93 Z1076 93),Z4691,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1931,Z5540,Z1931,Z1931⟩,⟨(R u120 Z2762 120),Z6154,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u8 Z310 8),Z4220,Z7182,(R u8 Z310 8)⟩,⟨Z1322,Z5259,Z1322,Z1322⟩,⟨Z2136,Z5638,Z2136,Z2136⟩,⟨(R u60 Z2958 60),(R Z6416 u99 99),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z556,Z4366,Z7555,Z556⟩,⟨(R Z1461 u124 124),Z5351,(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2330 45),Z5756,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3205,Z6624,Z3205,Z3205⟩⟩,⟨⟨Z931,Z4531,(R Z7785 u99 99),Z931⟩,⟨Z1712,Z5442,Z1712,Z1712⟩,⟨Z2522,Z5988,Z2522,Z2522⟩,⟨Z3488,(R Z6817 u64 64),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3800,Z7039,(R u1 Z101 1)⟩,⟨Z1140,Z5198,Z1140,Z1140⟩,⟨Z1963,(R Z5560 u103 103),Z1963,Z1963⟩,⟨Z2785,Z6204,Z2785,Z2785⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z4253,(R Z7271 u64 64),(R u24 (R u8 Z365 8) 24)⟩,⟨(R Z1358 u94 94),Z5280,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2189,Z5670,Z2189,Z2189⟩,⟨(R Z2998 u124 124),Z6504,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4401,(R Z7611 u64 64),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u93 Z1498 93),Z5371,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R Z2381 u78 78),(R Z5789 u103 103),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3263,Z6683,Z3263,Z3263⟩⟩,⟨⟨Z979,Z4563,(R Z7836 u64 64),Z979⟩,⟨Z1761,Z5462,Z1761,Z1761⟩,⟨(R u113 Z2554 113),Z6024,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3564,(R (R Z6855 u64 64) u99 99),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3639,(R Z6900 u64 64),(R u1 Z18 1)⟩,⟨(R u24 Z1001 24),Z4604,(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1830,Z5493,Z1830,Z1830⟩,⟨(R u113 Z2612 113),Z6080,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3878,(R Z7106 u64 64),(R Z190 u72 72)⟩,⟨(R Z1196 u88 88),Z5222,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2001,Z5596,Z2001,Z2001⟩,⟨(R u120 Z2871 120),Z6288,(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨(R u76 Z488 76),Z4312,(R Z7376 u64 64),(R u76 Z488 76)⟩,⟨Z1406,Z5316,Z1406,Z1406⟩,⟨(R u60 (R u44 Z2248 44) 60),Z5711,(R u60 (R u44 Z2248 44) 60),(R u60 (R u44 Z2248 44) 60)⟩,⟨(R Z3049 u124 124),Z6556,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z810 76) 80),Z4463,Z7710,(R u80 (R u76 Z810 76) 80)⟩,⟨(R u29 Z1567 29),Z5398,(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u80 Z2470 80),(R Z5827 u103 103),(R u80 Z2470 80),(R u80 Z2470 80)⟩,⟨Z3341,Z6729,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3684,(R Z6970 u64 64),(R u1 Z36 1)⟩,⟨Z1030,Z4652,Z1030,Z1030⟩,⟨(R (R Z1868 u99 99) u108 108),Z5522,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R u49 Z2693 49),Z6120,(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨(R u14 Z267 14),Z4202,Z7148,(R u14 Z267 14)⟩,⟨Z1254,Z5242,Z1254,Z1254⟩,⟨(R u120 Z2073 120),(R Z5617 u103 103),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u113 Z2921 113),Z6386,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u76 Z541 76),(R Z4339 u103 103),Z7520,(R u76 Z541 76)⟩,⟨(R u60 Z1428 60),Z5334,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u109 Z2317 109),Z5733,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z6594 u99 99),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z906,Z4514,Z7746,Z906⟩,⟨(R u80 Z1638 80),Z5425,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u113 Z2510 113),Z5956,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3451,Z6771,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3759,(R Z7004 u99 99),(R u65 Z68 65)⟩,⟨(R u93 Z1088 93),Z4703,(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1943,Z5544,Z1943,Z1943⟩,⟨Z2769,(R Z6166 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z343,Z4227,Z7212,Z343⟩,⟨Z1329,Z5263,Z1329,Z1329⟩,⟨(R u44 Z2152 44),Z5646,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨Z2978,Z6430,Z2978,Z2978⟩⟩,⟨⟨(R u80 (R u76 Z592 76) 80),Z4374,Z7580,(R u80 (R u76 Z592 76) 80)⟩,⟨(R u29 Z1476 29),(R Z5355 u103 103),(R u29 Z1476 29),(R u29 Z1476 29)⟩,⟨(R u45 Z2334 45),(R Z5763 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3209 u94 94),Z6656,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z936,Z4536,(R (R Z7795 u64 64) u99 99),Z936⟩,⟨Z1736,(R Z5446 u103 103),Z1736,Z1736⟩,⟨(R u49 Z2526 49),(R Z5996 u99 99),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3495,Z6833,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3817,Z7054,(R u65 Z115 65)⟩,⟨(R Z1146 u94 94),Z5202,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1969,Z5566,Z1969,Z1969⟩,⟨Z2804,Z6216,Z2804,Z2804⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4260,(R Z7311 u99 99),(R (R u8 Z375 8) u16 16)⟩,⟨Z1368,(R Z5287 u103 103),Z1368,Z1368⟩,⟨(R u44 Z2198 44),Z5674,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u60 Z3004 60),Z6516,(R u60 Z3004 60),(R u60 Z3004 60)⟩⟩,⟨⟨(R (R u14 (R Z694 u13 13) 14) u16 16),Z4416,Z7625,(R (R u14 (R Z694 u13 13) 14) u16 16)⟩,⟨(R u29 (R u14 Z1503 14) 29),Z5375,(R u29 (R u14 Z1503 14) 29),(R u29 (R u14 Z1503 14) 29)⟩,⟨(R u45 Z2385 45),(R Z5795 u103 103),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨(R u120 Z3298 120),Z6692,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨Z984,Z4568,Z7844,Z984⟩,⟨Z1786,Z5466,Z1786,Z1786⟩,⟨(R u113 Z2558 113),Z6034,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3575,Z6861,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3645,Z6946,(R u65 Z22 65)⟩,⟨Z1005,Z4620,Z1005,Z1005⟩,⟨Z1834,Z5501,Z1834,Z1834⟩,⟨Z2628,Z6088,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z226 65),Z3882,Z7122,(R u65 Z226 65)⟩,⟨Z1200,Z5226,Z1200,Z1200⟩,⟨Z2032,Z5601,Z2032,Z2032⟩,⟨(R u120 Z2878 120),Z6358,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u76 Z500 76),Z4319,Z7395,(R u76 Z500 76)⟩,⟨Z1410,Z5320,Z1410,Z1410⟩,⟨(R u60 (R u44 Z2256 44) 60),(R Z5717 u103 103),(R u60 (R u44 Z2256 44) 60),(R u60 (R u44 Z2256 44) 60)⟩,⟨(R u60 (R u44 Z3055 44) 60),(R Z6567 u64 64),(R u60 (R u44 Z3055 44) 60),(R u60 (R u44 Z3055 44) 60)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4471,(R Z7722 u64 64),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1581 93),Z5406,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u80 Z2481 80),Z5841,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3357,Z6734,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3715,Z6986,(R u1 Z40 1)⟩,⟨(R Z1037 u88 88),Z4666,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u45 Z1873 45),Z5527,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u113 Z2720 113),Z6132,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z4210,Z7160,(R (R Z295 u72 72) u78 78)⟩,⟨(R u93 Z1286 93),Z5248,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2107,(R Z5625 u103 103),Z2107,Z2107⟩,⟨(R u113 Z2934 113),Z6396,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u76 Z545 76),Z4346,(R Z7533 u99 99),(R u76 Z545 76)⟩,⟨(R u76 Z1442 76),Z5340,(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨(R u109 Z2321 109),Z5741,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R Z6600 u64 64) u99 99),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩,⟨⟨Z922,Z4520,(R Z7762 u64 64),Z922⟩,⟨Z1659,Z5432,Z1659,Z1659⟩,⟨(R u113 Z2514 113),Z5964,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3456,Z6800,Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z87,Z3765,Z7013,Z87⟩,⟨(R u24 Z1098 24),Z4708,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1951,Z5550,Z1951,Z1951⟩,⟨(R u120 Z2773 120),Z6180,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4234,Z7224,(R (R Z350 u72 72) u103 103)⟩,⟨Z1342,(R Z5269 u103 103),Z1342,Z1342⟩,⟨Z2179,(R Z5655 u103 103),Z2179,Z2179⟩,⟨Z2990,Z6440,Z2990,Z2990⟩⟩,⟨⟨(R u80 (R u76 Z597 76) 80),Z4384,(R Z7587 u64 64),(R u80 (R u76 Z597 76) 80)⟩,⟨(R u93 Z1490 93),Z5361,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5769,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R Z3234 u64 64),Z6666,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z959,Z4551,Z7808,Z959⟩,⟨Z1751,Z5452,Z1751,Z1751⟩,⟨(R u49 Z2530 49),Z6008,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3503,(R Z6839 u99 99),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,Z7082,(R u65 Z126 65)⟩,⟨(R u24 Z1154 24),Z5208,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1973,Z5572,Z1973,Z1973⟩,⟨(R Z2810 u56 56),(R Z6232 u64 64),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R u1 Z420 1),Z4272,(R Z7323 u99 99),(R u1 Z420 1)⟩,⟨Z1380,Z5293,Z1380,Z1380⟩,⟨Z2215,(R Z5681 u103 103),Z2215,Z2215⟩,⟨Z3015,Z6526,Z3015,Z3015⟩⟩,⟨⟨Z742,Z4427,Z7691,Z742⟩,⟨(R u29 Z1507 29),Z5381,(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u45 Z2395 45),Z5801,(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨Z3306,(R Z6700 u64 64),Z3306,Z3306⟩⟩,⟨⟨Z989,Z4584,Z989,Z989⟩,⟨Z1818,(R Z5473 u103 103),Z1818,Z1818⟩,⟨(R u49 Z2577 49),Z6048,(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3596,(R Z6882 u64 64),Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3618,Z6890,(R u1 Z5 1)⟩,⟨(R u24 Z994 24),(R Z4592 u103 103),(R u24 Z994 24),(R u24 Z994 24)⟩,⟨(R u44 Z1823 44),Z5480,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u49 Z2588 49),Z6062,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u8 Z160 8),Z3866,Z7089,(R u8 Z160 8)⟩,⟨Z1167,Z5213,Z1167,Z1167⟩,⟨Z1984,Z5586,Z1984,Z1984⟩,⟨(R u120 Z2822 120),Z6256,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4284 u103 103),Z7350,(R u65 Z452 65)⟩,⟨Z1394,Z5302,Z1394,Z1394⟩,⟨(R (R Z2239 u99 99) u108 108),Z5693,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3042,Z6538,Z3042,Z3042⟩⟩,⟨⟨(R Z750 u13 13),Z4442,(R Z7702 u99 99),(R Z750 u13 13)⟩,⟨(R u29 Z1554 29),Z5388,(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2411 109),Z5810,(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3320,Z6718,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3671,Z6957,(R u65 Z27 65)⟩,⟨Z1017,(R Z4631 u103 103),Z1017,Z1017⟩,⟨Z1856,(R Z5513 u103 103),Z1856,Z1856⟩,⟨(R u120 Z2666 120),(R Z6100 u64 64),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z244,Z3946,Z7129,Z244⟩,⟨(R u24 (R u8 Z1207 8) 24),Z5233,(R u24 (R u8 Z1207 8) 24),(R u24 (R u8 Z1207 8) 24)⟩,⟨(R u8 Z2043 8),Z5608,(R u8 Z2043 8),(R u8 Z2043 8)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R Z6368 u99 99),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z524,Z4330,Z7495,Z524⟩,⟨Z1415,Z5327,Z1415,Z1415⟩,⟨(R u45 Z2303 45),Z5724,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u60 (R u44 Z3066 44) 60),(R Z6580 u99 99),(R u60 (R u44 Z3066 44) 60),(R u60 (R u44 Z3066 44) 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4491,(R Z7733 u99 99),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u93 Z1592 93),Z5418,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u49 Z2500 49),Z5855,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3412,Z6740,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3733,Z6993,(R u1 Z45 1)⟩,⟨(R u29 Z1044 29),Z4676,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨(R Z1920 u103 103),Z5535,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2754,Z6146,Z2754,Z2754⟩⟩,⟨⟨Z300,Z4216,(R Z7171 u64 64),Z300⟩,⟨Z1304,Z5256,Z1304,Z1304⟩,⟨(R u109 Z2122 109),Z5633,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 Z2950 60),Z6410,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z551,Z4362,Z7544,Z551⟩,⟨(R u76 Z1451 76),Z5345,(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨(R u109 Z2326 109),(R Z5753 u103 103),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R Z3182 u64 64),Z6614,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z927,Z4527,(R Z7774 u99 99),Z927⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5437,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2519 113),Z5978,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3464,Z6810,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3794,Z7029,(R u1 Z92 1)⟩,⟨Z1114,Z5195,Z1114,Z1114⟩,⟨Z1960,Z5557,Z1960,Z1960⟩,⟨Z2778,Z6196,Z2778,Z2778⟩⟩,⟨⟨(R u8 Z357 8),Z4250,Z7249,(R u8 Z357 8)⟩,⟨(R Z1354 u94 94),Z5276,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R Z2186 u108 108),Z5662,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R Z2995 u124 124),(R Z6498 u99 99),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z608 76) 80),Z4395,Z7608,(R u80 (R u76 Z608 76) 80)⟩,⟨(R u93 Z1495 93),Z5366,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2360 109),Z5781,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3259,Z6678,Z3259,Z3259⟩⟩,⟨⟨Z969,(R Z4558 u103 103),(R Z7816 u64 64),Z969⟩,⟨Z1757,Z5457,Z1757,Z1757⟩,⟨(R u113 Z2551 113),Z6018,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3547,(R Z6848 u99 99),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z6895,(R u1 Z14 1)⟩,⟨Z998,Z4600,Z998,Z998⟩,⟨(R u44 Z1827 44),(R Z5486 u103 103),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u113 Z2602 113),Z6070,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3875,Z7099,(R u76 Z181 76)⟩,⟨Z1193,Z5217,Z1193,Z1193⟩,⟨Z1996,Z5591,Z1996,Z1996⟩,⟨(R u120 Z2867 120),Z6280,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u14 Z477 14),Z4295,(R Z7364 u99 99),(R u14 Z477 14)⟩,⟨Z1401,Z5313,Z1401,Z1401⟩,⟨(R u44 Z2244 44),Z5708,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R Z3046 u124 124),Z6550,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩,⟨⟨Z767,Z4451,Z7707,Z767⟩,⟨(R u29 Z1564 29),(R Z5395 u103 103),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u109 Z2424 109),(R Z5822 u103 103),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨Z3335,Z6723,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3679,Z6963,(R u65 Z32 65)⟩,⟨Z1024,(R Z4647 u103 103),Z1024,Z1024⟩,⟨(R (R Z1865 u99 99) u108 108),Z5519,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨(R Z2678 u124 124),Z6114,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u14 (R u8 Z262 8) 14),Z4196,(R Z7143 u99 99),(R u14 (R u8 Z262 8) 14)⟩,⟨(R u24 (R u8 Z1215 8) 24),(R Z5239 u103 103),(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2067,Z5612,Z2067,Z2067⟩,⟨(R u49 Z2895 49),Z6380,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R Z536 u12 12),Z4335,Z7514,(R Z536 u12 12)⟩,⟨(R u60 Z1422 60),Z5331,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2314 109),(R Z5730 u103 103),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z6588 u99 99),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z894,Z4507,Z7742,Z894⟩,⟨Z1606,Z5422,Z1606,Z1606⟩,⟨(R u113 Z2507 113),Z5883,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3422,Z6746,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3741,(R Z7000 u64 64),(R u65 Z65 65)⟩,⟨(R u93 Z1077 93),Z4692,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1936,Z5541,Z1936,Z1936⟩,⟨(R u120 Z2763 120),Z6156,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z315,(R Z4223 u103 103),Z7202,Z315⟩,⟨Z1323,(R Z5260 u103 103),Z1323,Z1323⟩,⟨Z2145,Z5641,Z2145,Z2145⟩,⟨(R u60 Z2959 60),Z6420,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z557,Z4367,(R Z7556 u64 64),Z557⟩,⟨(R u29 Z1468 29),Z5352,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2331 45),Z5760,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3206 u94 94),(R Z6626 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z932,Z4532,(R (R Z7786 u64 64) u99 99),Z932⟩,⟨Z1723,Z5443,Z1723,Z1723⟩,⟨(R u49 Z2523 49),Z5990,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3489,Z6829,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3810,Z7042,(R u1 Z102 1)⟩,⟨(R (R Z1142 u88 88) u94 94),Z5199,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1965,(R Z5561 u103 103),Z1965,Z1965⟩,⟨Z2787,Z6210,Z2787,Z2787⟩⟩,⟨⟨(R u8 Z366 8),Z4254,Z7280,(R u8 Z366 8)⟩,⟨(R Z1359 u94 94),Z5284,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u44 Z2191 44),Z5671,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z2999,Z6510,Z2999,Z2999⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4402,Z7619,(R u109 (R u93 Z664 93) 109)⟩,⟨(R (R u93 Z1499 93) u94 94),Z5372,(R (R u93 Z1499 93) u94 94),(R (R u93 Z1499 93) u94 94)⟩,⟨Z2382,(R Z5790 u103 103),Z2382,Z2382⟩,⟨(R u120 Z3292 120),Z6684,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z980,Z4564,Z7840,Z980⟩,⟨Z1762,Z5463,Z1762,Z1762⟩,⟨(R u113 Z2555 113),(R Z6026 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3566,Z6857,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3641,Z6903,(R u65 Z19 65)⟩,⟨(R u24 Z1002 24),Z4615,(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1831,Z5494,Z1831,Z1831⟩,⟨(R u113 Z2614 113),Z6082,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z194,Z3879,Z7118,Z194⟩,⟨(R Z1197 u88 88),Z5223,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2002,Z5598,Z2002,Z2002⟩,⟨(R u120 Z2872 120),(R Z6292 u64 64),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R u76 Z489 76),Z4314,Z7385,(R u76 Z489 76)⟩,⟨Z1407,Z5317,Z1407,Z1407⟩,⟨(R u60 (R u44 Z2250 44) 60),Z5712,(R u60 (R u44 Z2250 44) 60),(R u60 (R u44 Z2250 44) 60)⟩,⟨(R Z3050 u124 124),Z6560,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩,⟨⟨(R u80 Z813 80),Z4464,(R Z7711 u64 64),(R u80 Z813 80)⟩,⟨(R u29 Z1568 29),Z5401,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u80 Z2471 80),(R Z5830 u103 103),(R u80 Z2471 80),(R u80 Z2471 80)⟩,⟨Z3351,(R Z6730 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,Z6982,(R u1 Z37 1)⟩,⟨Z1031,Z4654,Z1031,Z1031⟩,⟨(R (R Z1869 u99 99) u108 108),Z5523,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R u113 Z2708 113),Z6126,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z283,Z4203,Z7149,Z283⟩,⟨(R u29 Z1255 29),Z5245,(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R (R Z2078 u72 72) u103 103),Z5618,(R (R Z2078 u72 72) u103 103),(R (R Z2078 u72 72) u103 103)⟩,⟨(R u113 Z2927 113),Z6388,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R u76 Z542 76),(R Z4340 u103 103),(R Z7522 u99 99),(R u76 Z542 76)⟩,⟨(R u60 Z1431 60),Z5335,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2318 109),Z5736,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z6596 u99 99),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨Z907,Z4515,(R Z7747 u64 64),Z907⟩,⟨(R u80 Z1642 80),Z5426,(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u113 Z2511 113),Z5958,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3452,Z6777,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3762,(R (R Z7008 u64 64) u99 99),(R u65 Z69 65)⟩,⟨Z1091,Z4704,Z1091,Z1091⟩,⟨Z1946,Z5545,Z1946,Z1946⟩,⟨Z2770,(R Z6168 u64 64),Z2770,Z2770⟩⟩,⟨⟨(R Z347 u72 72),Z4228,Z7216,(R Z347 u72 72)⟩,⟨Z1330,Z5266,Z1330,Z1330⟩,⟨Z2156,Z5652,Z2156,Z2156⟩,⟨Z2979,Z6432,Z2979,Z2979⟩⟩,⟨⟨(R u76 Z593 76),Z4378,Z7582,(R u76 Z593 76)⟩,⟨(R u29 Z1477 29),Z5356,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2335 45),(R Z5766 u103 103),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3211,Z6658,Z3211,Z3211⟩⟩,⟨⟨Z941,Z4547,(R (R Z7796 u64 64) u99 99),Z941⟩,⟨Z1737,Z5447,Z1737,Z1737⟩,⟨(R u49 Z2527 49),Z5998,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3496,Z6836,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3821,(R Z7059 u99 99),(R u65 Z116 65)⟩,⟨(R (R Z1147 u88 88) u94 94),Z5203,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1970,Z5567,Z1970,Z1970⟩,⟨Z2805,Z6224,Z2805,Z2805⟩⟩,⟨⟨Z406,Z4266,Z7312,Z406⟩,⟨Z1369,(R Z5290 u103 103),Z1369,Z1369⟩,⟨(R u44 Z2199 44),Z5675,(R u44 Z2199 44),(R u44 Z2199 44)⟩,⟨(R u60 Z3005 60),Z6518,(R u60 Z3005 60),(R u60 Z3005 60)⟩⟩,⟨⟨(R (R u14 (R Z695 u13 13) 14) u16 16),Z4418,(R Z7629 u64 64),(R (R u14 (R Z695 u13 13) 14) u16 16)⟩,⟨(R u29 Z1504 29),Z5376,(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u45 Z2386 45),Z5796,(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨(R u120 Z3299 120),Z6694,(R u120 Z3299 120),(R u120 Z3299 120)⟩⟩,⟨⟨Z985,Z4570,Z7846,Z985⟩,⟨Z1787,Z5468,Z1787,Z1787⟩,⟨Z2574,Z6036,Z2574,Z2574⟩,⟨Z3589,(R Z6862 u64 64),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3647,Z6948,(R u65 Z23 65)⟩,⟨(R u24 Z1006 24),(R Z4623 u103 103),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u44 Z1835 44),Z5502,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u60 Z2648 60),Z6092,(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3883,Z7125,(R u65 Z227 65)⟩,⟨(R u24 Z1202 24),(R Z5227 u103 103),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u8 Z2034 8),Z5602,(R u8 Z2034 8),(R u8 Z2034 8)⟩,⟨(R u120 Z2880 120),Z6360,(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨(R u76 Z501 76),Z4322,(R Z7397 u64 64),(R u76 Z501 76)⟩,⟨Z1411,Z5321,Z1411,Z1411⟩,⟨(R u60 (R u44 Z2259 44) 60),Z5718,(R u60 (R u44 Z2259 44) 60),(R u60 (R u44 Z2259 44) 60)⟩,⟨(R u60 Z3056 60),(R Z6568 u64 64),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4472,Z7725,(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1582 93),Z5407,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2482 u108 108),Z5842,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨Z3359,Z6735,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3719,Z6987,(R u1 Z41 1)⟩,⟨(R Z1038 u88 88),Z4667,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1894,Z5531,Z1894,Z1894⟩,⟨Z2731,(R Z6134 u99 99),Z2731,Z2731⟩⟩,⟨⟨(R Z296 u72 72),Z4211,Z7161,(R Z296 u72 72)⟩,⟨(R u93 Z1287 93),Z5249,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u109 Z2110 109),(R Z5626 u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u113 Z2939 113),(R Z6398 u64 64),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨(R u76 Z546 76),Z4349,Z7540,(R u76 Z546 76)⟩,⟨Z1444,Z5341,Z1444,Z1444⟩,⟨(R u109 Z2322 109),Z5742,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u109 (R u93 Z3151 93) 109),Z6606,(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩,⟨⟨Z923,(R Z4523 u103 103),(R Z7767 u64 64),Z923⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5433,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2515 113),Z5966,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3458,Z6803,Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z88,Z3767,Z7014,Z88⟩,⟨(R u24 Z1099 24),Z4731,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨Z1953,(R Z5551 u103 103),Z1953,Z1953⟩,⟨(R u120 Z2774 120),Z6182,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R (R Z351 u72 72) u103 103),Z4235,(R Z7239 u99 99),(R (R Z351 u72 72) u103 103)⟩,⟨Z1347,Z5270,Z1347,Z1347⟩,⟨Z2182,Z5656,Z2182,Z2182⟩,⟨Z2991,Z6444,Z2991,Z2991⟩⟩,⟨⟨(R u76 Z599 76),Z4386,(R Z7599 u99 99),(R u76 Z599 76)⟩,⟨(R u93 Z1491 93),Z5362,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5772,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R Z3235 u64 64),Z6668,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z960,Z4552,Z7810,Z960⟩,⟨Z1753,Z5453,Z1753,Z1753⟩,⟨(R u49 Z2531 49),Z6010,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3505,Z6840,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,Z7084,(R u65 Z128 65)⟩,⟨(R u24 Z1155 24),Z5209,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1974,Z5575,Z1974,Z1974⟩,⟨(R u120 Z2815 120),Z6242,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4273,Z7326,(R u65 Z434 65)⟩,⟨Z1382,Z5296,Z1382,Z1382⟩,⟨Z2231,(R Z5682 u103 103),Z2231,Z2231⟩,⟨Z3018,Z6528,Z3018,Z3018⟩⟩,⟨⟨(R (R Z745 u13 13) u16 16),Z4431,Z7692,(R (R Z745 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1508 14) 29),(R Z5382 u103 103),(R u29 (R u14 Z1508 14) 29),(R u29 (R u14 Z1508 14) 29)⟩,⟨(R u45 Z2396 45),Z5802,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R u120 Z3310 120),Z6704,(R u120 Z3310 120),(R u120 Z3310 120)⟩⟩,⟨⟨(R u24 Z990 24),Z4586,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1819,Z5474,Z1819,Z1819⟩,⟨(R u49 Z2578 49),Z6050,(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3613,(R Z6883 u64 64),Z3613,Z3613⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3619,Z6891,(R u1 Z7 1)⟩,⟨(R u24 Z995 24),Z4595,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1824,(R Z5481 u103 103),Z1824,Z1824⟩,⟨(R u49 Z2589 49),Z6064,(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨(R Z165 u12 12),Z3868,Z7091,(R Z165 u12 12)⟩,⟨Z1186,(R Z5214 u103 103),Z1186,Z1186⟩,⟨Z1987,Z5587,Z1987,Z1987⟩,⟨Z2828,(R Z6260 u99 99),Z2828,Z2828⟩⟩,⟨⟨Z455,Z4288,Z7351,Z455⟩,⟨Z1395,Z5305,Z1395,Z1395⟩,⟨(R (R Z2240 u99 99) u108 108),Z5696,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3043,Z6540,Z3043,Z3043⟩⟩,⟨⟨(R u80 Z755 80),Z4444,(R Z7703 u99 99),(R u80 Z755 80)⟩,⟨(R u29 Z1555 29),Z5389,(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 Z2412 109),Z5816,(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3323,Z6720,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3672,(R Z6958 u64 64),(R u65 Z28 65)⟩,⟨Z1018,(R Z4632 u103 103),Z1018,Z1018⟩,⟨Z1857,Z5514,Z1857,Z1857⟩,⟨(R u120 Z2667 120),Z6102,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z247,Z4192,Z7131,Z247⟩,⟨(R u24 (R u8 Z1209 8) 24),Z5234,(R u24 (R u8 Z1209 8) 24),(R u24 (R u8 Z1209 8) 24)⟩,⟨(R u8 Z2045 8),(R Z5609 u103 103),(R u8 Z2045 8),(R u8 Z2045 8)⟩,⟨(R u120 (R Z2891 u88 88) 120),Z6370,(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z531,Z4331,Z7498,Z531⟩,⟨(R u60 Z1417 60),Z5328,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u45 Z2304 45),(R Z5725 u103 103),(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨(R u60 Z3067 60),(R Z6582 u99 99),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4492,(R Z7735 u99 99),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u93 Z1593 93),Z5419,(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u49 Z2502 49),Z5856,(R u49 Z2502 49),(R u49 Z2502 49)⟩,⟨Z3413,Z6742,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3735,Z6995,(R u65 Z62 65)⟩,⟨Z1065,Z4687,Z1065,Z1065⟩,⟨Z1924,Z5536,Z1924,Z1924⟩,⟨(R Z2756 u56 56),Z6148,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u8 Z308 8),Z4218,(R Z7172 u64 64),(R u8 Z308 8)⟩,⟨Z1307,Z5257,Z1307,Z1307⟩,⟨(R u109 Z2128 109),Z5636,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨Z2952,Z6412,Z2952,Z2952⟩⟩,⟨⟨Z554,Z4364,(R Z7545 u64 64),Z554⟩,⟨(R u76 Z1453 76),Z5347,(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨(R u109 Z2328 109),Z5754,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3183,Z6616,Z3183,Z3183⟩⟩,⟨⟨Z929,Z4528,(R (R Z7775 u64 64) u99 99),Z929⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5438,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2520 113),Z5980,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3465,Z6812,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3795,(R Z7030 u64 64),(R u1 Z99 1)⟩,⟨Z1127,Z5196,Z1127,Z1127⟩,⟨Z1961,Z5558,Z1961,Z1961⟩,⟨Z2779,(R Z6198 u99 99),Z2779,Z2779⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z4251,(R Z7259 u99 99),(R u24 (R u8 Z359 8) 24)⟩,⟨(R Z1355 u94 94),(R Z5277 u103 103),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2187,(R Z5664 u103 103),Z2187,Z2187⟩,⟨(R Z2996 u124 124),(R Z6500 u99 99),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R (R u76 Z615 76) u108 108),Z4396,Z7609,(R (R u76 Z615 76) u108 108)⟩,⟨(R u93 Z1496 93),Z5367,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u109 Z2361 109),Z5782,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3260,Z6680,Z3260,Z3260⟩⟩,⟨⟨Z970,(R Z4559 u103 103),(R Z7817 u64 64),Z970⟩,⟨Z1759,Z5458,Z1759,Z1759⟩,⟨(R u113 Z2552 113),Z6020,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3553,(R Z6850 u99 99),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,Z6896,(R u1 Z15 1)⟩,⟨Z999,Z4602,Z999,Z999⟩,⟨Z1828,Z5489,Z1828,Z1828⟩,⟨(R u113 Z2603 113),Z6072,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u76 Z182 76),Z3876,Z7101,(R u76 Z182 76)⟩,⟨Z1194,Z5220,Z1194,Z1194⟩,⟨Z1998,Z5592,Z1998,Z1998⟩,⟨(R u120 Z2868 120),Z6284,(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨(R u14 Z478 14),Z4296,(R Z7367 u99 99),(R u14 Z478 14)⟩,⟨Z1403,Z5314,Z1403,Z1403⟩,⟨(R u60 (R u44 Z2245 44) 60),(R Z5709 u103 103),(R u60 (R u44 Z2245 44) 60),(R u60 (R u44 Z2245 44) 60)⟩,⟨(R Z3047 u124 124),Z6552,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z776,Z4452,Z7708,Z776⟩,⟨(R u29 Z1565 29),(R Z5396 u103 103),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨Z2435,(R Z5823 u103 103),Z2435,Z2435⟩,⟨Z3337,Z6725,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3680,Z6965,(R u65 Z34 65)⟩,⟨Z1025,(R Z4648 u103 103),Z1025,Z1025⟩,⟨(R (R Z1866 u99 99) u108 108),Z5520,(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨(R u49 Z2682 49),Z6116,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z263 8),Z4198,Z7146,(R u8 Z263 8)⟩,⟨(R u24 (R u8 Z1218 8) 24),Z5240,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨(R u120 Z2068 120),Z5615,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u49 Z2901 49),Z6382,(R u49 Z2901 49),(R u49 Z2901 49)⟩⟩,⟨⟨(R Z537 u12 12),Z4336,Z7516,(R Z537 u12 12)⟩,⟨Z1424,(R Z5332 u103 103),Z1424,Z1424⟩,⟨(R u109 Z2315 109),(R Z5731 u103 103),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z6590 u99 99),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z904,Z4508,Z7743,Z904⟩,⟨(R u24 Z1611 24),(R Z5423 u103 103),(R u24 Z1611 24),(R u24 Z1611 24)⟩,⟨(R u113 Z2508 113),Z5935,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3424,(R Z6747 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,(R Z7001 u99 99),(R u65 Z66 65)⟩,⟨(R u93 Z1082 93),Z4701,(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1937,Z5542,Z1937,Z1937⟩,⟨(R u120 Z2764 120),Z6160,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z320,(R Z4224 u103 103),Z7207,Z320⟩,⟨Z1327,Z5261,Z1327,Z1327⟩,⟨(R u44 Z2150 44),Z5642,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u60 Z2962 60),Z6426,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z558,Z4368,Z7559,Z558⟩,⟨(R u29 Z1472 29),Z5353,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2332 45),(R Z5761 u103 103),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3207 u94 94),(R Z6628 u64 64),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z933,Z4534,(R Z7789 u99 99),Z933⟩,⟨Z1733,Z5444,Z1733,Z1733⟩,⟨(R u49 Z2524 49),Z5992,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3491,(R Z6830 u99 99),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3813,(R Z7044 u99 99),(R u1 Z103 1)⟩,⟨(R (R Z1143 u88 88) u94 94),(R Z5200 u103 103),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1966,(R Z5564 u103 103),Z1966,Z1966⟩,⟨Z2801,Z6212,Z2801,Z2801⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z4256,(R Z7282 u64 64),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1360,(R Z5285 u103 103),Z1360,Z1360⟩,⟨(R u44 Z2193 44),(R Z5672 u103 103),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u60 Z3000 60),Z6512,(R u60 Z3000 60),(R u60 Z3000 60)⟩⟩,⟨⟨(R (R u14 (R Z692 u13 13) 14) u16 16),Z4403,Z7620,(R (R u14 (R Z692 u13 13) 14) u16 16)⟩,⟨(R u29 Z1501 29),Z5373,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2383 45),(R Z5791 u103 103),(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3293,(R Z6688 u64 64),Z3293,Z3293⟩⟩,⟨⟨Z981,Z4566,(R Z7841 u64 64),Z981⟩,⟨Z1763,Z5464,Z1763,Z1763⟩,⟨(R u113 Z2556 113),(R Z6028 u64 64),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3570,Z6858,Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3642,Z6907,(R u65 Z20 65)⟩,⟨Z1003,Z4616,Z1003,Z1003⟩,⟨(R u44 Z1832 44),Z5497,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R u113 Z2616 113),Z6084,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3880,(R Z7119 u99 99),(R u1 Z195 1)⟩,⟨(R Z1198 u88 88),Z5224,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2030,Z5599,Z2030,Z2030⟩,⟨(R u120 Z2874 120),Z6350,(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z495,Z4316,Z7386,Z495⟩,⟨Z1408,Z5318,Z1408,Z1408⟩,⟨(R u44 Z2253 44),Z5715,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3051,Z6564,Z3051,Z3051⟩⟩,⟨⟨(R u80 (R u76 Z822 76) 80),Z4467,Z7720,(R u80 (R u76 Z822 76) 80)⟩,⟨(R u29 Z1569 29),Z5402,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u80 Z2476 80),(R Z5831 u103 103),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨Z3352,Z6731,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3689,(R Z6983 u99 99),(R u1 Z38 1)⟩,⟨Z1035,Z4655,Z1035,Z1035⟩,⟨(R Z1870 u108 108),(R Z5524 u103 103),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u113 Z2713 113),Z6128,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z292,Z4206,Z7150,Z292⟩,⟨Z1278,Z5246,Z1278,Z1278⟩,⟨Z2083,Z5619,Z2083,Z2083⟩,⟨(R u113 Z2928 113),Z6390,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u76 Z543 76),Z4342,Z7523,(R u76 Z543 76)⟩,⟨Z1440,Z5338,Z1440,Z1440⟩,⟨(R u109 Z2319 109),Z5737,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u109 (R u93 Z3141 93) 109),(R (R Z6598 u64 64) u99 99),(R u109 (R u93 Z3141 93) 109),(R u109 (R u93 Z3141 93) 109)⟩⟩,⟨⟨Z920,Z4516,(R Z7758 u64 64),Z920⟩,⟨(R u80 Z1651 80),Z5429,(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨(R u113 Z2512 113),Z5960,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3454,Z6795,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3763,Z7010,(R u65 Z70 65)⟩,⟨Z1095,Z4706,Z1095,Z1095⟩,⟨Z1948,Z5546,Z1948,Z1948⟩,⟨(R u120 Z2771 120),Z6170,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),Z4231,(R Z7218 u99 99),(R (R Z348 u72 72) u103 103)⟩,⟨Z1335,Z5267,Z1335,Z1335⟩,⟨Z2161,Z5653,Z2161,Z2161⟩,⟨Z2982,Z6434,Z2982,Z2982⟩⟩,⟨⟨(R u76 Z594 76),Z4380,Z7585,(R u76 Z594 76)⟩,⟨(R u29 (R Z1483 u13 13) 29),Z5357,(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),(R Z5767 u103 103),(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R Z3232 u64 64),Z6660,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z945,Z4548,Z7805,Z945⟩,⟨Z1749,Z5448,Z1749,Z1749⟩,⟨(R u49 Z2528 49),Z6000,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3498,Z6837,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3823,Z7060,(R u65 Z117 65)⟩,⟨Z1148,Z5206,Z1148,Z1148⟩,⟨Z1971,Z5570,Z1971,Z1971⟩,⟨Z2807,Z6228,Z2807,Z2807⟩⟩,⟨⟨(R u1 Z408 1),Z4269,Z7314,(R u1 Z408 1)⟩,⟨Z1370,(R Z5291 u103 103),Z1370,Z1370⟩,⟨Z2203,Z5679,Z2203,Z2203⟩,⟨(R u60 Z3006 60),Z6520,(R u60 Z3006 60),(R u60 Z3006 60)⟩⟩,⟨⟨(R u14 (R Z696 u13 13) 14),Z4420,(R Z7688 u99 99),(R u14 (R Z696 u13 13) 14)⟩,⟨(R u29 Z1505 29),Z5377,(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u45 Z2393 45),Z5797,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R u120 Z3304 120),Z6696,(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z986,Z4572,(R Z7848 u64 64),Z986⟩,⟨Z1788,Z5471,Z1788,Z1788⟩,⟨Z2575,Z6038,Z2575,Z2575⟩,⟨Z3591,(R Z6873 u64 64),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3649,(R Z6950 u99 99),(R u65 Z24 65)⟩,⟨(R u24 Z1007 24),(R Z4624 u103 103),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨(R u44 Z1836 44),Z5508,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R Z2651 u56 56),Z6094,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R u65 Z232 65),Z3884,Z7126,(R u65 Z232 65)⟩,⟨(R u24 Z1203 24),Z5228,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨Z2035,Z5603,Z2035,Z2035⟩,⟨(R u120 Z2883 120),Z6362,(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z505,Z4326,Z7490,Z505⟩,⟨Z1412,Z5322,Z1412,Z1412⟩,⟨(R u44 (R Z2264 u12 12) 44),Z5719,(R u44 (R Z2264 u12 12) 44),(R u44 (R Z2264 u12 12) 44)⟩,⟨(R u60 (R u44 Z3060 44) 60),(R Z6570 u99 99),(R u60 (R u44 Z3060 44) 60),(R u60 (R u44 Z3060 44) 60)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4476,Z7730,(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1583 93),Z5410,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u49 Z2490 49),Z5845,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3392,Z6737,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,Z6990,(R u1 Z42 1)⟩,⟨(R Z1040 u88 88),Z4668,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u109 Z1905 109),Z5532,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2734,(R Z6136 u99 99),Z2734,Z2734⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z4212,(R Z7162 u64 64),(R (R Z297 u72 72) u78 78)⟩,⟨(R u93 Z1292 93),Z5251,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u109 Z2115 109),(R Z5627 u103 103),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2942,(R Z6400 u64 64),Z2942,Z2942⟩⟩,⟨⟨(R u76 Z547 76),Z4350,Z7541,(R u76 Z547 76)⟩,⟨(R u76 Z1445 76),Z5342,(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨(R u109 Z2323 109),Z5745,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3158,Z6608,Z3158,Z3158⟩⟩,⟨⟨Z924,(R Z4524 u103 103),(R Z7770 u99 99),Z924⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5434,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2516 113),Z5968,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3460,Z6804,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3769,(R Z7015 u64 64),(R u1 Z89 1)⟩,⟨(R u24 Z1107 24),Z4732,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z1954,Z5552,Z1954,Z1954⟩,⟨(R u120 Z2775 120),Z6190,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z352 u103 103),Z4236,Z7242,(R Z352 u103 103)⟩,⟨Z1348,Z5271,Z1348,Z1348⟩,⟨(R Z2183 u108 108),Z5657,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2992,(R Z6448 u64 64),Z2992,Z2992⟩⟩,⟨⟨(R u80 (R u76 Z602 76) 80),Z4387,(R Z7602 u99 99),(R u80 (R u76 Z602 76) 80)⟩,⟨(R u93 Z1492 93),Z5363,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2356 109),Z5773,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3237,(R Z6672 u64 64),Z3237,Z3237⟩⟩,⟨⟨Z962,Z4554,(R Z7811 u64 64),Z962⟩,⟨Z1754,Z5454,Z1754,Z1754⟩,⟨(R u49 Z2532 49),Z6012,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3506,Z6842,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3854,Z7085,(R Z139 u99 99)⟩,⟨(R u24 Z1157 24),Z5210,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1975,Z5576,Z1975,Z1975⟩,⟨(R u120 Z2817 120),Z6244,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4274,(R Z7344 u99 99),(R u65 Z440 65)⟩,⟨Z1383,Z5297,Z1383,Z1383⟩,⟨(R (R Z2236 u99 99) u108 108),(R Z5685 u103 103),(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3037,(R Z6532 u64 64),Z3037,Z3037⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4432,(R Z7696 u64 64),(R (R Z746 u13 13) u16 16)⟩,⟨(R u29 Z1509 29),Z5383,(R u29 Z1509 29),(R u29 Z1509 29)⟩,⟨(R u45 Z2397 45),Z5805,(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3313 u124 124),(R Z6708 u64 64),(R Z3313 u124 124),(R Z3313 u124 124)⟩⟩,⟨⟨Z991,Z4587,Z991,Z991⟩,⟨(R u44 Z1820 44),Z5475,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u49 Z2579 49),Z6052,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3614,Z6885,Z3614,Z3614⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R Z6892 u99 99),(R u1 Z9 1)⟩,⟨(R u24 Z996 24),Z4596,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1825,(R Z5482 u103 103),Z1825,Z1825⟩,⟨(R u49 Z2590 49),(R Z6066 u99 99),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u76 Z175 76),Z3873,Z7093,(R u76 Z175 76)⟩,⟨Z1187,Z5215,Z1187,Z1187⟩,⟨Z1989,Z5589,Z1989,Z1989⟩,⟨Z2831,Z6272,Z2831,Z2831⟩⟩,⟨⟨Z459,Z4293,(R Z7352 u64 64),Z459⟩,⟨Z1396,Z5306,Z1396,Z1396⟩,⟨(R Z2241 u99 99),Z5700,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3044,Z6546,Z3044,Z3044⟩⟩,⟨⟨(R u80 Z759 80),Z4447,(R (R Z7704 u64 64) u99 99),(R u80 Z759 80)⟩,⟨(R u29 Z1556 29),(R Z5391 u103 103),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2420 109),(R Z5818 u103 103),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3328,Z6721,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3675,Z6961,(R u65 Z29 65)⟩,⟨Z1019,(R Z4643 u103 103),Z1019,Z1019⟩,⟨Z1860,Z5515,Z1860,Z1860⟩,⟨Z2670,Z6106,Z2670,Z2670⟩⟩,⟨⟨(R u14 (R u8 Z249 8) 14),Z4194,(R Z7137 u99 99),(R u14 (R u8 Z249 8) 14)⟩,⟨(R u24 Z1212 24),Z5236,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R u8 Z2048 8),Z5610,(R u8 Z2048 8),(R u8 Z2048 8)⟩,⟨(R u120 (R Z2892 u88 88) 120),Z6372,(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨(R Z533 u12 12),Z4332,(R Z7500 u64 64),(R Z533 u12 12)⟩,⟨Z1418,Z5329,Z1418,Z1418⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z5726 u103 103),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨(R u60 (R u44 Z3068 44) 60),(R Z6584 u99 99),(R u60 (R u44 Z3068 44) 60),(R u60 (R u44 Z3068 44) 60)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4495,(R Z7738 u99 99),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u93 Z1594 93),Z5420,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u49 Z2505 49),Z5862,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3417,Z6744,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3738,Z6996,(R u65 Z63 65)⟩,⟨(R u93 Z1070 93),Z4688,(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1927,Z5537,Z1927,Z1927⟩,⟨(R Z2757 u56 56),Z6150,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u8 Z309 8),Z4219,(R Z7179 u99 99),(R u8 Z309 8)⟩,⟨Z1321,Z5258,Z1321,Z1321⟩,⟨Z2133,Z5637,Z2133,Z2133⟩,⟨(R u60 Z2957 60),(R Z6414 u99 99),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨Z555,Z4365,Z7554,Z555⟩,⟨(R u76 Z1456 76),Z5350,(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2329,Z5755,Z2329,Z2329⟩,⟨Z3195,Z6620,Z3195,Z3195⟩⟩,⟨⟨Z930,Z4530,(R Z7784 u99 99),Z930⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5441,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2521 113),Z5986,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3467,Z6815,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,(R Z7036 u64 64),(R u1 Z100 1)⟩,⟨Z1128,Z5197,Z1128,Z1128⟩,⟨Z1962,(R Z5559 u103 103),Z1962,Z1962⟩,⟨Z2780,(R Z6200 u99 99),Z2780,Z2780⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z4252,Z7269,(R u24 (R u8 Z363 8) 24)⟩,⟨(R Z1356 u94 94),Z5279,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2188 u108 108),Z5667,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z2997,Z6502,Z2997,Z2997⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4400,Z7610,(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1497 93),Z5368,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2363 109),Z5788,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3261,Z6682,Z3261,Z3261⟩⟩,⟨⟨Z971,(R Z4560 u103 103),Z7835,Z971⟩,⟨Z1760,Z5459,Z1760,Z1760⟩,⟨(R u113 Z2553 113),Z6022,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3559,(R Z6854 u99 99),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3637,Z6899,(R u1 Z16 1)⟩,⟨(R u24 Z1000 24),Z4603,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u44 Z1829 44),Z5492,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u113 Z2605 113),Z6078,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3877,Z7103,(R u76 Z187 76)⟩,⟨(R Z1195 u88 88),Z5221,(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1999,Z5593,Z1999,Z1999⟩,⟨(R u120 Z2869 120),Z6286,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z483 u12 12),Z4308,Z7375,(R Z483 u12 12)⟩,⟨Z1404,Z5315,Z1404,Z1404⟩,⟨(R u44 Z2247 44),Z5710,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R Z3048 u124 124),Z6554,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z809 76) 80),Z4462,Z7709,(R u80 (R u76 Z809 76) 80)⟩,⟨(R u29 Z1566 29),Z5397,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z5826 u103 103),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3339,Z6728,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3682,Z6966,Z35⟩,⟨Z1029,Z4650,Z1029,Z1029⟩,⟨(R Z1867 u99 99),Z5521,(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨(R u49 Z2688 49),Z6118,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u14 Z265 14),Z4200,Z7147,(R u14 Z265 14)⟩,⟨(R (R u24 Z1223 24) u56 56),Z5241,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u120 Z2070 120),Z5616,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u49 Z2908 49),Z6384,(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u76 Z539 76),(R Z4338 u103 103),Z7519,(R u76 Z539 76)⟩,⟨(R u60 Z1426 60),Z5333,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u109 Z2316 109),Z5732,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z6592 u99 99),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z905,Z4512,Z7745,Z905⟩,⟨(R (R Z1629 u16 16) u64 64),Z5424,(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R u113 Z2509 113),Z5954,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3427,Z6768,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3758,(R Z7003 u99 99),(R u65 Z67 65)⟩,⟨(R u93 Z1083 93),Z4702,(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1940,(R Z5543 u103 103),Z1940,Z1940⟩,⟨Z2768,Z6164,Z2768,Z2768⟩⟩,⟨⟨Z340,Z4226,Z7209,Z340⟩,⟨Z1328,Z5262,Z1328,Z1328⟩,⟨(R u44 Z2151 44),Z5645,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z2965,Z6428,Z2965,Z2965⟩⟩,⟨⟨Z564,Z4370,(R Z7579 u99 99),Z564⟩,⟨(R u29 Z1473 29),Z5354,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z5762 u103 103),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R Z3208 u94 94),Z6654,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z934,Z4535,(R Z7794 u99 99),Z934⟩,⟨Z1735,Z5445,Z1735,Z1735⟩,⟨(R u49 Z2525 49),(R Z5994 u99 99),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3493,Z6831,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3816,Z7047,(R u1 Z104 1)⟩,⟨(R (R Z1145 u88 88) u94 94),Z5201,(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1968,(R Z5565 u103 103),Z1968,Z1968⟩,⟨Z2803,Z6214,Z2803,Z2803⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z4258,Z7285,(R u24 (R u8 Z372 8) 24)⟩,⟨Z1364,(R Z5286 u103 103),Z1364,Z1364⟩,⟨(R u44 Z2197 44),Z5673,(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R u60 Z3002 60),Z6514,(R u60 Z3002 60),(R u60 Z3002 60)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4404,(R Z7622 u64 64),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 Z1502 29),(R Z5374 u103 103),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2384 45),(R Z5794 u103 103),(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3294,Z6690,Z3294,Z3294⟩⟩,⟨⟨Z983,Z4567,(R Z7842 u64 64),Z983⟩,⟨Z1770,(R Z5465 u103 103),Z1770,Z1770⟩,⟨(R u113 Z2557 113),Z6030,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3572,Z6860,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3644,Z6918,(R u65 Z21 65)⟩,⟨Z1004,Z4619,Z1004,Z1004⟩,⟨(R u44 Z1833 44),Z5498,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2626 u99 99),Z6086,(R Z2626 u99 99),(R Z2626 u99 99)⟩⟩,⟨⟨(R u65 Z221 65),Z3881,Z7120,(R u65 Z221 65)⟩,⟨(R Z1199 u88 88),Z5225,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2031,(R Z5600 u103 103),Z2031,Z2031⟩,⟨(R u120 Z2877 120),Z6352,(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨(R u76 Z499 76),Z4318,Z7390,(R u76 Z499 76)⟩,⟨Z1409,(R Z5319 u103 103),Z1409,Z1409⟩,⟨(R u60 (R u44 Z2254 44) 60),Z5716,(R u60 (R u44 Z2254 44) 60),(R u60 (R u44 Z2254 44) 60)⟩,⟨(R u60 Z3054 60),(R Z6566 u64 64),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨(R u80 (R (R Z827 u72 72) u78 78) 80),Z4470,Z7721,(R u80 (R (R Z827 u72 72) u78 78) 80)⟩,⟨(R u93 Z1580 93),Z5403,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u80 Z2477 80),(R Z5837 u103 103),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3355,Z6732,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,Z6984,(R u1 Z39 1)⟩,⟨(R Z1036 u88 88),Z4656,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1871,Z5526,Z1871,Z1871⟩,⟨(R u113 Z2719 113),Z6130,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4207,(R Z7151 u64 64),(R (R Z294 u72 72) u78 78)⟩,⟨(R u93 Z1281 93),Z5247,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2084 45),Z5620,(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨(R u113 Z2933 113),Z6392,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨(R u76 Z544 76),Z4343,(R Z7531 u99 99),(R u76 Z544 76)⟩,⟨Z1441,Z5339,Z1441,Z1441⟩,⟨(R u109 Z2320 109),Z5738,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 (R u93 Z3147 93) 109),(R (R Z6599 u64 64) u99 99),(R u109 (R u93 Z3147 93) 109),(R u109 (R u93 Z3147 93) 109)⟩⟩,⟨⟨Z921,Z4519,Z7761,Z921⟩,⟨(R (R Z1654 u88 88) u94 94),Z5430,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u113 Z2513 113),Z5962,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3455,Z6798,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3764,Z7011,(R u65 Z71 65)⟩,⟨(R u24 Z1096 24),Z4707,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1949,Z5549,Z1949,Z1949⟩,⟨(R u120 Z2772 120),Z6178,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4232,Z7221,(R (R Z349 u72 72) u103 103)⟩,⟨Z1341,Z5268,Z1341,Z1341⟩,⟨Z2170,Z5654,Z2170,Z2170⟩,⟨Z2989,Z6436,Z2989,Z2989⟩⟩,⟨⟨(R u80 (R u76 Z596 76) 80),Z4382,Z7586,(R u80 (R u76 Z596 76) 80)⟩,⟨(R u93 Z1489 93),Z5358,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2337 45),Z5768,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3233 u64 64),Z6664,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z957,Z4550,Z7806,Z957⟩,⟨Z1750,Z5449,Z1750,Z1750⟩,⟨(R u49 Z2529 49),Z6006,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3500,(R Z6838 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3824,Z7066,(R u65 Z125 65)⟩,⟨(R u24 Z1151 24),Z5207,(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1972,Z5571,Z1972,Z1972⟩,⟨(R Z2809 u56 56),(R Z6231 u64 64),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u1 Z415 1),Z4270,Z7321,(R u1 Z415 1)⟩,⟨Z1376,Z5292,Z1376,Z1376⟩,⟨Z2209,(R Z5680 u103 103),Z2209,Z2209⟩,⟨(R u60 Z3009 60),Z6524,(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z724,Z4426,Z7689,Z724⟩,⟨(R u29 (R u14 Z1506 14) 29),Z5380,(R u29 (R u14 Z1506 14) 29),(R u29 (R u14 Z1506 14) 29)⟩,⟨(R u45 Z2394 45),Z5800,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R u120 Z3305 120),(R Z6698 u64 64),(R u120 Z3305 120),(R u120 Z3305 120)⟩⟩,⟨⟨Z988,Z4583,(R Z7852 u64 64),Z988⟩,⟨Z1789,Z5472,Z1789,Z1789⟩,⟨(R u49 Z2576 49),Z6046,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3595,Z6876,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3651,Z6951,(R u65 Z25 65)⟩,⟨(R u24 Z1008 24),(R Z4627 u103 103),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1837,Z5510,Z1837,Z1837⟩,⟨(R u120 Z2660 120),Z6096,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u65 Z233 65),Z3885,(R Z7127 u64 64),(R u65 Z233 65)⟩,⟨(R u24 (R u8 Z1204 8) 24),Z5229,(R u24 (R u8 Z1204 8) 24),(R u24 (R u8 Z1204 8) 24)⟩,⟨(R u8 Z2037 8),Z5606,(R u8 Z2037 8),(R u8 Z2037 8)⟩,⟨(R u120 (R Z2888 u88 88) 120),Z6364,(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨(R Z510 u78 78),Z4328,(R Z7492 u99 99),(R Z510 u78 78)⟩,⟨Z1413,Z5325,Z1413,Z1413⟩,⟨(R u45 Z2297 45),Z5720,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u60 Z3061 60),(R Z6572 u99 99),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4480,(R Z7731 u64 64),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1590 93),Z5411,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u49 Z2491 49),Z5846,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3393,Z6738,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3726,(R Z6991 u64 64),(R u1 Z43 1)⟩,⟨(R Z1041 u88 88),Z4671,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u109 Z1906 109),Z5533,(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2742,Z6138,Z2742,Z2742⟩⟩,⟨⟨(R Z298 u78 78),Z4214,Z7165,(R Z298 u78 78)⟩,⟨(R u93 Z1293 93),Z5252,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u109 Z2116 109),(R Z5630 u103 103),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨Z2946,Z6406,Z2946,Z2946⟩⟩,⟨⟨(R u76 Z548 76),Z4351,Z7542,(R u76 Z548 76)⟩,⟨(R u76 Z1447 76),Z5343,(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨(R u109 Z2324 109),Z5746,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3180 u64 64),Z6610,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z925,Z4525,(R Z7771 u99 99),Z925⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5435 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2517 113),Z5974,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3462,(R Z6805 u64 64),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3774,Z7025,(R u1 Z90 1)⟩,⟨(R u24 Z1108 24),Z5193,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z1956,Z5553,Z1956,Z1956⟩,⟨(R u120 Z2776 120),Z6192,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u8 Z354 8),Z4247,Z7245,(R u8 Z354 8)⟩,⟨Z1349,Z5272,Z1349,Z1349⟩,⟨(R Z2184 u108 108),Z5658,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R Z2993 u124 124),Z6494,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u80 (R u76 Z603 76) 80),Z4388,Z7606,(R u80 (R u76 Z603 76) 80)⟩,⟨(R u93 Z1493 93),Z5364,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2357 109),Z5777,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3242,Z6674,Z3242,Z3242⟩⟩,⟨⟨Z967,Z4555,(R Z7814 u64 64),Z967⟩,⟨Z1755,Z5455,Z1755,Z1755⟩,⟨(R u113 Z2549 113),Z6014,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3522,Z6846,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z141,Z3860,(R Z7086 u99 99),Z141⟩,⟨(R u24 Z1158 24),Z5211,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1976,Z5579,Z1976,Z1976⟩,⟨(R u120 Z2818 120),Z6250,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u65 Z441 65),Z4276,Z7345,(R u65 Z441 65)⟩,⟨Z1388,Z5298,Z1388,Z1388⟩,⟨(R (R Z2237 u99 99) u108 108),Z5688,(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3038,(R Z6534 u99 99),Z3038,Z3038⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4435,(R Z7697 u99 99),(R (R Z747 u13 13) u16 16)⟩,⟨(R u29 (R u14 Z1510 14) 29),Z5384,(R u29 (R u14 Z1510 14) 29),(R u29 (R u14 Z1510 14) 29)⟩,⟨(R u45 Z2398 45),Z5806,(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3318,(R Z6712 u64 64),Z3318,Z3318⟩⟩,⟨⟨Z992,Z4588,Z992,Z992⟩,⟨Z1821,Z5476,Z1821,Z1821⟩,⟨(R u49 Z2586 49),Z6058,(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3615,Z6887,Z3615,Z3615⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41136 ok41136)
