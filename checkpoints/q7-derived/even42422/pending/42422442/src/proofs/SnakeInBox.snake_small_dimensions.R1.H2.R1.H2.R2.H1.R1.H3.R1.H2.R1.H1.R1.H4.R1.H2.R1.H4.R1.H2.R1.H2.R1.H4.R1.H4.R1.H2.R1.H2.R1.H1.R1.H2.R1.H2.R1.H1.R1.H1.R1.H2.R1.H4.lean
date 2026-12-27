import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s23959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408215) (lf 57349) (lf 57349)) (node (lf 8412526040113556504708) (lf 105564659515436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1548467) (lf 108861181181966) (lf 1548467) (lf 1548467)) (node (lf 140752589668572) (lf 135255500439656) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110510650499207) (lf 864780748853870616) (lf 110510650499207) (lf 110510650499207)) (node (lf 11745468587) (lf 138550679928886) (lf 11745468587) (lf 11745468587)) (node (lf 125908377247941) (lf 1153012775078117412) (lf 125908377247941) (lf 125908377247941)) (lf 128108474212521)) (node (node (lf 1140973577) (lf 14362001475) (lf 1140973577) (lf 1140973577)) (node (lf 26941189365777) (lf 6493992579054663139336) (lf 26941189365777) (lf 26941189365777)) (node (lf 100344827939109294114897932) (lf 8707755006783841157158) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 16577880279)) (node (node (lf 118209782145171) (lf 123154966773776) (lf 118209782145171) (lf 118209782145171)) (node (lf 65424767508519) (lf 6051198665889813790732) (lf 65424767508519) (lf 65424767508519)) (node (lf 1098999269653364884) (lf 8781587028970692018232) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3195173))) (node (node (node (lf 1597587) (lf 3195235) (lf 1597587) (lf 1597587)) (node (lf 8486322021408760414342) (lf 7527136368864564609070) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12685058221) (lf 82473304375316) (lf 12685058221) (lf 12685058221)) (lf 1925315)) (node (node (lf 7379454317793297612932) (lf 1008900880973979692) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 90673421238059478307651620) (lf 117660629778496) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1035937878814244998) (lf 1153022670682914852) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 1941613)) (node (node (lf 79724190736521) (lf 7822104113566684741648) (lf 79724190736521) (lf 79724190736521)) (node (lf 97318524493969) (lf 7674638242969750470664) (lf 97318524493969) (lf 97318524493969)) (node (lf 44535523106831) (lf 9003074048749571244070) (lf 44535523106831) (lf 44535523106831)) (lf 14020088513050675347548)) (node (node (lf 84122774184073) (lf 8265006119719660945432) (lf 84122774184073) (lf 84122774184073)) (node (lf 135802505322663) (lf 1153018271025725452) (lf 135802505322663) (lf 135802505322663)) (node (lf 1108007568553951382) (lf 9002902928456405270596) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211569))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 31338833158153) (lf 9298167915131978907694) (lf 31338833158153) (lf 31338833158153)) (node (lf 1564855) (lf 90170020102166) (lf 1564855) (lf 1564855)) (lf 15638241477)) (node (node (lf 95117487743115) (lf 1135014320561684532) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709976289488486564) (lf 123158993305676) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 128107132035271) (lf 134151425392676) (lf 128107132035271) (lf 128107132035271)) (lf 1648378493358686254)) (node (node (lf 12013707411) (lf 8264916043329066860560) (lf 12013707411) (lf 12013707411)) (node (lf 12282388627) (lf 7674737322161552801800) (lf 12282388627) (lf 12282388627)) (node (lf 12396644407632502259728) (lf 1153030368069730352) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 140753999085790)) (node (node (lf 120958896734348) (lf 94569274638376) (lf 120958896734348) (lf 120958896734348)) (node (lf 3825655849) (lf 7231799294908138962958) (lf 3825655849) (lf 3825655849)) (node (lf 1728715) (lf 1153055658179723332) (lf 1728715) (lf 1728715)) (lf 3473723))) (node (node (node (lf 11208302727) (lf 878285499884830736) (lf 11208302727) (lf 11208302727)) (node (lf 128104984289445) (lf 116560312827956) (lf 128104984289445) (lf 128104984289445)) (node (lf 565315) (lf 107762206408726) (lf 565315) (lf 565315)) (lf 6912794663)) (node (node (lf 5301723143) (lf 112155421147203) (lf 5301723143) (lf 5301723143)) (node (lf 131403519221931) (lf 891820486613844036) (lf 131403519221931) (lf 131403519221931)) (node (lf 13758980235) (lf 8707655927592038826022) (lf 13758980235) (lf 13758980235)) (lf 8389566517)) (node (node (lf 117108257235077) (lf 7379562399781945344016) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973740181) (lf 135249057988616) (lf 101716973740181) (lf 101716973740181)) (node (lf 16309215443) (lf 9003074054247129382960) (lf 16309215443) (lf 16309215443)) (lf 3449251)) (node (node (lf 1400995) (lf 11274928168) (lf 1400995) (lf 1400995)) (node (lf 106115288703129) (lf 9002758783581515202574) (lf 106115288703129) (lf 106115288703129)) (node (lf 1810637) (lf 1153055658313941062) (lf 1810637) (lf 1810637)) (lf 3342663)))) (node (node (node (node (lf 1138821) (lf 3391835) (lf 1138821) (lf 1138821)) (node (lf 88859811120685952419553314) (lf 112161729380396) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1466539) (lf 8707800029585975410702) (lf 1466539) (lf 1466539)) (node (lf 876645) (lf 17181802604) (lf 876645) (lf 876645))) (node (node (lf 84122371432581) (lf 954870333587488792) (lf 84122371432581) (lf 84122371432581)) (node (lf 15771984011) (lf 918839882334961728) (lf 15771984011) (lf 15771984011)) (node (lf 8412670170696942895236) (lf 8560081973902582349860) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 1049465172316979368)) (node (node (lf 5435957263) (lf 15033983072) (lf 5435957263) (lf 5435957263)) (node (lf 35737416605737) (lf 8707601867903835865096) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724033677) (lf 8781587019075087368230) (lf 114912724033677) (lf 114912724033677)) (lf 16577650871)) (node (node (lf 963870386017198226) (lf 7084324427007554584600) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 93696104730989123407855654) (lf 7305649320498383061004) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 65426780905495) (lf 127555697705016) (lf 65426780905495) (lf 65426780905495)) (lf 3211559))) (node (node (node (lf 1409392645) (lf 3228009) (lf 1409392645) (lf 1409392645)) (node (lf 31338833174565) (lf 9298023799943902789678) (lf 31338833174565) (lf 31338833174565)) (node (lf 16980091053) (lf 90169885884436) (lf 16980091053) (lf 16980091053)) (lf 8929278100447367282850)) (node (node (lf 9597722763) (lf 1135001672419401772) (lf 9597722763) (lf 9597722763)) (node (lf 90673421238059478307602444) (lf 138551351017536) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535120453701) (lf 8707745998485074772004) (lf 44535120453701) (lf 44535120453701)) (lf 139104127639725)) (node (node (lf 114910844559503) (lf 6346436645261274316816) (lf 114910844559503) (lf 114910844559503)) (node (lf 106114751766673) (lf 1153018270757289992) (lf 106114751766673) (lf 106114751766673)) (node (lf 1712209) (lf 101166881374256) (lf 1712209) (lf 1712209)) (lf 114852565098911132447113276)) (node (node (lf 828746454143238280) (lf 109961363914776) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 108861046964236) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 761939) (lf 9002947964452679057476) (lf 761939) (lf 761939)) (lf 3424565))) (node (node (node (lf 1105927) (lf 3219847) (lf 1105927) (lf 1105927)) (node (lf 57727649128457) (lf 100067638165556) (lf 57727649128457) (lf 57727649128457)) (node (lf 11806208975238779568176) (lf 9076536757075279380502) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 15906676901)) (node (node (lf 95117487743109) (lf 1135007169977540662) (lf 95117487743109) (lf 95117487743109)) (node (lf 1433647) (lf 15033172046) (lf 1433647) (lf 1433647)) (node (lf 114912455598217) (lf 8781695104366632828964) (lf 114912455598217) (lf 114912455598217)) (lf 7986913395)) (node (node (lf 945853788350218387) (lf 7527055287578597376016) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 31339638579237) (lf 1153030365385375752) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085524113) (lf 9002947953457562779696) (lf 123709085524113) (lf 123709085524113)) (lf 135255903944894)) (node (node (lf 532505) (lf 7822230227550390878248) (lf 532505) (lf 532505)) (node (lf 3825639465) (lf 6493992582353198022670) (lf 3825639465) (lf 3825639465)) (node (lf 6510321741) (lf 9002947965552190685254) (lf 6510321741) (lf 6510321741)) (lf 3408193))) (node (node (node (lf 13355835527) (lf 864780748316999696) (lf 13355835527) (lf 13355835527)) (node (lf 101716705222793) (lf 138550545711156) (lf 101716705222793) (lf 101716705222793)) (node (lf 1614019) (lf 129752439291926) (lf 1614019) (lf 1614019)) (lf 15638257831)) (node (node (lf 96216999387271) (lf 13690830915) (lf 96216999387271) (lf 96216999387271)) (node (lf 131403519221903) (lf 76974940848136) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535388921925) (lf 7674674288259443916838) (lf 44535388921925) (lf 44535388921925)) (lf 139104664576213)) (node (node (lf 14295670933) (lf 8265006115321614434320) (lf 14295670933) (lf 14295670933)) (node (lf 101716973625493) (lf 1153049057083326472) (lf 101716973625493) (lf 101716973625493)) (node (lf 1744981) (lf 1153056756349190192) (lf 1744981) (lf 1744981)) (lf 3293449)) (node (node (lf 88255274414894044227608610) (lf 117659019165736) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 864792845495992472) (lf 8707655914397899292686) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 794719) (lf 134154378182736) (lf 794719) (lf 794719)) (lf 3457357)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 100617059377319) (lf 9298113870836938735660) (lf 100617059377319) (lf 100617059377319)) (node (lf 8389140541) (lf 127552879132686) (lf 8389140541) (lf 8389140541)) (node (lf 1990885) (lf 1153055660595642472) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111941) (lf 13087473688) (lf 110512261111941) (lf 110512261111941)) (node (lf 59926672416811) (lf 112163071557696) (lf 59926672416811) (lf 59926672416811)) (node (lf 56630151028807) (lf 1153018272636338212) (lf 56630151028807) (lf 56630151028807)) (lf 7449976939)) (node (node (lf 44531361882121) (lf 6198790635077291409424) (lf 44531361882121) (lf 44531361882121)) (node (lf 91880723694654925561987088) (lf 6789149491433807593480) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 130305886822541) (lf 127554489745446) (lf 130305886822541) (lf 130305886822541)) (lf 7986815033)) (node (node (lf 1253401) (lf 6715425574329711493144) (lf 1253401) (lf 1253401)) (node (lf 101717107957927) (lf 1153011673955860492) (lf 101717107957927) (lf 101717107957927)) (node (lf 12618104422856248573974) (lf 17181376568) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3326247))) (node (node (node (lf 4630683653) (lf 3162479) (lf 4630683653) (lf 4630683653)) (node (lf 26940786663433) (lf 1008901980485697582) (lf 26940786663433) (lf 26940786663433)) (node (lf 532543) (lf 7305793440084505690132) (lf 532543) (lf 532543)) (lf 7047258149)) (node (node (lf 13624270987) (lf 864790088998453300) (lf 13624270987) (lf 13624270987)) (node (lf 130303739125901) (lf 116561655005256) (lf 130303739125901) (lf 130303739125901)) (node (lf 44535120453641) (lf 8707755005684329529380) (lf 44535120453641) (lf 44535120453641)) (lf 1135037413930598604)) (node (node (lf 114910844559497) (lf 7822176171160722800656) (lf 114910844559497) (lf 114910844559497)) (node (lf 864788446912544912) (lf 8707691939896383438856) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 53331750412361) (lf 107763951239216) (lf 53331750412361) (lf 53331750412361)) (lf 1153060609204125884)) (node (node (lf 101165338640520) (lf 9298077831044803428376) (lf 101165338640520) (lf 101165338640520)) (node (lf 1515577) (lf 114358605185036) (lf 1515577) (lf 1515577)) (node (lf 680011) (lf 129755526299716) (lf 680011) (lf 680011)) (lf 3359031))) (node (node (node (lf 4764803079) (lf 3441021) (lf 4764803079) (lf 4764803079)) (node (lf 92919941079177) (lf 8265006135112823734324) (lf 92919941079177) (lf 92919941079177)) (node (lf 141300197728441) (lf 9002758787979561713686) (lf 141300197728441) (lf 141300197728441)) (lf 9003074085041038983332)) (node (node (lf 13758472325) (lf 1008911876090257472) (lf 13758472325) (lf 13758472325)) (node (lf 61026049777679) (lf 9298167936022699835476) (lf 61026049777679) (lf 61026049777679)) (node (lf 936859236700815496) (lf 1153051257985663012) (lf 936859236700815496) (lf 936859236700815496)) (lf 16577880275)) (node (node (lf 99516071190675) (lf 7084360451406527102992) (lf 99516071190675) (lf 99516071190675)) (node (lf 64325255864357) (lf 8781587002582412951560) (lf 64325255864357) (lf 64325255864357)) (node (lf 123159329702032) (lf 129754184122416) (lf 123159329702032) (lf 123159329702032)) (lf 141304224555201)) (node (node (lf 794689) (lf 100066832859176) (lf 794689) (lf 794689)) (node (lf 3825541145) (lf 90169483231246) (lf 3825541145) (lf 3825541145)) (node (lf 8389369933) (lf 129755660517446) (lf 8389369933) (lf 8389369933)) (lf 3178821))) (node (node (node (lf 7305658333200028598407) (lf 954842291477438480) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 6789194545579406164104) (lf 9298023804341949300790) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1613893) (lf 6494001601647080685604) (lf 1613893) (lf 1613893)) (lf 16577781959)) (node (node (lf 95667176464522) (lf 1335374) (lf 95667176464522) (lf 95667176464522)) (node (lf 8781505959783715651750) (lf 78074452492296) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535388872717) (lf 1153022670817132582) (lf 44535388872717) (lf 44535388872717)) (lf 1135041812513849524)) (node (node (lf 5838675991) (lf 8265042144118633463824) (lf 5838675991) (lf 5838675991)) (node (lf 134702859460757) (lf 1153055654153191432) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262509879316) (lf 9002893914660080746552) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3195149)) (node (node (lf 99517413531813) (lf 7084333445201925619756) (lf 99517413531813) (lf 99517413531813)) (node (lf 499755) (lf 7674674275065304383502) (lf 499755) (lf 499755)) (node (lf 15101321431) (lf 8781713142954398154832) (lf 15101321431) (lf 15101321431)) (lf 3244369)))) (node (node (node (node (lf 1204363) (lf 3473761) (lf 1204363) (lf 1204363)) (node (lf 100617059360903) (lf 138550008840236) (lf 100617059360903) (lf 100617059360903)) (node (lf 12953559221) (lf 135249460641806) (lf 12953559221) (lf 12953559221)) (lf 1990887)) (node (node (lf 110512261243017) (lf 819749694678155308) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416805) (lf 1135012667535769664) (lf 59926672416805) (lf 59926672416805)) (node (lf 118210990497927) (lf 8560118002699601379364) (lf 118210990497927) (lf 118210990497927)) (lf 15906726059)) (node (node (lf 3288473609) (lf 7084234350616960499728) (lf 3288473609) (lf 3288473609)) (node (lf 97318524526761) (lf 8707610875103090622472) (lf 97318524526761) (lf 97318524526761)) (node (lf 8707854109071898132620) (lf 17181229094) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1024123)) (node (node (lf 31337759301641) (lf 100065759117336) (lf 31337759301641) (lf 31337759301641)) (node (lf 101717107859607) (lf 6789194529629104635916) (lf 101717107859607) (lf 101717107859607)) (node (lf 135804653068487) (lf 1153055657374416952) (lf 135804653068487) (lf 135804653068487)) (lf 3457325))) (node (node (node (lf 11074084997) (lf 3252619) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 116559910174766) (lf 57727112241161) (lf 57727112241161)) (node (lf 12953575607) (lf 6125057705276382412822) (lf 12953575607) (lf 12953575607)) (lf 7852564517)) (node (node (lf 9887652990688889487364) (lf 12080930868) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 130304007577741) (lf 8265096220299510841420) (lf 130304007577741) (lf 130304007577741)) (node (lf 57729259970569) (lf 114360215797796) (lf 57729259970569) (lf 57729259970569)) (lf 1135037413527748780)) (node (node (lf 936845489248256136) (lf 6420241635954756255760) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 3691421747) (lf 107761266884616) (lf 3691421747) (lf 3691421747)) (node (lf 53331750395921) (lf 7674737344151785357360) (lf 53331750395921) (lf 53331750395921)) (lf 17249001695)) (node (node (lf 12617678988) (lf 123155503644696) (lf 12617678988) (lf 12617678988)) (node (lf 3825655861) (lf 129751768203276) (lf 3825655861) (lf 3825655861)) (node (lf 1810643) (lf 17181474884) (lf 1810643) (lf 1810643)) (lf 3506487))) (node (node (node (lf 2617434119) (lf 3383707) (lf 2617434119) (lf 2617434119)) (node (lf 101716168335497) (lf 109963242962996) (lf 101716168335497) (lf 101716168335497)) (node (lf 1153027620231151800) (lf 7674674279463350894614) (lf 1153027620231151800) (lf 1153027620231151800)) (lf 7449927751)) (node (node (lf 25839664226315) (lf 1135012670153392192) (lf 25839664226315) (lf 25839664226315)) (node (lf 91277957943850287122169870) (lf 138553498501216) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1044949476249731208) (lf 7231916401692590342182) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 8389566579)) (node (node (lf 10268876933) (lf 9297969740255699828752) (lf 10268876933) (lf 10268876933)) (node (lf 93091568025198314593337364) (lf 127552476479496) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933395) (lf 17181311024) (lf 5704933395) (lf 5704933395)) (lf 3195139)) (node (node (lf 303139) (lf 900812289685913640) (lf 303139) (lf 303139)) (node (lf 106115288719529) (lf 6789149494732342476814) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843421) (lf 17181491270) (lf 1843421) (lf 1843421)) (lf 3162439))) (node (node (node (lf 79791760605869320014209030) (lf 9664225296) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 8560118009301034123400) (lf 8265096208204882935862) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 46734412128261) (lf 91270471270436) (lf 46734412128261) (lf 46734412128261)) (lf 1908841)) (node (node (lf 9346855575561) (lf 1008922871206674499) (lf 9346855575561) (lf 9346855575561)) (node (lf 8781505959233624260750) (lf 81372987424776) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100344237589254090412032012) (lf 9002893904764476096550) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7986896951)) (node (node (lf 118207768879251) (lf 8265096187314162008080) (lf 118207768879251) (lf 118207768879251)) (node (lf 9002839869819446395028) (lf 78074720927756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510330671253) (lf 8707755016679445807160) (lf 121510330671253) (lf 121510330671253)) (lf 3244303)) (node (node (lf 6641602578041397330052) (lf 98967589650476) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 417835) (lf 8707745986390446866446) (lf 417835) (lf 417835)) (node (lf 1585320401457348688) (lf 1153055658985029712) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3473749))))) (node (node (node (node (node (lf 90119) (lf 3424599) (lf 90119) (lf 90119)) (node (lf 1368103) (lf 9298023798844391161900) (lf 1368103) (lf 1368103)) (node (lf 1548459) (lf 8707754993589701623822) (lf 1548459) (lf 1548459)) (node (lf 1153045214564942032) (lf 17181769832) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 92919001325703) (lf 864774695835664408) (lf 92919001325703) (lf 92919001325703)) (node (lf 11611234443) (lf 900825483825446976) (lf 11611234443) (lf 11611234443)) (node (lf 8412670172896167502018) (lf 6789194542823244169252) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 128108541542600)) (node (node (lf 26939175854089) (lf 15033172003) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737416622121) (lf 6789140484234552836104) (lf 35737416622121) (lf 35737416622121)) (node (lf 114912724082829) (lf 1153030367398641702) (lf 114912724082829) (lf 114912724082829)) (lf 16577880247)) (node (node (lf 118209782145159) (lf 9298167898639304491024) (lf 118209782145159) (lf 118209782145159)) (node (lf 65424633258023) (lf 82472767504396) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098995421161226388) (lf 9002947957855609290808) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3227941))) (node (node (node (lf 7158066364012550996100) (lf 3309923) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 864786791201767470) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1548469) (lf 6125057704176870785044) (lf 1548469) (lf 1548469)) (lf 1925283)) (node (node (lf 1138699) (lf 11544059948) (lf 1138699) (lf 1138699)) (node (lf 90673421184014633310388236) (lf 9298122889031309770816) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 8486466154191170060422) (lf 7305793448880598712356) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 68726792233005)) (node (node (lf 114908697059469) (lf 7895891089861657165840) (lf 114908697059469) (lf 114908697059469)) (node (lf 106114751783057) (lf 96766150443016) (lf 106114751783057) (lf 106114751783057)) (node (lf 61028331806735) (lf 1153051258119880742) (lf 61028331806735) (lf 61028331806735)) (lf 14020088513050675347516)) (node (node (lf 101715094462613) (lf 105563317338136) (lf 101715094462613) (lf 101715094462613)) (node (lf 135801968320663) (lf 107761535320076) (lf 135801968320663) (lf 135801968320663)) (node (lf 1108003719927611542) (lf 1153030369411907652) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3244337))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999397) (lf 138550143057966) (lf 57728185999397) (lf 57728185999397)) (node (lf 1564847) (lf 8560027923010472411158) (lf 1564847) (lf 1564847)) (lf 15638241445)) (node (node (lf 11610988683) (lf 918834384642531382) (lf 11610988683) (lf 11610988683)) (node (lf 8707655931444491223180) (lf 9298167931624653324364) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 114912455614601) (lf 135250937036836) (lf 114912455614601) (lf 114912455614601)) (lf 16040943791)) (node (node (lf 14161191059) (lf 94567664025616) (lf 14161191059) (lf 14161191059)) (node (lf 16308953267) (lf 108860778528776) (lf 16308953267) (lf 16308953267)) (node (lf 123709085556937) (lf 114361021104176) (lf 123709085556937) (lf 123709085556937)) (lf 140753999085758)) (node (node (lf 188431) (lf 7084333443002902364200) (lf 188431) (lf 188431)) (node (lf 3825655833) (lf 7674521152677973508110) (lf 3825655833) (lf 3825655833)) (node (lf 122060556353738) (lf 114362497499206) (lf 122060556353738) (lf 122060556353738)) (lf 3522875))) (node (node (node (lf 13355786375) (lf 774698305241579536) (lf 13355786375) (lf 13355786375)) (node (lf 101716168319113) (lf 117659824472116) (lf 101716168319113) (lf 101716168319113)) (node (lf 581699) (lf 108861718052886) (lf 581699) (lf 581699)) (lf 16040927463)) (node (node (lf 5301985295) (lf 954875276826345539) (lf 5301985295) (lf 5301985295)) (node (lf 105015240155303) (lf 5239505895649074839560) (lf 105015240155303) (lf 105015240155303)) (node (lf 15772246155) (lf 9002803832771928522790) (lf 15772246155) (lf 15772246155)) (lf 7852564533)) (node (node (lf 117110136316053) (lf 7527136352371890192400) (lf 117110136316053) (lf 117110136316053)) (node (lf 99517816152213) (lf 17180983304) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1153051258790969392) (lf 14430134419) (lf 14430134419)) (lf 3547567)) (node (node (lf 1466531) (lf 8265096200508301541416) (lf 1466531) (lf 1466531)) (node (lf 101716973658265) (lf 6789194530728616263694) (lf 101716973658265) (lf 101716973658265)) (node (lf 2072797) (lf 127557308317776) (lf 2072797) (lf 2072797)) (lf 3375437)))) (node (node (node (node (lf 1204357) (lf 3440987) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 11543363628) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 104466222563498) (lf 8781587005880947834894) (lf 104466222563498) (lf 104466222563498)) (node (lf 106994141370981130044981282) (lf 135256305746036) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92918464454789) (lf 1008895936929988632) (lf 92918464454789) (lf 92918464454789)) (node (lf 8633859947400709554314) (lf 7822338327135587500096) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8412670172895966150788) (lf 8781442902787499622436) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 128108541313192)) (node (node (lf 44533509398543) (lf 1135030259721961539) (lf 44533509398543) (lf 44533509398543)) (node (lf 26941055115281) (lf 9002749773083725561864) (lf 26941055115281) (lf 26941055115281)) (node (lf 130306960662733) (lf 9002947947960004640806) (lf 130306960662733) (lf 130306960662733)) (lf 1112522164304265398)) (node (node (lf 7896026202252887867526) (lf 94568200896536) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 90169349013516) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104422856248672326) (lf 129754720993336) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3227943))) (node (node (node (lf 2483134469) (lf 3457387) (lf 2483134469) (lf 2483134469)) (node (lf 22542605918217) (lf 109962840309806) (lf 22542605918217) (lf 22542605918217)) (node (lf 2072765) (lf 8560027921910960783380) (lf 2072765) (lf 2072765)) (lf 1876069)) (node (node (lf 11476770955) (lf 11678277678) (lf 11476770955) (lf 11476770955)) (node (lf 97318390292645) (lf 112163608428616) (lf 97318390292645) (lf 97318390292645)) (node (lf 57729259987013) (lf 1153029267752779812) (lf 57729259987013) (lf 57729259987013)) (lf 139104127590605)) (node (node (lf 97316510998665) (lf 6420223621556246741008) (lf 97316510998665) (lf 97316510998665)) (node (lf 106114751733905) (lf 7674674271766769500168) (lf 106114751733905) (lf 106114751733905)) (node (lf 44535523156041) (lf 8560118009296671146032) (lf 44535523156041) (lf 44535523156041)) (lf 141304224719085)) (node (node (lf 84122707067016) (lf 918817892102406168) (lf 84122707067016) (lf 84122707067016)) (node (lf 9076626847213796245654) (lf 8707754992490189996044) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 761931) (lf 9076734940747651481668) (lf 761931) (lf 761931)) (lf 3473717))) (node (node (node (lf 1006706695) (lf 3375485) (lf 1006706695) (lf 1006706695)) (node (lf 57728185999369) (lf 7527136372163099492404) (lf 57728185999369) (lf 57728185999369)) (node (lf 141300197744825) (lf 1153011674626949142) (lf 141300197744825) (lf 141300197744825)) (lf 16443547845)) (node (node (lf 11611021453) (lf 918839882200670272) (lf 11611021453) (lf 11611021453)) (node (lf 26941189316623) (lf 1135030259721961550) (lf 26941189316623) (lf 26941189316623)) (node (lf 128106595131529) (lf 9003056033251550101540) (lf 128106595131529) (lf 128106595131529)) (lf 16577896691)) (node (node (lf 1220629) (lf 8264925050528321617936) (lf 1220629) (lf 1220629)) (node (lf 29140480991253) (lf 114358336749576) (lf 29140480991253) (lf 29140480991253)) (node (lf 123159329734856) (lf 9076734929752535203888) (lf 123159329734856) (lf 123159329734856)) (lf 17249050849)) (node (node (lf 794649) (lf 8264952085320225423400) (lf 794649) (lf 794649)) (node (lf 3825639449) (lf 6789140487533087719438) (lf 3825639449) (lf 3825639449)) (node (lf 8389402717) (lf 9076734941847163109446) (lf 8389402717) (lf 8389402717)) (lf 3440961))) (node (node (node (lf 11208417415) (lf 864770297789153296) (lf 11208417415) (lf 11208417415)) (node (lf 128105521225897) (lf 7527136373262611120182) (lf 128105521225897) (lf 128105521225897)) (node (lf 1630403) (lf 134150485868566) (lf 1630403) (lf 1630403)) (lf 16577847527)) (node (node (lf 783705509597364358) (lf 13691805772) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 131403384971431) (lf 8707493781512778776584) (lf 131403384971431) (lf 131403384971431)) (node (lf 44535388921869) (lf 101166210285606) (lf 44535388921869) (lf 44535388921869)) (lf 139104664461525)) (node (node (lf 7822230218758660702340) (lf 105562780467216) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 134702591025317) (lf 9003074032256896827400) (lf 134702591025317) (lf 134702591025317)) (node (lf 64327135043605) (lf 7305793459875714990136) (lf 64327135043605) (lf 64327135043605)) (lf 3326217)) (node (node (lf 88255274378863047984037892) (lf 123156577386536) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 833265998702641304) (lf 9002803819577788989454) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6376054863) (lf 135253889826896) (lf 6376054863) (lf 6376054863)) (lf 3490125)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 96218610196615) (lf 117659287601196) (lf 96218610196615) (lf 96218610196615)) (node (lf 4094074925) (lf 129751902421006) (lf 4094074925) (lf 4094074925)) (node (lf 1876163) (lf 1153052362329145452) (lf 1876163) (lf 1876163))) (node (node (lf 92919001391241) (lf 1135014318682636312) (lf 92919001391241) (lf 92919001391241)) (node (lf 24741897609229) (lf 9298077853035035983936) (lf 24741897609229) (lf 24741897609229)) (node (lf 98531217785703672605851654) (lf 7231952429390097743908) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 109412288176133265261412394)) (node (node (lf 3288473613) (lf 6346364587667236257808) (lf 3288473613) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 7674593206973476683784) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8707854109071898132676) (lf 129753513033766) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 7852597305)) (node (node (lf 1677910037) (lf 7084360455804573614104) (lf 1677910037) (lf 1677910037)) (node (lf 135802102669491) (lf 7674593209172499939340) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116164807) (lf 8707908139066776682552) (lf 135804116164807) (lf 135804116164807)) (lf 3375405))) (node (node (node (lf 4630814725) (lf 3244399) (lf 4630814725) (lf 4630814725)) (node (lf 57727649128487) (lf 11677581358) (lf 57727649128487) (lf 57727649128487)) (node (lf 4228309039) (lf 108861583835156) (lf 4228309039) (lf 4228309039)) (lf 7315693637)) (node (node (lf 909820592747806859) (lf 954862087988478004) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 103915728511141) (lf 123158724870216) (lf 103915728511141) (lf 103915728511141)) (node (lf 57729259986953) (lf 8781541981979301953572) (lf 57729259986953) (lf 57729259986953)) (lf 1135037413930598572)) (node (node (lf 792713258540826760) (lf 8264898028930557345808) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 864788446912512144) (lf 9002839845076273135624) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 53331750412305) (lf 8707746005082144538672) (lf 53331750412305) (lf 53331750412305)) (lf 1153060608667254972)) (node (node (lf 101165338624136) (lf 10201186328) (lf 101165338624136) (lf 101165338624136)) (node (lf 35737953558581) (lf 8707800028486463782924) (lf 35737953558581) (lf 35737953558581)) (node (lf 1007699) (lf 130855037943876) (lf 1007699) (lf 1007699)) (lf 3408183))) (node (node (node (lf 1543626759) (lf 3473789) (lf 1543626759) (lf 1543626759)) (node (lf 101716705222823) (lf 105565196386356) (lf 101716705222823) (lf 101716705222823)) (node (lf 141300197728433) (lf 7231916392896497319958) (lf 141300197728433) (lf 141300197728433)) (lf 1892455)) (node (node (lf 13758734477) (lf 12886237248) (lf 13758734477) (lf 13758734477)) (node (lf 91276186993368266130636814) (lf 138552693194836) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8560226109437932765320) (lf 1153052357497307172) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 16577880243)) (node (node (lf 117108257235091) (lf 7822230214356251344912) (lf 117108257235091) (lf 117108257235091)) (node (lf 64324987297813) (lf 9002947931467330224136) (lf 64324987297813) (lf 64324987297813)) (node (lf 1008921229187940496) (lf 130853695766576) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 141304157438144)) (node (node (lf 4362280977) (lf 7527136365566029725736) (lf 4362280977) (lf 4362280977)) (node (lf 106115288719541) (lf 8781388847497343172622) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101305045) (lf 130855172161606) (lf 15101305045) (lf 15101305045)) (lf 3195205))) (node (node (node (lf 40133315338245) (lf 1008895936393117712) (lf 40133315338245) (lf 40133315338245)) (node (lf 8560118009301034123428) (lf 109963377180726) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 46734412161093) (lf 6789149506826970382372) (lf 46734412161093) (lf 46734412161093)) (lf 16577781927)) (node (node (lf 95667176464518) (lf 639043) (lf 95667176464518) (lf 95667176464518)) (node (lf 8781442908838841073806) (lf 8707502788712033533960) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 59928820162573) (lf 7674728331454972461094) (lf 59928820162573) (lf 59928820162573)) (lf 1103514964915290292)) (node (node (lf 3691175955) (lf 109960827043856) (lf 3691175955) (lf 3691175955)) (node (lf 6936804533563976614036) (lf 6051171644292049518604) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 102762974726246480931749908) (lf 1153029269094957112) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3244301)) (node (node (lf 95119098552453) (lf 8264925065921484406828) (lf 95119098552453) (lf 95119098552453)) (node (lf 1007677) (lf 101164599672846) (lf 1007677) (lf 1007677)) (node (lf 1843423) (lf 9003074071839315427408) (lf 1843423) (lf 1843423)) (lf 3375445)))) (node (node (node (node (lf 1335435) (lf 3490145) (lf 1335435) (lf 1335435)) (node (lf 6715398561535624495238) (lf 8264952088618760306734) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 12953559213) (lf 17181032462) (lf 12953559213) (lf 12953559213)) (lf 1892547)) (node (node (lf 6198790635083801870468) (lf 864785697394393132) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 59926672416781) (lf 8265096213702441074752) (lf 59926672416781) (lf 59926672416781)) (node (lf 127008023044231) (lf 8707691955289546227748) (lf 127008023044231) (lf 127008023044231)) (lf 16040943819)) (node (node (lf 5435957257) (lf 7379382255796850196496) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 9002758780282980319240) (lf 106114751783085) (lf 106114751783085)) (node (lf 8707854107422429315212) (lf 8707908129171172032550) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1007731)) (node (node (lf 1677893641) (lf 7379562404179991855128) (lf 1677893641) (lf 1677893641)) (node (lf 135802102669479) (lf 7674638245168773726220) (lf 135802102669479) (lf 135802102669479)) (node (lf 135804116066455) (lf 7674737355146901635140) (lf 135804116066455) (lf 135804116066455)) (lf 3359023))) (node (node (node (lf 13221568645) (lf 3277175) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061861) (lf 9298113871936450363438) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575599) (lf 6493992586751244533782) (lf 12953575599) (lf 12953575599)) (lf 6778560549)) (node (node (lf 9887797105876965343236) (lf 12080144436) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130304812884133) (lf 116561923440716) (lf 130304812884133) (lf 130304812884133)) (node (lf 57729796874249) (lf 127554355527716) (lf 57729796874249) (lf 57729796874249)) (lf 1957999)) (node (node (lf 936845489248239752) (lf 6641602564839673528336) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282405043) (lf 8707745983091911983112) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 108863462883376) (lf 53331750363153) (lf 53331750363153)) (lf 17249001663)) (node (node (lf 14765162636) (lf 138548666662936) (lf 14765162636) (lf 14765162636)) (node (lf 35737953558553) (lf 134149814779916) (lf 35737953558553) (lf 35737953558553)) (node (lf 1810635) (lf 9003056050843736145988) (lf 1810635) (lf 1810635)) (lf 3522871))) (node (node (node (lf 4765048839) (lf 684626310546522128) (lf 4765048839) (lf 4765048839)) (node (lf 128105521160359) (lf 112162266251316) (lf 128105521160359) (lf 128105521160359)) (node (lf 1153027620231151792) (lf 101165136543766) (lf 1153027620231151792) (lf 1153027620231151792)) (lf 7449927719)) (node (node (lf 3154255887) (lf 1135012667535679552) (lf 3154255887) (lf 3154255887)) (node (lf 91277957943850287122137102) (lf 882783600545136654) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1663051) (lf 7674638259462424887334) (lf 1663051) (lf 1663051)) (lf 7852679253)) (node (node (lf 12147957909) (lf 7084369458605781860368) (lf 12147957909) (lf 12147957909)) (node (lf 93091568025196665124454420) (lf 129751499767816) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430150867) (lf 8707908134668730171440) (lf 14430150867) (lf 14430150867)) (lf 3219847)) (node (node (lf 319523) (lf 109962437656616) (lf 319523) (lf 319523)) (node (lf 106115288719513) (lf 7231871352502177021966) (lf 106115288719513) (lf 106115288719513)) (node (lf 14832804045) (lf 9003056051943247773766) (lf 14832804045) (lf 14832804045)) (lf 3211591))) (node (node (node (lf 79791760605869320014209028) (lf 13087408144) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 8560118009301034107016) (lf 116560447045686) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 97926090784102505085681668) (lf 8560036937906308562980) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 7047028777)) (node (node (lf 1140973581) (lf 14227767363) (lf 1140973581) (lf 1140973581)) (node (lf 1450033) (lf 82472499068936) (lf 1450033) (lf 1450033)) (node (lf 100344827885064449117683724) (lf 1153029267886997542) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7986798647)) (node (node (lf 100615582834823) (lf 116557896908816) (lf 100615582834823) (lf 100615582834823)) (node (lf 9002857885867424645268) (lf 8707502790911056789516) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 134704470204565) (lf 1153030368606601272) (lf 134704470204565) (lf 134704470204565)) (lf 3359007)) (node (node (lf 8412526040113757855906) (lf 9297969755648862617644) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1007667) (lf 9002893891570336563214) (lf 1007667) (lf 1007667)) (node (lf 141302345490641) (lf 129757942218856) (lf 141302345490641) (lf 141302345490641)) (lf 3490133))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490135) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 109962706092076) (lf 30239724216359) (lf 30239724216359)) (node (lf 1564851) (lf 1153030365788028942) (lf 1564851) (lf 1564851)) (node (lf 140752589668560) (lf 134156257230956) (lf 140752589668560) (lf 140752589668560))) (node (node (lf 110511187370119) (lf 918817891968114712) (lf 110511187370119) (lf 110511187370119)) (node (lf 15772000427) (lf 8265042170506912530496) (lf 15772000427) (lf 15772000427)) (node (lf 7822338331541218279556) (lf 7305703376888051138596) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 128108541542568)) (node (node (lf 44531361898505) (lf 15033720928) (lf 44531361898505) (lf 44531361898505)) (node (lf 26941189333009) (lf 90169080578056) (lf 26941189333009) (lf 26941189333009)) (node (lf 112713566560397) (lf 114360350015526) (lf 112713566560397) (lf 112713566560397)) (lf 16577781975)) (node (node (lf 819738705199775878) (lf 138548129792016) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 65424633159703) (lf 6789140486433576091660) (lf 65424633159703) (lf 65424633159703)) (node (lf 1098999269653250196) (lf 9076734934150581715000) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3309861))) (node (node (node (lf 2483101701) (lf 3342691) (lf 2483101701) (lf 2483101701)) (node (lf 1384489) (lf 8265006131814288850990) (lf 1384489) (lf 1384489)) (node (lf 16980091061) (lf 6789140490831622602772) (lf 16980091061) (lf 16980091061)) (lf 1990851)) (node (node (lf 1006739467) (lf 11543273516) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238059478307651596) (lf 123158187999296) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1035945575395639430) (lf 107763145932836) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 13429720636300764741676)) (node (node (lf 97316511015049) (lf 83572547584016) (lf 97316511015049) (lf 97316511015049)) (node (lf 106114751766697) (lf 8560081958509419560968) (lf 106114751766697) (lf 106114751766697)) (node (lf 61028197523471) (lf 7231952435987167510576) (lf 61028197523471) (lf 61028197523471)) (lf 14020088513050675216444)) (node (node (lf 101715094462601) (lf 9298023787849274884120) (lf 101715094462601) (lf 101715094462601)) (node (lf 7010591510958326464662) (lf 9002893890470824935436) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1108007568553853078) (lf 114362363281476) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3375413))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 57727112224777) (lf 7084369478396991160372) (lf 57727112224777) (lf 57727112224777)) (node (lf 1581121) (lf 8707601875600417259542) (lf 1581121) (lf 1581121)) (lf 16443613413)) (node (node (lf 13758472331) (lf 954863182198366262) (lf 13758472331) (lf 13758472331)) (node (lf 8707709976289488486540) (lf 138552156323916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 128106595147913) (lf 17181212708) (lf 128106595147913) (lf 128106595147913)) (lf 16040911023)) (node (node (lf 14161207443) (lf 6715398548333900709904) (lf 14161207443) (lf 14161207443)) (node (lf 8929043885775664726162) (lf 8707754990291166740488) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912724066449) (lf 8707800048277673082928) (lf 114912724066449) (lf 114912724066449)) (lf 140753998954686)) (node (node (lf 1288081174635397134) (lf 8264925063722461151272) (lf 1288081174635397134) (lf 1288081174635397134)) (node (lf 35737953542185) (lf 82472901722126) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810525) (lf 8707800060372300988486) (lf 1810525) (lf 1810525)) (lf 3350935))) (node (node (node (lf 10134610055) (lf 810727102260609040) (lf 10134610055) (lf 10134610055)) (node (lf 128105521160357) (lf 123157382692916) (lf 128105521160357) (lf 128105521160357)) (node (lf 614467) (lf 9076734915458884042774) (lf 614467) (lf 614467)) (lf 16577798375)) (node (node (lf 81605370723237347941498886) (lf 1008918473160097859) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 97318524477583) (lf 6493884492663606050824) (lf 97318524477583) (lf 97318524477583)) (node (lf 1053954476615417994) (lf 1153018272770555942) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 7852433461)) (node (node (lf 12147925125) (lf 864770298527350800) (lf 12147925125) (lf 12147925125)) (node (lf 134702322573461) (lf 8707908112678497615880) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309182611) (lf 9076897059339120836656) (lf 16309182611) (lf 16309182611)) (lf 3178761)) (node (node (lf 1351717) (lf 116559507521576) (lf 1351717) (lf 1351717)) (node (lf 106115288604825) (lf 7674638246268285353998) (lf 106115288604825) (lf 106115288604825)) (node (lf 6510338135) (lf 129756331606096) (lf 6510338135) (lf 6510338135)) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3473755) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 8265096202707324796972) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 4362575925) (lf 9002947934765865107470) (lf 4362575925) (lf 4362575925)) (node (lf 1892581) (lf 17181868148) (lf 1892581) (lf 1892581))) (node (node (lf 92919001325701) (lf 10939990040) (lf 92919001325701) (lf 92919001325701)) (node (lf 1417261) (lf 7896125303430559924288) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 9002803831672416895012) (lf 1630279) (lf 1630279)) (lf 128108407095464)) (node (node (lf 1140957193) (lf 16912769148) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 1153011673687425032) (lf 35737416605713) (lf 35737416605713)) (node (lf 130306155323533) (lf 9076734924254977064998) (lf 130306155323533) (lf 130306155323533)) (lf 7986913385)) (node (node (lf 963870386017198214) (lf 783709903281045528) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93696104703966975552176150) (lf 8707601870102859120652) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 12617996332616565440534) (lf 134152767569976) (lf 12617996332616565440534) (lf 12617996332616565440534)) (lf 3260711))) (node (node (node (lf 4630618117) (lf 3244397) (lf 4630618117) (lf 4630618117)) (node (lf 57727112241189) (lf 8265060175009817395246) (lf 57727112241189) (lf 57727112241189)) (node (lf 4362592311) (lf 7231916391796985692180) (lf 4362592311) (lf 4362592311)) (lf 7315726437)) (node (node (lf 13624254603) (lf 13087653934) (lf 13624254603) (lf 13624254603)) (node (lf 97318390292621) (lf 1008916274136858696) (lf 97318390292621) (lf 97318390292621)) (node (lf 40136939708425) (lf 108862657576996) (lf 40136939708425) (lf 40136939708425)) (lf 139104127590573)) (node (node (lf 114908697043081) (lf 6715371526736136437776) (lf 114908697043081) (lf 114908697043081)) (node (lf 864788446912544936) (lf 101164197019656) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53331750412365) (lf 1153022671488221232) (lf 53331750412365) (lf 53331750412365)) (lf 1153060609204256988)) (node (node (lf 101165338640532) (lf 7822338305145354944536) (lf 101165338640532) (lf 101165338640532)) (node (lf 9076653869361651826838) (lf 9002902897670079692812) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778323) (lf 1153035866970128452) (lf 778323) (lf 778323)) (lf 3506485))) (node (node (node (lf 1543577607) (lf 3391869) (lf 1543577607) (lf 1543577607)) (node (lf 97318121824421) (lf 864790089736650804) (lf 97318121824421) (lf 97318121824421)) (node (lf 141300197744817) (lf 91269531746326) (lf 141300197744817) (lf 141300197744817)) (lf 16443547813)) (node (node (lf 13758505101) (lf 954868679756505152) (lf 13758505101) (lf 13758505101)) (node (lf 61026184060967) (lf 16912449614) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035209) (lf 1153049058962374692) (lf 128107132035209) (lf 128107132035209)) (lf 16443662547)) (node (node (lf 46732801155093) (lf 95667175669776) (lf 46732801155093) (lf 46732801155093)) (node (lf 64324987412517) (lf 8560226073697495678984) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912656949392) (lf 1153035865627951152) (lf 114912656949392) (lf 114912656949392)) (lf 17249050817)) (node (node (lf 532497) (lf 9297969753449839362088) (lf 532497) (lf 532497)) (node (lf 4362543145) (lf 7231862345302922264590) (lf 4362543145) (lf 4362543145)) (node (lf 6241820749) (lf 1153035867104346182) (lf 6241820749) (lf 6241820749)) (lf 3522881))) (node (node (node (lf 13355901063) (lf 918813493921603600) (lf 13355901063) (lf 13355901063)) (node (lf 128104984289417) (lf 8265006136212335362102) (lf 128104984289417) (lf 128104984289417)) (node (lf 1663171) (lf 135249997512726) (lf 1663171) (lf 1663171)) (lf 16040911047)) (node (node (lf 79174434898054) (lf 1135019264605519939) (lf 79174434898054) (lf 79174434898054)) (node (lf 131403384938639) (lf 6493893499862860808200) (lf 131403384938639) (lf 131403384938639)) (node (lf 59928551710789) (lf 8560118003799113007142) (lf 59928551710789) (lf 59928551710789)) (lf 1135041812513980628)) (node (node (lf 1237015) (lf 9298023783451228373008) (lf 1237015) (lf 1237015)) (node (lf 134702591025301) (lf 1153051256106614792) (lf 134702591025301) (lf 134702591025301)) (node (lf 12544308438262509879364) (lf 7674728341350577111096) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3358987)) (node (node (lf 88255274414891845003001860) (lf 9298167911833444024360) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 864792845495894168) (lf 1153018271159943182) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 778327) (lf 17181573200) (lf 778327) (lf 778327)) (lf 3359055)))) (node (node (node (node (lf 1335431) (lf 3408225) (lf 1335431) (lf 1335431)) (node (lf 127005338443943) (lf 123156845821996) (lf 127005338443943) (lf 127005338443943)) (node (lf 8389107765) (lf 130851414065166) (lf 8389107765) (lf 8389107765)) (node (lf 1876131) (lf 1153055660864077932) (lf 1876131) (lf 1876131))) (node (node (lf 110511187435657) (lf 11275624488) (lf 110511187435657) (lf 110511187435657)) (node (lf 59926403964965) (lf 1008911876090347584) (lf 59926403964965) (lf 59926403964965)) (node (lf 98531217821732469624815622) (lf 7305739405685070168100) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 16040960235)) (node (node (lf 5435957261) (lf 6420151563962208682000) (lf 5435957261) (lf 5435957261)) (node (lf 11215908654132681310224) (lf 91268592222216) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8117504253868195217548) (lf 130853024677926) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 206716105818168)) (node (node (lf 1677910025) (lf 98966247473176) (lf 1677910025) (lf 1677910025)) (node (lf 105015777091751) (lf 9002758782482003574796) (lf 105015777091751) (lf 105015777091751)) (node (lf 118211661586583) (lf 9003074058645175894072) (lf 118211661586583) (lf 118211661586583)) (lf 3391789))) (node (node (node (lf 9463472261) (lf 3285391) (lf 9463472261) (lf 9463472261)) (node (lf 31338833174537) (lf 1135002771931119662) (lf 31338833174537) (lf 31338833174537)) (node (lf 516151) (lf 127553281785876) (lf 516151) (lf 516151)) (lf 7315693605)) (node (node (lf 1155085) (lf 954862082686738484) (lf 1155085) (lf 1155085)) (node (lf 97318390243469) (lf 138551887888456) (lf 97318390243469) (lf 97318390243469)) (node (lf 57729796874309) (lf 9076689887159191650340) (lf 57729796874309) (lf 57729796874309)) (lf 1067481769849749676)) (node (node (lf 936828446616682632) (lf 92368640737296) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 864788446778294416) (lf 1153022668803866632) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 53331750395977) (lf 9002893910262034235440) (lf 53331750395977) (lf 53331750395977)) (lf 1139544861982818492)) (node (node (lf 12684796045) (lf 116558433779736) (lf 12684796045) (lf 12684796045)) (node (lf 31339772813353) (lf 8781587004781436207116) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696389844770111562) (lf 134153572876356) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 3424567))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (node (lf 97318121824393) (lf 9298023803242437673012) (lf 97318121824393) (lf 97318121824393)) (node (lf 141300197695665) (lf 96767089967126) (lf 141300197695665) (lf 141300197695665)) (lf 7047274567)) (node (node (lf 7527046280383705464964) (lf 12885450816) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943850287122169894) (lf 123159664394326) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1044945627757707400) (lf 1153055656032239652) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 16309182643)) (node (node (lf 12147925139) (lf 8264952072126085890064) (lf 12147925139) (lf 12147925139)) (node (lf 93089501971846011145191444) (lf 9076734907762302648328) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1728595) (lf 134152230699056) (lf 1728595) (lf 1728595)) (lf 3162371)) (node (node (lf 6509764625) (lf 8265006128515753967656) (lf 6509764625) (lf 6509764625)) (node (lf 101717107974313) (lf 9002749776382260445198) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101305037) (lf 134153707094086) (lf 15101305037) (lf 15101305037)) (lf 3293509))) (node (node (node (lf 40133852274697) (lf 1008885487811190800) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560081976655523119240) (lf 112162400469046) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 42336097181701) (lf 7231871364596804927524) (lf 42336097181701) (lf 42336097181701)) (lf 15503777959)) (node (node (lf 95667109314694) (lf 1597518) (lf 95667109314694) (lf 95667109314694)) (node (lf 8781505959783715651726) (lf 9002650693891923230728) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 59928551661581) (lf 107763280150566) (lf 59928551661581) (lf 59928551661581)) (lf 1135041811574325428)) (node (node (lf 5838921751) (lf 112159850332176) (lf 5838921751) (lf 5838921751)) (node (lf 9002857885867424759972) (lf 6493893502061884063756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12544308438262509764628) (lf 7674737348549831868472) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3162383)) (node (node (lf 125905692598437) (lf 95669054717996) (lf 125905692598437) (lf 125905692598437)) (node (lf 516147) (lf 1153022669206519822) (lf 516147) (lf 516147)) (node (lf 1827031) (lf 1153051260938453072) (lf 1827031) (lf 1827031)) (lf 3391829)))) (node (node (node (node (lf 1597579) (lf 3514795) (lf 1597579) (lf 1597579)) (node (lf 8486322024707362447522) (lf 98967723868206) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 1581245) (lf 9003074035555431710734) (lf 1581245) (lf 1581245)) (lf 1892515)) (node (node (lf 7379382255801213173892) (lf 864785690951942188) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 59926403915789) (lf 116561118134336) (lf 59926403915789) (lf 59926403915789)) (node (lf 1035945575462789314) (lf 8781478931584518651940) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 16040943787)) (node (node (lf 44533509398537) (lf 7526956208386795044880) (lf 44533509398537) (lf 44533509398537)) (node (lf 97318524526737) (lf 1153012773199069192) (lf 97318524526737) (lf 97318524526737)) (node (lf 8707854109071898083468) (lf 9003056034351061729318) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 1007723)) (node (node (lf 3825410069) (lf 7527136356769936703512) (lf 3825410069) (lf 3825410069)) (node (lf 135802102669463) (lf 96766418878476) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951430) (lf 108864805060676) (lf 1108007568553951430) (lf 1108007568553951430)) (lf 3457327))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 26940786647049) (lf 117659421818926) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581247) (lf 6789140491931134230550) (lf 1581247) (lf 1581247)) (lf 15906709733)) (node (node (lf 81000834017446539126980612) (lf 1135006073083625524) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 9298113888429124780108) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912455614661) (lf 129753378816036) (lf 114912455614661) (lf 114912455614661)) (lf 61029808201775)) (node (node (lf 1204243) (lf 7084324422609508073488) (lf 1204243) (lf 1204243)) (node (lf 12148170899) (lf 9002893888271801679880) (lf 12148170899) (lf 12148170899)) (node (lf 12396576851988690042896) (lf 8707755012281399296048) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17248936159)) (node (node (lf 14765490324) (lf 6420241649148895789096) (lf 14765490324) (lf 14765490324)) (node (lf 4362543159) (lf 9003074034455920082956) (lf 4362543159) (lf 4362543159)) (node (lf 1827027) (lf 9003074065242245660740) (lf 1827027) (lf 1827027)) (lf 3359035))) (node (node (node (lf 9597689991) (lf 734170311808974864) (lf 9597689991) (lf 9597689991)) (node (lf 128104447402121) (lf 12080234548) (lf 128104447402121) (lf 128104447402121)) (node (lf 1153027620231119024) (lf 8707691947592964833302) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 7986798663)) (node (node (lf 5301739535) (lf 13423108168) (lf 5301739535) (lf 5301739535)) (node (lf 97318524510375) (lf 1098956382659313678) (lf 97318524510375) (lf 97318524510375)) (node (lf 5302231115) (lf 96768163708966) (lf 5302231115) (lf 5302231115)) (lf 7852679221)) (node (node (lf 14295441557) (lf 8264961079325340647440) (lf 14295441557) (lf 14295441557)) (node (lf 93091568025198314593222676) (lf 130851011411976) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 16309199059) (lf 9003056039848619868208) (lf 16309199059) (lf 16309199059)) (lf 3293443)) (node (node (lf 1351843) (lf 8265060171711282511912) (lf 1351843) (lf 1351843)) (node (lf 101717107875993) (lf 7674593210272011567118) (lf 101717107875993) (lf 101717107875993)) (node (lf 1810645) (lf 9003074066341757288518) (lf 1810645) (lf 1810645)) (lf 3227975))) (node (node (node (lf 84122371432583) (lf 1134986279256612880) (lf 84122371432583) (lf 84122371432583)) (node (lf 1400875) (lf 123157516910646) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 8707610890496253411364) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 13282128667113555558440)) (node (node (lf 26939175854093) (lf 1135023665269669972) (lf 26939175854093) (lf 26939175854093)) (node (lf 26941189365801) (lf 1153003977105915912) (lf 26941189365801) (lf 26941189365801)) (node (lf 100344827939109294114947084) (lf 7674737338654227218470) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7986667575)) (node (node (lf 118207768879239) (lf 9298113855443775946768) (lf 118207768879239) (lf 118207768879239)) (node (lf 1499191) (lf 9002650696090946486284) (lf 1499191) (lf 1499191)) (node (lf 1098999269653364932) (lf 114361557975096) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3440927)) (node (node (lf 8412490009117514285188) (lf 100067101294636) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11585104751533025017898) (lf 1153029266276384782) (lf 11585104751533025017898) (lf 11585104751533025017898)) (node (lf 141302345474257) (lf 130857453863016) (lf 141302345474257) (lf 141302345474257)) (lf 3539285))))) (node (node (node (node (node (lf 1106053) (lf 3359067) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 9298059827641410191404) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1564843) (lf 114358739402766) (lf 1564843) (lf 1564843)) (node (lf 140752589652176) (lf 135255768875116) (lf 140752589652176) (lf 140752589652176))) (node (node (lf 110512261111943) (lf 918841536568459288) (lf 110512261111943) (lf 110512261111943)) (node (lf 11745452171) (lf 109964048269376) (lf 11745452171) (lf 11745452171)) (node (lf 8412634141899923931268) (lf 96768029491236) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1049465172316979368)) (node (node (lf 3288473615) (lf 15033172035) (lf 3288473615) (lf 3288473615)) (node (lf 35737416622097) (lf 8560027915313891016712) (lf 35737416622097) (lf 35737416622097)) (node (lf 130305886871693) (lf 8707800042780114944038) (lf 130305886871693) (lf 130305886871693)) (lf 16577781943)) (node (node (lf 963853893275631750) (lf 92369177608216) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93694038668630720082395158) (lf 7231862344203410636812) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1761367) (lf 1153035866164822072) (lf 1761367) (lf 1761367)) (lf 3162407))) (node (node (node (lf 4630585349) (lf 3178857) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 105564793733166) (lf 26940786663461) (lf 26940786663461)) (node (lf 1548461) (lf 7305649324896429572116) (lf 1548461) (lf 1548461)) (lf 1990819)) (node (node (lf 9814001136676590682123) (lf 13087637548) (lf 9814001136676590682123) (lf 9814001136676590682123)) (node (lf 90673421238057828838834188) (lf 9298167925027583557696) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1646665) (lf 8560172045895129923620) (lf 1646665) (lf 1646665)) (lf 139104127639757)) (node (node (lf 114908697059465) (lf 9297843639466133225488) (lf 114908697059465) (lf 114908697059465)) (node (lf 97318390276241) (lf 9002803816279254106120) (lf 97318390276241) (lf 97318390276241)) (node (lf 100948774286038799349235726) (lf 7674674293757002055728) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 14020088513050138345532)) (node (node (lf 101715094446217) (lf 900803493592891416) (lf 101715094446217) (lf 101715094446217)) (node (lf 9076653869361651925158) (lf 7674737324360576057356) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9076798001593970114710) (lf 8707800059272789360708) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391797))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 57728186064937) (lf 8264961099116549947444) (lf 57728186064937) (lf 57728186064937)) (node (lf 4362543153) (lf 8781388851895389683734) (lf 4362543153) (lf 4362543153)) (lf 15906676933)) (node (node (lf 9731940485) (lf 12215148598) (lf 9731940485) (lf 9731940485)) (node (lf 8707709976289488437388) (lf 14227767374) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 128107132035269) (lf 8707908128071660404772) (lf 128107132035269) (lf 128107132035269)) (lf 131407344877742)) (node (node (lf 14161436819) (lf 7084333429808762830864) (lf 14161436819) (lf 14161436819)) (node (lf 1482805) (lf 9002902895471056437256) (lf 1482805) (lf 1482805)) (node (lf 123709085556881) (lf 8781587024572645507120) (lf 123709085556881) (lf 123709085556881)) (lf 140753462083774)) (node (node (lf 204817) (lf 95668786282536) (lf 204817) (lf 204817)) (node (lf 4362543157) (lf 6125057700878335901710) (lf 4362543157) (lf 4362543157)) (node (lf 6510321749) (lf 8781587036667273412678) (lf 6510321749) (lf 6510321749)) (lf 3375425))) (node (node (node (lf 11208351879) (lf 819734301515366416) (lf 11208351879) (lf 11208351879)) (node (lf 128104447385737) (lf 9298167918430513791028) (lf 128104447385737) (lf 128104447385737)) (node (lf 680003) (lf 127553416003606) (lf 680003) (lf 680003)) (lf 15638257863)) (node (node (lf 96216999387275) (lf 13691543628) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221927) (lf 7674476113383164837896) (lf 131403519221927) (lf 131403519221927)) (node (lf 1679437) (lf 7231952430489609371686) (lf 1679437) (lf 1679437)) (lf 68727329169461)) (node (node (lf 14295408773) (lf 7822284257551779889168) (lf 14295408773) (lf 14295408773)) (node (lf 103916265447589) (lf 9003056017858387312648) (lf 103916265447589) (lf 103916265447589)) (node (lf 8929188018558074372242) (lf 1153055656837546032) (lf 8929188018558074372242) (lf 8929188018558074372242)) (lf 3211529)) (node (node (lf 29140078370853) (lf 9298113868637915480104) (lf 29140078370853) (lf 29140078370853)) (node (lf 864792845495992488) (lf 96766553096206) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 6510338127) (lf 130855843250256) (lf 6510338127) (lf 6510338127)) (lf 3440973)))) (node (node (node (node (lf 1597573) (lf 3490139) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952352403462) (lf 116559775957036) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4362575917) (lf 1153035863346249742) (lf 4362575917) (lf 4362575917)) (node (lf 1925349) (lf 17181884534) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 10201096216) (lf 110511187370117) (lf 110511187370117)) (node (lf 26941055131685) (lf 8265060184905422045248) (lf 26941055131685) (lf 26941055131685)) (node (lf 47834058006599) (lf 9076590807967389319204) (lf 47834058006599) (lf 47834058006599)) (lf 1925227)) (node (node (lf 26939175837705) (lf 16912449603) (lf 26939175837705) (lf 26939175837705)) (node (lf 35737416572945) (lf 6494001586253917896712) (lf 35737416572945) (lf 35737416572945)) (node (lf 121509793800333) (lf 1153035864956862502) (lf 121509793800333) (lf 121509793800333)) (lf 7986913337)) (node (node (lf 963870385950048390) (lf 95667712540696) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407757334) (lf 9002749775282748817420) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104422856248672278) (lf 135252279214136) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3309863))) (node (node (node (lf 2483200005) (lf 3309933) (lf 2483200005) (lf 2483200005)) (node (lf 31339370061863) (lf 112161863598126) (lf 31339370061863) (lf 31339370061863)) (node (lf 4362592303) (lf 101165002326036) (lf 4362592303) (lf 4362592303)) (lf 7047258181)) (node (node (lf 11476787339) (lf 864790095440904244) (lf 11476787339) (lf 11476787339)) (node (lf 95119232770189) (lf 13422411848) (lf 95119232770189) (lf 95119232770189)) (node (lf 57729796874311) (lf 8560181053094384680996) (lf 57729796874311) (lf 57729796874311)) (lf 139104127393965)) (node (node (lf 114910844559501) (lf 7084306408210998558736) (lf 114910844559501) (lf 114910844559501)) (node (lf 797232803100295312) (lf 8560117987306438590472) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 44535523155985) (lf 7674728336952530599984) (lf 44535523155985) (lf 44535523155985)) (lf 1153060609204256956)) (node (node (lf 828746454143238280) (lf 112160387203096) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653868811560468630) (lf 1153030365653811212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778315) (lf 127556503011396) (lf 778315) (lf 778315)) (lf 3522869))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 101716168335525) (lf 7822284277342989189172) (lf 101716168335525) (lf 101716168335525)) (node (lf 106115557171377) (lf 8707610882799672016918) (lf 106115557171377) (lf 106115557171377)) (lf 15369543845)) (node (node (lf 11610988677) (lf 1008911880586788928) (lf 11610988677) (lf 11610988677)) (node (lf 61026184060943) (lf 123159530176596) (lf 61026184060943) (lf 61026184060943)) (node (lf 1044949476249747652) (lf 9003074047650059616292) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 16443662515)) (node (node (lf 10268876947) (lf 9297942718657935556624) (lf 10268876947) (lf 10268876947)) (node (lf 31339638464533) (lf 8707800026287440527368) (lf 31339638464533) (lf 31339638464533)) (node (lf 123159329734800) (lf 127555160834096) (lf 123159329734800) (lf 123159329734800)) (lf 17248821441)) (node (node (lf 794641) (lf 8264961092519480180776) (lf 794641) (lf 794641)) (node (lf 4362543129) (lf 7305649321597894688782) (lf 4362543129) (lf 4362543129)) (node (lf 8389369941) (lf 127556637229126) (lf 8389369941) (lf 8389369941)) (lf 3547567))) (node (node (node (lf 13356032135) (lf 79170072240144) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160329) (lf 105565330604086) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728707) (lf 17181098006) (lf 1728707) (lf 1728707)) (lf 16040911015)) (node (node (lf 783705509597364358) (lf 123151745400899) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 7010555477762724118670) (lf 7674485120582419595272) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 59928820162629) (lf 8707691956389057855526) (lf 59928820162629) (lf 59928820162629)) (lf 1135041812513980596)) (node (node (lf 3691192343) (lf 900799095546380304) (lf 3691192343) (lf 3691192343)) (node (lf 103915996881045) (lf 1153052355618258952) (lf 103915996881045) (lf 103915996881045)) (node (lf 12544200348022960848916) (lf 107764488110136) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3178765)) (node (node (lf 88255274414894044026257412) (lf 138549740404776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 864792845361676440) (lf 7231952417295469838350) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 778319) (lf 9003056057440805912656) (lf 778319) (lf 778319)) (lf 3178833)))) (node (node (node (node (lf 1597575) (lf 3440993) (lf 1597575) (lf 1597575)) (node (lf 100616656707719) (lf 9298167914032467279916) (lf 100616656707719) (lf 100616656707719)) (node (lf 8389107757) (lf 134149948997646) (lf 8389107757) (lf 8389107757)) (lf 1925351)) (node (node (lf 110512261177481) (lf 810742495423397932) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055082509) (lf 12885540928) (lf 26941055082509) (lf 26941055082509)) (node (lf 127008023060679) (lf 101166076067876) (lf 127008023060679) (lf 127008023060679)) (lf 15906726091)) (node (node (lf 44533509398541) (lf 6715299469142098378768) (lf 44533509398541) (lf 44533509398541)) (node (lf 11215908654132547092496) (lf 8560036922513145774088) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8707800064226900869260) (lf 134151559610406) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 206715971502136)) (node (node (lf 3825410071) (lf 7084369463003828371480) (lf 3825410071) (lf 3825410071)) (node (lf 135802505339063) (lf 1153012773467504652) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804116164759) (lf 1153051259327840312) (lf 135804116164759) (lf 135804116164759)) (lf 3440941))) (node (node (node (lf 10000343173) (lf 3482023) (lf 10000343173) (lf 10000343173)) (node (lf 57728185999399) (lf 8265096203806836424750) (lf 57728185999399) (lf 57728185999399)) (node (lf 516143) (lf 1153051256911921172) (lf 516143) (lf 516143)) (lf 7852564549)) (node (node (lf 42334217707533) (lf 1008905279020490804) (lf 42334217707533) (lf 42334217707533)) (node (lf 103915728511117) (lf 13690847308) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535120437257) (lf 1153030367264423972) (lf 44535120437257) (lf 44535120437257)) (lf 1135037413930401964)) (node (node (lf 936845489248256140) (lf 9297915697060171284496) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 1466419) (lf 7674728314962298044424) (lf 1466419) (lf 1466419)) (node (lf 44535388905489) (lf 1153029268558086192) (lf 44535388905489) (lf 44535388905489)) (lf 17249001711)) (node (node (lf 14832279693) (lf 117657945423896) (lf 14832279693) (lf 14832279693)) (node (lf 31339772813337) (lf 127552744914956) (lf 31339772813337) (lf 31339772813337)) (node (lf 1827037) (lf 135253084520516) (lf 1827037) (lf 1827037)) (lf 3473719))) (node (node (node (lf 4764852231) (lf 3539325) (lf 4764852231) (lf 4764852231)) (node (lf 128104984289447) (lf 7822320306140008218676) (lf 128104984289447) (lf 128104984289447)) (node (lf 869299194305118384) (lf 9002803823975835500566) (lf 869299194305118384) (lf 869299194305118384)) (lf 7047274535)) (node (node (lf 1171471) (lf 13087801408) (lf 1171471) (lf 1171471)) (node (lf 91277957880799342247591950) (lf 138552827412566) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1044949476249747592) (lf 6789194543922755797030) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 2007157)) (node (node (lf 14295408787) (lf 98965710602256) (lf 14295408787) (lf 14295408787)) (node (lf 93091568025198314593337380) (lf 1153035862943596552) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5839167571) (lf 135251742343216) (lf 5839167571) (lf 5839167571)) (lf 3187075)) (node (node (lf 6510092305) (lf 105564391079976) (lf 6510092305) (lf 6510092305)) (node (lf 101717107974297) (lf 1153011674090078222) (lf 101717107974297) (lf 101717107974297)) (node (lf 16980386013) (lf 135253218738246) (lf 16980386013) (lf 16980386013)) (lf 3342661))) (node (node (node (lf 79790579942186610048679940) (lf 10939924496) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560118005452542083208) (lf 12214452278) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 55531042086981) (lf 7305658340891777351716) (lf 55531042086981) (lf 55531042086981)) (lf 9076870068535266164902)) (node (node (lf 1187857) (lf 138546787237955) (lf 1187857) (lf 1187857)) (node (lf 8781505959783715618958) (lf 1152999579059339272) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100344827939109294114947140) (lf 8707745999584586399782) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 2023543)) (node (node (lf 100615582834835) (lf 9664315408) (lf 100615582834835) (lf 100615582834835)) (node (lf 9002857885867424759956) (lf 7674485122781442850828) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 117112149942421) (lf 108863999754296) (lf 117112149942421) (lf 117112149942421)) (lf 3211535)) (node (node (lf 99517145063557) (lf 7084360466799689891884) (lf 99517145063557) (lf 99517145063557)) (node (lf 516139) (lf 107761669537806) (lf 516139) (lf 516139)) (node (lf 1843297) (lf 1153052360450097232) (lf 1843297) (lf 1843297)) (lf 3424597)))) (node (node (node (node (lf 1335443) (lf 3162467) (lf 1335443) (lf 1335443)) (node (lf 8486285992611741450374) (lf 8264961095818015064110) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 16980123837) (lf 1153051256509267982) (lf 16980123837) (lf 16980123837)) (lf 1990891)) (node (node (lf 7379454313395251101828) (lf 954857684640227372) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 90671650296583557193433100) (lf 9298113881832055013440) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 963880284776317062) (lf 9002839860469435924516) (lf 963880284776317062) (lf 963880284776317062)) (lf 1071986469458493610)) (node (node (lf 5436219409) (lf 684626313432203280) (lf 5436219409) (lf 5436219409)) (node (lf 106114751783081) (lf 6789194527430081380360) (lf 106114751783081) (lf 106114751783081)) (node (lf 61028331806791) (lf 1153049059096592422) (lf 61028331806791) (lf 61028331806791)) (lf 2072701)) (node (node (lf 3825410057) (lf 864774696573861912) (lf 3825410057) (lf 3825410057)) (node (lf 135801968418983) (lf 9002803818478277361676) (lf 135801968418983) (lf 135801968418983)) (node (lf 999917328870719638) (lf 8707755023276515573828) (lf 999917328870719638) (lf 999917328870719638)) (lf 3178801))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128485) (lf 123156980039726) (lf 57727649128485) (lf 57727649128485)) (node (lf 12819292335) (lf 7305649325995941199894) (lf 12819292335) (lf 12819292335)) (lf 16443580645)) (node (node (lf 9731940491) (lf 1135006070465912884) (lf 9731940491) (lf 9731940491)) (node (lf 6936768500368374268044) (lf 117661435084876) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 110514274869385) (lf 130852890460196) (lf 110514274869385) (lf 110514274869385)) (lf 13503516619794991923246)) (node (node (lf 10134659219) (lf 7822194185559232315408) (lf 10134659219) (lf 10134659219)) (node (lf 16308936883) (lf 1153029265873731592) (lf 16308936883) (lf 16308936883)) (node (lf 12396644407632502292496) (lf 9002902917461288992816) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 17248936127)) (node (node (lf 14765490316) (lf 7084324435803647606824) (lf 14765490316) (lf 14765490316)) (node (lf 31339772715033) (lf 1153055654421626892) (lf 31339772715033) (lf 31339772715033)) (node (lf 1827019) (lf 1153051260133146692) (lf 1827019) (lf 1827019)) (lf 3391803))) (node (node (node (lf 10134560903) (lf 684626312694005776) (lf 10134560903) (lf 10134560903)) (node (lf 97318121808009) (lf 8265096207105371308084) (lf 97318121808009) (lf 97318121808009)) (node (lf 1153027620096901296) (lf 7305793441184017317910) (lf 1153027620096901296) (lf 1153027620096901296)) (lf 7986798631)) (node (node (lf 5301723147) (lf 13423370312) (lf 5301723147) (lf 5301723147)) (node (lf 97318524510351) (lf 882787998591647766) (lf 97318524510351) (lf 97318524510351)) (node (lf 15772262603) (lf 8560081975002093977638) (lf 15772262603) (lf 15772262603)) (lf 8389566549)) (node (node (lf 99516071190661) (lf 100065222246416) (lf 99516071190661) (lf 99516071190661)) (node (lf 101716973740197) (lf 134149546344456) (lf 101716973740197) (lf 101716973740197)) (node (lf 14295916691) (lf 1153049059767681072) (lf 14295916691) (lf 14295916691)) (lf 3326211)) (node (node (lf 1368227) (lf 112161460944936) (lf 1368227) (lf 1368227)) (node (lf 106115288703145) (lf 91268994875406) (lf 106115288703145) (lf 106115288703145)) (node (lf 16980353229) (lf 1153051260267364422) (lf 16980353229) (lf 16980353229)) (lf 3293511))) (node (node (node (lf 92918464454791) (lf 878296495538143256) (lf 92918464454791) (lf 92918464454791)) (node (lf 3154485291) (lf 9298167919530025418806) (lf 3154485291) (lf 3154485291)) (node (lf 97926681115943859833552900) (lf 9002758795676143108132) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 128108608430249)) (node (node (lf 44531361898509) (lf 1135023662652096579) (lf 44531361898509) (lf 44531361898509)) (node (lf 35737416622125) (lf 6125057697579801018376) (lf 35737416622125) (lf 35737416622125)) (node (lf 100344827939107644646129676) (lf 108862791794726) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 13798700558169410289718)) (node (node (lf 118209782161559) (lf 117657408552976) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772698647) (lf 1152999579327774732) (lf 31339772698647) (lf 31339772698647)) (node (lf 990909030104334484) (lf 8707800052675719594040) (lf 990909030104334484) (lf 990909030104334484)) (lf 3178789)) (node (node (lf 8412526037914533249156) (lf 8265006130714777223212) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1564861) (lf 7674737325460087685134) (lf 1564861) (lf 1564861)) (node (lf 123709958095056) (lf 134155988795496) (lf 123709958095056) (lf 123709958095056)) (lf 3359063))))))
set_option maxRecDepth 524288 in
private def p23959 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ef642c87bd07f93d9630b86849e8f19947a34f638cb214942494f618c3e1b1a7afc37f1e8539ee2358667098a12822c2c1df1cf5160e2c185b90b093d7631f8ed8891311a42444f5b81ca1de43ee4f598bba06ea7abc60f0d8d3d562e085bf0b393d4e20482ee9e8f3d1c3854f5185920cba774c20b062a1e1e77487869e9f100c1774f4d8cd209747a4c4cb1e913cf61bf820c8a1f11a4020850e80f7076c03d46a58d221a921cbc393072e0ada2c4c463070a16247a185939e7a1f7a287c511090d141628785050b850e862c985c2873f0e7c1d0840a90432124410860a9e971994342422183be08827a4c6410d113d1e30886849deb076c027807b8cbe3bd203cc4430815000603c800100f53d1634a86c68b4b16943584f4383b619841064eb18cd23ac27a0c7df1e7a082a15bc2b7055a102a79fc70b0cd616aa79ec8110f1d3cee15c851101a93ce6166820a9e6f1acc2d2c61f0dd9168e2d185bd0b493a6e0378e9a9e6b156c2d04e318d96192c314476988d238c22c4c65d0b1212521d6c8110ed10eae1d5840507593cce01a81211e0500be0ec802e9e631bb419f86b89e5f10f472d477990721de2796c00b000e0612795c007030d1276235849c86f701a4250437986f610041bc4f298ba63c9e2f885fe9cf701bc73d4f2582ba17742c04f23898e190434149fb8822103420789fa831b16dc22087448313063400981888deb077401f81f88de3174c2ff46b98dea184437846b78d72183c35b4f218e32174405b8ec30d460a9478fc8530f3320dc3cc4f1d8dc21b9454f4f1b8c9e08022bbc5770b853c6636586ee9e2f1b2c32586ee9e2b0e5c1c9840a9e27071c0e689a29e231764787c5f30bfd3c360e381cd11013c2e21f83a49e1304fc0c34f07827e05aa782c0a901d53c0e05480d49df7395420586d3068939b61fe8e6d1095055e0ab8efa9e03071c0e789b88447077c33982229dff1d3c302450188761402303c41b087a116a302c6070b6e18123e1c3fd0f9e1f0a3dac8430f693bf6234864b091617742bd81bc9df717740de49a1839e071c0e689a09df302a40764d579aae353a77bc1e10506008a77ac38104193bce21d84569de319842494eef8cde1b1a249c4630925363e70587131b1d3bb619d840a92fb1c3c6c4495983b606541c28077041a1d96079876492a725f44ac86df12a525f637086e512f91e063c088490ecd1e8e41c87a29dd703cc4134ee9908e1e7a773c7d90fdd3b9607880709dc7004c00c80ec9dc30a041774edf8ada3b7642887f790861fda76dc6290da2170a76cc6630d0939b642c87bc83df076473681ee9daf10bc224484190a21c543b0c76110813b56208872288fb118423e47d9908e1f62769ca87039226a20f5c1d903d51c8e38c87228e431c643904923924605d448b4ed18e3210543914ecf8cc61a0a766c4610c5e12d423e4ecb8ee61e0a764c6c70502102a366c6cd0b8500be1a78631005e07b2763c4dd0b9213e2762c5f50e121d12374c6eb0dd218a2761c4170d461c9a75fc43d0be61d3c3a2866b083e175c399869508bd16ae2f98ebe8a030a0418d82f489f713ec2d585009d83171c2fc4ebf8e9e3af621e87469d7739d43be4eb98bbe1cca22fc7310e661b2c322862888bb117c1ff845c8eb701142424759800a1d6c3ac469b8d36139275bc0ad0a060352252c06d0949397e18d8e5e894b11ac2cd86710949355e69487111aad3ad622187489d6719042414eb183be0e6412d82209d5f18c40f54ead8686102a755c33b074d20c642388309d53193c02384868fab20443ea4ea790921e02752c4c11d47199c74e4ea185c60b742054e9f816203b224fc46b093d3a7623584a09d3711ac33a84a09d3319cc1104e9783be088a74ac13f03093a4e2a185fe9d23176470e4e8f884e3862746c16702ae008a0b0c15302c2008a70cc5dd1c313a2e3388e8988d61292743c3e508360c9422b4e8588d619d42524e8383be19d41114e81883a116a3b9c8390ee539fe560874f152139f6560874b15891fb642c87ec905b20e441647af8d961bb23b1c7630f5d1f4e42487d29cf719d411047ff90b21ffa3cac84f0f2939e642688149cef1ffc42c884a900b20744024e758ec2200a739c805103a1ee2738c5e11cdf10740df4e6d8faa20443c24e6b8836394a70fc5e11c3d39a62f1842b037d399e37084150e49397618f8e5c9ccb1ea442188509cc70a041784e618cca1a0a346c63f0dde1864341468b8d1618343464e5f8836115a72ec3e508ad396e1f08e209cb3102417c4e5781a206fa72ac1e103c6102a729c2810589394606b82f89c9f10b471a4e4d9c7a1122725c6df0ae1281e208840f140d39263e487a7909e1e9a723c46d08de170a722c5570ae1390e19d8e41850210842054e3f8e320f1c37084490e4638f642687c89c77108c0ad81bc9c7307344b94e37837e06ec211816a9c6b0ce41c54e3387ba06c2718c64b091138be3bf80f3908e1e1a078c0f1002203ca716c5470a861d3c4b981cd150d207e3e384488f9b1d8c3e647578eae207c3054e2b87ba38a6041817b03611e7641b879c8f3721643cd4e27827e008a712c55b0b012136427884c8ef721643bd4e2387be388620c84569c3f034c70ec427037d386e30f860f0856178c0de8e190e6a056c3794e1982ba06f270bc0990365) (q (ReplayFast.packedGroup 6 0x18b627080b289470dfc1c08c488777017c1dd800b030e1fbc02f84a3109e0eec01a862d19711fbe02f84a3109e0eec01d8e4f1971128e1dd800b00be128c0c34541800a1f42251c54119720eec01d8035094618b60448f8c8947017c251454180be127a29fceeb0c5d128e24f8837195e12d465143bb80be32e41dd849f09461a2c112826d04ba09bc6418c7317963254085866100aa0b2c290820b0ede1e2c25487f11926190424384e70a7e3ba2251c05f0776128c05081a5192d128e02f8cb90776127c79c87ef013a128c09b85410c5a09645e58521192918b6112849f19723db46578bcf18ee321432b8a8301e6209c33e862f0c5a328c2878cb08a83017c24f87ef013a03dc25182250a8209645e58c99192a015c32a84930fba1f643f888270a7a19f431784e70c56121c6494541844a127c3bb8caf179e31dc642865700aa0b2c2a081d11dd11fbe0d28bcb192a14843f744a3844a017c24f826904aa2f2c64a8c730a42164c1be87ef013a062c09e813f09451fbe049810912dd14fe0e8853e8a8315045e789d9178d15062a087ef01e61f645568caf1de231ea556ca8318ee3e1c32a8492950701541658657041527664ec8ef0894709a412a812b06422f2c6128c73170a076c02a80a500522a0c64e84a3192a118c7ba8ef0894719b42514a8385a228aa4eccee70a81164e77885931e8521662788ecc906f12bc2548ca68eef3e1c5e88c8718f21dbe33082cb0d0f3b1c77846538c8e121a1ddc05f093e0eec05081a10ca61a1c3458cb91efe276465d8247190d1a1e02f849f077602840d08653013e04ac24f8cb916e632b40dc841d1eda2ab40e88a828ca7027c07b8cb91e42393c320848709ce1a1c7a68e4f1e42194c7c38c8717a23b0c63c4653990a31dc5e78447045e0b2c02a8ee90ca63d22343cf211c9e190407b812b106e1dbc33486868edf1dbc63b8bcf184e2e246598055014a00a416885230eed1dbe7c38bd317a231e46148b8b197e0294014876e8eef039405d87710eed0eee02f849f19720eec12a8f5f10b23c244d4819d18513e1605f802290b321640498f849ebf0eec12e8f3892fb3e2c33082cb1d8d0eee1dd897d1971269e3a7845c92fb0ec442c805f190e2f44223897c8777089402f826d1ebe3e3c049832b07763e424acc5d9084606fa1ddccb91eda269c54183bb17a231e465d89591e853e4624f8cac9f1f017c24f8cb91f1e04245e84f8f9f0a32e27c6c1151f0b25bc7bfccad1edb14845e84b738bb206ea08ac109022a2dca5e9c5210a3e2f4a7afc26d1e73017c24f8cb91e4332b42578cba9d8f1f843c8820a9ccf399c644822f18f53b0e1178ebf8cc2111c757c2cb1dd1399e11b824718e1395e173866f043d393e65684a9194938c61be818892fb321c112827318f2213c1658055195a198477449598cae01543c787df12b232b4257849292b33dbc3888cc290b3042408f8bc8909f199c2514849809a2562423c6591e71210e20b8f20907711a47c24839806a3dfa41bc6631ed920d62348e308b13016c2c4482b80b63d7a412c70d12f9208e0ec8eae903b1c64761481b9d7e16aa408c52d1d8d203e2f08e568e531c6439441e983b207a20f6c1d903d911ee230847a88ff118423f480d8766393a107c1db041d081e0ed8206892b118c24a420b83b6082a104c1db04111f3e38c8e668e4b1c6439247278e321c9a3ddc7cf0f751efe40e87be8ff7207440d47eb903a1fea3e2c81d0fd51d7e3e2875e8ed71f143b5475d90221d723efc8110fbd1a4e41b86928fd320dc3f447a990861ea23b6c84f0ed91d5642787548fcb213c3f247c190b21f02053c859014d1ec642c87b0901720d441d47f190721fc23b8c8490ee1001642380048d2720ac349460b904a182a404c8230c1516d640585b4900f20342da47c1900e16d23dfc80f0b691db640485b487fb1f041fe47558f7e0ff2053c76d014d00163aa80048ebb1d74002475f8ebe001279bc72b0c8a3cda7c5c66100b614842494f898cda12727b1c0571ec53d0e02d8f4286f711ac1bd4f1b83ba3c6a778c05b1de11a6e236869a805f090c017475b88d21d6a72fc43b1cbd3ace2348eb285170784145421f83be087a10ec1df0439139623684e48403077410041ff83ba07fa0fdc1dd03f507f60ee81fc8437077c10d448588d21212245c4690915128e23584a2868b078c1a2456788de159a0fcc1dd03f1121e2348486890711a424143a380d60e8a7b7c6711edd3ac60358eb09d8b11047624e8380de3a0a754c4691d513e1e02b805b178d3e1628484869f07102420383a69f03156c2ce4f7f84d23df6095809a858f0d9420542c38586100c1634f7b80c63de63368e9c8a1f191c2874e43887e390a7bbc7a306291e463e287909e7b08dc79e4e9989c214621c8c39108150e8e0ef83a31d313dd63ac87da9ee7077c1cd867304393dc640a87f5909e1fd22bcc62d0cf915de2bc85769e83076c168820a841b076c1064f3d83b6195c79e462f8c5e19f279cc1db1ec60b447a046098c1219f2401c1db1e711d962da88031086202a2ccc76500ed0e862cc83a09edf11ac036859b09453db613686869ed7199c250c46b00c612823bac6910d7d1dbe05d82d10ede03944238774906720e44194f69853618cc27a86a48f0f1e1c1894ee983b63ba27b3c5f30c05) (ReplayFast.packedGroup 6 0x14b44dc47dd9002162a3edc041090918c6318820c8fb302b434d47d18d3a0a2a3bcc61f0c1e1bca263c641098e1dc23bbc045106d1dc6020883a8edf1fa4403475f8cb6200a3acc36903fd18e61a886388e2701b475146bf8cce1afa31cc63903d91b0619d83a88d7f13041bd468f8cea087a343c447062d0836015829703d5016602c837f041919763fb85b48c9f16dc2d0462f82f20522304c05f034a02822c9c64303f916262de85fe8af7016c33088028af3015416586571dd1159621382c08a83088410f81ff1c8607f229fc64f03fd14f620d8457080e0b12290c03903f1147e75381ec8a3b018c73d451782b6108c262c5e1037912fe3a9844b0e91124e28b85bb0a3911ee330805b059a147c34343bb8aca1b4c0a44005800a2f42158c3db08ad08be15886990175083e02b8f63059e3d6a014c33b06e500160148005038631040d28399031100a6002820f045e0eec2538029041e11ec2658cb90212015c29084bf013632946618cbd0cba13bc29e8492897f0eec25380050052083c23d80610cd2087c1648cb90a4232fc32c8f630fba20cc360447b841e001464b8cbb0e22330c117c3a30fdd083e01480050776097412a80571972148424681df094e133c64b8cbb190e1c4438986551986330466284930ce620d439b87dd0d1e32fc41982cf0d7d062e2bd848a822b185c35840e58d3a02ee055828a80530eec0148cad098a32ea014c679077611ec2388029099d028e27487c0805300140308e84800b2f4463c8cb9000a02ec02b80290776129c3308f8b0fc21e4464382cb01461fba05dcc790776045405d40d98de216f42bf40bb800a0eec23d8471094e321c65d82330315028e718820e805331e401481a50fdd00a600283bb094e00a426280d9190e08bc64b409b8c7a3b62014c4a719722f3c014848d0a421dbc0728c2480530154253847b01ca00a46204005800a2f42029c5e1184d001663c83bb000a132c02984a7197212fc7c587db0ee2028c6528109013604ac5c580a5005a02ea051c3bb094e32e425f8f8b0fba1de43ed87710fa6148402a80050996014c04a808f194a028c3f744bf8776001408ac4c51959001600287ee805332ec4b78c9706fe2f4a002c053077632e402f80e5022a001463c8057091a118c25381db1f161f8442d802912dd001663c847b01ca017c02a81db197600145c5447b995a12fc65240e5894e069465d8c7912de325c32b80550e2233146618737197e211c1688cad041612fc0798b811949026e04d805f0fdd026e08a809b171600dc29f8c28814704240d08c29006214fc5c58cc508f613bc6118cbd01460ae47a880e488f711f423d86330c6e15a465e8cc105723cda29fc0310212029405dc4f10175129631e8684827b1104205402980be069441c8b8b014a061c784813d185200a43af44a38bae1cb21bec403037d001623080a510b200b400287d0822b00d47be4005800a04f40c340538776129c65c8225012e014c262826d022a2f1c6388c77021614844bb411597a2036665c8055195a25f4643405380a632ea048c5d30afd014e5e88cb9077602441be8225094e129429f83bb044a129c65c805301b22a0a029c053094e32142c488470946045464544a5894e12fc63c822503150df65e88cb9077602441be8225094e3094252853f98ee14843bb44a59972276404c82251c62129c2c98cac8947015465a897d191d0df611284a7097e31e45e8818b8cae321c652853f1505045639b8c90812332ec5e88091077632e463c8269022a325c0298225094e0dfc5e98ca4822b09a425384bf192e014c79e80d98f1e1f7c7c58cac81232f4413482250776129c65c8091188630e461e865701b230fc29085930c12128c39b8c4a81b309a40438e8b1559024613483bb010e026404b8225094e32e42528091022a32bc63d8c99194e118c29080571f16076c61d85930fb61f841be87910316082c09e813f185600c43ac80d90786247a08ac2251972045463b8c750a42015c32a85410925045661d81148a831f645c0411580aa089465c81151c62083208ac78f01e61f7c4138f8b0c5e328a048c4a5022a0eec65d8c79010e026404b8091044a129c65c8c3b195a14847c585930fb20df4413818b00323cec2bc8cbc894b09a41dd80870132025c25384bf192e08942528cbb18f2015465283c317a5129665c84a50a82042448f44a58e2212946614c2389ce13bc06a82b919792f4e32b853f04192e06413862e822b0eec65c8115094e089404c885b995a31e42908e310b25045613483bb010e026404b8cb9097e04522a0c5231d1219b46644115822a3c24614819d192d045608a818710b6217c09e813f194a2f4c6118b8118560154052802d0a812f4e652885b10be00c463c8b8b19760154659453d9dce14f242cc02d10b11dbe02b876f17a6320a612cc3f0a423092659c0a50a81311e165820a8c13310c61c8c4700aa0b44105878b01e620cc41386090d7d32761ff83ae992b00ec32084869893015c75f4c3b8cae19846574c27883a06f2612cc3900aa30fc6218c3b04661dba5e9c37f0b252f3e7338c9918e608cc6414bcb8bc206ea2a0c54110b12e262df85fe970b09540308e56955b310c61e8711189127662908cac92df325c65d823718f120de2bd87688fe3018c24f43bb97a20eec3f7c1c31881))) (q (q (ReplayFast.packedGroup 6 0xd8613f82a480031e5c0008a86855b08441d540019e2240042a38aaf0bde14a40e68feb0bb227ec0c882ad200e1d2c7fc86b702ba1d6c35c900313b608940498ab506c236546b88b3314b218cc01380010ece1f4c23e84dd09ea30aa4edc2ad140e3fac4ed50039fd6400a7efc7091fbd401e2f990058bb21802801c3c714b140062ec85f30a9a3ffe71686009ffb05742bf4ffb84223e0c1784ff9836604b40dd4ff782fa06c2611c3c718453fd6221874693f727ec7f5c5d91c7538e60ad8aaa93f73d8c4fd4ab1819a39a2555c42b037928162158e690a1a3ae24fdc797150e3fd41ee83b1055a27ec4edcab5055a28142188aab08920c244ed4aab94b21f244268e570bb21b847d78e3915623fac5554ff5855a1e5c54389fb086217641d88e39140a296455a8a730e320ce45158aab1fe7151c7874feb82ba3ef606681ba9f230bd412982f894571b843518faf1c7e212c42887bd0f520a3a4d4c33907151e5e15689a91fca3e445028fbd1566073c20e8e1905f6276c4b98ab11f660c8c5558a2b04fe3fac55a85e31cd206f405a814b02b6296420981e70dca3f4c3cb829e9fd7386455884170d46395c429879905420a940f380b51f9e29627dec41d1fd628147c88fbc9fe319cc10e4fef816a06e27f6c5cb0f9d3ef6158843d08ae396c55989db14e62ad41d88a59082e172c7de4feb883e10f43a6845a908709fc18088429f233f94559841d039e0f947c889729fd3053c2b181489cbb10ec72e4fe7883e1cca7f2c5d91fbb1d3c7ee4fe388320f8422c4fe18aae15c62b888509fbf05fc1d44fdd8be618027edc43d1fb31d3422c4fd78e9a1cc27eac5f51d793e461958f909fa7104c0f383c906b93f4621d832308ad3f3e0ad81b89f9b19240fe479384fe1e4a7e5c6d10acd3f2678f87269f871b4c41c49a993523f0c0e389731f8f17647e2ccb31ecf1d3c7b34fc39566072c4d44fc1816a0a9a62ecc5d19de01ac10d4fbf8c9207ea7dec33903ce1b843e78e659cca0d5a7ddc5d319913ee61fc83569f6f100c1ff840104220bc439b83a69f6b193432487349f6703347384fb1863e116a7d7c6a30ba21ca27d6c42b0e653eae2e8881c9f5310ac70c4f9d881e3e743e4844907ee0fd415283590f2f1ea43cb4f9d8f2a1e9c7ce428f87f20a3c1ab4fa78fd23e9626e84fc9f471b7c38a4fa18be2180a7cfc6450de6187c35a4f9d854a0fe41ac45718fee15c27cdc2191e153e661e28ed6856310e41584f978dc23c827cac3d908ad3e4e19c83b90f693e4621e84569f1f109c06581b9029e056462185bb00fa024c0118ef71e7a049405940c98a8e17542ff40c1819203027c6c1f106e5030606080229f171f043fb84e989d215b27c3c64709113dfe3df8854901b1bf44064f7d9c9a1c927bac3390dce1ed27b1c5d71ec53db63e284f69ec317647b04f638be61d2c3004f619d2206f401e80c3029e008a790c3390f6b1054790438b886a17b40ba86fd038a0e2c3da877c9ebf192c2434f518cde0872156c2ad1ea22a1a7adc0f117d53d4671c82ad150e3d3415bc427056d3d360e88ab29e931d2c3024f4382463c3a2afc55f0291399e1158cde856f176462142ad88360ab415b8329087a399c22b845b1cb60f6c1f2874d14e62acc7a18f3d81963cf27a1c27d14b210d419c8ab50e32172c20a87bd10961f3a79ec1b9058a0afc0ac8eea9e7717bc07181c49e730afc775c64903fd0ade775841b056e399a790c3590f5221443924ef187ca020c0d84eeb9566073c4b942b9887a106c3a6845b1cd2178c15c87329dcf07c41ba4e2788360c6c7134ecd8ab6167a745c0cb1cd1308e372871494af08141c44519971214624cdc0670045246e2a6860486c31b7c3708a56856f308c2ec81bd083610f42f9874f056e1d1422c86d302820d841cb8344855b0ab44d447b780ba03d23cec79d0f6d0e4e42a87fb0bf10ab60c881c90396109c156891b072525862e787ce92373a2c55943939236176454242ad8322109c0e581c9038e25c44b085d91d2217cc0de899b064a0ab421e874f0e8a102c22c839306c20faa4cdc1c7039625c421381c91cce258248dc4271886246c4cd81c712c1246e0e681c912353b1e78f82a09d87107c7184ebf8ce21272745c3291ccd3a1642687ce9cf7156c2be4e67887a1d3c22d4e578b9e1b7c392416982d206f2727c43d08b1390e3fb856c9c630c8c713c43b08b5164624785909c4316f42be4cc98be2180265ac4ad1b9d32ce3a7843d0bb210740df812f08b532be2e98600994f19c425047c58f8a2152647c64d03f5322e42887610e2d32163518c778dbe3812633cc110386319a625c4e50b85310e06581be987f0afc142c2850d6130f621c83d31c4130ee02181f8987308441774c2b8e3217443e7884b10a61f043f4855509f213f42be86a3140a11cc5074c298a921a2a612c64303f5308e2ec8e6e97a7278407189c6978f17640df4b8180da127a556c43907b61162106c63b041927660d08f08923f247c071891492fb190c4b7c03903f9216e025810300ed21660db85c2908f0194713483b8cc2082a41cc141068920de14683108fa31f4420543fd85b21e741fe48358be61d12419c0691ef1209e01e81b51caa3e123c9c7bd0f260a92403c6191ec1200e01f81fc8d9f1b3c1a247ef80d60e6411047e19366) (ReplayFast.packedGroup 6 0x4306214840aa1231bf438a42d387f20cdc84882d2a17f1b9472250bd8dca2b4285dc7091e6942e636a85630689424e85c909314a142e61e383b914d90d0e1a183a6a16f0ce41ab43198632084421f8e62a0d71b9c2e7814d0f693e5621c8f949f6307740ef82728dc710ec7d846dd888241aa305c6dd0dc6182a849c3bd148d30e61088c3905e6102484950b3a16630e285ac20301ae0bba859c4091e1542c632f820aa15f0d0478547238f86215c39142db8c8607fa16bc2db07ee0b5a841c6430585420630686ee8a7f3fc47a88748808f011c29f49c5a102420c4e250ad88de11a42be40ff884a03fc22c4be387c23ee25ccc64709a92c7e5cc8b1f17c540de3619036a157103c15250a985ea0bc40338ef8a14f004400380d4a0c707dc83148038846200a852d09700720dca401c15b10061d9a851c063013d42863518ac08b1f16a42c7509f850e03143164295852a1c8a422c6430c7e0de23ddc7bb10894276339870aa1271cdc849509b83c2077c17850998bea1d2284bc373211207f284ac05d1df1424e17583a6a0cb00f401f837899130bd417781118cde088207fcc890f2d03e607f811101f204145cd416588460594832509184060e92819c2032065423e36f8fa4a11b052c7224803a112200c1b95031909a395a78fcfab1e3e40c2845c84b1cad42261b9864d06ed402e3f287f509f216c42b64fa5882e0a9478f872893e727cc8058a2499bf337c7d25031816e1a8c1514bc997d20a745e4500b860e0c044ff4cdf882e3ebc78f9030962f1bf42ab81750b1d2c461218cde95ff2c4457f8243162d399e331900a99130db45554c7185020c641604b258bc62aac1b6873496032c046448e6716492c065808239048a31c2843c2b506e5421602e806105dd3e6e0bd8f9a963f03e458f4b0f965233941158c9096032c041168b0ea1070c1451f4b6996d208fc5864b75963a2ca41198b6895db10840b280cf03712b9676e872082232bb45ba811117c903fe5768ae501fe2c827a5c6ed06e9061602f81849db33b647a55081860a27aa83fc035013941be8378b1ca0fb081453e507b8d0a3b64332874286c70d8c20550799ea23fc43a1507780c2088283ac5d109e61c9a839cff11d06086c838c06b0b4541be586822d16d141b62088724a0d71c243a450698d8a3ad2833ce4708bd41960fb8372a0c7057c1b950619d36168a82fc17d0932168a82ec5b90b82146a82dc1e32095416602e809ea0af156c7924fa58a2e2a3a720c33d1c811f167d587c51f4941560f283729e0b3c140038f02a0a701ac10f48298dda0dda33ec8290cf93e962e886a31f49414600e80ec9eaf18347ab420981e60822827c40908060dd2826c909120a18a2825c33d004540d60b48a9a8e0f1c1c81a5047837a411c0df49f3860e0c344f95049807e164a823c03d01a941160df81bd007a3c0a1afc40b06be0afa821c6110c1a1c2a81dc421207503be06d80dd1461019603280eea0830104245503f8a1a153a81ec061043540ee160903986be102a81bc6c50c5140d63818628a05717748154fa5816e14bc7d250318d4640c20b4c42302d140ce35d82d4a06302dc152502f82b6108c0e04ffd884606f27c7d0291f1d16661188598851f104c1474579846615e21f8c64b07e13b2e1838eca9fbf11047ef4a59882a296210bc083042d3f6e2ad8ffc9dcf10847734c4780aa311a349c71d0d25085618c82149077016c41d4fb9883e3f6a4ecc05f13b13ebe20b8fae9887109c62141698bba05a2541c233150538fe2088e3e8eeb149432c82cf0ee9363e6c7870d0e223632367c41d1c310af632482bc86cb0d94367418b8c96062a3cbc5e30f2d25f6133897c992b132c64a4f1b808e3c6a353c42b0e6a1aac35385c30ac218a210ac4430d8a0854731429f9f720a7a816c1bf1e9a0352815c1bd037e02a47464f0b84223c2a1f8c4830bc20fc27b0c4271ec140a60658766a04f03343e94407880e0ffc19382c0a04b108c70c4c39887e30e2811c409080207c4160499b85e20bd4054899a9d73104472b422380ce088a357c5e1037d0e3e3578eb8857b00fc15e8200871b0e3c1fa838c8d9f050436742bb8c920aec0fe418b808a062a7b5c4cb1ed5169632285a4a04300cc31d81eaa0370bb40754f4b9e961d227b2c63d1eca406a80fc67b000140760bf81aca03718f435a50198cd61b1a424c65f1091405e0968035013d0ba617480f0a02b001c07a468f80de1a3a809cfe106251e1e16687870ebd404614d8312a01f13343454a59829a2962806c4ab0001166602785990ebd402e3328748a01325344b58ecb85fe250a05ececb0179083e05280fd0a4a083a318c23f0c61400e234846b09a9400630b86b49ff31e0403b482f814a03f405e447d905e1f5423e4fe19d4e1e827e7c669043d3eb610883dd04f13d36734803d15553b4e2ad857e9d13186430686f29c73136426886671d110fc63258777091203440e042a98b8216fc2d042a385520fc41514c2b9c7e0a5c1ae4a598b9e1b9c7f087288f2f10ac39840018f2e3b4c3cb800114b12cce2f18fac9557178c5554a599e9a2a1a503c15b06f10d8620782ff06c127ee5848cc7047231f24edc64d040120762f18e38842f0f7410b827085ef17d43a242f385ee101c17947d382ba3d623b3c4231f9d0e4e2e483931039)) (q (ReplayFast.packedGroup 6 0x1236717863888f7129c30d86130d050e8e1918c3c83e30c9c0f882c2872b23d429688ea872317cc72342f58ad611fa15dc3950721083e34a869905e90206306900080af111c7f0403981ee00e40408057094e12bc6d2812d0262049c5d18d3117ee083c67a83a3057635ba1d1cbf70c120e8a15dcbf705760e8e0e18c6085770e8c3888db6841f00e41658a830f16070c3d18c61202218246d88d6f1f9a111c41b40578cf2123402b84cf0001020612f8d3104c635bc1288cf501ee02042578da5024e2fdc22385788103094467a825f1a62098c6b780571b4a11ec6d987111b6e1cdc6dc405780ae025c0004057826234c40968ba3024e2fdc1078db300ae195401c80f7000202042a08cf505962a0c3c5878f03861e8c3ef8c61202212546d88587057627640dc45418cde150410f862b0c920b246d890110f4619f2888d1110232041c578511197ce0404591510f8afe3d7c2c0510d98c6070c600510b8be61542884c9eb0cf62aca872c5d721c9441e02782310f0d44162ab865d1c89440e0e789268eb3010c3ac4ef5846a3bd2880c23300aa1e1a87fc661044e311c7179020a1cb107c87250fd853207aa87dcba909562e8a874c5d321d13f86083857897170a645c543179fc20c5a87cc69b0b8543de32590daa1eb26143518974a1e710740dc492f8cc619bc13a463b928624d4184896a83df18ec0f742e9925e0ba4499482f988e20bc3b9878aa0932d8c6ec84b11bd9124e066849284c3098415a904888fb13d4016847d1ed11d5e1a8829903d1196632c8756a1e30d446d44a5f94be2992877c229162543b620e90d89bf3283c3518aba8bb7176c5848b3104522c622edc5db048208d463e45db993608ac677457d8bb615f20f7c1ef08fd361e65c8df906a2361a875c13108b943a62be85bd0c0143963a88730a1b7174c71250bd908241b2409c6df0ba21c642ab85e51d82204c40a87f5109a15b439084ed0f81426e1d984489f9f079c65c46eb8cce1272355c6ab0dd61cd22b8c9610dce15c27dfc0671f9d2c5e2f68b169e7b10d485e4c1587ba3efa573c025197128ae20b8a2a8d4f178c353499ba136266a14fc413053d2b8e2138f3c92532ce425a8b58910322045ef8c15059a2f9a440c92921b6337219ec4170e4904760e888808217054419e40fd81f2040c07e810b15cd045e08e811715c51c0e8728d428a23144438150e787461672144c2890d3d26864d090e5023a2bc2872c9a1180d410665a8b3920822d621bac40507fe0dd2871c15b0365438600c800b01a941960ee9064a1bf178c39a4ef388323bca81cc4b91b4932d681c8cb51b5d41960f082c0a09740e459c904189562d0a81cc4b309723672816c5c90b8e2a2a64cd0651e050cf62b1833c97670a6414b8bb298f7178c73480a9205931ce2e585c7153d24460e781cb12212cbe0ee8b2e8c5f0cec22083a4867b0cf43174b2f83be09c2583cdc31bc612cc5a54b038c8e120a381c64720810d0e220870306850d9e1b39038827b0cec09e4aff960e2cbc581822d048a2bfa597cb07049608dc57f4b03960608e46394b07960e2cbc114824115fd2cbe676822b165d2c1e64c8c7b046a2c1a187c6190acd0c1618783049a2b108c4e1ce552096102a4dfc06302712686081810b16950c164e18305134226fa4e1c9f113860c2c4a34929859e0b2c68a430f861e24a286dc2d11aa5422630c860d0dd92af60ee81e315793d2e7988a06835f01740d746af819a1aba55ec6270c2a3d2a440c1cb1101295e5ce829d190d24be0e881cf125d26f62198a5693430bf4180892e9273172c2e485c7157924ae2fb89a10396074448c46cb86ee1b2c414d089105124a64948939061224aa187c30d060e0c3c4de50d7877a245a2c5c5e50b1524f61e1895a92530bfc1818928860b0c1417e893ca19b177462150bd8bda05d40e2507d887a3f8a77dc2fd1df5163e2c787ce9fc70ca47404eeb858a010c7754efb84fe0b525eac1e7128103be07790d6938b05ec10c83aa85d307344ea42e18d721c8c6b340ef887a03bc7f18f0081df10f420e80ef08b50b5e37a8c3b037103be72783b105ae10f485e8ac901ba436c2fa8ebd0e8a1aec37b82e1063603ba170c43d05ae2b2406e8e4f0762107485e8f0121b617d43a28ebd14ca1b3c56786e501ee0ba472a832f14be1b0c36282e120ce102c35c90cf219a2f52174c0f105d20b7c7718efb0e850b5e72783db1e0103be4e28a3f01de27ac83e8a7d14ca10dc16b83390f3a295a86dd0db14f942f685e90d6a1bb386437950678bc6419a86dca6513522b5285ece4f07ca3c02391c723217a299a391c6e10e453f6e2ee8fdaa1b317740df4e4f883a393a86bc1cd15491f4600c83410fa141f651f907d13d543560678159037103b6004800701d903ae00c801301d53b6e7238edaa1a7078c00f8015030e0eba868c345081509ce139827101321a0a7fac5f51fe9433e3698344a19b002c0fc50cb83ce275210dc21b207a01ac0d450c583721b9c0a587b4a15f17840ac90c49f7f05dc8574e3d9c7a3b5a647c23919c9297e4f581e714291c8e36f8a5e8527104c149835106921c8a397cc8f1f7e1cba864c0b51cd1431e2068358a18b03440dd475588221c9a394c7ff0b190d3620a872885431e543aa834d0541430e56c90a1a14228521c7c429071d) (ReplayFast.packedGroup 6 0x14f45d884ef174514f627984f51b4911a66f28bb909e236c20f8c15b1f19003e2b5890903a2003a010c7f70fcd005e2f98740801f235c00b800f08d20ca4310861301963ecc0108e8b21e61ac40f8853d0eb20b0a304c4390c111d0e1e98eaa8c6b10ec18d8e628c67032c15f461b8e9a3af2304c3d30d81003e31086130c6a178c31986350bc6186c00786090c6b3f944848469001e3ecc2f480170a52072c443887f0726224a319c6b50c371d347f344cfa0de11f611582451a3d08ee5e7847d047608fc1138cec88fb18d41148b1088d70f845034017802e11a67f2887a872b0f947dc43918876115a00bc01707ca0cac158c43d08ad094621e8742802f184c30d8017012a0e420dbc1a50b45003e0078251002d003e7f2890910c23ecc007401d883a0ac2007c01708d211ac267839508d211ac26886210c261ad4253861b001e0074342809704da03540db4297853a0a5c6a241b7836e11a46d28de51a86379c5d8863308f90e567f2839484ab0954358414d8b9e155c0a685708c6b335c1168d2a8c4b0f6c72f4545992211be666823319010e561ca890888db0cac1f2845687231a14801425188d611a412840a1863602820dbc8ad002e11b423481b70a8a17843b941b7915a188430981b707223a2c39e8634836f15ac48481b703a2235a0dbc56b1212189446f81cb083a11bc0db888888df22b400b86210c36184c04a90030d0a397436341b7883a15ac48486250396188430986b1002e22b430d8469118236d43638e051c6223ac448873d09ea11bc72381b71775230637286df1182224c0ad846e91bf177485648ad8ad621ee48481cf10f5115e20e845684a3134430d861308d611a412884ce914f0a2c8684861839e072c43048198fd22062411c5f91d0a20523efc3d308b1189630986250dde05a4376478b8d5e3a2c31a471183ce0c2464140218042003c21387108ee7033428a4711819643340b581b88caf0cac1ef845c8c6b1ad45994631885607022bcc5e11f7915066468c7f04622c2a286c74d01dd11be30d861308d611a404a846f09aa0f94342450b88223df223dc4151c9a2582237c09503650e462f18e46862f408c77342698a5a0e4a133c7ef0b4d098e2a4868281f703ec0808aea84bf2bcc0868b7a84b30c6c73542559c3e1aca128c0990d09005e00b88de841b08fc1138d10830f17c42cf40b987c23bca050c43b1dc100be31a90fc802f11a4017801708f61e2a00bc47b002d027e14c902080730a6487f401788d20284017809f044a15e425380170956098c09681310ee600e465a82c3114d005e00b802f182202e412f8dfc817302846fd8017182211a46d7802f013e08942bc84a70c42186c36382c9017203dc0968bb7030e1dcc016829b09ea3444330882e830f089412c825504a236246a78cbb13b240843c187a3088e0c4205cc54d0aa217541c84017802e15e40939050814315e425380a1025a143410640a18142142c253846d08de170c885846d0142142c237809f0af202e42e18021002e024c093847b0bea061c63340b9814200bc2bc84a708d611a433c84ab21f602e43b9826388d215442a08db88173142c01784ab1c8e15e423480b91b661cf46dc40b988d202e40938bf704bf149447a40b9822621ea050c0a1094e0832050c6210c261ac474586b4805f027c112857908d611a46ce802f19fe096412a825104ba35dc69d8cad1b9e12d46e180a1094e11ac2bc809f005e33fc12e8dcf08d2367425a80b91b8508362a985411235028607b812d1752111c14b83170c61015e32d8058805f11ac2348d9d094e186c309802f1b8612d43418dce805f11ac2bc84a7005e049c050402f88d611a46ce8057195a00cc04f82250af2003c00e8c01005e35dc134826f1a76373c54187891d4e18c44118ba9051a0a6409680d50a1a3742017c46b1802015402b8cad013e08942bc84a7002e003c1068d3b026209b404e8dcf0cae097c0d08c33005e1dfc079820b00f60b446eb8dd30e6e376212fc46b221908362358c0100ae32b42bc82cb115a0834083887a841b0ec4235812d1752111c14b88d71cbe229a02bc46b08d2367404f857904c6099c12f8d771b9e34ec25a8dc300ae0832344c4411871083623584691b3a027c2bc82671b9e12d46e184a7017311ac050cdd90a82154202bc12700ae300204fc00f0172005c3098579094e028404f81fd205207fa05cc4a70c36184c235820d01721a246e740b988d6083465684691b3a00cc00780170af2129c04f80f7096a370c80b8131024e2ea469d80b9180108360078017094e15e404f8469041a1c443b9c78b0262353c2558d30841b129c30d86130d12003c00b8579094e027c07b846b08d21e2c80b81270fbe083425590fb194a2fdc01580b9814a0a5c05c8630841b11a46d78cbb176e304401980a5052e083405cc7830ee602e23efc579001e005c253809f08d21e2c09380a10fbe32ec11d8d89034a319a65ac46b08d2276425590fb053636c24ecccbb053237ea41bc29717711f7e255823f19491e2e3c58da50956378a3c5c4af095236ba388c4a70c36184c34446999baa12b46da467d9a6212b469d457988d211ac2bc847b196919562fa85c283df00cc0f746098a1a39a22bcc46908d6129c30d861320961a0c5ac456b8bb20e422a0c46d08de17ec24ac5fd0b85)))) (q (q (ReplayFast.packedGroup 6 0x2254446904d056e0cb435988a30886276447388b91502079c3778cce911b074446940f590ee0c8445586150c460c9c35988f111a6187400a8627003603d407181c903a2239c446904d1fd61bbc5408c1c91cf2ee430a86230d66239c28cc0cd0a310296052802a8f1710ac3c548cf823a233a267c61d044a18540ee81df0d0a133a473c8a3120a239c0e88fb311a539b620b8fab0d463b1a267c4cf20de320411c8ccc9cd7108409e48fd8bb2003400d81bd11fa2dca43bc87714f607344694ced888633b2638c3c9193d1316211815b098a1d9a131c42304c5142e1e3850a83eb07d46384e4f82c23a52726c58521cd177e2ef87349c8f3d447f887409c6b3a6c13c472b8e561692717c26b1eb93886017829920251a6e05685030d351ba62ee855b0b862aac73488f5108e2e6c374849b0b3914162fa855b0a0a3f6a708c5cb0dc221043e74b9b8856437a571d031102922f62fa8e10852f0a5c5cd42f5a0522b8a0f1c1e3117900c601882f49c2305fc85d4067809e019a3a1c4390e8534ae2e98e7a96f709b480746ab8bbe1aaa592c63f1e31211e28388469457130c7bd42a188260a82149c29d05250fd638c8a2a85a70fd41694aef83be434a30dc3e320c5117e2fa841f087a1d3422f861a8c671d2c5bd437385f6228c0f188a305f622f20f1c1e103c61ad4860426387c60dca0f5c4270c6502f630e861504c500ae01580bd03d51ad657783ff1a2234ac311861508823a2c35786b5164a025c44a4b258bc61cd430a8627164a43741f44dfd9a22234a2a2c68503be15145978ce5045a357a597c227047e347a577c22507fe344469586230c2a189c57785e31d161abc35a8735164a1bcc70c83ee812f187430a8fb1012e2cba3c5cd2b0c4618543c54d2b90ee34447b180f710e534561d98339218d344621e88b299db17cc3a34c4b8ace312a439c87303a2073c4344873919e073443945198a8e14621b9c1e303ba0dca55ec5cf0dbe42f21b9c37302c62af204bc0970d05335e37885d31c4132d62f986f098cf0ce48354c2f86a62222167c2d1059e336a318c5e30c61097e469825f10ed308645588a305fe234a5e7c27f1cd929ee21e8a7a9773239c4514b278a921bc2577c1dd03be243611d82250d3d239e48686a311cd1a7e30e86150d0914ee34f86e10a7529ee20e8e548a83150453d8ce304562c9a119cc79046632ea2a2c1df03ba1512540c8b90dc2243253dc23d044e2c6a4b9c973165a067457c4973833e066c6174193832606540cd8c2083272be40c98afa87ef214c42b87990f9a42ac1fb844891fb109c06a45198baa146245ec6230c2a387c21386b120c9097e18688a281f703ec12f48b388563952262c00d0036131406a469f917a1b9447e453b8dbe22ca08bc4030d3d043e4b980fd8a7614c44bb40f981f203f408b8aef021e2dda53bcd8b0e1e3812539d0f512852926492853313651f862fb87e1135d27f629689768e6305d41dc86fd086a38d21bbc33b07ae0dda2d8c4f90b6215ba06cc0d9043b29f410e81d114dd036606c895f043a0734537447d85fe3b5a06cc0d913320adc4fe85d9043a29bc7b185f315023c3c1e7854714ea1adc7d586a31b16214c1f487e902d229cc53d40d9856e27f42ec847d14f638643e9815d204e10ac05a8a75150229dc2e88fab0d46137442987e909fa13fc294847101b111f67f58a491772401a10ecc6712be1cc47d9847d0d9e29ec10e88c71fca1d3453e8a81179e032c4758329205204ec52485291907258473c8ec0979f2a0453a89fd179e0e4a633cfe5039e29f24e8c43b063e388a10ec21d08fb26640e381cb12be3f1c53e421d9c9e087423e81a716c511f672786cf14f60f8452486e515560d9635c8e0c843b393c3678a7b07c2292437283e513a20ec420e821d155606f48798a810bb217844b08a7d10a2073c3b0895f0e2e032c12282d718cd087672786cf14f60f8452486e507ca274420e8e0d0d722ccc74486450eb21a1410e86b91c22091466a421d8f2e0d946628245047a11f46af8ea10439319e53a89fd15021adc3518cd088bf117c3a247018e0a1c043144c398be61d3c21e8744979f14b453b4bb98e961d3c2f98a8114de258442987e9039a257c2ec82b713fa29ce2e785ff0a52151c2a48a7714ea29cc26e86a308e613da5dbc5f50e812ec62f890048e6317bc53b44258e9610943984b7b8be6175c3a2845f0e8d2c4637083c721791df63fb877c8d2b012c080819f00ed19ae04780850045019e118875e807b019c80d400f815200f4007445f8cd61ccc34a845e95e717c47c04aeb82463c0a541c0410a22122c3258734908f1a5c05684e4801f003c4234a07801e416a4e1c00f138527660078d148e0f003c383499b801e40aa496c00f133524260078f608d4f003c3534161801e058247ac00f1d19209e00788268183003c06048eb801e3e3a46fc00f1ded1ba600786e89037003c40d445f801e117a314c00f0c51008e0078022809b01340cc80768cb3118c32c48d79d3a185c27248c1824e4162456c9cf039e24b2449c5570ae3173c2b8489180761212444ca6913f21a8c52d48878cd2097483b487f8dca07b243dc12d20fd027601b805f03420272430c43d21311dce204840306e5188600780c71f09184e1848a088ad7002c795453d801e0d0c81b446988d2) (q (ReplayFast.packedGroup 6 0x182630488c31f5622622dac71f0e3217b423384650b6a24e443987c110ba1fcc42581750c5222d420a88c5003a0ca46fc87268b6b1c042da450d911e1c042f0850d204e3ecc0668e3b1cd2231c485865d0b6b23e42da88b6918f179443988bb83a2236a439c1d111751436447850d10e6231c36781cf03a221aa432c86710c9231e43988c7039e21f2463c5e50a2e073c43885b510c922ee46685b5116121ce38088751216197443988f90b6a145c45b48738e021b3c0e688d090cf173c439465d8e0217ac47745b58e32118423384650b9e1b9c2da450d911e1434463458b88c2119c23285c70cb914363678aab029614342f2846108ce118c47d85c70ade1fcc3fa87ff102a162c76086fd1176219c469c3db1f711436380850d10e9231e45981d111a9223e463888e903317e440c84f8919f1a8c27f48958b92172c44a48c7839622ca45dc53311e5047608e8f588c8f10ac2f18a830c6201140c5848b0c8e2e6a45cc14b0af122ce38089068cd71c0433588d0915f08141c648ab88c2119c23288aa8e031c04803462188ce118c31048ab8b9a008627c80210add22564768fb310f918a623084670c51221647186cf11091db62eb87510c011c06380876c90bb119c231885c8e031c0444a88e8912f225c0b4889e90f33d243a58a048e031c042a381cd10f122962ea8fff0bfd228e2f88f34913720cc2d14895912a3c44294846108ca0adc7b188a5121e3eac35185d11ed92256788852908c2119443c8f63121e17440e9888f1fd622ec3e788530fd213dc27c86a3016a3a44452488d893a127c3068007090d21de2438d2a90e7118423389610fbb1b9c76f46218c421f7232ec65d0add0dce221837285db0bb41d7486986760f5c7ef485d8c4220042c6481b90a61fa427f452788c6119429785268f17220c7d488cc8edb1d3c46a47078bb217fa380c5d51e1d1ba63e0908a8d6b175474946a782ba23ea34fc7090b4519ee2e888e88cd7118423386df0b9e3b7c75c46338bb215242ff46238b9e188a314c6df0b9e15b2313c44106e5188e230846708ca1c6436f85b59c8616d2119c4191dd9083610682328c431194233876c8c3b10fc7fd43c3877a0f0c1dc89928c2b256c0e78a6c86fb09cc1be80b2852f2ecc14b4603829e09ca2dec42b18f5160614380b28acb1594596822b192d159611482351609151600a816b0186436229ec4051cb114ee7458ab101022cca262c05d017a21ea252c2cb00aa081a006c00d1c9d122600686e888bf003422f400f801a003a1f7c00d0cd50fb6006870086e700343194273801a1882131c00d0a79097e0068eda83c7003483341e1801a1c1a0efc00d1335077600686a682c300340b0411d801a23d2060c00d018103d600688ea817b00344844023801a206a00dc00d0c510056011800d80360054006822514f60fbc05e81e1027a006c00a800d044a29ec21183ee817b006c53d8015001a08941f64015802a006e07a81df001a07744864015801a089434f800d03ba077c07a801b017a2c0400a811d012a237433d8d4e823b03d40f184c4803729ec469401594f6005405e88d2802b1854313801b0dde0054006822501ea18740f081dd11b222bc08e84a5111a32340f385651135047600a801b11b2185431386ef111a003407a81df03ba3234671822d1ab9006e6fe8015801a089407a81df03ba005434f8b00802b04740d384450036003411280150ea617cc2ec8b730bfe04b480b854311f904760d38aaa817b00341848372812f08f458e401f84622c3200dc00d044a03d430e86150a89003635a801b01ea07840ee825f04c607ac311861d0c2a003400a801f0d66025c2a48547090e2ee474e8d331a7a000425580bd1ab5025e788801f84be29ec08e401b84be225453d811d01ea07840ee826303d629ec0ef800d002a006c2ec85f31842110c17889d905de025c1f4801f04ea02f43018f2704e5007e2f985d9001a007c09081271c6e180c79482738e6e2bba131ca7b10b9097e44a85bd14f603d430e861503be078431381dd03c61ad4139875304c60f742ec86ef0b0214ec2448c2104be110c43b8f4305dd122630a86230d6603d430e800d002a35845dc88c70f163c9c2a18e2d0d06122474e8d5d1a6a12ac69f478b83be03d4671861d002a007c313818f0e16315c1c28d648b7b1e2c2de86150c4e098c377905702ba29ec07a861d03be005400f81dd04e60f742c0818f10e6024c0d545bd8c2a189c13186ef01ea188c0ee853b03c61acc70a8cd51146359a2c0c5d90c2a005400f87d302ba415c2c08583031e16f40d585ff01321dc242ecf0d10d2072442e48a385320dca35ac0f50d6a22ca446c6e1115d222e2ec8f2690ef03d40ef81dd012609d405e813a8a4727ec267c4cf1a3608ac5b244cf848a08b458c411d919e04740e4888a85a3108c35740f591ce0b4443b80f50656133c44a42d190ee03d419486150c46223435988a3064622ac478861d0d8e0774098812502560b4445c88e7120a148c709829d19a5241660f829d17ad239e47380f4917321dc095812501ea22e45bf88e788a6113472a48b990ee03d419188ab01c623c2168c1df03ba32e445c829d16ee2ed41688b92917337c468382d11811223668880f591a603d40e8890481eb3d8c43b86230c3a185400681e1002a189c0ee801b01ea) (ReplayFast.packedGroup 6 0x22de29c8a2e869b39941a648a981ba22a245ac42d085e2512459c5511bd922c633385a291571c241d548a981b6288a450c5a10b3a05f47bc489f8c861a0a44ec53301fa2aba03cc28100f1226686b8918912f0f3c49e48858c1a184430783451d91220e21381bc8d531aa43bc8b9a878722141e18882910b0f0c44248958306060400a488f81ba28d2442c3cf078e2642441c9970796291243ecf1d14aa1b7c527487590ea3f6a327c5b90c9d11867698f1708c121d67af905685b71834332848b09a9011e16d804709a921ce2998539156d05ae004816a90e3030c433c17d10cd033e06180ce90df14cc29c8a8890db05f4778486b9ea23fc4430486782f20052408c1cf102221960e5892490c7072c48a48119022182c43183e102161d9c061801502fa1c02431c811057220440e786cf12f6073c4c281cf12ae073c70f885d10bf27f44ba485d92c221543fd85e91d8120860bc814f0359206e46f840a903300541f78ff68bcf179c2968ec0902307443fc48098bce14b464147f9839e25aa3f6c52d12c90a1615f82c30c7a0a123f3c0c3016616ec70e47e3876e319a0f8c42703e1025e04b8c808f17276c15e8b9a8efb1b9438b40cf819e0052368c6d1028a159a1cfc39f0da642723b7c5d51fb918a63148fe50edd1dde05a829e8edf25fc0e68aa089f311cc27c475d884e4352394c3e5065d1aae0688e7081730c6c05c467b8cf61aaa159c2ab0566102a380c15b0359182e0ac80cf21e505260a480148383070430546ab83822022353c1c1104119ee0e0875c8cd71f6c3ad8b728543213438c82a11da9197619c89bc8c532b540e7897e8a171b842854623a13e0052310c6e70b9e3e4a304caab001e39a22dac43907b2115a2b7c41f1fad149e3a980ee811b023460a8083002914367248d1489ff19941fdc4670d090fce284864687e310ac1fd83f107e618c227bc17d1cd2034606280d1002912261398e6888cf18fc31e8b9a88cb056c085876704e605f4231c07d035511862ee8e2487f701143bb8f8717350fce2888b9a838322cc1fd85c711f60fec2e488e90382156c1fd85c507e6118421586ab0bea170c27084df07da1222230c8bb039e22521fdc3f3121e07042f1845f03a207040e58aab029639a4215846108ce1194441878b1c32053c2b787f30bd2073c3e0886b156209cc323817d0c122b7a0e0c1c1120109a62f3826887e722cc2e5871908ce11942f481d10f7e21540e783f30396188c3e783fb119a05a445843fb9f6622147d58897219a23ea1f9c1d10bd221ac311841d039621c470c885e83af3eac17f8e3c8383223c380850d07e6075c1fd887503823ea427b41c18e0223940e087ed11de17ac06e85268383178c380846108ca1f8c3f98463038216d2231c70108c2119c0a5815d0ade23e21fdc88f0a1a0fcc0eb846315560fec2f2846108ce052c0ae84f711c615bc3fa88150c5217e2231c88f0a1a0fcc1fd85e503ae118423285390b9239a405a881887f7075c436865d1556052c0ae8871219222aa0ebc4ff0cf6118c1fd86210bca075c436865d08c211942fc8393102a19ac43141d78bca19ec230846503ae232c29c85f90726205444e866b8fca109c7f784f88c430fec23184ff0cf61c0443a88e50e02234433588f90bba070431086a31d1e2282310c46108ca206c3aa41c18e0202d405b81c1084e22821fdc46309fe19ec380846108ca43cc05a862110ea23941fd85b58b6a13e21fdc7010d9e0fec47c462188c643cc36784ff0cf61c6431081cf10da204c32ec52d10dd18a629988e08c43179405a846108ce119443888e30a721dbc27c45b58a5e23ba231c4ff08c6056c0ae886510e1118e0ad815d0e02073c23188f889ff21f438081cf12150fce286888f0e020fcc3678fa91d1e1f4c27f867b11da172448544ff816a1c04230846708ca16d448588e511421c642f686a30f821f8c27f45b5816a119c23285e511761c640e887c10fc619722c5c17702f609ca27bc701113223e42e688e488c7219c45b43fb8fce1fdc31443f3911e1434230846708c617b42da8621113221cc39486a70efa23b41f990f3016a0fec2c688010fca204447b43fba1e605b40ba88c9003a0f6c09581a887e7118423384650296056c2b7858b117e1fe43fe83f307f61fa43b1885d0dca22ac27b829d06b51df6310889908c2119c7348aab0c8e052c301856f0efa1fca353c50d111e16d447f86a715551df62f6846708c611943ff87c10c121632394c5b50e5223fc745889e8e53188444c85b50bda118423384630efa39a455586470296180c2b7858b0c121ca43f9477d88c2119c45480f50652032c00e813321e6232406b814b1e7a1df42b748738a1a223c31088731133171c2e488e290e7223c28686210b6a064443987f3117611842338aab029615bc0e8878a90e718842da85ed08ce118c23287ff0f82163444c887303a2232a44cce69117521ce4398aab117521ce05a814b0c061824323885d115623fa42ec52d11ed182623084630c1118862da85ed0e021184233846308ca242c47c88e51cd22aac32385cd0c06052c2b787f30ffe1f042c6860995c2070c0348ada8b6b17b4380846108ce119438c85b51c761d9c81485c5016a1f04310885d0fc6212c37b816d02ea182432e81d11142233c472465d88c2119444e88cf1195))) (q (q (ReplayFast.packedGroup 6 0x9fc17f842f0ba21c6420781d70eaa39b442588530f7a1e641a4836102e6299227cc07d00290b6619d880282e702d43b340a79d16029a0a0c4411d561b043378748814f13f456480a70862285420785e31cd22aac06380bf1c763ea405a814b0c062994567807d01d20f1c372893d028229f468a87a50f561e9c3d887e90f921cc427c891515aa2acc4f5886712ed050673485e31c761c045558603142a050417d8309042e27aa0a0c5e31c762994555814b0862285420784490f921e9c1ae8a5f07ba0502053ca15147e09fc17f842f1592137420789030bc639a45558e3b1f5202d40a5860314ca2b3c2f780e300921734372898d14fa345419c87a50f5a1ef43bd879b014e1fac2d9871b0e3a071416c857302e61af423b498d8bc638ec5328fa9159e1b941e38aab029639a405a8a15147e0bfc23e8f9d0f921a843fa8b9b1c3642fc74486c70dba2b524bbc21311a125960498321026505460a8815f002925262f18e3b1f5224f65998f9f0f2d0f361e689ca89fb26e47f284fc9277036c06e898c9273174c7b3492f89fa3f1c4dc491d8aae392a374c5570dd113ae83a84eb1efd245618483cd089113f64dc84fd056e2472274c5ed0aae13a227ec9af122a26e44c585d9134610c435184110ba23eac42888530f521fa44d984dd1e2214a427e80b5037e2dcc211814b132a1b841e38c2a923b3c4c4924915922a26e227cc5cd09ba14ac27c49198cd215c248acf631375243e218833907e924063a689008c13433c3a44141955639a4190868901d2182413981411e151cd62e88f968d5b100c14390468a03140485480ed04b107860f08748885310a4356863f0e69243674e837b137d242e3368e9b05e523ee21380788f3b1e7447d49098dfa3842483c0ab01a922de45b8948920b11043a49033075d240621e80ff045d23fe20e8e3091fb212c7c5885091f31e641534307860e26123dfc30d201113a627487be90c71f0426e8a968a7737e4569422f883a10f43a68b33155639a47618fb90a763d14117825108163c547e1477390fa1ae43a98e0c85570aac3b947e18652115a3e8c2870d6116d619585b485230a443de474381ca1d0a0f5c40f081a24ea072c1d10396039422f89a281cb072c07281d1134503960e785e90396039440888f310be0e4c49340e5839617a407281eb0fc226ec1c9898a8d6310fc77642bf884e032c18e8e530d62109c14080cb057d151607380e90029083e19187d083d71074191828101961ed403c81eb113a083c879814103e603a42a247d1850222720abc41d21da055c13947b581960d7a072c0e50e87072c4d742d599161f3a072c0e510c623b4072845f102223e447680e508be07544c280e5102207544a1826912ed08364c5826913650396072816b8396263a072c8ed08be23b40e5843d01ca05ac474886b137623a410686b71332261c4c583c1040a23f2106c8e9083a0ca4065845721e60da4142820d130d05ae47681cb01ca10dc4dd85c90e3226644ca841506720ee43e786e10f6a212c0a587bd21e609fc065898a81cb10f438486dd0e8626ec2e487190d7610dc20e8995082a1f3c370884b10a21e6c3d4876105aa1f444c5827f0f7a0cdc20580e50d3a0a2c87990ed02d50b564ca8329019616d422b90f3130e22741d8814b04fa0d7438b823f045a0b523a1c8e90e8523f635182fd19de348c22a8ce091f710cc1028efa90c7073c43148f993762494421898a91ef17dc780886491eb0a9c05a90f291e7073c48945398a72253244ec41d019607ac77590f288bf178c22f42cf913a0b3c5f282cd17b91d0e21e83d30e861b04337c66f20a523ae4c58fab137523a61958e22913b351c68482cb181521ce3a6907c90bf14e4492478b90de23a2262c4c51e650c3647580f706191a3e3479072821f2274087436f90e6217a1b1c36f06c51c0601f878a8cf70f8438041f187c607c227bc17909ed08ce21c82328c6f0c6c77940318c6e00c21afce5f050210ec18d841b06bd0a4e38c829287eb0f1c1fa43f7881e0fda0f1c42b03c514ce05980148a5b26ac299891c88f32a442968a9688ef11e423b867a91e3081467748ef87660ce4862447d881e11f2476c1d111d9075e20881d691db072c4d148eb944e0c0450048e98fda258a144c4e305110c36765830d13e918c61008043007e18c2473c7e70ca923966c78dfe91c7356468c822719891f7e21c87de91c317d47628e468d1f1a3c7b983990b4523761228c909037433c40d457188ce1a0a124c5550ae108c612482311a3d236e124823d199904165f3810516451a1624b868491b3165c32a42f7a0320bda3a1c7090e851a7e0bf869e91ab18f48414497892e19942d146dd8bea1b722bed05d0af915fe01d80370afd09e674d827891a3126403848cf9d36329c1d548cd89a2135c0208681091509e644f866704f1227e13c889f04e1232e13a892f1d2d232639b85a2841b08346438cdd045a353a447c0db111d231e20587e7219e1682462cce51abe08b4648456599721594595822b19d1159612090ee858b15941628241046a31e22b2c56519d5096618d828108363ce412c48c38b6e16fc28d41158c1a0452107c43b0502106c12c82bf041e1ac245fcc3f058522ee2e585c91361192684381b8858b159458a42bf858a192415f47e7a172102a141c2830fcd) (ReplayFast.packedGroup 6 0xfac351817518d10936493891302d2248420b8e5710aa1fec5248ec082d710f41f08e5b02d6056c1ce90f282d7073c0b5816912f505ae21e8e5b07c2106407f856902b605ac19d82d9027a00a4365824d1f0505ae28b815b21e6429c05a81cf01fe29cc35b8569087a396c17d83e10e2a250c20b872710a61e6415181e5054a0de4844841904fa09fc205816b13a23cc4110884503f624d238ac0ff0e07073c4c24701849a0e9a07fc1d1039603fc40e89a282cb0f8c211833b182a1f447cd8165002909a61eb82688dab1b7c56346c580823d7a33fc33b1f361f440a841fda12e07f47a543718ece145c87090a7031d0b1e1b882c68c471b14382886085cb0b9410c862288df23142378b2f118914b62588dce820b26840828702894f129c46d8b68894f357c46e8b2884632dd41188c8f1abd021e109808700e103f62fb84a701fa22ca00dc67f0d02006a275c85f0a59039607283bd11da073c0e580ff0daa219420c8c3d06520bec7d98169027a09f445d85e513761c644c589af136a105c1c986a30aae1b7c2758fa48dab072c47680ff039e161c0c486d5087a23a44cc81750dfa31b47f88c4d040a261a36ac5870312248c48b892702d21bf44908c6d0dbe410c3d78c6a81ff10f43a680fe8d3b24ec48f453188321f7a17bc531152d039607282f7077a072c0e7897f0d3a0ca479789b68d3b072c21b8419136e0f8434e8a1315ae1c6428b815b0ece2afc05a86d48d3b072c5f189b681cb0bdc1de869d0e02139c07283e10d8d1c060e784e701ca0f847dc8811086e10640ad8767016a26144a187190dab09fc7d584170d460a9a34ec2f70d3a073c1f0851712ea1b1e085815b0ece02fc063827310ce01f40d4469d85ee23dc7d987428b1f022427c4539801e06c2153c84b10a61ef43cc833720aa0a9a09bc1370f6e04ea267c2d10a2e24aa17bc2f703a22a8421186af08ca1d0a1f5c1cb136d0bde2fb8629125620743a982f6877b05ac50e43458a7222da134c33b0846056c3b3858b0e0105ae0b58269068a0f840ad90f3087a115c1cec12b21c50d160e7894c8567056c1f0841908720cec00e82b3005109a61a2816b03a2073c4a384230d5e40a451089f104d2288a1a2c16b068a2f8c521434582d6074440e8a2885ef20443df83311ab10a862e585c714750a5630c9080851727e452d8fab14d1094636a8344849709a44cf4245877a1bf455e42438826052c1a588f484831b8438a883d107e1ffc426858e847310dc79d422b8672104c3e4822b0f4e42da11bc7310f764242116c41d05ad08ae38c87c70f921ef44268294829302240d38148800b08ac7d9800484572a94532822b06922b62115c00505f60f1c218847b159e24f481389b88453173c37440a7814e2c2c665823918fd087e15087c88333100464e400b8016001c0c740a7814e08b41228b1a814f34741158b66800b0d24053832906460cac35b90c304a227ac0cc852102560494098800503f6325452f90c30d6e2e3465c8ca909e22b02002c521170a40f436e8a5f000907ee0fd821f048608a468d421f998e08dc63e41fb9b26326c1168cee8333029c194832b03f6309412883490d6e430c19185db0cd2414c612834921861adc52f8c9b161231140cc81b1125d07ee1288349014e0ca486186b706560c8c4f5824103f607e43068007043e08d64948235046e092c58c42359a3608d45b2424185160bdc120824316c90bde59882451b250a2e64d8cc704962c22128c349014e0ca486186b7087a0cac191845514be0a2c6128251024a04c40028fd505ee183c83d4251887a2c2483d86110c1a183c36382511faa1c2c1ce83db188a065427e428b8692029c19483230656115452f89eb089e430c35b828b0a4204ac0928131000a3b141f581a721e50a2e21e84cf0d3a148c0fd81f90c1a183c00486c705163c54128469d9ee60aec128869d1ddd133e83c84cf13f607ec0fc86110c1e002400588a6814f029c49ec1c9154924a66c98b31047233ba485c929169523ee022848691df09fc73648af80124052193c3270d6d20e63918d988f572a9451f830313d51d962ab8765162d1d5625480008e3b01ac0d8471b8dba21a445e8e890ef21b1a380c1a90abf024c852434192163a720a9c34102a6157a35ecce51fe235a21a4c34912022a92337c0931c6518c671c806d09a10d261a48ab115810f361e383cc8b673d4c1d743618856178c7da86308693111427381c9014d0c7658b8ebb1e790afe26e8a30842b0c74140821505e9098e1eb82d8814f029c5604215884e1d7406581b912ca053c2a2418d8b1606a2053c0a7154905ce37e83c102ea2c5c73988ae814f13f4053817306920634131831d0502085417a418d8d42063453e8ad90ba20afa0c6ca3f085e2b640c689eb060643348148acf14ca0f1423d418d87ba0c9c56c85d1031a20fc426906d0f9e1b5c18b8a64842b024c193821486932b642e8875510a21d8456c85d1031a29f415fd0cd084e40a40658acf11de29920c6c75318864334814818d159e0d245324263884e40a415f88fb0196187c41c81b8842b08541ee82111f5a0c6444f868104c50d2637b8c2282e7029c86186b709fa28540b9843115b2174420787530eaa215c3e6891513d60c846b184471b2e0f741f18a7d121e29920b9ca15147e029c56c90c309fa)) (q (ReplayFast.packedGroup 6 0x290a270c43d0cfe073c74380f5102218a470f86cf0bca03d44ba893512f6155c0b984e101b20acc4ab467f81ea1c0a32ec5e90c9300842fb8f01004221922f5c021049626522f4cfb301c908be117853c8b9319a41d545c78a9e13622d8c79d076a19722d7c6f5187606ea2a5c8671fd2005207fc41301fd090e3f8849f041b01a409940ff8dce1a8c1a640e581ea072c3a189b7039603d4072820d132a03d40e5859105aa03fc2bc420d839603d44d780f5039616bc2a5820c81cb03d40e580e5132a072c07a89af0a9616bc20a87190b2215e40e580f5131e23ac4c58437067a1b84425885110a609fc35189990f521e643de85b504863f4c4c3454b8b5e03d40e58579219a032c879814b0a9516be07a81cb0b2226ea07fc7b501fd1646480857981ea23b22a5c893136914461f381b289d71cdc2d044d38e6e2282181c5e510450bd620683031f3103d601085f709a60ca420d84eb01ea3ecc06590290372182c099813b029e152c21e8e8705ea237c0348047117e0a145cc82c289d7008443984d3804217dc74590291d1e07443b941778b9e05da267c3d70cfd11862f58590881f0f2c3be43fb8b9e24721cfc5cf1ee90df6194889c8033004400c42f7881a134a107c7b5041d0b6e27584fc85ab22ec27e4251877a286a072c34701c9051e0a38250852f17742304249884e1922117c409073d063633882da803300641be4053852e32e2010c0210d9e014a07ec6e105a9028e53b8e0680a7014c50780530146073c4a140a380a600847d980a3045e286450488091415028e2078053839e06344bd81cf0146133c12585e90042107407e818d00a60fec4b088510f52092487a82f70bc242bc7388935037a03141f2814f1031092637386b9083a381435b85f50bc239c40de85070296092442c43fb849606344ab40538c52014c4ab40a3839e133c0c6898480a7171c2ab88931906052c0518052872b0e541fd445b887a1d3422d44cf80420e541258021031a03f42fb83fb9cd22aac2f1874d1f7215bc59981a71d12144481f83fb09b103f60e780fc821f171c2f284ce81fb000412580fd031a255c2f4810f130903f6010818d0e9a03f2087c10f1905014e029897489f313e429cca5705362e2a27cccbd106e3542274cc3b0a4206ca236c53903650636274822f049600840c686b9087a3ecc23686b709f23fb442887a905ee277c64289e489f31adc12586b9111231dc53042f78dc2105c0f383c905ee0d5c06c833707b63f7a274c24b004208bc53486b9087a11b41168ad30dca33040f389ee87271b94569418d845e06342e484e70042092c35b84e90bd210f423686b9045a13e435183930af2279437085ad83ce333a2bcc6a30dce028c667855703ce27a227ccad715a627bc37282370792079c06c83db193d13a6117818d0b92139c12585e914d20a2c531839310a221543fb8a610e321b7c27440a39f56212c38c80a309f106360108fb3045e2afc0108fb3049615e455d80211f6608dc06c801d07b62b14449814b21e604ac0c645799f66296a117c021049608ba2bac13f031d138637285c90e323fb447e8c82804307440108a00853f0f240f3830b053d11e62398a868043074401087f8826b073c4b14021804215d438f81350d6e1c7c2fb87530d463822010c1d1004215d409a85f70af100862ba847903a204d47d48aab1cd213840a580b5004200022bac1d1026a2a4211bc6e5077208da23cc24b026a07442ba85f708f215e635b87530a1a382223cc1d11f522a7412581d11556052c09a85e914a611e42e485f9102a1fd485f8aa08043008454e457594962a4c5468fa9155639a48168a8b02961b9485f87f30ffa1ec43b187311fa629ac4e9858b0cdd037606e8a988a6b073c4b34515839e25b2286c6a315510bde20981e705ed08f611f823d169913fe0bf8e3289f31f747d544e1955639a4301807d1e9a02fc433814f1f52191c82f88190932134426a8aeb09fe096c46840218b9214d423984e1102a17e42d785ad004113863f287f50b61137e28684d288c7054c0ae8f590b16118c13944d3885a426a249c6a315ad11c61e4835685ef0ed485b413583a204d43fc41778dce258476e8574826b2ac481381d118e617a42bc814f029642bc06685e1049604d45548a9d02ee294c373896110a21fdc27c857508e2124c28a84e109be0054359807d00d218f426982f7000113e681381d110ba2a720bbc52919061c5209ac1d10bd21abc2018579029e42bc55880cd204e04d429487151552320c54e41358c5a13e409a415382ee054a1e2c3c50e2116360e1858c8e2b092c529445b88b21ca422d45e79afe0a6469342a194760a8441144cf8bf23dc485f440f849627e2156c70907ba0ab21f5c78b0bf10e761258956867b0ee448442a592c210cc19c8bce84d30bfc285424b81fe171c2e4824b04d205a416881cb039e2482134c1cb02d226b2125c0ff0b8a38ea0b5c40f122903fe0e581d101fe05ac1348989134a133c125899c84d307440b58169153a07440b584cf0bd209a4500847905490b6673b8b16854b105c57185f884d305ac07f81d1039e25b41348a7103a2133c54981cf12da05a454f82a5162e39d440b85e715310a962328aa2849b210419e416b81fe072c2f481cf068e05ac072824d07463ecc35b8743031226ec4c58999135e) (ReplayFast.packedGroup 6 0x17c7f280e5039a017c7f580b714a5039602f8feb016e255a05dc02105ea07c202fc021016e017c128894b004220745208169146e1b7c38c8e3b0b8a145c5168767016a17b40e68a250176287c18e8765162e0424400900b109a039205dc3e102d220740ad842305660cec0148439003a098c365870080bf008402f80bb0d9e2b3a05dc05f016e02ec07a81cd027b00840b4897881eb008481a40bb804208f4528405f816e161c02f80bb01ea04f41a283710cf60b4a09ec021016e02ec07a813d05a620740e5898281eb00844aa80f5148d04f6010833c8177017c05b81f70176092420e801d065e085c28b833b04661d9c30d890681771c7c2b4823d0846056c19d813d07ae20a430f80bb0ecd092601089ff12d22944180827f0dbe337a0fbc021016e092420e824b003a0f6c7dc8a67065e056c11981f7005109260f8823d0846056c19d813d07ae00a428b880303ef1d9c0fb890683e30084553881d14a1017e0108569016e0abc38f81f1068a0b4c21e860b1d0e0d640ad83e11cb61d9c10d8249056a030c19f8a0708d606b4376805f0c7e2bfc49980f511590d660108a4702e6272a1a2c1cd004209144ae41f180421c7c2b4844114ca109c0ad833b07ae0ddc0f886cb074e422482986c0855f008405b82af0572299c4c182b303950abe01080b7055e0b4c19ec23d103a0bd60e6898285a700844b480f514d90abe05b8135084e08f40ad87671cd60f5c1578028847b00840e68954842f008453241e392c221443d486e71a2a215c3e682f5082a11ec1ae82fb03ca24d410b895e816f02dc0e6823c816f0b4c2f985d9047a02dc19e8e8f0fa63c3c22283310f7e10c42f684150e3e1b841e3850b1c7e11242d48a730f8e1f2c452850903c61ffc3b08d310e2e12ac2c6433d847a0b4c2ec80b7086225ec1e38445112611ec0a588830f7d0b4e11e80b70042111438f875302f703bc4c040618fa638640ae815301a205ec0d5806103310a4e08c8af4847b0a4c7f28a2705263f9416980db067a3a3c11e433d85a6036c14980b70e3e0d1c43e86b9067a1efc1988f5a867b2a742ec8427037a0c0e0a5889285a70a4c15fcfe512d50a4e01080b70e320a4c51286cf0bda28dc2ab89610b9e224c42587c10296309c2f082bf14590a4e16a8021016e1c7c07787530d9e10f406d830305260b4c2f08c270296224c5674293804202dc38f80ef0ea6036c21e8303003a0f6c149832f0bc239c4613814f1c520342169c021068e02dc38f87530d9e1ae420e86e121860b6c35b884b10a230743bd87f7208a3c1479e85c521e6423453c42938042007417d83db086e17b41a380b70e3e1b3c35c841d0dc2105486182db0d6e212c4288d95183a1dec3cd87a90fee411478281c50b8a43cc5de816d02960b4c1ad8e4505262832181c4370bda1b3c70f82db109621443bd879b0f521fdc79e81c502da087400e82fb00423a1c36786e1082a0f6c16981ad02960d641e483fb13c50b6e01087cf12c2174455c42d5804226020eac3c5126502de0ea81cd016d07560ea89848543008451f41d583aa0d1c00bc74b002d075605b8021039a260205bc0b703aa092e0108e1f083a3f9422d8ad883ab02dc0ea896d1452036c70f823d8f7e0cc40f1c0f117cd075605b802110f22a920e5c0210d9e3f945208ad114fe03d606d831c802f39a47d48797166619142f185f31e923a243bc86f303c61b3434d8016816f0d1c05b81cb03a203d401086cf01e23f94561854f0e461ae4297888f1819074615c81d083972aa47b1813580422a9205bc13503960d1c0e880f500421adc3678fe521862b0c5208a170d721c8c06d80b7177a3c1460e41d18e9a25220e5c1350f7e0cc40e581d112da2a7c51486b71526280c3e980db0a1a3c145f441d180423ea40e88a9a839704d419887bf068e15a40e586b71526280c286887d0d7235820e5c1cb03a31d2c4a441cb80422a5209ac021152e0ae47f28aca821f008411b8a7e81eb00847f2898281cb13b4390409b912a1682010c02101360b44072409b8042092c210809b102224ac08786291c3e20740e885150a6a04d41b78812804307440ea80f50042026c0e5899283ab00841a241cf8e161d22087ce191255033e201862c8043033c2c8809b125610ac2f181bd02ba0744067842b0bc606f40a58e69013624ac29a80211022034c3148135021e21bc3f640cf8396026c06781cf0b9610540ea8e1f0af21d0c31485e50dc21c9442a87fb05b617e20eac09b019e073c1a3841503a2387c2138e1901ea204431485e50b9621f439288550ff60faa0e7c67f1375033e0e880211346026e2f481d5054210f40e78281063617dc31b80b91c820f7c488835f1c3e0d9c85480cf20760dbc2a78cb9210a350c04d823c839f073c1a241d5839e17ac0ea839c839f0d1c15085f7039e107c3a68e270dc600843978911166639a481f81cb00420b545248fce839f072c0e742d5804223ca0e7c2a1077a0b540108625039e0084408833d0c510b563a1910305aa0b6c1818628877b387c324438f85020c6c28042a183960e3c48082a0871f0a843a685f7071e0ef416d854f01e21a7460743bd85420ae4010438f85421d341c7802101e21a7460d4345839e255a19ec985067a257a150c5e911ee197407a88110c5217943678e1f09c20ef41a282a11906))))) (q (q (q (ReplayFast.packedGroup 6 0x424a120c443055a1f9a11bc7bf066234a205ec2331556053c023801d0c520d8421585f503aa09dc05e83311d420b8c10882e70c1108ce00e86291556053c7d48e690bea08cc0d382370932034432385c6846f135c1f984d4846700743148aab029e3d347d4804706c239a440c80ad018a216432381d5013206c42ca84d483ab0cd409a81cd004225540ea8940845f14243ed42298ae239844584219921608646f184b71b5d086625d903883fb008435c883882f700840bd41f781321a120f3c709055a1efc1988d5683c700844ff90cb14a1051e0a3802113e5063687080d50156231a0b2c021079a29441e489d4828f00844b4894105fe252a08fc02112aa0f1c4b440bd84e2246413d4047816e182c00e8629084e011c140843b1cba189471387e704b2030c433838f017717d42754047816e182c70f801d0c52011c2ec8f27017a05f477880bb0a99042608489e70dc22722084c6df0dca273205dc01d0c5205f4009801120be1264042881901e202ea075c14f02f206aa023c021031a051c05b860b1c3e007431486cf08be10f438481650d721c8c02380eb08aa05ea075c42710422064008881a808f007431487090bea02dc21e853f08be182c70f842708ae0ec4023881b01d6153c16a811f17d604246a4411f823e041c6064047804205f40238085035615040a589dd139e272c4f685d11e41063605b860b003a18a4743886d080a06320b2c02108be1ae43918164831b06342a54147804202dc3058e1f003a18a4367845f087a1ae43918e8702ca417c0a3814f002a0636078828282cb0084242855322121a2c6f78dbb000212a425b8ddb21462d9a023c499010a011a0a3c75d084e06f40dc88710c9d02ee7b98070816f02ec14080b7003a18a42f885d9017a387c7938427003a18a40be8013088603bc463408782fa004c008905f09322064384808707cd04f66aa811916bd02ee05b85d9003a18a405e817d002600443ae8e1f1e4e02ec077854d01e2021440c88d107ce094c88840f58d7221f4454829317d503be384905f0a9902ee05b801d0c52176405d8427037a052c05e801300223c9c3ae8e1f1c32153482f88190e120ec407788b512ae10344a980f50f92112409e897b073e078c4a2413d860e253a07ac7a71a2a257a077c95112da259c1cf895a8177007431480b7017a109c2ec875d1c3e38647488f270be22a0c3548011003a18a42a684e520be1264042818d09aa119c12f40b980420b82030c40d09bd017e01080ee803b008400e8feb00c21b3c02f84231cba145c40e83e10172059435b90c302b643cc2c38371035200d40fe9043028d018601081e700c200747f5834700be02ec09e851702ca073407a8a8f13fe185436f82d91f5d04f600e83471fd6018405d81e700be04f40b2c16504c5079e030801d1fd6108c1a3805f05021ac405d813d03a30084293413d804225a41a2813c80c3207400ec01d1fca07440e6806112ad07460308a5282a707344ab41479c0e1bf406c411b92a229545258a4d0f8a27da087c403178d01e61858c8c80c301847f2801c80c301e403085ed01b20ee406ec6fd02ea090203cc01d002e01e40e6898480f3007400b806114e225b41dc833901ba0e2a030c11b021e01e400e805f03a205740a98e8f1c321f4c8038a010802100c0a3833513ae018418581e71e3e2a420e8c6e1082a17cc2ec8587153a224c72b816d0296214442984db16e606f43d487990b8602d42138a01053e275c60a821107ba0d0c2b340619c32100c3e98153087e42bc0308737125905b62f687190451043e087811b839a01e2087c01d002e2aa203cc01d200e007403c896b0236043c4a141478be617642ff843f04220f7471483a71c2e06cc0688737098a0be2087c4310bda103402f83c70dc2051c08789350c7605ac0f3847b0f9225ec3ca87a70eee1f4a0a3c5d91c3206f4181897a821f100c200843107ba3edc08782fb0ef6207a08dc01d002e2612087c43f04220f741d283a702da1cdc72881c480f300742f9801700be10fc2ec8587084e0a0405e8e911c3e3a3c3ae8079037a3ab400880130432052c2b3885909ca1f6430783191cc63ad429e8ed903fe0e5c02e8aff126e224c498401d80422994010810f0e3e02dc36786b90e46017c20e8e5d02360b5c00e821703a217840a38c2701de052c119830b03ce323422a8c7083a3008438f87230d721adc8618a5f199d051e010895d046e25e2087c0210236007402f80b7083a39743678587028e1784613810f1f721d342b78395034e03bc5028e89093a41244b8410f80421b3c08741478042107416b86cf03a227b450b86b721861c8c35c85ac8237008400e805f016e107472e843b0d9e0a0470f860b1cbe389c18d82590762102c19b81470572046c1c78723082a1b0c39e87d90b86171439288510f520d5c0f282c104aa22140098ee31911046e01086cf0572043e0878ad0803b017c05b82d503ee008438f841d155a007472e862505ae0f6c36785870e461ae410b82490bc239c48578c270296053c35582e51f36271439b87391f9608bc2e1805d0a0608cc0f3856502362c2a119c0210465092601082170e3e428435b8d95199e079c1a782339126278a10bc021142907de0f888d3016d07c60108ad883973cf485a838681cb10541158448816f0b540e6813480bf) (q (ReplayFast.packedGroup 6 0x26a067c70520d103162218834817b227c34540bb804227aa057c5d91ff902ae0ba877b0f62072a04cc2ff0f25023604a868a810f20142308ab481031524787407180423d8c1a4401b80e2006c040801d0c52021c2ec855b0fa615fc2828874810f007431480810bb23c9c00d81050be218040468071008e021c85780ab1042026428e868b16f6221c04180d1019e00545b98bc701e202bc0d083ff11920bc204cc6b9013221f40e68952813302ec05e81cd013102f62238d8c817703bc37b8a6f153a294c5548a01077206fa055d0af0bb2069c1f38b73037a020c06284010a9502664c2894312ae036421883c701c9023636e8a2b0d3d021e040801d0c521764089807180360414040801d0c5217c42ec86011e4e011c0478099099a1ad426184c9017a148435b86b90ca21a7c1f38821103203bc39b828907d9006e00e8629003608dc082808700e2073443e4071820a020400e862900e202ac0788233010e006c11b86b9027a00743148443011a0b7c0b28bbb021a2d7a055c01d0c52020400d818c810f0074314808100e2006c08285f10bb208dc35c8f27008e254c04388a5046603c40a5844301561afc7338f230d322d7a055c9530d7225ec5af8dff097226140bb8956811b05fc36e87091135021e35b81d480370204038804701da007431485f10d6a3c0c5b9814b0bb2041479380bd0d721adc043801b02fa05fc0d18e9f0caa165c051888903ee29ca043c08100e2011c076801d0c5217c435a8f0316e604142ec8f27017a1ae4043808d02fa068c74f88d901dd02360408071008e03b400e86290be21ad478185d9208a10040828f27017a03c404681cd01022dcc0a581050d72011c35b811b10fa047c5de810d16d5023622186dd0e120bb2043c081008e007431485f10d6a04142ec8f27017a079a038c01d0c52020404390af01d6033c0be81b1020a17c435a82370bb23c9c023808d0d1613fc12d826b00e2444435c85f10bb218044a98d550f7e257c05d8c6b1a2e0e14705408d803a18a40408087215e03ac067817d036204142f886b5046e08cc0a588a5008e02ac1f3808d039a07f205dc4430bb21cdc1d082f91d6e043a046c6b912a625ac0f580bb05f6023205dcd550f7e084c13a8f1b045102ae00e86290102021c85780eb019e05f40d881050be21ad411b86b90bb2011c220870909fe168c19a81471d3616ca043c081003a18a42ec8f270a9a02042ec801d0c523c9c2f88087020a011c05e801b02fe02ac75881a307ce06f413583ff08060bbc3df80d4815700743148087003605fc0be80810be217647938105017a130402386b70366056443380ab178e0ffc20180b309c63d541f68681066a322418281b701ea03ec58f83c7111102ae0da8eb701560774473401b8102176400e86291e4e130408280470be2180435b81b10b3e168c2e085610e6e1cec38480bb07ce2f1c08b801a84532d7c6ff84b91b69051e2d7868f028d021e0408087003a18a40c6c5d9022502ee00e86290be2011c0d58159036a0632043c1050102007431485f10bb23c9c02386b7010e05fc05e80bb16e6052c0f380fb111207de0e6811f955203643108df881df047c47240bd82ba156c7ed8297097a167205dc01d0c52011c04085d91e4e04142f88601010e02ec0bf86b901de110c356816503660f9c7c8873703ce07dc05e86b7186a37ec6178cba83fb1ae443e81f796be040460b41e78d721adc4a981d594e638120b2c5d9003a18a4793804702b206d475b88e681df041402381d481ab06dc0e680f481773c6c01f84d51d6e165432a4087820a020400e86290be2176430080eb1e4e011c0d581b102b2057406a8bc707fe100c07783e703aa021c7c880150176170405940ef8e1203bc154853281ab00743148081035605740ac81050be203ac02381b501aa02ac0b288c703bb110c0eac7bf066244440dbc6b90d6e254c5398d6082cb041404085d90356057435c81b1008e0f7422082bb0b5e0cd417781478f7e2c040848d54823f1b5c4128d8f1c01044e2a68f26820b005c04040bd8e1a30640808b60811b036426f89568103011c00e8629017a020408281dd011a415c7ed8b2509963dac0db81e6811b00844be86b90e463354046826f03a9023601086b90e4625f40b281fd04da424c08f8d6702fe051c089808d216602a45df41dd817a02043a98105803a18a455581a108ce07dc114408182f61d4c0828aab029e02f42338e69008e00743148ecf03ba2e6c2b88e610bea199c33480811d6a13dc77280d083bb02f40828fa91d1215c2082c01d0c522aac0a78fa9017a119c73485e3008e17d411e8b9b0482068c24b868504d607742de854f020a0b520eecb9b0a0e0772120c01d0c522aac0a78f4d1f5239a42f181b1103213dc0568f650caa153c2ca88cc847b17d43bc86f307da1b3482f80ad01a2139211bc15d20ae1f4c7ed86c5046742bc0d58bcb018a219a0dfc5cf049902f605e817a819f17840688015019e06fa0f3c5dd02ba156c3e9857f10ea20840d6817d01a102f605e875283c705fc45541658042059435c8723193e07560f182e9039a2f5411e40bd80422aac05e81a71f5208cc1f881d5150a07344b841d58aa2086205ec021155602f40d0814f1e9a011c1b08e690856178c00e862903aa020c00a80ad01561954120823703ce) (ReplayFast.packedGroup 6 0x5a447f85310cae03d415080d9017608140b783bf02d61b7c21e8fd50bea14fc0aa81851fc638bc09885a506d6051c291411b81c2037c08f81c7047a07246598bb11541038606f81c9023e038408d8fe50225046e0b480df0392047c070853101b205bc0e3823d083238c432b81410b6e178c2ec81f101760a8407a83bf040a046c879816b06da1b7c0c2c43d0a7e345a0b5c45d06521adc0a38c5c8237176405d85e303e2171405a80cb028e046c10b414181f639bc62180b51f42063412480bb054203d40a382170ba2046e13f82fd211d038609a8aa10bb23e8206fc11f039203ec06f8135154205a42118bc7153a02d43a581c9038e08f409a82b714021764554850d1f56214c3f480e10a52152423c84fa81c33c9c09a40df823e071c11e874f01af044c21e85f511d2035c1e987090746050206bc18d087a23a405d83d10bea05a407a82490dbe03ec2e88719023610640c880d9086a05bc0b5845502aa083c3118147042e1adc3908417049a212c42988570dee1bec37c877b10c21aec08284dd0bde1f040e285550ab2035c07080df030a16141334185886a0bbc13e87c30d260e0c23b8c4f1a4233dc7968efc82ab10f447480bb031a1064150886b040a068406590f302aa0db41b48c51050a061405341a1828e085c35b82fd19c105ae05d843d031a3f443f082a110d6051c35b88f0823f071c11e81c901f6047c0b581a1031305a407a818d02e2161c0c8843d11d202ec1e881b7028e1adc6348d8b07a606220dbc7b50fc20a841e9817301b106863a7816b8bda04d40b482b7153a28042ab85cd02d61c647d58863109505ae09a874b1551047e0b881c7047a072407d816902d6047c12481cd155210ac3cb86d7152e06dc0d041cd9fca09220b6ccb3127105ae07a8fe51539047e07d85d10e3217b40e4811f026a02bc0a58a9709ba1b7c882411f838e08f420c85310cae38c406c8fe5017605cc15040fb81f605b4072c0e5039205da072c0fb01ca3fac00b40e5848a073411e80e501ba2afa072c0fb0bb217c4300811f048a098c53a83b306720d1c07d81cd047a0adc38f86b70e3217647938549141210c420686e1045603940b589df012608dc55d86b91d72212c1488e0484c703ec12281cd047a0adc218817f08c619bc55d89df0b9e184c285424581f605b67f28a9081bb072412c8f63010f096406e89bb1fd6005c0438ad30d721b942f98ad30bb23c3c80380c90a92047c55a866b08e636d2043cfeb002e176423180d91e1e05d437e880d159a152404387b881bb09642f6825f002e0f1c131816d08c6037406c416d856e104400b83c704961adc37085d908621ae413b855708f6224c2e78eb9048a05b455e814b10a2036437b8b73037a1fdc3b0858b08020ffc2b6871707520f7437a828314122704276823f199d0a0e18489df09ba278213bc6e1078e10c455d8a0f1bf2243c71f8d9501b20c241ee89e484c717647f9817684bf3fac168817684b317b4087818d03e21c6420882551c76145c81285c501f603d437484dd020909560c681f1088a1d4c00b86e106ca09460c681f1082210c481390cd02ba1f4c07d81470d6e085c61b80b51f560fd442983f9069623e2125c5f3019109260c681f0847b0b547f28249124a08f41a3801a84930b540e482be847b08f400b42418bae109211ec2d5057e0b540e48feb124901de02880768467157c0d942298cfa2c8a110cb231a7612cc6a742138d1636220fdc12108d9078e83b871d044105ee6fc8a108053084c150831b045208cc11e8217005209040bd831b05f6043c0b2801703e23c7c07d81fb043a017c2298323003a203c2f08629184e053c17281e283f707c41da86cf0bc203d4613811782960e7a014c2410636043c0148517028d00a608b817b00be114c120810f00520c8c18d81690a2e1d9c235815b100642247988f37214e088442281fa84830644780423d842602ea119c1fd045308a41504029899e00a20bdc32302f5045e191811702f711540bd41178636045c114805f08a60b5a114c32305a9045e19182d504520c6c17d823303ca085c05a81f102d23c7c08b85171e01045e20b8147022e0a8c2e78fc884671d9c73881c702ed08a621d84191fb1031e194876707c2056c131812b018e086c2ed85930469084e18f8fe5054107f63a6805e83ef27d43518a2e83d709747df41e78d62002c4e1403799161c8201ac037006a43ca07fc5cf01fd07560ea810e83bb00740ad901d0c5107561e78134839706343a941bf81ae26a20a4c1a5029106862e687f3034239120dbc77b04720dcc51341a1829602ba010c0210f5500160108004831b00841a44177804213f20b2c02114bd054e0108722828f0084861413d804239fa08fc0211cf9046e0108902822f008455c411380422b52087c021137104160108ac881f7008456040f580422b3a076c5d50c01005e0108a650bb2005c53185f101da180200bc021020a2654532801d01ea17cc00b8caf01f504160108a6503923f9452940f580422994076c74f0042299407a8017004203d40768a650bb2310c53485f301f61f4c81386f1016a296c14588890a5217444298fa714b903ee0108a6914ca17646218a610d721b7c0108a6501921adc4448e0481eb294c0e4899481db054c52940d597e6070c62d40d18bb238ec00d409b8e12))) (q (q (ReplayFast.packedGroup 6 0xec40658135003e087421982490b9e09a410b40ab804206340c88215014204d43a982591fea044a050c2490dce173c20a801f043a0ce41a3818d00520ec41f28fb302ca051c1a64021849200a41d8801f043a00840508017067202ac09a83e51f661b3c10780fb01ea085c0b280fe8157063422287530142005c010824900520ec400f821d042a094410b80f5121e0e7c45c80e481431194014811301420f8406140a18226008401a80290762007c10e801701ba04d41f280ab037e0282055c01f043a005c12486e1082a0ce413b87a50f621cc2010c2a10d7600a400f821d01561bdc39b80b9002e0f8c1f080bb0042081413186bc8173007c10e824900520ec437080b907ca04d40638433045611f205cc347000a00a400f821d01760f9c2d88607042d02ae055801f043a0a84014818d0ea60f9405d820504920f8400b86e108aa00d4082873d0e7e038c7ab88070dde3b646718be11a3a22bc11f81ff18fd02ae15080290762007c10e80ab0bea041408980e301ba26a409a83e1002d02ae3a2843d054200d4014801f043a02ac00b83e301760084102826319c902ae09a818d00520ec41a38005015602e417f80c78196085a055c251026900d60c68029003e00d474180ab07ca024c129824f04b604d43a980dd0226031c5db90711195031e00f821d005202ac1f18017067206341f28753026a094c0498035054210cc101824907621bdc111838902661ecc12880cd109a0b6a055c035031a00a400f8f731ea202ac08985f5097e2382055c0ab0187037409a40ab803e00d4101821d10d6044c0ba80aa806b007c0148035043a10d4101818d0762031c06186f701c20f8400b833907121ecc3d380d681c300d400f8029018e036e23283e6818f007c01480350bea087421a8443040606341d883e307ca005c09a875306721d1437b83890f66213410a80c7042d035e124801f043a005c19c84150dc2085413b40c38bea033c3f7858508861d1475a85a70ea6114417583e10fcd00d61018113006a02ae12480290762007c10e86fd01ba0e3409a87b307c2213400b89610d9e03d201ac01f02ea0872014c0ab00520a8406b80c305ba00d411e8443000a056c21187670d8e06a405f806b03cd035e0558035047a00140958766818702ac01a823d00520a8419080bb02d600140c682d10ece051c35b85db04c208d2014c01f043a00a409a842d006a08f4055800508460b440704029815600d411e8005003e08740148323065602ec061886b0436044c0b1817301e9030e00f821d015600a401a823d065602ec10283c119d500d606b81d100be02ac01481f1030603ec4218217064a007c10e80bb07820814164844d0e3203dc06d801d006a056c3b38aed0c520aac10d80c310ce27640d78bd8830702ac06b81d1005207c407b87190a2e00d206bc05f01ee1d3406b40ab856202ac07b811783a2035e40e801a815708f40558017031a0ac409a81910d8e021c08940ab856204d412484110e32007c10e842d06720ecc0658217018e212c42888570f521f3417b847d0542110c3de827d051e02ac36b86e70226415c07a40cb8492007c10e80cb219a109c0dc811701e9031e1248fab12c2039481380f4806b005c20a801f043a1b3c02380f5054a085a00fc0c7002e007c11e8f01008e085c209801b006a10e422b802904fe1b3c07a86e5086e036c16482fb003a18a40788fdf0dba1c6c19b86bb15ba0ff2063c01f047a3c0401a81dc803f00d40c184390fc2007c0c68fb30b6a107422b81470d6e02ec22c8005018e035c0874183831a04d43a981c9010e06220abcfb301bd04f60fe823c806b073409a83d901760f6c08783d3002e11041d88f01047a055c12480050542105437084371f663a0409e85d103061f3c1be80cb18864334425885104fa102487985b701ea1e6c3d4876102963e8c0a6840f06ba1bdc08981e5047e00d448241cd839a08f40ef81d3021d077e0e6844507ae006a0e6c1cd0392095408741cd87ae071e0e4810e83133b1408940d785a2062406b41838176085c0b282fd11dd052603e814883032c1c0e381cd1685055e7f2801e82a71b841c9409783c202540fd8138803f0c8c0ab845d02ae025c713832302a60e8c1cd80bb003e14844714157812e1c24124818d07460c8c39b815707360f6c228863505e603a47d981df02ee051c00b811314b203d20abc3230721054e1ec83231f2a3edc22e40979872063411681f0806b10740c683db073206040c1827302ae06e435c81531e0e00d42a0401f8462309404b8b0f044e007a116cc3905061c7c1ec83b10746005c1078fb3045a1b8420a8165042e051c35b80fb1da2333c2e888530d720d343cc90ed07f23f02141c323087e115a13bc0bb02ca11c2133c0fb13821a8c4f7426382d60cb2122c24510ed093632d8f40848b34ac02290da846f2ea46e884f51b3907ae13781eb19d1025e04b8ce4843f10bc13f821f08f9078604a8549027507362578b58838f12ec296416b856e0014210816b06521abc0bb81c5839204d20dbc5b90b11068622081e0830b175c214416b856e40a40024155a08200020a0cf87090a1da42ef411f8b762e2208dc64f1e4d03861248719031a03ec3b3815b205202d40a3821704fe3eac20b82a681bf06440e481c7047a047c06f80e10236044c09a818d0492) (ReplayFast.packedGroup 6 0x11a051c1550ca6053a023c0050bb2011c0028c291e1d011e051800508c6011c00285d9011e19ac0708155025e04a474d8bc7028e10041ff840305f23de47c480110be2039487c40a3800a04940958131011201f45e380cf023e005420180b280f301e46e48b53030636a2043c005200e00143a58177001a024c27f808704220c9c22085f307ba043c05181e3029e055c08540a38c660012043c0050be618cc051800502ee0034231874b02d60c9c1ee80931c56043c427808702bd028e0028177001a118c33580931c56127c0aa408781f6021c2498a12801b0034002817702d60bec12f80bf014615240978b731cd21f4c0a5875b0d6e054413581a7042e08420f1cf891d7e1d220a8c08f07cd053e6fd8dd103262d6a0a1ccb5000900a67878004801b00140bb800d012605440a785491c2e06c40f184d1005219040c58142829f05440bb800d0126078c0a7421781b20084030801683c706c4087806d0ae906f63a5800482b32db46ef81831b7d053e0028f11000a05dc0068093021e052c0b582fb1ec60564108825f02ba03640a7888882b305ac35b812f021e1f4c0af415182ee003404981510362056408741a796b636c40008dfa82bf1d6c085415982f205f400285f1012605ac2ec888b02ba12240ac8603178e33242a481290d6e121443383ff0032170426987490b36042a0a8c10f029606c40bc817d02d60bec232815d0912222410880d9029f0084030410b96b604266d8810583063742067c14f16e50036006813101473c44002408199722b9c0198b3680f301e46d0818d167901e60d981a6801b05dc0d8800d021e04fc0c7806b00da00140bb810f02d6176412f85af02ba01e4345802915fe04bc734810880f30014023c5d9010100360028177011e05ac2f88147008e042c2a48131025e04a40d88179001a0024143807903790036087817d001a1d6c34584e90be23d8c06786b70d72078c74e865115fe04142cb80a28217222c0024047811e05dc0a380050216011c092812b0262163c08f8580808f042c0478147000a17c40d8810f02fa057c0a88545050e011c2a4812f0b0201e62e080791c9a134c22182f8808f023c0a38005021e06c40be8151050e042c0af854502d6181402384431e920be416383630e6e0b14051c6b704ce028a10ac60f09021392108c08f02d6083e500850d01f508166dc8ded03662d8a0ffc7db112204ea089c121022507f663081971add07ee2be800f0b0507c669b8d4103062ca20f3cb57030637320f0c177000a17547ee800502ee3c4c125823c826f3a6409b41df964607760c18d3083a7353c698900d1a7507461ff8f4e839b2fdc000818318223a8c60040efa11203ba00ec01d0c5107066d58dcb03062d520d2c0ad0349069e5a3875516a502f61ee82111f5a02f433286630c39069628184e482cb22bc243414983b2196c02a86910f121e440e0851e826b047c28941118076121c30684a0811f3f1c00240858dae1b9436f895102ca2aa2011c00502920734042808f07c20f6c0d281a7004610f42d58c390e9e07440888f3f20863d1c1dd86d3100e07fc1f782870816113c2374023800a05240e683e107b606942d5802318723bfc3a785f303a23cfc2a18caf0da6201c09a810883a316ac77f8fdd145616e40c341cd829200143b7800502923f1c0a480050e9e246c00241098d6e1ae413381091c09071e2f98004838b174c88740798b7601e20dec5450b01052600280d1017f069c2ec81bd08022dcc09680bf036e0522000c4b9000101ce0398000837f14dc00041b98a5600020d9c4b7000106be25a8000835311d40004193896600020c6c4b1000106262578000830712b400041818922000204dc5f5013502e681780b880ab0154126417581ee03420b9c5970da105961208004819f17d4067415b8fe21bac07041578c8223ea0a9c00104523acc1104147865a05ac1994145802e0c5c50041438a9206dc04a888b1e4a05642458630827b396c20c816307c2101411941358502106c21d840a822f2d0c0cf8d7680eb01d40004113801e25ca087c1b312e605da082c0010b3a398482040f5861e03d207fc143028a025a07ac0010d06127482040978356025a072c5c1074216541d740e3908e1394058813281c3086426c800081af000434582188197175c00240c7891e0002061c897113102ee2398000817339bc00d40b79f76001205ac74f000902ae7f2800481433d8c00240999c1a380c3868e0e8027127c00880131895025e0c9817680f316fc300405f856e3fac05b40478be206dc7264035890e43dc24240298302135c000402182a6005a00fc549012d0016014800503e2092409e40058042007c10e8029000a043c1db87e301ea3c0411e8fb3083a17740de80fb02961cd2014c135000a071a010c005021e0714002810f002e00840ab823c80433c04002c005047a017c014802107c20f9422a8451002e02ec01a81f10dc2011c36782d7042e059435c8078806b0084002813c8043001408b823c800b09240c680290762001400b83e307c240a40b482d10ece02ec09a821701ea051c05a8eb906120fda002c021006a092438c818d003e08741a38339082a001405080f50d9e433470c90270fa604d410b83ff0806051c05a842d05e2026415040a180520ec405580cb014102ae05582a10052)) (q (ReplayFast.packedGroup 6 0x1dfc07984a50e2605bc63740fd81f2019c35f863d182603e403386bf04b62f7c090804f0d0203f407c80670d7e026c32182250e262f445e28195023d048607c80670d7e09bc57840fd81f2019c35f826b04de4442017c09b01fa046407e80f900ce1afc04d825b0c86190431e8681044a00bc5e68bf917b6013c08f81950e262f02017c6410c7a36c407e804b00ce026c12d86430c821a041128ca5004a047c01781950efe03cc6308f6f1b6e33d432f8c46823f00947fc802e81fb09bc3208b3880cf03f432080671b3903f6320806704de2ce403386410c7a36c432086430136019c07e8225194a04640128299220e00bc6d981138efe03cc05e4077875a01da07ec25b19e9019e34080fd0306026c12d826f0c8618f4112806119fe32b404f804f0efe03cc0338dd31bb204167ab8737059242c46eb40fd84de2d0c12d826f020a03f458a41058efe026c13786430c7a0894082809f16b504161378b0481fb089404d805b01e620ec3af82c904de3d5c5ae40f98c8600dc1378641010232e404d825b0c7a1a0411280f91695007600e800481f303946828de5005e1dfc07980671bce20cc6038c470cbe37ac39b820481cb36945a581831b85023e0478da681bb33cc0c18cfc817b20ec059c2c91ead026e13580371a861a04320826f04d6014c38986bf01c9014e0ef8d3a803f060c69d401d803e139c12d826b04de00dc321863d0d0208942a68cb9003a0a34810877f01e617646a1809b00a63d5c21381f481373c9c375405380a62d04589857b16a1014e0c180b300ce33f200ec64309ce153465c80bb0c8218f431f860d00a6011c273854d017629cc04d801d053201d659081831a7100762738a730a9a282c0bd8d2b0c520074063817700ea2d0204dc37b1d3a429c07c40539a8a2d3c04786eb06f63a746958c09214e040c029893e811f37140c18b4e80c304145ad401f84de190431f8681000a018400f8cb321ca0f7c03c816d0041007e00283b10c7a18fc33c801f07aa0f7400b81e1008e072455485d101f9007e03086810c1a1844047870b003e2a845378a970dfa031c6eb401f800a037400f408f811e001434080bb0c8218f431f8d2b153a011c56985d101361bdc05e83e3018b07240f040bd9622005a04dc5d10e3200142f880c51d6a2b1c26e85ef039207841f184d3002e15547bf87ce811f018431f86810176026c002863d0be6011c3788a9d147200141d88ad303ae023a04dc00509ce09ac1378681013617ec05e8a9d1472054c17f808e817b00147ab86410c7e18343088d2b0e161d241ff81691c320fa204dcf5704de190431e868102b2001431e863f0946190c32085f30e8e1d0420390431a5614ea030c0050d0202ec135826f0c86190431f860d00c202f435f849d0e2634ac072809b1882070c5e840e597ce070c62a40bd86f604e204dc0050532023e15b8a0e80c318f4340860d00c21afc3898c690386304a030c26b121900de32186410c7a18fc340860d0a52023c07d81bf047a003403084ef0eaa13c40d4890d001a089469e8cb1006e37745d5826f04ba04846bc8d011806111c31c82cb1eee1e0a030c681011e03ec0df823d0c82026c03081e101262ce40c68d9c80c31a04320808f01f606fc11e809b001a14a4030826f027204ec59c818d03360654618800f18bd018604d8681011e03ec29486430c8218f431f862b022600140df823d017a06e429480e504ba018466b85d70daa2b32089c6410c7a11a2072c1bf047a003429481390276044c0fe4061847a00341388225024203940308d9f17f234cc6248cf681cb35ac6928ce717de198402d82cb03923ba2030c23d001a039466c8c75088e0a641a8814500c2005a072c23d001a09c4090807f033a065c0668c53185a04fc13940cd847a089422380cd062a1e843cf8ea701e620ec3ab8ca2819b003400282cb179a0a641a88fc5028902f600681bf0a5208946de8d3500f23684279826f04ba2e946b88cf90242111c330805b1d5e2fea04dc6810c1a023c07d81bf047a0034294890c811f18f43208529000a175409a406186ea23a2023c74b094500de01b8755031a2cea01bcd9f03662d1200fc01f002e097c16880de803f3f9455084311ec62b5c2ec8c43142617cc0068037008e0c244f480c901f6243c06c81c9136e024c1ee801f0179011e2ec8c43142638fc35086a30a3203ea01bc3c70bb2310c509800d147a0bfc10f81d70d4203ec2a380cd026d003601b81c9001900de0238037011e2a82023c0e5002e00142f8800d032205ac17d85d90e0e03242a48131025e39a40dd86b70296047c2ad81670b86049436b868d052a062c0d38155008e3a740308011013504962ad85f1048a34ac306821500223a742cf859d0e123a5208fc16b000a39a435b80fb0cd61ae40108db5177613d470240e5800a17c4383812f12b1026e04d80d8819f39a435b40bf8e963b12059c1830366371a043c54701f500de0028f63001a021c0e48171000a023c554814d153a17cc59380c9011e2aa4370800d0796084407d8ed10ba2212c01b877b203e275c1908a2704722a5a043c087002d02be0e48a00810f021c00280af029605a4006808f0392028455480b30dbe0fec2e78ae48167023c54e4087800a0b4400681c91ec60842023c0050d421464108400d800a092c0bb800d010e) (ReplayFast.packedGroup 6 0xb241668f571c25007e84a80311aa21efc146801e80631a2406880c280571a0431e864100060014013854d0baa146c015805d1d3d00be340863d0c82190c001825d0c1a12841128d231b7e377c6688103107500ae34080270c7e18f43208643003a003c0018b7b04ba00142a688c320ba183425086110afa254c1bc904f06ea027417781870c5e3d5c0e740278d0218f4320864300062dec12e860d0942049c09684f91aa2007e6d88cbd1ba2304c87f8d128007001431e863f0006128c3408641004e3a6c0698257003a190c22e90e9003e139c087815302be139c01083170a7602ec01282990a1a111c64940258dbe286200fc00f010e08f2001c681004e3a6c0078025047a1a043208257003a190c31e862b044a151c09180f900062ce45ad8ae909ea03ea001c4f9003e04240cf802f030632b45d48237023e000c015402f9b3a3294028811e804b1a0432080271d36095c007801d0c8618f411280250a8e3a6c07c802f16462d0c5788b39160a2d6c2238299013e1dfc3c188310f461dd418880b316b900be74d80f9003e04240cf8177036201ac0e6804b023e00c2012c63f0c7a190406986430a9a139c07c802f004a012402581cc805f2c8c59c8b0516b6111c14c835103de1d3c0424027801e0074340860d113e00342a88027005e1afc375871303621d3c06a88ab018500be306801d0d02227c0068551004e153400786430c8218f431f8225007a00bc58a80d3025e2bc2017c60d003a1a0444f800d0c86190431e863f044a00ba01ec02500a2013c67f402581a603e40cf8025006332940c18cac804b00947fc8638805f17540948b3901a601cc02c80f8804f183400e8681113e00342a8854d0baa003c32186410c7a18fc112802f06f604a40268027167e2d2459a8b0d163a00cc31c877f01e620ac41d803115f9009e0138d731956368c0128639033e01dc3c2402780ca009c0c1804f1af632dc31c819f1ff100be00e86810c86190431f8225005e00f4026c12516e100f601e80611ae632ac5fe8025009901860138183180a35ec65b804d8c721e0434a403d967e2d2459a8b0d15ee2c74019863902260482017c63f003a1a043208713001e190c1128db916c636447068cc518de009c31c87810099007e0ee8d3a801f007c007802f16f609745ef810719b900be0178bdf02022c52017c2572221007e007868101ee15442a685d509ce007432186410c7a18fc306862b044a0dec094802f00ce034c07c806100e600f412b801f160a2d0c5918b5d03b20d4414c809f0d2207bc3bf86db0cb1007e08c801e80e733fc0c18b1480cb340c0c18b1c805f1834340837b001e19040178cfb04ba095c0f88119167d00be0078641005e2ce467a811904ae34c2017c00f0c822dec12e808319b1003e340801d0c8218fc3068225013603f4095837b001e034c5bd8d54801f18f432080f70a9a15442ea802f0c8203dc2a8860d06f618f42a685d50252190c07c800f167201665828b43006618e43bf80f3105620ec57d803185920192007c60d06f603dc2a885fb0a9a139c32186410c7a18fc3078073009e04340078ba3194a36740d28639092a1dfc079882b00f631846db81fb02e5003e027860d06f6190c0c18cad175218e43bf878501e61f5408280311ba630cc32d800f00b2318a095c68101ee154404d854d0baa007432186410c7e183c112812b182e04c45bd8be682632bc45e88bf717e601cc0278183021a18e46008b790efe1bac0d280f3074201ec60c412b81fa007432186410c7a18fc112812b02022d7c097c62b165a2ce45828b5b0e1e00cc5b081490e6e2d72095c63f0d0203f4097812b0136080c00e864316f60bcc694873f0d120bbc82780f70aa205d41e1412f82561a0407b85510136153400e86430c82183431582251eae22a409780550f123a9c098813516f6321c69483c703da00cc6984135844a01543c4865b0406076c07b801d0c86190431e863f0d021834315889f06620a340c2888f1d4e034c36c86e10d4e07a43488cbc826303dc25082791c3e0cc2097cd5304da04045ae412b8d0203dc2a8874f01f904a605880a90a3504966e081831bc1048659a8b6f16e22cfc5868055020700cc24640fd8d0203dc2a8854d0baa442c30040f9965a35bc0c18d7681db060c6ec40d39b6a37540c18b5e8137080c34080f72216154404180ed0a99020e340801d0c860bec13880f70aa215342ea809b01063f74789409b8d0203dc2a8809b003a190c17d82710e9e034c068887b178d034e34082fb01ee15340e8830d01a6235204dc01d0c860bec13880678d0203dc2a8854d0baa190431e802f80ba3be474f851a803b18fc31e80f91c0a00bc112862b0d0218f4137806701f21c4c00e809b01fa2d6c013810308fe1f5c3b5885b032a31a2081c6810c7a019c07c871318d200bc112863d0c8609bc07c809b01fa2d6c0138121020632f2090c785075a065442d4103804e18ac43f40f9805e026c1128121013e1dfc079829901f2040c00285fd0d0203f4083806704b6183c31586eb0e26007405281c3189a2e0c62381a50cbe0e8463641218206026c07e8107005e019c12d826f0c861a041128b0518f2009c3898c411092065466185990e6e32fa081c10304de2d8a081c643198a03f404d8681005e096c0818d190096019c112809f023e)))) (q (q (ReplayFast.packedGroup 6 0x24c006801b03a6111c04f801f1b5d027e04a80831122003400d81d3088e027c54e409d8106024c04a805b001a07fc04e409f817603ea04ec68b0137026c6d28d9d031236ba04dc09b1b8640346f1409b8eaa06bc6e7409181421ada00fc24713ad001600f8004811f1254002408d838a0012045c0910009021e0688004806b00d40024085836e0012041c0c900090206335800480ff4014002407b8eda001203cc8a3000901de579800480eb34ac00240679fd60012032cbc70009018e659800480c30adc002405f96e6001202ecf290009016e378800480b317c400240578ba6001202ac601000901462ff8004809f17f4002404d8bf60012025c5d9000901260d681ab0126008a023c0710229011634b80e2807b13540aa40398cda00de74e8031801a018c106401b8126023200cc00d011600da007c00f0479000e0028ec5008a00e40bf85f10bfa006400d8047119e3b344348031017208bc00180210095006e00c817f03620f5c1ed801a803322f42f880c902fe00640d5875b0079006676280450bfa05fc0238127119e061c2e085630032163a01ec17f008a000c762866f0be2032400685fd007206c40d5815507ae0f6c024803d00d2017c2d78133036a189c35b81a704ce0084053403d9ef21b72001c68b07ba000c01e404b9b6a37548068dfe80930e6c8304045808a3b1201ec03d0b921a0a022c69f02fe0114467804787ba008a022c17f1d361c241d583dd07b6066408d81ab01ae011445e81410ea500f634580031cc100e645e800510d202fc35c4037808204ea019c64d1e3100c63a880d0805f36e40768b628027004c30c849c805b198c015c68b00061a0a013c547000900962a48004803f1284306812d1d2225ba00ecdb11bf640346e8400f837e03ea001c643006e000c65c863f0c821a0400f8e9b04ba01e400e802506a218f4047825700620a6400780050e9e111c0a2401f801e190c01b800319720074320863d0c7e1a043068225003e35fc6d38df31a0e00cc31c877f01e6009c250837b169e302477a804d0e6e381a013c01d006e000c31e801f1afe18fc6f98643197208943208da7006618e43bf80f31a0e1a040478dc504da016c41d8d430ebe00f200fc00f0006007401b86430c8218fc340802b005e3d5c39b82c90072007c013802c803f349c6b68d7504da007a013c047044a0124136802703821dfc1c0865f041101263878d4a808f35241368078807300bc7ab82c9001e1cdc3218037000632e400e86410c7e1a04306862b044a12841bd86eb1d3a1c4c04085870092011c02587890f1a1e3c753880b075a07b401c8d8318b2361432f86c9070a1bfa025c2070416197c6c2837f18c900be0158643006e000c65c801d0c8218fc340860d0c56089401784a106f61c4c040804b1a0a01345f88c0b00ae2f0a026c0551bcd012e3c48ea703da1e3c1d68d7d00730d445a98695181900be01b86410d02350c13680e48057003c3218037000632e400e86410c7a18fc340860d0c56089417d829904e21284015877f01e600e407b802f00960b2407882ce8097089417d829900561dfc079804b19d220ec6ba404b81ee089417d829900561e0c416877f01e6341441d8d9b1b92371c1a880551ed21a945ff8017174e139c18b8c98805f18342508f570e6e0b24017804799d2342c3878d0c80730894315863f0c7a190401b801d0006190c65c82fb053200ac3c187a30efe03cc306868104e21284007804706260b241678687007207aa023cf570e6e0b24188802f088e33a2017c83b1b9635d43878dc8805700ac0f490f11ad9003e3218037000632e400e86410c7a18fc340860d044a003c07b800d005e09c42508df51b5a343c6a68dcd00560a6402d877f0f0e03cc05e8df6807b0b247ab8df080730b346c0402f806e000c3208681005d003e01b80030c821a04002800f005f097474d802e806301d4697402f83ce36b2007c003003a00dc3408225001d00b666d80dd04da2c4a015c0332042179c31c8d49053237ca013ccb9010201e431c80259ada35d400fc1831655003e3218cb90c8218fc306862b1b5a343c6c3803303da1dfc079800f1eae0b2441d8dcd09420812007cced1bee03c402a8c0e8007000c007823c8007007c0018b7b001e190c320863d0c560894093812d004a321c27c8be7173a34c427a80a4804b009405a802500062dec09688d500fe024c093801f0c1a1a04250825d001e007432186410c7a18fc31581cb0a8e13e402380fb0bfa009c6b78db5019a33d2013c17709ea02ec0bd8d2b0b06284c7848171170500960018093024e007c3068681094209745bd801d0c861904875802503aa34b46b9802f1af50096001801d16f604b446a8127003e183434084a104ba003c32186410c7a18fc31582250a8e009c012802b005a321c5d08bed09ea0a74052402d805e00c46408b9117ae198427a829b005a20ba018c351053207a407d8a0b0efe13d40c080f3172e311c5bf402f99e2328401c8bf4805703ec27a8bae804b151c251812d1a6e368c012829905362e1a012ca0b018e284c695802502f5009e07d8dc109ea2e545be8bad173e00e45c7401f8c7a18fc702801d00062dec00289a70c7e18f400280470c7a00746c580270d0218f43208643003a003c0018b7b04ba183425080050056007c0178d231ac6) (q (ReplayFast.packedGroup 5 0x9c3ed8031001e07843b8860f034a015c28780410c9604b40518033007e005c0c9819b0aee30ca00bc0250ee2192c28780270fb6015c2638031001e078409680410146183c0d2803f1d522d7c582857715f20d4c06f8016807f018c013804d0e5a008e0308022806704b40128027098e00c43ed87710c1e069400781e116b2066c61a81c70aed00c63b8860f034a1f6c4468059016e156c047400f804e00940054007800e00ac0508114800f00c439580510066003c024803f01c2329c003403180a200cc2a6803080a300cc024854d013500ce0248047006600fc006890d0135012601f81431605010e2b58096807f15340308090806b01840674007800e37ac3868de28067011c015403180ba22340ad40238392083a010c18316b9007e05580868033199c01540079bd236d40d78dfe800b0164002817d0362002c74d8003001a018403f800704ea0062003c00b0062001c00181f9057a004200dc00b00b200147bc8e9d01d619c4139806507fe426200ac1f71485004e010801b0016004402481b1002a007c0d3849d0c1a1d6430b800d048606d4025806100260134399802280430574024401f8eb622340b180b7003302d41f340158016006c00681390276038403480a902c207fa008c0150022012200ac01b0016007c00681a3002a02140708019011a07fa00ac01b0016007c0d18f6f00da0f8c0068e9b1d3a2e0413a860d00b205e42ca8ea901163a2400a8201007e017a00ac00d03e6030400a81330162023c04c401f801a38d2008c00b003600340d883e30022183433a827500860184100401180163a7400d81b107ca0f8c1d8814b00160034008800700de09d40f28ea9034e127402c801f009601841b082011112083c06c860f081a0ce427283550b861eb42aa87eb01f6008429d80bb0b9a15ca00fc05900ea3cd403880328017006c01e800b02ba1d6a005c01b007a0034754801f04f60f74024800d007a3aa413a806b006a002c0c7848501fe023201ac03d006a010402f402384ce0034253401f803600f4033808102ba1b3c23185108037071c002c09300460254044807d001a020c00d801f00a223040968ea51d3612841a08005008e08ec1618bd313ae271c4e08b7905fe2f22028c093012a006c03d800d00a2032c02d8023121a19c4077407b8a3a006a00fc095003e016c04980230d1601ec00d84a1194e03ba00fc095001a024c011868b00f6006c041807d025a044424f84a1194e001430c860d008e0b0c077807b001a01d409e86ee8037006c04e812d0fa5006e04980950046020c04e8891003e006c05a90ea803f35dc6b7900d0425006e04a80831122) (ReplayFast.packedGroup 4 0x28f40638dcf046e37446008dd319fe34ec75485392201001630b860d07d9000e0188001038e399c1ff8064800300940018017025a016400086eb009a00ba000c003009a0002001c003009e005c0968025000a00640174005809e000600b812d004a2d8c70180011b71000e00181a50c2e04b400b8025000a00ac01e4005834a185c3078027001a04b402280ad002e009446b849d00da0aa473081a7000e00140bb400780c6028400840038006001c01981e1024600940158669001a198c34582250cce005c096802701ee014c0858013004203ec0d480231102045c7108265195900ce0918003004a00ac334800d0cc6199c00b812d032200cc010c0131b3a0bcc5fb8881004100ce00b812d004a004c01380fb001a014c09180f70352008c5a1859900e5008e179818311022bc4010c5251465004e6e980211b65004601380228007000c0f08007002e04b40138025034e015403181bd0045001623280050035000e00385c3002e04b4013802500aa03fc01e8033007e000c24e8b811f12183430b81a10025000e0128017025a00f40138595000606c400880da807f009400b812d007a009c07f803f0b2a025c0d8846508960014413403f825a009c07f86cf0acd00ce308855d0ac203d2018c0250055001e0128027000e015200bc4c7004a))) (q (q (ReplayFast.packedGroup 3 0x78401380470c1a0004012800d026605940084007804e0004012800d000d00160138003000200940068005000f002c121849b0035001601380470c1a000c000802503c20014093800701d2039c008811d090500460318001004a069c004ce690021001e0938027008e18340008025000e069c0308e690029001e013802502c900160068001004a0014003824300ae19c430b8027004a016424d855b00f2170c2728009011a185c30681a11d29001e00682f3004e011c306800301f6000401280f7090628e405d8bf71b5e36c467a8db3174634c414d9100800b000c33b800d05e628cc013804701f6000401280f7000a) (ReplayFast.packedGroup 2 0x14004800f03c2009c0128ea900c600040068061006a13e4057400b800a00240018007804e000401a8006801300040128036800b001433980251d36009c023860d0006002c003848311f6121c03b803b0085001e012802700160784031800100120072002c00d000a001c0938880800f000c00282c9000e)) (q (ReplayFast.packedGroup 1 0xa400380050002000c00780c4800f00240028001004a00b400340018002009401c4009804e0094754806300020034030803509f22802002c00b0006) (ReplayFast.packedGroup 0 0x5580011e26000a000c001003d000e11e80018096))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23959 : (runProg 6 (evenMask 217) (s23959,get4 s23959 0) p23959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z571 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1483 := (m.lowC 28 0 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [29, 30] (by decide))
  have Z1485 := (m.upC 28 1 [29, 24] (by decide))
  have Z1486 := (m.upC 28 1 [29, 20] (by decide))
  have Z1489 := (m.upC 28 1 [30, 24] (by decide))
  have Z1490 := (m.upC 28 1 [30, 20] (by decide))
  have Z1493 := (m.upC 28 1 [24, 20] (by decide))
  have Z1499 := (m.lowC 28 1 [29, 30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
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
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2397 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4343 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4463 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4667 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [10, 33] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 27, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 39, 58] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 43, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 43, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 43, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 57, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h44 h56 h60 h64 h78 h79 h80 h103 h108 h120 h124 h127
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u109 (R u93 Z3147 93) 109) 127)
  have u63 := (R u127 Z3211 127)
  have u13 := (R u45 (R u29 (R u15 Z634 15) 29) 45)
  have u77 := (R u109 (R u93 (R u78 Z654 78) 93) 109)
  have good : Claims4 f s23959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3718,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z934,(R (R Z5460 u56 56) u120 120),Z934,Z934⟩,⟨(R u93 Z1485 93),(R (R Z7138 u44 44) u108 108),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2484 u80 80) u108 108),(R (R Z7821 u44 44) u108 108),(R (R Z2484 u80 80) u108 108),(R (R Z2484 u80 80) u108 108)⟩⟩,⟨⟨Z174,Z4078,Z174,Z174⟩,⟨(R u93 Z1070 93),(R (R Z5703 u56 56) u120 120),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1755,(R Z7500 u64 64),Z1755,Z1755⟩,Z2670⟩,⟨⟨(R u16 Z358 16),(R (R Z4679 u56 56) u120 120),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1204,Z6794,Z1204,Z1204⟩,⟨Z1950,Z7600,Z1950,Z1950⟩,(R u127 Z3037 127)⟩,⟨⟨Z554,(R (R Z4894 u56 56) u120 120),Z554,Z554⟩,⟨Z1369,Z6903,Z1369,Z1369⟩,⟨(R Z2185 u108 108),Z7708,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3767,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z986,Z5533,Z986,Z986⟩,⟨(R u93 Z1531 93),(R (R Z7181 u44 44) u108 108),(R u93 Z1531 93),(R u93 Z1531 93)⟩,(R u113 Z2516 113)⟩,⟨⟨Z191,Z4351,Z191,Z191⟩,⟨Z1117,(R (R Z5739 u56 56) u120 120),Z1117,Z1117⟩,⟨(R Z1814 u103 103),(R Z7521 u64 64),(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2734⟩,⟨⟨Z380,Z4744,Z380,Z380⟩,⟨Z1233,Z6821,Z1233,Z1233⟩,⟨Z1984,Z7624,Z1984,Z1984⟩,(R Z3179 u64 64)⟩,⟨⟨Z593,Z5007,Z593,Z593⟩,⟨Z1404,(R Z6981 u64 64),Z1404,Z1404⟩,⟨(R Z2238 u108 108),Z7738,(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1003,Z5579,Z1003,Z1003⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z7313 u44 44) u108 108),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,(R u113 Z2551 113)⟩,⟨⟨Z276,Z4464,Z276,Z276⟩,⟨Z1143,(R (R Z5807 u56 56) u120 120),Z1143,Z1143⟩,⟨Z1850,(R (R Z7549 u44 44) u108 108),Z1850,Z1850⟩,(R (R Z2812 u56 56) u63 63)⟩,⟨⟨(R u65 Z440 65),Z4808,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1292 93),Z6848,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R Z2055 u56 56),(R Z7659 u64 64),(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u127 (R Z3258 u125 125) 127)⟩,⟨⟨(R u78 (R Z722 u77 77) 78),(R (R Z5323 u56 56) u120 120),(R u78 (R Z722 u77 77) 78),(R u78 (R Z722 u77 77) 78)⟩,⟨(R u60 Z1422 60),Z7058,(R u60 Z1422 60),(R u60 Z1422 60)⟩,⟨(R u109 Z2322 109),(R Z7767 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3976,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1028,(R (R Z5634 u56 56) u120 120),Z1028,Z1028⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7355 u44 44) u108 108),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u49 Z2591 49)⟩,⟨⟨(R u15 Z318 15),(R Z4591 u103 103),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1178,Z6535,Z1178,Z1178⟩,⟨(R u109 Z1906 109),Z7573,(R u109 Z1906 109),(R u109 Z1906 109)⟩,(R u60 Z2959 60)⟩,⟨⟨Z500,Z4849,Z500,Z500⟩,⟨Z1336,(R (R Z6867 u44 44) u108 108),Z1336,Z1336⟩,⟨(R u109 Z2121 109),Z7679,(R u109 Z2121 109),(R u109 Z2121 109)⟩,Z3333⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5393 u56 56) u103 103) u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1451,Z7104,Z1451,Z1451⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z7795 u64 64),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3735,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z958,(R (R Z5477 u56 56) u120 120),Z958,Z958⟩,⟨(R u93 Z1493 93),Z7147,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u49 Z2491 49),(R (R (R Z7826 u44 44) u64 64) u108 108),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z178,Z4096,Z178,Z178⟩,⟨(R u93 Z1088 93),(R Z5717 u103 103),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1762,Z7506,Z1762,Z1762⟩,(R Z2678 u124 124)⟩,⟨⟨(R u16 Z362 16),(R (R Z4696 u56 56) u120 120),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1212,Z6801,Z1212,Z1212⟩,⟨Z1963,Z7608,Z1963,Z1963⟩,(R u127 Z3044 127)⟩,⟨⟨(R Z561 u79 79),Z4955,(R Z561 u79 79),(R Z561 u79 79)⟩,⟨Z1382,Z6950,Z1382,Z1382⟩,⟨Z2209,(R (R Z7712 u44 44) u108 108),Z2209,Z2209⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3795,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z991,Z5540,Z991,Z991⟩,⟨(R u93 Z1535 93),(R (R Z7208 u44 44) u108 108),(R u93 Z1535 93),(R u93 Z1535 93)⟩,(R u113 Z2521 113)⟩,⟨⟨(R u65 Z221 65),Z4363,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1121,(R (R Z5748 u56 56) u120 120),Z1121,Z1121⟩,⟨Z1819,Z7526,Z1819,Z1819⟩,Z2769⟩,⟨⟨Z389,Z4784,Z389,Z389⟩,⟨Z1241,(R Z6828 u64 64),Z1241,Z1241⟩,⟨Z2030,(R (R Z7636 u44 44) u108 108),Z2030,Z2030⟩,Z3183⟩,⟨⟨(R Z612 u80 80),(R (R Z5017 u56 56) u120 120),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨Z1409,(R (R Z7002 u44 44) u108 108),Z1409,Z1409⟩,⟨(R u45 Z2298 45),Z7745,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3566⟩⟩,⟨⟨⟨Z88,Z3868,Z88,Z88⟩,⟨Z1008,(R (R Z5594 u56 56) u120 120),Z1008,Z1008⟩,⟨(R Z1628 u64 64),Z7318,(R Z1628 u64 64),(R Z1628 u64 64)⟩,(R u113 Z2555 113)⟩,⟨⟨Z285,Z4507,Z285,Z285⟩,⟨Z1148,(R (R (R Z5828 u56 56) u103 103) u120 120),Z1148,Z1148⟩,⟨Z1857,Z7553,Z1857,Z1857⟩,(R u49 Z2895 49)⟩,⟨⟨(R Z455 u77 77),Z4817,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨Z1309,(R Z6855 u64 64),Z1309,Z1309⟩,⟨Z2074,Z7664,Z2074,Z2074⟩,(R u127 (R Z3263 u125 125) 127)⟩,⟨⟨(R u16 (R u15 Z783 15) 16),Z5345,(R u16 (R u15 Z783 15) 16),(R u16 (R u15 Z783 15) 16)⟩,⟨(R u60 Z1428 60),Z7083,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2331 45),Z7773,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4006,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1032,(R (R Z5648 u56 56) u120 120),Z1032,Z1032⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z7378 u44 44) u108 108),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u113 Z2605 113)⟩,⟨⟨Z332,(R (R Z4607 u56 56) u120 120),Z332,Z332⟩,⟨Z1184,(R (R Z6724 u44 44) u108 108),Z1184,Z1184⟩,⟨Z1925,Z7580,Z1925,Z1925⟩,Z2978⟩,⟨⟨(R u78 Z504 78),Z4854,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨Z1347,(R Z6873 u64 64),Z1347,Z1347⟩,⟨Z2136,(R Z7687 u64 64),Z2136,Z2136⟩,Z3357⟩,⟨⟨Z905,(R (R Z5404 u56 56) u120 120),Z905,Z905⟩,⟨(R Z1462 u124 124),Z7113,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 (R u15 Z2386 15) 45),(R (R Z7800 u44 44) u108 108),(R u45 (R u15 Z2386 15) 45),(R u45 (R u15 Z2386 15) 45)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z967,Z5492,Z967,Z967⟩,⟨(R u29 Z1504 29),(R (R Z7152 u44 44) u108 108),(R u29 Z1504 29),(R u29 Z1504 29)⟩,⟨(R u113 Z2508 113),(R Z7841 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z183,(R (R Z4108 u56 56) u120 120),Z183,Z183⟩,⟨Z1099,(R (R Z5721 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1771,(R Z7511 u64 64),Z1771,Z1771⟩,(R u49 Z2682 49)⟩,⟨⟨Z366,Z4735,Z366,Z366⟩,⟨Z1222,Z6807,Z1222,Z1222⟩,⟨Z1969,(R (R Z7612 u44 44) u108 108),Z1969,Z1969⟩,(R u60 Z3061 60)⟩,⟨⟨Z565,Z4979,Z565,Z565⟩,⟨Z1388,(R Z6958 u64 64),Z1388,Z1388⟩,⟨(R Z2214 u44 44),(R (R (R Z7717 u44 44) u64 64) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3506⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3818,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z995,(R Z5561 u103 103),Z995,Z995⟩,⟨(R u29 (R u15 Z1556 15) 29),Z7248,(R u29 (R u15 Z1556 15) 29),(R u29 (R u15 Z1556 15) 29)⟩,(R u49 Z2526 49)⟩,⟨⟨(R u65 Z233 65),Z4427,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1131,(R (R Z5770 u56 56) u120 120),Z1131,Z1131⟩,⟨Z1825,Z7534,Z1825,Z1825⟩,(R Z2781 u120 120)⟩,⟨⟨Z398,Z4792,Z398,Z398⟩,⟨(R Z1251 u120 120),Z6834,(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨Z2035,(R (R Z7645 u44 44) u108 108),Z2035,Z2035⟩,(R Z3207 u125 125)⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z5027,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨Z1413,(R (R Z7009 u44 44) u108 108),Z1413,Z1413⟩,⟨(R u45 Z2306 45),(R (R Z7749 u44 44) u108 108),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3876,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1018,Z5603,Z1018,Z1018⟩,⟨Z1645,Z7329,Z1645,Z1645⟩,Z2574⟩,⟨⟨(R u78 Z291 78),Z4535,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1167,Z5845,Z1167,Z1167⟩,⟨(R Z1866 u108 108),(R Z7560 u64 64),(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u113 Z2933 113)⟩,⟨⟨Z488,Z4827,Z488,Z488⟩,⟨Z1322,Z6859,Z1322,Z1322⟩,⟨(R (R Z2081 u103 103) u120 120),(R (R Z7668 u44 44) u108 108),(R (R Z2081 u103 103) u120 120),(R (R Z2081 u103 103) u120 120)⟩,Z3306⟩,⟨⟨(R u16 (R u15 Z787 15) 16),(R (R Z5359 u56 56) u120 120),(R u16 (R u15 Z787 15) 16),(R u16 (R u15 Z787 15) 16)⟩,⟨(R u60 Z1433 60),(R (R Z7088 u44 44) u108 108),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2337 45),(R (R Z7777 u44 44) u108 108),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3632⟩⟩,⟨⟨⟨Z139,Z4023,Z139,Z139⟩,⟨Z1036,Z5661,Z1036,Z1036⟩,⟨Z1712,Z7489,Z1712,Z1712⟩,(R u113 Z2615 113)⟩,⟨⟨(R (R Z350 u79 79) u103 103),(R (R (R Z4634 u56 56) u103 103) u120 120),(R (R Z350 u79 79) u103 103),(R (R Z350 u79 79) u103 103)⟩,⟨Z1196,(R (R Z6741 u44 44) u108 108),Z1196,Z1196⟩,⟨Z1937,(R Z7587 u64 64),Z1937,Z1937⟩,(R Z2995 u124 124)⟩,⟨⟨(R u15 Z519 15),Z4863,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1352,(R Z6882 u64 64),Z1352,Z1352⟩,⟨(R Z2159 u44 44),Z7694,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3373⟩,⟨⟨Z920,Z5420,Z920,Z920⟩,⟨(R u29 Z1470 29),Z7120,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2409 109),Z7808,(R u109 Z2409 109),(R u109 Z2409 109)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3761,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z979,(R (R Z5504 u56 56) u120 120),Z979,Z979⟩,⟨(R u93 Z1527 93),(R (R Z7156 u44 44) u108 108),(R u93 Z1527 93),(R u93 Z1527 93)⟩,(R u113 Z2512 113)⟩,⟨⟨Z187,Z4323,Z187,Z187⟩,⟨Z1108,(R Z5730 u103 103),Z1108,Z1108⟩,⟨Z1800,Z7516,Z1800,Z1800⟩,(R u113 Z2714 113)⟩,⟨⟨(R u16 Z370 16),Z4740,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1228,Z6813,Z1228,Z1228⟩,⟨Z1974,(R (R (R Z7617 u44 44) u64 64) u108 108),Z1974,Z1974⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z573,(R (R Z4998 u56 56) u120 120),Z573,Z573⟩,⟨Z1394,Z6971,Z1394,Z1394⟩,⟨Z2232,(R Z7731 u64 64),Z2232,Z2232⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3854,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z999,(R (R Z5568 u56 56) u120 120),Z999,Z999⟩,⟨(R u93 Z1580 93),Z7307,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R u49 Z2531 49)⟩,⟨⟨(R Z268 u14 14),(R (R Z4454 u56 56) u120 120),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1137,Z5797,Z1137,Z1137⟩,⟨Z1834,(R (R Z7539 u44 44) u108 108),Z1834,Z1834⟩,(R Z2786 u120 120)⟩,⟨⟨(R Z404 u80 80),Z4799,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u29 Z1255 29),(R (R Z6841 u44 44) u108 108),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2045,Z7652,Z2045,Z2045⟩,(R u127 Z3243 127)⟩,⟨⟨(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R Z5047 u56 56) u120 120),(R (R u78 (R Z718 u77 77) 78) u80 80),(R (R u78 (R Z718 u77 77) 78) u80 80)⟩,⟨(R u60 Z1417 60),(R (R Z7017 u44 44) u108 108),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u109 Z2314 109),(R (R (R Z7753 u44 44) u64 64) u108 108),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3881,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1023,(R (R Z5613 u56 56) u120 120),Z1023,Z1023⟩,⟨(R Z1655 u80 80),Z7345,(R Z1655 u80 80),(R Z1655 u80 80)⟩,(R u49 Z2587 49)⟩,⟨⟨Z303,Z4546,Z303,Z303⟩,⟨Z1172,(R (R Z5864 u56 56) u120 120),Z1172,Z1172⟩,⟨(R Z1870 u108 108),Z7568,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u60 Z2947 60)⟩,⟨⟨(R u78 Z496 78),Z4836,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1330,(R (R Z6863 u44 44) u108 108),Z1330,Z1330⟩,⟨(R u45 Z2090 45),(R (R (R Z7672 u44 44) u64 64) u108 108),(R u45 Z2090 45),(R u45 Z2090 45)⟩,Z3319⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5374 u103 103),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1444,Z7096,Z1444,Z1444⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (R (R Z7781 u44 44) u64 64) u108 108),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,Z3642⟩⟩,⟨⟨⟨Z166,(R (R Z4035 u56 56) u120 120),Z166,Z166⟩,⟨Z1040,Z5688,Z1040,Z1040⟩,⟨Z1730,(R (R Z7494 u44 44) u108 108),Z1730,Z1730⟩,Z2628⟩,⟨⟨Z354,Z4655,Z354,Z354⟩,⟨Z1200,(R (R Z6757 u44 44) u108 108),Z1200,Z1200⟩,⟨Z1946,Z7594,Z1946,Z1946⟩,(R u60 Z3003 60)⟩,⟨⟨Z542,Z4884,Z542,Z542⟩,⟨Z1357,(R (R Z6894 u44 44) u108 108),Z1357,Z1357⟩,⟨Z2180,Z7700,Z2180,Z2180⟩,Z3385⟩,⟨⟨Z930,(R (R Z5439 u56 56) u120 120),Z930,Z930⟩,⟨(R u29 Z1477 29),Z7132,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R (R Z2456 u44 44) u64 64),(R Z7816 u64 64),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3712⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3719,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z936,Z5462,Z936,Z936⟩,⟨(R u93 Z1486 93),Z7140,(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2485 u80 80),(R (R (R Z7822 u44 44) u64 64) u108 108),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z175,Z4079,Z175,Z175⟩,⟨(R u93 Z1076 93),(R Z5709 u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1759,Z7501,Z1759,Z1759⟩,(R (R Z2675 u120 120) u124 124)⟩,⟨⟨Z359,(R (R Z4693 u56 56) u120 120),Z359,Z359⟩,⟨Z1206,Z6795,Z1206,Z1206⟩,⟨Z1954,(R Z7604 u64 64),Z1954,Z1954⟩,(R u127 Z3038 127)⟩,⟨⟨Z558,Z4896,Z558,Z558⟩,⟨Z1375,(R (R Z6925 u44 44) u108 108),Z1375,Z1375⟩,⟨(R Z2186 u108 108),Z7709,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3773,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z988,(R Z5534 u103 103),Z988,Z988⟩,⟨(R u93 (R u78 Z1532 78) 93),Z7202,(R u93 (R u78 Z1532 78) 93),(R u93 (R u78 Z1532 78) 93)⟩,(R u113 Z2517 113)⟩,⟨⟨Z194,(R (R Z4354 u56 56) u120 120),Z194,Z194⟩,⟨Z1118,Z5741,Z1118,Z1118⟩,⟨Z1815,Z7522,Z1815,Z1815⟩,Z2754⟩,⟨⟨Z383,Z4745,Z383,Z383⟩,⟨Z1235,(R (R Z6822 u44 44) u108 108),Z1235,Z1235⟩,⟨Z1987,(R Z7626 u64 64),Z1987,Z1987⟩,(R Z3180 u64 64)⟩,⟨⟨Z594,(R (R Z5008 u56 56) u120 120),Z594,Z594⟩,⟨Z1406,(R (R Z6994 u44 44) u108 108),Z1406,Z1406⟩,⟨(R Z2239 u108 108),(R Z7740 u64 64),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1004,(R (R Z5582 u56 56) u120 120),Z1004,Z1004⟩,⟨(R u127 (R u93 Z1594 93) 127),Z7314,(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,(R u113 Z2552 113)⟩,⟨⟨(R u78 Z281 78),Z4479,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1144,Z5809,Z1144,Z1144⟩,⟨Z1851,(R (R Z7550 u44 44) u108 108),Z1851,Z1851⟩,(R u127 Z2828 127)⟩,⟨⟨(R u65 Z441 65),(R (R Z4809 u56 56) u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u93 Z1293 93),(R (R Z6849 u44 44) u108 108),(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2067,(R (R Z7660 u44 44) u108 108),Z2067,Z2067⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R u16 (R u15 Z729 15) 16),Z5329,(R u16 (R u15 Z729 15) 16),(R u16 (R u15 Z729 15) 16)⟩,⟨(R u60 Z1423 60),Z7060,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R Z7769 u44 44) u108 108),(R (R u109 (R Z2328 u77 77) 109) u125 125),(R (R u109 (R Z2328 u77 77) 109) u125 125)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1029,(R (R Z5639 u56 56) u120 120),Z1029,Z1029⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7363 u44 44) u108 108),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2602 113)⟩,⟨⟨(R u15 Z320 15),Z4595,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1179,Z6713,Z1179,Z1179⟩,⟨(R u109 Z1917 109),Z7575,(R u109 Z1917 109),(R u109 Z1917 109)⟩,(R u60 Z2961 60)⟩,⟨⟨Z501,Z4850,Z501,Z501⟩,⟨Z1341,(R (R (R Z6868 u44 44) u64 64) u108 108),Z1341,Z1341⟩,⟨(R u109 Z2122 109),(R Z7681 u64 64),(R u109 Z2122 109),(R u109 Z2122 109)⟩,Z3339⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5398,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1453,Z7107,Z1453,Z1453⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z7797 u44 44) u108 108),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3737,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z959,(R (R (R Z5484 u56 56) u103 103) u120 120),Z959,Z959⟩,⟨(R (R u93 (R Z1499 u77 77) 93) u125 125),Z7148,(R (R u93 (R Z1499 u77 77) 93) u125 125),(R (R u93 (R Z1499 u77 77) 93) u125 125)⟩,⟨(R u49 Z2505 49),(R (R Z7830 u44 44) u108 108),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z179,Z4102,Z179,Z179⟩,⟨Z1091,Z5718,Z1091,Z1091⟩,⟨Z1763,Z7508,Z1763,Z1763⟩,(R (R Z2679 u120 120) u124 124)⟩,⟨⟨Z363,Z4703,Z363,Z363⟩,⟨Z1213,Z6803,Z1213,Z1213⟩,⟨Z1964,Z7609,Z1964,Z1964⟩,(R Z3049 u124 124)⟩,⟨⟨Z562,(R (R Z4962 u56 56) u120 120),Z562,Z562⟩,⟨Z1383,(R (R Z6952 u44 44) u108 108),Z1383,Z1383⟩,⟨(R Z2210 u44 44),(R (R Z7713 u44 44) u108 108),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3806,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z992,(R (R Z5547 u56 56) u120 120),Z992,Z992⟩,⟨(R u93 (R u78 Z1536 78) 93),Z7209,(R u93 (R u78 Z1536 78) 93),(R u93 (R u78 Z1536 78) 93)⟩,Z2522⟩,⟨⟨(R u65 Z226 65),(R (R Z4406 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1122,(R (R Z5757 u56 56) u120 120),Z1122,Z1122⟩,⟨Z1821,(R Z7530 u64 64),Z1821,Z1821⟩,Z2777⟩,⟨⟨Z391,Z4785,Z391,Z391⟩,⟨Z1244,Z6831,Z1244,Z1244⟩,⟨Z2031,Z7637,Z2031,Z2031⟩,Z3195⟩,⟨⟨(R (R Z613 u80 80) u108 108),(R Z5021 u103 103),(R (R Z613 u80 80) u108 108),(R (R Z613 u80 80) u108 108)⟩,⟨Z1410,Z7004,Z1410,Z1410⟩,⟨(R u45 Z2299 45),Z7746,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3873,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1009,Z5599,Z1009,Z1009⟩,⟨Z1639,(R Z7319 u64 64),Z1639,Z1639⟩,(R u113 Z2556 113)⟩,⟨⟨(R u78 Z287 78),Z4519,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1154,(R Z5830 u103 103),Z1154,Z1154⟩,⟨Z1860,Z7554,Z1860,Z1860⟩,(R u113 Z2921 113)⟩,⟨⟨Z459,Z4821,Z459,Z459⟩,⟨Z1315,(R (R Z6856 u44 44) u108 108),Z1315,Z1315⟩,⟨(R (R Z2077 u103 103) u120 120),Z7665,(R (R Z2077 u103 103) u120 120),(R (R Z2077 u103 103) u120 120)⟩,(R u127 Z3293 127)⟩,⟨⟨(R u16 (R u15 Z784 15) 16),Z5347,(R u16 (R u15 Z784 15) 16),(R u16 (R u15 Z784 15) 16)⟩,⟨(R u60 Z1429 60),Z7084,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2332 45),Z7774,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4007,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1033,Z5654,Z1033,Z1033⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z7380 u44 44) u108 108),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u113 Z2612 113)⟩,⟨⟨(R Z347 u79 79),(R (R Z4608 u56 56) u120 120),(R Z347 u79 79),(R Z347 u79 79)⟩,⟨Z1187,Z6726,Z1187,Z1187⟩,⟨Z1928,(R (R Z7581 u44 44) u108 108),Z1928,Z1928⟩,Z2989⟩,⟨⟨Z509,(R (R Z4855 u56 56) u120 120),Z509,Z509⟩,⟨Z1348,Z6875,Z1348,Z1348⟩,⟨Z2156,Z7688,Z2156,Z2156⟩,Z3359⟩,⟨⟨Z906,(R (R Z5408 u56 56) u120 120),Z906,Z906⟩,⟨(R Z1463 u124 124),Z7115,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u45 Z2393 45),(R (R Z7801 u44 44) u108 108),(R u45 Z2393 45),(R u45 Z2393 45)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z968,(R (R Z5495 u56 56) u120 120),Z968,Z968⟩,⟨(R u29 Z1505 29),(R (R Z7153 u44 44) u108 108),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u113 Z2509 113),(R Z7845 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z184,Z4116,Z184,Z184⟩,⟨Z1101,Z5723,Z1101,Z1101⟩,⟨Z1788,Z7512,Z1788,Z1788⟩,Z2705⟩,⟨⟨(R u16 Z367 16),Z4736,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1224 u56 56),Z6810,(R Z1224 u56 56),(R Z1224 u56 56)⟩,⟨Z1971,(R (R Z7613 u44 44) u108 108),Z1971,Z1971⟩,(R u60 Z3067 60)⟩,⟨⟨(R u16 Z566 16),Z4980,(R u16 Z566 16),(R u16 Z566 16)⟩,⟨Z1390,Z6963,Z1390,Z1390⟩,⟨Z2229,Z7718,Z2229,Z2229⟩,Z3527⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3821,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z996,(R (R (R Z5562 u56 56) u103 103) u120 120),Z996,Z996⟩,⟨(R u29 Z1564 29),(R (R Z7258 u44 44) u108 108),(R u29 Z1564 29),(R u29 Z1564 29)⟩,(R u49 Z2528 49)⟩,⟨⟨(R Z244 u77 77),Z4442,(R Z244 u77 77),(R Z244 u77 77)⟩,⟨Z1132,(R (R Z5779 u56 56) u120 120),Z1132,Z1132⟩,⟨Z1828,Z7535,Z1828,Z1828⟩,(R Z2782 u120 120)⟩,⟨⟨(R Z400 u80 80),Z4794,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1252 u120 120),Z6836,(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨Z2039,Z7647,Z2039,Z2039⟩,(R Z3208 u125 125)⟩,⟨⟨(R (R Z617 u80 80) u108 108),(R (R (R Z5032 u56 56) u103 103) u120 120),(R (R Z617 u80 80) u108 108),(R (R Z617 u80 80) u108 108)⟩,⟨Z1414,Z7011,Z1414,Z1414⟩,⟨(R u45 Z2307 45),(R (R Z7750 u44 44) u108 108),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3877,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1020,(R (R Z5604 u56 56) u120 120),Z1020,Z1020⟩,⟨Z1647,Z7333,Z1647,Z1647⟩,Z2575⟩,⟨⟨(R u78 Z293 78),(R (R Z4538 u56 56) u120 120),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1169,(R (R Z5848 u56 56) u120 120),Z1169,Z1169⟩,⟨Z1867,(R Z7563 u64 64),Z1867,Z1867⟩,(R u113 Z2934 113)⟩,⟨⟨Z489,Z4831,Z489,Z489⟩,⟨Z1327,Z6860,Z1327,Z1327⟩,⟨(R Z2082 u120 120),(R (R Z7669 u44 44) u108 108),(R Z2082 u120 120),(R Z2082 u120 120)⟩,(R (R Z3316 u120 120) u124 124)⟩,⟨⟨(R u16 Z794 16),Z5364,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1440,Z7091,Z1440,Z1440⟩,⟨(R u109 Z2356 109),(R (R Z7778 u44 44) u108 108),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3633⟩⟩,⟨⟨⟨Z154,Z4030,Z154,Z154⟩,⟨Z1037,(R (R Z5668 u56 56) u120 120),Z1037,Z1037⟩,⟨Z1723,Z7490,Z1723,Z1723⟩,(R u113 Z2616 113)⟩,⟨⟨(R (R Z351 u79 79) u103 103),(R (R (R Z4635 u56 56) u103 103) u120 120),(R (R Z351 u79 79) u103 103),(R (R Z351 u79 79) u103 103)⟩,⟨Z1197,Z6743,Z1197,Z1197⟩,⟨Z1940,Z7589,Z1940,Z1940⟩,(R Z2996 u124 124)⟩,⟨⟨(R u15 Z524 15),(R (R Z4864 u56 56) u120 120),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1354,Z6887,Z1354,Z1354⟩,⟨Z2161,(R Z7696 u64 64),Z2161,Z2161⟩,Z3375⟩,⟨⟨Z921,Z5426,Z921,Z921⟩,⟨(R u29 Z1472 29),(R (R Z7121 u44 44) u108 108),(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u127 (R u109 Z2411 109) 127),Z7809,(R u127 (R u109 Z2411 109) 127),(R u127 (R u109 Z2411 109) 127)⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3762,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z983,Z5516,Z983,Z983⟩,⟨(R u93 Z1528 93),(R (R (R Z7157 u44 44) u64 64) u108 108),(R u93 Z1528 93),(R u93 Z1528 93)⟩,(R u113 Z2513 113)⟩,⟨⟨Z188,Z4326,Z188,Z188⟩,⟨Z1111,Z5733,Z1111,Z1111⟩,⟨Z1811,Z7517,Z1811,Z1811⟩,(R u113 Z2719 113)⟩,⟨⟨(R u16 Z371 16),Z4741,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1229,Z6815,Z1229,Z1229⟩,⟨Z1975,Z7618,Z1975,Z1975⟩,(R u45 (R u29 Z3124 29) 45)⟩,⟨⟨(R u16 Z576 16),Z5002,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1395,Z6974,Z1395,Z1395⟩,⟨Z2235,Z7733,Z2235,Z2235⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3855,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1000,Z5570,Z1000,Z1000⟩,⟨(R u93 Z1581 93),Z7308,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R u49 Z2532 49)⟩,⟨⟨(R Z269 u14 14),(R (R Z4455 u56 56) u120 120),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1139,(R (R Z5798 u56 56) u120 120),Z1139,Z1139⟩,⟨Z1837,(R (R Z7546 u44 44) u108 108),Z1837,Z1837⟩,Z2787⟩,⟨⟨(R Z405 u80 80),Z4800,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u93 Z1281 93),Z6843,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2048,(R (R Z7653 u44 44) u108 108),Z2048,Z2048⟩,(R u127 Z3244 127)⟩,⟨⟨(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R Z5052 u56 56) u120 120),(R (R u78 (R Z719 u77 77) 78) u80 80),(R (R u78 (R Z719 u77 77) 78) u80 80)⟩,⟨Z1419,(R (R Z7019 u44 44) u108 108),Z1419,Z1419⟩,⟨(R u109 Z2315 109),Z7756,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3973,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1024,(R (R Z5621 u56 56) u120 120),Z1024,Z1024⟩,⟨(R Z1656 u80 80),(R (R Z7346 u44 44) u108 108),(R Z1656 u80 80),(R Z1656 u80 80)⟩,(R u49 Z2588 49)⟩,⟨⟨(R u15 Z308 15),Z4547,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1173,Z6131,Z1173,Z1173⟩,⟨Z1871,Z7570,Z1871,Z1871⟩,(R u60 Z2949 60)⟩,⟨⟨(R u78 Z497 78),Z4838,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨Z1332,(R (R Z6864 u44 44) u108 108),Z1332,Z1332⟩,⟨(R u109 Z2110 109),Z7673,(R u109 Z2110 109),(R u109 Z2110 109)⟩,Z3320⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5378 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1445,Z7097,Z1445,Z1445⟩,⟨(R u109 Z2360 109),Z7784,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3644⟩⟩,⟨⟨⟨Z167,(R (R Z4036 u56 56) u120 120),Z167,Z167⟩,⟨Z1041,(R (R Z5689 u56 56) u120 120),Z1041,Z1041⟩,⟨Z1734,Z7495,Z1734,Z1734⟩,(R u60 Z2648 60)⟩,⟨⟨(R u16 Z355 16),(R (R Z4659 u56 56) u120 120),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1201,(R (R Z6772 u44 44) u108 108),Z1201,Z1201⟩,⟨Z1947,(R Z7596 u64 64),Z1947,Z1947⟩,(R u60 Z3008 60)⟩,⟨⟨Z546,(R (R Z4885 u56 56) u120 120),Z546,Z546⟩,⟨Z1359,Z6896,Z1359,Z1359⟩,⟨Z2182,(R Z7704 u64 64),Z2182,Z2182⟩,Z3460⟩,⟨⟨Z931,Z5441,Z931,Z931⟩,⟨(R u29 Z1479 29),Z7134,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨Z2469,(R (R Z7818 u44 44) u108 108),Z2469,Z2469⟩,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3722,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R Z5469 u56 56) u120 120),Z941,Z941⟩,⟨(R u93 Z1489 93),(R Z7144 u64 64),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R (R Z2486 u80 80) u108 108),(R (R Z7824 u44 44) u108 108),(R (R Z2486 u80 80) u108 108),(R (R Z2486 u80 80) u108 108)⟩⟩,⟨⟨Z176,Z4087,Z176,Z176⟩,⟨(R u93 Z1077 93),Z5712,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1760,Z7503,Z1760,Z1760⟩,(R (R Z2676 u120 120) u124 124)⟩,⟨⟨Z360,(R (R Z4694 u56 56) u120 120),Z360,Z360⟩,⟨Z1207,(R (R Z6799 u44 44) u108 108),Z1207,Z1207⟩,⟨Z1957,(R (R Z7605 u44 44) u108 108),Z1957,Z1957⟩,(R u127 Z3042 127)⟩,⟨⟨(R Z559 u79 79),(R (R Z4899 u56 56) u120 120),(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1380,Z6948,Z1380,Z1380⟩,⟨(R Z2188 u108 108),Z7710,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3774,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z989,Z5537,Z989,Z989⟩,⟨(R u93 Z1533 93),Z7204,(R u93 Z1533 93),(R u93 Z1533 93)⟩,(R u113 Z2518 113)⟩,⟨⟨(R u1 Z195 1),(R (R Z4355 u56 56) u120 120),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1119,(R (R Z5743 u56 56) u120 120),Z1119,Z1119⟩,⟨(R Z1817 u103 103),(R (R Z7524 u44 44) u108 108),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R Z2757 u56 56)⟩,⟨⟨Z385,(R (R Z4747 u56 56) u120 120),Z385,Z385⟩,⟨Z1238,Z6823,Z1238,Z1238⟩,⟨Z1996,Z7633,Z1996,Z1996⟩,(R Z3181 u64 64)⟩,⟨⟨Z599,Z5010,Z599,Z599⟩,⟨Z1407,Z6998,Z1407,Z1407⟩,⟨(R Z2240 u108 108),(R (R Z7741 u44 44) u108 108),(R Z2240 u108 108),(R Z2240 u108 108)⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1005,Z5587,Z1005,Z1005⟩,⟨Z1606,Z7315,Z1606,Z1606⟩,(R u113 Z2553 113)⟩,⟨⟨(R u78 Z282 78),Z4487,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1145,(R (R Z5812 u56 56) u120 120),Z1145,Z1145⟩,⟨Z1854,(R (R (R Z7551 u44 44) u64 64) u108 108),Z1854,Z1854⟩,(R u127 Z2831 127)⟩,⟨⟨(R u65 Z447 65),Z4814,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1304,Z6851,Z1304,Z1304⟩,⟨Z2069,Z7662,Z2069,Z2069⟩,(R u127 (R Z3260 u125 125) 127)⟩,⟨⟨(R u15 (R Z750 u13 13) 15),Z5335,(R u15 (R Z750 u13 13) 15),(R u15 (R Z750 u13 13) 15)⟩,⟨Z1424,(R (R Z7061 u44 44) u108 108),Z1424,Z1424⟩,⟨Z2329,Z7771,Z2329,Z2329⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3999,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1030,(R (R Z5643 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7375,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u113 Z2603 113)⟩,⟨⟨Z323,Z4603,Z323,Z323⟩,⟨Z1180,Z6719,Z1180,Z1180⟩,⟨(R Z1920 u103 103),(R Z7577 u64 64),(R Z1920 u103 103),(R Z1920 u103 103)⟩,(R u60 Z2962 60)⟩,⟨⟨(R u78 Z502 78),(R Z4851 u103 103),(R u78 Z502 78),(R u78 Z502 78)⟩,⟨Z1343,Z6869,Z1343,Z1343⟩,⟨(R u109 Z2128 109),Z7685,(R u109 Z2128 109),(R u109 Z2128 109)⟩,Z3351⟩,⟨⟨Z883,(R (R Z5399 u56 56) u120 120),Z883,Z883⟩,⟨Z1456,Z7110,Z1456,Z1456⟩,⟨(R u45 Z2383 45),(R (R Z7798 u44 44) u108 108),(R u45 Z2383 45),(R u45 Z2383 45)⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3738,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z960,Z5489,Z960,Z960⟩,⟨(R u29 Z1501 29),Z7149,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u113 Z2506 113),(R (R (R Z7831 u44 44) u64 64) u108 108),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z181,(R (R Z4106 u56 56) u120 120),Z181,Z181⟩,⟨Z1095,Z5719,Z1095,Z1095⟩,⟨Z1765,Z7509,Z1765,Z1765⟩,(R (R Z2680 u120 120) u124 124)⟩,⟨⟨(R u16 Z364 16),(R (R Z4714 u56 56) u120 120),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1215,(R Z6805 u64 64),Z1215,Z1215⟩,⟨Z1966,Z7610,Z1966,Z1966⟩,(R u60 Z3054 60)⟩,⟨⟨(R Z563 u79 79),(R Z4971 u103 103),(R Z563 u79 79),(R Z563 u79 79)⟩,⟨Z1384,Z6954,Z1384,Z1384⟩,⟨(R Z2211 u44 44),(R (R Z7715 u44 44) u108 108),(R Z2211 u44 44),(R Z2211 u44 44)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3813,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z993,Z5554,Z993,Z993⟩,⟨(R u29 Z1554 29),Z7228,(R u29 Z1554 29),(R u29 Z1554 29)⟩,(R u49 Z2523 49)⟩,⟨⟨(R u65 Z227 65),(R (R Z4408 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1124,(R Z5763 u103 103),Z1124,Z1124⟩,⟨Z1822,(R (R Z7532 u44 44) u108 108),Z1822,Z1822⟩,Z2778⟩,⟨⟨Z392,Z4787,Z392,Z392⟩,⟨(R Z1249 u120 120),(R (R Z6832 u44 44) u108 108),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨Z2032,(R Z7642 u64 64),Z2032,Z2032⟩,(R Z3205 u125 125)⟩,⟨⟨(R (R Z614 u80 80) u108 108),Z5022,(R (R Z614 u80 80) u108 108),(R (R Z614 u80 80) u108 108)⟩,⟨Z1411,Z7006,Z1411,Z1411⟩,⟨(R u45 Z2302 45),(R Z7747 u64 64),(R u45 Z2302 45),(R u45 Z2302 45)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3874,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1016,(R Z5600 u103 103),Z1016,Z1016⟩,⟨Z1641,(R (R Z7325 u44 44) u108 108),Z1641,Z1641⟩,(R u113 Z2557 113)⟩,⟨⟨(R u78 Z288 78),Z4527,(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1155,(R (R (R Z5833 u56 56) u103 103) u120 120),Z1155,Z1155⟩,⟨Z1863,(R Z7556 u64 64),Z1863,Z1863⟩,(R u113 Z2927 113)⟩,⟨⟨Z475,(R (R Z4822 u56 56) u120 120),Z475,Z475⟩,⟨Z1316,Z6857,Z1316,Z1316⟩,⟨(R (R Z2079 u103 103) u120 120),(R Z7666 u64 64),(R (R Z2079 u103 103) u120 120),(R (R Z2079 u103 103) u120 120)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u16 (R u15 Z785 15) 16),Z5350,(R u16 (R u15 Z785 15) 16),(R u16 (R u15 Z785 15) 16)⟩,⟨(R u60 Z1431 60),Z7085,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2334 45),(R Z7775 u64 64),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4015,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1034,Z5658,Z1034,Z1034⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z7381 u44 44) u108 108),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R u113 Z2613 113)⟩,⟨⟨(R (R Z348 u79 79) u103 103),Z4615,(R (R Z348 u79 79) u103 103),(R (R Z348 u79 79) u103 103)⟩,⟨Z1193,Z6736,Z1193,Z1193⟩,⟨Z1930,Z7582,Z1930,Z1930⟩,(R Z2993 u124 124)⟩,⟨⟨Z512,Z4857,Z512,Z512⟩,⟨Z1349,(R Z6877 u64 64),Z1349,Z1349⟩,⟨(R Z2157 u44 44),Z7689,(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3361⟩,⟨⟨Z907,Z5410,Z907,Z907⟩,⟨(R Z1464 u124 124),(R Z7117 u64 64),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u45 (R u15 Z2395 15) 45),(R (R (R Z7802 u44 44) u64 64) u108 108),(R u45 (R u15 Z2395 15) 45),(R u45 (R u15 Z2395 15) 45)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3759,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R (R Z5499 u56 56) u120 120),Z969,Z969⟩,⟨(R u29 Z1507 29),(R (R Z7154 u44 44) u108 108),(R u29 Z1507 29),(R u29 Z1507 29)⟩,⟨(R u113 Z2510 113),(R Z7847 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z185,(R (R Z4298 u56 56) u120 120),Z185,Z185⟩,⟨Z1102,(R Z5727 u103 103),Z1102,Z1102⟩,⟨Z1789,Z7513,Z1789,Z1789⟩,(R u113 Z2708 113)⟩,⟨⟨(R u16 Z368 16),Z4737,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1226 u56 56),(R (R Z6811 u44 44) u108 108),(R Z1226 u56 56),(R Z1226 u56 56)⟩,⟨Z1972,(R (R Z7614 u44 44) u108 108),Z1972,Z1972⟩,(R (R u60 (R Z3075 u44 44) 60) u64 64)⟩,⟨⟨(R u16 Z570 16),(R (R Z4987 u56 56) u120 120),(R u16 Z570 16),(R u16 Z570 16)⟩,⟨Z1391,Z6968,Z1391,Z1391⟩,⟨Z2230,Z7724,Z2230,Z2230⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3823,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z997,(R Z5564 u103 103),Z997,Z997⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R Z7272 u44 44) u108 108),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,(R u49 Z2529 49)⟩,⟨⟨Z247,Z4443,Z247,Z247⟩,⟨Z1133,(R (R Z5784 u56 56) u120 120),Z1133,Z1133⟩,⟨Z1830,Z7537,Z1830,Z1830⟩,(R Z2783 u120 120)⟩,⟨⟨(R Z401 u80 80),(R (R Z4795 u56 56) u120 120),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1253 u120 120),(R Z6838 u64 64),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨Z2041,Z7649,Z2041,Z2041⟩,(R Z3209 u125 125)⟩,⟨⟨(R u78 Z714 78),(R (R Z5038 u56 56) u120 120),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1415,Z7012,Z1415,Z1415⟩,⟨(R u45 (R Z2312 u13 13) 45),(R (R Z7751 u44 44) u108 108),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1021,Z5606,Z1021,Z1021⟩,⟨Z1650,(R (R Z7336 u44 44) u108 108),Z1650,Z1650⟩,(R u49 Z2578 49)⟩,⟨⟨Z296,(R (R Z4539 u56 56) u120 120),Z296,Z296⟩,⟨Z1170,(R (R Z5853 u56 56) u120 120),Z1170,Z1170⟩,⟨(R Z1868 u108 108),(R Z7565 u64 64),(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u113 Z2939 113)⟩,⟨⟨(R u78 Z491 78),Z4833,(R u78 Z491 78),(R u78 Z491 78)⟩,⟨Z1328,Z6861,Z1328,Z1328⟩,⟨Z2083,(R (R Z7670 u44 44) u108 108),Z2083,Z2083⟩,Z3317⟩,⟨⟨(R u16 Z795 16),Z5368,(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1441,Z7092,Z1441,Z1441⟩,⟨(R u109 Z2357 109),(R (R Z7779 u44 44) u108 108),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3639⟩⟩,⟨⟨⟨Z159,Z4031,Z159,Z159⟩,⟨Z1038,(R (R Z5676 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1725,Z7491,Z1725,Z1725⟩,(R u113 Z2617 113)⟩,⟨⟨(R (R Z352 u79 79) u103 103),(R (R (R Z4636 u56 56) u103 103) u120 120),(R (R Z352 u79 79) u103 103),(R (R Z352 u79 79) u103 103)⟩,⟨Z1198,Z6745,Z1198,Z1198⟩,⟨Z1943,(R (R Z7590 u44 44) u108 108),Z1943,Z1943⟩,(R Z2998 u124 124)⟩,⟨⟨(R u15 Z531 15),(R (R Z4872 u56 56) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1355,Z6889,Z1355,Z1355⟩,⟨(R Z2162 u44 44),Z7697,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3382⟩,⟨⟨Z922,(R (R Z5427 u56 56) u120 120),Z922,Z922⟩,⟨(R u29 Z1473 29),(R Z7127 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u127 (R u109 Z2420 109) 127),(R Z7811 u64 64),(R u127 (R u109 Z2420 109) 127),(R u127 (R u109 Z2420 109) 127)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3763,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z984,(R (R Z5517 u56 56) u120 120),Z984,Z984⟩,⟨(R u93 (R u78 Z1529 78) 93),Z7164,(R u93 (R u78 Z1529 78) 93),(R u93 (R u78 Z1529 78) 93)⟩,(R u113 Z2514 113)⟩,⟨⟨Z189,Z4327,Z189,Z189⟩,⟨Z1114,(R (R Z5734 u56 56) u120 120),Z1114,Z1114⟩,⟨(R Z1812 u103 103),Z7518,(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u113 Z2720 113)⟩,⟨⟨Z372,Z4742,Z372,Z372⟩,⟨Z1230,(R Z6817 u64 64),Z1230,Z1230⟩,⟨Z1976,Z7620,Z1976,Z1976⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨(R u16 Z577 16),Z5003,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1396,(R (R Z6975 u44 44) u108 108),Z1396,Z1396⟩,⟨(R Z2236 u108 108),(R (R Z7734 u44 44) u108 108),(R Z2236 u108 108),(R Z2236 u108 108)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1001,(R (R Z5573 u56 56) u120 120),Z1001,Z1001⟩,⟨(R u127 (R u93 Z1583 93) 127),Z7309,(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,(R u113 Z2549 113)⟩,⟨⟨Z270,Z4462,Z270,Z270⟩,⟨Z1140,Z5800,Z1140,Z1140⟩,⟨Z1845,(R (R Z7547 u44 44) u108 108),Z1845,Z1845⟩,Z2806⟩,⟨⟨Z406,Z4802,Z406,Z406⟩,⟨(R u93 Z1286 93),Z6845,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R Z2053 u56 56),Z7655,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u127 Z3245 127)⟩,⟨⟨(R (R u78 (R Z720 u77 77) 78) u80 80),Z5313,(R (R u78 (R Z720 u77 77) 78) u80 80),(R (R u78 (R Z720 u77 77) 78) u80 80)⟩,⟨(R u60 Z1420 60),Z7028,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u109 Z2318 109),Z7760,(R u109 Z2318 109),(R u109 Z2318 109)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3974,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1025,(R (R (R Z5628 u56 56) u103 103) u120 120),Z1025,Z1025⟩,⟨(R Z1657 u80 80),Z7348,(R Z1657 u80 80),(R Z1657 u80 80)⟩,(R u49 Z2589 49)⟩,⟨⟨(R u15 Z309 15),(R (R Z4574 u56 56) u120 120),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1175,Z6159,Z1175,Z1175⟩,⟨(R u45 Z1873 45),(R (R Z7571 u44 44) u108 108),(R u45 Z1873 45),(R u45 Z1873 45)⟩,(R u60 Z2950 60)⟩,⟨⟨(R u78 Z498 78),Z4844,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1333,(R (R Z6865 u44 44) u108 108),Z1333,Z1333⟩,⟨(R u109 Z2115 109),Z7675,(R u109 Z2115 109),(R u109 Z2115 109)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5385,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1447,Z7099,Z1447,Z1447⟩,⟨(R u109 (R u78 Z2362 78) 109),Z7788,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,Z3645⟩⟩,⟨⟨⟨Z172,Z4043,Z172,Z172⟩,⟨Z1042,(R (R Z5698 u56 56) u120 120),Z1042,Z1042⟩,⟨Z1735,Z7496,Z1735,Z1735⟩,(R Z2651 u56 56)⟩,⟨⟨Z356,Z4666,Z356,Z356⟩,⟨Z1202,(R Z6778 u64 64),Z1202,Z1202⟩,⟨Z1948,Z7597,Z1948,Z1948⟩,(R u60 Z3009 60)⟩,⟨⟨Z547,Z4887,Z547,Z547⟩,⟨Z1360,Z6898,Z1360,Z1360⟩,⟨(R Z2183 u108 108),(R (R Z7705 u44 44) u108 108),(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3463⟩,⟨⟨Z932,(R (R Z5450 u56 56) u120 120),Z932,Z932⟩,⟨(R u29 (R Z1483 u13 13) 29),(R Z7136 u64 64),(R u29 (R Z1483 u13 13) 29),(R u29 (R Z1483 u13 13) 29)⟩,⟨Z2475,(R (R Z7819 u44 44) u108 108),Z2475,Z2475⟩,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3733,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z957,Z5471,Z957,Z957⟩,⟨(R u93 Z1490 93),(R (R Z7145 u44 44) u108 108),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2487 u80 80) u108 108),(R (R Z7825 u44 44) u108 108),(R (R Z2487 u80 80) u108 108),(R (R Z2487 u80 80) u108 108)⟩⟩,⟨⟨Z177,Z4088,Z177,Z177⟩,⟨(R u93 Z1082 93),(R (R Z5713 u56 56) u120 120),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1761,(R (R Z7505 u44 44) u108 108),Z1761,Z1761⟩,(R Z2677 u120 120)⟩,⟨⟨(R u16 Z361 16),(R (R Z4695 u56 56) u120 120),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1209,Z6800,Z1209,Z1209⟩,⟨Z1960,Z7607,Z1960,Z1960⟩,(R u127 Z3043 127)⟩,⟨⟨(R Z560 u79 79),(R (R Z4948 u56 56) u120 120),(R Z560 u79 79),(R Z560 u79 79)⟩,⟨Z1381,Z6949,Z1381,Z1381⟩,⟨Z2189,(R Z7711 u64 64),Z2189,Z2189⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3793,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z990,(R (R Z5538 u56 56) u120 120),Z990,Z990⟩,⟨(R u93 (R u78 Z1534 78) 93),Z7206,(R u93 (R u78 Z1534 78) 93),(R u93 (R u78 Z1534 78) 93)⟩,(R u113 Z2519 113)⟩,⟨⟨(R Z218 u13 13),(R (R Z4356 u56 56) u120 120),(R Z218 u13 13),(R Z218 u13 13)⟩,⟨Z1120,Z5745,Z1120,Z1120⟩,⟨Z1818,Z7525,Z1818,Z1818⟩,Z2768⟩,⟨⟨Z386,Z4749,Z386,Z386⟩,⟨Z1239,Z6826,Z1239,Z1239⟩,⟨Z1999,Z7635,Z1999,Z1999⟩,(R Z3182 u64 64)⟩,⟨⟨Z605,(R Z5013 u103 103),Z605,Z605⟩,⟨Z1408,Z7001,Z1408,Z1408⟩,⟨Z2241,Z7743,Z2241,Z2241⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1007,Z5593,Z1007,Z1007⟩,⟨(R u16 Z1623 16),Z7316,(R u16 Z1623 16),(R u16 Z1623 16)⟩,(R u113 Z2554 113)⟩,⟨⟨(R u78 Z284 78),(R (R Z4498 u56 56) u120 120),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1147,(R (R (R Z5819 u56 56) u103 103) u120 120),Z1147,Z1147⟩,⟨Z1856,Z7552,Z1856,Z1856⟩,(R (R Z2836 u103 103) u120 120)⟩,⟨⟨(R u65 Z452 65),Z4815,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1307,Z6853,Z1307,Z1307⟩,⟨Z2071,Z7663,Z2071,Z2071⟩,(R u127 (R Z3261 u125 125) 127)⟩,⟨⟨(R u16 (R u15 Z782 15) 16),(R (R Z5336 u56 56) u120 120),(R u16 (R u15 Z782 15) 16),(R u16 (R u15 Z782 15) 16)⟩,⟨(R u60 Z1426 60),Z7082,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2330 45),Z7772,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4003,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1031,Z5645,Z1031,Z1031⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z7377 u44 44) u108 108),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2604 113)⟩,⟨⟨Z329,(R (R Z4606 u56 56) u120 120),Z329,Z329⟩,⟨Z1181,Z6723,Z1181,Z1181⟩,⟨Z1924,Z7578,Z1924,Z1924⟩,Z2965⟩,⟨⟨(R u78 Z503 78),Z4852,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1344,Z6871,Z1344,Z1344⟩,⟨Z2133,(R Z7686 u64 64),Z2133,Z2133⟩,Z3352⟩,⟨⟨Z894,Z5401,Z894,Z894⟩,⟨(R Z1461 u124 124),(R (R Z7111 u44 44) u108 108),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨(R u45 Z2384 45),(R (R Z7799 u44 44) u108 108),(R u45 Z2384 45),(R u45 Z2384 45)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3739,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z962,(R (R Z5490 u56 56) u120 120),Z962,Z962⟩,⟨(R u29 Z1502 29),(R Z7151 u64 64),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u113 Z2507 113),(R (R (R Z7832 u44 44) u64 64) u108 108),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,(R (R Z4107 u56 56) u120 120),Z182,Z182⟩,⟨Z1096,Z5720,Z1096,Z1096⟩,⟨Z1770,Z7510,Z1770,Z1770⟩,Z2681⟩,⟨⟨Z365,(R (R Z4715 u56 56) u120 120),Z365,Z365⟩,⟨Z1218,Z6806,Z1218,Z1218⟩,⟨Z1968,(R Z7611 u64 64),Z1968,Z1968⟩,(R u60 Z3056 60)⟩,⟨⟨(R Z564 u79 79),(R (R Z4975 u56 56) u120 120),(R Z564 u79 79),(R Z564 u79 79)⟩,⟨Z1385,Z6956,Z1385,Z1385⟩,⟨(R Z2212 u44 44),(R (R Z7716 u44 44) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3505⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3816,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z994,(R (R Z5555 u56 56) u120 120),Z994,Z994⟩,⟨(R u29 Z1555 29),(R (R Z7241 u44 44) u108 108),(R u29 Z1555 29),(R u29 Z1555 29)⟩,(R u49 Z2525 49)⟩,⟨⟨(R u65 Z232 65),Z4426,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1127,(R (R (R Z5764 u56 56) u103 103) u120 120),Z1127,Z1127⟩,⟨Z1824,Z7533,Z1824,Z1824⟩,Z2780⟩,⟨⟨Z395,Z4788,Z395,Z395⟩,⟨(R Z1250 u120 120),Z6833,(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨Z2034,Z7644,Z2034,Z2034⟩,(R Z3206 u125 125)⟩,⟨⟨(R Z615 u108 108),(R (R Z5025 u56 56) u120 120),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1412,(R Z7008 u64 64),Z1412,Z1412⟩,⟨(R u45 Z2303 45),(R (R Z7748 u44 44) u108 108),(R u45 Z2303 45),(R u45 Z2303 45)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1017,Z5601,Z1017,Z1017⟩,⟨Z1643,Z7327,Z1643,Z1643⟩,(R u113 Z2558 113)⟩,⟨⟨(R u78 Z290 78),Z4534,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1158,(R (R Z5843 u56 56) u120 120),Z1158,Z1158⟩,⟨(R Z1865 u108 108),Z7558,(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z486 78),Z4824,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1321,Z6858,Z1321,Z1321⟩,⟨(R (R Z2080 u103 103) u120 120),(R (R Z7667 u44 44) u108 108),(R (R Z2080 u103 103) u120 120),(R (R Z2080 u103 103) u120 120)⟩,(R u127 Z3300 127)⟩,⟨⟨(R u16 (R u15 Z786 15) 16),Z5358,(R u16 (R u15 Z786 15) 16),(R u16 (R u15 Z786 15) 16)⟩,⟨(R u60 Z1432 60),Z7086,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2335 45),(R (R Z7776 u44 44) u108 108),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4019 u103 103),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1035,(R (R Z5659 u56 56) u120 120),Z1035,Z1035⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R (R Z7382 u44 44) u64 64) u108 108),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R u113 Z2614 113)⟩,⟨⟨(R Z349 u103 103),(R Z4631 u103 103),(R Z349 u103 103),(R Z349 u103 103)⟩,⟨Z1195,Z6740,Z1195,Z1195⟩,⟨Z1936,Z7583,Z1936,Z1936⟩,(R Z2994 u124 124)⟩,⟨⟨(R u15 Z518 15),(R Z4860 u103 103),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1350,(R Z6880 u64 64),Z1350,Z1350⟩,⟨(R Z2158 u44 44),(R (R Z7690 u44 44) u108 108),(R Z2158 u44 44),(R Z2158 u44 44)⟩,Z3372⟩,⟨⟨Z908,(R (R Z5413 u56 56) u120 120),Z908,Z908⟩,⟨(R Z1465 u124 124),Z7118,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 (R u15 Z2397 15) 45),Z7805,(R u45 (R u15 Z2397 15) 45),(R u45 (R u15 Z2397 15) 45)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3760,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z970,Z5501,Z970,Z970⟩,⟨(R u29 Z1509 29),(R (R Z7155 u44 44) u108 108),(R u29 Z1509 29),(R u29 Z1509 29)⟩,(R u113 Z2511 113)⟩,⟨⟨Z186,Z4319,Z186,Z186⟩,⟨Z1107,(R (R (R Z5728 u56 56) u103 103) u120 120),Z1107,Z1107⟩,⟨Z1799,(R (R Z7515 u44 44) u108 108),Z1799,Z1799⟩,(R u113 Z2713 113)⟩,⟨⟨Z369,Z4739,Z369,Z369⟩,⟨(R Z1227 u56 56),Z6812,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z1973,(R (R Z7615 u44 44) u108 108),Z1973,Z1973⟩,(R (R u60 (R Z3078 u44 44) 60) u64 64)⟩,⟨⟨(R u16 Z571 16),Z4991,(R u16 Z571 16),(R u16 Z571 16)⟩,⟨Z1393,(R Z6970 u64 64),Z1393,Z1393⟩,⟨Z2231,(R Z7726 u64 64),Z2231,Z2231⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3830,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z998,Z5567,Z998,Z998⟩,⟨(R u29 (R u15 Z1567 15) 29),(R Z7286 u64 64),(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,(R u49 Z2530 49)⟩,⟨⟨Z263,Z4451,Z263,Z263⟩,⟨Z1135,(R (R (R Z5792 u56 56) u103 103) u120 120),Z1135,Z1135⟩,⟨Z1831,(R Z7538 u64 64),Z1831,Z1831⟩,(R Z2784 u120 120)⟩,⟨⟨(R Z403 u80 80),Z4797,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨Z1254,Z6840,Z1254,Z1254⟩,⟨Z2043,(R Z7651 u64 64),Z2043,Z2043⟩,(R u127 Z3242 127)⟩,⟨⟨(R u78 Z715 78),(R (R Z5043 u56 56) u120 120),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1416,(R (R Z7016 u44 44) u108 108),Z1416,Z1416⟩,⟨(R u109 Z2313 109),(R (R Z7752 u44 44) u108 108),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3879,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1022,Z5610,Z1022,Z1022⟩,⟨(R Z1653 u80 80),Z7340,(R Z1653 u80 80),(R Z1653 u80 80)⟩,(R u49 Z2579 49)⟩,⟨⟨Z300,(R (R Z4540 u56 56) u120 120),Z300,Z300⟩,⟨Z1171,(R (R Z5858 u56 56) u120 120),Z1171,Z1171⟩,⟨(R Z1869 u108 108),Z7567,(R Z1869 u108 108),(R Z1869 u108 108)⟩,Z2946⟩,⟨⟨(R u78 Z492 78),(R (R Z4834 u56 56) u120 120),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1329,(R Z6862 u64 64),Z1329,Z1329⟩,⟨(R u45 Z2084 45),(R (R Z7671 u44 44) u108 108),(R u45 Z2084 45),(R u45 Z2084 45)⟩,Z3318⟩,⟨⟨(R u16 Z797 16),(R (R Z5369 u56 56) u120 120),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1442,(R Z7094 u64 64),Z1442,Z1442⟩,⟨(R u109 Z2358 109),(R (R Z7780 u44 44) u108 108),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3641⟩⟩,⟨⟨⟨Z162,(R (R Z4034 u56 56) u120 120),Z162,Z162⟩,⟨Z1039,(R (R (R Z5683 u56 56) u103 103) u120 120),Z1039,Z1039⟩,⟨Z1729,Z7492,Z1729,Z1729⟩,Z2626⟩,⟨⟨Z353,(R Z4643 u103 103),Z353,Z353⟩,⟨Z1199,(R Z6747 u64 64),Z1199,Z1199⟩,⟨Z1945,Z7592,Z1945,Z1945⟩,Z2999⟩,⟨⟨Z541,(R (R (R Z4879 u56 56) u103 103) u120 120),Z541,Z541⟩,⟨Z1356,Z6893,Z1356,Z1356⟩,⟨Z2171,(R (R Z7698 u44 44) u108 108),Z2171,Z2171⟩,Z3384⟩,⟨⟨Z923,Z5432,Z923,Z923⟩,⟨(R u29 Z1474 29),(R (R Z7130 u44 44) u108 108),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨Z2435,(R Z7814 u64 64),Z2435,Z2435⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3765,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z985,Z5527,Z985,Z985⟩,⟨(R u93 Z1530 93),(R Z7166 u64 64),(R u93 Z1530 93),(R u93 Z1530 93)⟩,(R u113 Z2515 113)⟩,⟨⟨Z190,Z4343,Z190,Z190⟩,⟨Z1116,Z5736,Z1116,Z1116⟩,⟨(R Z1813 u103 103),Z7519,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R Z2731 u125 125)⟩,⟨⟨(R u16 Z373 16),(R Z4743 u103 103),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1232,Z6818,Z1232,Z1232⟩,⟨Z1983,(R Z7622 u64 64),Z1983,Z1983⟩,Z3158⟩,⟨⟨(R u16 Z582 16),(R Z5004 u103 103),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1401,Z6979,Z1401,Z1401⟩,⟨(R Z2237 u108 108),Z7736,(R Z2237 u108 108),(R Z2237 u108 108)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1002,(R (R Z5577 u56 56) u120 120),Z1002,Z1002⟩,⟨(R u93 Z1590 93),Z7311,(R u93 Z1590 93),(R u93 Z1590 93)⟩,(R u113 Z2550 113)⟩,⟨⟨(R u78 Z275 78),Z4463,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1142,(R (R Z5803 u56 56) u120 120),Z1142,Z1142⟩,⟨Z1848,(R (R Z7548 u44 44) u108 108),Z1848,Z1848⟩,(R Z2810 u56 56)⟩,⟨⟨(R u65 Z434 65),Z4806,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1287 93),(R Z6847 u64 64),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R Z2054 u56 56),Z7657,(R Z2054 u56 56),(R Z2054 u56 56)⟩,(R u127 Z3246 127)⟩,⟨⟨(R (R u78 (R Z721 u77 77) 78) u80 80),Z5316,(R (R u78 (R Z721 u77 77) 78) u80 80),(R (R u78 (R Z721 u77 77) 78) u80 80)⟩,⟨Z1421,(R Z7035 u64 64),Z1421,Z1421⟩,⟨(R u109 Z2319 109),(R Z7762 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3975,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1027,Z5633,Z1027,Z1027⟩,⟨(R Z1658 u80 80),Z7353,(R Z1658 u80 80),(R Z1658 u80 80)⟩,(R u49 Z2590 49)⟩,⟨⟨(R u15 Z315 15),(R (R Z4576 u56 56) u120 120),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1177,Z6255,Z1177,Z1177⟩,⟨(R u109 Z1905 109),Z7572,(R u109 Z1905 109),(R u109 Z1905 109)⟩,(R u60 Z2958 60)⟩,⟨⟨Z499,(R (R Z4845 u56 56) u120 120),Z499,Z499⟩,⟨Z1335,(R (R Z6866 u44 44) u108 108),Z1335,Z1335⟩,⟨(R u109 Z2116 109),(R Z7677 u64 64),(R u109 Z2116 109),(R u109 Z2116 109)⟩,Z3327⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5386 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1450,(R (R Z7100 u44 44) u108 108),Z1450,Z1450⟩,⟨(R u109 Z2363 109),(R Z7790 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3649⟩⟩,⟨⟨⟨Z173,Z4064,Z173,Z173⟩,⟨(R u29 Z1044 29),Z5700,(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1737,Z7498,Z1737,Z1737⟩,Z2664⟩,⟨⟨Z357,Z4667,Z357,Z357⟩,⟨Z1203,Z6793,Z1203,Z1203⟩,⟨Z1949,(R (R Z7598 u44 44) u108 108),Z1949,Z1949⟩,(R Z3025 u63 63)⟩,⟨⟨Z548,(R (R Z4890 u56 56) u120 120),Z548,Z548⟩,⟨Z1368,(R Z6900 u64 64),Z1368,Z1368⟩,⟨(R Z2184 u108 108),Z7707,(R Z2184 u108 108),(R Z2184 u108 108)⟩,Z3488⟩,⟨⟨Z933,Z5459,Z933,Z933⟩,⟨(R u93 Z1484 93),Z7137,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2483 u80 80) u108 108),(R (R Z7820 u44 44) u108 108),(R (R Z2483 u80 80) u108 108),(R (R Z2483 u80 80) u108 108)⟩,Z3716⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23959 ok23959)
