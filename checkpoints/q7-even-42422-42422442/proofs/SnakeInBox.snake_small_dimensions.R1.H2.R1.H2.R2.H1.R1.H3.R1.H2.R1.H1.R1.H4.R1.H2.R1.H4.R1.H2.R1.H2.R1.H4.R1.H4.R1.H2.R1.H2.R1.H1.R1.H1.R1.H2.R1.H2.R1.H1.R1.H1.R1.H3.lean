import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s36605 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293443) (lf 1071984265065775208) (lf 57349)) (node (lf 127005338443943) (lf 89620801503262) (lf 9076861052532334362712) (lf 127005338443943)) (node (lf 97926681079912863791333380) (lf 6715425576528734748700) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 843877) (lf 1080963973643878454) (lf 843877) (lf 843877))) (node (node (lf 9597722763) (lf 3211569) (lf 1107994367903711240) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 12214362166) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100344827885064449117683724) (lf 1080956280149770270) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282160193960349040712) (lf 9371909871923351961676) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 82814444134824463330082835) (lf 3473751) (lf 9076861016248450646038) (lf 82814444134824463330082835)) (node (lf 31339772698647) (lf 15033172035) (lf 31339772698647) (lf 31339772698647)) (node (lf 102762974708232082422267924) (lf 14228455508) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 132507192058031) (lf 828747552983023628) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1286299) (lf 86871082819614) (lf 1153040260453302320) (lf 1286299)) (node (lf 855787295240175770) (lf 12886081600) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 614427) (lf 864786791201767470) (lf 614427) (lf 614427)) (node (lf 140204310421719) (lf 91269867536422) (lf 140204310421719) (lf 140204310421719)))) (node (node (node (lf 1597575) (lf 3522827) (lf 1153055653616377972) (lf 1597575)) (node (lf 1044936279962468516) (lf 95668787241006) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 1035937878814244998) (lf 100066027552796) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1892547) (lf 7822320312737077985344) (lf 1892547) (lf 1892547))) (node (node (lf 95117487743115) (lf 3277113) (lf 1099009158747635720) (lf 95117487743115)) (node (lf 1369129474381430828) (lf 1144019869408149568) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 61029271347279) (lf 105563719991326) (lf 61029271347279) (lf 61029271347279)) (node (lf 1080992018976014504) (lf 17046683726) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 99516339626131) (lf 3539297) (lf 891802890871013412) (lf 99516339626131)) (node (lf 100617327796375) (lf 900805697045331996) (lf 100617327796375) (lf 100617327796375)) (node (lf 52232641372183) (lf 7527091331768779194412) (lf 52232641372183) (lf 52232641372183)) (node (lf 70926084202545) (lf 828747553117241358) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 990895282651873420) (lf 131951059927075) (lf 108857020432452) (lf 990895282651873420)) (node (lf 1548445) (lf 14362476630) (lf 1548445) (lf 1548445)) (node (lf 6510321693) (lf 1008901980485697582) (lf 6510321693) (lf 6510321693)) (node (lf 16443482301) (lf 129752774836272) (lf 16443482301) (lf 16443482301)))) (node (node (node (lf 11074117765) (lf 3473693) (lf 1071946878649925640) (lf 11074117765)) (node (lf 59926403964941) (lf 918828892922937388) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 7822338307344378200092) (lf 44535120437257) (lf 44535120437257)) (node (lf 7852564549) (lf 9371900858127027437632) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980976582794) (lf 3227973) (lf 9445480641351349747726) (lf 7527046286980976582794)) (node (lf 8929043885775664726162) (lf 963882476215304259) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 62128917192783) (lf 131951999451166) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429734148749317144652) (lf 139654083887216) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10256632915856606773254) (lf 3162479) (lf 891803990382641190) (lf 10256632915856606773254)) (node (lf 171528109367350) (lf 95668787085358) (lf 171528109367350) (lf 171528109367350)) (node (lf 122609976533143) (lf 918828887218683948) (lf 122609976533143) (lf 122609976533143)) (node (lf 141303419363561) (lf 891797948303196180) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 158336117375006) (lf 878307490923020316) (lf 1062968266563715140) (lf 158336117375006)) (node (lf 12819292335) (lf 864783497901375516) (lf 12819292335) (lf 12819292335)) (node (lf 6510338127) (lf 8264961099116549947444) (lf 6510338127) (lf 6510338127)) (node (lf 141304358887615) (lf 118753161936923) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13355835527) (lf 3260711) (lf 1071957873766367240) (lf 13355835527)) (node (lf 1062952877763674252) (lf 11678277678) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 5302231115) (lf 8855401011470265925660) (lf 5302231115) (lf 5302231115)) (node (lf 7449927719) (lf 116561655005256) (lf 7449927719) (lf 7449927719))) (node (node (lf 96217938927759) (lf 3408207) (lf 1044916484390387732) (lf 96217938927759)) (node (lf 134702591025317) (lf 639043) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134419) (lf 918839888374759488) (lf 14430134419) (lf 14430134419)) (node (lf 15906480301) (lf 108862053597192) (lf 15906480301) (lf 15906480301))) (node (node (lf 118208171532423) (lf 3309943) (lf 5369266224) (lf 118208171532423)) (node (lf 516123) (lf 864786795630952494) (lf 516123) (lf 516123)) (node (lf 123709622509781) (lf 9371909854331165917228) (lf 123709622509781) (lf 123709622509781)) (node (lf 16309182643) (lf 90170355744804) (lf 16309182643) (lf 16309182643))) (node (node (lf 95119098552453) (lf 10469531676) (lf 9076861042636729712710) (lf 95119098552453)) (node (lf 141300197744825) (lf 7895981168451274506268) (lf 141300197744825) (lf 141300197744825)) (node (lf 1843297) (lf 9371954894725486215220) (lf 1843297) (lf 1843297)) (node (lf 17249067249) (lf 1107994370387132486) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 155655) (lf 3514795) (lf 1071986464089030764) (lf 155655)) (node (lf 100617059360903) (lf 963857187447791646) (lf 9076870070726705397868) (lf 100617059360903)) (node (lf 47834058006599) (lf 810733700068573212) (lf 47834058006599) (lf 47834058006599)) (node (lf 827427) (lf 116560447045686) (lf 827427) (lf 827427))) (node (node (lf 13624270987) (lf 3162419) (lf 129749620490248) (lf 13624270987)) (node (lf 131404458746023) (lf 105564055650368) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 94568603549726) (lf 130305886871693) (lf 130305886871693)) (node (lf 1621357445551784008) (lf 9372026965513663807564) (lf 1621357445551784008) (lf 1621357445551784008))) (node (node (lf 12013723795) (lf 3359067) (lf 747687703466000420) (lf 12013723795)) (node (lf 65424633258023) (lf 16107044931) (lf 65424633258023) (lf 65424633258023)) (node (lf 1098999269854716114) (lf 1144037461929738336) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1144046262788374758) (lf 972862741059141644) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 1286173) (lf 95668451541038) (lf 1108015258624950320) (lf 1286173)) (node (lf 4094074925) (lf 1080973871396290632) (lf 4094074925) (lf 4094074925)) (node (lf 1810635) (lf 105564793733166) (lf 1810635) (lf 1810635)) (node (lf 135805189939383) (lf 1044926383417786406) (lf 135805189939383) (lf 135805189939383)))) (node (node (node (lf 7158066364012550996100) (lf 3244303) (lf 891794094777597960) (lf 7158066364012550996100)) (node (lf 3154485291) (lf 109962438402120) (lf 3154485291) (lf 3154485291)) (node (lf 44535120453701) (lf 864776895597117468) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925283) (lf 7896125303430559924288) (lf 1925283) (lf 1925283))) (node (node (lf 86321394720901) (lf 3440955) (lf 738667307924226060) (lf 86321394720901)) (node (lf 1369155863667154988) (lf 109964249645128) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 61028197523471) (lf 112160789856286) (lf 61028197523471) (lf 61028197523471)) (node (lf 109412288176133265261412394) (lf 8855446078252865290324) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 14295474325) (lf 3309923) (lf 1044925280483409956) (lf 14295474325)) (node (lf 135802505322663) (lf 1080949682140479516) (lf 135802505322663) (lf 135802505322663)) (node (lf 103367511432038939215151126) (lf 100067101294636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 70926084186161) (lf 85221681266702) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 105014031999119) (lf 1179715) (lf 1071965570347876420) (lf 105014031999119)) (node (lf 4362592287) (lf 17046831230) (lf 4362592287) (lf 4362592287)) (node (lf 15101305045) (lf 8265096203806836424750) (lf 15101305045) (lf 15101305045)) (node (lf 140753327849660) (lf 140747891277872) (lf 140753327849660) (lf 140753327849660)))) (node (node (node (lf 1006706695) (lf 3490079) (lf 1071947978161569800) (lf 1006706695)) (node (lf 33538393350157) (lf 1144008871808360492) (lf 33538393350157) (lf 33538393350157)) (node (lf 57730333810761) (lf 9371864809538799108124) (lf 57730333810761) (lf 57730333810761)) (node (lf 16443580645) (lf 8855446067257749012544) (lf 16443580645) (lf 16443580645))) (node (node (lf 25840603750411) (lf 3162439) (lf 78070694838286) (lf 25840603750411)) (node (lf 64325255864371) (lf 1080976073842098252) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192777) (lf 900814494748966956) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057873101) (lf 130852286586990) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10671546515) (lf 3375473) (lf 972868784883367974) (lf 10671546515)) (node (lf 12416639157) (lf 11275468878) (lf 12416639157) (lf 12416639157)) (node (lf 9076798002144061571222) (lf 9371864818334892130348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 132507124990184) (lf 1071941933398343700) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 352291) (lf 918841536836894748) (lf 1108015258624950340) (lf 352291)) (node (lf 17114325167) (lf 963862689703706652) (lf 17114325167) (lf 17114325167)) (node (lf 8523604055) (lf 7896071253637961613364) (lf 8523604055) (lf 8523604055)) (node (lf 1153061708850118846) (lf 129752774836292) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 891803995751956615) (lf 3375405) (lf 127550328700936) (lf 891803995751956615)) (node (lf 26941189349391) (lf 1144009971319988270) (lf 26941189349391) (lf 26941189349391)) (node (lf 13758980235) (lf 123155772080156) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563847118569510) (lf 9372026963314640552008) (lf 108203214782563847118569510) (lf 108203214782563847118569510))) (node (node (lf 783705509597364358) (lf 3539279) (lf 738672805482364950) (lf 783705509597364358)) (node (lf 6936804533563976614036) (lf 963886874261880899) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 64327403610195) (lf 918844286421270600) (lf 64327403610195) (lf 64327403610195)) (node (lf 69826572574823) (lf 129752774836232) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14563860629) (lf 3219847) (lf 972886377069330480) (lf 14563860629)) (node (lf 1007659) (lf 11678122030) (lf 1007659) (lf 1007659)) (node (lf 14564384969) (lf 139649520484396) (lf 14564384969) (lf 14564384969)) (node (lf 1675403390463279156) (lf 90165322481691) (lf 1675403390463279156) (lf 1675403390463279156))) (node (node (lf 6641602578041397330052) (lf 1144000075715338268) (lf 1071975465952673872) (lf 6641602578041397330052)) (node (lf 140750441922748) (lf 9371720694350722990108) (lf 140750441922748) (lf 140750441922748)) (node (lf 6510288977) (lf 864791189248278582) (lf 6510288977) (lf 6510288977)) (node (lf 141304358904001) (lf 129752774836304) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1106053) (lf 3227913) (lf 1108015258960576620) (lf 1106053)) (node (lf 8486322021408760414342) (lf 1080950779504255006) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 47834057990151) (lf 98966515908636) (lf 47834057990151) (lf 47834057990151)) (node (lf 106994141370981130044981282) (lf 117659958689846) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 42333143932939) (lf 3473717) (lf 140746078945288) (lf 42333143932939)) (node (lf 1071952929991475342) (lf 1008911880586788928) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 1062970472097464460) (lf 7084360459103108497438) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 132506789388457) (lf 1008923970718318670) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1220629) (lf 3490139) (lf 90165322580004) (lf 1220629)) (node (lf 93696104730989123407855654) (lf 17046986878) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1098999269854716052) (lf 7895990184446622285868) (lf 1098999269854716052) (lf 1098999269854716052)) (node (lf 1144046262788341934) (lf 1098963530625744908) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 4093878285) (lf 109960827043907) (lf 891813885987291192) (lf 4093878285)) (node (lf 12953559213) (lf 1080976070419546188) (lf 12953559213) (lf 12953559213)) (node (lf 1826971) (lf 7896107279136445759534) (lf 1826971) (lf 1826971)) (node (lf 1112522164304265398) (lf 1107976778201088038) (lf 1112522164304265398) (lf 1112522164304265398)))) (node (node (node (lf 2483101701) (lf 3195157) (lf 747680004065902600) (lf 2483101701)) (node (lf 11611234443) (lf 13087604814) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852103) (lf 105563585773596) (lf 48933703852103) (lf 48933703852103)) (node (lf 8929278100447367282850) (lf 963875879145553984) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 112710479126669) (lf 3350935) (lf 1062926485121794060) (lf 112710479126669)) (node (lf 3691405331) (lf 13423370312) (lf 3691405331) (lf 3691405331)) (node (lf 100949364644900102929465358) (lf 1144001175227056158) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 139652204838996) (lf 16040943819) (lf 16040943819))) (node (node (lf 99516339626117) (lf 3228009) (lf 1107975676206120996) (lf 99516339626117)) (node (lf 9076653869361651925142) (lf 783713206245113886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881991) (lf 7822284272944942678060) (lf 122610110881991) (lf 122610110881991)) (node (lf 70926083956785) (lf 1071941932995690510) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 999903581552459918) (lf 878288799225069596) (lf 118753162035268) (lf 999903581552459918)) (node (lf 8523341879) (lf 7084261378811794538524) (lf 8523341879) (lf 8523341879)) (node (lf 14832804045) (lf 8855401021365870575662) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634747998) (lf 972878684984377400) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 1543626759) (lf 3178789) (lf 118753161773064) (lf 1543626759)) (node (lf 90673421238059478307651620) (lf 918829992434565166) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 128107668906183) (lf 1080949679992717340) (lf 128107668906183) (lf 128107668906183)) (node (lf 16443547813) (lf 9372026958916594040896) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863667727) (lf 3342663) (lf 9076870019049658892302) (lf 43433863667727)) (node (lf 64325255864341) (lf 1144026463994478659) (lf 64325255864341) (lf 64325255864341)) (node (lf 1728595) (lf 95668786544686) (lf 1728595) (lf 1728595)) (node (lf 16175177957) (lf 85222217662472) (lf 16175177957) (lf 16175177957))) (node (node (lf 12282224791) (lf 3506545) (lf 9076861025044543668262) (lf 12282224791)) (node (lf 106115288703145) (lf 783720902826508332) (lf 106115288703145) (lf 106115288703145)) (node (lf 1777753) (lf 1080958476085739564) (lf 1777753) (lf 1777753)) (node (lf 1990771) (lf 85222217875478) (lf 1990771) (lf 1990771))) (node (node (lf 1400995) (lf 963856087936163868) (lf 1062958370958999622) (lf 1400995)) (node (lf 8657575999) (lf 1144006674798854172) (lf 8657575999) (lf 8657575999)) (node (lf 8523603999) (lf 112162266251316) (lf 8523603999) (lf 8523603999)) (node (lf 2105473) (lf 135250333057092) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1188989884648439812) (lf 3506477) (lf 135247849619464) (lf 1188989884648439812)) (node (lf 34637904994319) (lf 13087703092) (lf 34637904994319) (lf 34637904994319)) (node (lf 42336231399437) (lf 139648446742556) (lf 42336231399437) (lf 42336231399437)) (node (lf 15638257831) (lf 13690847308) (lf 15638257831) (lf 15638257831))) (node (node (lf 9731948684) (lf 3375445) (lf 82468741185558) (lf 9731948684)) (node (lf 9002857884217955877012) (lf 14228676692) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 48933972254741) (lf 954875282463555660) (lf 48933972254741) (lf 48933972254741)) (node (lf 61030076637231) (lf 135250333057032) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 14496743572) (lf 3408255) (lf 118753162035248) (lf 14496743572)) (node (lf 1548459) (lf 900819990696493110) (lf 1548459) (lf 1548459)) (node (lf 1008925627905638600) (lf 7379517380278345973806) (lf 1008925627905638600) (lf 1008925627905638600)) (node (lf 16443547829) (lf 1044925283906158628) (lf 16443547829) (lf 16443547829))) (node (node (lf 8412526040113556504708) (lf 810734798842003486) (lf 1062977062656868432) (lf 8412526040113556504708)) (node (lf 581699) (lf 7527055294175667142684) (lf 581699) (lf 581699)) (node (lf 141302345490649) (lf 105565330604086) (lf 141302345490649) (lf 141302345490649)) (node (lf 17248821441) (lf 134150821412944) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1597573) (lf 3391755) (lf 1153052356893474926) (lf 1597573)) (node (lf 128105521160359) (lf 13087522846) (lf 128105521160359) (lf 128105521160359)) (node (lf 127008023060679) (lf 819740899323330588) (lf 127008023060679) (lf 127008023060679)) (node (lf 1876163) (lf 131953610063926) (lf 1876163) (lf 1876163))) (node (node (lf 9887797112474035109892) (lf 3424567) (lf 1062977062656868360) (lf 9887797112474035109892)) (node (lf 35737416622125) (lf 12885426211) (lf 35737416622125) (lf 35737416622125)) (node (lf 61028331806795) (lf 864777995108745246) (lf 61028331806795) (lf 61028331806795)) (node (lf 1080992019110461608) (lf 15033172046) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 10182981059645083369476) (lf 3408225) (lf 1098968476816900132) (lf 10182981059645083369476)) (node (lf 135802505339063) (lf 92369446895644) (lf 135802505339063) (lf 135802505339063)) (node (lf 48934106488855) (lf 7822230229749414133804) (lf 48934106488855) (lf 48934106488855)) (node (lf 62129856946257) (lf 698140415144149006) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 121506572181645) (lf 9664315459) (lf 1071957873766563896) (lf 121506572181645)) (node (lf 12685058205) (lf 131951059927118) (lf 12685058205) (lf 12685058205)) (node (lf 999920077649821850) (lf 112161863598126) (lf 999920077649821850) (lf 999920077649821850)) (node (lf 17248985325) (lf 108862053597232) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 2483200005) (lf 3326231) (lf 90163174998024) (lf 2483200005)) (node (lf 8633859947400709554314) (lf 1597608) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 48933166964745) (lf 8855337961075482624028) (lf 48933166964745) (lf 48933166964745)) (node (lf 7047258181) (lf 7896161332227578953792) (lf 7047258181) (lf 7047258181))) (node (node (lf 112711552966797) (lf 3522881) (lf 738668407435853838) (lf 112711552966797)) (node (lf 12148170899) (lf 112155421147203) (lf 12148170899) (lf 12148170899)) (node (lf 53331750412365) (lf 9371909846634584522782) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129722712141) (lf 9372026971011221946454) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 30238650327059) (lf 3539307) (lf 9445804912619148918820) (lf 30238650327059)) (node (lf 1515577) (lf 918821195066474526) (lf 1515577) (lf 1515577)) (node (lf 135804250415255) (lf 105564659515436) (lf 135804250415255) (lf 135804250415255)) (node (lf 111225898279995991730552880) (lf 747682760227078164) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 6510092319) (lf 810737553593761820) (lf 134148203872324) (lf 6510092319)) (node (lf 12953575607) (lf 8855148809891132719132) (lf 12953575607) (lf 12953575607)) (node (lf 14832738461) (lf 9371954891426951331886) (lf 14832738461) (lf 14832738461)) (node (lf 115457101795695841518534718) (lf 1153022670079524920) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4764917767) (lf 3309861) (lf 140746078683144) (lf 4764917767)) (node (lf 130303739076749) (lf 107214061289518) (lf 130303739076749) (lf 130303739076749)) (node (lf 127557845983430) (lf 8855392004271011168284) (lf 127557845983430) (lf 127557845983430)) (node (lf 7047274567) (lf 112163608428616) (lf 7047274567) (lf 7047274567))) (node (node (lf 87420906365067) (lf 3457357) (lf 891794094777991188) (lf 87420906365067)) (node (lf 93091568025198314593337364) (lf 123158389325902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14430150867) (lf 98967321428020) (lf 14430150867) (lf 14430150867)) (node (lf 16175177901) (lf 10402267144) (lf 16175177901) (lf 16175177901))) (node (node (lf 14429905047) (lf 3277173) (lf 1062950674377408560) (lf 14429905047)) (node (lf 864792845495992488) (lf 954857688666898476) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 53332287332425) (lf 116559775957036) (lf 53332287332425) (lf 53332287332425)) (node (lf 16443662547) (lf 1044920335768289302) (lf 16443662547) (lf 16443662547))) (node (node (lf 10773348923200854310916) (lf 1080949679992627228) (lf 1153030364848586822) (lf 10773348923200854310916)) (node (lf 70922862534705) (lf 7379472334386467536924) (lf 70922862534705) (lf 70922862534705)) (node (lf 17114587351) (lf 116560312827956) (lf 17114587351) (lf 17114587351)) (node (lf 70926084087873) (lf 1062958374113345606) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 1006739467) (lf 3457327) (lf 1044943972181000200) (lf 1006739467)) (node (lf 61026049777679) (lf 100060793167926) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162573) (lf 864783498035593246) (lf 59928820162573) (lf 59928820162573)) (node (lf 16577781959) (lf 116561923440716) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187982) (lf 3539285) (lf 891795194960723990) (lf 1187982)) (node (lf 31339772796951) (lf 14362894422) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327135043605) (lf 1144026466813460556) (lf 64327135043605) (lf 64327135043605)) (node (lf 110621361578709332567638062) (lf 698140415009931276) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 1269787) (lf 3539327) (lf 134148203872304) (lf 1269787)) (node (lf 1564827) (lf 105562780581952) (lf 1564827) (lf 1564827)) (node (lf 778315) (lf 8855256906177794457646) (lf 778315) (lf 778315)) (node (lf 65428660084791) (lf 1107975676205760539) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 10847144907794593103878) (lf 900806791725080606) (lf 1099008059235991632) (lf 10847144907794593103878)) (node (lf 1663171) (lf 8264925057125391384604) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942040) (lf 7896125297933001785398) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3187075) (lf 1062968269717995608) (lf 3187075) (lf 3187075)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 1099005862830047336) (lf 90117)) (node (lf 100616656707719) (lf 86866653634590) (lf 9445840970003470270552) (lf 100616656707719)) (node (lf 97926681115941660810297348) (lf 7084360458003596869660) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 876645) (lf 12214452278) (lf 876645) (lf 876645))) (node (node (lf 11476770955) (lf 3244337) (lf 1153030364848504840) (lf 11476770955)) (node (lf 131403384971431) (lf 13087719478) (lf 131403384971431) (lf 131403384971431)) (node (lf 100344827939109294114947084) (lf 11275583518) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13282160193960349040712) (lf 8855446073854818779212) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 10134659219) (lf 3490135) (lf 9076870023447705403414) (lf 10134659219)) (node (lf 65424767508519) (lf 15033983072) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762974726248130400518164) (lf 14362673238) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140203907735727) (lf 85221546950668) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1302683) (lf 107212988088350) (lf 1062977062656868400) (lf 1302683)) (node (lf 4362575925) (lf 1144019868133081152) (lf 4362575925) (lf 4362575925)) (node (lf 104576584825608356753915930) (lf 7822284274044454305838) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140204310421687) (lf 891803996086911014) (lf 140204310421687) (lf 140204310421687)))) (node (node (node (lf 1204363) (lf 3195149) (lf 1153056754939986038) (lf 1204363)) (node (lf 127555698237606) (lf 100066832859171) (lf 127555698237606) (lf 127555698237606)) (node (lf 8486466154191170060422) (lf 9371765730346996776988) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1892515) (lf 109964048269376) (lf 1892515) (lf 1892515))) (node (node (lf 112709673787531) (lf 3309881) (lf 1108016358136594440) (lf 112709673787531)) (node (lf 1369155862660497452) (lf 918844280247222307) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 61028331806735) (lf 900806792127774750) (lf 61028331806735) (lf 61028331806735)) (node (lf 1925227) (lf 8855401042256591503444) (lf 1925227) (lf 1925227))) (node (node (lf 117108525670547) (lf 3162467) (lf 90165322743844) (lf 117108525670547)) (node (lf 135801968418983) (lf 918820095554846748) (lf 135801968418983) (lf 135801968418983)) (node (lf 65426780905495) (lf 819749695416352812) (lf 65426780905495) (lf 65426780905495)) (node (lf 62129856716849) (lf 85221681168398) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1302559) (lf 131951059927107) (lf 972886377069330500) (lf 1302559)) (node (lf 1564735) (lf 15033565280) (lf 1564735) (lf 1564735)) (node (lf 6241820749) (lf 1080959575597367342) (lf 6241820749) (lf 6241820749)) (node (lf 140753864851676) (lf 130852286480432) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 91264028819464) (lf 11074183301)) (node (lf 33538393350181) (lf 918841537910636588) (lf 33538393350181) (lf 33538393350181)) (node (lf 57730333745221) (lf 7896125283639350624284) (lf 57730333745221) (lf 57730333745221)) (node (lf 7852564517) (lf 8855401031261475225664) (lf 7852564517) (lf 7852564517))) (node (node (lf 7527046286980775231620) (lf 3260741) (lf 972855590743572494) (lf 7527046286980775231620)) (node (lf 1482805) (lf 1008918473160097859) (lf 1482805) (lf 1482805)) (node (lf 53331750395977) (lf 9372026940224896368670) (lf 53331750395977) (lf 53331750395977)) (node (lf 13429734148749317144620) (lf 10402881584) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 10256777031044682629126) (lf 3244399) (lf 91264834371622) (lf 10256777031044682629126)) (node (lf 171528109367348) (lf 105564391735360) (lf 171528109367348) (lf 171528109367348)) (node (lf 135804116066455) (lf 7822338316140471222316) (lf 135804116066455) (lf 135804116066455)) (node (lf 141303419347177) (lf 85222083919892) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 158336117375004) (lf 900805692213452828) (lf 1153040260453302340) (lf 158336117375004)) (node (lf 12819292319) (lf 900812294920405020) (lf 12819292319) (lf 12819292319)) (node (lf 8523620447) (lf 100067638165556) (lf 8523620447) (lf 8523620447)) (node (lf 140204310388959) (lf 118757658394692) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 11208417415) (lf 3309863) (lf 108856349327368) (lf 11208417415)) (node (lf 1062952877763625100) (lf 11677491246) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 7181295691) (lf 117658213859356) (lf 7181295691) (lf 7181295691)) (node (lf 7986798663) (lf 117661166649416) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938911371) (lf 3440975) (lf 1062930883168305172) (lf 96217938911371)) (node (lf 134702591025301) (lf 1597518) (lf 134702591025301) (lf 134702591025301)) (node (lf 8929188018558074372242) (lf 954868685393788992) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 8855504637150434525356) (lf 10402529288) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 118209782210711) (lf 3342711) (lf 118753161936944) (lf 118209782210711)) (node (lf 417835) (lf 918829991159496750) (lf 417835) (lf 417835)) (node (lf 119311441764553) (lf 123156845821996) (lf 119311441764553) (lf 119311441764553)) (node (lf 1108019665060905138) (lf 828752501791981604) (lf 1108019665060905138) (lf 1108019665060905138))) (node (node (lf 99517145063557) (lf 13087506460) (lf 9076870049835984470086) (lf 99517145063557)) (node (lf 106115624304824) (lf 8264916049926136627228) (lf 106115624304824) (lf 106115624304824)) (node (lf 6510321745) (lf 131953475846196) (lf 6510321745) (lf 6510321745)) (node (lf 17249067233) (lf 1153030366660919366) (lf 17249067233) (lf 17249067233))))) (node (node (node (node (lf 548871) (lf 3547567) (lf 1099008061853302892) (lf 548871)) (node (lf 6715398561535624495238) (lf 1008895937332641822) (lf 9076897092324469669996) (lf 6715398561535624495238)) (node (lf 56630151028807) (lf 7822230220953321111580) (lf 56630151028807) (lf 56630151028807)) (node (lf 876647) (lf 9371900852629469298742) (lf 876647) (lf 876647))) (node (node (lf 7453250302387237781643) (lf 3375413) (lf 130849266335752) (lf 7453250302387237781643)) (node (lf 131403384938639) (lf 105558351306816) (lf 131403384938639) (lf 131403384938639)) (node (lf 129757137707210) (lf 783713201815928862) (lf 129757137707210) (lf 129757137707210)) (node (lf 132506789404873) (lf 139651667968076) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 14161207443) (lf 3391835) (lf 9076545771971115532324) (lf 14161207443)) (node (lf 34638307581975) (lf 16107724912) (lf 34638307581975) (lf 34638307581975)) (node (lf 990910679573217428) (lf 17047027838) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 9372026984762366017710) (lf 1044920335097200652) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 1946329101) (lf 95667175841838) (lf 1108016358136594480) (lf 1946329101)) (node (lf 4094074909) (lf 13422952520) (lf 4094074909) (lf 4094074909)) (node (lf 1810587) (lf 9371810776238875213870) (lf 1810587) (lf 1810587)) (node (lf 1144050111280365782) (lf 1062940781927301158) (lf 1144050111280365782) (lf 1144050111280365782)))) (node (node (node (lf 1089541) (lf 3260687) (lf 81369229328392) (lf 1089541)) (node (lf 3154468875) (lf 109964250382408) (lf 3154468875) (lf 3154468875)) (node (lf 48933166964805) (lf 7822284264148849655836) (lf 48933166964805) (lf 48933166964805)) (node (lf 1990851) (lf 8855355995265201438784) (lf 1990851) (lf 1990851))) (node (node (lf 95117487743109) (lf 3473723) (lf 738667310071709708) (lf 95117487743109)) (node (lf 1466419) (lf 1080973874818842696) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929465414) (lf 1008893184392675358) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040960235) (lf 123159530176596) (lf 16040960235) (lf 16040960235))) (node (node (lf 12147925125) (lf 3539303) (lf 1062939679261327396) (lf 12147925125)) (node (lf 135801968320663) (lf 10470162460) (lf 135801968320663) (lf 135801968320663)) (node (lf 103367511405016791359471638) (lf 9371765739143089799212) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 62129722499121) (lf 972862741193359374) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 855771350710796430) (lf 1597584) (lf 1098987168514752580) (lf 855771350710796430)) (node (lf 8523358271) (lf 756691609286066204) (lf 8523358271) (lf 8523358271)) (node (lf 15101305037) (lf 8855392014166615818286) (lf 15101305037) (lf 15101305037)) (node (lf 134156258083004) (lf 101165472186424) (lf 134156258083004) (lf 134156258083004)))) (node (node (node (lf 1543577607) (lf 3244321) (lf 4563795976) (lf 1543577607)) (node (lf 59926672416781) (lf 810743601377476654) (lf 59926672416781) (lf 59926672416781)) (node (lf 48933703852041) (lf 954848888547295260) (lf 48933703852041) (lf 48933703852041)) (node (lf 15638241445) (lf 123158187999296) (lf 15638241445) (lf 15638241445))) (node (node (lf 43432789794827) (lf 3227975) (lf 972855590743834638) (lf 43432789794827)) (node (lf 29140480991253) (lf 13690830915) (lf 29140480991253) (lf 29140480991253)) (node (lf 12396716465226540220488) (lf 918828893258481708) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057873069) (lf 85221546491912) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 12282159251) (lf 3408241) (lf 8781623047872106397734) (lf 12282159251)) (node (lf 106115288719529) (lf 116559508013140) (lf 106115288719529) (lf 106115288719529)) (node (lf 9076770979996205891734) (lf 954857684640317484) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 140753663541484) (lf 1153006726691160084) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 417827) (lf 85767142006812) (lf 1108016358136594500) (lf 417827)) (node (lf 17114325151) (lf 1008898685977493532) (lf 17114325151) (lf 17114325151)) (node (lf 6376054815) (lf 105565196386356) (lf 6376054815) (lf 6376054815)) (node (lf 1153061708849987774) (lf 130852286480452) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 145136138895364) (lf 3391789) (lf 129749620391944) (lf 145136138895364)) (node (lf 34637904994343) (lf 900827139937992756) (lf 34637904994343) (lf 34637904994343)) (node (lf 1053954476615417994) (lf 9371954881531346681884) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 16040927463) (lf 139651399532616) (lf 16040927463) (lf 16040927463))) (node (node (lf 783713206245908618) (lf 3178833) (lf 738672807629848598) (lf 783713206245908618)) (node (lf 9002857885867424759972) (lf 1008922871206674499) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 46734814781461) (lf 109962437705800) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826572574799) (lf 130852286480392) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14564139159) (lf 3416479) (lf 1044943972181000240) (lf 14564139159)) (node (lf 94905178124558540946620442) (lf 864790094165835828) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 15101272277) (lf 8264952088618760306734) (lf 15101272277) (lf 15101272277)) (node (lf 16443662549) (lf 90170356006948) (lf 16443662549) (lf 16443662549))) (node (node (lf 8412526040113757855906) (lf 92369916772382) (lf 1098997064119550032) (lf 8412526040113757855906)) (node (lf 140750441922744) (lf 6715398554930970476572) (lf 140750441922744) (lf 140750441922744)) (node (lf 8657838169) (lf 7822284278442500816950) (lf 8657838169) (lf 8657838169)) (node (lf 141304358772929) (lf 130849266335771) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1138821) (lf 3260681) (lf 1099009161364930670) (lf 1138821)) (node (lf 8486322024707295297670) (lf 1080971123556745246) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 9371756723147742019612) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892581) (lf 9371909859828724056118) (lf 1892581) (lf 1892581))) (node (node (lf 24740957888517) (lf 3506485) (lf 1044953867785797640) (lf 24740957888517)) (node (lf 1071961176664260750) (lf 1008913531800387648) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1062970472097464460) (lf 8264952079822667284510) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 128108474212521) (lf 1080981565829988430) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 46731190509587) (lf 3539291) (lf 972867685371478052) (lf 46731190509587)) (node (lf 93696104730989123407855638) (lf 17046683715) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 8264925065921484406828) (lf 1761367) (lf 1761367)) (node (lf 1144045712696983726) (lf 1107970729880502284) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 33537050976269) (lf 112159850332195) (lf 101160439021624) (lf 33537050976269)) (node (lf 12953559197) (lf 13691387980) (lf 12953559197) (lf 12953559197)) (node (lf 1728715) (lf 109962840309806) (lf 1728715) (lf 1728715)) (node (lf 1144050110474928310) (lf 1153012774474874918) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 4630585349) (lf 3277077) (lf 82467935666184) (lf 4630585349)) (node (lf 15772000427) (lf 123156577935456) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874311) (lf 9371810766343270563868) (lf 57729796874311) (lf 57729796874311)) (node (lf 1876069) (lf 1080969471202017344) (lf 1876069) (lf 1876069))) (node (node (lf 112711552868493) (lf 3375425) (lf 1071933684510752780) (lf 112711552868493)) (node (lf 7717969971) (lf 1144024264971190339) (lf 7717969971) (lf 7717969971)) (node (lf 100949364644900102929432590) (lf 8265096195010743402526) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 123159664394326) (lf 16040943787) (lf 16040943787))) (node (node (lf 117108525670533) (lf 3260777) (lf 1153011673150914596) (lf 117108525670533)) (node (lf 9076626847213796245654) (lf 819742003264143390) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135804653084887) (lf 7896071249239915102252) (lf 135804653084887) (lf 135804653084887)) (node (lf 111225898279995991999184976) (lf 1098963530759962638) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 8191210140077751713934) (lf 92369916755996) (lf 127550328799300) (lf 8191210140077751713934)) (node (lf 4228243487) (lf 711654508266242076) (lf 4228243487) (lf 4228243487)) (node (lf 1810645) (lf 117659421818926) (lf 1810645) (lf 1810645)) (node (lf 115457138711704186634747966) (lf 1044936279022436408) (lf 115457138711704186634747966) (lf 115457138711704186634747966)))) (node (node (node (lf 2617368583) (lf 3195173) (lf 127550328537096) (lf 2617368583)) (node (lf 90673421238059478307651596) (lf 918829986596020270) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 127557845983430) (lf 10469621788) (lf 127557845983430) (lf 127557845983430)) (node (lf 1892455) (lf 139650862661696) (lf 1892455) (lf 1892455))) (node (node (lf 9961448981879698046982) (lf 3375437) (lf 738671705970737172) (lf 9961448981879698046982)) (node (lf 64324987297813) (lf 1144026468625399884) (lf 64324987297813) (lf 64324987297813)) (node (lf 5839167571) (lf 1008901985317683246) (lf 5839167571) (lf 5839167571)) (node (lf 132507057823949) (lf 90170355646472) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14429708439) (lf 3539313) (lf 9445804913718660546598) (lf 14429708439)) (node (lf 12953526453) (lf 864785696119324716) (lf 12953526453) (lf 12953526453)) (node (lf 53332287348821) (lf 11543363628) (lf 53332287348821) (lf 53332287348821)) (node (lf 7986913395) (lf 85222218039318) (lf 7986913395) (lf 7986913395))) (node (node (lf 1466531) (lf 1008895937198424092) (lf 1071965570347958342) (lf 1466531)) (node (lf 35738222010417) (lf 6420241642551826022428) (lf 35738222010417) (lf 35738222010417)) (node (lf 15101321431) (lf 963869282075787316) (lf 15101321431) (lf 15101321431)) (node (lf 70927023743073) (lf 140747891277892) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 145140366778374) (lf 3522861) (lf 140746078846984) (lf 145140366778374)) (node (lf 61026184060943) (lf 900819985864613942) (lf 61026184060943) (lf 61026184060943)) (node (lf 51132727140421) (lf 774711505488019486) (lf 51132727140421) (lf 51132727140421)) (node (lf 16577847527) (lf 1144026463994495052) (lf 16577847527) (lf 16577847527))) (node (node (lf 9731948684) (lf 3391829) (lf 1153003976569258006) (lf 9731948684)) (node (lf 9002857885867424645268) (lf 1144030862041055299) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 64327403610133) (lf 1008918477992099916) (lf 64327403610133) (lf 64327403610133)) (node (lf 69826438094895) (lf 140747891277832) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 118759605059732) (lf 3441023) (lf 127550328799280) (lf 118759605059732)) (node (lf 1548443) (lf 918834389206007862) (lf 1548443) (lf 1548443)) (node (lf 761939) (lf 819750794927980590) (lf 761939) (lf 761939)) (node (lf 16443416757) (lf 1062939682415673380) (lf 16443416757) (lf 16443416757))) (node (node (lf 1368103) (lf 819741998096760862) (lf 1071984262045827152) (lf 1368103)) (node (lf 614467) (lf 783712102304301084) (lf 614467) (lf 614467)) (node (lf 141302345474265) (lf 9371810780636921724982) (lf 141302345474265) (lf 141302345474265)) (node (lf 141303419248833) (lf 135250333057104) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1138823) (lf 3440907) (lf 1153052355081494638) (lf 1138823)) (node (lf 128105521160357) (lf 1144003926154002462) (lf 128105521160357) (lf 128105521160357)) (node (lf 118210990497927) (lf 7822239228152575868956) (lf 118210990497927) (lf 118210990497927)) (node (lf 1876131) (lf 139650191573046) (lf 1876131) (lf 1876131))) (node (node (lf 9887797121270128132100) (lf 3473719) (lf 1108013059601661960) (lf 9887797121270128132100)) (node (lf 62125695688749) (lf 12886237248) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232238784583) (lf 7822284265248361283614) (lf 52232238784583) (lf 52232238784583)) (node (lf 8855486620552901755048) (lf 1144037459110920270) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10537312403) (lf 3473761) (lf 1107975676205858852) (lf 10537312403)) (node (lf 101717107859607) (lf 774704907478728732) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254295) (lf 8264952087519248678956) (lf 65426915254295) (lf 65426915254295)) (node (lf 62129856946225) (lf 738675560569667598) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 846763051944411276) (lf 13087408206) (lf 9076861034940148318264) (lf 846763051944411276)) (node (lf 1548469) (lf 1179726) (lf 1548469) (lf 1548469)) (node (lf 1810525) (lf 9371864819434403758126) (lf 1810525) (lf 1810525)) (node (lf 17248919773) (lf 10402529328) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 4630683653) (lf 3375389) (lf 90164517175304) (lf 4630683653)) (node (lf 1417261) (lf 139649252352126) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 109961632350236) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047258149) (lf 8265096213702441074752) (lf 7047258149) (lf 7047258149))) (node (node (lf 6346382602072256233604) (lf 3547567) (lf 738668409583337486) (lf 6346382602072256233604)) (node (lf 16308936883) (lf 112163272900684) (lf 16308936883) (lf 16308936883)) (node (lf 62127843434573) (lf 8855446048566051340318) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129722712109) (lf 139652339056726) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 47830836371475) (lf 3195245) (lf 91264834207782) (lf 47830836371475)) (node (lf 35737953558581) (lf 86871082909726) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164807) (lf 9371810775139363586092) (lf 135804116164807) (lf 135804116164807)) (node (lf 111225898279994892218925104) (lf 85222083657748) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 6510092317) (lf 819744752848519196) (lf 135247849717828) (lf 6510092317)) (node (lf 12953575599) (lf 86871887822876) (lf 12953575599) (lf 12953575599)) (node (lf 1810589) (lf 131953073193006) (lf 1810589) (lf 1810589)) (node (lf 141304358953199) (lf 108862053597252) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 101159633616904) (lf 4765048839)) (node (lf 846771849111306380) (lf 963865983540813870) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 127557845983430) (lf 116558702215196) (lf 127557845983430) (lf 127557845983430)) (node (lf 7047274535) (lf 1080973869248528456) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387275) (lf 3490125) (lf 81369229721620) (lf 96216999387275)) (node (lf 99517816152213) (lf 131952334995534) (lf 99517816152213) (lf 99517816152213)) (node (lf 16309199059) (lf 12080971828) (lf 16309199059) (lf 16309199059)) (node (lf 132507057627309) (lf 8254783496) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 100615985488019) (lf 3162487) (lf 1071957873766367280) (lf 100615985488019)) (node (lf 499763) (lf 1080958478233501740) (lf 499763) (lf 499763)) (node (lf 12691792317210438565960) (lf 9371900847131911159852) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 16443662515) (lf 1062934734277804054) (lf 16443662515) (lf 16443662515))) (node (node (lf 10773348927598900822020) (lf 1080971123422527516) (lf 8560262136579375169606) (lf 10773348927598900822020)) (node (lf 8657575993) (lf 7527046286976412385308) (lf 8657575993) (lf 8657575993)) (node (lf 14967038111) (lf 8265105214304626065460) (lf 14967038111) (lf 14967038111)) (node (lf 1729453183866896448) (lf 1071965573368102982) (lf 1729453183866896448) (lf 1729453183866896448)))) (node (node (node (lf 2885787659) (lf 3506479) (lf 1062958370958917640) (lf 2885787659)) (node (lf 91276186993368266130636814) (lf 954863182198366262) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 59928551661581) (lf 918826693564137502) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577781927) (lf 9371900864724097204300) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187980) (lf 3359063) (lf 1062931982679932950) (lf 1187980)) (node (lf 65424767508531) (lf 1144031961552699459) (lf 65424767508531) (lf 65424767508531)) (node (lf 102762974726248130400632900) (lf 116559507521614) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 110621361578709332299202606) (lf 738675560435449868) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 237595) (lf 3342721) (lf 135247849717808) (lf 237595)) (node (lf 1466539) (lf 954868683783176256) (lf 1466539) (lf 1466539)) (node (lf 778267) (lf 100067235512366) (lf 778267) (lf 778267)) (node (lf 69826975031351) (lf 1107975678689460260) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 10847144912192639614982) (lf 900827138461597726) (lf 1108015258624950352) (lf 10847144912192639614982)) (node (lf 1728707) (lf 8855220867485170778140) (lf 1728707) (lf 1728707)) (node (lf 140752589668572) (lf 112162400469046) (lf 140752589668572) (lf 140752589668572)) (node (lf 3195139) (lf 1071975468972752984) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 1108013062084804712) (lf 155653)) (node (lf 127005875314855) (lf 107212987547678) (lf 8781713156148537688168) (lf 127005875314855)) (node (lf 97926681115943859833552900) (lf 7379508363183486566428) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 942181) (lf 8265096208204882935862) (lf 942181) (lf 942181))) (node (node (lf 13624254603) (lf 3309873) (lf 118753162035208) (lf 13624254603)) (node (lf 131403384971407) (lf 1144014369366499382) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939107644646129676) (lf 7084324430306089467934) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1621353597059760200) (lf 123158993305676) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 12013707411) (lf 3277145) (lf 9445804904922567524374) (lf 12013707411)) (node (lf 65424767508503) (lf 1144037459110920259) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704738771155) (lf 1144031964371599446) (lf 134704738771155) (lf 134704738771155)) (node (lf 140203773485231) (lf 891797947766325260) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 1269907) (lf 94567664214060) (lf 1071984262045827120) (lf 1269907)) (node (lf 4362575917) (lf 918844284810657864) (lf 4362575917) (lf 4362575917)) (node (lf 1827037) (lf 7896071250339426730030) (lf 1827037) (lf 1827037)) (node (lf 140204310323415) (lf 91269867634726) (lf 140204310323415) (lf 140204310323415)))) (node (node (node (lf 1335435) (lf 3244301) (lf 76971182751752) (lf 1335435)) (node (lf 127555698237604) (lf 105564391891008) (lf 127555698237604) (lf 127555698237604)) (node (lf 1035945575395639430) (lf 7379562406379015110684) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1990891) (lf 918839882334961728) (lf 1990891) (lf 1990891))) (node (node (lf 95118293049483) (lf 3359035) (lf 1153052355081388040) (lf 95118293049483)) (node (lf 11216124835161333678124) (lf 918844288233209928) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 61028197556295) (lf 109961766567966) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449976939) (lf 117661971955796) (lf 7449976939) (lf 7449976939))) (node (node (lf 10537312389) (lf 3195235) (lf 891802891542118436) (lf 10537312389)) (node (lf 135801968418967) (lf 85771571281948) (lf 135801968418967) (lf 135801968418967)) (node (lf 103367511432038939215151174) (lf 7896026213243641315372) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 62129722695761) (lf 78073580519438) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080563215) (lf 131954482741360) (lf 1044943972181000260) (lf 2080563215)) (node (lf 4362592311) (lf 16107307120) (lf 4362592311) (lf 4362592311)) (node (lf 6241820701) (lf 11677581358) (lf 6241820701) (lf 6241820701)) (node (lf 140753864851644) (lf 134150821412912) (lf 140753864851644) (lf 140753864851644)))) (node (node (node (lf 90169886736517) (lf 3522845) (lf 891803990382395400) (lf 90169886736517)) (node (lf 26941055082509) (lf 94563235029036) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933166948361) (lf 8855355975473992138780) (lf 48933166948361) (lf 48933166948361)) (node (lf 6778560549) (lf 117660629778496) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046286980976582788) (lf 3293509) (lf 1152999578522746894) (lf 7527046286980976582788)) (node (lf 31339638579237) (lf 1008918479804039244) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843418185) (lf 139648580960286) (lf 62127843418185) (lf 62127843418185)) (node (lf 110016382146554406048989228) (lf 10402881616) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10256777044238822162438) (lf 3285391) (lf 891803991053746214) (lf 10256777044238822162438)) (node (lf 106115288719541) (lf 109962438246472) (lf 106115288719541) (lf 106115288719541)) (node (lf 9076798002144061571270) (lf 8855355984270085161004) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153054011731837160) (lf 1044920335634071572) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 303139) (lf 918823944650850332) (lf 1062977062656868420) (lf 303139)) (node (lf 17114325175) (lf 918826693429919772) (lf 17114325175) (lf 17114325175)) (node (lf 6510338079) (lf 864790089736650804) (lf 6510338079) (lf 6510338079)) (node (lf 140204310388927) (lf 118755510911044) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13355901063) (lf 3326247) (lf 5369266184) (lf 13355901063)) (node (lf 1433647) (lf 13087653934) (lf 1433647) (lf 1433647)) (node (lf 5302214667) (lf 9371909845535072895004) (lf 5302214667) (lf 5302214667)) (node (lf 7986798631) (lf 123158724870216) (lf 7986798631) (lf 7986798631))) (node (node (lf 96217938911367) (lf 3457359) (lf 9076861015148939018260) (lf 96217938911367)) (node (lf 103915996881045) (lf 139646433083459) (lf 103915996881045) (lf 103915996881045)) (node (lf 1744981) (lf 1008911880922333248) (lf 1744981) (lf 1744981)) (node (lf 1957999) (lf 118757658394632) (lf 1957999) (lf 1957999))) (node (node (lf 7896026205551422750854) (lf 3449251) (lf 130849266237488) (lf 7896026205551422750854)) (node (lf 417819) (lf 95667175931950) (lf 417819) (lf 417819)) (node (lf 14564384981) (lf 9371954890327439704108) (lf 14564384981) (lf 14564384981)) (node (lf 2007157) (lf 90170355908644) (lf 2007157) (lf 2007157))) (node (node (lf 99517413499013) (lf 1144000075715076124) (lf 1044953867785797712) (lf 99517413499013)) (node (lf 1153027620231151800) (lf 8855211860285916020764) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8657838173) (lf 139650057355316) (lf 8657838173) (lf 8657838173)) (node (lf 17249067201) (lf 118757658394704) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 155659) (lf 3178761) (lf 1108015258624950299) (lf 155659)) (node (lf 8486322024707362447522) (lf 1008893184392585246) (lf 9445840980998586548332) (lf 8486322024707362447522)) (node (lf 43435608825863) (lf 7896017197248293535772) (lf 43435608825863) (lf 43435608825863)) (node (lf 843843) (lf 8265105215404137693238) (lf 843843) (lf 843843))) (node (node (lf 1155085) (lf 3391797) (lf 134148203872264) (lf 1155085)) (node (lf 855780147877691534) (lf 107215269249088) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120960038027404) (lf 8264925058224903012382) (lf 120960038027404) (lf 120960038027404)) (node (lf 132506789404841) (lf 1080980466318344270) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 14161436819) (lf 3440987) (lf 90164517273636) (lf 14161436819)) (node (lf 65424633159703) (lf 1144046257687216240) (lf 65424633159703) (lf 65424633159703)) (node (lf 9003002018649834406036) (lf 7084333445201925619756) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1080995317913796782) (lf 1062934733606715404) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 4093878293) (lf 105562780491840) (lf 1153052355081388080) (lf 4093878293)) (node (lf 4094009373) (lf 112159850348620) (lf 4094009373) (lf 4094009373)) (node (lf 1827027) (lf 7527172397661583638574) (lf 1827027) (lf 1827027)) (node (lf 1144050111280365750) (lf 1071947981182058534) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 872488965) (lf 3293455) (lf 1044916484389896200) (lf 872488965)) (node (lf 90068884478223274941366282) (lf 112161461657676) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 57729259987013) (lf 7896071240443822080028) (lf 57729259987013) (lf 57729259987013)) (node (lf 1990819) (lf 112163071557696) (lf 1990819) (lf 1990819))) (node (node (lf 112709673787525) (lf 3506491) (lf 76971183046668) (lf 112709673787525)) (node (lf 3691421747) (lf 13423108168) (lf 3691421747) (lf 3691421747)) (node (lf 100948774286038799349235726) (lf 1080950779504345118) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906726091) (lf 9371954912317672259668) (lf 15906726091) (lf 15906726091))) (node (node (lf 14295408773) (lf 3178857) (lf 1071946878650286116) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 1144000076923781148) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038389123694614) (lf 7527136367765052981292) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 70926084153393) (lf 1044920335231418382) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 999886538786652302) (lf 139647641436227) (lf 1107994367903711300) (lf 999886538786652302)) (node (lf 4228309039) (lf 6346391615862070296604) (lf 4228309039) (lf 4228309039)) (node (lf 1843421) (lf 116559910174766) (lf 1843421) (lf 1843421)) (node (lf 2089087) (lf 891813891691561016) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2617319431) (lf 3277089) (lf 108856349163528) (lf 2617319431)) (node (lf 59926403915789) (lf 864786796906020910) (lf 59926403915789) (lf 59926403915789)) (node (lf 57729796874249) (lf 963856087936253980) (lf 57729796874249) (lf 57729796874249)) (node (lf 16443613413) (lf 9371954901322555981888) (lf 16443613413) (lf 16443613413))) (node (node (lf 43433863536651) (lf 3260743) (lf 8781623034677966864398) (lf 43433863536651)) (node (lf 31339638464533) (lf 13691805772) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396716473473078771784) (lf 11544100908) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 15906726093) (lf 85221680726024) (lf 15906726093) (lf 15906726093))) (node (node (lf 14429642899) (lf 3457393) (lf 9002983976757023670310) (lf 14429642899)) (node (lf 12953526455) (lf 131952670802032) (lf 12953526455) (lf 12953526455)) (node (lf 9076798002144061472918) (lf 963864884029276204) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140753663541480) (lf 738675561106538518) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1351843) (lf 107212853329948) (lf 972886377069412422) (lf 1351843)) (node (lf 9371810785588483047582) (lf 1080956280015552540) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 8523604047) (lf 7527172400960118521908) (lf 8523604047) (lf 8523604047)) (node (lf 1153061708313116862) (lf 134150821412932) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 1188989884648439812) (lf 3440941) (lf 130849266237448) (lf 1188989884648439812)) (node (lf 26941189316623) (lf 98961281540148) (lf 26941189316623) (lf 26941189316623)) (node (lf 1679437) (lf 131951865233436) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 963882476215320652) (lf 16577798375) (lf 16577798375))) (node (node (lf 783713206245908614) (lf 3211601) (lf 7305658333195195957270) (lf 783713206245908614)) (node (lf 9002857885867424759956) (lf 1080980466318344259) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 64327135158293) (lf 963880282695057480) (lf 64327135158293) (lf 64327135158293)) (node (lf 69826572574767) (lf 134150821412872) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 14564139157) (lf 3359103) (lf 1071965570347876400) (lf 14564139157)) (node (lf 1564861) (lf 12080775220) (lf 1564861) (lf 1564861)) (node (lf 14564368585) (lf 98967723868206) (lf 14564368585) (lf 14564368585)) (node (lf 16443662517) (lf 90168208523300) (lf 16443662517) (lf 16443662517))) (node (node (lf 8412490009117514285188) (lf 107213659291678) (lf 1108004263508508752) (lf 8412490009117514285188)) (node (lf 140750441906360) (lf 7084333436405832597532) (lf 140750441906360) (lf 140750441906360)) (node (lf 8657838161) (lf 7896071254737473241142) (lf 8657838161) (lf 8657838161)) (node (lf 17248952545) (lf 130852286480464) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204357) (lf 3293449) (lf 1108016358136594459) (lf 1204357)) (node (lf 101716168335525) (lf 10940039198) (lf 101716168335525) (lf 101716168335525)) (node (lf 98531217785703672605851654) (lf 7084369465202851627036) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1925349) (lf 123157516910646) (lf 1925349) (lf 1925349))) (node (node (lf 42333143932933) (lf 3359031) (lf 1062968266563715080) (lf 42333143932933)) (node (lf 1071961176664227982) (lf 1080969474624847936) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 129757137707148) (lf 98966650126366) (lf 129757137707148) (lf 129757137707148)) (node (lf 132506789159081) (lf 14362001486) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 46732801187861) (lf 3318163) (lf 1044925280483147812) (lf 46732801187861)) (node (lf 135802102669491) (lf 17047249022) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587207) (lf 95669054717996) (lf 48934106587207) (lf 48934106587207)) (node (lf 1974385) (lf 1153006726154289164) (lf 1974385) (lf 1974385))) (node (node (lf 85837127663780156267462668) (lf 112159850332227) (lf 891813886658396216) (lf 85837127663780156267462668)) (node (lf 1581245) (lf 1144026465202847820) (lf 1581245) (lf 1581245)) (node (lf 1728667) (lf 7896125293534955274286) (lf 1728667) (lf 1728667)) (node (lf 9372058511608756486326) (lf 101165472088112) (lf 9372058511608756486326) (lf 9372058511608756486326)))) (node (node (node (lf 2483134469) (lf 3162391) (lf 891795194289242120) (lf 2483134469)) (node (lf 11745452171) (lf 131952670957680) (lf 11745452171) (lf 11745452171)) (node (lf 44535120453641) (lf 7527172387765978988572) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315726437) (lf 12885540928) (lf 7315726437) (lf 7315726437))) (node (node (lf 95118293049477) (lf 3408193) (lf 1107962482066587660) (lf 95118293049477)) (node (lf 92487031301390908245950482) (lf 1144024269602144328) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 100949364644899552838074382) (lf 116558836432926) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1071986469458493610) (lf 9371954913417183887446) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7822230220957683957892) (lf 3309929) (lf 9445705833427346587684) (lf 7822230220957683957892)) (node (lf 9076653869361651826838) (lf 864777999537930270) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 8265006130714777223212) (lf 135804250415303) (lf 135804250415303)) (node (lf 111225898279995991999184944) (lf 1107970730014720014) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 4362330141) (lf 107213659275292) (lf 129749620490308) (lf 4362330141)) (node (lf 8523341871) (lf 7822131141761518780444) (lf 8523341871) (lf 8523341871)) (node (lf 14832803997) (lf 9371909855430677545006) (lf 14832803997) (lf 14832803997)) (node (lf 115457138711704186634616894) (lf 1062950677531951160) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 4764852231) (lf 3227941) (lf 130849266073608) (lf 4764852231)) (node (lf 90673421238057828838834188) (lf 95668451000366) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14497161414) (lf 1144000075715428380) (lf 14497161414) (lf 14497161414)) (node (lf 7449944167) (lf 918844280381472840) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961593105863866925062) (lf 3391821) (lf 738671708118220820) (lf 9961593105863866925062)) (node (lf 93089501971846011145191444) (lf 117653516173379) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 7718215763) (lf 11678318638) (lf 7718215763) (lf 7718215763)) (node (lf 132507057823917) (lf 91269867290632) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 12282159239) (lf 3424627) (lf 9445840942515679576102) (lf 12282159239)) (node (lf 12416622761) (lf 918828891647868972) (lf 12416622761) (lf 12416622761)) (node (lf 48934106603593) (lf 1144008871808450604) (lf 48934106603593) (lf 48934106603593)) (node (lf 111830139851395719213236274) (lf 891797948437413910) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1351717) (lf 1008913529384468508) (lf 1098987168514834502) (lf 1351717)) (node (lf 4362575921) (lf 6715389547731715719196) (lf 4362575921) (lf 4362575921)) (node (lf 17114603743) (lf 1008905279020580916) (lf 17114603743) (lf 17114603743)) (node (lf 70927023743041) (lf 108862053679174) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 145140366778372) (lf 3359023) (lf 108857020432392) (lf 145140366778372)) (node (lf 25841409253391) (lf 900827140072210486) (lf 25841409253391) (lf 25841409253391)) (node (lf 59928820162629) (lf 783718704742776862) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040911047) (lf 7896161338824648720460) (lf 16040911047) (lf 16040911047))) (node (node (lf 9731948684) (lf 3424597) (lf 891795194289618966) (lf 9731948684)) (node (lf 1499191) (lf 14362632278) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 1080976072030158924) (lf 51132995510293) (lf 51132995510293)) (node (lf 110621361578709332567834670) (lf 698136016963354636) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 14497022102) (lf 3473791) (lf 129749620490288) (lf 14497022102)) (node (lf 1564851) (lf 12214992950) (lf 1564851) (lf 1564851)) (node (lf 761931) (lf 7896026214343152943150) (lf 761931) (lf 761931)) (node (lf 1103514964915290292) (lf 1071946881670430756) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 30239724199943) (lf 864780749256523806) (lf 1108013059601662032) (lf 30239724199943)) (node (lf 680003) (lf 7822203199355556839452) (lf 680003) (lf 680003)) (node (lf 1153045214564942040) (lf 109963377180726) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 1157564758318907584) (lf 140747891277904) (lf 1157564758318907584) (lf 1157564758318907584))))) (node (node (node (node (lf 1204359) (lf 3457291) (lf 1108019659154571380) (lf 1204359)) (node (lf 101166412513444) (lf 1144001175226966046) (lf 101166412513444) (lf 101166412513444)) (node (lf 1035945575462789314) (lf 7896026204447548293148) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925351) (lf 7527172407557188288576) (lf 1925351) (lf 1925351))) (node (node (lf 9887797121271134789636) (lf 3506487) (lf 1153049056546455560) (lf 9887797121271134789636)) (node (lf 62126769446959) (lf 12885450816) (lf 62126769446959) (lf 62126769446959)) (node (lf 61028331806791) (lf 7896071241543333707806) (lf 61028331806791) (lf 61028331806791)) (node (lf 1049465172316979368) (lf 16107044942) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 12147925139) (lf 3490145) (lf 1153011673150652452) (lf 12147925139)) (node (lf 135802102669479) (lf 819740903752515612) (lf 135802102669479) (lf 135802102669479)) (node (lf 65426781003847) (lf 98967589650476) (lf 65426781003847) (lf 65426781003847)) (node (lf 62129856913489) (lf 747682759824424974) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 990878240020267148) (lf 116557896908867) (lf 9445804923614265196600) (lf 990878240020267148)) (node (lf 12684992669) (lf 139647641436238) (lf 12684992669) (lf 12684992669)) (node (lf 6510321749) (lf 954858784151945262) (lf 6510321749) (lf 6510321749)) (node (lf 16443613405) (lf 118757658394672) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 4630814725) (lf 3391773) (lf 891802890870751240) (lf 4630814725)) (node (lf 26941055131685) (lf 783720904101576748) (lf 26941055131685) (lf 26941055131685)) (node (lf 48933703852101) (lf 9371846795140289593372) (lf 48933703852101) (lf 48933703852101)) (node (lf 7315693637) (lf 8855392024062220468288) (lf 7315693637) (lf 7315693637))) (node (node (lf 7526974222789667537028) (lf 3178821) (lf 7969741115451901263886) (lf 7526974222789667537028)) (node (lf 12282388627) (lf 954875276826345539) (lf 12282388627) (lf 12282388627)) (node (lf 53331750412361) (lf 123155906297886) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129722662989) (lf 131956428636256) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 47832446984211) (lf 3244397) (lf 972868784883105830) (lf 47832446984211)) (node (lf 1405158271937331252) (lf 1008893187614048286) (lf 1405158271937331252) (lf 1405158271937331252)) (node (lf 135804116164759) (lf 7527172396562072010796) (lf 135804116164759) (lf 135804116164759)) (node (lf 132507192107241) (lf 828747553519894548) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 158333969612828) (lf 864780749122306076) (lf 140746078945348) (lf 158333969612828)) (node (lf 12953575583) (lf 774711505353801756) (lf 12953575583) (lf 12953575583)) (node (lf 1826911) (lf 139649654702126) (lf 1826911) (lf 1826911)) (node (lf 141304358953151) (lf 108859906113604) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 10134610055) (lf 3162407) (lf 891813885987192840) (lf 10134610055)) (node (lf 1062952877763674276) (lf 1008901984982138926) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 15571026121) (lf 9371900838335818137628) (lf 15571026121) (lf 15571026121)) (node (lf 7986864231) (lf 13422411848) (lf 7986864231) (lf 7986864231))) (node (node (lf 87420906365063) (lf 3539277) (lf 1044916484390289428) (lf 87420906365063)) (node (lf 134702322573461) (lf 131954482479182) (lf 134702322573461) (lf 134702322573461)) (node (lf 14295916691) (lf 1008906383364194358) (lf 14295916691) (lf 14295916691)) (node (lf 15906676941) (lf 101165472088072) (lf 15906676941) (lf 15906676941))) (node (node (lf 118208171532435) (lf 3211639) (lf 1098979471933243440) (lf 118208171532435)) (node (lf 516147) (lf 11543904300) (lf 516147) (lf 516147)) (node (lf 1549291054346977352) (lf 8855401020266358947884) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577880275) (lf 1071941933532561430) (lf 16577880275) (lf 16577880275))) (node (node (lf 88255274414894044026257412) (lf 10469269532) (lf 8781623065464292442182) (lf 88255274414894044026257412)) (node (lf 8657575985) (lf 774704903049543708) (lf 8657575985) (lf 8657575985)) (node (lf 17114587295) (lf 117659824472116) (lf 17114587295) (lf 17114587295)) (node (lf 14167680482237615964224) (lf 1071965571220619334) (lf 14167680482237615964224) (lf 14167680482237615964224)))) (node (node (node (lf 5033271307) (lf 3522863) (lf 1071965570347876360) (lf 5033271307)) (node (lf 91277957943850287122169894) (lf 1008906378532118582) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100344827939109294114947140) (lf 92369580572702) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15503777959) (lf 8855401037858544992332) (lf 15503777959) (lf 15503777959))) (node (node (lf 1204243) (lf 3408215) (lf 1098960780235767830) (lf 1204243)) (node (lf 34638441930775) (lf 1144031966183538774) (lf 34638441930775) (lf 34638441930775)) (node (lf 102762089264516544363790356) (lf 123156577386574) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203907735787) (lf 747682759690207244) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 253979) (lf 85771571191836) (lf 1044953867785797680) (lf 253979)) (node (lf 1466523) (lf 1008911879311720512) (lf 1466523) (lf 1466523)) (node (lf 680011) (lf 9371765740242601426990) (lf 680011) (lf 680011)) (node (lf 13798732086116386390102) (lf 1153011674963247140) (lf 13798732086116386390102) (lf 13798732086116386390102))) (node (node (lf 100617059377319) (lf 918821190502998046) (lf 1108016358136594512) (lf 100617059377319)) (node (lf 46734412161093) (lf 95667980976156) (lf 46734412161093) (lf 46734412161093)) (node (lf 140752589668568) (lf 963870381587415094) (lf 140752589668568) (lf 140752589668568)) (node (lf 3219847) (lf 1153040262265569368) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90119) (lf 3482023) (lf 1153049058358591592) (lf 90119)) (node (lf 127004935774343) (lf 954849988058832926) (lf 9076861061328427384936) (lf 127004935774343)) (node (lf 1630279) (lf 7527082315773431414812) (lf 1630279) (lf 1630279)) (node (lf 827459) (lf 8855392018564662329398) (lf 827459) (lf 827459))) (node (node (lf 11476787339) (lf 3326257) (lf 127550328799240) (lf 11476787339)) (node (lf 105015105872015) (lf 918839882200670272) (lf 105015105872015) (lf 105015105872015)) (node (lf 100344827939109294114897932) (lf 8264916051025648255006) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1621357445551800392) (lf 131955086458956) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 14161191059) (lf 3342681) (lf 747687701318516772) (lf 14161191059)) (node (lf 30239992635415) (lf 16107462768) (lf 30239992635415) (lf 30239992635415)) (node (lf 134704738771093) (lf 15033761888) (lf 134704738771093) (lf 134704738771093)) (node (lf 140203773452463) (lf 85221547048972) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1269899) (lf 107213927612460) (lf 1071986461069115440) (lf 1269899)) (node (lf 4362575901) (lf 109960827093064) (lf 4362575901) (lf 4362575901)) (node (lf 1810643) (lf 8855301942174068244526) (lf 1810643) (lf 1810643)) (node (lf 140204310323383) (lf 972868789379727398) (lf 140204310323383) (lf 140204310323383)))) (node (node (node (lf 1597579) (lf 3162383) (lf 81368424022024) (lf 1597579)) (node (lf 1400875) (lf 107215269986368) (lf 1400875) (lf 1400875)) (node (lf 1646665) (lf 7527136358968959959068) (lf 1646665) (lf 1646665)) (node (lf 1925315) (lf 7822338327135587500096) (lf 1925315) (lf 1925315))) (node (node (lf 112710479093899) (lf 3391803) (lf 1153056753127964680) (lf 112710479093899)) (node (lf 1369155863667154990) (lf 109956397858883) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 61029271330887) (lf 7822338308443889827870) (lf 61029271330887) (lf 61029271330887)) (node (lf 7315742795) (lf 9371909876321398472788) (lf 7315742795) (lf 7315742795))) (node (node (lf 12147990677) (lf 3228003) (lf 972867685371740196) (lf 12147990677)) (node (lf 105015642742935) (lf 1008892088102420508) (lf 105015642742935) (lf 105015642742935)) (node (lf 103366625961301253300994070) (lf 8264961094718503436332) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 62129722695729) (lf 891797947900542990) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 86441664369572064459407374) (lf 1335440) (lf 1062958370958917700) (lf 86441664369572064459407374)) (node (lf 4362592303) (lf 1144046256412147824) (lf 4362592303) (lf 4362592303)) (node (lf 6241755165) (lf 1144009971320078382) (lf 6241755165) (lf 6241755165)) (node (lf 140753864720572) (lf 135250333057072) (lf 140753864720572) (lf 140753864720572)))) (node (node (node (lf 1105927) (lf 3359007) (lf 91264834125832) (lf 1105927)) (node (lf 59926672416805) (lf 11544059948) (lf 59926672416805) (lf 59926672416805)) (node (lf 57729259970569) (lf 112160655638556) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906709733) (lf 9371909865326282195008) (lf 15906709733) (lf 15906709733))) (node (node (lf 1171471) (lf 3342661) (lf 8781478919489890746382) (lf 1171471)) (node (lf 31339638579221) (lf 1080976068271767619) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192781) (lf 783720904437121068) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177963) (lf 127553751703656) (lf 16175177963) (lf 16175177963))) (node (node (lf 10256777044239291965446) (lf 3342703) (lf 8781541983078813581350) (lf 10256777044239291965446)) (node (lf 101717107974313) (lf 112161461502028) (lf 101717107974313) (lf 101717107974313)) (node (lf 8191327264458147414166) (lf 112161729380396) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1153054011731837160) (lf 1062934734143586324) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 319523) (lf 918820090991370268) (lf 1108013059601662020) (lf 319523)) (node (lf 12819226783) (lf 92369446354972) (lf 12819226783) (lf 12819226783)) (node (lf 6376054863) (lf 7822284277342989189172) (lf 6376054863) (lf 6376054863)) (node (lf 1153061708850118878) (lf 127553751547972) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 13356032135) (lf 3195179) (lf 118753161936904) (lf 13356032135)) (node (lf 26941189349415) (lf 1144009973803499566) (lf 26941189349415) (lf 26941189349415)) (node (lf 15772262603) (lf 8855446047466539712540) (lf 15772262603) (lf 15772262603)) (node (lf 6912794663) (lf 131954818023496) (lf 6912794663) (lf 6912794663))) (node (node (lf 711647915559436422) (lf 3490127) (lf 9445840932620074926100) (lf 711647915559436422)) (node (lf 134702322458773) (lf 139651063988302) (lf 134702322458773) (lf 134702322458773)) (node (lf 48933972369477) (lf 12886278208) (lf 48933972369477) (lf 48933972369477)) (node (lf 62129856929871) (lf 127553751547912) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12416376981) (lf 3187075) (lf 108857020432432) (lf 12416376981)) (node (lf 1007667) (lf 1080959577745129518) (lf 1007667) (lf 1007667)) (node (lf 15101272279) (lf 131952938975276) (lf 15101272279) (lf 15101272279)) (node (lf 64329148440629) (lf 891802896575283236) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 125905692565637) (lf 1144003926019784732) (lf 1062968266563715152) (lf 125905692565637)) (node (lf 1153027620231151800) (lf 94568469331996) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 70925010280529) (lf 7527136373262611120182) (lf 70925010280529) (lf 70925010280529)) (node (lf 141304358904033) (lf 127553751547984) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 1108015261108060268) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 1008913529518686238) (lf 9445840982098098176110) (lf 8486285992611741450374)) (node (lf 56630687948871) (lf 8264952078723155656732) (lf 56630687948871) (lf 56630687948871)) (node (lf 843811) (lf 8855401025763917086774) (lf 843811) (lf 843811))) (node (node (lf 24740957888523) (lf 3424565) (lf 135247849717768) (lf 24740957888523)) (node (lf 1071961176664260774) (lf 954868679756505152) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 129756131049612) (lf 95668115193886) (lf 129756131049612) (lf 129756131049612)) (node (lf 128108608430249) (lf 14227767374) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7748434236364146507923) (lf 3473755) (lf 891802890870849572) (lf 7748434236364146507923)) (node (lf 93694038668630720082395158) (lf 17046683683) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1098997070630109332) (lf 7527055302971760164908) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 1144046262788374702) (lf 1071941932861472780) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 6241361941) (lf 107215269789760) (lf 1153056753127964720) (lf 6241361941)) (node (lf 12953559221) (lf 954875280852942924) (lf 12953559221) (lf 12953559221)) (node (lf 1827019) (lf 900815588220796974) (lf 1827019) (lf 1827019)) (node (lf 1144050111280234678) (lf 1098969578946330662) (lf 1144050111280234678) (lf 1144050111280234678)))) (node (node (node (lf 1409359877) (lf 3490067) (lf 1071938082556772360) (lf 1409359877)) (node (lf 11745468587) (lf 112163273637964) (lf 11745468587) (lf 11745468587)) (node (lf 40136939708425) (lf 8855301932278463594524) (lf 40136939708425) (lf 40136939708425)) (node (lf 1597603) (lf 954868679756595264) (lf 1597603) (lf 1597603))) (node (node (lf 95118293082253) (lf 3522875) (lf 891789697402585100) (lf 95118293082253)) (node (lf 3557187603) (lf 13422362691) (lf 3557187603) (lf 3557187603)) (node (lf 100949364581849158054887438) (lf 10603839518) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 15906726059) (lf 131955623329876) (lf 15906726059) (lf 15906726059))) (node (node (lf 14295670933) (lf 3211625) (lf 1098968476817162276) (lf 14295670933)) (node (lf 9076653869361651925158) (lf 92369581113374) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 864785691690139692) (lf 119311441748167) (lf 119311441748167)) (node (lf 62129454063665) (lf 1062934733740933134) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 999903581552459926) (lf 734173611149213724) (lf 1153030364848504900) (lf 999903581552459926)) (node (lf 4228309023) (lf 6641539521041959993372) (lf 4228309023) (lf 4228309023)) (node (lf 15101304989) (lf 8265105211006091182126) (lf 15101304989) (lf 15101304989)) (node (lf 70927023792239) (lf 101165472284728) (lf 70927023792239) (lf 70927023792239)))) (node (node (node (lf 4764803079) (lf 3326241) (lf 5369102344) (lf 4764803079)) (node (lf 90671650296583557193433100) (lf 900827139535339566) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 57730333745161) (lf 1008892084881047580) (lf 57730333745161) (lf 57730333745161)) (node (lf 15906676901) (lf 131954281152576) (lf 15906676901) (lf 15906676901))) (node (node (lf 43433863536647) (lf 3293511) (lf 9076861011850404134926) (lf 43433863536647)) (node (lf 64325255864357) (lf 1144026466477916236) (lf 64325255864357) (lf 64325255864357)) (node (lf 12396716473473078755400) (lf 918829992770109486) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 15906726061) (lf 85222083428360) (lf 15906726061) (lf 15906726061))) (node (node (lf 10671546503) (lf 3482023) (lf 9445705834526858215462) (lf 10671546503)) (node (lf 12416639145) (lf 1376400) (lf 12416639145) (lf 12416639145)) (node (lf 9076798001593970114710) (lf 1008900880974069804) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 140753663525096) (lf 747682760361295894) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1368227) (lf 963859940924637212) (lf 1044943972181082182) (lf 1368227)) (node (lf 1581121) (lf 11275567132) (lf 1581121) (lf 1581121)) (node (lf 6375989279) (lf 109963242962996) (lf 6375989279) (lf 6375989279)) (node (lf 1148553160883421374) (lf 135247849619483) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1188989884648439812) (lf 3457325) (lf 134148203773960) (lf 1188989884648439812)) (node (lf 61026184060967) (lf 12080144436) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388921925) (lf 9372026939125384740892) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257863) (lf 1080976068271784012) (lf 15638257863) (lf 15638257863))) (node (node (lf 783713206178758790) (lf 3244369) (lf 747680006884605974) (lf 783713206178758790)) (node (lf 9002839869819446395028) (lf 14227767363) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 64327403610181) (lf 13423149128) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129856700463) (lf 135247849283592) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12349259924) (lf 3383707) (lf 1107994367903711280) (lf 12349259924)) (node (lf 1548467) (lf 864791193677463606) (lf 1548467) (lf 1548467)) (node (lf 15101272265) (lf 7084369475098456277038) (lf 15101272265) (lf 15101272265)) (node (lf 16443547861) (lf 972867689868099620) (lf 16443547861) (lf 16443547861))) (node (node (lf 8412526037914533249156) (lf 783715955963707422) (lf 1153040260453302352) (lf 8412526037914533249156)) (node (lf 565315) (lf 7379481341585722294300) (lf 565315) (lf 565315)) (node (lf 106390194929471084095537232) (lf 8855301946572114755638) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 17248952513) (lf 130850138996816) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1335429) (lf 3326217) (lf 1108016360619688046) (lf 1335429)) (node (lf 128104447402149) (lf 10603749406) (lf 128104447402149) (lf 128104447402149)) (node (lf 98531217821732469624815622) (lf 7527091322972686172188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1990885) (lf 9371954895824997842998) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3408183) (lf 1153040260453302280) (lf 42334217805837)) (node (lf 8781505959233624260750) (lf 1080971125838446656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 44535523139655) (lf 100066161770526) (lf 44535523139655) (lf 44535523139655)) (node (lf 1080992019110461640) (lf 1144031961552699470) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10182836931262867980292) (lf 3375457) (lf 1071946878650023972) (lf 10182836931262867980292)) (node (lf 105015777091751) (lf 711654512695427100) (lf 105015777091751) (lf 105015777091751)) (node (lf 65426915254343) (lf 7527082324569524437036) (lf 65426915254343) (lf 65426915254343)) (node (lf 62129856946281) (lf 698139315632504846) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 103914386137229) (lf 112163273441356) (lf 8781541992974418231352) (lf 103914386137229)) (node (lf 12685058221) (lf 116557896908878) (lf 12685058221) (lf 12685058221)) (node (lf 1663131) (lf 8855355985369596788782) (lf 1663131) (lf 1663131)) (node (lf 1040507) (lf 10402431024) (lf 1040507) (lf 1040507)))) (node (node (node (lf 4630618117) (lf 3277079) (lf 82468740972552) (lf 4630618117)) (node (lf 15772016811) (lf 1376419) (lf 15772016811) (lf 15772016811)) (node (lf 57730333745223) (lf 900805692616146972) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852597349) (lf 1144019866924728384) (lf 7852597349) (lf 7852597349))) (node (node (lf 112710479093893) (lf 3506497) (lf 9076861010750892507148) (lf 112710479093893)) (node (lf 12282405043) (lf 112161125417036) (lf 12282405043) (lf 12282405043)) (node (lf 44535523156041) (lf 117658348077086) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941613) (lf 131955757547606) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 3342697) (lf 9076861023945032040484) (lf 1237015)) (node (lf 9076653868811560468630) (lf 900806796556959774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 8855301941074556616748) (lf 119311441649815) (lf 119311441649815)) (node (lf 111225898279995991998988336) (lf 738675560972320788) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 6509813789) (lf 783715955829489692) (lf 130849266335812) (lf 6509813789)) (node (lf 8523341855) (lf 8264852999531353325596) (lf 8523341855) (lf 8523341855)) (node (lf 1810637) (lf 123156980039726) (lf 1810637) (lf 1810637)) (node (lf 115457138711704186097745982) (lf 1071957876786708536) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 2617434119) (lf 3260709) (lf 135247849455624) (lf 2617434119)) (node (lf 130303739125901) (lf 95662746656814) (lf 130303739125901) (lf 130303739125901)) (node (lf 15570903238) (lf 7896161312436369653788) (lf 15570903238) (lf 15570903238)) (node (lf 7986815079) (lf 8855355999663247949896) (lf 7986815079) (lf 7986815079))) (node (node (lf 9961593105864873598982) (lf 3440973) (lf 81369229557780) (lf 9961593105864873598982)) (node (lf 93091568025198314593337380) (lf 123156241842254) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 5704933395) (lf 918833291304992820) (lf 5704933395) (lf 5704933395)) (node (lf 16175177933) (lf 3221446664) (lf 16175177933) (lf 16175177933))) (node (node (lf 14429642887) (lf 3195253) (lf 1044936275599491120) (lf 14429642887)) (node (lf 12953526441) (lf 94567664304172) (lf 12953526441) (lf 12953526441)) (node (lf 53332287348809) (lf 8855392013067104190508) (lf 53332287348809) (lf 53332287348809)) (node (lf 16577896691) (lf 85222218137622) (lf 16577896691) (lf 16577896691))) (node (node (lf 55528894341157) (lf 1080953531236483100) (lf 1107994367903793222) (lf 55528894341157)) (node (lf 4362543153) (lf 7084324429206577840156) (lf 4362543153) (lf 4362543153)) (node (lf 15101321375) (lf 12080234548) (lf 15101321375) (lf 15101321375)) (node (lf 70927023611969) (lf 1044943975603830854) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 1138699) (lf 3408175) (lf 972886377069330440) (lf 1138699)) (node (lf 34637770711055) (lf 918834384642531382) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535388872717) (lf 810740302507048990) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040911015) (lf 8855392030659290234956) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731948684) (lf 3473749) (lf 82468741349398) (lf 9731948684)) (node (lf 31339772796967) (lf 14362001475) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045589) (lf 13691584588) (lf 64327672045589) (lf 64327672045589)) (node (lf 110620845065368920025317422) (lf 698139315498287116) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 14497022100) (lf 3506559) (lf 130849266335792) (lf 14497022100)) (node (lf 1564843) (lf 918839886764146752) (lf 1564843) (lf 1564843)) (node (lf 778323) (lf 8264961095818015064110) (lf 778323) (lf 778323)) (node (lf 2023543) (lf 1098968479434702884) (lf 2023543) (lf 2023543))) (node (node (lf 10846928735012479320070) (lf 878307491057238046) (lf 1071986461069115472) (lf 10846928735012479320070)) (node (lf 1630403) (lf 7895990175650529263644) (lf 1630403) (lf 1630403)) (node (lf 123709958095064) (lf 7822338321638029361206) (lf 123709958095064) (lf 123709958095064)) (node (lf 3162371) (lf 1044953871208480856) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335431) (lf 3490059) (lf 1153055655428358260) (lf 1335431)) (node (lf 127554691580068) (lf 94569275613228) (lf 127554691580068) (lf 127554691580068)) (node (lf 963880284776317062) (lf 8264961085922410414108) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990887) (lf 900825483825446976) (lf 1990887) (lf 1990887))) (node (node (lf 86321394720907) (lf 3178809) (lf 1108015258624950280) (lf 86321394720907)) (node (lf 62126769446957) (lf 13087801408) (lf 62126769446957) (lf 62126769446957)) (node (lf 44535523106831) (lf 8855301933377975222302) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080992019110232232) (lf 1144046255204073550) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 14295408787) (lf 3514795) (lf 828752496758816804) (lf 14295408787)) (node (lf 135802102669463) (lf 864776900026302492) (lf 135802102669463) (lf 135802102669463)) (node (lf 47834326425623) (lf 7084369473998944649260) (lf 47834326425623) (lf 47834326425623)) (node (lf 62129856913457) (lf 85221681004558) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 990895282651873428) (lf 117657408553027) (lf 9445840952411284226104) (lf 990895282651873428)) (node (lf 1548461) (lf 14228258900) (lf 1548461) (lf 1548461)) (node (lf 6510321741) (lf 963865983540903982) (lf 6510321741) (lf 6510321741)) (node (lf 16443613373) (lf 127553751547952) (lf 16443613373) (lf 16443613373)))) (node (node (node (lf 10000375941) (lf 3440925) (lf 90165322481672) (lf 10000375941)) (node (lf 26941055131661) (lf 900827139401121836) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729796874309) (lf 918820091125661724) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693605) (lf 116561118134336) (lf 7315693605) (lf 7315693605))) (node (node (lf 7527046280383705464964) (lf 3195205) (lf 8781397854696597929998) (lf 7527046280383705464964)) (node (lf 16308953267) (lf 954875284275494988) (lf 16308953267) (lf 16308953267)) (node (lf 62127843434569) (lf 9371954882630858309662) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722466349) (lf 139653010145376) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 47832447049751) (lf 3309933) (lf 1153012772662280230) (lf 47832447049751)) (node (lf 171527639580724) (lf 10604380190) (lf 171527639580724) (lf 171527639580724)) (node (lf 135804653068487) (lf 109962706092076) (lf 135804653068487) (lf 135804653068487)) (node (lf 141303419363565) (lf 85222083821588) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 158336117096476) (lf 864776894858919964) (lf 1044953867785797700) (lf 158336117096476)) (node (lf 17114341567) (lf 783718704608559132) (lf 17114341567) (lf 17114341567)) (node (lf 6510338135) (lf 7084369478396991160372) (lf 6510338135) (lf 6510338135)) (node (lf 141304358887647) (lf 10402529348) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 11208351879) (lf 3227943) (lf 101160438923272) (lf 11208351879)) (node (lf 1062944631225090188) (lf 1080959579020197934) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1663051) (lf 8265105201110486532124) (lf 1663051) (lf 1663051)) (node (lf 7449927751) (lf 1144024264971239496) (lf 7449927751) (lf 7449927751))) (node (node (lf 96216999387271) (lf 3359055) (lf 891794095449096212) (lf 96216999387271)) (node (lf 101716973625493) (lf 1335374) (lf 101716973625493) (lf 101716973625493)) (node (lf 16309215443) (lf 12215189558) (lf 16309215443) (lf 16309215443)) (node (lf 15906676909) (lf 10402430984) (lf 15906676909) (lf 15906676909))) (node (node (lf 100615985488007) (lf 3252619) (lf 108856349327408) (lf 100615985488007)) (node (lf 516139) (lf 819750799357165614) (lf 516139) (lf 516139)) (node (lf 1549291054346960968) (lf 117659287601196) (lf 1549291054346960968) (lf 1549291054346960968)) (node (lf 16577880243) (lf 747687708499165220) (lf 16577880243) (lf 16577880243))) (node (node (lf 99517413531813) (lf 10940022812) (lf 9076843028238220197958) (lf 99517413531813)) (node (lf 96718788228421268288241712) (lf 7822194192156302082076) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1144037465621446814) (lf 123157382692916) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 1729453182927241280) (lf 1098987171132375110) (lf 1729453182927241280) (lf 1729453182927241280)))) (node (node (node (lf 80396297311661228071944203) (lf 3178801) (lf 1098987168514752520) (lf 80396297311661228071944203)) (node (lf 91277957943850287122169870) (lf 12215148598) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 100344237589254090412032012) (lf 1008898686111711262) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 1908841) (lf 117661435084876) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 3424599) (lf 9445705825730765193238) (lf 1543675923)) (node (lf 65425170178103) (lf 15033720928) (lf 65425170178103) (lf 65425170178103)) (node (lf 102762974726248130400632852) (lf 1376334) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 140203907735783) (lf 85221546786828) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 221195) (lf 107212853870620) (lf 1071975465952673840) (lf 221195)) (node (lf 1400987) (lf 1080969473349779520) (lf 1400987) (lf 1400987)) (node (lf 1007691) (lf 7527136368864564609070) (lf 1007691) (lf 1007691)) (node (lf 13798700558169410289718) (lf 91269867372582) (lf 13798700558169410289718) (lf 13798700558169410289718))) (node (node (lf 96218610196615) (lf 918841536971112478) (lf 1153052355081388112) (lf 96218610196615)) (node (lf 97926090784102505085681668) (lf 9371729701549977747484) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 140752589652184) (lf 1008906378532208694) (lf 140752589652184) (lf 140752589652184)) (node (lf 3285391) (lf 1062977065811017832) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p36605 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e49a0841705ea0994898851301d61e3c9bcc3cb26ef17740d75375926a1a129b9c4f921a94dc648a8862a6df163c245536d8c6a1a123cac6730f2a4dae3128712a6d3109c039536784de07e29b2c2a70e361c8489593638f3244ca9b0c3ef0c8213bc201535f8f1a1c14318454d97362e943758ba88a97152c2c6854ca6bb019c94a535b8aca4d6626c8548a6af13c42015355809242ea9a9c04b26a305140028070a69f00cc0385341861a4d029a6c4270d0a18e4891532f87e2105c0a1932f11994d2e3318523082d4d26992804f268f24d40388335922a2052199c33306ea0cd29a2c051034a050a9a1c6490d394d060e39332a67f0efc91149618e2a258443181c70c0a1df40fc87ad04ca03b299ec85f2677257c41453398a6e108a99bc1c703f24cd69788070a667196c02b81faa6630fdc20e532f928a20da179c06108410bbe179836f05dd4cb62d485d30bed49c60339270a657054c2ed8548a65314d420e495d8c221df4492896912b907a60e6804103d14c9e2d687ed0bf521be4a7886e90e722ec43953258cb21a12991c22904fd0c66355870a862b0c6418a8380a6430f0c1e38212a63f0f0419653198c5a00a2917c27f0f2e48ba435d31910d507660e28035049a076298ec081017d4c6e0408028a2ef1d5c3ba478f8f1e187c3c95173a2ea45dc38b9172a63325ac4b852478306491c2cc45ff87764a3a2fec5ff0b0a17f298bc979115f0dac45d88aea62b0c4c4b9889992ca2262989c6730f761e32988c31f0a8d06860c081a0a61f175c2fb530d89b61d8a985c7bb0e114c260e8823100514c1e97c92e3a5c601ca982c04f25cd4c0e18181faa6030eec1f152ff84ca1c3297ec01f0c614bee33392f987e210524acc94512b14bde1b9837f04b54bd60e786770c614bce0e3830d00d607ec978c70f10194bbe037885390a64bb64b4880e926324c4441c95f11054bae387892ca5d3259c43f52e787e21054972c06f25c723244b3880ca5c308bc14648f592ca23d296fc66b0d312f1e5e384c117954b761d383dea5b70fbc20052d992ce232296bc58b0b2e123296ac1c503b14b4e146870ca5a319ac34b52cf87de18e421f8400a59b1d642cc52cb8c72110c34252c98ee61e9a963c4610b3e11fa062c5dd07961f32060c0c100260312919c3c324654b163b7876b0c614b0e48e891f116d06be0c181aea57f0efc2ea87eb0f9619cc1ca85ad0f521aac1f644878baa4afa240c4810aea121a960c59d0ab217ba95fc7eb257b0efc3e652bb8b6e1ea28ffc4c10fa61bac8ff43ed8f4e1ea43ab864d0c610fae1f6836d07d51ff600787fd0ff54ade03292b6a57348a448b52b787ee150c33c8424a56b192c10b869aa567073c18d8219042124ce38f86550d0d228631d81d8913f14d421147ff86564a8a3fcc89f11421fe43ff895b12661dfe3bf86050d094ac615f8380a55f0adc19752ad87360e7c0f852ab928a2282954c4d90b3120c64b488309283259c4a052a79e621662462c91511894a964b48852a5471d5c3c852a18cde4a7a42dc1050701200e401885a8117061c0454905928a241220fc3f7083d4a7e1fb8420a52b0fdc94a529d83c200a294dc371052548c691888e4a5331aac384400b8cae002a94bc2130cee19ec3e752958cfa1082949c1cf042548762d7921c82670e740cf41238266048c0145291823e04b4014528f845e0a4a0cfc5b5033d4a361fb8424a5170d5c928528987ee4a1e33e8424a4db06049365285839e19f4109528387260fa2940c6d904c120964af8824a4ff0e541f4527d86ae342a935c18124d549ee43488df92de237a93cc8c310672514419493d92be24f293bc5ab091949d62d6839b0f5149ce4b488bea4e319f410848fb92de23ea92ed25d11f549be41e8918900f201c472490392d621aa47fc91f1205201640288fea4c30604930526d8b7249ae1c981a0a4d3231448a8858a4cf16dc24952658722492a05cc5b9017149862dd92608017002c000863908021a14931c8bf12d224ba073c183030e039a930c3a10341497e4b68736a4bb25bc445525b845e0a3a92cc66d0d2d1a86309878c8d3f1a7c30986a0a4af187c3128708a4ab184c30a870892db25b44b78948929b201c4a652538f2e173437587b0a4a30e441f1524f86ae0f8a911c353244549360e881d30701492e1178260a4730e9491c483d92d620f2924c1df072e096a923c10b035d22364b5888ca48b0fe41fd8598a487134c294524180ca108291fc2b7045e0e5c1c0523d8732049c90a523b84fe0d8c1895239855a0c4a91bc34f02e948d60978176a467060c0a881ae8e23192434b470f92ce2172076c70f0c3a1c42075c0eb003603b245cc97907be202e40588b890fb202c43e49238ff2248c308522fa45e1eda918c94f12e948be4ba8879929e21e243ac96f10e948b608180288363060c0d8522b89b21432423c96f108d21264bb891f109148a64b7896ca44f023413052258aea12c21a8c35124470e3c1f15221872e097290fc96d12de22ca05cc181017248761ce81a0a43717042e28cae9013202442150b3a16242b438d90b2a433189430a83a10b7648540cf87ab024e1dd20cfc1810252067a90bc6250c3a060c0d7815302a21e4290ac181033d484e14e86ef0e71119e233848aa423484474384b91d39484626084c71ce1) (ReplayFast.packedGroup 6 0x8b417f91088de31cf49cf912c8dcf1aac38642ffa24a1a9c17f43d3a5c614649d042ff8cce071c02783f100de4c144078817102a25a44588915124a2344431841726e607e413282ff22621de430886a30de244b439e866b0e190bfe33381c703f209941f8939c845b44a433881cf0642191c116911f0432084434c831d062e1cf43a1913105f71f2489691330f5e342a116d1290ce2073c892804f0642191c116912700e6205c40a88b1122a234444282fb042611541329111275a1a5a17dd37d226219c41f88647065643ac28c84170cbe44b439e86ab25be07f4386422da25219c40e78321224a013c1f886470d6e3db47b486a700de203c40b881512d222c448a88bf10ce255c468888511ca0bd4109826522224eb48918403080211b42d1879d2262198c17d82ff260a105c23085c70a3a160c4858911121225ac48f896f129622b4469848326be0a8415183d907a61ccc1b586e7039201ec116535f849208fc1b5479d84ca0bd47b5879d225e4d7c3c8878d26f614cc1e491330f9a0f6435582a1275f08ec371535f8c4a1d44371823b05420cec3b4479d8eae4d7c3c883fb07f214cc3ce8598a75b1c543a182a727570f6489948e5a24a013c353806f102a245445188e4a753023407d53a787ae0d029afc7570f321e443c6935f0a664e961e487cca7471d0c89983d922214e7633693690c4a1d4430886f1225a4dfe39e870c8a431e4419590ea864344a4290938d224e0c84884804d26fe447c039880f12d222fc9ce912307de00cc20184f127364354898830d2743059c875539f84de44429cdc3ef27354e7602681c7101e20544b48915117e218c0fd860d0cca44c4891939b8066100c9b084f122ee44bc17190d4a6ff4e749c69127009a01cc4078969117e205448a886311464dfc875939b060644c42a18326a73701340e381fb15024e6c19f539da71a449c0268073101e25a445f8815122a218c45181c705ea07ec19f860d273719941619131273345dc891539785ea0c0419386bb8a8643aa190d38d224e19bc0e78321223e4acc10c90eb0422012c17a831d00e644c440b880d0a3622c44b38907106a051c2ae834d0372339a190d12b06424444891803300ea203c40a8969122a221445f83ef0d754e5611b8380864f19bc3c8875722464e448974321a71a449c0e783f705ea4dfc8758321064e448c019939500ea4bb697688bea72b3dac1f7803308061004278807509ca11ec86a88152156040c48a803f114600a419f808305860e049c9c19702694dfe9c6937ea72300cc9b0537f86724dfa8bbc03308064d84272912f0c9245da9c7c1c70cca0c340fd538d8cde1e561fb8451084114868959129224a14843ca538b854e4e0638a8698a6e7071c33381fa961f19c495946f5903201fa35dc3d70ce2073c888821304ca0a9c15086bf0802448a290c04f0d4e01bc40b88b111a20fc429091090dea44c49a590eb0d7619c4959911f009e1a9c0378815122a228c54cc2f511cb23941a046bb8a424424338804f0d4e01bc40b88b111a20fc437a9131269643ac959911f039e084c1329111009e1a9c0378815122a22143c99133102e22c446883f10cc6105c451880f12d224941eb8341054e0a843bd87790d76184454c87e5161d1bd602786a700de205448a88a3102e22c44a388850a42442446886f5063a447c17a8341063a447c472c3d722211f6e0a0800f034601dc06580ef21751bd633881cf0422084c10c82652222447c3c9913326f61bd432f912d0f761d0492b46f587e2105c289878f0f5a1eec89686a50e361bd23c9c72907b20a9a290c04f0d4e01bc40a891510c6205c45888d107e2071c333852122624d2c0fd90eb060605ac88f46a78066448a290c667038e013c9b990eb00e62054290891505ea218c0fd45218cda199c0e383f11eda3da44078817102a4e044b488b1122a1c54888892512ae23444bd886325f6105c9b481fb03f2144c29087510eae0c1c185826d04ce09bc3c98611225e44b43d686a70e8212c489988e5129e1da43ed88ab07060daa9c1c1c706024e0a9b9c16b0cce071c027937305ea4e0e0fd938310b94dce29c866d0f221d5c89781f3043a33bc2b6816922464dcc680538984da07e29bdc3f10f224c4c289912d0cbe105a9b4c3f1038e199c0fd841705ea144c3c84795a24e449402783f122564dec88486670f2a4da487593858a324b8e9718416a6d344949bd9109270a4da422a8ceea70f09940775369a2220c7c9b4866d0cce071c0278073102a4e041ab89151c46218c1ee81f9226609bc3a0912ca6d319b4027869526d24e0633381c707e2203c40b881512d222c448a892511a2218c20b81f90a2609949c05385a24a449c027913125c64df29c1c967101a01ca3eec8cf26e207e23cad12522564dec8848667038e449c02783f1223e01cc40b881511622454468897b10c64df420b81fb03f244c428982f504ca4444137912d0f2a1eec3d691330e520f642f587dca7031e4431287510e1a1844352912ca6f7449c89281cf0ce24dec10c92b3042243ac18e85190a96340a9bdc671039e449c892804f223e01cc40b881511622454468888526fa44c49bf90eb0656084c132911107ae4dec15380f90e360a2c896537f826e05d29bec3f10cc6145c20b537b88aa2e2a999c3f1038e43ac42e88c92666)) (q (ReplayFast.packedGroup 6 0x232c3c7912f0f7613cc89985eb0abd0c8689280cb221240fc194804721d60c8481f91250cce0fc49c29126905323243c9c967101a01d2190c6a700e205b486a86a721d6199c1f8880f102e20544b488b1122a22fc46888632696105c89885130cda4dcc17a92a3225e1e4c89140cb8652011c00f806300be4494875903f2176032c89382190ce203e419082f5041a0994414865f225a0a249814321a1d642ec0d28f6b064244c418e820d16660f1c0d540cb843219c4353816d21aa03fc0368817019622c4289852311a244c40a1831d225a1e443c7820d0c2e1c0c34c47c58c8e1aac39e86e28a670b4427c81188287197c25492f8819720344b38835102e22c4468880f12d21fec1f884170286104c30780cb001d0ca689280470652018c02e9109207e42ec33386a7266e09b488844018c4a1c32194d1250652447c20090eb008e40fc299910900be1f0e87590bb034a3dac88880f907ae2cbc5a183bd03551e4e32084f90805100634a868f21d640fc88f83f1008e004400e801b1ed614cc03a9109102e205402f820303fe22c448a90bb22222344442934b226210048938519082e104c32f912d01da1b9c3e287bb0f8644ac0d991330e521e4c0688cc0880340fc03a881112be212c4078969117e444485d868f223e1a9c2b4856d22461e443ab875f225e1904201840109f211b486a80f9034a0f5c0de8189017a04d485582eb012e0e3c1cb8b52865340fc88f9125166e43ac0238533221219c419491270d3a19248919177225d0ca602390eb0a66442433883f10d4e01b4407881712d222c445f88d1269644c434e86330c2e448c20184e5065114ce3339382865343ac7b5805f217606941948533035a3292194c7910ae21e2c19485d5035e329259bc175008e447c875903f0d4e01c440a891510c64d94884805f21760fc440b88b111a24d2c8988f6b265e03e429981a5035a2cda9b2c30126e54cbe8758f6b00be080c85d80f90f1e069459b85dd035914460e792708a1f143c2c385108427084c81f48cb8a26145c898866d254520a602a83f10a32069420b932f119600344af882901a54d8e06a933b119516d62da819ca6bf1a649a8c6150e194ce63368698a60704dc7b590bb0356069459f52e983f20a9c971d2e910b94ace01d84f101fe100c0a288bd1533259c41a48e58c121804467c30103f5227e17185070ee91e7e0e388e48d770c0c18086bb22611de635286c48de31d7c1c04607807e48b229fc66f07ee114499c43278c42188c014432387e20c349a5937326e2233a116c3f70cda114444f4213a252084c11642fb809e4df2109c6090c024b8c10983270c664b8c109866f06460bec88f8075102a245444288a32222073c1fb8f6b22461904897834105ea4a14132879922660f649b2912d0d560a2414186310f3e14863ad838086830d041ec93628647180497182130c120c8c193d109009a1bc2191c075101e25a445f81cf0c664b8c109938d224e19bc1fb8f6b2246190489787570c621aac357879f06464a14193878d0a7e0f243cc87cc86470c8c1948380842718243009125009e084c338866b221244b4353806f102a2454431939f03f1084e8928521009e4b8c353806f0426442498191108427448c8889131009e181c353806f102e22c4468934b21d64acc88f81cf0c02105c2898815122a22149718f6b0c8244bc3bc821304ca4eb41eb9365225a1aac384828905061e7c3cc83810f9604242ee81648ef344c402786070d4e01bc40b88b111a24d2c8758815122a228c9598a99223d14868928779224e148489153038c12180440a891510c607e4132826f225a1f6e39e86e68a43013c019864100de14848974779809e4b8c30386010d4e4c14037880f102e20544068969116224544b387fb11a2218c4518885106a105c289877922124da43ab93028ef3073c3bc81cf0c661f6c34c820f0e2a4e8c13282a722211f6e35391110fb64c0e897864122451f6e31986090c0e1d5c3c882f503fa0cac87587db01fe435428387990eea44cc16183d906794b8e895863d224514863ab86070c02205c40a88b1122a2344431841726d2144c28c8521221145de02588cc8643198c190492592d224943084f6d8dde3b024adc1cf0421255e4b3895a9297203c03648cd80664d84433d2ed00d90c8602783f10a32105c46488cd12ce2514406883726a10bfe01180c2845b44a4190822d0cde0bfc8988867223e0bec88481c7009a1994378c073102a245443181f90de20994337911104de1b9c89642fba262191c0e7821904221a6418b873d0e860bea433c2ff226201d440a891510c6219c88481c7009a2396332930290cf4e348938075102a2454442880f12d222fc323886705ea4a141329111275a448c1f7803308024d84236912f0f3244cc1ec82a126ca08ec89686ab0dc501d6039800100e9219e407881512d2245445f88a30682448c888803326c20f6419fd363225d0bfe9c6912705fe44240268073101e20544b48915117e218c451833f223e1e769cd9122867f4e5c02681c7067e07ec161860d27310bfe33781cf05fe1de688f82190e670c7410842ffa71a449c17f8001009601d4875880f0a860cac4b488bf064d0bfe9c6912700e6203c40a8969122a22fc451911122460fbc019936122ee44bc161879927560d0a116c3212252) (q (ReplayFast.packedGroup 6 0x20544588915126e218c85d9341269a44c219fc005089e073c9388a2b05ea1aec87588b1102e20e49a940cba07e01cc10880050cfe087c002844f00ea00142278817116224dc06591310cae1a14343936d0c6e1cb419f912a8197144c18f9125000a113c40b88b1126e19f4065860122521a2235dc963126e001417a831d2262195c3bf4341a07e01cc1088513063e4494002844f0cfe447c112834121d6150c89887930a22442435d87f88f270014289831f224a447c1a090eb0a8644c432b844f05ea1e4a3fcc6570f271fe49d34341800a113c02583410a260c7c8928005089e073c93886a780ea0bd41e9c815122a228c9d3431f800a113c1f88659009e1a9c20b4211800a40fc039844f063e0f4c51487fb0f2643ac5159109042221744b3880d0f3a059c86a4a2b839e4e123c9c7fb000a113c5159109042210963c9885c8423001432d83f7042242ec2124a2b839e49c418e91310a36340a514c31f07ee001433f821f00ce4a1a3cec02f00e10f4e00280730aa219fc22e8073207e447c002867f044a0c7c1fb844f19da0f4c87580651452108c86a867d005e4424026879c87a70fdc002844f0a36012c89886790846019c1a0d1090cb64e0a18fc005207e01cc22785510cfe449422d8659009e28ac8919109043e071c67685190a2e43ac898831f07a643540178071102e20544588915126e218c0fc826f225a19cc1a05123809e001432c844f07a6435401780710d4e205c9be88b1226224dc89743d3809e001432c83f1089e0f4a5a2c519082d28ae81f800500e6154433f845b089e08946774a29a07e0014039844f145228ac0818b4501f203ec02e803f263542ee33e8675221244b43e1c1c726cd1e761fb800500e2205c40a88b1122a24dc4318933042244b433a8422842300140338061221244cc85d4073a07e00140398447224501ce81f912700e608443e1879d21a91fee0269389039e44223ced12726664e5c87580750f3a44c433c87fb1ed24d523cec817116224dc3ce47fb8cf21fec88481cf065649c29cbc02f009601c440b88b1126e4e5c3ce9130a72f00bc025807107ee19e43fd910900ce10923e1d1270f8605b488f479d8f3a33ba3fdc0050cb6205448a88631ed21fea9c4c04d009644248759385863649c2899c65b06511f0e108912700e640fc0b490eb0f8644cc7b493338ad233ba899c04b0ca619f49c191089ed3018494648198c72195438f86828423084489347fb865242ea108c21122491cce31b9324882b19ec3994211a07e013c002843b0cb20fc40398f690d4e105c20a85c72266203c40b8815101a25a4458891512ce1fec49b88631146084488481c703f20ca4137826721764e1488f816d02d643548759333005e03fc07d800f011a1194258807f11c225ac40c5385838e07e4137912d000a1e7c8988673269b44a43434211800a19641f884170a26084488f816b21d6148c898912f8cf60c741a0d12925461a0c31b912e8423073c002865907e24d34898934b264a24cc9b690eb0c6e44b48958063225e19dc1a082f504214d3633d80cba252032a899c005087601d2894c0050e2a1c9c396871f225644cc89688298d564c2a065c687000901ce002867f044a01cc0b590ea80e740fc02580050cfe087c039842701960fdc033867d224600cc0388817116224dc3ce91310a6a10923cec0050cae4d32065c073084e40fc02580050cfe089410f912507e21964353934b082e44c4289867b063a1e72039d03f000a19fc112821f01960bd4039804b000a0fc432c843b0d4e4d2c20b91310a2619ec3ced2a3225e18dc0b690d5005e4d22353c005087620a2210c7270d05032e025816d21aa00bc07f80cb224a0fdc033867d0846144c3ce40cb800a10ec1a78df480e74d748924005a07e44a4065866f07ee01cc21386a7000a1084039830d22624e24893844522454906035824b102a0a8c48a888490c319bc41bc427253d14fe032853e800b001488846a7a48243aa002c421038e013400291310cca07ec353885d12ce2034210804d00d5001603984272252032c3378421009a071c20e90eb270a018485d826d03ee21744308967128a203441b8004883b0fdc0328543084500160398421009a44a4065866f07ee109c0358005028a144c20e5389a252032c33783f7271201ca210d129019619bc1fb8073084e10848845389884e4ca29c2c0cb00e6109c9509128a6f70fdc210c0670841032e81f80730196449249dc9691275209e4b388269287257c4a15371849618f423d8778a65f21744b39303901a01aa974d2e3054545de01180eea157071c97449478dee219445889469ed71f9c59bc5d50bf52cce125847b013522fe1eb82a6914b25bc452836a8f3b05140358213906e251440940cb885e448a039d1290426032c5998061217640fc03290eb00ce44240238021222201cc89388cb00ea0c344078815226225a448a88bf10c60ca4300879c80e74444228866f00e6205448a886306521994994913096670194033903f008e018485d9109223e43ac18091111197071c136807525e207da464c3bf0fd20fa241ac4f100760462065d1290196084a194c1c727110c863ab878a8197449406591090cce40fc19483f1008e0c8402e816b02ae05540b390bb224e4354017806d102e22c4468890726fa050c20b9131225a) (ReplayFast.packedGroup 6 0x427c22091c8a80f09e499b5405a5e207e2a01c4452401500684f92e727fa47829ffc66f08a21a729fed2a123f6114423b939d24014fee03392a0a7f319f410752e78cbe013c016849d25cd4fde84f93f5886a47ea9f9c04925ca050a9f8c72f08661a0a01ac035048a4b529f7d32d24194fb69e79136a7d700ec16681daa7d3015c180831ea7cf18e48e453e589fe4f8e47a88aca7c319440f74931854624c434353df8166123a915c12f24554f760a6810ea7b7192c0f65371a54a4dc29ecc9350d0d4f5e28593d58b1a17da9e9c03d0c8a4f2c1668803918e200c0ed53d187ae070a9e7c64523914f3602d86670f854f2e278833ea79314642188416a65b19ac99653c78e5e47ea4b1c6710c96256c10781ef12c607b29e2c39107c60ddc13053c3a62e1eca9e0c83310ad4a1e09383990b72485224ac65b250d123e247858909292596333805b04de12744b2539d80764e729dfcba117464ef62a98b9ea7771b6c3a453b9851619dc949495f8516257a931d26324714ede07f81408eff01643bf47ff8cf61ffa9dac34d07c51abe1c0808384ae1abc04153b390de20829b1c055028609cc9b153b18e5e1c7488b4237846e18c29b8c92f0d01213696c93709057213441553ad84e62d9206bc77b1c05020e041823880a3014406b53ab877e0fa29d3c3bd07d144be339912ea74719ac323873d0d31035e0d280d6a74311d4967539f8bda13329cec4f107fd4e6e3238698a733131c5d25397878a0e029c4c5ad0f454e161b881a0a6fb18dc34053738cea4a329b8c92d247d4a1e899872f250d4db62f484cca6d30f2c9b3c5dd036148e601b9238a6cb1d5c03953578c820cfa9aad1130a36446a9a9c36d066d4d362c785faa69709b44b453498cda1a7299ec39324294cce1de81aaa65b1d0434b53299b3e04fc6b953258cda0c82990c60125b54bee2c785f6a5e723bc46046898bd21572343c6890c021a1a975c5d703594b1e731813f1be94afe24f8b9aa56b17740d9446988d2022a956cf670b314a5e23b92daa4c7498c91f5287a5d648fa942d23f0c7200ec4979273067d44ce0299132a4e3196c0fc523f8c721a0a91cc477259d25964b2911ea43b1d0434f5131813e00a2897d2570f152d1692a92d092df1fcc1f5496b8bae06c24b4c0d5267a07e24b3c055225a199c136896591a221940fc495f8cee083a4aac67d0845253e3378422819303243fe494580b64da249cc04b25e524ae0269336925310ec9a444218c6a108241cc1831071032e32f80ca924f073c94b4733886e1cca48fc0492265247638d9370922b013419448e580ae2392191c05b0645244e1f8934a9223016c9b248a1838a2282487d2bf090d243625c92c683bb07140ee41db838a076a0cac17b03290ffe1f783fe880b0fbc202490b867648e20d3c17d034d07de0e381f6882f0fc420b41f9838e07e23d9c7970f651ee63cb87b88f6b1e5c3da47b18f2e1ec2209c3f108251ede3cb87b69177110c5a2481f9176207a422c8bb1089229e48f88a68203247c080481d923e2072473c91f1239236e48f88e69163247c46d48879162221a427c8b1109d205e458881690032454400482d922a20b23fbc94f0fed23664a788d88eab25943aa488f92ca223a444c96b1111206e4b5881a8deb25ac37a48d592d62352454c96f115122564b78894909b251442648ef92be23ba425c95f1095208e4b48822856b259c15a400f92ce003a3aac9550ea91aa649c86a88cd324ac334461192521842484c9270c21160e4898582915b24342c148ab921e160a454c9090b05229e48885829113242c2c1436b915a0daa417c8a906d52086455836a9037229c1b542b591120ad2080c82f020101fe40d807e903f208403f481d903e01fa3fbc81d00fd003e3fb800e90032004007512d8cce016c895c49f25f116d60c085b4a25319d4998414380aa050a893c5612659449602d937285f710e417d42f387ee0bca891c1cf2641076631f81d8a23f016c97d511187764942884c1cd255943ae33892b4a1ab060490e410f830a043a11cc1d10471083e0e7820e841b073c106446b87f211aa0cdc181033506760c0819c83e307340f841ef839a07ba0f5c1cd03d507b60e681ec8417073c105442387ee108a160c1d30581138e1fd84e2835b060c0d641b3830606ca0d5c1830355107633c841c961f018c58750bb80ce4a1281fc37b06ee0cba676c08111470524014485d8886228a131c6030ded07ee32d81c710ba07ea12fc25f06e2098a49bc58306d624dc488479388861e4a5a2c03b0f2528a633a929e92c70f0491f496191060a9a421c84306d624de48f88ac90cb22c4432409983160262039c67300e51df6302877c91e7022407448cf8d5618c2451c03b2596498c3c9485da5d61a1241cc1cf264206aa40ac63926491fee2c9854e863b073c18e867b041910560e784148ff319e499447dd92d623ca3c9c3ef0c724d5a3bfc3f116891aee33d831d2545100e03392888683041c2cc4005800a444219fc3ef08050c7e0e381fa8423071c32d88ce8197071c0a182790fb901ce3dd878a800b40fc03982110682032c35d90eb000a113c289831f224a1fec19f91090a8644c403a80050cb6205c40a88b1122a24dc34286871266258489646bb800a144c18f9125067e44243fd844f00ea001432d844f102e)))) (q (q (ReplayFast.packedGroup 6 0x1040f782c305c20464279920a87a7190c169806b0507214c0ed4271808643aa0ebd1c90d52481c138909f219e0124000803303ae482c320828323360f4c89b806b101e49cc95281db05a643940b69201088a4d821e9c2190c964b7a141d09f00660004a0d880f254a1bec9c941d78d52481c13890cf2812085c89b93d9213e00cc86780492312000433b82710d52481c1e9806d101e49cc0eb92a52812085c89b864525b611b4a01919b006a42dc96a823b1022212c88082cd21ca0a0c01f801b018606240d283d703795026000864925bd500e324821925bd320610b81ee85071aa4903900f05061914a0e4283a13e00cc8678049000219dc13886a9240e0f4c03688111096203c952927325b611b435492070c9209c400092df042e44dc96a823b050620e607c80c087a7192421386968513427c01984e50a0e500c19f4283a3121aa490381d7220209c486780010cee062441c81a5037a0f5c14f919b043232020ebc6a9240e427c8679189000219dc024900f00c62c3c8cd83d312b64a4c10b826505120a0c89b803100d6203c4089273254a220c37d920b27b20b0c16690e502d2040c90083d70542075c12290b72392111419f84e526f60e043adc75b05810d0e1ec8342a72744dc3259392a7b3427c024803100d6203c95293cf03b54e4e10b92de87a71aa4903909f219e462402491c905ea427c587919b00660f4c035537b807e4e4a895c0010cee4dec84f51238086194417381ee8ea323f429246a98ea247843549188915f4f1c34346a9800219dc033883723f61cbc3544751a13e433c024843b2412196440692d9225509c684f90cf23121c5489182710ea250f22a0c54125191d46000867700ce20dc38a86a9a7b24822334c63b006913361dc922284e31c5484f81f300920004372900d2022481c3488741042e08648fd920d226e466c0e2803107b2506c407880d10220cd493992a525b2220c47786fb05520a9c905823d048609c48e483ef0882191419f81db25b6139416182c508e611bc3ba88af0ea21aa43088669093e104c26685bf09a6160a891c715219e46240009439240e1d048fd920d0002448c8cd8677287e083c1329413213e0124a04806f1022220ca20c3dd054d50fe891919b213e012403391e1093e4e7e84f843528264e7c0375123a13e01241ec912300ce478421a849f00ea4e7e40888ef273d448e84f80010cee403c1078265054e221419a941b005600c489154398e2a427c0008677009250fca1c9137006250cc8f0929f084e50daa1cd09f2872010485b91c9088e01d44079273247247eaa1cc0010cee083c1328715213e50e48f0929f084e50eaa1fc715213e019ca1ed1e1087650ee9ec8074a87310ec32c807510220cd4441893505461a0c11d863303d950de03793d9866a4f62a1ac883054550ce32c843b006250c631d938aa85f08e41c046b38d6608e2895d12b23f54dee213843b26f64782a16c7150d0d50ae31286150ee94dc631d86550e3e4dc401a5429805a01240375427842a28aa904c075213d14c601686550e3a4e2a297c5310a5e1662000c001240e427c9049425889a47ea9e0d3c103b5508e23692daa6eb0cd49ba542180de427a904d2090002481c84f918900ea0cd449a8932a83f1a0ca05c93528030cd403a538ba68e1a0a4b1c6452795000600091e127ee4724904800123c2197c84f8033260a12748fd460b867e4b6c2d184d30c0f120c46c88aa80a30f5c9c5400180a2482484f900f00c247ec30580010096013488091510a7e48042258075101e49cc95291c90c0e44dc4b18041008642dca0090e48c0f47ec84f853f2402112c0e7806107ee5044a0590b721ca0204303460b80a2018443092092312427c30590e5005e01ac406870f0f86454440792a524e601448fd8061201e4724a0090b72816507689b804112c5502e84f802f0cde19140ed93cb27d60b4c900919b2416114410c93428c1747ec84f94090df24624904805123f601841fb909f00de203c406881124e61c3c44188ef0f8645440e7940b216e020401f860b0052040c880540ba816010c89b94112391502e80791c92822448e89b8963842e258a305c137241246243e19151039e0144030866f07ee020401f860b2526083c01482bd04320cc489180eea7f70514289928c8f8719843e1460b807e4624904805123f61c8c8078265054608ec30593fb050e502a9fdc197007e020403083f7249a4c0e08d80288c1702048fd8061018611b426792a10bd211449004051a312482484f90cf04e6182c8cd93030e1e209c9fd9151161e4404a0e8050a607182c8cd9413213e01249815413a13e00ac018802f226e4394875c21b0c960b7c0f7460ba13e182c37cc03323911ba622591fa8c17427c8c4920904e60124a0d880f101a4a9438792d912824fec8a8867128264784a0f86f90dd2182c38a90eb226e1c4437d920aa8274fdc0a153fb8cc2245237dc2cf28251ba68c4920904e6427c024941b101a204444188bf0df21c3c374832927f6454237cd09f00924624a0d9209283e2044477842708a247ec900872326d9182e37c860b0df5507e904941d894647eaa0dc06b213d506603292a0a82f11b4a0ac64525b5501e330802d280d504e32181daa823191494b540f856e0cc2a06c66f05e54f069e08118a817454433081f8a813) (ReplayFast.packedGroup 6 0x12c42f183d5038122be903909f0876508419a89352312427c21d88ae8f271cbc343468980ba45dc0b2455b80624bbc3344317a13e0c5c8f0804f240e46249e39432862f075408b800d000219d4030928d0ab642dc0408225043e4ee41458689062e03bc2ed81ae8d134ee4145816301dd156e90380010cea00340308837213e00c40ea8117231219a4112821f10b24ee419a831b00de012c88044f78cb6013493884f7063d045e08b918889ef0ab41d682e584fe21e4410411783ae427c000800d019245440268117226e00c40378335126a204c48282e500c219d49468513028e47ec239920708a21a2490044738cb618ec397868285cb47841728001001a03248a8866703ae427c08b9137006201348069011260a01bc407880d24e64a9438792d925aa076c89281f9082e0e2415683ad0452171c1b591fb2392125c96d833f08e6134c45342e5822e4fb216dc00d010203bc0d181c083af00340008427028e4fdc8f0414780c228a208bc001213e045c0a3842714524fd48f0414783ae4394891920b213e000400680c922a201340a391e1022e28a416d92070c6e196ca05868485b7427c22891c9119a48020ebc117028e47840008675001a4a342898a29213e03248a8804d005e47240eb920708a247ec900807109e2204c482855b0bce48343a0864b0d31075e84f8001001a03248a8804d03ae15a490041d7805e1e749768792828f000400680c922a2427c0a390e5005e0b6c0eb82e124160b9484f802f009a219a0ebc1d7240e192c0f7804109ed232e433822a89ef42dc8e491fb091e11dc279c0fb168d13b602080fa85cb08ac8e442db800200340649151213e01340a390e5005e466c038880f24e6075c903864b0cd605dc8e4822b24164d0c34c856f0e8247ec8c4920d07d617b41eb8ce4845713e49ab414783ae481c3258001022e427c00680c922a2013402190eb03de07b40a382db05ca08ac40686f900e108ae0818001001a03248a88667213e0134807870f25b2449420b82f50a2605940d4838114724c220ebd3e7213e075c872802f1251075e84f9123241618dc1154117801a017403091e1213e045c903843b028e000406491510cce440402691fb09e60b7c872802f00e2203438781f901fe44941d6909f0876013416f90e5005e01c440692d9223e126c407883105c2482c161811909da075a279d09f001a01848f08117240e00440f7863304574724019892883af427c21d866707e201340e3800d018e0004372900d20220b0c16f82e121ca482c017863700e2203c406833510621ff438792d9126a04640fc911f27e213dc115849704fe21f42c141478002003406491510cce440484f804d2706466a08bc001001a03248a8806123c2199c02e9101213e0134335864b022e466c34e84272705045e008864b03da08ec006805d220207bc16180010cd603248a8806123c2199c84f804d201a4044a09827105c2439490580ff25be1a7438a8741084e47ec8c4920d00e24e7c407880d1022126c24b88310e1e220c08c8117224a07e415484f709da0e1c183830b04ce24da064c05f12bd00360a3800d213e433c02491c9006601bc406870f0192075c8a888cb226e010c87584f29197427c8e48033001a433c024806f101e49cc0a380c902da48049b093d902ce440419c92a50222075c8a8900d20224b540ed8389231208f4465830706164d16452888b05b10a2619a89350cb61a12108c65b2595051e8cd800d213e433c02491c9006601bc4068a990e1e075c8a88289220224441809383042247843299207034a05d40a384510a264cc2144d19b001a427c8678049239200cc03788111096203c93980c9020605a4900936124164f649a28289284a506c9e89188a87318943ba541b81920624a0d8134a84b17a48fd5345a7b2003484f90cf00924724019806f101e4a9406482c32689506e84f91c900660034867804900de203c93992db254a0324021803f226e42dc04b92d4a7b3003484f90cf00924724019806f101a1c3c0eb91510c024f629a2c1db05ce44da006c001213e472422392070cd610bc8f084272662144c22292010a7e44040eb9151219e0124a0d880d104e2a640d29345001a034c1369188a83b04e43fe541ba392427c01990cf2813012403542778c7600c432d8049101e2034952870f1142076c48f9271063e0ab41c4827504ee4ede452886904a51aa640b807489e7481c48f91888803187c20040c983ae454484f90cf0092439401784f3233601ac40780c924e644049db86010cce196c8f092070a7e1aa2a01c02f088a4f2a9dbd0cf213e01240eb915121ca00bca0140c9901a2a64387880f038e4fa418080ff0c1a07dc06493b6a80701ac406870f27b30ca48c446e987b24832279d0e509e6481c3749188a72714dc94646e983ae454484f802f219e01248998863066a509403744f3a13e00bc867804900d6075c8a8909f09e644dc01790cf0092203c406881124e61c3c441918904da0ca41e986010cce482c8f0864927261aa690086e90d514e4e000866b08a21a5c996871528824832354d09f005e1aa2279d189219e075c8a8909f0436192c017804900d6203c40692730e1e0ca4300860d0cce47849ff920109e603fc88080652542109c354d3cb239113ce418909f005e075c8a881c7219e01243fe8079216e)) (q (ReplayFast.packedGroup 6 0x13642a3519ba33647845c591fb815e49828f0ce65036e30ea8e4c0af0335466e3f8912b07d546262e985670bf145de23084b0a2a34bec2485137825e0bb2895c35719dd448e02f8028a23f1bb487651038db21ea2880c0b304c143b692f87b6a1d7175c91950e590f209f2494c7970ef60ab449450cf872a23923aac3c70ea942de91884aaa13f17342308a28a0634b343ba50118de61eda806c77b1d6d33b637980d122061a248684a298f6e48c425848a7914e25da4afc8f509f524a698b87b8924b1bcc488c40923c523961dd83e8919b1734204877b0aaa134c29248af8b5e4cf241bc77b0f6920762c685088fef0ab4452477f8712168c04b8767822a06523aac0e112d51c461ab83ea8df31fac1df92828dd3038414946a790fa23a21b5c8ff12ed0c5e32881ea861711ac2cc42db815e068212ac1fd0519090e2d7926a847b16bc0d041d780ca107a0ccc3b9069a0f9a02cc19903ae016c02c903083af0664822805720690666025804d009e43b201ac645006906369f5811790a601d2080c03f026a06040cc8598801b00040068117062e01dc0a391e1031a199c8a882192312040416d418d8e22075c0c686f90002003403b814723c21a9c18b8117018e427c806901104aa44048c4810305b608648a88071038a0fc4407880d254a1c3c96c92d5224a4be420b8243047a0c2c183813d10421ff423287f685b7003484f86a703ae1be4388818d2312040c85b808103aa0c5c08b80012336087402f828b00e203bc40881a3109647ec1b583d703821d042f6920c84ab4624080c001001a01dc0a391e10dd22034387810105b6439402e871103ae06340ea86f90d4e045c84f8103216e0204077816702a20952388d3cf03191ba60eb920885b71c443aa8001001a01dc0a391e1022e0c5c374919b04324544333918903ae06340e286f907e21a9c063909f201a404438a91fb00de4c14855880f101a204424b826704d61c3c44191250552091412182db01fe0c1c3fe87f710410b6e16d92010dd2466c0b5910085b7003418b81170dd2466c8c4818d0eaa427c00091fb0e2a075c35386f900de204444182a9048a42dc425880d25b208648a88077028e478433390ab04ca1d04906877f0bce440402e82da8eab000418b91890e221d041ee920c8e2300040068077028e478418b81d70df21a9c335909f00e2203438781010e1a185434b46e983ae06340ea86f90002003403b86a7062e19ac08b909f059a01c44078813254a4aac37d920b0eaa1c4418b80010e821ba48c4475586720cf417a82558bc608720c6c001001a01dc0a391e1213e4fd418b8117226e086c8cd909f0eaa4394000800d00ee051c8f0821722a2199c8c486f90d4e4034808942112562034408826504ce09ac38792d91096220c8928911223e105c17a82f72202144c34481a307ae06f40e0818b031a20844378255055213048fd47558002003403b814723c20c5c08b821722a2199c8c4821b2336192c37c86a7213e47242179421101a204438792d9109604048928911082e0bd488085130d12068c0b4920107ae07042f593ee8df31be484f419180ba48b2080c6a7001a0004132828b22a201fe33381f880ef462484f91c900660fbc18b81170d2a109c35380010cd60034063900d202220748f0807700be01748a89101038e199c0c8880f101a49cc952870f25b2244489281f9223e105c8cd813d060e0994133851f04361ff4386913708ca1a8c8fd8645124a504419f81db0ece1d5403f4077a39220748f0909f00660c5c08b8695084e1a9c0068001201a404403b91370c8a040c85b8081020244040c8880f101a49cc952870f25b24b6c19f92d503b6168c1c4823d23f611bc1b591510cce449488f841706160ab42e384d3126d0dae14585e301da03bc1e293768323109c353942082074bbc01a410180ee44dc8e4881d08aa191484f8033084e1a9c037880f254a076c0b490e5059a05ac8cd4077a39220748f0909f00660c5c08b8695084e1a9c000866b001a073410b821b284245448cd880d1022199c38792d910964fa40fc831f082e4404132826704d60bd4289870d0d12189c0d183d7037a01dc85b804119d901de18b8117042e454410d919b0e1e1a9c333831f05ee4fa488081c7039a427c01983ef201a40440c5819121ca0dac0218103005205a403b9201001e1454080481da13e00cc18b84270d4e0004335800d07ee01842289421251a48048fd880f101a144c93992a50e1e2a649b0920b103a44dc41b9101115e42dc23b93fd07fe4394272804305ce040c9308134915f0c5c08b821722a2073484f80330d4e003402080810052040c0ae90e501de4f2c132860103f120de18b81170436466c10b9151039a427c01983ef0d4e0034472830125664b6c0a290e508ee03f4021931b216d207684f80332402109c9b0920b062e045c34a8693001a0004322941103b64f2c19f90b70586439427280810eea00fc316875924ae00a42ec81030a911a9e00083170cd6003484f804700960134027910122a2478414590bb02b24a3218bc00d0002427c9038317226e2074025804d009e44048a891e1284e0a2c89590bb23361a9c8c4481d903a478490380010cea00340308837213e46249e3943a903f0414160481da13e1be445745e380be4ee21eac465103e2074474858306d6) (q (ReplayFast.packedGroup 6 0x4a9a9bac187030603ba521c0ef1e3d29061b9837f04c2165c2c58a431f423bfc9ba84911ec2093452084791f354dd677f8fa1030a061c0e680291f2e0fdc23d863d006e3e649ba92db118e3b6440b94c8a6eb10bc76c4a43a6ea0dcc1bf82610b2e06142c581871486091c1258efb039a00a42498f0307ee186478281ed298e3c1c395842915922a94a66c69508ad53160c3818301de099499b4a43a6ea0dcc1bf82610b2e162c24994c7148306140c38a41148600a29bac185030e4dd40148fc906e60dfc13081cd1ee63c3412285970b16124ca658a40a6eb0dcc1bf826126ea3c347c583f71fb2016c3338fc9006e061c0c18ee9085e01bc406870f06524e1e0fc93871e5d4dd62cb81850b16061c0e7802907ee186424994c51e1a3f247ec8037299a3dcc0f682171dd23ffc223804f0cb218e49ba806ea99b3f241228a43299711dc7f454c9809e01baa62c58b0b2e124ca62858b0b2e124c1238a43298f531c78184751e0d531630c83f7298a092c52194c788f611e47df54c59e063c1477d863d03da085c7658f0b0066111c02787270cb24e2aa61c2471df553067818ecb088e507a964c5b307364b22a5fc2e103d51b4e0fe834f04451b2636486d30c6152f6326850888cf1ac42cc4161a4c200fca40415d82ba058401444198dae16dc26c85630832142423392c4a977170c3cb817b0b422222a5cc4d90ac6142aa5bc2e7293152d61fc848aa967167ca1e54b18da21b1c31854af8eda1dc431854ad8786176c0b181aea957187c3098774a953117422a866f2519529e1e18151035552962ed81530359528e2568901900e240259ac5db02a606ba229c3c302be06aa20cc68b0832114a58fcb1f036e2cd2a50c3bd07961fd2a4fd1b3210e10bc8e7549d8852110482e549b84060cca959c6ad08d533b61d087a6955b33b46528aad256550ee2dd943aa90316eca40548f870a0a64a4754998ca207c2a4bc5bb247952560ff821ca9270d3c101821c88df15f423784fca9231d9427f42958972387a148c29506ee0a422dac1290b69517e1cc945ea91f08a4129548d811a03caa45c6d709152ab66768aad1c454f9626988a8a78f07f419953a5a59a138a8cdc7e7187b1c0c9d24aad994a33b49e38aad187940fe3e892dc987b52147354bd9878207f481f828e955b16bc55694791cc52ab66528b8b17b2466c5568e61025215ac61e4aad9a7e17441d4817d27ca1ddc3bd8df5155a2ac469f85af29164984a40809f0152046c0b480290666080c67753e58b5e0e849309481291602c40888e590aa2168c2698797291a1ed43e887a71cba1d9423093e4a91b25c444484611cb9522e72e926126ae02c473394831cb152260ab8174a90f192c0f85483853e1afca13c4bb284d30f60bb8bd999da32945ec93c7187316bc91e4c3792e61ed25eccced194a466c5ec4c05816249825ecd4850b5a388c0da833929062f64a40816d0bfa1f4473583a90672399c69f8385053e0f7c4599229263639725ecc1b517b2301461c8c3d07120a7c61b54858b5a17543f185fa986f0ea40da87d507be22cc914931b186d520e2d687ed0bfa05b461d948187424852a3fc0d128fb1bcc13f547b81620672a3cc5d30ace17daa39c3bf0fd65182a2bc5ad28ad33b66769472a8ef19ec1065473a8e633baa3ac7d107d551ce733947186ae5112a37c3bb249d2e1e2608b86a8db0e4c9da546b872a1fc40cc546982da17f2676cced1715519e1ca87a8a8cb0e543f883e8a8c7174c2b385490b0e17da424c5d1076e1dec4245461871e0d4c1f3520d853608a435f809704a5478637683b70ba21eda8aec3bf0fca0f9a8acc34d260144ae8ac879922b933b6652919b19da34fc73291e10b8a0e4c9368e590d7e131c9068e6b076e44ac3e9911f1b2544ae8959300a8bf049c0cd545d898e43b2963c64f03d933b665283950fe223946c983950fe223942d681990e2a513c2fe80ed0ace4b1c731878f1bea3974735877b19d9516e06886a784fe1a9c25854598776488aa1cc64d28721b8aa2bc7f10f5151563ae84e2a23f0a6c88f54538ebe207aa28c38f11c9212609f87b91092069aa27c7eb166d513632781eaa89716ac7b55449890615e42f7544787260f9aa22c7ef07d5510e328864f0f5549b6058926ca88308a414d8252a8770e843d4435f8742067a1aec385287622d41ef835f06ba094c16c888f10d950ee481888d287550fe08884fca87b118424154278faa509aa1dc25306c60b62a13c3ab0dd61734876542584124c7a365c6d50d9618c2a10c3ab0f694c6e2e6931aa76b0ee49da519ba33632921a5c34b07c5506e0ef82b905d14dde1cf9376a82716ac2fb53ed81564fb29fec5cf076e4c6a9fbc1df05d14fd63388696a7df1bb43db53ed814200a28a8c0b30dc245429f4c58f09214f9e101832ca7b316b43d353d1816603ea9e7c46108f94c0e2d79302a77317543f185f8a607435490a803f014a4c0a9bbc5ad26ed4e7e02f8292a337466c5c552df873a4b7a8cdd19b2772388c1ce939ea78f4e7c71153b9a3364acc9dc8e2289bb137408753b9a5be4e7e0da8c3aa6ef1fb488153578fda17f298dc6eb0f6d4b7e2d782daa56739940dc8e22a41b0efc906525f84b6193c0f7522d877e0e44906c7e507d1482e0ef92090f320972904c1df05d5481e1c888e4a403) (ReplayFast.packedGroup 6 0x2ada48ed2d70dc5231e50581b515210c9e0c28187064d214e3518922906b179c742482586fe0de40c381830cd619c414780ee845b13c467841d983b23e747cb8eff1db211147cd8477045a3cec354939c845b111401580431ec21aa4a0841d99f2e3bfc1bf837903b219ac338866f1f463dfc1478f991db2016c0c38183085e501c52141d99f2e00ac0038eff06fe0dcc0ec80431db2096c7b082131f463e6c22092e728223e64463853f102e3d44025806e8427191c2cb858b0e7a1aac0f5c48d0dc507667cb802b000e191c77f81811e76076439e86ab03d6109c2288f991f364b5c76c8045009e11dc371806f03ca07844078cd7178a49cc08a83fe83b33cec7cb802b000e191c77f8fa3008a3b647cd844125ce3e64228869d03b2085c7bf41eb8c8e1cf434b41d9809a14fc4a7822d1ea2144c7d380ff127e0c341098144801306141bc837d030605940b5832e800f00240038f968133214c035400780123bfc7d08a410c7a11ec0f5824d1ec2010c79d8ed90056001c2138447085e07647cf4007a5b623044638825102e01b4003809883d7162c2cb849300123bfc7d0847b166507669508f98801307640048ee880a3060c556400983b20dcc1bf826114823f24786802b16aa3dcc02180091ffe111c028883103d64022418d375051625547c541eb8e3e19549318fe880a307641b9837f04c229047e4802b1e1a2d547b9804300123ffc2238f2f2852203c93992391fd100267e48009084e10bc9508fd880133f245aa8f730c963d1c48e880f101a204493988310e1e220c115900b001207ac7ec88351f16085c338820f297e09940288fb4906b061c0c18667122a4e1a0f5c64b0cde07ac228822d0d3a003410b821b1f161e7c7da41eb9e8e3f247fc94cb273900263258009009e01340258fd91f163d6c10b853f03d63fe41618834923b247449f806f1ff23d6c027853f1fb12d5601a8859066a39dc7ff8b551fb2013c217806e9cef00d442c8335088e50a403793711e5e0134804937505163e2a5aac03510b2231443094111fd124fe025806a923b01d42258fe888f301e404d41d986e60dfc13081d91d96092e12585970b1612447718479123907665208b5503b23c2c0158f03088e3c1c9d086a98d52231a0ecc1d916aa24fc7828675148200ac2cb858b09223c1c395924100863c0ca638ef70c7a110496d88c111de133c94f928d08a252e478485e709e23c543a08e76a4832d54783872b148200aca618efb0c7e490442a885911060cd4151826526ea502477a493f96aa290449f84351e0d24fe015804f00de203c939802b127d4906a6192d51df5343e0278187030603bc1458efd198f199ca624b55a98e165c2c5849104962cce1b9837f04c224724aac04d0cb65312498c427089a051c7eb491d81f62d52362c18117b6162c2ca81151a8615b42854421830e060c14580ee83b3076413284211dd63b2c38d824b0546220449d891d1dbd10861bf837903b20a3c1498265148200ac36294c3084218fc96a885511060a8c38d872b1fd91b161bf837903b20a3c1498a4106e609842cb858b0926099401586c512621c6c59992411e0610bc4aa4b338e3601bc407881124e6220c663493184ca3c3c7e5824b08f6332c10b90010e4e111c49846c5800e1b1403a880f102249cc41188831a1e3c3c5998fca9a1f1c6c663c2a3049624fe781863d298e4b6a362c04f084e255449f86c51fb5255621386c51e0924fe38d824b0546220449d891d1f761b1633e82f2884300ac2cb85910b161654a618f750e36331c1518885066a01d40358427009e4e2a0ecca410842530c49f871b03b23b4c36292e31ebd1b1621081d91da60dcc1bf8261148224fc38d94c300561b1466392931a1e08647b189551022220c1eb82a892ab01d401585970b22162c2ca842700d6013c02592ad1e9a05644aa4d0f80561c6c7698cc7044a3dc418d8f4d009601ac32a86350e36165c2c8858b0b2a204419a8883126a343c3418f1b084e10ec9c5c2f32559331e329867d0ce23d9c7b8804f0c6a10ec9c546c5830e060c663827301de3c6a0ecc6c51482108449f94c30e36076442a893d1106343c48e8187030603bc79146c59482108449f94c30d89530602687c28d8b3bec31f871b0d4a00ac96a8855127a531c3624d0f84e60a8a49fcf750c7e3c3c0ec8859118a24fa4a1c0ef254d24fe787802b1f9611ec96d8eeb08823fb2210ca4106e60dfc13085970302162c021849308423f2c7878f4908f6092c0c58bda8a6319c410744218b16165c2498a4106e60dfc13086a50e3610842988f031d9618f44a18efd041e194c33894c11e1514c60c38183049614c423d8d0f127e03bca64493f9a1e16441bc820f0cf61f3c6a486f31a8114c61258edf127e3e04107867d0ce23eec7e3804f087618d42988fbe927f09bc66344218e36010c01581e3299e092c49f8edf08423e04971c26f0cc2013415192e303f1108610b8fc70caa5344a058420a9a311347df493f8496060423d863d123a343c5ed8d17127e09bc46292db080a045479c8ecf042e111c7a254cf8e361a947818ecb0c7a250c77e82171e161954a604943830e060c1378661009a07e442f89430dee03bc77a84a31e0d530ea6794c31e19533e122824b1ee55326a64827304da3e32a64c5970b22162c2ca8f1d04de))))) (q (q (q (ReplayFast.packedGroup 6 0x1d440792a5006a3bdc00241738d364a8422885970b1612340c3818507ee07ac0e780290056001c3ca8fab00ea203c9528ccf042e010c28881732511333e7b286fb0f323f323cac00b06fe0dcc23b87951ff61c8c67a821704b63dbc1228d448f2b11dc015800b1d0e1c8c03a880f24e650449ce8f7500863d2234dc5970b161234003800b1d963b8c7758edf0e4611dc7438edd06e60de43a18ef3045b0f941ec8e2c82e705640b941eba59621843ca8ee31d964b2c33780070c8e0fdc2cb81850b1616540c38ccf0d561cf40f581cd0052123476f80430d361b8c23b8ecf08a20784772850b045907ae00392cb199e1cf435586470b2e0dfc1b9858b04b607aa667c7951daa3b8c965800b06fe0de41478eeb04de1c8c7718ecb0b2e162c2468edf08ee333c6c686951b2d1e5600592cb000e191c1fb859706fe06141b9858b030e1e5477e804d275e123469a806f101a1c3c3e193871e1d4ebe3ca8f0708823c0a3cad2cb10c21e529d0cf8508823e02997c04d265e1f0a9c5cfed08823f2a34dc0070c8e0dfc0c28373030e1aac39e86e30d36096c0f081cd00511e5600592cb000e191c1fb859706fe06141b9858b030e12343ca93878d561cf4371825b039a4dc601481e127451e5601683f7030a061c9b281cd0052010c3ca804d00de203c40692730e1e1f0c7f68fcb1e9211dc9ce938d1ff51e569b28187030a0fdc0e68029008619bc7c28f811e7211dc03a880f24e64e743ca8f86a6cb00b49b28f851f023d7c934c03524d250429b2c02d009a01bc407880d254a1c3c3e18f75006a3f2a965c21100163c2c7738fe71f123f1c026802d08ee1104037880f101a49cc38792db0c0224540fc92cb1e594d8e77e8f8d1f061df478e5347851e4dd269ac02d00663c0a5bfc67125c92d9e69a8bd7036e32125adc3d707ba3ee25a8cb5116b62d4c14d8b7e96b70a6414e8b5a96a32d445b3829f16c14c6632f9304a6172044441880f254a091401a82a31f961c847e952e584321a62811c031005a3bea80fc043296d407638789151e590bee02792e505f53fc60f086989def085c34c421184222d565aa8ee3087e3b7a5aac44729a101ae407806a966703bc07847339ff620647e146bb8e1e247a334c46d275d084600587330422001c3348f091e0e1cbc5998ef71df618ec03a8335126a1a0c32986570d762d52334c67f030619a4396c457155919a62cb858b030e0614334848d000e193c0e68733005a002c80e83f70052408c35586e30476078403a880f102249cc441901f26161cbc3968fbf1fea08ac3cc8ff0a617002c5a682a301ea4b2e1329374a047165c2c5848d00161ccc80e82110cfe4b2c39790231f86117423b8e56a047002c10887330cd24b2c3978187030a07341fb80290b2e162c246901d000e408c7e5940b0caa1a0c31b8fcd261603ec5a6530b8c9e078c0f086e30c4a18743ba856d0aca108a965cfe51fda3efc38f90228cd3002c3998669000a1ccc03a880f24e648e47b25241811e003a80ed01d0e65408ea058819247e194c32b86bb202d407e0c28187039a00a40218f4324723cfa80ec075066a24d4a164ef796660fdc0c28187039a193c0148f030056010c77b8075101e0cd493989350456206491f8f111e1e195c32d86ab1e263bf43ab92f496673c1432c804f1e0600cc9a3923e956f3bec7828957809e50ca499c0fb01cd1df603c84a926c51cce76f82111dca3b2c0058ee30e5e18e491c9273125e1a0432986570cb23bc477086bb8a6a4a32343c5350d7508461088edf0016001ca05868712661c543968fcb1fa61aac03a880d25b2255c3998fbb0cea4a3441487090a263f443d686570efa2ada399c65905f61ccc5998fd11f9a144c9b24e778e5e3c1a334c1170cd12d567898f7b0ab64dc40268049202e3e442108f348423002c10880069667013c20b42118c7206140c082110d0a2174497893524e64a9419a80751d963b3c01b8035067e4d8476984e51dda010c17381348423194c32a86570422203c4978b3300ea1a1c3558ef10e2a1cb49858ef28423196c32c8185030e49cc95288bb04221a1c49a833500ea3b2c7708ed51d9e00d40e78ed300860fdc0144b3380ea3baa108c65b0cae1954329867f0e2a1cb41088b331dd63bc44148ef296674e445999013203a20a480f4b3396661e648114b338c9a1d5c3cc90191f26290635592f4919f3f8c3cc8fde842315440ecc32b1561002e0038eff03b23e7c0058ed9005a113c03a880f066a49cc49a821107ee3e5c7cc8659259508467cb863926c208449658ab71f4a3dfc32986551f4e19343ab81cf119e3e8a195c3f708b1002e0ec8f9f00163e5c21f8f9a801707647cf8a4100563e7477f8ed900160cac0374acf8c723e5a55bc6570d090cae40792731f2e48e47cd400b830a060c027804d00963e647bf8f510a6e05941958f971f363e9c23b800a948706140c3862b263129060ec8f9f000e0dfc0c28373030e290401481cd039e186c314825b1efe196c7cd8eff0b2e162c7cb848d087e498c38a86e294833e6c77f85970b1629047cb4955836e133a0ecceff0b2e06142c5818703b225540148f971f362906246847701f6265a4aac37306fe073412d8629039e001c3238eff0b2e16441bc858b1f363e5c24684770dc61d0c39e8fa3051e1f345288acf0de6) (ReplayFast.packedGroup 6 0x84403d807d000e027425b814108ee3c140a2811282833eec027849d093e3f2c79186ab0e7a19ac386828b198e3e02089c1931e090276047807b013a3c1421a800b000e084403e83730b164c14329865f0cce198c7878efd1e261aac39e8d0f039e20a407a899b07d90276047803708da002c108807b00fa001c23b8fbb086a0504005821100f601f401b8477013a023c7dd8435000e07ac39e811283d70dcc1bf825b039a001c005821100f601f43238185030e2e6456e80f5005220947f8409d88da001c005837f030a0dcc0c387150e461cc42638fcb1fa61aac33587c50e12096c3f181cd27462b6494e408f806e3b2c23b8ede806f001c005821100f601f42cb858b011e3b2c0f58ed3091a3b7c04e80368493085c064409d8f8a19ac39e81cd0c8e06140c3809d04922b249b842498d561c241be85950e621304779879910521f8c3b18ac50c6102763e28187030a073455d9370806f3b842148037030e060c7758723093a197c3be809d1d9a23b447580ef24e62504132826325b507ae1b9837f03aa096c0478ecb00160914003821100f601f410981ea845b0d5410e41eb9dc23bac24e92d71a8105ce3238172811f01ec047843508823eea0b9c73d25a1023e03d808f02e63c120c9c49d1e1d05ce027800b1a6a3c0c037880f102249cc47792db013a18047879305028b127c6878ef4811f002c108807b00fa001c2cb837f06e6162c016808f03aa1e5412d848d1f7605063e28112811f002c108807b00fa001c2cb837f06e616442c58595011e096c95692e70281023e047802d0016001c108807b00fa165c2c5848d02e6064c10b8f83009a01bc407880d10461c3c23c87c30289064e0c38185039a06046658ce9178a28bc22a8029008607947a08cd7022a15b46784173809e165c2c5848d011e00b4005821100f601f4003806f25ce203c4088823110611e40b98145842e07340c28187028a1f140f08acd005105ce2cb858b091a001c005821100f601f4323818703062d1c07a882501de09949c082a2828b165c1bf859106f2162c2ca818703060a3c4a14113a5ce3f2a04ec723093a132a047c075101a1c3c407800b048a08ec0168007042201ec03e8113013a4b9c047814184263dd2047d2e707e249cc11d802d0b2e06042c8858b0b2a12343e28fcb25b618043048641260a404c24f901f254e3d24a628f8d042e023a04ed273048a08ec2cb81810b163d9c2468fbb0f8a0fbc96d8fdb0c1219043e18fdf1f06407c10b8f41011f2f14047809c8227002c108807b00fa165c2c5804f009a3e0c7b38217091a13ca04dcf751f6e09c47a4407d8b2e06140c0858b030e3c2c7738fe71fae00b421a83f1009e01f404d82451ee2073424684571f8e30d45518aa5011e00a40218f451296027693987fd02260ffa04dcf0b1dce3f9c7eb807d009e10d40168597030a06042c5818701363dc40e6848d08ae3f1c61a8d3d154a00a402181e51e8a373408a806d25da0ffa04dc07d009e10d4016818703064b9c03781032002203c300882308f23cb4a6280ef05163e2203ec4771f8d01ee005821102e63f9c11690010e463b9c7638f0b030e06141fb81eb039e00a4015867d02f23f1c22084770f2a3dc40218f4500f6092411f809b1eb2012c03e806d05ea203c408851124e623bc10a83ff09963ecc27a84eb0942126417e82f9126d026e0c3818507ee073c014802b1e163f9c3ca8f7100863d1423b84410cfa01d44079273273a4e4c7fb407d809603fc036880d15324fea03dc00b042207ac0b98f0b1dce3f9c11690010e463f1c2208477030e06141fb81cf005200ac3ca8f7100fa010c7a285970b16123476381791a7a11743628d1703c64fe4288928904ca0bd429b807b1eb101f60c3818507ee073c014823b03c24fe41329401110a0a8a03dc04b01fe01b4407880d102249cc4118a9911064b6c1ff809b013a05140a082a50c0a182427a84eb022a01f403d81930b960ea415a8936845b002c10881731dce3f9c7858187030a0fdc0f581cf005200ac00385970302162c2468fc708ee1e547b880431e8a08b406480f503162c8a116c6ab0c9e0dcc1bc821503c21b8c7d9873f045a401a3cac44124d105ce0f5800706fe0dcc32381730d561cf49d1821704b62472390c219274505ce003864703d616442ca8173043228ac9ff84150a9252a44a7417390c205ca34dc69b1f8611047f2469b888a112c7df4173830e06141fb81eb039e00a4005800706e616441bc858b2542114434d81730e2a1d0c34a83e50bea4fe413287211e0e3c047848f1507b2179c67247218b2e162c24687210f2a3f0c7f28ffd08ee0f64670479580ea203c408930b24e6220c15383d91fea3f4c7be847700864e747a547218b1616442fa8faf1f563ee47d88477106905ce005869b254211442cb858b091a07ac1b9859106f205cc1f285f50f2a1c847d78fb71f563ee47d884770e46179c741472180ea0604408888319ea3fb47fa872107b2333a67accf50e461cc480c4cf59022220c40792a50302333c1ec8fd308ee00d467a82171ef9333e6178e2b012e0aa23cac58b0b2217d47838f0f1e023c2478a872307b2179c72441738d364a842288187030a0fdc0f581cf005200ac00381731e063c2403a880f24e64d843cc8f1082e71a6c003864703d619f400581731f7e)) (q (ReplayFast.packedGroup 6 0x3ed458782191eb6032420a8913000108460038f0d06fe00341b9825d1dd210d47b980310b2e06042c5818700b6199ca6280110317122c06140778b2e06042c5848b018100de0c0858b030e0064a5a80c2801b001c7868185030e0734020800d1f160ad403b80291f920fdc7ec805b0cce00dc7748033298900de0038f0d030e01040c280771f42073401483f71fb200347c5837f06f23cbc146803680ef01dc02382b5001a060c7d082111eb6062c77482fd155a086c22b421180ee3f6415a800d1f1601744b38f2e8317001c78680411f9201dc02382b5001a060c09b8ee905fa2ab422b864b049207ba03bc047056a00347c580071e1a01042cb81810b16061c03080651dd23cbc7ad8fc9091600cc061823b1f4209b424a806f1ffe2034408864b0cde1c3c44181f705460c0438a8fb504361a62006cee900ee0034023805f00ce018c7978ee91fb23d6c24f818b04210926019827105c23d1c465900a84233f6424f8183034a31f20c5c2171ffe1964983400d800e3c3402081cd030a061c01483f71fb20034797849f1552062c10b84568317061c0c281cd000e3c34020802907ee060c7ec8f2f093e28140c089cd0c320c9c0f7895b036a1334546400d800e3c340c38041030206140e6802907ee3f6430c832703062ab422b82491902085c804895b093a27342668210800f02340068f2f056a0c7c0c58ee9001a3cbc04685431ffe001c016804d00de203496c870f101e07cc0e385970b16023424881810306018402e8fd91eb60bf41f88667224a105c10d813f027a31ec5d580910ff9150e774802d009a01bc407927324723f2218fcf8b00be002a0c5cf7303163f2215ac0771dd1062e774802d0f2a3e82006cee9018e165c2c5808d09220dfc1b98181001a002c13080f500ce1b147ec40d5961e19c42c8859500ce105494f928d08a21522006c00d00ef11047e4400d80f201247c5800d1eb600b4a14880d027209b47d0400d9f1600b402480772852203c406927301aa1c3c18f82f50019035630092971f9101de21a844d08963f647ff853f1ff1003640888ef101a4b6403b8049018e02340c281810b22162c0c1912d1fb201940b285370a863fe4006879f1f6a059c07985f71e8e0ad49b6818b06ae2f1a03bc07700f201243069009018e02342c8858b0306127c0688fd900ca19d494685371ff203cc2fb85e9167901de03c80490c1a402441680d5093e3f6403292b70cea4a7c03b84270cca5014a14482d809220b499d8863102207e4a1486670cca109c7ec841d201d183613c8661094625a209cc1c7104e1c3c0fc81f701a6183409c800e951315bc2b3933094b3113432d9430945f09b45b146c5893e1b12515c06126e924c621a893094030044077494ba5e64b6a4a1c05f01dd24de0c0818319ca2f2c0da8c7e92672e8c48ecba90fae2e02476cf9b1fda1f0c7c248eb9f3612747cc40eb830603ec07548859f3e10ec7cc48359f460f7480c48298c12128c24f8fda904b280454481b915ad208e03393f88efb128c78746c5964a2d5c04b8b8c8c13165c2c8858b0b2a3ca4953849d1e4d18167cd85ed1f510ad60c18181056a181458b81b9164d18160dd81b516790ad60c18181056912660c18b2f0b2e0dfc2c883790b1616541498b491682034478f8f29254e532424e80671e4d0ffe55b8f0a85fb3e2c7ad8fd91f6a3fa433384352705092e76c837306fe0bf41308ecb04963ba217eced907fe0bf477587231dc50bf635584990cd60ffc38a864700160bf4766805d1da2017c76a80611dc2007c01083730b161a5c21383231de213d641483ec8943008400f86ab0c6200441b9858b06fa16540f894af0f4e20a43b143ff8932002c17e8ecd00c23b8402f8ed50cce01747688ecb1db2011c008837906fa13d412283ff1da6086c76e832d0602128476a8ed906fe0de4775828f04de42ac6bc83d90e863bca27ac00b05fa3b3402f8ed51db2011c2798eeb094312640b98427094113ce13792e90f851286771849900160bf4766805d1da2017c76a80611dc23b2c76c85970b160c8c4b28ef11dd619b439e86ab1dbe123423b8b9101be1c3224cc00b05fa3b340308ee100be3b543338ecb1db23b9c771872f0866498c76f4479836a2caa17ec00b05fa3b840328ed11db2019c76a826d06f2031c1bf828d08f10ffe11d83fe85fb002c17e80631da2031c0c18ee301ea127c0d28b3a88f3031c0c180f1034a2cc217ec2fd1da90ffe12292c71da50bf60058ed90cce3b2c03c80472696127c77142f98e3e2aaa15acb1f16f9098e219843f1f75084ea1a8854842328140da8a8c83d706dc54941938e861a620a2c5970b22162c2ca8f05048a4ab20a0cf2d04da3e22047c49f1e3501f62148fc680f70dfc1bc9346806f127c1368a588017002c1bf8379030e060c03d80371faa023c7f6807d051e3e14077826f01ea3ca42548b6480fb00dc771807b1faa013c69a800b1e0e01f40028141085e3efa0a0c1030c8a3efa03ec00b042201ec03e8671011e0dfc1bc8217041e24cc1494113961e10547ab89131fe5023e04780070d56002c108807b00fa1cf4335870d006e3b8c7ea804f1a6a0dfc1bc8113051a331c7c24113800e002c108807b00fa02761bf83730426096c10b93a2811f01ec005821100fa001c2138172806f023c69a80370016) (q (ReplayFast.packedGroup 6 0x3cfc32781ed04b207c416f8222827711b409d8fbe8c6f11b47cd92cf1f2d156e11d80c2884b3e64475930507ff00cc7cb42fb809a004401594c4811f060c396400f801e023c075413991d64c12075c00b06fe0de402f828f01d5023e04780010d56002c007805d00be04e417d83ff084a3f5c7c48f5906460ad480244258272003c17d84250272003c04782fb07fe0004355800b00ba017c15a855b1f063d549a08fe08ab7002c007805d00be011c2ad8637005a01bc40692d908b61cbc7c28f5706463fca22dcf5112263e9a1ffc00b00ba017c023826501be0ffc7eb8f83084a49c21ffc00b008e0fc41ff8f0b1f1200b4333933687ff002c023818107fe10949388f7f1dfa3d3c397802d169a26845948b8900de088c22d880d102205b44418f39054603fc92043ff9e0e3e14016933524e10bee4988fe708763f52047c0010d56002c007805d00be04e402387150d460ffc04782fb04ca037c4b4800b008e04e4007805f00ba1c5404786c91e163bf42ad865924e21d5c3878f11125a4df2364c7150016003c02f8139008e165c0c0858b005a01bc40688110e1e220c2468457170a2c8404b82a31f3e49c47bf43ff8e2a002c007805f0272007c010800103021b24318864f0daa115c4ae821f07fe2f0c664809719d11a8e38a86730c6e3f5c7828f831eaa3f547f0802d089a4cd49a046378ab600b431b882d1f123d6419190048c6f10eca1b455b9e163be477e8f1308760c8a17dc0eb001d023e7eb8f051faa00b42269436801f04e40078fd7011e3c9a103c145006a0fb20a2c59106f20df42ca87630f321f2a047cf05127e50a419a89351f321e4c7ea400f801e04e40058047011e10ec32c8145040e00b40379305101a0cd496c89350ab6182402380631e32244c79a8f1f0cb2000432780210d560bec97a863727e1156e24f82fb902a3efa103c65908763bd403a880d25b24be424f8f06828b10ec0a2802d1dfe3bd477e89671e0d05161bc837f051a002c034843b008e00042cb85910b161654037880d066a1c3c49a81451e3e3c743e192a70d56081c79a942d0569081e037880d0e1e0bec3cf8f2b02d63c820a2c43b0cb2002c023806f101a1c3c982849f1f36196421d9305093e44cc7c2413b8c724b6a047cf2d01ea4afc7f340358d561eec39f870a801f04e4005804706fe0de40c192f720462574037880f101a4a9496c808f07e200d4132828d0412018c0ff800f1f3e3dc47858f2d1eb20714081824500f21ff43008c730276105a007c3f10016011c811806f101a209c96c8659082e051478d8efb1e9a01e4069813b027e288c00741458016011c037880d25b2196420b83f1104e203c0e281451e3e3bfc7a880790ffa04ec069414592ae156c73b408f9fae3e640a288a11ecd00d600586a3043e081c023902302722574037880d25b200d432c9305011e24e44ab88850ab61c7c787408f80021aac386871512ae023c00240358016011c811813912ba01bc40792a51f3e3dc478580351f8d25764ae8969887620b24aecfd7127f11347ea49399e36050c7ba4885910a3e6478f8f9f1f46195435dc4a9260904e6005806700c204e410f86a2842319843e181f904f23c7a0a0cf891f1a20647c041398016019c1bc806106fe0a34032804701ea24e410881391e5a11347944139828211347ab8f071f0a00b403c826d027105067858f591f1205040168079027304e4406893e842301840328067008e1aec7858f591e5a3e240a082108d77011c033806500c2062c4ae94c916ca1aec78e8f311dea00b499746bb80ea128c40686bb1f19062e7948f571e0e3e1403a802d00f209b40c5495d803e0004355864f004219d4318806100ca019c023872f12ba3c7478c8ef50cb600b4037880d066a1c3c49a93410d063cd431bc6370eae3cca4aec06700ea203c40692730e1e44cc77e92391f0124e600580611e3e3e7c77f8f9b089a50a4407927324723e5a351c0f5169d19769b18f7e83db01040f645238c8e064a28dc37f06f20c749cf841481ab0de42c893a30f9a3ea47d18b0f1ea2071433881cf0c8e0df42ca8fa701aa146c32e87af1f32153c7d2876307e2148c3a9864312ba2bf435186308a373e9c5878f510ce2191c2c8859525ca4d0c39e8fa30f5e25a42288f9d0a92146c49c49699f463e9c7a885910b2a3e642a788eb0a463a5a49cc7af1d75232e2b4928c90634a5476a482d885e3f1a03ec07d1fcd07b6327825903d91b160f586c48f2b28140da89cc83d707ac0da81b913a907ae0f589c08d8b06040c1854393ee26c40dd8a0e89234ca4645407d80fa3f5a18fc3730b161b8c32687a685fb06140c386270c5200a215ac6730e1900060008fe88493190c16993c0842300b4a148079031704e440640c98cca24e203bc26d0602502497881f6801b06140c381cf00ce00a2003c03f0185000600080f91f920004797800d1ee6001c786807704763ba42208049006f191401e92ef25a900067d0800d000e3c342cb837f06e606042c5818704ba062c0008061001a3dcc0038f0d1dd200c40c1803f1f923d1c2208645155a01d4407833524e624d4a018ff908a23ffc4188819201100060068f73000e3c341bf837304ba3ba40188037030a061c0c18fd9086a2ab4108804f00de3e2c40681cf00be4b64014803f1f92115c7a38645031a) (ReplayFast.packedGroup 6 0x4b6497c86010cbe4b547ba40e7811e045c07381138306115455640e78002003c04782df05f6045c008800b008200fc0c3818301ce03bc05580ad04ca18143a18aad0e2a00ac34a8637009e044c0378b5b12c22042089c04f002200ac03a880d10224b6444182a7106a044c24e93188c6f162c2c885fb1faa3f8c2f68d068c0b19c400086470dc6189434b869903fa08641b9837d05d24c04302859106f218dc3e785690f2118de2b787f48c0b0dcc2c587a70ada1dd217dc00f05be19c400c80010c8e1aac39e82fb25e90b7e16f808f002e0064000800f0c8e0d1c0088f811f0610bc0158f8d00f6197c35d8f1c85bf023c00b80190002003c323811705be0d1e355873d0cd60d0e31882fb8d56005c00c814586e6162c38484f502890b7e0f9802b002201ec1038f271e5225947984207809a07cc037880d0e1e4b643e188ed225a3f6a08bc117085e11047ea41179f7610d47df408f8022002c007808f271a01343378041007e00ac00b801100320004323869b022e081c79b806f006e203c406823b24e61c3ca0a87c308da1f147a442078d360134020802b00021e74407880d24e61c3c3e1820728064b6c7b78ffb08da00dc11d87c4840f010400086010c8a07e47ba8265040d09de32383730b220de41be87570f321f343ba94b10f1a0ba41a38698840f005c00c864706e6162c355873d0c62081c38541178d3601340008f3f1eca1e7499783d3101a3f2c7e6870f0d5618c43ab8fd10cca2454a628f22811f003c008800b0082023c08b827700560bec27b860500ea203c4099273254a4aac16f8fab12c63d8a16fc011001600fc02082df0b2a162c285802b00020d0c7b284f104563ddc3cc83730b220de42c583e50bea3df41ec85e71c750d0e00082cd0a361bec7e6879906863f4a302cfc31ede3ec42a4c6450319146e32293ea89ef165400880010b2213da17dc00f0022002c047811700a2000401f82770cde16442ca82fb1e7a13de10c8b0f0e42146c2a4928885f700440058041007e3cdc79f86451e8600ac007800100ea203c4089273254a220ca0a92d508da08ec3e28011001600fc7a4872306fe0de417d82931e2e083c13984a30d2a368a17dc187030603bc13288be85bf3efc7a180051f5e4f4c7f2427780224e3208bc08f001e00440058041007e00ac0c18f811e723d7c3228075101e49cc9e58f8708a22ab2047c01110c2003e0078b55001e3f1c2208fe6801f045c7cf8fc70066023c7c484f71fae003c333804d00de0bec80e880c801f045c0478f89009a003c7e38033000209dc0378f71101e193c0f6825903e249cc11182df05c23d14115900289ef045c0478f89009a003c7cf8fc7006600040c0818709ee004403082771e5a01bc7b8880f101a0964939870f01860ca4236932089ef0fdc08b800f030a061c27b8f71039a010401444f7801e023c08b8f891f3e01347e3803300de203438787c3200219d440792a524e606040ea864504ee087c19f81db007e3d149e581151fee232c5e1408f822e003c7e3808f07ee003401f80411e8a3dc4322818d09ee3ecc0258f5902d601d47fb880f24e6500a27bc117001e3f1c04783f7001a01047b88645007e3d140198001030201bc01b880f047649cc95292db067e08ac0ed846d09ca400c16180c10c9a1dd431287990dc6019c3a68473884203e213bcfc7028319140198181030e04ee0378037101e08ec93994230185045e08b813b00663efa09dc1171f7e045c047813b04ee011c0308f9b02823e1213bc13b022e3e140268f9b0cb653140a0cf29266a247a09dc08f07ee003400780412816019c08b818100ea203c93992a5027605042108005114208ec41c41419fda20647cd4117811e003c3518117002200fc020814104ee1cbc239842109ee18e4a058819247e3dd47a48657031a405c7db86a9103208ac45d90130d0e1cca27bcf650c763f2c32a941e88e71cbc020803f07ee000427b8f651e7e3c8c31d804900de203c19a92a5126a076c34182d30cae19547e68fd108e63f2a27bc72f008200fc1fb800103021aa4967846d01f2030411d8075101e0cd495289351142206491f8f370cae08ac7ba8f7b1eee11ce35587570c9a4bd213bc117159e003c0208f611f2e1a8c01f8f3b000206042c8858b00ea203c93992a5067e08ac0ed8fa5022a1e6430285fb18d1050603a800f022e010401f80170d46023c0468335126a18dc0a0804d04ed050619a8935101e49cc1fb80011efe3e040a08f390e5e1aac33a822b247e3e3c32b864d1f221d5c31842778c76203c95281db11420e2419a8935101a1c3c0bc847314b249c4761871d045209dc27b46379eca3d847af86390e5e196c34141178d46023c1fb8185030e003408b846d0d921b54037880f101a49cc3878637259e3d947c081cd123e00a40308f228dab06140c38047009a00a40e68f5e8d931a8c08b846d011e0fdc00681d5043e1b54364806e8dab11b4407833524e624d431b92cf08e63e02364c1850302061c0c18047009a00a47bf8f81136627ac39792cf118223bc4aa4117811e1a8c0078181030e030c11d86c9022e2282364c001030e0604061825907ee00347b08f5f0e5e013432d806f101a0cd43878935123e49c491f86c88d47023c1fb800f000200ac0198031005e003435146c99e46099451546a39eca)))) (q (q (ReplayFast.packedGroup 6 0x274c505821d036a0d5c548402d87ee023c006802d009a012478e402d86f20fdc047800d06fe0a340048187030a026c01481cd05fa002c00780010cde4dfc01640718302061c7af807101aa00da04dc00b001e00041fb808f001a00241bf818106f2061c023806500c20a3403c94c9005a07b412c821b018611b404e803300de203c40692730e1e250496d88ed013618043cc81f91f263c747c686030e62128c37b409d9ea63e047e58fab0cc24e0a04dc03325b6180432081f91f1d01e633787da805b01dc0168fbf11da00cc99a40778302061c7ba8fcb006200dc037823b101e030c9399416805b06040c38723005a08ec061846d00e21f0c42f886311de0cd4265806f094600cc79140719ebe3e040188867282900b62798f5f006e3e02005c04f0012023c000800f06fe0de4005802100e24b5c016800d00c201dc14680f525ee1f14a64936516ca1df477a402d811e0024027800b00e2011c00f80210002003c3238f05005a01bc406870f00f2017c7c187c3013a3f6a03cc37f06f23c9c07a809b1fb620a414993ac80ef023c004804f001601c496b80470042003c1bf8379001a0194030828d01ea34d4037880f027201e477e8ef91dea01dc780407986fa0de4196818301ce3e047a78f1d07de11dc03c8993167250745b940e78206039c7a980eb1e3104e6005800104364e8c24c41039f563c84075c477145d039e1bc837d06720c0403b832d1e4611dc5b94071808e00847ea800d00ca01840c5404f80e234d4038803100663d94000800f00e200bc019804f080e060c0f6813b04363cfc7c08fab0cce4e0c7a98aad02d21152038c0eb00e2013c2038009011e003c00080e70276040c037880d25b224e409c86091052050c7f64139809e01bc40792730302061c98286050cbe08ec061846d282a3f2a081c0010276073c046804f030a061c0c1805f148600a4077806f101a4b6409e8139260a104c32f8513020504f6027806f101a4b64407927302f23fb47628fbf000a197ca0a8645260a105c23084a70c1504ee10b81ec8273013c037880d25b2061c0c281cf0052290c2038183093a2ab422a8569020700040c283730306040c80b89131eba2c3c0b28fb7260207f41eb8a26820719c4323859106f21e443c581fd03261f32073c08d009e0fc40bc80e70206031c03d805d00de4c14407880d10221c3c96c884b11da105c24e849b1d923e347ae81c700fe449428f826b04ce0c1c09e813f07aa1ff2081c0e7080e4c143048829040e3e12075c00f0cd6000439e86ab00e2013c037880f101a204493992a50e1e220c09d870d04ca01fc0758001011e01c407c813881d70994000808f0012003c145948501d608ec12c82a11ebe0f7496a8f930c861e647c740eb8c8e1aac33580eb020606140c08379030e030c2368f81282a3d7c9d181cd03e200a41a886c482774a6400041398302061c05e86e10175040e01092fc81d719ac39e86ab0c5618b40a240718002003c323800b0042007c038809d8d561cf433581450c61026e33586ab0e7a0dfc1bc809d25a501c6027806f10264aac40692d90e1e203c00583f10012023c000800f0c8e165c1bf859106f2162c2ca80eb052601c4338806302721804307865f1e1e4a9c7ae810300f224e43fe8217190203fc10682c301360bd419e83d90d321d0c80c41398b2e16442c58595260a04e4953849f1fd904e624e84a91e51039e32f86671f1901c6203865d299201fa004c13b1f36023c0388f9901ce003c7cb8033001219b416f83268013003c7cb803300e23e64073800904220d0c78f805f1efe199c09c801f004200041b9858b05f50d0e00f802100663e6c00080711f32039c00783730b16127c982865f1f460bee355873d09e9084600780091f2e00cc7cd8001011e01c47cc80e7009e0dfc0c28379030e290c17e806f101a1c3c96c89451efe073c01482111e3e050c24f8fa31462104c39e870d0a2609543c8421180e23e6407384211f46197c21240099f2e00cc0388f9901ce3e9c3318009027304e47d1400980e23e6400080e704223e6c0078f9700660b7c0048fa70cc61aac39e9305093e1c341458f1e80133e9c7bf83231ea215a400442df9f4e198c027806f260a203424f92d91e3e017422d421180e2115209dc0711f320144073c4351f3501c603880e71f2d01c609d837907ee023c006837f00c20a347bf804d001e19bc00083ff00e2203438782110fb63e8a09dc3f7011e00347bf804d030a06040c3800b00520ffc0e68f971ec21914073813a81ab11b42ad408f811e3e5c06a80e788823e6a06ac011001600fc0478f3b00823d847cb802b001e00040738f9905be03547ca93d30a363e74025853f1ea10b7e04780e71f3200440058f9700823d84322803f1e7600ac00781831efe0134037880f155a49cc22894031f39005e33780170032191c355873d0685039e008800b007e023c79d80411ec23e5c0158017003200040078647009e146c7ca80d5068e3dfc7d1807b01963c7a06ac6710432148c20a80d4811f00440058041007e00ac007837f06f2023c16f867105f6045c0738293041e08642a4804f0c6e1a1c34d80710a36203496c89388d373f2c9f98f228d0f0044005803f00563d249f98f168c6f3edc9f98f208a374bbc28d45499f763d047b385491f591816407880d254a) (ReplayFast.packedGroup 6 0x16e40d0404f8dc24aea01ac3c90e061f22016c1df0449005e1e592b4801f010412c81f0801b171c26994a30a4d002e01f819705fe4dea003c1050eb5000e02e80ee800300041bf83790006001c76c8ee500163b34771800f002e3b843378edf087a003476a828d04da00d40168d8e806b128c3ed8eea805b000c76c800b1d9a003476a826d06f20dfc14680171dc20fdc007824b000e00040c2837d030e060c0168035039a07b410d802900ca106c768832d092100d60018007002e3b841bc800b06fe00341468ed91d9a3b54136802d07ee060c01a806508363b446688c8b29264ca201ac37906fe0a340c28187005203e44c4402d9db23b3476a826d06f20dfc146824b1dbe3b942c58595007e3b3c28584f11b39003600380031dca3b8c007824b0002005c7708edf087a0fdc006813b007e3b4c76793d309ee3b7200bc003000e3b947718431080e044a007c0031dc6002c76680071dca3b64773872f0892003c770849f00aa196497c884d1dbd003e00380031dca3b8c77384491db2002c76683f7001e003476a84951dbd003e7728ee31dce112476c80111dbe117424a88308017000c00580611dc2001c772805d1da2146402f8ed50cce16442ca8547008e3b64000858b1dc610c44b293c906463bac4688ef110ca19cc03f8265006a17d477985e71d65002e00380031dca092c00085910b16060c77185f70bd23b7c21e8aad08aa11741fb866f001e002c0068217043200fc7698edd27a63b3a007c00106e60de449b852307d1002e1fb81831dca3b7c21e8aad0bd206140c081870d2a003c01489d3141606d4005400f9dbe3b9476c824b0b16165401f80171d9e142c77584f10e463aa2005c1cd152200261ab821c800f001c1fb8003000206041258ed90012109c2288ee31dce3b7c3978639001e0034015803f00823b3c769800b1dda1934016804f125e20643418eeb0cae1aac97a87571de1013e93992a5259e00dc236823b018100b600080030012109c0038edf08a23b9c31c83f7001e0034015824b007e3b3c0208ed300163bb43268067039e3b64771872f030a4fb4056802d1dd6195440c9285125e139495281db05861dd43cc86250e9a0c7a016c003000e0024007806708e5003e76f84511dce3b64771872f084e3b5432d8495247e3b3449680610e1e003c33a8a2b251a099429b81f900ae3b42007c06100f50026003800300123b9ca0680030002001c0048ee71dc614fc7688ed907ee0dfc1bc837d1d9a05cc7758293094609cc95087f900ce3bc419b802d1da900265aa8050800f001c0048183155a098c7ea842d1f7d001e0038009030601f4556400b84560b4c401400988ae001e001800100163b8477180070e7a1a54775849d19fd001e001800b1dbe3b8476c84270002191c0038ed500121aac335800f0d32086c769803d009e214445e80370cd25052027c66700b61c3c97f81f8801f19ac00086ab00063b7c7718ed90496109c323818506e606041bc818703063b74007804f039a096402084a100520f8c1eb89f70ade07aa007c24b0c8e1a6410e81cd04b201040f88071295d001e001800b1dbe3b8c7708ed90496109c00086470302061c0e7867102762dfc007804f0eae01dc7758723093a2b74318856d04ee1b34367800680ef1d5c35592f500e31e6476e8ed906e60de41f28ef30e620f6454b404f9dba3b4c01e86450b2e06141b9859106fa16541758eed0df62164462833f045613940808ece801f00043238b7f07e2000c778866300063b7c000824b02763b4c01e86450ce2073c7718647001e1e6476e8ed906e60de41f28ef30e620f64727400f9dba3bc476981c506e60df42ca82eb1dda1d8c3a982cf0df629c442888530c61002e0008647001e4fd400780010c8e4b440054037807a191496a400b8006002a007c0010e7a1d0c001800f006e01ec0048f991f363e8c7bf8f971e3e016c21480ca806f3b641b983791dc23b8c7798eeb1dbe12742148ceb04323b741f283d91c3d003e000873d00060dfc1bc800b00be3b647708ee31dd63b7c7668293105210a41398d8e80173b64004cee11dc63bac76f8ed508522592001c00b022e002c213800f0006011c95040038016109c1fb808f001a00241bf818506f2061c0018061028e4e849c58029051e09bc530400380020fdc047800d001e0dfc1bc828d00f20fdc047800d006e000c0198f811f7e3c8c3068fca806f0fdc047800d0012002c9d0932f271500b61868d72801700b40278001001e002c01b813b1ece023c7dd81830c8a05040258f55161e3eb4556818d08aa05a47a040378012013c0168fd50016023c000800f0c8e0dcc0c08379030e3e0c0268037039a07b412c8fbb0436030c0198fad08da01bc407880d24e61c3c96d87c30f3e19047ed8fe11fbe233c355873d0cd61d5c3cc873107b218c41f28a96806f00b40278f83009a002c0478f6702823eea016c00b0012023c0078185030216442c5818703060fdc006809b0052073401680d5006e3efc5568451013a3f0a01bc3f7001a061c0c28029039a01c40c085910b16060c019806f101e203440892730e1e220c3e18077028e531451584510c0209942fb92db08da030c11d803705420a8c00283cf09762092038c0711f0103560e681810b22162c0c1804d00963e147a7853f1f0e02762fb85e91466)) (q (ReplayFast.packedGroup 6 0x247e06180fa8f07247c63c432f878a1e0c1974957825601124aac2b7272d24b64968e4492a70ae408e810e928b192c9a44941963e06ec0dc8b16927f17849df493984e609b48a5493784f245fa116c1df045901460588050926338fc2ac8e22925f3b6c76b88a4925b154c71f49278b0e043a48fcc75053231ca48ac5bf0a49244e31586210f2123be00e80110269069e2e5813f034d23b631586190ee9199e1e5866690d75104435826691d70ab441848d182aa082419948cf833e1dd2192c3250701232e1e581810742493433448bf816a04940cd4325864a22fa18fd245063e1662333c183249a199a45fc109117d23061aa81e3043922fe3af82c0811f1ea435b808e917b16cc3d4476787161d9a41cd481023620e4a5347678b4a1d9a45dc17b02fa2eda451c4d31111228606394a6909b16e4092884c850b052c14248859172040a3a3c2290e8d219e1a683ea8e6704fc390424f82f61ccc12781948d070ec43414317862e51343d24865811a4982431c279227d21861c182d890bf375419d8dfe90a7010c12d484d816e067241cc16106a120de6b5833b1aed20d68289053086e4132418c2290712206a416c61f26d520a61c993a6809f0e7c02748278ada05da412c39f0701160e34885828c0344ac300915a8c070f2c0c1924d0c061ea240cc3bf0f89180e36786028fef0eb43fb48158db21bd43d247b39c961ecc70a432f857e0cba407c1fd0782496a35dc6bb1c2920362e485cd1d210d2e1dc834a8d071724341450d8aca1432401c6eb1b411ffe17b827c8ff30ef4927437986f222923edc2bd06611f3e1de87c587220fa23d9c33b1bbd1e7e1d283ab1c2d1e763ab878c85af51bc68342cd8eca0b5a0b1c3c302c5093e16682c72766093a399c3890e651e4e3ab94ab0f191df61de80ca85970b2c1274763851e0d3c1bd81128eb70cec70b4285857a044a043c285010d1d1e1d686ed0b9224a2399c83b10822294437836386c60b14127472d818a01f490b82b4861f07cc187472187621dec98a81028aeb529c0a8857500f11c5e15e83808e1308bc925825d0e0f010432581ee8e0b052c26e42d783aa0b5a37bc3b126351bd6130825d0dab01049f043e7873618341f346c98fc211ba362cebf0d771dec75946b38776032a354c3ab263509461c2825085ff1c1417f46a3870a094a34dc01b002202fa24fc1e3093d1a1e1cd87730b661eaa234c235014e11a2342c1d1039e0a3a341c77b0f71057e439895282b7057c0ad80288cef0a4c031828c85270a4c146867712b51a062d892a88c1b18340a24087810e1aca334c5bb030250ec30186ab0189199e2db92bb0d9a180a331c5b70dae1eaa073c3b510ea039a177c12b05dd1986114824e8cbb171c46f88fb0a5312c42be85288cb718dc7254659876a1bb413f41b38f220c020b1c5db02c606ca322c3bd244515d62ba83308c6f132c75f460f8bba49122bdc66b0af5183617194808c1716eca4082e30f5518262e68a288c0b0554a12460380fa03142ee86730945180638b91568bcf188431387088b2f1fbc36c87468b2b163c052808a8b2310b483a458b835e01740d845838d1a18c22bdc66d0f9d09d617b82748aeb19ec02f820e8ab7138c2cc45498cda1e4430b86988a831bbc74d4275875a0c0c13a93c28a47109c342451f8b92099a105d4772176082c031854a8a3708cc12e43d38bba0f2c1e944f78bba031403e81af03621b943bb8137018e48ea27ac387070a2f8a26dc4270d01132e3ea8ebc89531adc12944a78736482a251d24507d90bbe0f182ee8943031c13d449f82560ba224dc6d7257512663728777060112562e69010892305ac0d7447382ae106c2a5446f8e06031222dc58527d11096458848081cf039c13e4421829e228a20bc3cb018e4d9a20ac14909b9104e2b4817486a303941a843ff90de21021f2c8db116d04c62ee923282430484098802887ab134c03d43d3924e017c9b3437d8c264d421bcc227070108de1bd837106fe08da1a8c0e300510d1e08e802886870a3c19e8292846f493411b8380867f01049ed4327874e0c9a19ec05f12b50ca60d09215007e4c72193c3a51aed0aee15d83808647185c309879081d306bc0d8805d01d10c7e3ae86308613021c11c430783ca097a180c5dd07961f3a17fc7070c610bf626d850885f71b9406242eb89060b7e458887085bb08bc12e42db876a447a151c03907a5050e0a08142811f1f5404742778aea11ba135c5ad22a1099e1da93ee813b16fc04e426381be03e212ac4b92965092e1cb92088457014c194421182fe1bd209cc5d10271040e1d8810280ff016c03f4207872a45720f6c4452721076e33a8540832f0e7416d41938b5a4ee20c6c5390ffd062e3258c80830f0fdc3fc4179877a25aa0b9c393033d003e327800e800f0b740034165872a515a0a2c5bb19d9050e2ee80c500fa48cc339879082830ef459a413d8bae15ac2fc413b8342058405f4139876e1ed208bc39b025e1dcc176411383fa4c7a081c5c9106d04061ce930281eb02bca2f40eb8fd24af2073d2290f6e1ecc2bd8309114903561bb836d04b9032e3f7927e813b154c921409b87820952047c3ab0dda0a74876407d8bba0f2c3e5407b88c2168c2c1407982a20f0c196407783622ab2038c37b06de077c12e4067851e0a4c040912280a3) (q (ReplayFast.packedGroup 6 0x7aa1fcc60f0f363b2a0f5cb031d8626c20eccb0307f2122c56441b38bce365c4c181b313da0764a1d81ea83b316b466783730f5106ce6cb85e703b21efc68785f316063b1c0f58ecf138206cc4c74ecf837606cc4bf4d0f8c1e49140c087e303d5260e2f38d0f0c4e1864767860f0dc6365c1fc8ed11606260c24680b11361260e6cb85e71a1e3b3c3078ed113062c0a768c6b70bce00046674ecf8c4e18642db86e29c930e549d549ed93da26aa6cbcec30bcd343e2f38e491d8e365c2c2839d1a1e05126cbcd971c913b2e2ee8a4e9c9326ac4f68ecb1c9207aa766c0c72919392676686210c320fdc1c8946f0d32115c7244ecd8c4e18843864e498cd22ab24f6c5e70c4e188472449b5936a06dc4f64ecba90a179a4c7c1bb131d333e2d68cce9d93189c30c83a123f61b8c68787aa9d8f1efc6cb49839306263a762ca9f0fb22c2a761c3bf0fca49fa724c70d142703849b4499b81d62694260899a93b7284c0db89da8cd30fdc334949f085a29d621d90648cd30fdc8d08591239d18be20484aa81d703ac3178a750fc219a455a4d0fa47a067c47649838372260a55ac1b9143129d60758a6b8376278a527c07d13f748cc724460f8306183a075c9ab153e1fa4010862b004e219c07581430e06244e07780f8913f10241fe91a090531b5ca1d40eb8fd20efc07587c90bb2244a306c7ef028a1d94a1d86d90742186431594811972044406583eb105223241d183b90672183444f81cb1a1e28fc5278ab514ea29ac4fd838904521e5c156817d2689395602891fb1ca906ce31386210bba0f2c9b49233035e038438681b295270fdc2ed8153295a2a4a754c39f0db21e92748c39f220535ae2db8d6a9d070fe42dc8e7781621232734d1fb1cd139be25d943c9cd330143714e5f8b66396e3f786d928cd3956371943a9b1f0e3c6c74e498c4218ac3c8878d1c770f2c59a4e1f8b7251ea6e6c3f90dc202cc9334da386a60faa6cbc1810b764912038c0710495363e15b834505d936362e18b849af34ae42f74d73908a01ea6b5c3f9291535166a28d0f87ee11521fdc5ad07f20fec6874c8199022ab20ecc3f708aa33b40ec4d0f8306343a0ecc1cb03b135160e58ab09a830ddc12d4d3d87764b8269acb5525252e368af83d7232118fe31f8b8c8beb16b42e985f49a2f091c01b4d0f8bae166232fc3c71669016e32f805a99eb161490a4cf187222322546c6210c321a724a3ca8d0872113c22291a4886f10ac21b90688397072c4a34bc588122f124a3c3f7128e419c83b84292109251e1fb8947086a11048d1494787ee46c421791cc83671884315815303651f0e1e381b080b7016c13789470f8533b631086190d2d072e0e583f719d91646223859099db332c831843120c9332e21e842b20e9072e2228cca839307240e5881a99d70fdca664ce98be617c49224ce5907e23d427e4ac995922aec2638adc959312e42608ac899a32b3425c8ae2999f17549224ccb87ee112c21c91a0999313e42024cc78c2618743714cb987262392640c5d70bf12d5e3b98b5698fb131c2608e5498f7130c26484bd1cdd31e693785ee98eb2f3c0db8c8298e716a42fb4543872a0f8a0f5c1eb0a852d6e2d68b5a986b1dec6854bcb8e321de2252c4a511512f1e5e386ef0de639a25e3ce5f0dda396a279c04d09e52f1672386f31b0913ce38d84f296fb111c9a74b3d86062a0a23cc47917012c9e4a08b3d16fa06d459345378a6e075a5e1c26f1af52e461818df09297184c3c544cf88ea18f44a584ce96b70e545ad4b8d848e4b525c2c7d728412dfe1c9819a8c87175c1de81ae83bb00e432181dc8dab0b8436a4b658162123a037c03100dd2d8e059825e96b71fc43d34b57856e0d2489b4b5587224ed25a6c3c70bba4da40d7814906a12d262d08b2a96830a7c1ef4b3b8dae1f843d14b39872a1fbc24d4b3186760f7a597c66f26612c8e36e876f0f552c863cb8229262e099a298c05f0a6119a61d0866889971f5c26541a7875e069a142c34f050920362e1880c85df0d541774415823e105224ac3b5092904f62d4813c963f19245bf41db80ca076a1bfc37f00021adc1b982608d0b00c400240678d0a019a494c3b112512c661d88d6e962f14dc55f4afd87560e9c1d28d7c9273419c21f9092926f24dc85e90cd04de430a49bc939126e44f24d8c5e11361258e176836d066125864b0896295b3006c00880c293ef30ec2ab8c62935f04744d749b183d627dc0dd89b095af06ec6504acf8b8617142df8cb8958b4584827842f22cd2afe03284228177006c00880ba95232a348338a9121252ade1cd87aa954716ec3d54a99888e46c254bc6d90d0d0486090921495270fec31586210f1a153a546ca8d237e10bc8ed4a91885a41da546c43b088e468a538c59f0b3a389a52cc6b7000126be27089ae9487167c2ce8b8e9463091c12290b0945f16ec1944a2b8ef63912514c387070a2f9a513c1031bd5288e2d0859f0b3a3102507ccb50aa632da505c59f0b3a2afa502cebb0aa63ac24fac39b295e1eaa245c5b7091527562dc848a939b0d54413c12f104d25760e6895c937b02b401449af85724f724d0c1b7132706e46184989994206ec5dd496986ea4c324b3cb4303762c624b2c301079610740d7496393ea06dc4de4961837206ec4d74347807e0d1a4aec1cf0439) (ReplayFast.packedGroup 6 0x2aa63b9922a954b19bc7b44a9195222e1c5c44a91899212f45cc4947928e2a44665843720c51cfe39f8066817b006c00880bc953f0ef4a324a6580360044532457d88fe15f427e4a938bae27ea546c40909652a0e1e380e1035529ae14c92dc94cb175c21080dd03591aae35587ca8f0b0e4c2d7823d14ca48523c0c7850f0218c224bc797092e127444489710f6129963218a3902f11836117860c94b308bc947860d851a492c306825a949f17543f583bf0f951f1e2ec87c6948317542d687cb0d561f3251fc66d0ebe18c2144c639009a0a245be4a39810200fc00c4a198362282e1b681a092d716b42eb83a1242a08f40b0896b035e020400c46ab8ce61ea435583ec93ff018420f49fb8b5617ea4aac14b02aa193a3c8c79112aa1e2a0c8c6ad010a11aa00cc019032127d600c8b4c8243006409049ed803227d21a3c019068d056e00c815a884300642104839803220e217fc01905fd0d4600c8350846f006411b40678032019a4f1c0191481040600c81008d970064365415d803205724edc0192521272600c94b08833006420c49c1803252ba091c019024526f600c93ec936b006498449b180324bd24d5c0192589243e00c890e87db00641f64631803218c2014c0190051251610d8944932f18742354583803225742c14987806203224c1c30d178525be4b789831b621bac6da49838de61bbc75c496f9d2e367c3768e92913f19b43c5456189b2158428447c386f60dc41744245848a2d9c5f181b5190d193e00c80a31379189e00c80a92261183600c864f148110b674587d71c590fee63d8c7d1cad0fde5f186bf18cd091612281b703722f5a122cbad037632120f5c12727ed00861e181510692503a00cc01907f625bc1af802115e1009e20491d6804300643068aad1a8a159c4b783f713562be47418acd0f86227c57140199606006455a8020803300640138ae30c4e10b454989ab048a008458a8b85092a07ac3ca8a648c4f10b454989ab048a25bc1af8e83141625dc473862719a217ba4b7c96f130600824b7c96f0041260e4f181b507f628624b7ca6b16052066a1f94808f2b0384a5346e991ea235a252c5c90f2e134c2ce85ef122e48a447d87b50f6214941b084a48c570dcc52c87a88c431fd40274619878e1ba2195c5c3039713246bc82668367176c2f340eb8baa1f1a013c0eb1d89008654f8019804210b4010801907220efc1f18795160627241ab89b4804325bc3ca8b03048a1e5458189c91032072c4ed898714ca00641c893b51382008401380ef065626d41ab81b286571bb43778ae683671884315878d036642fc8688b3d218d072e5328019072226ac9da89b110321e5458181b30c4218643e781410ff2260c3e881eb0d3237345648997122e17bc2a881cb06562f1c8fe4997935620643ca8b0300321f3c6e68ac90fa229944e0922911be265c5858ad315ce1bbc8bb49c9935647ec00c49c1818e03e44d549b1935600643ca8b030b3616842cf81971b9a27224cbc267132d26962ee8912932f125456e48ed877223b21a2c345255d263e2e18266930f00641c881b30c42261c1dd822f28de266c1a14987803218840108d34930718843158141085a1e2a431d0c510c646324bfc3bb24b525be00c83910366188401083bb24b625bc9da895a92df006448fc39128dd206600c81b30db22062489c7e5257923b61a2940e8cd3154c6bc462795e2154c57c442d83660c042ee89fa85f30ed4590424d877e1f2200cc019167209344d583f70c42186422b869901f20084013839528de1fe4077424d9562093467686690f2a2c0c25e84c915b9093659c8018848b170c4c140198f2a2c0c00c898f048a09348da83f723a20064844842f1561093631386190dc651141ab8019151a189c30c824d11da1b8a126c245003206cc1fb91d123ee46d48f8842d11da0be48ba4245849a00640d986b7122619a412249138fde1d12126c6b70366093440cc7ef0e95093600c8cec848b28fc55286bf155502fe126824522e9006648f8019004e02fc489881924c2006401380bf0c4e186437181b3132e261c4bf89a5012e42ca48fc913123e16ec764491f8032009c48f491391da1a5451c48ed83661fbc3a648198f2a334458147958fe22d6c6a28da30ad623b2307c433089a418a145c34d12dd07ae5418b150ef62be20d9c28b160606cc6a2856b187223b40a281b305162c0c0c08ce91a8906ce0d98d6b03660a2c58181eb0fe6189c310860f240e2064389460f8032009c06180fb13550fe625b91a083d72a7c4d583f90f2a07ac1458b031a8a15bc55683f70c1e0f74562479593560fe40f5828b160635142b7879487f30fe44d54795955a1e5425b89c9036a27fa3e1cae3096e2ac2306c56f1a890fe60d9828b16061f9c38185d50042009c527891285170a2c4d540eb81d61f0a145c3f9036603ac31386210e2603e4070828b147233ac556860d0c1d0a2e3108627036603ac38980f9051603844d889b50e220d5c3a0822293370d34888498f931e2aec2618aa8931f12e425e8aa48c1b03ac30687c287f30fe4668460f83660fdc3348741237a183c8ec49838b822b9a3e1ca9f0fae2c523dfc3910ff1183e21790908bcf03843e143f99ad606ca0f5c6270c421c4c0ecc0e101f106ce2f394850366179c3138619160607641fc899b1cd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xe8451749d78d6e1f44a1d4629877e0e542db8628939f47ec6028cc7287507de136805303ed0826226807480130024104470580121c12463c009118d18a600486288c57002431546ab80121aaa4e4c009147127160048a6492ab00244aa478180121e02305c0090c151e1600487848c4f0024313464f8012193a00cc0090031270600489f48243002409049bd801227b218fc009063d0d1e004834682b700240ad44218012108241cc00910710bfe00482fe86a300241a844a38012128a365c0090d950576004815c937700244ed49b98012272220cc009083126ae00489c082470024091490f801226f2080c009020118c600489aa8c5b002448743ed80120fb230dc0090c6100a6004802880af015c9c745218a421e9a2fbc5ab0bee163c73b4249833606741b68585035d073e2d785f6839b16bc7b540398072092200fc3b5245d002651b8009039a002400f8aba839b186c0e7862d039a0d7ca4b877512ca05143a1821e92c316bca3c400980122a6c4ef81b5146e28545d685ad12c226de2eb93269367251c55649a787361dd232cc2290cb103a62eb8b3b01d1263e8a68799229d261e67a81ae8dc7189437142138c7e091c109424981fe09224b5c5a5022a13fa283d481162a141c0c9496587422a8a4aec6490c8e1e8a494c34d0f1d244e0d681ab0b0a282a467c2e127c11c1605089bd13b61c12463c185137a0dfa38bcce7179e06d46414209878208bc1468209073e231c4de81850e2d231e1cf83c1045e0dfc9588a58817f02fc85648638aca2aa23e0c03b199110de21c84368e8f11146654591887e1642386c7d3131d1ad63f086b483a7074c51f470b957625aa1a2c3b9068915862d485608d531f5435444f787362d5a244c5b71645077616981dc846f0ddc11b41918912064213cc3ad09ed093e1c6824e84eb09e413a40e78f2e039a1ccc3890e8d0d8e2e4892882430e64090435b86b60d8a370c5dd12c9180e1cf8602893f0d5424f46ab8bb21e043e5462b8bb20e541df86298fca1aac48946238fc2126a305c7e3148118061cf86e1220107462b7930e803f002454d836d134e18a430d81d1003e47ec02888630dc6182a00fc1d10012269c38681d107ae007c300898729411806004895d0c56231c2d687e3069e0d54a3c8a15036a279c4dd89b9139e0d76156873283a30db44d3860106ba07445be89a70c52186c2dd91fb00a21b8c3d586230c17182c4ae462393d606e454a8a328c03007c1b68009134e18a4311861b07961f8c3e08ae3118e16ec8fd80510dc61eac3b2860b12ba28d434c86008c1716ec3d5861b0c5a233a1aec36d06ba007c004862b0c1606d41c38a3712ba0ce496e88b324521fd42d6870b12c2286a385c62b15cd182e31486230e160db41ae89a70c36182c51a8a3b13661bb48fd8051143e1b8c51686bf230d182e00f800912ba0ce430585ad0fe9182e4d3860b23f6277a305c36d134e182c02889de8c17002400f87f50c520db41ae861b0dc61eac523860b152a2712305c62b070a4b7445988b52452240c30586bf159a2c32305c6290c461c2c8c3948f10ca275a1aec62b134e18a430d8a5f144227bc4db85bb24c252048fd8051011a04444ae8a3d0dc6294419c87ab0c161afc3b2835d149527be0dd81b514ba27bc4c3c5ad12c3175c2fb86230c36073c0e6856f1615218e51a829f143d009614e86ef2319007e315801f134e0db443181d10c52188c1e5870b231a18b41e1878d231e073c89f81cd223a416401880c921e606a40124863978e002430d862d118e16b43d3896112ba0d544314961944a26cc0da89ea803f269c004836d178e007c386ca25146a26cc14e81b5144207444f5401f934e18ac004836d178e188c30d81cf039a25741a7821f0d2e007c0e888c704e715bc2fe401f803e03e2012c1cf04e6295200fc6290c461c3400f862d004a03bc1e581a90f1a261c5268a55053a25845864a5594be29543758a66930f073c0e6913922a642948828987241d233e30588ce94c316b498749618de62b6a315cb070c562f0c3e887d315363924588462b97862bfc3158a9b12c22852315d4850c5616b43e8918914c118ae2d687d10c5529865e187d115362c4456f8af5072a433c55a924d14c20ee4068884914fd2f0e58387d917862bfa5e3c9a70c52186c72a4bc38faa52145884aa186760ab44304a958c3618b461c88ce949b2a5452686ed154125860c1896093af26dc4eb86ed13cd2eb60dd8afe97331f9c03e4b898b0e4c3a5becb7d13bd2e1e37786a6970b175c0d74b7d836a2852571c33915c52d9e2d4856b261d2d362d5930e967717548cd481d98e616a440e49d38b6e2cea0e8c1cf03a20f1c4e94b3d8b861eda590c79704521bb40734b158fc60512585c697043d2c0e2dd819c95f31bcc068884890c71dd42b585fc84e71b94431827304de4302578c2ad05f1210e421877e95cf125456f4ae392ba28da004c009146d274e070828c8013073c0e6800892c30ef41ca924c918f258446389d295bb487c96e4ad3826e1c82566c49515b52b265648acd21be110486c4acd885e10d486d4ac9a052409c214902a958b05f42e784610c0d2aee0c083a124992ad656f86eb160d0cb61b6832c8d6b1b1c55a87cd0b0a163c3d483710d692ad61b683770f52162435a4ab1897645da555c1e10439) (ReplayFast.packedGroup 6 0x73c29c85c912c6268c51784af0f0a22b44fc8555148d22b64d1847d0b564cf40888963039e14e451784af07de0fd40be8a3911e222b427e447d839e14e44b18417145e12bc2d6847d115b15442aa8c8088fb268c5ad876502ca1adc2e48a2f07de0fd41f883f309f623c447b88fb14722364293817d08fa04dc32189fc839f14e44768a2f0b4617244b189a307e20fcc0e78715115a270c4e387851972286c4fe8a5311e2034437988df0969270e4d18b39039d264611486a6915b2ce455c41cf95c228bc2d185390b92105c4d183f107e622b447888df095a12ac06386eb02f227645088ac724da073a456c8ad11db258c47648ad945e166c4d183ef16b61d942808111267a278229cc79712c6105c4d18a2f00ee0fbc29c89d1146216bc3c2933d0726282408888ad0b462b04602849b16b62b542fe81cf0eca154447087dd0a0122b603b89a30f0a28240be85af267a04444b18a2f07de0fd41f988ad11ea13f4476c5510bf914e63cb8963082e268c517807707e20fcc0bd85a50a72282c4708ad5095a12ac06386e50de6296c1dd929b11c914e603b8538882f268c3f888ed145e16942d189a3095e105c4e189cb1672271a20bc9a3072a23b451785a3095e2b2c602849b1322105c4cc48ed91da258e3f889a291db268c2d6944f162616b42fd85d70b7a17f42a889a3145e0fbc1fa83f30f2e291452389e102f622b43a8896311ea1ddc3bd813709fa2a0408a88ec948f268c51783ef07ea0fc499e83930222066427e88f111f628e4292817d0ef627ca476c8ed14dd291603b8af694730fd41f987970b9222a251bca4f0eee121c3728ae112030fd41f883f30b8e12ac48085248ea30fd41f88750946301dc2e485d113a21e145044a2f93462bbc2b587f10bf928863cb85c912c5272e4ec84bf1395287e2d1898588fe1ba427e41cf8b9e287a03bc56700ed061e0b98abc80ef174c0e78187153a01dc58987eb0bf901de0c38a9d00ee17f43f98b0880ef174c510818700ee2a2c2e985058b5a1fc42fc4077930a01dc28289bf8fa216b42fc4077895e28c403b49858b3626fc2fc450582f60d8428289c680ef1bac2e6879707e20fcc505898511c20e8c25a84ab018e12fc03b49bf830e1fc44df85a7150d28862e994129347061c54e496387ea0fc452346e18af61a5a2fbd369028e1b82283c9010969105e25f89a2830f061ca428b12830f26a40c38acb180a105c2a8879707de0fd41f883f313c205ec2b3850715ee16942e488ad11ea201427e84fb0a4e149408881150eca04dc3bb877b14de2a0415b834912c5105e4d48187159616ac9878a170bee28ba0c3c4171612061c9ab4995a94a054c9ad84d9131b151c33c82f292fb1e5c1fa83f31495182e2d687ed0bf1061e3058b13131a27844be8995095e0fbc1f88a2126f2061c0b591af07b64642510c1b5142d061e0c38b988ea3282c3a84995882e1f9c584498d882e0734584497d882e2c22305c5670f2e15441f783f507e62bdc2e4856b15de168c30590eb142e05f40da88a913c223c440c460b95ee17243d6879707de0fd41f883f30f1e2a043bd852511fa3f3c44445398b9a2b52212d3e309f9105e20b84250faa0ea42828ae08a0f15ac57744258c16109458983ef0fc646f2212cb13084a1f4430585d528761adc0a287650a0e16bc1f783f507e6168c23e88d711ea13ec2a885f88a0f141c5774425945e105e20b8425290a27a41d587d50a0a272a212d261011a285c38583c707860f2c1d1871508da0f3c257842525be2634589442587de14e45598a691492131435f83852882109443845398faa141452b8a79148a0a7411486ed0d7e0e14a2080e781ce21a2282c3f107e612ec2e68a372635105e50b871508da0f3c2828995131a266420b89ac8a0b14e42d3817b0e2a1d544be82b58fc6031403e86730a0a0ad24bec7550e2a12bc1fa83f107e603b451083a71472261437789c512fa2bec20f85c71fba222447084bb095528e62eb8ae5246629e43128ad512fb159c53046258f2e0fd41f98a388a7352144be45058dce0314358862507964de403e85d7030616b40c984670f46491c29c850509c528e62e488a7020526163cb83f507e62612510c3f507e629a452b8797075626162e68a2092fb1f54589460b895e131425d8aa68c070f2430544af9472285c2d681d0882f0f2c1f783f107e616b43f18603018a1c2c4c286e512fa025c35f848111a6237c20b84ae931b26642e6898c94ab1d9427d4a51876a293625d8608949712542e688a6948f282c47e852694831f7427e4a3f8bae16bc2fd4a3d8d6e259251cc56f03262c4c13987f1153a28e40da89a9159630144f04a3b958230144e84a398ade17f43f687d115c22c242e883f107e628e24c6c3f107e626644c689a3132a28dc3544a3989764ff451bc6eb216d28d6547835f137d28ce1fa83f10ef614b24cac999132a12ec4d14a318fa217f2517c1b513c128b6576812913b1289608881769443229c98d4a1f87e20fcc25586e5090e268c37589ac94370fbc5ad87650a02044445789c71672276250ac3c50c15257e4af88ac8ae71d945ad45038bb64802280c5010ae6140a505c3f307ea22224fac061129d27be2d687aa93db189c9c2808a817f28c405f49eb8236189a4f3c3851681277e0a894a702de036406e89ba93b7)) (q (ReplayFast.packedGroup 6 0x294328846b206124ce2f089330fea258c1aa81830b764984a1d814503221b7c818496396ea07ac5c08b69174a2db4386829d07060cec56e41eb873a07aa493c14112472e0444fc1bb1655207e15f889e8dc7001c40f89650c2e1b8a033c06724ae207a48aceb70fa63aea082c023020a50ba489d499001e2592484c6eb0c1124063d18765154123f60b492ea8e170f1c38548ed844e1a8a165c90307060e9c11482cb1061235e05a8028917f1bbc991475d8eba042c27148ad8dbe1b3c30d48198dde2ac22cad25705810d461e3822f073a1de440084af06a210842ca81b09003052408d89868ffb15bca0947e987fa11fa369c6910da51de61ce88be801b00343bc46b58dda007a308c6b50c211f3609280b516fd1e460ef9220801b24f4006476f98ca125462647519d721254749400d801a2422308c00d0c211bc600689228d6b0034400462d801a1ff2312c5c11d2911a61a884688aeb170462642bb85761e42283c5c11d2d050e1e58183072a26943f28143010e1bc403e4467856e15d21f7c6f307dd0fd604b948e87e71bcc25c909e87e316ec72d43738fc23a4200bc679002d061e06394a482f3176426c85b30f461ea43b7836d06e61aac23387cc801b00340bc81bb036e2a7450b89a902822bdc570818716264de49b48137018e1f941f84187830e00340bc85a102f618944be8a810f2a298a0c3c179001a0fd41f981870dca141c58994bb11c217b43168ae08a0f141c1df83950fa20fa20c3c5070d6a061c4d28179001a06dc50b46b58a0e00340bc81b70efa285a318c3770195061e589818702f114b62d986310f45141e54e81790376003200bd28d256e018400b43f18b8e0fd41f883f300fa03143bb86e50a0e14b222dc6d70c9e116a356c6ad0f5115ce16f944082531bf435a400d801a2c044f0835f025215cc577462b8b6a1a622b9c5730c562a742dd926b267a15442ac8aaf135227ac20dc41b08a918ae2b989a9039e1fa205bc0a7016e00a22dcc62724c116d6324864712c9067e0cf836d166915ce57b855315dd090e0cf85b506de0db4054809f0485068670f80b10b72213408d81a0884b055c0b841cf839e5294092811b0a550fbe114801e84930e748e441cf82a62cd4a52824906ea0db406e9215124e189a0c3c7d3161104a64f09481039e2a740c38af70c561e5c0bc85c302222784094814115de285c0be8424839f18ac0bc87d713c2061c0dc81cf133e0d7c51d8ae90ae612e456a41cf8b861e5c1f781cf130252041af8c050222281c4fe84251f8215cc26185691559073e59a94a506da0f1c0cf9481024a046c0e7852b1315073e1f783f50222049408d852b133a26642ce81cf092918ae0bc89e10ea218ac58947e98372285a315c62b00ee285a315c5bb0c5606e454e4751830e2bda37cc3bf0fd24a0a316c3f107e6170425545738b3e0fbc1f9857310ca11fa2b9c3ef07ea235c47a8818882f13042f7418793c226a41af81868487105429584210355061e121818724c252040b0809f023615cc31686f9140e01dc295853908422bcc9998a7b0f2e2a3c3bd87d7082d1be6a409261022202341f783f507e213f447888f711f6236448a86f913fa243450146f9a902046c930808d02c20fbc03b85390df21dec53b890d14f11be61f78ae5121a2b42316d481023604440b0800d07de0fd41f88aeb141a13f403b853911e22c1453e88fb0b921dec2924573801a1d4457585a3158512162958912830f090c0c3862d0ea20fbc1fa9261290204444f584fd0ae623c20c3c6f9048618b43a883ef07e6061c9309481011a27ac2b988d308fe121426386b7145a1fbca1d45738b9605f41fa83f107e623ec45485730a4d1be6121862d0df21d462ce859f15791be6121862d0df223c41f783f52902044427e81b914691be62e5817d07ea0fc41f988fb1152149c930948113d615ce1f783f10ae518b62e5817d001a0fbc1fa83f107e62bac56192612902168c4f5811109fa23c447d88a90a4e15ce7de81a500c23c92121cc05135106860d0836d0a5606ac50c814f04861082295c0dd0a5514e6a5384530a57036401444af878e0d440d5442587de0fd41f9859d084911f6210937888a7037422944178b7e0fd41f889150ea220141b08c368487163c4f641cf948225c20bcc00d160101de9bc9261290227249b4400d934601dc0e7800d02f22bec37c89d082f323b400681cf082e268c517817913d216bc121933d07260234088847d15a201444d6447d87de0fd41f98a1e82f323b420b8a371345003652289a3039e00340bc847d0b9612bc09f946b150912be51785a513460fbc1fa83f10a4e23f43ee857309f511f631689a282f328bc2578555155d00362578aaf145e073c20b89a30aaa11f40e78417134628bc1f883f302f2190c0638137001a2b944d18179018e28bc1f8841707e6190c09b800d0b4a0fbc1fa8a4f0eee14ac47e87dd09fa0454a398a6c88fb28742438a4f0dca1ddc4808a02839f268c51783ef07ea1e5c29c85c9039e05ec2d28a3911e211f4456855514421d4427e84fb026e1dec08881150eca190c4f98d8f13e122b62e48797141623f44d184af13f2190c09b8a3321d629ca23ec4af03462ab40e78539145e16940bd8a3911e2268c1f783f50aaa288427e8137022204540b7835314dd073e4f0847d0b56) (q (ReplayFast.packedGroup 6 0x129a55acddf022a3aaa374c3fd22c914063748500956712dc5624aaf84520a64553c5d1154d225696e88b310ea225413c4a4d88c21bac5264aa98b8e4f923f4c5a308c212dc3f44a458dda118425d8a44954f1bcc068801e8c5f171c23084b70c5d2a8e06380f8953b05ec3bf84d31ae5271e37289c6948b034430445cf8976173c52243e78fca0f9a54dc371046a04ea540ca8126612a5647f887a951f1f8437e4687873e1eac34386f495170e7c36f86490f552a1e8d991e5088a421a542c2f301f12a064ff8a80930308bc1e08980950319d49ae829094ff1174337845494a31184526441188c22942207c40f0822184253ec97711ce258c2f74a7b818e1a9a53cc83b11f6027251ecb2d0fa62ca2518ca3118e10f9e1df83e70499278e23088a88dfb031437f86fd00fa1b6475486730a5a1d5c3ba883f8c921d3a13bc83b107e09dc45449cf86ee20520fdc63503f523d614e8be4859b097416687aa8df31d9451e8254862b12e447a424d8df20e4c1df81810fca50eca409261219e081c4e786e7010609341c0831528a5267e40c8c528ce71f84754812900fa031433989aa91eb131c74942bb8ce60aea33bc35b106109de47a82768bff38643868b5e8a3b040c5ba4361933e2da216ec5ef122e48a40908bfc842b1e5c23086eb24a64c6c255851d06c222220adc0e1077a0e4411791110bfe34f433b925724aa278c10a82dc820b49840b08105013e056c5414a77945637c253ac59f14e712e44fe4a6f89721dec2524a6d8972129233bc0e10cee2a0a358c10302422faa091c4b917e5048624a8c52820b498404f9481074216ec0c083c308a6189c0918121020a1b1c3584a6b8db21d22534c9172452362472984951c69299e3798c528a0f16fc2834a65898230fa531c7d31d0d1836947890f073e495c30641798b6652f40bc4a6184aa38d252fc5c10b8638da52bcaa114ae095251dca3b198929766b487d71a71296e6b487d31acd29660fe822094af22c44494a5381b6037c01444cb8bc2274426587d91d81293e473887a9497131c2e08461170d292635f8a47898e29044389440948b0a6c11483b308c21bbca2d4a418b3e239c458944894771f4c6604a318fa631b236ac2551915165e3f783951d521b6472f826104ba1b5432882e11462165a501c8d904a91ec62e18d790f6126d68fd8c4691d712e42638c50915b0ed43cb88ea8d9717042e18cb086630cc4199837b057a0afc10282030d96280a0f3c90f115a098412f8233136a079c30d408b936a022a0f0c01103c10fce1da83f281d30f2c0744533807614ca18dc31b0415256e25c895a8e4f1cac39347c78fc21f1a489c04112251f061cb941a8cb30a6c32c409b845e026a320c6410f8109e61e58278892f173424b42758f2e09d2252c553094928e6063801e946f0e7c36c87aa87530e9c1d48c8e946b02ac07d4a33897232ba518c82d0ee90a5614a8e25097a387214ac4c3052928be3cb8a18945b0e6c4d587a6944330bc2608c28943f12e47164a1d943a38ac25c8e32943b13042638e24943708c4119846a943308a44214a178b3e309a508c5c31d4128365fd86a917fd27e635f89f894170e145354a09921e4922503c24704a9280e487826090870e340bd82ad108527f66bc849493f30a6c39b48238dda38ca0cfc19f16ed158e0f8804300822c0a144c44705110c762b193588637208c18e831b0a9527ce5d487d317490a8e02582a293d32e6c2608ba48b2f0e4436c89e90b2d27c674e8dbb0de63b024f4c21b04b9137e26f854a92b717048bb41e1802a07844ad479b8f361b3c18549e18b0a4dba4ecc37b021e26d2350c6170d41137e26f878c8f871f0c92449b1a832151242dc22f0722497c932471fa2e61c9c8f8871f23ed1c9e38d872723e516560c2885a85270eec1c885ff1a7a0a4c92b9255272a26c2149c3bb045e0a4c2ff801d0b29022e01480a501151f1e09487810c361bfc3e34443889e110c83249d19ca61f4c72748638b66218a4e5cb7109862dca4e3c7810f8d270e1d283a71af526f62db89bc8d5b30ec2ac8c5a895b170423084b90959128e35684a2935b167462d49a98b42167461549a58b26122a4c6c1530bb6263499549a38b42167c62346b1a8562592044c6b1011211aa4adc2c10c3e256a4cfc495173526765c784b9172d266e25c8b9a93331bcc6c4498ba93e164453a91a091af0eac1da8b1889c3008c270830a82af0d540ef9494829b055c0a640a5814a235a4c3c6df0ee9260615e882492fb16742cf8e7890a705144b286d90fe91f362ce859f194d11ce2b4847283332cfc0db8b2a816b02d40db8b2b03321f34429899b28b20eec3bc822f03025204930922d104a046c03347cd87e2214a05ac0b5167d05360a68028833325f42f585ed0fa2214c05c839d016a05cc3e68711033216eca409261292e48b43d3811b014a1e4c1f5802902da11cc5568b4716960ff48d8497d96d2214c9168ba9016a2cfc05c8b93124e2e6a4b1d399172524ce5ca84b91739249e1d980d107e5214e05a81eb970206c60dc8b3e833f12e45bc415d892a2de205ac5db124e0e740cf83c7045e06c40d780e302ba02d4429819a833f05045a78e3b1752249c71d8b3506ee0dd40cf94ad0bb624cc0f5835512c507ae0f5896381720e740c186d90b7649844b2921904ba) (ReplayFast.packedGroup 6 0xf6c0ec8cbc87b706d418443c5849e0f141d5879702f60e0c2b9865f0bce2a0c35d85bd026e3854156890b112e226440d8973044e1ee43728618878b093c0da8ebf0d9232f2165c129006a30f42c283ec84c7067412787950ae5093e63481a78b760e8490a926104c627aa0cecdb71ac602bc0d3824f033a3afc1848e151bbe0e6c1658d07078a26bc0da8cbd166a52941ba849f0a550f161148299070e05ec3cb83a71d660f6c081897112ea3a6440d88790de61ffa165c22905320e9c0da82cb197a3a640a994a508c2173437980c701ba03643538abb096e05c42b48e6485970a641c385a702f63acc2e481ff0fa24b247558e9908c21bcc125424f9ac60e0c0d383a7015e067414c8229078a169c04b81b51d7e1e5c165824f116a282c3e88797012e05ec1148e15197a0ab442193b71d561adc2d987a906da2cd47598e9906c71bcc1b143d5937605c21e2cebf078a0f543e88383058631a43d98e150b760e8490a814510ca04443b284eb84a62a821eac29907060b0c63487b31c2a32f40ff81cf1d650f1675f879704520a641c183a702fa0f143e88c691c2a4984a1d82ad011a1adc9db43c582fa0d9e16187b31c2a282c45688b484a708a414c8891111a21bc45a825313ae282a0d3c0af033a069c1e28d6302f60e9c14c822909d606d43cb8cbd1bbe0d9c91994ad09ee21f42de8eb31d320f5475544eb9bc20d240da8cbf08a60544a53848581b211ce55d816e878b358c2d383a7053208a404b81b51d7e1e5c165887706cf32f4a5380c728fa3a62165c299070e05ec41e82cb03290d961a789de834f069c184cc69292e377a0d3cc69058616ec1d0921524c2244c4f594931a0d06766db819d1ac505e609487e102f106760ce81a718d206d404b85a705320e1419381290fc232f40c185dd1c764da41e5807d018a031c184808906461b9437f93230c360c7c43b875f107a0e040ca839b156905e60bc87c70d561e043b58968834f0a6419381290fc206042dd807706be525c1d08161287648540a2926129321adc36881110eca001c046808313d61ecc1c0948f10d221b4438884710ea223c4588365192637046ea80d1034e4c8c4e38dda86cb04a44308aa106ce0d947028dff0b4611843f48cdd15522ab433d84731c1906763f083c5033a04c41cec72d19790c7e09485b306460c7a15dc18326d20f2c03e80c506120aea0cec18124c20d7ca4b83a12876051404192b103371b443ba40e7a466529c2de8a38815f039c742408b815e14ac242814f011504761aa811c82af0e743bc80af033603cc08d8a52824b04940ce411d82ae04743e043f7814205340ba40e79c96039c683424b8f2e134c453868283ff0eac44240e783fe1eb4073824b23f618341fb88aa88ff0ab419d873287ef1f548fd87ad01ce183445d839f07561e5c3fa85cf176e169c1c38cab08c21aa425d85cd0dd629444b880c7107a235444480f3011a11fc0ca8e6f09d61adc45e8cb284973af40ff87d501ce1eb43fa8ab904960fdc32f8a830f2a1e3c40681370d7650848c78973053e0f5c44c8d27233e242c1aa8d1a87ef321c14f86bf284e32aa125c1b50495039e75e80e723f60fdc3ea83ab0f5a1fd42e88c8d01da36843758a51018e529ca528d770f1e1b1490745d18faa1eb407681e687ef1f541d581b517f2291462743f58dda1744122caa3003d039e12288e91d7a13d41fb86a307ae31a46db87d50dda1ef46b1822901ce0fd23decd270d7e509c6ff46a38faa13d41d586a3116648a43548da1116a240c1258d6307eb1afc1fa43f7997a48cca5385bd018e36dc3ea83ab053a1bb400f8a510452353a122c7ad0cb606d43d682450f7a319a122c1b50ba2068c47484f517f209141fb829d0dda08a44358ecd003d23a63d687bd86be525c174c7f51411092e1fb8be3189e0a7ca1341e78dda0a748c641df869e0e7c0ef82b704960ba43b6811d03cd07fe0ff8e4a8cf71ef41f6867b0cda087a46eca8301c218b60a4814f121e03ca04dc1fd050a026c1a7862c9157319c0da8cba8e5b06d463446a393ce0f7c14e8d1284f317741e5872c83ff3af40ff82791d7d183654183c701c205240a7860c8c5b037c06d8aab005109e613c8a130b9e32f2166c39f0599173e0da82ea82af08bc0ab427985d6173c13c81b5197a377c2ee936926f20f2c2c580d902922aec48787c31a0d09e66db82c30f660e1c14e81b5197a3a6470a8e3b26d23acc06385c71032238c4748899101621f481f82788b9f04c42b9c1b519790bae8fd8c6883ff3af474c82eb03fe06d475f8369942632f20ffcd6305d63afc63483c924c252041af89eb0976118406f808d0d7e0a7c75585a30906341c46e81ff10e623b414642eb897611841b48db91aca0e1435f82eb18d6169c04b857309050bae35f926106be023475694410b460baa1b4c4bb08c2173c2ee8e3b00ee4da491980c701b20c9c3168d63070e169c0bd9369018e0f2c71d85dd0306118404b829f0d7e39bc46988dd11b2237c43994410d4636bc1b485c7155222ac5588da909a21b942d985990602485c235462d98be2f8c5fc85c7053e1bbc4c845cf9ac636dc2e78cbc80d718b40354abb823a04ac0144ab98b7648f41af8a09a87650e40a2415782ae28220bcc56509b205e23adc75b1bc11f0e0ef83550f85129e1bb837506aa)))) (q (q (ReplayFast.packedGroup 6 0xd54016807080a7014406a88dd00a6392a0cec78f0f3a159433c850281ab392c6ef80d51d0902be14e827c802b00549e88050802b02bc0d380af033a1f4400a945924460e8c1de8250802b01441cf80af276a06743d68015015608e40ef822f077651bc12e81ef0c2649541a141df80a202ac05087d1073e4ed417581de864f0edc52242eb80a21efc94583a304a33af47428db7197a291474c423980a21f441cf93b50f5a1adc12c8001047251bc14980c71c2a3a1474c83b1149a3af211cc0ab014208e40efc1df08424ccc0638ebd0f5a09420efc1df1d7908e61ab87bf043a250c07c41e18b661a1a00ac051073e02bc9da819d0f5a0dfc00a87d100a202bc0ce81e10f7e341a0f0cebd00a20e7c9da81df9c2a3a146db8cbd1d320ec452240af833a1eb40288621015d06760ef819d03c208e472641e180a2013c3f28e4a83bf067402881df03c2393435982d78fde0fac318859683c301446788e4a83bf08e40574015845e0eeca37885b04b6209400a81e10582495c4bf419d80a24f440ce41d5a94a26bc29541ad8842161c2c281af035a0dd406e852b068e043a0cecebf079e02bc0ce81df1d09067602887e103a9014e2b982eb00a3358c02982d71672392c193819d0736014459a89af294a0dd4295849f1a0d014602982d7033a0e6c19381d905aa0d9c1d583850f2e126c3e8805102f638547598db7020608a414c897112ea07fc40d887905ee128407c432785ae014c59c832680a30b5c0ce839b00a231a21b4c0ad01f50d9e029819d07360b5c3118ebe86c71bcc11342d7833a0b5c02983318fde368a15dc7e1073604a42378e3b05750b56a53815108a60d242424007800e1aba164c38904520d8a0cecd6300a60b540ce41a78e22341a0cece4b064e069c02982c903390cb62b284d90832083a164c6d701f203ec06c80dd015a26ec1648421082a05c40b7837513c2124218fc1830fc205e42ee807d018a4da437f8089063d0c8636b87e10252188c296836d0dfe1f243368744857b0dbc196424f857a047c26e41a780a6069c12787ef072a2ce406588e51d864ed438883a31bbe31a46848db70f2e08a470a8eab10863a12127cddf1c960c9c19081a700a60cc41b3824f1d5636dc75f865f0bce2a0c3cb8e991d6620340a78149153a116c742424f849e2fe21b3c321034e0c9c198879f0712014c1148c6902f6385475f8367156a0ab43cb87d1033a20bc2db86d7111e2402198c0530fc204a471d807d018a0c8c37f861b0eae274c0ce432180a60c84193c1a7073a392a190d23305ae0c2636b89e085af392c0cec19d1d09069e02981a705ab51c468341a783120c240d38db7180a099474280d51c950b2636b864f091d0b1e1da947e80a7014c75e42399d863afa029c05304720e5416b42399a0e014c1ca83570e221f443fc82071d7e358c6db823919790b165128194855f331c9cd425184a2334c6848cf3082233f2141c8ad12e109d61c6920c84c70e3435f8097103249eca20425184a215046dc414382864da211cc29b04520fd2041c23901064862128c6ed1005014e7258ebd1ac60f3c0578053064208160708a8301e7053c0a480cd8c9e03ca049d44d0925014e16a863705aa098c1b484f501da08140298db707360b0c0768ebf0dda119c434894904520f3c05785b7053e1fd463487a90d6e4294a4782510e6a1cdc10480930c760a0a029c79f09ea20dc3ad846710d2014c2e6885e80a71bb4114829f09ea099c00f897510f209f40e38053019a303c6e0817b04e9033614f82290dda007c27a833b183e37fc0bd80cd05f20abc16282c906b60b1c049806b064d0816076879f053e0f3c19888b32452081411484671d361bbc68483db06aa1fd48ce43db8fea03b41ed4467a4520a7c59086a91bfd0f6e6358e9b1bc2385c0bd86ef055a406c452436985aa0c8431b92330b7a529c06394ad06d10f1625f8a8c86d30da41e28eb504ce36ba1b4c97510f23afc32c8db686630f7c96e83ab1b710c9e8509041203e40ba16ac2d506d20c8409883cf015e4de49b480d908420f2c2ee858b0292193c06382790fa20c9c68381e312ad0c9e193829f079e1ecc4f388b310ea0cc21e2cebf0a3e36da198ce99117e36da190ccbd05ab098c396406d884e01b2131c3a100a2098c74242cd8dba26f2131c3cf08da02ba119c3a10b76510c2b142059b421aa46dc41df8b9e0672016c02d04661db42c1407988a60adc1a483c308ce077c1028078844f1a0c918862e841f2634a5240d587060b0c0ce839f015e1b64107832701aa3a4475485b30eca0bac0bd81b503aa385475f8ab51d560ab43cb8aa11116224c4528809044e489c3b341d58dfa32f206ac2c3041e1ecc1938383033a47ec05786d90fa21cb4634817b04c61e5c06a85b31b6e385415681d512e2125474c41d5911a0b3440d40d58b4e05ec16187b3070636dc70a8ab51d5632f41568e9908c21bcc24a85cd049625c4759888d166a0b540ea80d4859b089c166420f815e0674175820f1d2216149198572841f02bc0ce82eb0fc206d4198820f295a31fa107c7e105860e7c36c8cbd08a648cc0a883c30b0a28dc37a837b041e52ac38280fa841f0c84107833686630b0c65e839f24660cc42c28a3686630f0ca568151069e0d9419894ab0641098e3f08ebe833b02bc0ce8263078a) (ReplayFast.packedGroup 6 0x25d443c8c6d250e0ecc14d825f18a5158e94381b7016a2ca45968b1b053608a45538b24824f298c74540a9824e02a4a2f44c98b2e13340168b3f19520cc499f928710c6174451d8563155a330436584c9198a32d4657855913f9158e1a985690ac5189631286f30dde330a312c6251961158e2b180fb01f218d64e481748c63170c25ec4bd13f918963768cac8c4300b46504619810200a2306c39b0c4517462d0859d1769173e4758c448b2f00b42cb81bb0372525c5dd4597a92e160e65081b718610e361c686bf012e291a264c4c10992328a2a0c4c1195d13366b6814d805a150464781b717fa2da42668353024e05342bfc16f0d1203e20a6c353024e2dfc054c16f013e02a40a645638ad205da2a0c02d191e06e46c4449f957605da1cec49f07390f4e5fd84c117e503ce5e9829f17f501d64b9877b100a1292016c02d00ea35b43228d8880eb00b403a80f30ac6372c3f2827885ab0a6c45f40f380ea37941e9856300ea0b54079857f1bc634741da84910b06335a079c0750ac60b542a093d100ea15042b183d30b2e12544ba88791bc6347432c80c701e64cca2cbccd90b070e543fc457f8f7e336a190c97112ea0c84a5d45638efa0f4a2a4c0dd01f10c8640383208a8301d45b6452d8ef6370a160c76105810f4e03a802d1b950b566f287d31bc501d60168075079614b491182d4802f005c9b98300809f34e40278e351c9e30c46f88229071a1304377829b02f60eb417242d585aa0f4c9bc936901b210844608ce68a5b01d429683cb244514b60168b80893f1f8496443698bba0f2c2a483690601119e6178c2917ae305414d86ef098217041d688bf0823145443d42e58d4e15fc17243698af64d7a03ac02d0a5a191403a8e52832f39142ab8e2280eb178403a87f513a20b5407681970f1e0d9e53b920f03ab1bcc411419780ea274420883f503aa119c2a889a90ac60da450e40758b860b54208849f00ea17943e88e451c6a0e6c1b392c9186238fc6f886f31c5a05ec2a0407585aa127c3c78e3500ea065c25c8415052a273467044158bc20e720cbc2d5093e1e3c71a8075082217841ce81970b42285a0cbc2d500ea158c72285571c4627346734075892a25cc40285c3082224b44d48563097201d47148e27184e29dc2524075897a170c20889a9092a24b44ba887912e6201437983b50346105403a8e4514ee12947108d310452338c1aa8695032e03e203ac49512e6201460a8c2d185606f451584d31096149440880751ddd127e0ea8b3506ea0db424f8ce68ae730a425e8c248ac7170c4fe8e348ab71c340818dee89230a6c248454188c2092a252c5a102f6134c2a98525094914b601686451701149624b852480431ddc0108a768a2b239c46d92250bdd140e2a98c5a89ef1dec26087b08927125424944f58ef63082111d32317c9065e0cb822289bb1bbc71b44a18ef62dd2249c70d18a112163868c6c86df1184a5d83218a2a12aa0cbc0c703e60a02016c197005a35b216fc7e10641065e0168197037601dc6084197805a12140cb4249a91e0b7c12a4197892600b41b781bb1bae17040cb8c111bca37446ee835f092a167c25c86691bb1065e0e794a51826301c06383f2811709240cb877902361624045449386de06840168492864301f42db89d306421b5c3ab877512ba1d3a249c1bb182112462e186ed0d7e5172242c7d71bc9119e2b283f4873b0e6c1ce402d805a0dbc208846288031004044855a88c706ec5fe440f91d62992159c6ef241d06b62e185c118a900b61b7802d0796177403b8e3b02624da49bc858b07a603640a48abb08420aec13c87d1035a243c3e181bb179d06b601580c7035a06ec158ca29009e0e9c5f38c6d13ba318c6298c2104521bbc26088bf0d4e21ec43c88750afe1604231846511b6252441084b324261cdc15882b30c6a103a15dc6730575091614c88f483cb052448780fa835b0a644608ccc81ab4de40a483cb0bba162c03cc64f01f5013e2df8624805b0dbc1e7802d099609148fd8443005a09148fd83cf0bc2170c0dd87f518da013c964870d1346311c62d8977098e239c2f785510aa60fd4631402d848a0e6c36c802d00f21f4474880d5014206b203cc24523f6110c54b91fb00f210540f281bb188e308462d8c6314de314a22dc38505321982122d497048a11263eb8442848b525c1228443837631c2122c5c3292e06ec5f38c53053208a43798244872f1dec26084a483cb0e5c0ea8b35015607946a0441b8d621dba20ccf6d1d41105605983970db60352208d23d28be02a404f81ac87eb075409583db82a605c21cec7732592198c3fa436f86de2db21bfc8cb113d0dbea4b889e86d735642ac8d3e86cf1f44333849b09950d1e2d089ac864b1dec081836b01390036352800c860f02cc36d848e85d7053c999408783060f2c062807d26d2021c9bc41e992aa093c327409383d2024a130c14b0fb5097e06888be83df08c40f7425186de4d4a11cc36f021d021e0438324846308c42218a86846310f4224844b20d107be49c908483bf004c50041a788ba4cc44d940518c020ddc928402d81560c1a00ac051002a1b649ef8051002a0e7c01687ef06621c444e783e880a715a420d402d80a20054029802d1a0d035612f826103ca0ddc1188421035e06ac2c680dd15762762016c6d90f22)) (q (ReplayFast.packedGroup 6 0x78e52f8e371c82394469d8e4709821bbc14d85530bde145448c8951107a1cdc3b386b7011a499a07bca5f005a0e2c0bd81e301ee529459a80c7074607d40ea87b712e220f410093a90ecd07d652f8e371be6394469d84c1055a1bbc14d822905c903de0f180ed03ea078c52f817b03f625c44ba883d10f208043b3808d01ee031c1088d371a5e130433389fc842322b432c8dee840334c44568dea83f7297c2ad82670ea107d652f838b02f638dc7208df31ca234ec72383ad055a130437782290aa617bc48b8fef1149078e1c5817b1b1635bc6868d831b02361c3cb88d7055a130437586f712e225d441e881b129a1d9c120823f0e6d01ae102802100d60b7c9b49379026238ec06380d9084219840f1846717d9078e01581d397fa09141584121a58617ba057c5bf0ae901ae102806b2466529ca5681510b1e031c05786d7091502be0d680af144230ac6148c3317da30b42a989fc815f06b405783ab029a25d44bb887911ce048491b85510bde0f4c0f1824503a5078e628865917b9074e37984c1044504865df8bcd0cb22ef2057c1ad18ba31545f48c6f17fe319411484c1053e0e9c3778553082209fa035c1ad040a00b4057806b17ae30a460a8c3317da125437983b112e225d445688071782160407c80c70c1212d42b98407299901ae102806b01f2031c0908bfd05322f9a090cafd035a00b45fe812117aa0fbc60c412187060cec1ef80f3916648a409040cf977e0a645de406b805a0e0c57e8c5517d227946118bff04520ab419d829907be22cc45a8875120603e407d80c701ba24bc046864f04f6116c07e81f5006201ac2328210815f00b40578c4b18b22f7c6158c5d18362fd424a829f070a2bf419d88b8815f06b40578a2117ae30a46198c2f17da27f411486eb0536154c00f8187185902be0d6802d15fa074c0a6897512ee25e443c894d11ce202c057824501e502be1c183df06762fac70c8bd518321bb416a84c105b608a40578739019e4b040fd41d3805a0e0c57e81ad18aa2fa46378c2317fe130414f833b07be22cc45b887511ce0b542f780c70aa65294632414d892628345f940218042166c91e8b490042166c91e859f0b42311c161814d005a074c0f1933f0042166c91e861483c700842cd923d079e04aa0e9c2c3029a00b40e98415071e0d4c9da848483a700842cd923d068d0536010859b247a1684a2c8c3100425164102859b247a04ae0dc8988822f103c2e740218586045c01681d90041045ea4b8117029a2622072cbb303763262071cbb90376327a010d49701ca053401082c3128200b409883c7166a2704381830112ce0bbc460820125450086161814d128200b4071814d01ca074c1cd82c3128200b41e38b351742008409541d38586250401683c7166a154449f818d825e1dcc287412b829a0e6c2df82c3128200b41e385e10256040c4bb88e70bde074c36b81e3073a04dc0c641e393c206ba0e9c89f033d06360818973100a02745cf412b96de06ec58e40e5822e0b0c253814d01ca525c4a0896726d227041aa849f03c60bbc09593790bba0f243b6877105fe0c0490b81d3031a0882072d49701c90ade2b4918081cb05344a080e501c70adca5383490c0a0544071847281cb0534072896687372cb40dd8b8281cb05344a083c7166a1e3c2838ba10bc21fd4132839b259224fc27b80e50a3a0084901857102d2109c87390a7005e16dc95d86cd145a194c100892b22a9008601081bb09e914765d089630a3a17ba072c355078e06ac07180e508e513de27b8ba68993170c264857f8dee32ba2a0c10318350536322814c89ef2dd45cd8ba90a9a13da1cbcba516ea2e6c1cb8ba8829b0cc499f811706a60b0ca2c80a9029a144c2a89235141d05361619459015216fc0a68117198a330413384c992ee239c2a085ee890b0b0c0548513025e15fa1a2cc7104fa308208bd497022e4cfc4d0427d827e0c9208bd49713420d4c08b9497036e316c1619459029a0cc433a94970ce606dc264848512e625d4402887918da08a41d981b70b8a0a6c376801f034a09f404e81f30eee1dec1a28c208993525c2644675858651640544673836e525c5f34117822e0dd42a1466987622932333cd310aa634ca330c50318c518ee6af85531ab115ee4ea89e10ff50bb62b48f6908ad074e1cd85dd078e15ec0e982ec893f038c072849e8c6f24cc08189ca8a67190493c85328a3b245c914851c8c2b1684618459781f203ec06f864e8ac7130470c42cd8c26185416645078b86141a252c77709490a4634786930c350a36201828d05210bb61e38183272a26ac17644df89be151a146c28d24ae495433a8236802f019400b40f599821f6465040a98b2e0cc40288597099a00b465b81b7174202a407a8c62815332dc0db8353292e081c5f08c6114623194114829b154e3132028c597099a00b40288331015113260db8c70894f00b459f40a9894e06dc264933f06a602a45188c71124e314a264c4a7036e0ecc05a933f292e28f45948b1b09222cb2253c353071e13241f583e3094e320a264cc8906a6081c51d8cc5076a12446604127876a1242028c597099a13240db80511672311c1a980a9172501460db80510fa251841df8127250e28c2028c1b7267e0144a4b8c4680a3158c94381b706a618dc0288be68c6f4a1c0db8c710926) (q (ReplayFast.packedGroup 6 0x6540ae8ba902822e840168b930b7e266c0c3419580ea021c0358a2302ba07ec0358a2300ea021c0ae86b3040105760ae81bb00420e6c5a98b6b16ee170c3bf883d1232067c2f74087965601d60358a2300ea284c9b48e3b01b207cc0fa81bb010e050c71c40879cf24de40a481310b7e050c016838b02f64de409b9369018e17740c180211a62360c6f58e2f012e098c15683ad1c7a1f840948087018a01f423586e50eee51544ad859911c2238c3d0883d106222640ca902105a20c4a0fac1f300ea284c016813100d631045ef8bf51836312c0fa8143185507d61d6822907124da406382990676292c44a87e118b107ce03a9369018e284c71d806b144607cc0dd81f51cfe050c0168d331b0a38c43bf85c11076098c46f8e4312b61f8417d41f5a6f24da409b80c70b7e07d407981431c6907d60a18e2c83e701d4509802d1c7604c40358a2303e62fdc60e8c4317c231340fa8143185907d61c483ad04524da406382990676292c44a87e118c107ce0579379026e4da40638c4718a603ce2a984b908c217bc48b88df11f612c424c809c80eb01ac03a80f3037607cc0fa821502823a9210ace271c72529432f80c71b060fcc71741f59c82050475341f381e606ec03a806b14463ac473c81f303ea17a40ec8e8f03ea16fc2308dad092a1bcc19041f583b207d46a58d9d071a1df474641f58b7e12e44fe85ef122e246491488df042a1df46d541f382f600846e38d31012e38bc0f9855103ea360c1f982c9018e529c6f541f587162a0c3ca81371bd60ab4081872112e20ce441e82c483e716fc25c89fd0bde360c48b87952452289a079c07500d6288c6208c5d03e603cc62b41f3a94a197c0638bf507e6312a079c0f31895049e14c8123867607fa079c4b90a06170c4fe85ef17ea245c3ca92290a8101d60358a2301e606ec03a81410a0e048c0f981f5044608fc0ec81410efa18ec6d981271d6d08fe0a08e7e844705040ec8223047e1df418a423f8bde246441e877f1a9a27f468842239b2a39b44fe84c10efa39f20fac1410a0e35847408e970efe12e441e8919140a17ba0f9c02102823772091c1410a0e03dc0ec8123030e1df490841878f2e0454269855302f617bc48b8919115220f43ee876709fa11c46cc89fd1ce1048e07b85530282141c09189190bde061c26384b90efa3a7a0c3ce7309821df47444123907a3a2c3bf8d6881ef0764016407580ea394c3cb85c3024603dc090d4a7295a031c7148d8507e638c207bc021024205ec0c381f31a5e34cc07b8d0c83e7235c3cb877f107648a459e89991bd228646c041879c4a379c6968d7f05061252091c021024205ec32f8e291a6638c404b877f0972118441d8841107a22a446c8919121a139c2f74121805a197c6e440759ca604840108075022a1e5c26985530b7e05ec0918187143e389469782770efd061e2f789fd12323894697883d0efd048e6bf8d0d153a3602090c02100ea1e5c2df8a830f2a04dc1928de71bd22a7468f40758b7e00b43ca8dc500ea36fa079c06b004203cc0908151069a4ed407d800b02dd04860358a2301e607640a0812118ca310c5fb823f189904860d6855318e21ac44bb88e70bde1df408b40f380d6288c0ec80f3294e52b4063812118ca310c5fb83f318990486a5380c7246616f42a98c7103ea04840918c5301cf08a437983f301ce0a64613412382462fc2090c55305b903ce0358a2303b2048401081f318e22ff40c380f3182e08fc60c418797ba2f6c5f080f7830e0fca079c0f3044603dc11fcaa307e507d65ee8bdb14e62f4a07bc0f71851048601081f30aa616fc09086b112ee25e4473880b0bde07d45ee84b917b507d61c48223097230a45f981f51831088e1c48bf1184e305c0fac29906764b72090cc4917d2308c6198c5517fe0cec25c8121141507ce603802d1826197c3ca8c0d181229bc600406b868e01ac0f981f50376050c5c0415d837605ec0108553174252b40a0865f16de0e6c5a98b6b16c222b44b8815c83eb07d40f9806b03762ce45c041f580d607d45cf422189821bac3d841f583e601ac0fa8395276a01ac0f981f5040305041cb8ba083eb06ec5c041f3965601ae06a806b03e6050428381f502f6081401685b716720e540fd87f904023ac41118267044225c431d88ad1c11088e6ab8e8d1c0e0b24751422184ce25dc47385ef098233ea100c507071605ec1008553140a18ec75b8af11c210806283817b1a160ed4100896f0f6e25c44bb88e70bde08842608e0f115a3572110cd4d115a37f2100c4d30402084413381031c0108464b8883d29761d9c22f808d091908064fe80750ac507d606a8205028207ec6d68dbd0a0e36cc6bd80751b4907ce03583bd03e607d42ee93790b16052403c41f58282081459c83950cc21fe40fa81fb872a4ed20fac0af17a2106c4bb88e70bde314c2608c6c83e708145fe41e384520a6453380e681ef0cec505406b840a00b4010806b037603dc16f9369026238ec0638d891be20ab402740f781ee1b5c0f189e12465078e0168d891ca634e471a817b092a25c44568df080eb01d408140f794be05ec01680f72466529ca5681510786163c0638d8903c61e5c1da81d50f6e25c44b9897512ee201443c88e703ea08a4418865905020aac7218e331c7a07cc252833683eb199c69b84171a5d) (ReplayFast.packedGroup 6 0x35ea073c15f0246029c0498047048607640ce94a7029e30a40638bd701ce2fb20cecbeb17aa305c60a8195876a12443be8e1882bf048c05381bb008e090c0af8be717fa078c610415f8f2a3082091c0a7008e048c70d814f869a277a091c14f1ca5029e049804702a6090c09180a70762057c0dd81d91c8a39fc02381531abe36cc3be84911d6d057e1d8819d17c2310c5fb81f5092230b43be8c60814f048c17a8093008e054c05381951ac23a04723877d03b225bc75c8315037a27e40af827482a7529406e80d91376054a0cec1b318c5065609182f50126011c0dd80a682a7054c2b28170814f090c0c18c650bb62cd40a9856509b2529405385b3063a0db42cc80d9033a4acc3d54123812606540cf81e902f607640f985a1020625d440389710b7e08046a38d5302463452100c02d0b4205ec46a88ad1b4a366425c84610efa025c24186bf1b7507ce0168e351b120b2469c41e9833e07640238243032a30c401682f50a261e3c1ca877d0ff203b41118bbe833f08040cac093008e090c01083a5029e1dec081897312ea06ec44c8807032a00b4156833b0622067c5e9838303fe09bc1368bdd12b62f6a0cfc385024e2ff20cac1bb0ef62a0c09b890b1821053e0dd8047048631c2091c6f314e612e42df836e8127011c0108123008b16c491994a708a605441b2858f01b207a41278093005226ec0224123808e06840ca814f0efa0cb409181f51c89048e023814f065a141c3be8205005a06840918e53076a29dc3da89711be230c40bd88ad1a71048e0d0819f03e6081401683830342048c14c81bb17cd067e0dd81a118e1053e0238205005a06842f080ed033e085411c83b5029e05041ca896f0ff22cf44b88bc902f638444568d5e829f1fd40a7821e847308e40a083950ff2341211cc7f5029e391a10ac19f040a03b401681a10bc2144c3c78215043e0e543fc8cdf0447088c0bd810312e222b4666422398da1dec376901507322ef210fc78f0fea0d9a10ac19f0403394c1ca81fb8ff2342a0cfc047040a00b40d085e1079e1fd40cf814f03eb06ec631414f8b62060c0a7419f8886067c0f9c1bb1841067e1c18123037609120cac205033e1df46c482050329067e02382050bc206540cf81f3028236ca0f9c5b1030636143fa814e837b362c0a08db4833f081407685130f1e36f46bd82050ef636ec6d284c10dd647f20cac1a108c5053e2ed8b3502a6159426c854726561a041b68679094504165fb81bb1b09029e26c820e80df05ec164406b8706048a023c06b00ee01bc0238b9e80df01ac02380a713b652945d0810500de154c2e1859d16d22e4c5398b9a820b01ac023865f1742134c2a980a700de170c2ce80212902058441c8105032a23c43ee813702d248a447d89190a4e17bc20384550c6d029e035819f109a01bc023802129024984119811b014e02dc210814f1742176c0a094a5295a031c02f8061037a170c5b08b5316f208a4379801f16862d4410f821d0d1a05b426f41bd80d6011c037814f17422cd41d194ad294a05044269261014e1084a40811b016e067c016838303e615440de41f380c20e8401094890a960ce43bb8d8d12f2202c1ef8b510f26198a0dec06b008e01bc0a78ba1166a0e8ca40811b24c202dca528061295a05042ed884d014e108408883a1033e170c2ce8021037a17bc0f986d70cc61e4c2bd41f38bc21fd45a882b7152106f62ce8917123248a43ee8d8d167a1ddc2a784d109fe1d94331854c829f053c0cf8b81167227a42a985c30b3a2e6c4fe8b68829f170c0cf802d24c20234a40811117362da45ae814f0de60a641148b751142007a0cfc84d032a05242348420832b0f1c25781af023620042c68238820b0f1c0c194810b76058493088390742044408d813b09fe08d43b28381028a259439f86e280df2ea4023c06b039e06842838125020a011c0378195077a0e4c40081610b7214ac1754195925a29c46c18e2714e638ba037ceb1008f1674082806b024a00b40e78507034206240d180212902058493082330236027c4f585390a561084023878f03564ccc1d1892d032a07d40fd8e5314ee1ed40de897112ee212c45688e710223bbc7bc8fcf0bde110403741959b0a07cc6b7410580d6073c0d08125032a36b41e7802d0a0e00842f0948124c20ba4088808d020a067c100863b1a9629d46a14201829e38220cfcd5b029e382a0cac06b039e085431d82010b3a0f3c092802d0a0e068401085e1290249841748111011a04140cf81951abe1dec6a98a6d1a8d06566aa81951a91085610083cf00d6049401681cf0a0e068401085e1290249841748111011a04140a78e110b3a154c70d8e0314e637ea100c3cf00d6049401681cf0a0e068401085e1290249841748111011a04146d9859d0aa636646d281951af507ee69d8d2f14e634b20facdf31bd229cc6f341f39b1636045378d7e833f34ac6918a731a41065625c85ef1232223446a86f91541053e114829907060cec1298a0b154222d43b2890309522592092c5e7150603842c2858f029e052431389ed024a00a20aec3a707562ffa079c34f278d021e6198103182901d619d8c2080d701d4035815d010e06ec0a18b7a80d705749bc813726d2031c71d807500d6288c04381bb1742050c2df8b7701e62de20aec075173e01d40358a23010e))))) (q (q (q (ReplayFast.packedGroup 6 0x3242a8855303a603e402980fb01060d5c68141d3819215640158aac827303e407d81390105050e07d808301f1027e09080c90aa200ac07c80fb01060d5c63a40838c6a05da034c39324da0604126948102c2498455c80530236027c3138143069a0d5c0b383e10dc60e040418a53051a116403486710c55050ea40811b24c2189c119817500c6019422c821d0c560abca55896482730d5c68040cb8056320a064c139024200ac010839502862ce435987ef1192032c9da83eb0e220c5c1d181d3290250ec0a2816d02ce1d943c990ff0416263c8e19135212e480c01e80c883a7069c10f81d31951069e1008c9482870484761802102420e540d3814329020444930808d027249b402981e90b8a05f4015897d03ea0edc10a82111d5e07cc7334211a4da07d44be8211044207cc680946f1b590886677946f1b2508563cb838902425204010926d03020e540158e8728da0fec1088dfb0dc617bc6cc82ad122e0eec1bc41f59d623a2c0f98e6a83d349b40f48dd08287069c11181a7068e06dc09081f517fa050c62941f5872a51bc5e741a7824204e401581a724da52049308111011a014c0fa8ca8834f04e4090802b034e17643f28629219e32a45dd8cc1071a323a0d3c02b02420e5409c81a70ba20d340ac930108260832108c5c303962ab2106ccc51982323c1958ca4834f00840158121192a0e241ca8cc51776330464b85c302f60ab417c8c8f02a351bc6414139834e04840158021072a04e435987ef1192032c9da83eb0e220c5c1d1878f02a25204a1d814502da059c3b294ab238644d4901909721fe083401e80c9131d0546010815103a606dc10841d3977632d46628c8f145e325a0a8cc95036e054209cc021005604840d382150466074c1268acf0272088475b8121004209347608eaf04fa51b470c42218712498404683950b3e1afc2638a49148217bc4bb891911aa0954a3682211a0651bc6d94221844238240818eb084430e54110946f1b490886685827d19bd04e66f1948124c227ac046824d0b3e1afc2638a410bde25dc48c88d504aa374c6f28dd904fa04e416d8dc30eee13341a688d083a7330465b948124c227ac046824d0d7e131c5208977198a040c0e94215842a0884111c1b718d908860d381b702420e54110820706ae2f3a110c21118e20d341db849126022ff210ac1a70056008464a8cb70b7e167c6608bbb196a131c63c877e834f069c015812124da0854a368223044239e2111d26d1cfd08860908021049a49b4745827d1bf508569368ca8834f048401581a71672311c0db8ca8834f04841ca81a7042a081c1ab821f836e2f3a10ac1b7276a084662d834518c508060db8c10834f04841ca802b004232a464a8cb5196e33045dd85b7034e331410383571905069e26982110a3e040c6479159192d067e6228c171892310c1cc8bf082a3304c6058c0d04fa3002090c151024234e20cece3f07fa388a090c151170206740cf8151024200ac1af948124c2014c088808d04022ab20cec151033a38b20cfc151033a38b40cf8151033a048401585e106be5204930892d022202340d387e11c7e05143b2943b0d6e3914102c59f09a613fc47b88d914c1067e0ce81511c5a00ac0a8812106be4984046819d125a067c50e859f0bde246446a859f1c9e1afc7378e34840307cc71f419f8b7e171464e4151837205440dc819f00562cfa0cfc1b9033d07a66ec81f31b9d067e090948124c2067c046811106be07a4015805303eb32d40f98ca480a75204930805313d507ce2cf84c307fa15640f989190bde15e42bb898483e723543ee857c83d300ac0ce81b91951067e090835f0372067a0e9cc832926325a0cfc02b033a067c6548a0f196e067401587cd024200841198a3324c202341d085bf192a07a43f0943b028a1adca5582cb03a507a62df85ef1242202c48d894d070a330414f86bf0e7629240f1867f191e320c0de8c9683c70e9459841d38bde290448c887111aa523c36a419f833e04841af81d3033a00ac09085e1034f498404f948102360e842dd81810bbe069c3d5921908d64e942cc41a7a902498408d85bb030206442cc84e30c3e1d640a2874301f2069c176857083a704841af819d024200842f082e8837b0d3c52c41b3888241fa0cec19d170206740cfc02b036106766028120826b05d40b7856d026906561db890882bf0a142cb40e781ce3ada0a8c02b1911050e1d9829b0286293c12f414f8efe0ffc13a41438b82105a091c02b00423252090c1210056160a090c02b0255029e0538c91036e300a06ac135030a0d02053c1b903762eba049c1af008f0ab419d8ad2805700ac1af8046805700ac04981bb17020ef42a18357169d024e0158b2a809f155c3bd82208057024c06a8131008e0c7c0238243012604c40158143184206ec6f8402b8126284c023824302a64da406c9379084200ac01680c7026204840a182ad014e013a090c0470486054c0498a1326d203649bc84210056031c0988143014e3622073c5571ccd035606a8092814f06ec0e940938126011c0a980a701ce057c0ec8123029e048472341239bf237b47098d251aea1df41da84911c1d039e0538093008e16fc091815f01ce16840ec8195294e114c0a8814f01b226ec0b885510ada0a542f78917245238d424a8d88832b37ec6f88d29032a) (ReplayFast.packedGroup 6 0x840dd8d88802f0e441df83e325162d5467893791c760da400b816b08b1018e09b8116809f05c4027801100c60efc9458cee82e300840db804f00c600441df928b07220f8c678869f19064de42fb816b128d018e031804e829b00ac64a4063802200840578086809f018c008804f155a0e443fc8cee80c7013c01081bb1c45013e0108011009e23740b88011009e237403180210bc205345aa81b71982325c0ca8559011e32d20cac021002206dc46e85a109910536008804f01cf23740438020809f0084008814d009e039c0b8c1b71989039e1c881fa809f00840db802100c60534008804f0b4208342a885570ab232dc65a84d90b66320c285850906ae1c44096879907ee4f12027c5c300222d541c880210b4205043fc804f01ce072c2ab8d0281cf170c74e80e70979013e6dd8da51af6013c6d9414d804205340dd8e52829b00840438063004206ec2e180210b423624727814d0395056e0dd8020829b065c0a9893080c700441838021036e06ec03188dd0d663282031c01105ae00840318087836e2b5a031c021037616843be8a5f052a021c4988062810f00840dd877d052a297c2d08087032e018e53485ee80bf12b45e2895a804300448fd8020804b0e7c36c81290fc20dcc3d2874b0e9e161432486ff0d2a26ac30d86f50eae0ddc3e54021802203ec0598c470022009407d80a10156017c678847d0041017e07c80c718a631c41f98bfd00c60534008802500be03e4063815d1852118425c815a82bb03e406f88c701f602ac529822f07222d5447283bb123e057438087410702165408482ed02e105761dd822f12fe0d0c288868b08ad056e6198bb1076e18243728a6b0d2a2f02031c063029b004407c80c711ba314c63883f317f9045e2b683d481930d5455d87c080bf017c012801119e20084057d36926f203740f2405f80224f4462380af179e017c008891f0041017e02f80af987600940088307188e31c4057801111ba314c2cf863117f902be356808713ed018e0dc8bba80bf2ff46388c53124e2eea012c01123f631b4008802500c6017c76191fb015e022e0458bfc815f00449e889b48117314c1938c7080c7009402f80630022444419c822f0c0247ec7618b55022e022c623408f845e18041dd839128de481ca2c8ec316aa16cc0f086b70f32000441282930192036c06f879b137614342ef408b98a6308463886f708c20ebc1568973032a226406381a5061e34f2031c01128b247ec608405f8022009402f93d123f6311c5dd8011004a47ec7618bfd18a6018c06380698c5a4cca031c3f318e1017e8fd8ec316aa056c5dd4025804a47ec0084025986204ac008808b186200440458c6d0022022c0128e3b26d2031c09888dd0056017c057807507062ff414e92dd1166237c4cf405f8022022c034402583a60044045811711ba00ac0d6802518a231bc5fd8c4508c2053437983f30b3e25cc4ba80c714e6226440394a7294a12ac70c8c610a32145c48540258022237404580ed03a6045c01585e100d21fd4031805f004a054c63140258022022c0d6859f0bde23740ae866118a65294063802503cd018e2f087f50b3e004404581ad11ba018c2f7850318e22ff41cf85b3011d018e008808b035a2374015891700c648a446f94a7029a031c62a881917fd079e5ff8a4d17e5041690f813480bf06b448b805f245252b43b7810483c70a7403541d388da004405c8068833f171c1e241858faa079a0a8c51314ed021e2ed8086826b0e0c0f141238c1a0b7a090c551046104363f082ca81e3132c32d40cb830a2602054c2c30151032608682c0817f0e7c40a409f830a1382043c565132901a604381bb00d238b2043cc4700d34f44008405f9242202c48b922900be05341338bec80bf017c61940639242202c48b9229010e1ac402fc38317fe308c14e81e280572374016402193262eea008c011005600840db8c8880430044090806902e62f9a008c05f036e0042009c0bf00090046008812100d205cc595401180be06dc008812128e20484031806880230484761809f02420d5c02f806902e600ac01083950b66150c1a593010746004400980f1036e31b406480cb18e103c62b284d902ee407c28440cb82fa067c2488bfc8193304c2668491180d027e090805f00d206dc031c173179d017e090805f00561fbc3888c8280bf032c09087110fca027a008c225043a19c4949801d0022018c02f813501e21a5c2448ad880270e5424481f1002600440208b32813f027c090839500d2048c1c48173005633046628bbb191e170c0bd82f9055a325c1a58c82813f04841ca802b02a101a604f8d5900d2032404f81211d861acc59c8d471a2a35a44938d5280d301a404f8b5c80d3027c6b380210242027c0e981e90aa201a41b541e983d2074c0909261011a5204088926d072603242e2859d013e00846a384c703e617bc69f891700d248a40b68267260234520f4c1d302420084126809f1ad1074e06481b7013e2f9a064c02b1912027e04f812101920666a388b4e8193027c5d280210242027c064802b2902498459f8b6d023606640e98357040e0d5c1c485c502fa2ea45b483b709220be45c982ab055a02dc5ba815507724f9a0e9c09f169d0666090809f072a51bc5a74139836e2cfa064c09f0056066204fc1210192154409c8121013e)) (q (ReplayFast.packedGroup 6 0x197c0434027804a006c2168e450bc203c472980271862160c0bd8b35294a054c32f94ad1c6a0db41bb80c71c7e36246f886f312b6238441e88ad0ece29740469280804f17b42f58025003610b472287d1028a50ec1af805324c252043b286b71c7e067404681110191006e01380350fb2006c0dd8c0518d9009e00d80350fb2009475b87d11c7600b40134035806a30140128e451c76160a01ac01b004a391471d87d10b0600b68fd8ab8803700b401287d10036048c414812a803704a40dd81b9006a176400d8e3b131100d665b88cb18c500b63e88035005a04a431189d30dae0db441f86aa806b1f440168e3b0bb204a42c1801b828a006ca1d402d804a3912013c1b901c5001e1e68006804b1f442f08025004e00b486780f0805b009c01687d1219d00b60138035142600b43ec8582805b00940138a1301ea00d41114027808a00b43e987d1004e1c4468540459d86009a016c0270fa2219c0228025006a28c4028802d00bd01460128045006a28c4028805f836e28ea028c025008a36ec70c8027006a28c40bd87d10f9e3a7452d82c91d8101163e88025008a06dc13c8cc0808b009401a8c6c804f009401a85bf0fa217ac2f680270fb21f5c0dd81b901c631bc016807d018a4da49bc81310eee1b94063813718a23864047890a804f00d42c180250bc21f4413c80f0804b00943598025004e33c416b40278fa200946d180250fa2219c012877d1d8600d40d38035004e05f40db8bfd17ce31c462982c91841009e6448bbb198a32bc647806f192d009601280350892009c1618035186203dc0434027804a00d4224802500a2009c2b680351862144c2f585ed010e339c1b2878f012e47b2013c0251c4600d461887d100a216cc74885130bda021c02f849b008a0db471a878f012e018c013409782a2394a031c41f03ae01840d5405f806a009461887d100a216cc7488a5d085a025c04385ed1c46144c07d80f90a92020406380e11c6a107c061805f0812459c02088e1000a23545034051806a144c028892d1c7e30c426987d10b6e1b5c3d18035010e07643b2806312d623e44228767011a123a028c0250fa2014404e8a5d073e3aa436c942b29561d2c3a786950e121c4a04ec035004a30c471f842d0b7e394c3cb8dcb153a38d2028c035004a30c40bd8e3f09a6144c496842d135216fc2f085711c46027452e80511b95027671f8e2307fa1f4475487651f8a13ec47889e31c69018e01680a680a304541fe8ce50efd009601281b9004a06dc01a8c30804b00d43e885eb0bda00941ee81bb07a22624237813102462a3c18f8050804b00940918ca0804b1f44012806308de3282012c5e50bd600d42df85130fa2178454783731d5203940128ca9176216cc3b284610ae22ab40bd8c9b07fa134c7e2895e80c7018c0988ca080c7018c18f8ca080c700d43e88c31013a326415d8062813b00d431085ed0bd61f4469c8e3f1c5a26243bf807d018a4da49bc883b0eee1b9406381370cb901462df807d018a00b49b493790eee1b94063813700a2312c5ee8bf3013a2a549914051a6f204dc9b480c7018a1b9403e8777011e242c5ea8c1717d608a42308050811f226c44e880711fe14a2031ce25193234bc7178dc500fa4de43bf8777026e29e201ac03523f630143e88ab8806b1f44a1d81450a261784414803507ce1df40344035806a068c04787d128761b1c4148063028900d6047803501ce1f5c66287d72902046c0889261011a05843e8882928761adc0a28765005a14e40578d7d1b36295c6d340af8fae1f440a288290b763a44a1d86b70eca10b470d948102224984046833b154202bc4488a031aa9039e65094810236058429580f881931404240408f86be023a057c38324c25204046811109d5023e3e8882928761adc0a2876524c252040468111011e06e47168513125a081471f408fa902044401a87d12876498404688cb0b763a4441486b7028a1d94654808f1912323c1248cae811f144c50782051935014606293690dca29ea01ac0510fa200d40ab8c05157100d61d080350e060434336874c80d3177c363801a80a301443e8943b0d8e0e8424d8145024a018e28985e10bbe006e1af94970c9a16ec0c08775259a11ac00d80230b7101463e88cb90995013e0ea84dc8057235c6c583ad1be5005e01580168043008c06440178022005c46e804f00a232bc9e88ca908c20084a2c814d07162d5464b82ad02ba330490d9111067216840bd85e11d86023c6628cb50f2e15fc0ca811512e2223444484e905b1014600880e7002f005c015c1b70041005e02780210b42004405793d1002e00ac266814d243632bc654922306a6014425c83bf104e331450789fc802f004402780af00c60efc00b928b1905018e010838b0022013c05793d116aa16840bd817100c6045c9088069195e325c6548cc50c4a330415683ad14e611843cb849507e615444b889751036201c4a6826909561ce4203867f08b101a600893d107221fe403480c71a1633fc1f98cf6822f004416b80ae80c705c4008804f015e4f445aa8391004216846de8c8f1b4a35ec6cc8141077a01a415684b91b660f8c06c80dd030e0ce46d680630e4102be08b801102b602bc65041178bc2045c0ad8e531c6a065c3fa80ed23fe393a0cbc01101f20c1c06383f31c5905c62e08a10822f) (q (ReplayFast.packedGroup 6 0x325204dcde31bba1eb44e290eb11ba074420f878f0a5a35b40768dcf1bae1bb44884009802200542d68009013615ac13581931d163aec7608c71013a3a841c190eb11ba074409e8afd1c3636f473587d106760a7437783df07ca18ba04dc011002a16b40448c71013602760da8cc481373b0475d89c511ba074420f80ed1b7a39ac75084190117102425f91d2811300441cf80150c060e7c2d687e30f521e9c36794ab07da1b9c07540098112026c0528011002a15ac13583ab013a1f54053808b036a314c6238a4d018e002403acc2100ea0d72045c7d50f5a022a053c7d5075632bc6548aa31499026e04d80a5996e06d4631409b813a00443ea87ad002a029404d80a7155a15bc135808b836a022c623409b814a02a419d81b51842026c5e740a98faa0d740da8c2101361c5a053c7d5036a2ff462991e10dda03444ba8807033d02963ea85c907561e5c65a8bbb195e134c2d2817b263625c4444846127a232a204eccc1036a31b2044c011075600542d689c521d623740e880891d6e36cc74a8e110faa0a74082931a8113107c3d6878f01261f549e8808881271eb4076878f1cce38646dd8e9d201a2492044c7ad01da0eac0448093013a380c0f18da4813b1bac98d840912ea478c403877b0c5e37ea049cdf503c6364a044ce871cce38646dd83631d39021668e8011010e005404280891ad2023e00880150eaa0ad2044c75521d602246af8d671a52078c68a40898faa359a043c011002a4ddc4db8085991206d45f34073a90632ba034c1ef024201a45438441237d01a62268a9880bf0044732401b800e2e844b08052800f001c61c8052800f2db4003801b0fa232e4029801b0fa201cc034807704e6001c385835f290249840a2943b1052044404687650d6e2e045d48085192e32d46578ca500be2a82042c797173e2e4c5c58b9b09a6168c559407797022ea43ea8ba480d3001c029801b0fa201a2039c01b0fa2014c2d78b3680d30f040c083a106be52040b081452876046c3268775057e4ac411a80290bfa05b4302401b80a6001c00d88af07761fc4a3494468037014c00380691676006c5c0807316ea2ea459f85d7078e024a039c007167601ca00dc06900a6001c1e0801a80df1d7c380878a803716bc0c083a106be4ddc00d87ed153614840a2819b287501a6034806f00a62e04003870b167e01ce5ba847f175101be1af806900a601bc930806900a608cc0398b4e80df001c28990d500de2d3a039c0070a260a141a78073016e1814468881f037901ce00381fd050a0e841e085af0a2606041948a9b02762ae414b92b1010a01cc271859901e6076c2f8925508aa4cb40de406f8782203c897806e80d3521402940638e060f240fe834f17b20cbc14787870da608da00bc1fd0ec5001e0298c3916da2da400380530bae16bc00b83a12902006c9bb860b065223f200bc053000e005c3e88a3e802f005c029800721d6144c03b878f00a203b40318b7500d6019e14e8ba480c72e9c5ce80690565005e00380530f0a2e02003cb6900a616bc0038063058606040e6801b0fda4ddc1af9261028a50ec04681910c9a1adc3ba92cd0b7a2ea45c98b9b173e2d743cb84d3291e21cc59f817d00f5001e5b4806300a62cfc1af8007002e0514a1d87ad058652ac18c81851749005e3cb85cb02fa0e8411e808d074e0e0c3e88ba5053a099c4b8897910164b7400b8b5d01722e4c1938b9a800f52041d0823d079e06040338069028a50eca42800680d31f8c5d44067874228545d440639702009e02987f1004d014e0088ba280371fb44144017920619da008c0630376014c00d8011002e0d44033401780c6006c00b81bb1656027400d801706c2006c00b8011016a018c1e78133127e02e45218ba10b7e01a42f0897112ee1f7447385ef133a520442984d3011d019e031801b002e06c2031c0630112019c00d80110f7e006c00b8b4e80cf006c00b813880c7019c00d80870fde00441988062810f019c618801b014a0222033c09d00ce014e0298b2a80cf022400d801124c2520408d808702e6525c0b0818100d251b405383bb045e019c41240a780a6006c00880b517424ef452185c314fa006c08185fe814b0fc4008409d8036005c0348ba8811f0444a484087803602e40084069810e01a2044c01b002e2e02043cec300ee014c0f5406f869e09840528155293501a600d8ec3002e248a029c01b002d009633883328037014c012801b13e5014e034802500a501a600d819880c71f143888377017d017e92e88cc80a7006c48e405189422ea2012c02500361f44013c711169d0096012801b1701009600d87d106fe06c400dc7d100361c44013801b004a1f4466d94510151009e01394750035009e3e88027005a006c02881411d8628ec0db8a30805b30140164051803600947618914808b52ac9a1402780361acc013814105861f442f58cd5190606dc5e79481008a05b418d40458d663b0c4338173028a50ec93094810f2652ac4f5816702da152c4dc8061105a24da01ac0890b31009e013801b0efa00d459c87d10bc201440db804480a30514034943a808b00946314035804a32da013cec30037009c3eb801b004a3aec0dd81b918e2073c66240278bc2006c3e880f1004e126c1b68829186200947228b35010d009e01280271b96525c61880a91c8a) (ReplayFast.packedGroup 6 0x3b048068e1881cb08949fa821c81c30faca3483eb06ae1d542fe85670ade2a040708b3b0d3e038a070c3eb077617f42b7856b01f2031c2b3835715024a0c3aa80e101ca0cf433880e281cb2a041dd946107d20dc41f5828f0dca33bc5648d0101ca31dc08a8baa81cb337c681884924f9038e0458aac81c351ac00840d78c2e252a069c3bb28c903468c18719230903362d680108193464c8ca842f20bd02fe3d387a90a42261a05cc01100a502de34c8a7f0d3d02d62c393d4815f16b4545408b8116262c2c8860e8153409c815843f2059029e73a8df70ef639ea04bcda50dd636f204acc631c8a06d465b408b9316022c220842920f1022e8348435234901e66c38e33193e390c7288af91bdd01ae2c4934c80ab162497d404f8ba6159c282402b802201ac2b390eb0e2a010c54f804f00aa0a7403c878f138a1d54076802b083e025404587d5012e3a5428f8975129a1ce406b91e3086a428a04bc7d5097e1aa44b692128117159c75d808b1d4101ae38a8043153e013c02a829d00f2023c03c875501da45fc4e2807900d6107c3aa80ed22da10e482a40958e2a023e376841880f301e49b480d91c7617dc4e287550bae09e45b380950b5e17cc00f8abb02ee0d5434f8835011e45a4227916a811f10e421d917c80f34de40a489c500f1013e38a808f00d627148758a9f00aa1d540218715009e03b420f878f0122478c8e5842f214502569bc814926d20f2c0c1809508020c0204ac183242e5154185409194ee025c723406b8ace01aa042c4bf098a3892021c043290a017a021c05f00aa39ac67786ed0eaa1c5407680431cb901ae5c4820e808717343cb90eb153e01547118df5053a1f54354897112e625e4402880b026a373c61c8355187605ec0218b4d07ea48d472c8e631cc211842d188a2808705ec6fa85cd0aa215ac2b38e611cc61e3c26985a50ef614948fe402b938a43ac3aa871501da2a7c02a80431ca6013c0158e3500d6159c20f8e4514ee1e3c488406ba1d62a7c6f885d7169a38b41138e45294a083c0638587149a1f442fc4043810a3a844e290eb0eaa1c5407680550bae1bb40358b4d01222cd40a981cf07ea083c1ed836d06ee3a3c6298dd70b0e164c06a8e71029e00fc021825b1aa5024638a80ed0dda0a74701878f1d2a1dec8c5406b8ace380c3c7841f1d2a1dec03590a2810b27143aa871501da015437780850122159c75d841f0115024604280550dde0a744e287550e2a03b45a68e8b0122054c3748eb081233aec20f840920fa113c8ee408580aa1bbc4e2867f0eaa1c540768085097e159c20f91d30876422a042c6a912ea201c25f8055053a173437789c50eaa1c540768085083e251a042d4a5018e12cc21b917e80d710ec8f14055812a024404a87550e2a03b405489c521d6175c02a85ab03422a4c3fe94790fa2107c6d2878f0dd636cc269808b1ae22fbc3bd817b0b4a47f424b91e280ab029c3aa805521d635ea02ac0950eaa1c540768da500aa2a7c057405588c2173437584bb076202a42d181a30faa1aa4a418a4d12ea031c40394a509560154035824b02f605fc042882b01a501ae05489c50eaa344408085ad17ee07440358d90815f1bac25d83b101521d542eb80af1b0a159ca5280c7137e2932057c4610b9a168c7f5824a81531d545b38dac812b1c5404740918eaa36f2035c387079e1d5426283fd08c2169c0c4817b0152031c9b492eb026e529400f806b11a623c43f493cf012a024435b86b90d7a02bc3cb931b0dd617344b889751112072440384d509ae12ac205840d0c2102be6da85ad156e134c2aa8a5480d748a447d86a900d636d2054ca4d0eaa1c540478dbc814f1d546cc40a5800e2e8204ec7270e3e1c8c3979204802b110404e40118022005204ec011099d026e008855c812700443ef40898022157a042c011037d01ee00881c080eb00440e1407380223af2035c5c709a615542048526803f004400a8009a90a002400f8ebb18c637740bd81b5196e43ac3aa8e111b6622b414c88b5026a1f544db8eb6803f00241c28073138a43ac3aa85ad136e074403a801f1bca36f470d8ec1053201ac09a87d1027a2a4c758814f1d1501ae6de82291cd605ec45987f701da3a8420f841908123f7200fc17b0b5a07444db875521d6271403d801f0faa107c049401f8b921d541c2801f024e01ac14f8dba803f1d5487589c51c3235ec14f86ed04ce08a400f8971018e240c9758275029203346fd407b8b92270c1c28d6d1bc6370c14c82290faa1bb413382f903fe25d417b90e480eb0e146388c1118422ff463687d5024d01ce004807500f606d464a8cc50f2e17240428cc1053e1f540358c9700e632a40af8c8280f7002403a817b070a0ea403d8c95198a323c3cb85c9053208a40428cc10faa099c17c86b512e225e406389031016279ca46835a810b4c9c9ab856b195e32d41848a9d195101ee00481b500eb31c46088bbb00f62ff40428c6d0faa01d462994830136311a042d32726ae15ac2b78c531502316c61d830908120214623407b853208a403d8c6d0faa022203dc17d0b921e5c99393570ad6314c62d8309058e134c623887d00f5026e2cb8285179d02265578c52810f01849b9408587fa0fe2004c087010a002404d8de5002200540c9856b0111026e0088009002a16b4608809b036a)))) (q (q (ReplayFast.packedGroup 6 0x2c5c87d41138226470c8f78107212d044e08991bd01be41ca089c08300864242087c98d02c503ce017916322e2041c82840bf8b0a161c98885448137047400f4063a12203348ec401780c6005a044d07101924202037d1bb23ae0334847406da0fe0324846406586464962024d1290115005e00b80f300de044a019cc3519bd00be01780df0106412a017d04f00864582011c02f004601240ba402fa072008c8898065009243a401990d3207200bc02580232226443427880888067008c0348023222640e4019806581be0012019d039009243a4025802322264434019810f2232192403284e5011101961719039009243a4025802322261dd43ab93550136241c40b806c809340e402480232226443422a80428093008c8868005009242a423b80fb00a6015493b8b928093443405f911500ca40e401980232226010c0368049009a42e488389c9161e05da032c023222640e4886804300ca204c482809b0a2652a205fd0390046444c05f867f221a116408a885d21a6047c1449106823f19fc0b382250a22056420141158cfe008c81c9113017e116432b92b72235022603680891025043e27781ed118602264828088804704542b79039021e44540028023126a0cd410440238046047c887810f222a443431c8005022a048c88d8535010e4ec488b865509b5048e0879115221a18e408a86570a45047e087840701150456886810f222a043481c410fa0720014087910f01aa04462b780b8821f114481c8005020e4432062c9ff01f100d609e8034814304245c940078b5e001c8c48ba080fb020c84a4035a6f2031403e9369014200d2004c5670011035e06b93488137109c04d4089884e0222021c445008504362238042821712fc0214109896e010a083c4410085038e21f804281bf112c02140dd8aaa010a06dc43b0085036621c804281ab10d402140d38866010a068c431008503362178042819710ac02140c98852010a05fc44f008502de226804280130f3c00440158066005200fc3cf003d02d6993801081574d5c00840a18a7a1d7204fc9b70021027608d8ab6812f1724125408f8fce03aa042cb2f00d1020e21e804280f34d6426c89b080e3378c0388d3680b31ea44d387a2804703e40294021813a1c7c068871f0e3a1c948c3401d8116051c3a6400393e2023c04b400180220334000800327ae000400880b500224ddc00080cd00d22a2c04180210006027c09280430046016400e930f03264f4496f85090ee604b408f8357246e03e400f8a53010a01e204fc76b05f9020e05b80688043000402c8174803b03340089479003a0164001800100d200440c992df26ee0e7c09781750bfa207407c8271163e1fc43cc9325154a097400f802106f60ddc19b809080b300040b381428047000c8938010803b000c066800127ae0042001c00100d2000c00e8aa501f1007606694790021000e066800100d22a2c008819327a24b7c9bb84550086048c92c8697000600745ad9479045a03e400f8083069e024401080851d0e12dc719402188aa010c8f68747237500760008069019a2a2c008937708aa1a5c0018123045a52aa000c00101f1000e33e8671011500069e8801125be4ddc066839f0476000413280d301b6180c06f88c7000600740118a350052032ca3c856f01f61e3c02189ff0152022c54586970d3e194c30f861d0ce200843ba846b003e1eac088859901220964085810d00b20a84440887f254a1c3c0ee81f9221500ae064804280470074001800101be036c9e8801125be4ddc06694790ade2aec07d89ff0156022c06a8a8b132e1a5a00ec0030002037c4638011073e036c11781d926ee03342c685d30be21ea43d380fb0dbe243c12c801d104a0a1c011810f0ade00ac4ff80e2805715bc55d94ab0d2d008e2b7816b13fe0874011401d873e0dd415c80be800715ac0084001802215ac9e88011019a0e7c015801d0006028404f87ab0f4e1adc36785f1000211ac07d859904ae20943b0947909c5027e066802b014203bc030808b1516250c0089377013e15bc06e808a8007000c050c0a101f5008e34f808a800700ac00180ef12860184011808b00224ddc06c856f01bb08b434f40d9802203340458a8b26ee027ea55856f0d2d008e066808b151600449bb839f16b61eac3d387e3079a03ec12c8023043a4ce41994023879a022c2b7834f0d3d0076011801d01dd00ae9e8801125be4ddc066839f03062a7c2eb80d901ba03ec2fd890f025204241ba81a902561eac36782590f36027c08382f10ade007c01580a9185e378c08a8e3c825703341cf879904ba19440958599259a041c3ba82e102dd04ae2c9846b021e0b9ca154109830600444128109170904a61bb8a1b248d049e00887f107d5020e04180fa824b0e7c10d82910d9e146a034c06908ba010a091c0430d3e01a2090c4c5008502a602180a9129e2b2208dc0cd0b5a014a08bc409008501460288ba08223045c088906f086a46e208bd1d5036646aa088c429085e4232086d17b20ae10d48b740c98192527482d84352321041619f808b88ae022c0214103928e010a080c3fd008503de350934880bf17543f589fa8087017c5568b8b008626dc73340a9815203dc86d844d21b903de223844121c103d623c8b3e81e303e459340178782005a023c047174103b63f685f481cf) (ReplayFast.packedGroup 6 0x1c05c4157a7b202e2047c08f0171017e02f80b882a7258405c40ed81da02e2070c0e101710546a3180b8809f013c05c406b80d602e202ac055017103ae07580b8829f504c05c40e981d202e20a6c9fb0171052632180b8828b2d6c05c4143951202e20a0c165017104f69bb80b88277512c05c4135a1d602e2098d2eb017104be98780b88243121c05c411fa4ee02e208ec5d3017104562f880b8822715ac05c410f8b5202e2086c7ed0171042e3f380b881e7175405c40f18fc602e206fc5d70171036e3f980b881b31fc405c40d38bfa02e2068c5fb017103362f980b881830004663404d8792013205fc0bf0182423c071909a8183043408391f4817f471c83880b7237502be06980db211d0276a4280b880ff01fc5c9409b810e03e204cc1570135020e064903480ff04845d240258d3e0d3c005802480a7014c039c5670171009603380250d2d014e0ac805302ea02fca3c80b880e3037c068808320c5014e0ac8053295a518c034866f00e1014e29d810f0f120564029807185e605d4542834d003603c2033c69f00164962031c053017100be095802e80a7046ca3c40358fc616b42eb818300690136370800b0d3d00e690e800b265900de09a80c0804719ac00ac69f00161a5a008c71b0025002e00580150c96191c32486910d26001401c935d002601b40608011059e008c5a2804b0e3602746f140238c96005400286490d2600e49ae806d0016004416786470182004c12380370d22008c03787bb00961c6c03987eb07ae01c2025c0672115008e3258015000a1924349803926ba01b400580110046215c4ac86330ea60b3c3b4403d815e411a01cc00b0c96087201bc64b001608743258015000a002c32386490d221a4c319935d023e008c060802f002621543948247127a220c15482130d860f6413286a506fa0472009c01322c100be03191bc8047001408f806d0df600468c99195019a417a005c0230432005432586470d221a4c002811f0072030431f88510e1e00dc3498691002a0864011864b000a00440b680390c9201b408f8647018218fc428870f005e216446280cd21be002c320402fa0ca450c8d094c100fe00bc8db4039802205b43258015000a192429f803920ca46e486d82a321ed00e6008840702da15443258015000a191c32486930c2600f48fc81150072438a01ec0150432004429f803d0096192c08f80050046026431f404b809a012c877403d802205b43258015000a1924846902b007240da008c64b002a047c00280230432191c32486930c2e18cc06c803d01e64224842863f09de216446284050017002c008805281e7036406580432292479c31f88510e1e53048f48147219607dc11580f305ea199439491ed2626044a06cc0cb236a41948a1863f10a221643878335298246dc0a394092191032e06591b120ca03648d040cb8196010c06691cc819741d40659084818305048da40afa28603348a24067825e46da01bd06520ea411c01b807f005f09941be4023802a192c3248693004645848bc802f22e2004c29f90f1007205b486b403989f200e202bcb8100ce2da201ed08d008647aa008c6930d22005410c800b015e004201bc03720ea411c9e6908a806f033409794c122890046325846d0202191c3248613002211ec0b285b513de04ec060836d06e24954856828f16a1004e82780cd22cd00460a08b2f253e158434d801316b1002e1aa80110c9600540028037007a1a4c080846d0c8e19242b08057028201b423d86bf027a04c40858001001627ba098c0011a31042e09882d3019a40aa02bc6930c262a1201bc03d0432005432386910d26184c01b8a85028100de30986170c92191c008813b0f1616d4000846d08f61afc35c803700de42d456c894e806f192432380110276192c0a1871b0216001433286130c66071401b88510e1e015c378875321fa2afc036410b8c264cc492a810a8287008c0e2803710a244ec31986650de21d4c8bc4141a3a20334844413da04a0334857410ba09203348a3403d869e00f200fc355003d00f6085869100e61a4c08080150c9204f4350806f007a039a09ec6490d2201cc323813b8fc64e22079c0f3210a4524123821309e609b48f481472195042e34981010d2201cc32486930c264cc401ec5611d5d005608586910d26005474381091d390056348810b174a1a44085846d0c961a4c309813b150a04f406480150c66413481e8247007a345c109885504ca24f41be8bcb20f904f634986910c96042c236864716c604ec3098a850c6604f406a915f2242091c01882130c7e099442a837d127a2f2c8d4413d80e616ac825903b20c6091c6a8811728f2357209dc6470d26184c542813482171924085813b16b6014a09dc011021619245ad410b81721a4c0858b9b0d26042c09086471ce238d460289e1059a0024a094139826a1cac38c9165020e415209bd389017104d609a80c901aa41aa09ad1a7020e41ea043c74d010e022a099c56f154a1152098d0df05a64752097c0cd020e474a096c0cd21f104ae09580c901aa41ca095d083020e46ba036c06d23aa423406691b8825347c40839098824b038c08690888247041c06f91c080b3187c3098cc700b1047e0028685007a4192036c06d23560354837406d820e01b2019c0331a050476830919901aa465a08ad1e723a2)) (q (ReplayFast.packedGroup 6 0x440218088802300cc2f18b910021005e0888073005a0594000800d0012019400a8671004200c404483d700220c0c0938df08023410c06a9140801f1e3c00f4001805a04440398165001a003ca22813501f603e4010803101020f5c008816f19ce005c077820329260af4000810d203e055a008c11100e60594010800d00620f5c007944519ce03ec0aa80f90102052c0148041026a08740fe8942801f0034088802d0d3e009400581550296039407d80f900821862006c073022205ac007800d004a0452006c00f022201cc006869f02290036088807306aa045400781130222006403981650046019400a80890182003400880eb01cd003e00e811302220064039804502ca00840078355069e00dc1ee812b00fe003201bc037008702743c740338eee023c048400f82220064039804502ca008400e8043069200cc09583dd02b2191c39e9349011e003a019c10b0f1e00cc044404581f2022c04d814700fe1d22021c01d0226044400c816b008a010c006813680870d6403f864726921a74338825102ad00760898111003203e41ab8353069a00e406d801d007701140a24039822203e4039869f011601840a384230242030433c801101ce02fa00cc01906ae01cc02f8929069a044459c869f003f00cc05f401982da387c0b5811100e6006408a81650d3e0094032801f006f022404e809080331b5c00c402d8222033200cc111006e03ec05680b302da387c07c816b022601cc24589a500d603140458021001a1cac1aa834912a605c42cb852b0276033c06b800f81220222004c11300e604440648107001e03140168b65091e4f7c4d280ad003205ac07c80210012254c1a983550b2e14ac08280cf00750066007802d091601ac24780ad27be00640888073018a041c06480370116008482e80390e560f5c83e8043028200ea021c6a520ba0f5c31e808b27b6085c822826f054e220449d86c08077058c69c402d822201cc062808b003204440398113001e031408380c9007603ec010872b1d0e00b40b690290086059c020821b128a233c383869d011201b41a4866b09f2023c0534043822203240078073018a006408381630002351a016c019022203240078073018a00ec010872b1d0e5114083802d20b900ee0888036805b0f5c71640198222003c23a8036801f044403980c501f6010c2368111020e032402d806d003240a401d864109f2230c419802d02d640d407f811905860b4c007903c805b40a407c80fb08da05bc82e805d0a6603f432740198222010c07d80ad014603e408380c9003205b482e8127020e032401083d7206a022c323802d01961d0c0448025060a37c2016c02102561cc436b802c80b7044408380c90042022c02180730f32053409580f30e620f74992808900b605b41f5802d1ca61cf43d7907c80b7044c07d8799016201cc088805b00fa1c446d1804480fb1b5c0b8405b829a03cc07d816f07d6255404840438222010c080810902263a3a021c11100fe038c083807301f2010c0b2812b00420f7402d87111c59016e08880c9020e01fc09587311d0e1cf483e86472692022404787af19f1010e8298087213a1cc4743400980e6044408a8111006e11d4004800d00d6122c0a08e2c806300c4064810720b900c682d80d52321003608880f9281a044401c80370022008400680c901aa41b4352849d007241b402d90430ce2043400a400d804203e401c8037001a46a48318031224213b40c59487228208ec09c40318062091c31f821325c621541329141110614c415482191719003601c80370c7a041c23a907d021a03ec01b8067002a3a1c04486530ce252ac9ef80ad208a01b4a4381c70ea6058c006402180420324083904c8043412c06a915e80230444008802101f2051c045401182221c5401180150cde004201bc037008602bc0928128808702bc337814300fa422402191e680fb048c03e40af815e4714337906b236a050c09140afa0d602dc8da4059815e420405b91d6805b0374097802d00e603140b98023002a019c34f80eb0c26039407d80410236000402c910903e2055c173816f12aa039c037c06f0113022408380d5235905ce066812e805b00b40978073018a022c0b8c12f00e61a7c00f8e4e82cf192c0454163a09a41ec123903c82731c8c971412f80d202ac09741038cde005206ec11301a5033607c808b00c201cc20f40118272012c01b8139002101fe06c810d019a040c03980dd00fe059c045864724b2058c037416780e614fc20e80bf02c7027408b40dd821a033408180c101ba2c5c0454117814a057c02840cd819a045c0b140bd817a107a0b1c0630e86029408580db02be056e3c78051017d045e03180c5019a1d0c0454115818a022a066c0cd022a01fc0458039013a1534025411581ba022c066c15b020604540668117030604c40d7806113fe0f1c479852e822f03640b04103822e040c097c0150cde01c2081c10300c6021208bc74300d103763a180c10029028606c8ba1014a04bc0508117239a03745cf412f821e04bc07a40cb8e864962038c0cb00e2032c0b19067019241da0b2c9f501f1058e06580d5020e468a026c0f30099058600d80f482bf04d407a415d80e601a2067c783036a033a0adc0c1150902e614580b8806b00d405c4159a4ea02e2099c1330171002600480b8800f) (q (ReplayFast.packedGroup 5 0xf1c5b4805725ba00344594007800a001c001800b00122dd41e7809d00ee2ea459a8047035d002609a800a8003002400183cf01ea001400180011726168c1e78ba5001200d409a8b2b16ea2ea42a68b9b00ee05ec3348461018e025ca528ba08017000c00d80031656000c005400da4521aa45cd400b836a2cfa000c0070002053a004c0030035001e0068003800201a40318001004204ba000c00f000a01cc088800102d6000c07d80f9013a020402e80110d3e019c005810301ca01bc004802b00820f5c014814b0121000e000811100e6003c001800701e2045c00981350f1e14dc00c4013801e00040b4948101e9001e08d8006801b037c0064003800a0444001810300ce003c039811700dd000e078801e8003003c01680730002045c0888005004e040c033806e800300b40138111000a005433881030d3e019c011802500e6003c0008013002e01bc01e804b01ce02441868003053e0264694402d804e044400280150ce2040c0338023004a01349bc800d0002004c00b806f007a260c02540278116044403989ff02620314006c00f02c1001e0068006803f019c01180ea800f003c00380f4801f009c00f8111009e00140938357069a00e434f805f001d008609980f8803b044c0c64005800a04440558005169e1a540888068800b0074019808500660074097800500aa047c06980a11735007600280fb006600740108b75174200ec0168b81288a05ac0a48017027e2cfa016c3dd00110086086803b005d007601980a50172057a002c01d01f2020401b811300760024000808d00661c54010810d027a02d404e809f005e16f41ee809312f6213c443807b00ea05f40c480c315b200fc02081df0152001413280e1031e0a9404a8e3f1c5a38d4729824709a611843cb86068043008400ec037006200cc052801d0076010c07a8081026a4da4016401da8e2036c00e40438066029407a813501d200b63c78051005900ee0188033165d00c6019808b018a022c019803b01b600c201dc0a501ea04d42fb815a806f01c4019812f014a00dc09780bb083d00de019812f014a00dc8948b2f277500de09780bc806700dc019807302ba01c4950941902a600cc029807301a605442128175021623bc1aa80f6806f01cc08784d90a1200cc029811d02ba01e43ab866d02f21e32019c11101d900c6024874c805b04440374021861202d200fc0d901a5005e00b90f7025a40da00bc01701aa041c87a401d9b46034c08981110075006602c91f5213603548ef4017810640ca008c5370115003606f80d0801300840094001801a005ca22811100e600b40b28001001203e4010803107ae) (ReplayFast.packedGroup 1 0x780031702000c0008b9f000a00745b64005800a000c0048b7506760e0c00583cf013a01dc5d48ba5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36605 : (runProg 6 (evenMask 217) (s36605,get4 s36605 0) p36605).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
  have Z1475 := (m.upC 28 0 [30, 12] (by decide))
  have Z1477 := (m.upC 28 0 [24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [20, 60] (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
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
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1994 := (m.upC 38 0 [34, 46, 54] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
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
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3043 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3368 := (m.bitC 4 4 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4475 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4479 := (m.poolC true [26, 37] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4534 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4599 := (m.poolC true [37, 42] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4604 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4630 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4655 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [12, 60] 1 0 (by decide))
  have Z5931 := (m.poolC false [51] [12, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [54] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5981 := (m.poolC false [3, 23] [12] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [12] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [12] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [12] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [12] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [12] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [12] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [12] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 58] [12] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [12] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [12] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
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
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [12] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [12] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 53] [12] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [12] 1 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6369 := (m.poolC false [17, 39] [12] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [12] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 58] [12] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 53] [12] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [12] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [12] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 53] [12] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [12] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 51] [12] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 53] [12] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 43] [12] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [12] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [12] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [12] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 54] [60] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 53] [12] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 54] [12] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 54] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6634 := (m.poolC false [43, 53] [12] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6654 := (m.poolC false [51, 53] [12] 1 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6662 := (m.poolC false [51, 57] [12] 1 0 (by decide))
  have Z6666 := (m.poolC false [51, 58] [12] 1 0 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [12] 1 0 (by decide))
  have Z6678 := (m.poolC false [53, 57] [12] 1 0 (by decide))
  have Z6681 := (m.poolC false [53, 58] [12] 0 0 (by decide))
  have Z6682 := (m.poolC false [53, 58] [12] 1 0 (by decide))
  have Z6683 := (m.poolC false [53, 58] [60] 0 0 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6693 := (m.poolC false [54, 58] [12] 0 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6698 := (m.poolC false [54, 63] [12] 1 0 (by decide))
  have Z6699 := (m.poolC false [54, 63] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [12] 1 0 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6707 := (m.poolC false [57, 63] [60] 0 0 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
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
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 58] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 53, 58] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 39, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 53, 58] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 58, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 53, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 53, 58] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 53, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 58, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 63] [] 0 0 (by decide))
  intro h8 h16 h20 h60 h68 h76 h80 h88 h98 h103 h104 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u29 := Z1466
  have u93 := Z1467
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u126 (R u109 (R u93 Z3141 93) 109) 126)
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s36605 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3325,Z6658,(R u1 Z3 1)⟩,⟨Z969,(R Z4222 u103 103),Z7825,Z969⟩,⟨Z1735,Z5115,Z1735,Z1735⟩,⟨(R u49 Z2490 49),(R Z5683 u103 103),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3546,(R Z6854 u68 68),(R u65 Z221 65)⟩,⟨Z1174,(R (R Z4503 u60 60) u124 124),Z1174,Z1174⟩,⟨Z1947,(R Z5204 u20 20),Z1947,Z1947⟩,⟨(R Z2649 u60 60),Z5806,(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z429,Z3721,Z7390,Z429⟩,⟨Z1368,(R (R Z4699 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2160,(R (R (R Z5400 u20 20) u60 60) u124 124),Z2160,Z2160⟩,⟨Z2820,Z6058,Z2820,Z2820⟩⟩,⟨⟨(R u109 (R u93 Z654 93) 109),(R Z3983 u8 8),(R Z7672 u88 88),(R u109 (R u93 Z654 93) 109)⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z4856 u8 8) u60 60) u124 124),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u45 Z2310 45),(R Z5534 u103 103),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3037,(R Z6410 u98 98),Z3037,Z3037⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3370,Z6707,(R u65 Z27 65)⟩,⟨(R Z1039 u68 68),(R Z4258 u20 20),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R Z1814 u103 103),(R (R Z5135 u60 60) u124 124),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2513 113),Z5710,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z276,Z3585,(R Z6878 u68 68),Z276⟩,⟨(R (R Z1222 u8 8) u20 20),Z4550,(R (R Z1222 u8 8) u20 20),(R (R Z1222 u8 8) u20 20)⟩,⟨Z1985,(R (R Z5265 u60 60) u124 124),Z1985,Z1985⟩,⟨(R Z2680 u124 124),(R (R (R Z5836 u60 60) u103 103) u124 124),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z491,Z3764,(R Z7522 u98 98),Z491⟩,⟨Z1400,(R Z4758 u8 8),Z1400,Z1400⟩,⟨Z2207,Z5445,Z2207,Z2207⟩,⟨Z2849,Z6126,Z2849,Z2849⟩⟩,⟨⟨(R Z721 u80 80),(R Z4033 u8 8),(R (R Z7733 u98 98) u104 104),(R Z721 u80 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z4891 u8 8) u60 60) u124 124),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u45 Z2333 45),(R Z5561 u103 103),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u126 Z3203 126),(R Z6474 u88 88),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3455,(R Z6802 u68 68),(R u65 Z67 65)⟩,⟨Z1105,Z4334,Z1105,Z1105⟩,⟨Z1831,Z5158,Z1831,Z1831⟩,⟨(R u49 Z2530 49),Z5737,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z297,Z3635,Z7106,Z297⟩,⟨Z1304,Z4599,Z1304,Z1304⟩,⟨Z2038,(R (R Z5307 u60 60) u124 124),Z2038,Z2038⟩,⟨(R Z2755 u62 62),(R (R Z5870 u60 60) u124 124),(R Z2755 u62 62),(R Z2755 u62 62)⟩⟩,⟨⟨(R Z533 u12 12),Z3818,(R Z7588 u98 98),(R Z533 u12 12)⟩,⟨(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R Z4785 u8 8) u20 20),(R (R (R Z1438 u12 12) u20 20) u60 60),(R (R (R Z1438 u12 12) u20 20) u60 60)⟩,⟨Z2233,(R Z5473 u103 103),Z2233,Z2233⟩,⟨Z2871,Z6198,Z2871,Z2871⟩⟩,⟨⟨(R u16 (R (R Z802 u8 8) u12 12) 16),Z4148,(R Z7749 u98 98),(R u16 (R (R Z802 u8 8) u12 12) 16)⟩,⟨(R u93 Z1590 93),(R Z5077 u20 20),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u45 Z2384 45),Z5593,(R u45 Z2384 45),(R u45 Z2384 45)⟩,⟨Z3246,(R Z6541 u98 98),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3503,(R Z6835 u68 68),(R u65 Z127 65)⟩,⟨(R Z1145 u88 88),(R (R Z4410 u60 60) u124 124),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u45 Z1873 45),Z5179,(R u45 Z1873 45),(R u45 Z1873 45)⟩,⟨(R u49 Z2588 49),(R (R Z5771 u60 60) u124 124),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z334,Z3682,(R Z7266 u104 104),Z334⟩,⟨Z1348,(R (R (R Z4639 u60 60) u103 103) u124 124),Z1348,Z1348⟩,⟨(R u109 Z2122 109),(R Z5364 u20 20),(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u126 Z2780 126),(R Z5994 u68 68),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨Z556,Z3856,(R (R (R Z7644 u88 88) u98 98) u104 104),Z556⟩,⟨(R u29 Z1475 29),(R Z4815 u8 8),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨Z2269,Z5498,Z2269,Z2269⟩,⟨(R u113 Z2939 113),(R Z6354 u88 88),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z921,(R (R Z4179 u60 60) u124 124),Z7789,Z921⟩,⟨Z1639,Z5096,Z1639,Z1639⟩,⟨Z2435,Z5646,Z2435,Z2435⟩,⟨(R u126 Z3292 126),Z6594,(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3337,Z6674,(R u1 Z9 1)⟩,⟨Z979,Z4231,Z7844,Z979⟩,⟨Z1770,(R Z5119 u103 103),Z1770,Z1770⟩,⟨(R u49 Z2494 49),(R (R Z5690 u60 60) u124 124),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3553,(R (R Z6858 u68 68) u104 104),(R u65 Z233 65)⟩,⟨Z1192,(R Z4522 u103 103),Z1192,Z1192⟩,⟨Z1960,(R (R Z5219 u60 60) u124 124),Z1960,Z1960⟩,⟨(R (R Z2654 u20 20) u60 60),Z5813,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z446 65),Z3733,(R Z7493 u104 104),(R u65 Z446 65)⟩,⟨Z1375,(R (R Z4711 u60 60) u124 124),Z1375,Z1375⟩,⟨(R Z2183 u98 98),(R Z5411 u20 20),(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨(R Z2834 u103 103),Z6074,(R Z2834 u103 103),(R Z2834 u103 103)⟩⟩,⟨⟨Z671,(R Z3994 u8 8),(R Z7680 u88 88),Z671⟩,⟨(R u29 Z1505 29),(R Z4864 u8 8),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2315 109),(R (R Z5539 u60 60) u124 124),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3045,Z6426,Z3045,Z3045⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3385,(R Z6755 u68 68),(R u65 Z34 65)⟩,⟨(R u29 Z1044 29),(R Z4274 u20 20),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1819,(R Z5140 u103 103),Z1819,Z1819⟩,⟨(R u113 Z2517 113),Z5719,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z284,Z3593,(R Z6947 u88 88),Z284⟩,⟨(R (R Z1227 u8 8) u20 20),(R Z4560 u103 103),(R (R Z1227 u8 8) u20 20),(R (R Z1227 u8 8) u20 20)⟩,⟨Z1996,(R (R Z5282 u60 60) u124 124),Z1996,Z1996⟩,⟨Z2705,Z5843,Z2705,Z2705⟩⟩,⟨⟨(R u76 Z498 76),Z3773,(R Z7540 u104 104),(R u76 Z498 76)⟩,⟨Z1404,(R Z4764 u8 8),Z1404,Z1404⟩,⟨Z2212,(R (R Z5451 u60 60) u124 124),Z2212,Z2212⟩,⟨Z2855,(R Z6138 u104 104),Z2855,Z2855⟩⟩,⟨⟨Z767,(R (R (R Z4039 u8 8) u60 60) u124 124),(R Z7737 u98 98),Z767⟩,⟨(R u29 Z1556 29),(R (R (R Z4902 u8 8) u60 60) u124 124),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨(R u109 Z2356 109),Z5567,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u126 (R Z3208 u125 125) 126),(R Z6490 u88 88),(R u126 (R Z3208 u125 125) 126),(R u126 (R Z3208 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3465,(R Z6814 u68 68),(R u1 Z89 1)⟩,⟨Z1109,Z4367,Z1109,Z1109⟩,⟨Z1835,Z5164,Z1835,Z1835⟩,⟨(R u113 Z2550 113),Z5743,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z314,Z3642,(R (R Z7129 u98 98) u104 104),Z314⟩,⟨Z1311,Z4608,Z1311,Z1311⟩,⟨Z2047,(R Z5317 u20 20),Z2047,Z2047⟩,⟨Z2763,Z5939,Z2763,Z2763⟩⟩,⟨⟨(R u76 Z539 76),Z3826,(R Z7605 u104 104),(R u76 Z539 76)⟩,⟨(R u76 Z1442 76),(R (R (R Z4791 u8 8) u20 20) u103 103),(R u76 Z1442 76),(R u76 Z1442 76)⟩,⟨Z2238,Z5480,Z2238,Z2238⟩,⟨(R (R Z2889 u88 88) u104 104),Z6218,(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4156,(R Z7761 u98 98),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u93 Z1594 93),(R Z5082 u20 20),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u45 Z2394 45),Z5602,(R u45 Z2394 45),(R u45 Z2394 45)⟩,⟨(R Z3259 u125 125),(R Z6550 u98 98),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3527,(R (R Z6842 u68 68) u98 98),(R Z139 u68 68)⟩,⟨Z1151,Z4419,Z1151,Z1151⟩,⟨(R u109 Z1906 109),(R (R Z5184 u60 60) u124 124),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2600,Z5785,Z2600,Z2600⟩⟩,⟨⟨(R Z349 u103 103),Z3688,(R Z7308 u88 88),(R Z349 u103 103)⟩,⟨Z1354,Z4651,Z1354,Z1354⟩,⟨Z2139,(R Z5373 u20 20),Z2139,Z2139⟩,⟨Z2792,(R Z6010 u68 68),Z2792,Z2792⟩⟩,⟨⟨(R u76 Z595 76),Z3868,(R Z7653 u88 88),(R u76 Z595 76)⟩,⟨(R u29 Z1481 29),(R (R (R Z4823 u8 8) u60 60) u124 124),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u76 Z2277 76),(R (R Z5507 u60 60) u124 124),(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R Z2968 u60 60) u62 62),(R Z6369 u104 104),(R (R Z2968 u60 60) u62 62),(R (R Z2968 u60 60) u62 62)⟩⟩,⟨⟨Z930,Z4187,(R Z7799 u104 104),Z930⟩,⟨(R (R Z1656 u80 80) u88 88),Z5101,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u16 Z2453 16),(R Z5655 u103 103),(R u16 Z2453 16),(R u16 Z2453 16)⟩,⟨Z3299,(R Z6610 u104 104),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3353,Z6683,(R u65 Z19 65)⟩,⟨Z986,Z4239,Z986,Z986⟩,⟨Z1783,(R (R Z5124 u60 60) u124 124),Z1783,Z1783⟩,⟨(R u49 Z2505 49),(R (R Z5695 u60 60) u124 124),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z256,Z3568,(R (R Z6862 u68 68) u104 104),Z256⟩,⟨(R Z1197 u88 88),Z4534,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨(R Z1974 u104 104),Z5236,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2667,(R Z5823 u103 103),Z2667,Z2667⟩⟩,⟨⟨Z459,Z3739,(R (R Z7504 u88 88) u104 104),Z459⟩,⟨Z1382,(R (R Z4726 u60 60) u124 124),Z1382,Z1382⟩,⟨(R Z2188 u98 98),Z5425,(R Z2188 u98 98),(R Z2188 u98 98)⟩,⟨(R Z2838 u103 103),Z6090,(R Z2838 u103 103),(R Z2838 u103 103)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4011 u8 8),(R Z7688 u98 98),(R u16 Z685 16)⟩,⟨(R u93 Z1528 93),(R Z4872 u8 8),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u109 Z2321 109),Z5545,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3049 u124 124),Z6442,(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3413,(R Z6766 u68 68),(R u1 Z38 1)⟩,⟨(R u93 Z1076 93),(R (R Z4284 u20 20) u103 103),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1823,(R (R Z5145 u60 60) u124 124),Z1823,Z1823⟩,⟨(R u113 Z2521 113),(R Z5726 u103 103),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z288,Z3613,(R Z7011 u104 104),Z288⟩,⟨(R u29 Z1266 29),(R (R Z4580 u60 60) u124 124),(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2001,(R Z5291 u103 103),Z2001,Z2001⟩,⟨(R u113 Z2719 113),(R (R Z5851 u60 60) u124 124),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z502,Z3795,(R Z7544 u104 104),Z502⟩,⟨Z1409,(R Z4770 u8 8),Z1409,Z1409⟩,⟨Z2220,Z5457,Z2220,Z2220⟩,⟨Z2860,Z6154,Z2860,Z2860⟩⟩,⟨⟨(R Z774 u80 80),Z4124,(R (R Z7741 u98 98) u104 104),(R Z774 u80 80)⟩,⟨(R u29 Z1566 29),Z5062,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R u109 Z2360 109),Z5573,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3232,Z6506,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3488,(R (R Z6822 u68 68) u88 88),(R u1 Z99 1)⟩,⟨Z1117,Z4386,Z1117,Z1117⟩,⟨Z1852,(R Z5168 u103 103),Z1852,Z1852⟩,⟨(R u113 Z2557 113),Z5749,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z320,Z3651,Z7168,Z320⟩,⟨Z1323,Z4619,Z1323,Z1323⟩,⟨Z2083,(R (R Z5332 u20 20) u103 103),Z2083,Z2083⟩,⟨(R u126 Z2771 126),(R Z5966 u68 68),(R u126 Z2771 126),(R u126 Z2771 126)⟩⟩,⟨⟨(R u76 Z544 76),Z3831,Z7625,(R u76 Z544 76)⟩,⟨Z1450,(R Z4799 u8 8),Z1450,Z1450⟩,⟨Z2242,(R Z5484 u103 103),Z2242,Z2242⟩,⟨Z2893,(R Z6246 u88 88),Z2893,Z2893⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4167,(R Z7771 u104 104),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u16 Z1616 16),(R Z5087 u20 20),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R u45 Z2398 45),(R (R Z5622 u60 60) u124 124),(R u45 Z2398 45),(R u45 Z2398 45)⟩,⟨Z3264,(R Z6562 u98 98),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),Z3533,(R (R Z6846 u68 68) u98 98),(R (R Z165 u12 12) u20 20)⟩,⟨Z1156,(R (R Z4460 u60 60) u124 124),Z1156,Z1156⟩,⟨Z1931,(R (R Z5191 u60 60) u124 124),Z1931,Z1931⟩,⟨(R u113 Z2605 113),(R (R (R Z5793 u60 60) u103 103) u124 124),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R (R (R Z400 u68 68) u80 80) u88 88),Z3707,(R (R Z7335 u88 88) u104 104),(R (R (R Z400 u68 68) u80 80) u88 88)⟩,⟨Z1358,(R (R Z4664 u60 60) u124 124),Z1358,Z1358⟩,⟨Z2151,(R Z5383 u20 20),Z2151,Z2151⟩,⟨Z2803,(R Z6022 u68 68),Z2803,Z2803⟩⟩,⟨⟨(R (R u76 (R Z613 u68 68) 76) u80 80),Z3882,(R (R Z7660 u88 88) u104 104),(R (R u76 (R Z613 u68 68) 76) u80 80)⟩,⟨(R u93 Z1486 93),(R Z4839 u8 8),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R Z2289 u124 124),Z5522,(R Z2289 u124 124),(R Z2289 u124 124)⟩,⟨(R u126 Z2990 126),Z6378,(R u126 Z2990 126),(R u126 Z2990 126)⟩⟩,⟨⟨Z934,Z4203,(R Z7803 u104 104),Z934⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5106,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2467,(R (R Z5660 u60 60) u124 124),Z2467,Z2467⟩,⟨(R u126 Z3306 126),(R Z6618 u104 104),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3363,Z6698,(R u65 Z23 65)⟩,⟨Z1024,(R (R Z4244 u60 60) u124 124),Z1024,Z1024⟩,⟨Z1799,(R Z5130 u103 103),Z1799,Z1799⟩,⟨(R u113 Z2509 113),(R (R Z5702 u60 60) u124 124),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z269 u8 8),Z3575,(R Z6869 u68 68),(R Z269 u8 8)⟩,⟨Z1203,(R (R Z4541 u60 60) u124 124),Z1203,Z1203⟩,⟨Z1980,(R Z5260 u103 103),Z1980,Z1980⟩,⟨(R Z2676 u124 124),(R (R (R Z5829 u60 60) u103 103) u124 124),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨(R Z483 u12 12),Z3759,(R Z7509 u88 88),(R Z483 u12 12)⟩,⟨Z1393,(R (R Z4752 u8 8) u20 20),Z1393,Z1393⟩,⟨Z2198,Z5436,Z2198,Z2198⟩,⟨Z2843,Z6106,Z2843,Z2843⟩⟩,⟨⟨Z715,(R (R Z4019 u8 8) u103 103),(R Z7708 u104 104),Z715⟩,⟨(R u93 Z1532 93),(R (R Z4879 u8 8) u103 103),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R (R u109 Z2328 109) u125 125),(R (R Z5556 u60 60) u124 124),(R (R u109 Z2328 109) u125 125),(R (R u109 Z2328 109) u125 125)⟩,⟨(R u126 Z3195 126),(R Z6458 u88 88),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3430,(R (R Z6794 u68 68) u88 88),(R u1 Z43 1)⟩,⟨Z1091,(R (R (R Z4304 u20 20) u60 60) u124 124),Z1091,Z1091⟩,⟨Z1827,Z5153,Z1827,Z1827⟩,⟨(R u49 Z2525 49),Z5732,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z293,Z3619,(R Z7083 u88 88),Z293⟩,⟨(R u93 Z1286 93),(R Z4591 u103 103),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2032,Z5302,Z2032,Z2032⟩,⟨Z2737,Z5859,Z2737,Z2737⟩⟩,⟨⟨Z524,Z3809,Z7563,Z524⟩,⟨Z1413,(R Z4775 u8 8),Z1413,Z1413⟩,⟨Z2225,(R (R Z5461 u60 60) u124 124),Z2225,Z2225⟩,⟨Z2865,Z6182,Z2865,Z2865⟩⟩,⟨⟨(R u16 Z787 16),Z4138,(R (R Z7745 u98 98) u104 104),(R u16 Z787 16)⟩,⟨(R u93 Z1580 93),Z5069,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u109 Z2364 109),Z5580,(R u109 Z2364 109),(R u109 Z2364 109)⟩,⟨Z3237,Z6530,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R (R Z6828 u68 68) u88 88),(R u1 Z103 1)⟩,⟨Z1140,(R Z4392 u103 103),Z1140,Z1140⟩,⟨(R (R Z1868 u68 68) u98 98),Z5174,(R (R Z1868 u68 68) u98 98),(R (R Z1868 u68 68) u98 98)⟩,⟨(R u49 Z2578 49),(R (R Z5758 u60 60) u124 124),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z328,Z3675,(R Z7248 u98 98),Z328⟩,⟨Z1330,(R Z4632 u103 103),Z1330,Z1330⟩,⟨(R u109 Z2110 109),(R (R Z5344 u20 20) u103 103),(R u109 Z2110 109),(R u109 Z2110 109)⟩,⟨(R u126 Z2775 126),(R (R Z5982 u68 68) u88 88),(R u126 Z2775 126),(R u126 Z2775 126)⟩⟩,⟨⟨(R u76 Z548 76),Z3847,(R Z7638 u88 88),(R u76 Z548 76)⟩,⟨(R Z1461 u124 124),(R Z4806 u8 8),(R Z1461 u124 124),(R Z1461 u124 124)⟩,⟨Z2253,(R (R Z5491 u60 60) u124 124),Z2253,Z2253⟩,⟨(R u113 Z2927 113),Z6270,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z906 u20 20),Z4175,(R Z7775 u104 104),(R Z906 u20 20)⟩,⟨Z1624,Z5092,Z1624,Z1624⟩,⟨(R u109 Z2420 109),(R (R Z5635 u60 60) u124 124),(R u109 Z2420 109),(R u109 Z2420 109)⟩,⟨Z3284,Z6582,Z3284,Z3284⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3540,(R Z6850 u68 68),(R u1 Z195 1)⟩,⟨Z1167,(R Z4483 u103 103),Z1167,Z1167⟩,⟨Z1940,(R Z5197 u20 20),Z1940,Z1940⟩,⟨(R u113 Z2615 113),(R (R Z5799 u60 60) u124 124),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104),Z3715,(R Z7362 u104 104),(R (R (R (R Z404 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1363,(R (R Z4684 u60 60) u124 124),Z1363,Z1363⟩,⟨Z2156,(R Z5389 u20 20),Z2156,Z2156⟩,⟨Z2811,Z6038,Z2811,Z2811⟩⟩,⟨⟨Z618,Z3886,(R (R Z7664 u88 88) u104 104),Z618⟩,⟨(R u93 Z1491 93),(R (R Z4851 u8 8) u103 103),(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u45 Z2303 45),Z5528,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3015,Z6393,Z3015,Z3015⟩⟩,⟨⟨(R Z959 u20 20),Z4215,(R Z7809 u104 104),(R Z959 u20 20)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5110,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R Z2484 u80 80),Z5674,(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3318,Z6634,Z3318,Z3318⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3328,Z6662,(R u1 Z4 1)⟩,⟨Z970,(R Z4223 u103 103),Z7832,Z970⟩,⟨Z1736,Z5116,Z1736,Z1736⟩,⟨(R u49 Z2491 49),(R (R (R Z5684 u60 60) u103 103) u124 124),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3547,(R Z6855 u68 68),(R u65 Z226 65)⟩,⟨Z1187,(R (R Z4504 u60 60) u124 124),Z1187,Z1187⟩,⟨Z1948,(R (R (R Z5205 u20 20) u60 60) u124 124),Z1948,Z1948⟩,⟨(R Z2651 u20 20),Z5807,(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨(R u65 Z434 65),Z3722,Z7393,(R u65 Z434 65)⟩,⟨Z1369,(R (R Z4700 u60 60) u124 124),Z1369,Z1369⟩,⟨Z2162,(R (R (R Z5405 u20 20) u60 60) u124 124),Z2162,Z2162⟩,⟨Z2822,(R Z6062 u98 98),Z2822,Z2822⟩⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z3984 u8 8),(R Z7673 u88 88),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u29 Z1501 29),(R Z4858 u8 8),(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 Z2312 45),Z5535,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3038,Z6414,Z3038,Z3038⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3373,Z6710,(R u65 Z28 65)⟩,⟨(R (R Z1040 u68 68) u88 88),(R Z4265 u20 20),(R (R Z1040 u68 68) u88 88),(R (R Z1040 u68 68) u88 88)⟩,⟨Z1815,Z5137,Z1815,Z1815⟩,⟨(R u113 Z2514 113),(R (R Z5714 u60 60) u124 124),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z277,Z3586,(R Z6879 u68 68),Z277⟩,⟨(R (R Z1224 u8 8) u20 20),Z4553,(R (R Z1224 u8 8) u20 20),(R (R Z1224 u8 8) u20 20)⟩,⟨Z1987,(R Z5269 u103 103),Z1987,Z1987⟩,⟨Z2681,Z5839,Z2681,Z2681⟩⟩,⟨⟨Z492,Z3765,(R (R Z7523 u98 98) u104 104),Z492⟩,⟨Z1401,(R Z4759 u8 8),Z1401,Z1401⟩,⟨Z2209,(R Z5446 u103 103),Z2209,Z2209⟩,⟨Z2850,(R Z6130 u98 98),Z2850,Z2850⟩⟩,⟨⟨Z724,(R Z4035 u8 8),(R Z7734 u98 98),Z724⟩,⟨Z1553,(R (R (R Z4895 u8 8) u60 60) u124 124),Z1553,Z1553⟩,⟨(R u45 Z2334 45),(R Z5562 u103 103),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u126 (R Z3205 u125 125) 126),(R Z6478 u88 88),(R u126 (R Z3205 u125 125) 126),(R u126 (R Z3205 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R (R Z6808 u68 68) u98 98),(R u65 Z69 65)⟩,⟨Z1106,Z4336,Z1106,Z1106⟩,⟨Z1832,Z5159,Z1832,Z1832⟩,⟨(R u49 Z2531 49),Z5739,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z298,Z3637,(R Z7111 u88 88),Z298⟩,⟨Z1307,Z4603,Z1307,Z1307⟩,⟨Z2041,Z5309,Z2041,Z2041⟩,⟨(R Z2756 u62 62),(R Z5907 u88 88),(R Z2756 u62 62),(R Z2756 u62 62)⟩⟩,⟨⟨(R Z534 u12 12),Z3821,(R (R Z7589 u98 98) u104 104),(R Z534 u12 12)⟩,⟨(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R Z4788 u8 8) u20 20),(R (R (R Z1439 u12 12) u20 20) u60 60),(R (R (R Z1439 u12 12) u20 20) u60 60)⟩,⟨Z2235,Z5474,Z2235,Z2235⟩,⟨Z2877,(R Z6202 u104 104),Z2877,Z2877⟩⟩,⟨⟨(R u16 (R (R Z803 u8 8) u12 12) 16),Z4151,(R Z7753 u98 98),(R u16 (R (R Z803 u8 8) u12 12) 16)⟩,⟨(R u93 Z1591 93),(R Z5078 u20 20),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R u45 Z2385 45),(R (R Z5595 u60 60) u124 124),(R u45 Z2385 45),(R u45 Z2385 45)⟩,⟨Z3254,(R Z6542 u98 98),Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3505,(R (R Z6839 u68 68) u98 98),(R u65 Z128 65)⟩,⟨(R Z1147 u88 88),(R (R Z4411 u60 60) u124 124),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u45 Z1885 45),(R (R Z5180 u60 60) u124 124),(R u45 Z1885 45),(R u45 Z1885 45)⟩,⟨(R u49 Z2589 49),(R (R Z5776 u60 60) u124 124),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z340,Z3683,(R Z7267 u104 104),Z340⟩,⟨Z1349,(R (R (R Z4640 u60 60) u103 103) u124 124),Z1349,Z1349⟩,⟨Z2133,(R Z5366 u20 20),Z2133,Z2133⟩,⟨Z2783,(R (R Z5998 u68 68) u104 104),Z2783,Z2783⟩⟩,⟨⟨Z557,Z3857,(R (R Z7645 u88 88) u98 98),Z557⟩,⟨(R u29 Z1477 29),(R Z4817 u8 8),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨Z2270,(R (R Z5500 u60 60) u124 124),Z2270,Z2270⟩,⟨(R Z2942 u125 125),Z6358,(R Z2942 u125 125),(R Z2942 u125 125)⟩⟩,⟨⟨Z923,(R (R Z4180 u60 60) u124 124),Z7792,Z923⟩,⟨(R (R Z1653 u80 80) u88 88),Z5097,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u16 Z2450 16),(R (R Z5647 u60 60) u124 124),(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨(R u126 Z3293 126),Z6598,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3339,Z6678,(R u1 Z11 1)⟩,⟨Z983,Z4234,Z7846,Z983⟩,⟨Z1771,Z5120,Z1771,Z1771⟩,⟨(R u49 Z2495 49),Z5692,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z244,Z3563,(R (R Z6859 u68 68) u104 104),Z244⟩,⟨Z1193,(R Z4523 u103 103),Z1193,Z1193⟩,⟨(R (R Z1971 u98 98) u104 104),(R Z5227 u103 103),(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2660,(R (R Z5815 u60 60) u124 124),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z447 65),Z3735,Z7499,(R u65 Z447 65)⟩,⟨Z1377,(R (R Z4712 u60 60) u124 124),Z1377,Z1377⟩,⟨(R Z2184 u98 98),(R (R (R Z5416 u20 20) u60 60) u124 124),(R Z2184 u98 98),(R Z2184 u98 98)⟩,⟨Z2835,Z6078,Z2835,Z2835⟩⟩,⟨⟨(R u16 Z682 16),(R Z3995 u8 8),(R Z7683 u88 88),(R u16 Z682 16)⟩,⟨(R u29 Z1506 29),(R (R (R Z4865 u8 8) u60 60) u124 124),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2317 109),Z5541,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3046 u124 124),Z6430,(R Z3046 u124 124),(R Z3046 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3386,(R (R Z6756 u68 68) u104 104),Z35⟩,⟨(R u29 Z1056 29),(R Z4276 u20 20),(R u29 Z1056 29),(R u29 Z1056 29)⟩,⟨Z1820,Z5141,Z1820,Z1820⟩,⟨(R u113 Z2518 113),Z5721,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z285,Z3594,(R Z6951 u104 104),Z285⟩,⟨Z1254,Z4576,Z1254,Z1254⟩,⟨Z1998,(R Z5287 u103 103),Z1998,Z1998⟩,⟨(R u113 Z2708 113),(R (R Z5844 u60 60) u124 124),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u76 Z499 76),Z3792,(R Z7541 u104 104),(R u76 Z499 76)⟩,⟨Z1406,(R (R (R Z4765 u8 8) u60 60) u124 124),Z1406,Z1406⟩,⟨Z2213,Z5453,Z2213,Z2213⟩,⟨Z2856,Z6142,Z2856,Z2856⟩⟩,⟨⟨(R Z771 u80 80),(R (R (R Z4040 u8 8) u60 60) u124 124),(R Z7738 u98 98),(R Z771 u80 80)⟩,⟨(R u29 Z1557 29),(R Z5057 u20 20),(R u29 Z1557 29),(R u29 Z1557 29)⟩,⟨(R u109 Z2357 109),Z5568,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u126 (R Z3209 u125 125) 126),(R Z6494 u98 98),(R u126 (R Z3209 u125 125) 126),(R u126 (R Z3209 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3471,(R (R (R Z6819 u68 68) u88 88) u98 98),(R u1 Z90 1)⟩,⟨Z1111,Z4370,Z1111,Z1111⟩,⟨Z1836,(R Z5165 u103 103),Z1836,Z1836⟩,⟨(R u113 Z2552 113),(R (R Z5744 u60 60) u124 124),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z315,Z3645,(R Z7145 u104 104),Z315⟩,⟨Z1315,(R (R Z4611 u60 60) u124 124),Z1315,Z1315⟩,⟨(R Z2053 u8 8),(R Z5318 u20 20),(R Z2053 u8 8),(R Z2053 u8 8)⟩,⟨Z2764,(R Z5954 u68 68),Z2764,Z2764⟩⟩,⟨⟨(R u76 Z541 76),Z3827,Z7614,(R u76 Z541 76)⟩,⟨Z1444,(R (R Z4792 u8 8) u20 20),Z1444,Z1444⟩,⟨Z2239,(R Z5481 u103 103),Z2239,Z2239⟩,⟨(R (R Z2890 u88 88) u104 104),Z6230,(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4159 u103 103),(R Z7764 u98 98),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u93 Z1595 93),(R Z5083 u20 20),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u45 Z2395 45),(R (R Z5605 u60 60) u124 124),(R u45 Z2395 45),(R u45 Z2395 45)⟩,⟨(R Z3260 u125 125),(R Z6554 u98 98),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R (R (R Z162 u8 8) u12 12) u20 20),Z3528,(R (R Z6843 u68 68) u98 98),(R (R (R Z162 u8 8) u12 12) u20 20)⟩,⟨Z1153,Z4432,Z1153,Z1153⟩,⟨(R Z1920 u103 103),Z5186,(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨(R u113 Z2602 113),(R (R Z5787 u60 60) u124 124),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z350 u103 103),Z3689,(R Z7312 u104 104),(R Z350 u103 103)⟩,⟨Z1355,Z4655,Z1355,Z1355⟩,⟨Z2145,(R (R Z5374 u20 20) u103 103),Z2145,Z2145⟩,⟨Z2795,(R Z6014 u68 68),Z2795,Z2795⟩⟩,⟨⟨(R u76 Z601 76),Z3875,(R Z7654 u88 88),(R u76 Z601 76)⟩,⟨(R u29 Z1483 29),(R Z4827 u8 8),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u76 Z2281 76),Z5516,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨(R u126 Z2978 126),(R Z6370 u104 104),(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z931,(R Z4190 u20 20),(R Z7800 u104 104),Z931⟩,⟨(R (R Z1657 u80 80) u88 88),Z5103,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u16 Z2454 16),Z5656,(R u16 Z2454 16),(R u16 Z2454 16)⟩,⟨Z3300,(R Z6613 u104 104),Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3355,Z6690,(R u65 Z20 65)⟩,⟨Z988,Z4240,Z988,Z988⟩,⟨Z1787,Z5126,Z1787,Z1787⟩,⟨(R u113 Z2506 113),Z5697,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z264,Z3569,(R Z6863 u68 68),Z264⟩,⟨(R Z1198 u88 88),Z4536,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨(R Z1975 u98 98),Z5242,(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2670,(R Z5824 u103 103),Z2670,Z2670⟩⟩,⟨⟨Z466,Z3741,(R Z7505 u88 88),Z466⟩,⟨Z1383,(R (R Z4727 u60 60) u124 124),Z1383,Z1383⟩,⟨Z2189,Z5426,Z2189,Z2189⟩,⟨(R Z2839 u103 103),Z6094,(R Z2839 u103 103),(R Z2839 u103 103)⟩⟩,⟨⟨Z688,(R Z4013 u8 8),(R (R Z7689 u98 98) u104 104),Z688⟩,⟨(R u93 Z1529 93),(R (R (R Z4873 u8 8) u60 60) u124 124),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u109 Z2322 109),(R (R Z5548 u60 60) u124 124),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3050 u124 124),Z6446,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3417,(R (R Z6769 u68 68) u98 98),(R u1 Z39 1)⟩,⟨(R u93 Z1077 93),(R Z4294 u20 20),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1824,Z5147,Z1824,Z1824⟩,⟨Z2522,(R Z5728 u103 103),Z2522,Z2522⟩⟩,⟨⟨Z289,Z3614,(R Z7012 u104 104),Z289⟩,⟨(R u29 Z1267 29),Z4587,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2002,Z5293,Z2002,Z2002⟩,⟨(R u113 Z2720 113),(R (R Z5854 u60 60) u124 124),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z503,Z3797,(R Z7545 u104 104),Z503⟩,⟨Z1410,(R Z4772 u8 8),Z1410,Z1410⟩,⟨Z2221,Z5458,Z2221,Z2221⟩,⟨Z2861,Z6158,Z2861,Z2861⟩⟩,⟨⟨Z776,(R Z4126 u20 20),(R (R Z7742 u98 98) u104 104),Z776⟩,⟨(R u29 Z1567 29),(R Z5065 u103 103),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R (R Z5574 u60 60) u124 124),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,⟨Z3233,Z6510,Z3233,Z3233⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3489,(R (R Z6823 u68 68) u88 88),(R u1 Z100 1)⟩,⟨Z1119,Z4387,Z1119,Z1119⟩,⟨(R (R Z1865 u98 98) u104 104),(R (R (R Z5169 u60 60) u103 103) u124 124),(R (R Z1865 u98 98) u104 104),(R (R Z1865 u98 98) u104 104)⟩,⟨Z2575,(R (R Z5751 u60 60) u124 124),Z2575,Z2575⟩⟩,⟨⟨(R Z321 u8 8),Z3671,(R Z7203 u88 88),(R Z321 u8 8)⟩,⟨Z1327,Z4620,Z1327,Z1327⟩,⟨(R u45 Z2084 45),(R Z5335 u20 20),(R u45 Z2084 45),(R u45 Z2084 45)⟩,⟨Z2772,(R Z5974 u68 68),Z2772,Z2772⟩⟩,⟨⟨(R u76 Z545 76),Z3832,Z7629,(R u76 Z545 76)⟩,⟨(R u76 Z1451 76),(R Z4802 u8 8),(R u76 Z1451 76),(R u76 Z1451 76)⟩,⟨Z2243,(R (R (R Z5485 u60 60) u103 103) u124 124),Z2243,Z2243⟩,⟨(R u49 Z2895 49),(R Z6254 u98 98),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4170,(R Z7772 u104 104),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1617,Z5088,Z1617,Z1617⟩,⟨(R u109 Z2409 109),(R Z5626 u103 103),(R u109 Z2409 109),(R u109 Z2409 109)⟩,⟨Z3272,(R Z6566 u98 98),Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u20 20),Z3534,(R (R Z6847 u68 68) u98 98),(R (R (R Z166 u8 8) u12 12) u20 20)⟩,⟨Z1158,Z4475,Z1158,Z1158⟩,⟨Z1935,(R Z5193 u20 20),Z1935,Z1935⟩,⟨(R u113 Z2612 113),(R Z5795 u103 103),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R (R (R Z401 u68 68) u80 80) u104 104),Z3708,(R Z7342 u88 88),(R (R (R Z401 u68 68) u80 80) u104 104)⟩,⟨Z1359,Z4671,Z1359,Z1359⟩,⟨Z2152,(R Z5385 u20 20),Z2152,Z2152⟩,⟨Z2807,(R Z6026 u68 68),Z2807,Z2807⟩⟩,⟨⟨(R u76 (R Z615 u68 68) 76),Z3883,(R (R Z7661 u88 88) u104 104),(R u76 (R Z615 u68 68) 76)⟩,⟨(R u93 Z1487 93),(R Z4840 u8 8),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u45 Z2298 45),(R Z5524 u103 103),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u126 Z2991 126),Z6382,(R u126 Z2991 126),(R u126 Z2991 126)⟩⟩,⟨⟨Z936,Z4207,(R Z7804 u104 104),Z936⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5107 u103 103),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2473,Z5662,Z2473,Z2473⟩,⟨Z3310,(R Z6622 u104 104),Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3365,Z6699,(R u65 Z24 65)⟩,⟨Z1030,Z4250,Z1030,Z1030⟩,⟨Z1800,Z5131,Z1800,Z1800⟩,⟨(R u113 Z2510 113),(R (R Z5706 u60 60) u124 124),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3577,(R Z6872 u68 68),(R Z270 u8 8)⟩,⟨Z1205,(R (R Z4542 u60 60) u124 124),Z1205,Z1205⟩,⟨Z1982,Z5261,Z1982,Z1982⟩,⟨Z2677,(R Z5831 u103 103),Z2677,Z2677⟩⟩,⟨⟨(R u76 Z486 76),Z3761,(R Z7510 u88 88),(R u76 Z486 76)⟩,⟨Z1394,(R Z4753 u8 8),Z1394,Z1394⟩,⟨Z2199,Z5438,Z2199,Z2199⟩,⟨Z2844,Z6114,Z2844,Z2844⟩⟩,⟨⟨(R Z718 u80 80),(R (R Z4020 u8 8) u103 103),Z7725,(R Z718 u80 80)⟩,⟨(R u126 (R u93 Z1533 93) 126),(R (R (R (R Z4880 u8 8) u60 60) u103 103) u124 124),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨Z2329,Z5558,Z2329,Z2329⟩,⟨(R u126 Z3198 126),(R (R Z6462 u88 88) u104 104),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3451,(R (R Z6796 u68 68) u98 98),(R u1 Z44 1)⟩,⟨Z1095,(R Z4310 u20 20),Z1095,Z1095⟩,⟨Z1828,(R (R Z5154 u60 60) u124 124),Z1828,Z1828⟩,⟨(R u49 Z2526 49),Z5733,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z294,Z3620,(R Z7087 u104 104),Z294⟩,⟨(R u93 Z1287 93),(R Z4592 u103 103),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2033,Z5303,Z2033,Z2033⟩,⟨Z2738,(R (R Z5861 u60 60) u124 124),Z2738,Z2738⟩⟩,⟨⟨Z525,Z3811,(R (R Z7570 u88 88) u104 104),Z525⟩,⟨Z1414,(R (R Z4776 u8 8) u103 103),Z1414,Z1414⟩,⟨Z2229,Z5463,Z2229,Z2229⟩,⟨Z2866,(R Z6186 u88 88),Z2866,Z2866⟩⟩,⟨⟨(R u16 Z793 16),Z4142,(R (R Z7746 u98 98) u104 104),(R u16 Z793 16)⟩,⟨(R u93 Z1581 93),(R (R Z5070 u60 60) u124 124),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u126 (R u109 Z2365 109) 126),(R (R Z5581 u60 60) u124 124),(R u126 (R u109 Z2365 109) 126),(R u126 (R u109 Z2365 109) 126)⟩,⟨Z3242,(R Z6534 u98 98),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R (R Z6829 u68 68) u98 98),(R u1 Z104 1)⟩,⟨(R Z1142 u88 88),Z4399,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R (R Z1869 u68 68) u104 104),(R (R Z5175 u60 60) u124 124),(R (R Z1869 u68 68) u104 104),(R (R Z1869 u68 68) u104 104)⟩,⟨(R u49 Z2579 49),(R Z5764 u103 103),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z329,Z3677,(R (R Z7249 u98 98) u104 104),Z329⟩,⟨Z1341,(R Z4634 u103 103),Z1341,Z1341⟩,⟨(R u109 Z2115 109),(R (R (R Z5349 u20 20) u60 60) u124 124),(R u109 Z2115 109),(R u109 Z2115 109)⟩,⟨Z2776,(R (R Z5983 u68 68) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z550,Z3850,(R Z7639 u88 88),Z550⟩,⟨(R u29 Z1469 29),(R Z4809 u8 8),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R Z2264 u12 12),Z5493,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R u113 Z2928 113),Z6274,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z907 u20 20),Z4176,Z7776,(R Z907 u20 20)⟩,⟨(R u16 Z1625 16),Z5093,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u109 Z2421 109),Z5638,(R u109 Z2421 109),(R u109 Z2421 109)⟩,⟨(R (R Z3286 u60 60) u62 62),Z6586,(R (R Z3286 u60 60) u62 62),(R (R Z3286 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3542,(R Z6851 u68 68),(R u1 Z200 1)⟩,⟨Z1169,Z4487,Z1169,Z1169⟩,⟨Z1943,(R Z5199 u20 20),Z1943,Z1943⟩,⟨(R u113 Z2616 113),Z5801,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104),Z3716,(R Z7372 u104 104),(R (R (R (R Z405 u68 68) u80 80) u88 88) u104 104)⟩,⟨Z1364,Z4691,Z1364,Z1364⟩,⟨Z2157,(R (R Z5390 u20 20) u103 103),Z2157,Z2157⟩,⟨Z2812,Z6046,Z2812,Z2812⟩⟩,⟨⟨(R u45 (R u29 Z628 29) 45),Z3892,(R (R Z7665 u88 88) u104 104),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1493 93),(R Z4852 u8 8),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 Z2305 45),(R (R Z5529 u60 60) u124 124),(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3018,Z6394,Z3018,Z3018⟩⟩,⟨⟨(R Z960 u20 20),Z4216,(R Z7810 u104 104),(R Z960 u20 20)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5111,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2485 u80 80) u104 104),(R (R Z5677 u60 60) u124 124),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3319,Z6638,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3333,Z6666,(R u1 Z5 1)⟩,⟨Z971,(R Z4224 u103 103),Z7833,Z971⟩,⟨Z1737,Z5117,Z1737,Z1737⟩,⟨(R u49 Z2492 49),Z5688,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3550,(R (R Z6856 u68 68) u104 104),(R u65 Z227 65)⟩,⟨Z1190,Z4511,Z1190,Z1190⟩,⟨Z1949,Z5211,Z1949,Z1949⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z5808 u60 60) u124 124),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z440 65),Z3729,Z7394,(R u65 Z440 65)⟩,⟨Z1370,Z4707,Z1370,Z1370⟩,⟨Z2165,(R Z5407 u20 20),Z2165,Z2165⟩,⟨Z2828,Z6066,Z2828,Z2828⟩⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z3991 u8 8),(R Z7674 u88 88),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u29 Z1502 29),(R Z4859 u8 8),(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u109 Z2313 109),Z5536,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3042,(R Z6418 u104 104),Z3042,Z3042⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3375,(R (R Z6723 u68 68) u104 104),(R u65 Z29 65)⟩,⟨(R (R Z1041 u68 68) u88 88),(R Z4270 u20 20),(R (R Z1041 u68 68) u88 88),(R (R Z1041 u68 68) u88 88)⟩,⟨(R Z1817 u103 103),Z5138,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u113 Z2515 113),(R Z5717 u103 103),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z281,Z3589,(R Z6880 u68 68),Z281⟩,⟨(R Z1225 u8 8),Z4556,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z1989,(R (R Z5274 u60 60) u124 124),Z1989,Z1989⟩,⟨(R u49 Z2682 49),(R (R Z5840 u60 60) u124 124),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u76 Z496 76),Z3767,(R Z7531 u104 104),(R u76 Z496 76)⟩,⟨Z1402,(R (R Z4760 u8 8) u103 103),Z1402,Z1402⟩,⟨Z2210,Z5448,Z2210,Z2210⟩,⟨Z2852,(R Z6131 u98 98),Z2852,Z2852⟩⟩,⟨⟨(R u16 Z729 16),(R Z4036 u8 8),(R Z7735 u98 98),(R u16 Z729 16)⟩,⟨(R u29 Z1554 29),(R (R (R Z4898 u8 8) u60 60) u124 124),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u45 Z2336 45),(R (R (R Z5563 u60 60) u103 103) u124 124),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u126 (R Z3206 u125 125) 126),(R Z6482 u88 88),(R u126 (R Z3206 u125 125) 126),(R u126 (R Z3206 u125 125) 126)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),Z3458,(R Z6809 u68 68),(R (R Z87 u68 68) u98 98)⟩,⟨Z1107,(R Z4339 u103 103),Z1107,Z1107⟩,⟨Z1833,Z5161,Z1833,Z1833⟩,⟨(R u49 Z2532 49),(R (R Z5740 u60 60) u124 124),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z299,Z3639,(R Z7117 u88 88),Z299⟩,⟨Z1309,Z4604,Z1309,Z1309⟩,⟨Z2042,(R (R Z5311 u60 60) u124 124),Z2042,Z2042⟩,⟨Z2757,(R Z5923 u104 104),Z2757,Z2757⟩⟩,⟨⟨(R Z536 u12 12),Z3823,(R Z7597 u104 104),(R Z536 u12 12)⟩,⟨Z1440,(R (R Z4789 u8 8) u20 20),Z1440,Z1440⟩,⟨Z2236,Z5477,Z2236,Z2236⟩,⟨(R Z2887 u104 104),Z6210,(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4154,(R Z7754 u98 98),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u93 Z1592 93),(R Z5079 u20 20),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u45 Z2386 45),(R Z5600 u103 103),(R u45 Z2386 45),(R u45 Z2386 45)⟩,⟨Z3255,(R Z6543 u98 98),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3506,(R (R (R Z6840 u68 68) u98 98) u104 104),(R u65 Z129 65)⟩,⟨Z1148,(R (R Z4412 u60 60) u124 124),Z1148,Z1148⟩,⟨(R u45 Z1886 45),Z5182,(R u45 Z1886 45),(R u45 Z1886 45)⟩,⟨(R u49 Z2590 49),(R (R Z5780 u60 60) u124 124),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z343,Z3684,Z7285,Z343⟩,⟨Z1350,(R Z4647 u103 103),Z1350,Z1350⟩,⟨Z2136,(R Z5368 u20 20),Z2136,Z2136⟩,⟨Z2787,(R Z6002 u68 68),Z2787,Z2787⟩⟩,⟨⟨Z564,Z3861,(R (R Z7648 u88 88) u98 98),Z564⟩,⟨(R u29 Z1478 29),(R (R Z4818 u8 8) u103 103),(R u29 Z1478 29),(R u29 Z1478 29)⟩,⟨(R u76 Z2272 76),Z5502,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z2946,(R Z6362 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z926,Z4185,(R Z7797 u104 104),Z926⟩,⟨(R Z1654 u88 88),Z5098,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u16 Z2451 16),(R (R Z5651 u60 60) u124 124),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨(R u126 Z3294 126),(R Z6602 u104 104),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3351,Z6681,(R u1 Z12 1)⟩,⟨Z984,Z4235,Z7848,Z984⟩,⟨Z1772,Z5121,Z1772,Z1772⟩,⟨(R u49 Z2497 49),Z5693,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z247,Z3564,(R (R Z6860 u68 68) u104 104),Z247⟩,⟨(R Z1195 u88 88),(R Z4524 u103 103),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨(R (R Z1972 u98 98) u104 104),Z5230,(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2661,(R Z5819 u103 103),Z2661,Z2661⟩⟩,⟨⟨(R u65 Z452 65),Z3737,(R (R Z7502 u88 88) u98 98),(R u65 Z452 65)⟩,⟨Z1380,Z4718,Z1380,Z1380⟩,⟨Z2185,Z5420,Z2185,Z2185⟩,⟨(R Z2836 u103 103),Z6082,(R Z2836 u103 103),(R Z2836 u103 103)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4007 u8 8),(R Z7684 u88 88),(R u16 Z683 16)⟩,⟨(R u29 Z1508 29),(R (R Z4868 u8 8) u103 103),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R u109 Z2318 109),Z5542,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R Z3047 u124 124),Z6434,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,(R Z6758 u68 68),(R u1 Z36 1)⟩,⟨Z1065,(R Z4278 u20 20),Z1065,Z1065⟩,⟨Z1821,Z5142,Z1821,Z1821⟩,⟨(R u113 Z2519 113),(R (R Z5722 u60 60) u124 124),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z286,Z3595,(R (R Z6974 u88 88) u104 104),Z286⟩,⟨(R u29 Z1255 29),(R (R Z4578 u60 60) u124 124),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z1999,(R Z5288 u103 103),Z1999,Z1999⟩,⟨(R u113 Z2713 113),Z5846,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u76 Z500 76),Z3793,(R Z7542 u104 104),(R u76 Z500 76)⟩,⟨Z1407,(R Z4767 u8 8),Z1407,Z1407⟩,⟨Z2215,Z5455,Z2215,Z2215⟩,⟨Z2858,Z6146,Z2858,Z2858⟩⟩,⟨⟨(R Z772 u80 80),(R Z4047 u8 8),(R Z7739 u98 98),(R Z772 u80 80)⟩,⟨(R u29 Z1564 29),Z5058,(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R (R Z5569 u60 60) u124 124),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,⟨Z3211,Z6498,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3472,(R (R Z6820 u68 68) u88 88),(R u1 Z91 1)⟩,⟨Z1114,Z4378,Z1114,Z1114⟩,⟨Z1837,(R Z5166 u103 103),Z1837,Z1837⟩,⟨(R u113 Z2553 113),Z5746,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z316,Z3647,Z7154,Z316⟩,⟨Z1321,(R (R Z4612 u60 60) u124 124),Z1321,Z1321⟩,⟨(R Z2055 u8 8),(R (R (R Z5324 u20 20) u60 60) u124 124),(R Z2055 u8 8),(R Z2055 u8 8)⟩,⟨(R u126 Z2768 126),(R Z5958 u68 68),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u76 Z542 76),Z3829,Z7615,(R u76 Z542 76)⟩,⟨(R u76 Z1445 76),(R (R Z4795 u8 8) u20 20),(R u76 Z1445 76),(R u76 Z1445 76)⟩,⟨Z2240,(R Z5482 u103 103),Z2240,Z2240⟩,⟨(R (R Z2891 u88 88) u104 104),Z6238,(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4160 u103 103),(R Z7769 u104 104),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1604,(R Z5084 u20 20),Z1604,Z1604⟩,⟨(R u45 Z2396 45),Z5608,(R u45 Z2396 45),(R u45 Z2396 45)⟩,⟨(R Z3261 u125 125),(R Z6558 u98 98),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u12 12),Z3530,(R (R Z6844 u68 68) u98 98),(R (R Z163 u8 8) u12 12)⟩,⟨Z1154,(R Z4439 u103 103),Z1154,Z1154⟩,⟨Z1924,(R (R Z5187 u60 60) u124 124),Z1924,Z1924⟩,⟨(R u113 Z2603 113),(R Z5790 u103 103),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z351 u103 103),Z3690,Z7323,(R Z351 u103 103)⟩,⟨Z1356,Z4659,Z1356,Z1356⟩,⟨Z2146,(R Z5376 u20 20),Z2146,Z2146⟩,⟨Z2796,(R Z6018 u68 68),Z2796,Z2796⟩⟩,⟨⟨(R u76 Z607 76),Z3880,(R Z7656 u88 88),(R u76 Z607 76)⟩,⟨(R u93 Z1484 93),(R (R (R Z4835 u8 8) u60 60) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u76 Z2283 76),(R (R Z5518 u60 60) u124 124),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨(R u126 Z2979 126),(R Z6371 u104 104),(R u126 Z2979 126),(R u126 Z2979 126)⟩⟩,⟨⟨Z932,(R Z4192 u20 20),(R Z7801 u104 104),Z932⟩,⟨(R (R Z1658 u80 80) u88 88),Z5104,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u16 Z2455 16),Z5657,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨(R u126 Z3304 126),(R Z6614 u104 104),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3357,Z6693,(R u65 Z21 65)⟩,⟨Z1017,(R (R Z4242 u60 60) u124 124),Z1017,Z1017⟩,⟨Z1788,Z5127,Z1788,Z1788⟩,⟨(R u113 Z2507 113),(R (R Z5699 u60 60) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z265,Z3572,(R Z6864 u68 68),Z265⟩,⟨(R Z1199 u88 88),Z4538,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R Z1976 u98 98) u104 104),(R (R Z5244 u60 60) u124 124),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2673,(R (R (R Z5825 u60 60) u103 103) u124 124),Z2673,Z2673⟩⟩,⟨⟨Z478,Z3756,(R Z7506 u88 88),Z478⟩,⟨Z1390,(R (R Z4728 u60 60) u124 124),Z1390,Z1390⟩,⟨Z2191,(R (R Z5428 u60 60) u124 124),Z2191,Z2191⟩,⟨Z2840,Z6098,Z2840,Z2840⟩⟩,⟨⟨Z696,(R Z4015 u8 8),(R Z7697 u104 104),Z696⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z4875 u8 8),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u109 Z2324 109),Z5553,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3051,(R Z6450 u88 88),Z3051,Z3051⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3422,(R Z6770 u68 68),(R u1 Z41 1)⟩,⟨(R u93 Z1082 93),(R Z4298 u20 20),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1825,Z5148,Z1825,Z1825⟩,⟨(R u49 Z2523 49),(R (R (R Z5729 u60 60) u103 103) u124 124),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z290,Z3615,(R Z7014 u104 104),Z290⟩,⟨Z1278,Z4588,Z1278,Z1278⟩,⟨Z2003,(R (R Z5295 u60 60) u124 124),Z2003,Z2003⟩,⟨(R Z2731 u125 125),Z5856,(R Z2731 u125 125),(R Z2731 u125 125)⟩⟩,⟨⟨Z510,Z3799,Z7551,Z510⟩,⟨Z1411,(R Z4773 u8 8),Z1411,Z1411⟩,⟨Z2223,Z5459,Z2223,Z2223⟩,⟨Z2862,Z6162,Z2862,Z2862⟩⟩,⟨⟨(R u16 Z780 16),(R Z4128 u20 20),(R (R Z7743 u98 98) u104 104),(R u16 Z780 16)⟩,⟨(R u29 Z1568 29),Z5066,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨(R u109 Z2362 109),Z5576,(R u109 Z2362 109),(R u109 Z2362 109)⟩,⟨Z3234,Z6514,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3491,(R (R Z6825 u68 68) u88 88),(R u1 Z101 1)⟩,⟨Z1120,(R Z4390 u103 103),Z1120,Z1120⟩,⟨(R (R (R Z1866 u68 68) u98 98) u104 104),(R Z5171 u103 103),(R (R (R Z1866 u68 68) u98 98) u104 104),(R (R (R Z1866 u68 68) u98 98) u104 104)⟩,⟨(R u49 Z2576 49),(R Z5753 u103 103),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z323 u8 8),Z3672,(R Z7207 u104 104),(R Z323 u8 8)⟩,⟨Z1328,(R Z4627 u103 103),Z1328,Z1328⟩,⟨(R u45 Z2089 45),(R (R (R Z5337 u20 20) u60 60) u124 124),(R u45 Z2089 45),(R u45 Z2089 45)⟩,⟨Z2773,(R Z5978 u68 68),Z2773,Z2773⟩⟩,⟨⟨(R u76 Z546 76),Z3837,Z7632,(R u76 Z546 76)⟩,⟨(R u76 Z1453 76),(R Z4804 u8 8),(R u76 Z1453 76),(R u76 Z1453 76)⟩,⟨Z2244,(R Z5487 u103 103),Z2244,Z2244⟩,⟨Z2916,Z6258,Z2916,Z2916⟩⟩,⟨⟨Z883,Z4172,(R Z7773 u104 104),Z883⟩,⟨(R u16 Z1620 16),Z5090,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨(R u109 Z2411 109),(R Z5627 u103 103),(R u109 Z2411 109),(R u109 Z2411 109)⟩,⟨Z3273,(R Z6570 u104 104),Z3273,Z3273⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u8 8) u12 12) u20 20),Z3536,(R (R Z6848 u68 68) u104 104),(R (R (R Z167 u8 8) u12 12) u20 20)⟩,⟨Z1160,Z4476,Z1160,Z1160⟩,⟨Z1936,(R Z5194 u20 20),Z1936,Z1936⟩,⟨(R u113 Z2613 113),Z5796,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),Z3710,(R Z7353 u98 98),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1360,(R (R Z4682 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2154,(R Z5386 u20 20),Z2154,Z2154⟩,⟨Z2809,Z6030,Z2809,Z2809⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u80 80),Z3884,(R (R Z7662 u88 88) u104 104),(R (R u76 (R Z616 u68 68) 76) u80 80)⟩,⟨(R u93 Z1489 93),(R (R (R Z4846 u8 8) u60 60) u124 124),(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u45 Z2299 45),Z5526,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R Z2996 u124 124),Z6386,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z953,Z4210,(R Z7806 u104 104),Z953⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5108,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2482 u104 104),(R (R Z5669 u60 60) u124 124),(R Z2482 u104 104),(R Z2482 u104 104)⟩,⟨(R Z3315 u124 124),(R Z6626 u104 104),(R Z3315 u124 124),(R Z3315 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3366,Z6702,(R u65 Z25 65)⟩,⟨(R (R Z1036 u68 68) u88 88),Z4251,(R (R Z1036 u68 68) u88 88),(R (R Z1036 u68 68) u88 88)⟩,⟨(R Z1812 u103 103),Z5132,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2511 113),Z5708,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z273 u8 8),Z3578,(R Z6873 u68 68),(R Z273 u8 8)⟩,⟨Z1210,(R (R Z4543 u60 60) u124 124),Z1210,Z1210⟩,⟨Z1983,Z5262,Z1983,Z1983⟩,⟨(R Z2678 u124 124),(R (R (R Z5832 u60 60) u103 103) u124 124),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u76 Z488 76),Z3762,(R Z7511 u88 88),(R u76 Z488 76)⟩,⟨Z1395,(R Z4756 u8 8),Z1395,Z1395⟩,⟨Z2203,(R (R Z5440 u60 60) u124 124),Z2203,Z2203⟩,⟨Z2846,Z6118,Z2846,Z2846⟩⟩,⟨⟨(R Z719 u80 80),(R Z4023 u8 8),Z7729,(R Z719 u80 80)⟩,⟨(R u93 Z1534 93),(R (R Z4882 u8 8) u103 103),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u45 Z2330 45),(R Z5559 u103 103),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u126 Z3201 126),(R Z6466 u88 88),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3452,(R Z6797 u68 68),(R u1 Z45 1)⟩,⟨Z1096,Z4314,Z1096,Z1096⟩,⟨Z1829,Z5156,Z1829,Z1829⟩,⟨(R u49 Z2528 49),Z5734,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z295,Z3632,Z7100,Z295⟩,⟨(R u93 Z1292 93),Z4595,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2035,(R (R Z5304 u60 60) u124 124),Z2035,Z2035⟩,⟨Z2746,(R (R Z5863 u60 60) u124 124),Z2746,Z2746⟩⟩,⟨⟨Z528,Z3813,(R Z7571 u88 88),Z528⟩,⟨(R (R Z1434 u12 12) u20 20),(R Z4779 u8 8),(R (R Z1434 u12 12) u20 20),(R (R Z1434 u12 12) u20 20)⟩,⟨Z2231,Z5464,Z2231,Z2231⟩,⟨Z2867,Z6190,Z2867,Z2867⟩⟩,⟨⟨(R u16 (R (R Z798 u8 8) u12 12) 16),Z4146,(R (R Z7747 u98 98) u104 104),(R u16 (R (R Z798 u8 8) u12 12) 16)⟩,⟨(R u93 Z1582 93),(R Z5073 u20 20),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2382,(R (R Z5585 u60 60) u124 124),Z2382,Z2382⟩,⟨Z3244,(R Z6535 u98 98),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3498,(R Z6830 u68 68),(R u65 Z125 65)⟩,⟨(R Z1143 u88 88),Z4402,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R (R (R Z1870 u68 68) u98 98) u104 104),Z5177,(R (R (R Z1870 u68 68) u98 98) u104 104),(R (R (R Z1870 u68 68) u98 98) u104 104)⟩,⟨(R u49 Z2586 49),(R (R (R Z5765 u60 60) u103 103) u124 124),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z331,Z3679,(R Z7251 u98 98),Z331⟩,⟨Z1343,(R Z4636 u103 103),Z1343,Z1343⟩,⟨(R u109 Z2116 109),(R Z5358 u20 20),(R u109 Z2116 109),(R u109 Z2116 109)⟩,⟨(R u126 Z2777 126),(R Z5986 u68 68),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨Z551,Z3852,(R Z7640 u88 88),Z551⟩,⟨(R u29 Z1473 29),(R (R (R Z4810 u8 8) u60 60) u124 124),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R (R Z2267 u12 12) u60 60),Z5495,(R (R Z2267 u12 12) u60 60),(R (R Z2267 u12 12) u60 60)⟩,⟨(R u113 Z2933 113),Z6278,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z908,(R (R Z4177 u60 60) u124 124),Z7778,Z908⟩,⟨(R u16 Z1626 16),(R Z5094 u103 103),(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u109 Z2424 109),(R (R Z5640 u60 60) u124 124),(R u109 Z2424 109),(R u109 Z2424 109)⟩,⟨(R Z3289 u60 60),Z6587,(R Z3289 u60 60),(R Z3289 u60 60)⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3543,(R Z6852 u68 68),(R u1 Z201 1)⟩,⟨Z1170,Z4495,Z1170,Z1170⟩,⟨Z1945,(R (R Z5200 u20 20) u103 103),Z1945,Z1945⟩,⟨(R u113 Z2617 113),Z5803,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z406,Z3718,(R Z7374 u104 104),Z406⟩,⟨Z1366,Z4692,Z1366,Z1366⟩,⟨Z2158,(R (R Z5392 u20 20) u103 103),Z2158,Z2158⟩,⟨Z2815,Z6050,Z2815,Z2815⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z3979 u8 8),(R Z7667 u88 88),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1494 93),(R Z4854 u8 8),(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 Z2306 45),Z5531,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R Z3020 u60 60),Z6398,(R Z3020 u60 60),(R Z3020 u60 60)⟩⟩,⟨⟨Z967,Z4219,(R Z7813 u104 104),Z967⟩,⟨Z1723,(R (R Z5112 u60 60) u124 124),Z1723,Z1723⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z5681 u103 103),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩,⟨Z3320,Z6650,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3335,Z6670,(R u1 Z8 1)⟩,⟨Z972,Z4227,Z7835,Z972⟩,⟨Z1765,Z5118,Z1765,Z1765⟩,⟨(R u49 Z2493 49),Z5689,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3551,(R (R Z6857 u68 68) u104 104),(R u65 Z232 65)⟩,⟨Z1191,Z4519,Z1191,Z1191⟩,⟨Z1950,Z5217,Z1950,Z1950⟩,⟨(R (R Z2653 u20 20) u60 60),(R (R Z5811 u60 60) u124 124),(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩⟩,⟨⟨(R u65 Z441 65),Z3732,(R Z7489 u88 88),(R u65 Z441 65)⟩,⟨Z1374,(R (R Z4710 u60 60) u124 124),Z1374,Z1374⟩,⟨Z2178,(R (R (R Z5409 u20 20) u60 60) u124 124),Z2178,Z2178⟩,⟨Z2831,(R Z6070 u104 104),Z2831,Z2831⟩⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z3992 u8 8),(R Z7678 u88 88),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u29 Z1503 29),(R (R Z4860 u8 8) u103 103),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2314 109),Z5538,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3043,Z6422,Z3043,Z3043⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3382,(R (R Z6754 u68 68) u98 98),(R u65 Z30 65)⟩,⟨Z1042,(R Z4272 u20 20),Z1042,Z1042⟩,⟨Z1818,Z5139,Z1818,Z1818⟩,⟨(R u113 Z2516 113),Z5718,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z282,Z3591,(R Z6883 u68 68),Z282⟩,⟨(R (R Z1226 u8 8) u20 20),(R Z4559 u103 103),(R (R Z1226 u8 8) u20 20),(R (R Z1226 u8 8) u20 20)⟩,⟨Z1994,Z5278,Z1994,Z1994⟩,⟨(R u49 Z2687 49),Z5842,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u76 Z497 76),Z3769,(R Z7539 u104 104),(R u76 Z497 76)⟩,⟨Z1403,(R Z4763 u8 8),Z1403,Z1403⟩,⟨Z2211,Z5449,Z2211,Z2211⟩,⟨Z2853,Z6134,Z2853,Z2853⟩⟩,⟨⟨Z750,(R (R (R Z4038 u8 8) u60 60) u124 124),(R Z7736 u98 98),Z750⟩,⟨(R u29 Z1555 29),(R Z4900 u8 8),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u45 Z2338 45),(R Z5565 u103 103),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u126 (R Z3207 u125 125) 126),(R Z6486 u88 88),(R u126 (R Z3207 u125 125) 126),(R u126 (R Z3207 u125 125) 126)⟩⟩⟩,⟨⟨⟨Z88,Z3460,(R (R Z6810 u68 68) u104 104),Z88⟩,⟨Z1108,(R (R Z4358 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1834,(R (R Z5162 u60 60) u124 124),Z1834,Z1834⟩,⟨(R u113 Z2549 113),Z5742,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z300,Z3641,Z7124,Z300⟩,⟨Z1310,Z4607,Z1310,Z1310⟩,⟨Z2044,(R Z5313 u20 20),Z2044,Z2044⟩,⟨(R u126 Z2762 126),Z5931,(R u126 Z2762 126),(R u126 Z2762 126)⟩⟩,⟨⟨(R Z537 u12 12),Z3825,Z7601,(R Z537 u12 12)⟩,⟨Z1441,(R (R Z4790 u8 8) u20 20),Z1441,Z1441⟩,⟨Z2237,(R (R Z5478 u60 60) u124 124),Z2237,Z2237⟩,⟨(R Z2888 u88 88),Z6214,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4155,(R Z7757 u98 98),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u93 Z1593 93),(R (R Z5080 u20 20) u103 103),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨(R u45 Z2393 45),Z5601,(R u45 Z2393 45),(R u45 Z2393 45)⟩,⟨(R Z3258 u125 125),(R Z6546 u98 98),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,(R (R Z6841 u68 68) u98 98),(R u65 Z130 65)⟩,⟨Z1149,Z4418,Z1149,Z1149⟩,⟨(R u109 Z1905 109),Z5183,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨(R u49 Z2591 49),(R (R Z5783 u60 60) u124 124),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R Z348 u103 103),Z3686,Z7292,(R Z348 u103 103)⟩,⟨Z1353,(R Z4648 u103 103),Z1353,Z1353⟩,⟨Z2138,(R (R (R Z5370 u20 20) u60 60) u124 124),Z2138,Z2138⟩,⟨Z2790,(R Z6006 u68 68),Z2790,Z2790⟩⟩,⟨⟨(R u76 Z594 76),Z3866,(R (R Z7652 u88 88) u104 104),(R u76 Z594 76)⟩,⟨(R u29 Z1479 29),(R Z4822 u8 8),(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u76 Z2275 76),(R (R Z5503 u60 60) u124 124),(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z2956,Z6366,Z2956,Z2956⟩⟩,⟨⟨Z928,Z4186,(R Z7798 u104 104),Z928⟩,⟨(R Z1655 u80 80),(R (R Z5099 u60 60) u124 124),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2452,Z5654,Z2452,Z2452⟩,⟨Z3298,(R Z6606 u104 104),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,Z6682,(R u1 Z18 1)⟩,⟨Z985,Z4236,Z7851,Z985⟩,⟨Z1782,Z5122,Z1782,Z1782⟩,⟨(R u49 Z2498 49),Z5694,(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z255,Z3566,(R (R Z6861 u68 68) u104 104),Z255⟩,⟨(R Z1196 u88 88),Z4527,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨(R (R Z1973 u98 98) u104 104),(R (R Z5232 u60 60) u124 124),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2664,(R (R (R Z5820 u60 60) u103 103) u124 124),Z2664,Z2664⟩⟩,⟨⟨Z455,Z3738,(R Z7503 u88 88),Z455⟩,⟨Z1381,(R (R Z4725 u60 60) u124 124),Z1381,Z1381⟩,⟨(R Z2186 u98 98),Z5422,(R Z2186 u98 98),(R Z2186 u98 98)⟩,⟨(R Z2837 u103 103),Z6086,(R Z2837 u103 103),(R Z2837 u103 103)⟩⟩,⟨⟨(R u16 Z684 16),(R Z4008 u8 8),(R Z7687 u88 88),(R u16 Z684 16)⟩,⟨(R u93 Z1527 93),(R Z4869 u8 8),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨(R u109 Z2319 109),(R Z5543 u103 103),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3048 u124 124),Z6438,(R Z3048 u124 124),(R Z3048 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3408,(R Z6760 u68 68),(R u1 Z37 1)⟩,⟨(R u93 Z1070 93),(R Z4280 u20 20),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1822,Z5144,Z1822,Z1822⟩,⟨(R u113 Z2520 113),(R Z5725 u103 103),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z287,Z3596,(R Z7001 u104 104),Z287⟩,⟨(R u29 Z1260 29),(R (R Z4579 u60 60) u124 124),(R u29 Z1260 29),(R u29 Z1260 29)⟩,⟨Z2000,(R (R (R Z5289 u60 60) u103 103) u124 124),Z2000,Z2000⟩,⟨(R u113 Z2714 113),(R (R Z5847 u60 60) u124 124),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z501 76),Z3794,(R Z7543 u104 104),(R u76 Z501 76)⟩,⟨Z1408,(R (R Z4768 u8 8) u20 20),Z1408,Z1408⟩,⟨Z2217,(R Z5456 u103 103),Z2217,Z2217⟩,⟨Z2859,Z6150,Z2859,Z2859⟩⟩,⟨⟨(R Z773 u80 80),Z4122,(R Z7740 u98 98),(R Z773 u80 80)⟩,⟨(R u29 Z1565 29),Z5060,(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R u109 Z2359 109),Z5572,(R u109 Z2359 109),(R u109 Z2359 109)⟩,⟨Z3216,(R Z6502 u104 104),Z3216,Z3216⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3475,(R (R (R Z6821 u68 68) u88 88) u104 104),(R u1 Z92 1)⟩,⟨Z1116,Z4384,Z1116,Z1116⟩,⟨Z1838,(R Z5167 u103 103),Z1838,Z1838⟩,⟨(R u113 Z2555 113),(R (R Z5747 u60 60) u124 124),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z319,Z3649,Z7165,Z319⟩,⟨Z1322,Z4618,Z1322,Z1322⟩,⟨(R Z2056 u8 8),(R Z5331 u20 20),(R Z2056 u8 8),(R Z2056 u8 8)⟩,⟨(R u126 Z2769 126),(R Z5962 u68 68),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u76 Z543 76),Z3830,Z7617,(R u76 Z543 76)⟩,⟨(R u76 Z1447 76),(R (R (R (R Z4796 u8 8) u20 20) u60 60) u124 124),(R u76 Z1447 76),(R u76 Z1447 76)⟩,⟨Z2241,(R Z5483 u103 103),Z2241,Z2241⟩,⟨(R (R Z2892 u88 88) u104 104),Z6242,(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4166,(R Z7770 u104 104),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1606,(R (R (R Z5085 u20 20) u60 60) u124 124),Z1606,Z1606⟩,⟨(R u45 Z2397 45),(R (R Z5614 u60 60) u124 124),(R u45 Z2397 45),(R u45 Z2397 45)⟩,⟨(R Z3263 u125 125),(R Z6561 u98 98),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u20 20),Z3531,(R (R Z6845 u68 68) u98 98),(R (R Z164 u8 8) u20 20)⟩,⟨Z1155,(R (R Z4459 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1925,Z5189,Z1925,Z1925⟩,⟨(R u113 Z2604 113),(R Z5792 u103 103),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z352 u103 103),Z3691,(R Z7324 u104 104),(R Z352 u103 103)⟩,⟨Z1357,(R (R Z4663 u60 60) u124 124),Z1357,Z1357⟩,⟨Z2150,(R (R (R Z5379 u20 20) u60 60) u124 124),Z2150,Z2150⟩,⟨Z2797,(R Z6021 u68 68),Z2797,Z2797⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u80 80),Z3881,(R Z7658 u88 88),(R (R u76 (R Z612 u68 68) 76) u80 80)⟩,⟨(R u93 Z1485 93),(R Z4838 u8 8),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u76 Z2286 76),Z5521,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨(R u126 Z2989 126),Z6374,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z933,Z4198,(R Z7802 u104 104),Z933⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5105,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2456,Z5659,Z2456,Z2456⟩,⟨(R u126 Z3305 126),(R Z6615 u104 104),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3359,Z6694,(R u65 Z22 65)⟩,⟨Z1019,(R (R Z4243 u60 60) u124 124),Z1019,Z1019⟩,⟨Z1789,Z5129,Z1789,Z1789⟩,⟨(R u113 Z2508 113),Z5701,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3574,(R Z6868 u68 68),Z267⟩,⟨Z1200,Z4540,Z1200,Z1200⟩,⟨Z1978,(R (R Z5255 u60 60) u124 124),Z1978,Z1978⟩,⟨(R Z2675 u124 124),(R Z5827 u103 103),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z480 u12 12),Z3758,(R Z7508 u88 88),(R Z480 u12 12)⟩,⟨Z1391,(R Z4751 u8 8),Z1391,Z1391⟩,⟨Z2197,Z5434,Z2197,Z2197⟩,⟨Z2841,Z6102,Z2841,Z2841⟩⟩,⟨⟨Z714,(R Z4016 u8 8),Z7701,Z714⟩,⟨(R u93 Z1531 93),(R (R Z4876 u8 8) u103 103),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u109 Z2326 109),Z5555,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),(R (R Z6454 u88 88) u98 98),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3427,(R (R Z6771 u68 68) u104 104),(R u1 Z42 1)⟩,⟨(R u93 Z1083 93),(R (R (R Z4302 u20 20) u60 60) u124 124),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1826,(R Z5149 u103 103),Z1826,Z1826⟩,⟨(R u49 Z2524 49),(R Z5731 u103 103),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z291,Z3618,Z7029,Z291⟩,⟨(R u93 Z1281 93),(R Z4590 u103 103),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2031,(R (R Z5300 u60 60) u124 124),Z2031,Z2031⟩,⟨Z2734,(R (R Z5857 u60 60) u124 124),Z2734,Z2734⟩⟩,⟨⟨Z512,Z3800,Z7559,Z512⟩,⟨Z1412,(R Z4774 u8 8),Z1412,Z1412⟩,⟨Z2224,Z5460,Z2224,Z2224⟩,⟨Z2864,Z6178,Z2864,Z2864⟩⟩,⟨⟨(R u16 Z781 16),Z4134,(R (R Z7744 u98 98) u104 104),(R u16 Z781 16)⟩,⟨(R u29 Z1569 29),Z5068,(R u29 Z1569 29),(R u29 Z1569 29)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R (R Z5578 u60 60) u124 124),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,⟨Z3235,Z6518,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3493,(R (R Z6827 u68 68) u88 88),(R u1 Z102 1)⟩,⟨Z1131,(R Z4391 u103 103),Z1131,Z1131⟩,⟨(R (R (R Z1867 u68 68) u98 98) u104 104),Z5172,(R (R (R Z1867 u68 68) u98 98) u104 104),(R (R (R Z1867 u68 68) u98 98) u104 104)⟩,⟨(R u49 Z2577 49),Z5757,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z325 u8 8),Z3674,(R (R Z7230 u88 88) u104 104),(R Z325 u8 8)⟩,⟨Z1329,(R Z4630 u103 103),Z1329,Z1329⟩,⟨(R u45 Z2090 45),(R Z5343 u20 20),(R u45 Z2090 45),(R u45 Z2090 45)⟩,⟨(R u126 Z2774 126),(R (R Z5981 u68 68) u88 88),(R u126 Z2774 126),(R u126 Z2774 126)⟩⟩,⟨⟨(R u76 Z547 76),Z3843,(R Z7637 u88 88),(R u76 Z547 76)⟩,⟨(R u76 Z1456 76),(R (R Z4805 u8 8) u103 103),(R u76 Z1456 76),(R u76 Z1456 76)⟩,⟨Z2247,Z5490,Z2247,Z2247⟩,⟨(R u113 Z2921 113),(R Z6262 u104 104),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z901,Z4174,(R Z7774 u104 104),Z901⟩,⟨(R u16 Z1623 16),Z5091,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u109 Z2412 109),(R (R (R Z5629 u60 60) u103 103) u124 124),(R u109 Z2412 109),(R u109 Z2412 109)⟩,⟨Z3274,Z6578,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z194,Z3538,(R Z6849 u68 68),Z194⟩,⟨Z1165,Z4479,Z1165,Z1165⟩,⟨Z1937,(R Z5195 u20 20),Z1937,Z1937⟩,⟨(R u113 Z2614 113),Z5798,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),Z3712,(R (R Z7354 u98 98) u104 104),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1362,(R (R Z4683 u60 60) u124 124),Z1362,Z1362⟩,⟨Z2155,(R (R (R Z5387 u20 20) u60 60) u124 124),Z2155,Z2155⟩,⟨Z2810,Z6034,Z2810,Z2810⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u80 80),Z3885,(R (R Z7663 u88 88) u104 104),(R (R u76 (R Z617 u68 68) 76) u80 80)⟩,⟨(R u93 Z1490 93),(R Z4850 u8 8),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u45 Z2302 45),Z5527,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z2999,Z6390,Z2999,Z2999⟩⟩,⟨⟨(R Z957 u20 20),Z4212,(R Z7808 u104 104),(R Z957 u20 20)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5109,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2483 u80 80) u104 104),Z5673,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,⟨Z3317,Z6630,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3368,Z6706,(R u65 Z26 65)⟩,⟨(R (R Z1038 u68 68) u88 88),(R Z4254 u20 20),(R (R Z1038 u68 68) u88 88),(R (R Z1038 u68 68) u88 88)⟩,⟨(R Z1813 u103 103),Z5133,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2512 113),(R Z5709 u103 103),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z275,Z3581,(R Z6876 u68 68),Z275⟩,⟨Z1216,(R (R Z4544 u60 60) u124 124),Z1216,Z1216⟩,⟨Z1984,Z5264,Z1984,Z1984⟩,⟨(R Z2679 u124 124),(R Z5834 u103 103),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u76 Z489 76),Z3763,(R Z7514 u104 104),(R u76 Z489 76)⟩,⟨Z1396,(R Z4757 u8 8),Z1396,Z1396⟩,⟨Z2204,Z5443,Z2204,Z2204⟩,⟨Z2847,(R Z6122 u88 88),Z2847,Z2847⟩⟩,⟨⟨(R Z720 u80 80),(R Z4027 u8 8),Z7732,(R Z720 u80 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R (R Z4886 u8 8) u60 60) u124 124),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u45 Z2331 45),(R Z5560 u103 103),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u126 Z3202 126),(R Z6470 u88 88),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3454,(R (R Z6798 u68 68) u104 104),(R u65 Z66 65)⟩,⟨Z1098,Z4332,Z1098,Z1098⟩,⟨Z1830,(R Z5157 u103 103),Z1830,Z1830⟩,⟨(R u49 Z2529 49),(R (R Z5735 u60 60) u124 124),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z296,Z3633,Z7103,Z296⟩,⟨(R u93 Z1293 93),Z4596,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2036,Z5306,Z2036,Z2036⟩,⟨Z2750,(R (R Z5867 u60 60) u124 124),Z2750,Z2750⟩⟩,⟨⟨Z531,Z3816,(R Z7577 u88 88),Z531⟩,⟨(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z4781 u8 8) u60 60) u124 124),(R (R (R Z1437 u12 12) u20 20) u60 60),(R (R (R Z1437 u12 12) u20 20) u60 60)⟩,⟨Z2232,(R (R Z5470 u60 60) u124 124),Z2232,Z2232⟩,⟨Z2868,(R Z6194 u98 98),Z2868,Z2868⟩⟩,⟨⟨(R u16 (R (R Z799 u8 8) u12 12) 16),Z4147,(R Z7748 u98 98),(R u16 (R (R Z799 u8 8) u12 12) 16)⟩,⟨(R u93 Z1583 93),(R Z5074 u20 20),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u45 Z2383 45),Z5587,(R u45 Z2383 45),(R u45 Z2383 45)⟩,⟨Z3245,(R (R Z6538 u98 98) u104 104),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3501,(R (R Z6831 u68 68) u104 104),(R u65 Z126 65)⟩,⟨(R Z1144 u88 88),Z4406,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1871,Z5178,Z1871,Z1871⟩,⟨(R u49 Z2587 49),(R Z5767 u103 103),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z332,Z3680,(R Z7257 u104 104),Z332⟩,⟨Z1347,(R (R (R Z4638 u60 60) u103 103) u124 124),Z1347,Z1347⟩,⟨(R u109 Z2121 109),(R (R (R Z5360 u20 20) u60 60) u124 124),(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u126 Z2778 126),(R (R Z5990 u68 68) u98 98),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨Z555,Z3854,(R (R Z7643 u88 88) u98 98),Z555⟩,⟨(R u29 Z1474 29),(R Z4814 u8 8),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R (R Z2268 u12 12) u60 60),(R (R Z5496 u60 60) u124 124),(R (R Z2268 u12 12) u60 60),(R (R Z2268 u12 12) u60 60)⟩,⟨(R u113 Z2934 113),Z6350,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z920,(R (R Z4178 u60 60) u124 124),Z7785,Z920⟩,⟨Z1628,Z5095,Z1628,Z1628⟩,⟨(R Z2433 u103 103),(R (R Z5644 u60 60) u124 124),(R Z2433 u103 103),(R Z2433 u103 103)⟩,⟨(R (R Z3290 u60 60) u62 62),Z6590,(R (R Z3290 u60 60) u62 62),(R (R Z3290 u60 60) u62 62)⟩⟩⟩,⟨⟨⟨Z218,Z3545,(R Z6853 u68 68),Z218⟩,⟨Z1172,(R (R Z4502 u60 60) u124 124),Z1172,Z1172⟩,⟨Z1946,(R Z5203 u20 20),Z1946,Z1946⟩,⟨Z2628,(R (R Z5804 u60 60) u124 124),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z408 1),Z3719,Z7382,(R u1 Z408 1)⟩,⟨Z1367,(R (R Z4698 u60 60) u124 124),Z1367,Z1367⟩,⟨Z2159,(R (R (R (R Z5394 u20 20) u60 60) u103 103) u124 124),Z2159,Z2159⟩,⟨Z2818,(R Z6054 u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),(R Z3980 u8 8),(R Z7669 u88 88),(R u45 (R u29 Z638 29) 45)⟩,⟨(R u93 Z1496 93),(R Z4855 u8 8),(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨(R u45 Z2309 45),Z5533,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3023 u60 60),(R Z6402 u88 88),(R Z3023 u60 60),(R Z3023 u60 60)⟩⟩,⟨⟨Z968,Z4220,(R Z7814 u104 104),Z968⟩,⟨Z1734,Z5114,Z1734,Z1734⟩,⟨(R (R Z2487 u80 80) u104 104),(R Z5682 u103 103),(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩,⟨Z3324,Z6654,Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36605 ok36605)
