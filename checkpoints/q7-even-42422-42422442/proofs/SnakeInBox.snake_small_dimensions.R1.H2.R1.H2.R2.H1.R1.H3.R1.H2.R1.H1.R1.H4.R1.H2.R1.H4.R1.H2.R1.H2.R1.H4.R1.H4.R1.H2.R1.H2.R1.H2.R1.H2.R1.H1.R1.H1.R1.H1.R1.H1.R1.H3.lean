import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s37574 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375405) (lf 8707836070477622345764) (lf 57349)) (node (lf 972861642219094152) (lf 109961766567966) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 4362575917) (lf 1130538756467507222) (lf 4362575917) (lf 4362575917)) (node (lf 6241755165) (lf 8707908112678497615880) (lf 6241755165) (lf 6241755165))) (node (node (lf 9731907719) (lf 3178857) (lf 7969876246530466807864) (lf 9731907719)) (node (lf 127005875298439) (lf 100067638165556) (lf 127005875298439) (lf 127005875298439)) (node (lf 127008023044231) (lf 1130522264866586662) (lf 127008023044231) (lf 127008023044231)) (node (lf 7986815079) (lf 140747018469390) (lf 7986815079) (lf 7986815079))) (node (node (lf 87420906365067) (lf 7379517363785671557136) (lf 8707908146763358076998) (lf 87420906365067)) (node (lf 1071961176664227982) (lf 698139315229851656) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1062970472097464516) (lf 972886381565771846) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 132507192058031) (lf 118757322850326) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 702645114753925252) (lf 6641539521041959993372) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101717107957911) (lf 1130485979371716622) (lf 101717107957911) (lf 101717107957911)) (node (lf 135804116164759) (lf 6124994647185017716744) (lf 135804116164759) (lf 135804116164759)) (node (lf 1693418338862694456) (lf 2097200) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 972868784883367974) (lf 1409392645)) (node (lf 10478164998020038606868) (lf 7379508371979579588652) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 4228309039) (lf 2056272) (lf 4228309039) (lf 4228309039)) (node (lf 53332555800657) (lf 129751768203276) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 1138699) (lf 3539321) (lf 9002983986652628320312) (lf 1138699)) (node (lf 127555698213000) (lf 1474612) (lf 127555698213000) (lf 127555698213000)) (node (lf 57730333745221) (lf 10402529328) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781959) (lf 130851816718356) (lf 16577781959) (lf 16577781959))) (node (node (lf 6420178585566483398790) (lf 117657408552976) (lf 1071986461069115472) (lf 6420178585566483398790)) (node (lf 3691421747) (lf 85221278613512) (lf 3691421747) (lf 3691421747)) (node (lf 1071978770662473870) (lf 138004279394384) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 13577312605488510795824) (lf 7231952421693516349462) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 100615582834835) (lf 7379481341585722294300) (lf 100615582834835) (lf 100615582834835)) (node (lf 9076653868811560468630) (lf 1044920335231418382) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 5973401625) (lf 130851011411976) (lf 5973401625) (lf 5973401625)) (node (lf 3293443) (lf 134153572876356) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3162439) (lf 972885277557686320) (lf 7231862348606289805445)) (node (lf 855771350710796430) (lf 8855355984270085161004) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1441187618913452080) (lf 1130494776941264932) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 876647) (lf 8560172032700990390284) (lf 876647) (lf 876647))) (node (node (lf 81000833945388945089052676) (lf 7084252365015470014480) (lf 8707755023276515573828) (lf 81000833945388945089052676)) (node (lf 90673421238059478307651596) (lf 109964048269376) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 128106595131529) (lf 101165472284728) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040960235) (lf 1153022669609173012) (lf 16040960235) (lf 16040960235))) (node (node (lf 79724123619464) (lf 8855211858086892765208) (lf 8781713156148537688168) (lf 79724123619464)) (node (lf 101716973740181) (lf 698139315498287116) (lf 101716973740181) (lf 101716973740181)) (node (lf 101553901350691461164236816) (lf 1130538760896692312) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16309182643) (lf 101166076067876) (lf 16309182643) (lf 16309182643))) (node (node (lf 7895918115861830975622) (lf 7527172387765978988572) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 106115288719513) (lf 882790749048438804) (lf 106115288719513) (lf 106115288719513)) (node (lf 119311374549144) (lf 7231952413996934955016) (lf 119311374549144) (lf 119311374549144)) (node (lf 3408145) (lf 16509747280) (lf 3408145) (lf 3408145)))) (node (node (node (lf 11208351879) (lf 3424599) (lf 130849266335792) (lf 11208351879)) (node (lf 99517413499013) (lf 100067235512366) (lf 99517413499013) (lf 99517413499013)) (node (lf 112163609419908) (lf 1130534359360454692) (lf 112163609419908) (lf 112163609419908)) (node (lf 7852564549) (lf 9530114062) (lf 7852564549) (lf 7852564549))) (node (node (lf 112711552835717) (lf 7527046280379342618640) (lf 8707908145663846449220) (lf 112711552835717)) (node (lf 61026184060943) (lf 117661435084876) (lf 61026184060943) (lf 61026184060943)) (node (lf 1679437) (lf 138001863278660) (lf 1679437) (lf 1679437)) (node (lf 1080994218402152652) (lf 140747421122580) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 15944596496403) (lf 7896071238244798824472) (lf 15944596496403) (lf 15944596496403)) (node (lf 9002857885867424759956) (lf 1130512367516958732) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 48934106488855) (lf 140754334679156) (lf 48934106488855) (lf 48934106488855)) (node (lf 135805928259766) (lf 127554489745446) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 10330428896601853558792) (lf 8855211861385427648542) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548459) (lf 85222217875478) (lf 1548459) (lf 1548459)) (node (lf 1827027) (lf 8707754990291166740488) (lf 1827027) (lf 1827027)) (node (lf 3359007) (lf 134156391448686) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1106053) (lf 3457327) (lf 828753594659766310) (lf 1106053)) (node (lf 972878684850651272) (lf 123155906297886) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 4094009373) (lf 16845684774) (lf 4094009373) (lf 4094009373)) (node (lf 123160135041180) (lf 1153049057083326472) (lf 123160135041180) (lf 123160135041180))) (node (node (lf 13490004103) (lf 3342697) (lf 9002893914660080746552) (lf 13490004103)) (node (lf 15637733541) (lf 7527172400960118521908) (lf 15637733541) (lf 15637733541)) (node (lf 48933166964805) (lf 1071947981182058534) (lf 48933166964805) (lf 48933166964805)) (node (lf 7449927751) (lf 675621311187435540) (lf 7449927751) (lf 7449927751))) (node (node (lf 96216999387271) (lf 7527136352371890192400) (lf 1153055658313941062) (lf 96216999387271)) (node (lf 35737416622097) (lf 16845438984) (lf 35737416622097) (lf 35737416622097)) (node (lf 8707854107422429315212) (lf 1130533262130511942) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080995317913796782) (lf 134150485868566) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 810733705035423876) (lf 86871887822876) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 101717107859607) (lf 747682759824424974) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076798002144061571222) (lf 675614716265152520) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2056427) (lf 118759604551736) (lf 2056427) (lf 2056427)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 1107976775717748774) (lf 4630683653)) (node (lf 121506572181645) (lf 98967589650476) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953575599) (lf 15838961772) (lf 12953575599) (lf 12953575599)) (node (lf 1585320401457348688) (lf 7305649320498383061004) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 13624254603) (lf 3383707) (lf 8781695115361749106744) (lf 13624254603)) (node (lf 11611234443) (lf 8265042165009354391606) (lf 11611234443) (lf 11611234443)) (node (lf 48933703852041) (lf 138004279394352) (lf 48933703852041) (lf 48933703852041)) (node (lf 1908841) (lf 747678907372978196) (lf 1908841) (lf 1908841))) (node (node (lf 44531361898509) (lf 1179664) (lf 1108016358136594512) (lf 44531361898509)) (node (lf 12282388627) (lf 1044920334828765192) (lf 12282388627) (lf 12282388627)) (node (lf 62128917192781) (lf 134150821412944) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347177) (lf 891795194960723990) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 118208171548823) (lf 7527082315773431414812) (lf 118208171548823) (lf 118208171548823)) (node (lf 3825655861) (lf 1130534357884059662) (lf 3825655861) (lf 3825655861)) (node (lf 729161) (lf 7969732104954111623176) (lf 729161) (lf 729161)) (node (lf 3514795) (lf 118760544075846) (lf 3514795) (lf 3514795)))) (node (node (node (lf 2617319431) (lf 3342663) (lf 1107993268392067120) (lf 2617319431)) (node (lf 8191210140077751713934) (lf 117659287601196) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231151800) (lf 1130504672546062372) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 1062926485121794060) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787531) (lf 85771570872336) (lf 972885277557784644) (lf 112709673787531)) (node (lf 130304812884133) (lf 117660629778496) (lf 130304812884133) (lf 130304812884133)) (node (lf 1044945627757707400) (lf 1130531062167699512) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16040943787) (lf 9002893894868871446548) (lf 16040943787) (lf 16040943787))) (node (node (lf 9731932296) (lf 7379481339386699038744) (lf 1153055660595642472) (lf 9731932296)) (node (lf 103916265447589) (lf 9396248588) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134419) (lf 1130534363923857512) (lf 14430134419) (lf 14430134419)) (node (lf 958565) (lf 127554355527716) (lf 958565) (lf 958565))) (node (node (lf 7896026205551422750854) (lf 112160655638556) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12416622745) (lf 972862741596012564) (lf 12416622745) (lf 12416622745)) (node (lf 761939) (lf 1153022668803866632) (lf 761939) (lf 761939)) (node (lf 3490067) (lf 130856380121176) (lf 3490067) (lf 3490067)))) (node (node (node (lf 13356032135) (lf 3539291) (lf 1044953867785797680) (lf 13356032135)) (node (lf 1324087980348203014) (lf 109962840309806) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 1630279) (lf 1130538757407031332) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 17181032462) (lf 16443580645) (lf 16443580645))) (node (node (lf 7527046280383705464964) (lf 7084333429808762830864) (lf 1153056757691367492) (lf 7527046280383705464964)) (node (lf 91276186993368266130636814) (lf 123159664394326) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 44535388872717) (lf 1130531062973005892) (lf 44535388872717) (lf 44535388872717)) (node (lf 1067481769849749676) (lf 8707908119275567382548) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 1946361877) (lf 8855337958876459368472) (lf 1946361877) (lf 1946361877)) (node (lf 1499191) (lf 1044920335097200652) (lf 1499191) (lf 1499191)) (node (lf 65426780905495) (lf 9076428662987640897544) (lf 65426780905495) (lf 65426780905495)) (node (lf 1112522164304265398) (lf 135251071254566) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330573028832560971784) (lf 95668115193886) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1564843) (lf 1130511268676403222) (lf 1564843) (lf 1564843)) (node (lf 1728715) (lf 972852292208951304) (lf 1728715) (lf 1728715)) (node (lf 3490079) (lf 17181868148) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1204359) (lf 3309873) (lf 7969822193439333613606) (lf 1204359)) (node (lf 221203) (lf 7084333445201925619756) (lf 221203) (lf 221203)) (node (lf 12685058221) (lf 16845832248) (lf 12685058221) (lf 12685058221)) (node (lf 6376054815) (lf 91268860657676) (lf 6376054815) (lf 6376054815))) (node (node (lf 10268778629) (lf 3162479) (lf 1153030368606601272) (lf 10268778629)) (node (lf 12416491657) (lf 109963242962996) (lf 12416491657) (lf 12416491657)) (node (lf 57729796874311) (lf 1130538757541249062) (lf 57729796874311) (lf 57729796874311)) (node (lf 6912794663) (lf 9932505108) (lf 6912794663) (lf 6912794663))) (node (node (lf 11745239183) (lf 7527172381168909221904) (lf 1098997064119550032) (lf 11745239183)) (node (lf 62126769446957) (lf 1130494775062216712) (lf 62126769446957) (lf 62126769446957)) (node (lf 16040681615) (lf 1130537660177088582) (lf 16040681615) (lf 16040681615)) (node (lf 62129856946225) (lf 7305658333195195957270) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 30238650343447) (lf 7084324429206577840156) (lf 30238650343447) (lf 30238650343447)) (node (lf 135801968418967) (lf 1130504671069667342) (lf 135801968418967) (lf 135801968418967)) (node (lf 1777753) (lf 9127198728) (lf 1777753) (lf 1777753)) (node (lf 17248813248) (lf 134152767569976) (lf 17248813248) (lf 17248813248)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 1153049059096592422) (lf 11074084997)) (node (lf 990895282651873420) (lf 100067101294636) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 12819226783) (lf 16846323828) (lf 12819226783) (lf 12819226783)) (node (lf 141302345474265) (lf 891789696731316236) (lf 141302345474265) (lf 141302345474265))) (node (node (lf 1155085) (lf 6641512492847125954576) (lf 8781713129760258621496) (lf 1155085)) (node (lf 15771984011) (lf 112162400469046) (lf 15771984011) (lf 15771984011)) (node (lf 119310502125765) (lf 134150821412912) (lf 119310502125765) (lf 119310502125765)) (node (lf 16175145191) (lf 81369229557780) (lf 16175145191) (lf 16175145191))) (node (node (lf 26939175837705) (lf 8264843990133075312664) (lf 8781695132953935151192) (lf 26939175837705)) (node (lf 1482805) (lf 1130534357481406472) (lf 1482805) (lf 1482805)) (node (lf 53331750363153) (lf 17181139024) (lf 53331750363153) (lf 53331750363153)) (node (lf 140753663525096) (lf 140747555340310) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 100615985488019) (lf 7527091322972686172188) (lf 100615985488019) (lf 100615985488019)) (node (lf 35737953542169) (lf 1130538755930636302) (lf 35737953542169) (lf 35737953542169)) (node (lf 6510288921) (lf 828737101985349640) (lf 6510288921) (lf 6510288921)) (node (lf 3227913) (lf 134153707094086) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617434119) (lf 3457357) (lf 1044943972181000240) (lf 2617434119)) (node (lf 1315106069726666756) (lf 7084360467899201519662) (lf 1315106069726666756) (lf 1315106069726666756)) (node (lf 140750441906360) (lf 1130512369127571492) (lf 140750441906360) (lf 140750441906360)) (node (lf 133056612319460) (lf 1153051256375050252) (lf 133056612319460) (lf 133056612319460))) (node (node (lf 86321394720901) (lf 7526983229984559317008) (lf 1098986069003206724) (lf 86321394720901)) (node (lf 1062952877763674276) (lf 131954281152576) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 5167996939) (lf 1098979474550980664) (lf 5167996939) (lf 5167996939)) (node (lf 110016382146554406048989228) (lf 8560181044298291658772) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10134659219) (lf 7084360455804573614104) (lf 10134659219) (lf 10134659219)) (node (lf 134702591025317) (lf 747682759690207244) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973254165) (lf 1130534364192292972) (lf 5973254165) (lf 5973254165)) (node (lf 16443654324) (lf 135250937036836) (lf 16443654324) (lf 16443654324))) (node (node (lf 48929945346069) (lf 131951865233436) (lf 48929945346069) (lf 48929945346069)) (node (lf 499763) (lf 1130534358286712852) (lf 499763) (lf 499763)) (node (lf 778267) (lf 8560172030501967134728) (lf 778267) (lf 778267)) (node (lf 3408153) (lf 129757942218856) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852209157) (lf 3440993) (lf 1071984262045827120) (lf 40133852209157)) (node (lf 10847144912193109417990) (lf 123156980039726) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 12027736550504451858438) (lf 1130504672680280102) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15906676933) (lf 78070694674446) (lf 15906676933) (lf 15906676933))) (node (node (lf 1171471) (lf 95667175669776) (lf 1071965570347958342) (lf 1171471)) (node (lf 131403384971407) (lf 131956428636256) (lf 131403384971407) (lf 131403384971407)) (node (lf 100344827939109294114947084) (lf 1098986071620747332) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 62129856897071) (lf 9003074038853966594068) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 86321931657363) (lf 112160387203096) (lf 86321931657363) (lf 86321931657363)) (node (lf 65424767508519) (lf 1071941932861472780) (lf 65424767508519) (lf 65424767508519)) (node (lf 119311441748167) (lf 666607514862911496) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986815065) (lf 13288128560) (lf 7986815065) (lf 7986815065))) (node (node (lf 101715094462601) (lf 98966650126366) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466523) (lf 1130522263792844822) (lf 1466523) (lf 1466523)) (node (lf 1663131) (lf 1098953083654373384) (lf 1663131) (lf 1663131)) (node (lf 3227941) (lf 7231952429390097743908) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 872488965) (lf 3408183) (lf 7969876236634862157862) (lf 872488965)) (node (lf 1269899) (lf 95669054717996) (lf 1269899) (lf 1269899)) (node (lf 1564735) (lf 16845946950) (lf 1564735) (lf 1564735)) (node (lf 1827031) (lf 108861046964236) (lf 1827031) (lf 1827031))) (node (node (lf 110511187435657) (lf 3252619) (lf 1071957873766563896) (lf 110511187435657)) (node (lf 101166211170440) (lf 123157382692916) (lf 101166211170440) (lf 101166211170440)) (node (lf 57729259986953) (lf 107762541953072) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257831) (lf 9932767252) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 8855355968876922372112) (lf 1071984262045827152) (lf 96217938911367)) (node (lf 11216124835161333678124) (lf 882790748243132424) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 122059348295822) (lf 140754334302278) (lf 122059348295822) (lf 122059348295822)) (node (lf 62129722695761) (lf 972859988790083606) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 30238650327059) (lf 94568469331996) (lf 30238650327059) (lf 30238650327059)) (node (lf 9076653869361651925158) (lf 85221681266702) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510288983) (lf 9127460872) (lf 6510288983) (lf 6510288983)) (node (lf 3162371) (lf 13153992772) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 1044936275599491120) (lf 13221601413)) (node (lf 10551960965571011592206) (lf 105564659515436) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11806208975238779568176) (lf 16846340214) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589668568) (lf 828739302619283468) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 24740957921293) (lf 6346382602065745772560) (lf 1153056756886061112) (lf 24740957921293)) (node (lf 59926672416805) (lf 1490998) (lf 59926672416805) (lf 59926672416805)) (node (lf 119310502125705) (lf 882806692436803640) (lf 119310502125705) (lf 119310502125705)) (node (lf 16175145161) (lf 7231952420594004721684) (lf 16175145161) (lf 16175145161))) (node (node (lf 10035244958226898321416) (lf 6641602569237720039448) (lf 8781713147352444665944) (lf 10035244958226898321416)) (node (lf 64324987297813) (lf 1130538755527983112) (lf 64324987297813) (lf 64324987297813)) (node (lf 12396644407632368042000) (lf 1130533263338471512) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 16443662547) (lf 1153049058022850582) (lf 16443662547) (lf 16443662547))) (node (node (lf 118208171532423) (lf 7527136358968959959068) (lf 118208171532423) (lf 118208171532423)) (node (lf 106115288719541) (lf 1130493676355878932) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622395033) (lf 972852292208689160) (lf 123709622395033) (lf 123709622395033)) (node (lf 3244301) (lf 15570108496) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10134560903) (lf 3391829) (lf 140750776483888) (lf 10134560903)) (node (lf 11611185285) (lf 7527091332868290822190) (lf 11611185285) (lf 11611185285)) (node (lf 125907840344261) (lf 1130531060825522212) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258181) (lf 91268994875406) (lf 7047258181) (lf 7047258181))) (node (node (lf 112710479126669) (lf 6641602564839673528336) (lf 8707836088069808390212) (lf 112710479126669)) (node (lf 1062952877763625100) (lf 117661166649416) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 13758980235) (lf 140754334187576) (lf 13758980235) (lf 13758980235)) (node (lf 132507057823949) (lf 1044916484390387732) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14161207443) (lf 98966247473176) (lf 14161207443) (lf 14161207443)) (node (lf 134702859460757) (lf 1130504670935449612) (lf 134702859460757) (lf 134702859460757)) (node (lf 12544308438262711205908) (lf 1108016360619688046) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 7986667575) (lf 107763280150566) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759285257) (lf 6641602572536254922782) (lf 31337759285257) (lf 31337759285257)) (node (lf 516139) (lf 10403102742) (lf 516139) (lf 516139)) (node (lf 1810643) (lf 1153029265873731592) (lf 1810643) (lf 1810643)) (node (lf 3391773) (lf 17181769832) (lf 3391773) (lf 3391773)))) (node (node (node (lf 9740205143286557491204) (lf 3539297) (lf 140753326932016) (lf 9740205143286557491204)) (node (lf 12282290311) (lf 7084369478396991160372) (lf 12282290311) (lf 12282290311)) (node (lf 13490512007) (lf 1130512369261789222) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 1153029266276384782) (lf 15369543845) (lf 15369543845))) (node (node (lf 9961376916589078724614) (lf 8855247882485865283600) (lf 8560262136579375169606) (lf 9961376916589078724614)) (node (lf 855780147877691534) (lf 10402881584) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 130306960629957) (lf 140750642962500) (lf 130306960629957) (lf 130306960629957)) (node (lf 1648379043718676526) (lf 101165136543766) (lf 1648379043718676526) (lf 1648379043718676526))) (node (node (lf 99516339658901) (lf 123155503644696) (lf 99516339658901) (lf 99516339658901)) (node (lf 93696104730989123407855638) (lf 1107970729880502284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804250415303) (lf 666607517010395144) (lf 135804250415303) (lf 135804250415303)) (node (lf 7852597305) (lf 15838576688) (lf 7852597305) (lf 7852597305))) (node (node (lf 119307280490633) (lf 100066161770526) (lf 119307280490633) (lf 119307280490633)) (node (lf 2056347) (lf 1071941933532561430) (lf 2056347) (lf 2056347)) (node (lf 6510321741) (lf 8707836055084459556872) (lf 6510321741) (lf 6510321741)) (node (lf 3211559) (lf 8560172045895129923620) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 90117) (lf 3457325) (lf 8707908128071660404772) (lf 90117)) (node (lf 972878684850667668) (lf 112160789856286) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 4362575901) (lf 11007123492) (lf 4362575901) (lf 4362575901)) (node (lf 15101305037) (lf 8781695088973470040072) (lf 15101305037) (lf 15101305037))) (node (node (lf 110510650499207) (lf 3211625) (lf 8560172056890246201400) (lf 110510650499207)) (node (lf 1035927981531652230) (lf 7379562419573154644020) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1035945575462789254) (lf 1044926383417786406) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 7047274567) (lf 1153040261392826382) (lf 7047274567) (lf 7047274567))) (node (node (lf 96216999387275) (lf 7527091316375616405520) (lf 9003056051943247773766) (lf 96216999387275)) (node (lf 35737416622125) (lf 698140414741495816) (lf 35737416622125) (lf 35737416622125)) (node (lf 990904631520952460) (lf 1130522267014070342) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175194287) (lf 127553416003606) (lf 16175194287) (lf 16175194287))) (node (node (lf 810733705035423890) (lf 7526983236581629083676) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 135802102669491) (lf 10403037198) (lf 135802102669491) (lf 135802102669491)) (node (lf 135804116066455) (lf 675614714117668872) (lf 135804116066455) (lf 135804116066455)) (node (lf 1693418338057388088) (lf 107764488110136) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 2483134469) (lf 3473723) (lf 1044926379995037734) (lf 2483134469)) (node (lf 10478164998020038606860) (lf 7527082324569524437036) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 4228309023) (lf 16846094424) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 134149814779916) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 1006739467) (lf 3187075) (lf 9076770962947600744504) (lf 1006739467)) (node (lf 127555698196616) (lf 7379562420672666271798) (lf 127555698196616) (lf 127555698196616)) (node (lf 48933166948361) (lf 16844980272) (lf 48933166948361) (lf 48933166948361)) (node (lf 16577781927) (lf 134150351650836) (lf 16577781927) (lf 16577781927))) (node (node (lf 1187857) (lf 123154966773776) (lf 1099008059235991632) (lf 1187857)) (node (lf 12282405043) (lf 137997836746760) (lf 12282405043) (lf 12282405043)) (node (lf 53331750395977) (lf 138004547862608) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192107241) (lf 828744800177422358) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 118207768879251) (lf 8855220867485170778140) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 1130531059349127182) (lf 1515577) (lf 1515577)) (node (lf 6510288969) (lf 134149546344456) (lf 6510288969) (lf 6510288969)) (node (lf 3350935) (lf 135253084520516) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1105927) (lf 3211591) (lf 1044942872669356080) (lf 1105927)) (node (lf 999886538786652302) (lf 112161729380396) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 141300197744825) (lf 90170355744804) (lf 141300197744825) (lf 141300197744825)) (node (lf 1594336947366314084) (lf 8707754992490189996044) (lf 1594336947366314084) (lf 1594336947366314084))) (node (node (lf 81000834017446539126980612) (lf 7379400270195359711248) (lf 9002902928456405270596) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 112163071557696) (lf 130303739125925) (lf 130303739125925)) (node (lf 128107668906121) (lf 138001057972280) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906726091) (lf 7305793440084505690132) (lf 15906726091) (lf 15906726091))) (node (node (lf 79724123619464) (lf 94568200896536) (lf 9003074085033454960744) (lf 79724123619464)) (node (lf 134702591025331) (lf 1130484879725854732) (lf 134702591025331) (lf 134702591025331)) (node (lf 1728595) (lf 140751985139800) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 107763145932836) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 7896026205551489900690) (lf 109961632350236) (lf 7896026205551489900690) (lf 7896026205551489900690)) (node (lf 12416639129) (lf 1130511268542185492) (lf 12416639129) (lf 12416639129)) (node (lf 1008925627905540248) (lf 7305739390291907379208) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3457297) (lf 2097232) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13355835527) (lf 3391835) (lf 134148203872304) (lf 13355835527)) (node (lf 125906229502117) (lf 8855301942174068244526) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649892996) (lf 1098968479434702884) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 7852564517) (lf 127552879132686) (lf 7852564517) (lf 7852564517))) (node (node (lf 112711552966797) (lf 8855211853688846254096) (lf 9076843027138708570180) (lf 112711552966797)) (node (lf 25841409253391) (lf 117661435084876) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535388921925) (lf 972885282054144068) (lf 44535388921925) (lf 44535388921925)) (node (lf 1080994218402152620) (lf 8560262109091584475156) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 29139004465171) (lf 105563317338136) (lf 29139004465171) (lf 29139004465171)) (node (lf 9002839869819446395028) (lf 85221547048972) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 65426915254295) (lf 140753998405750) (lf 65426915254295) (lf 65426915254295)) (node (lf 135805928128694) (lf 129753513033766) (lf 135805928128694) (lf 135805928128694))) (node (node (lf 10330573011789929414664) (lf 94568603549726) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1548443) (lf 137998776008726) (lf 1548443) (lf 1548443)) (node (lf 1827019) (lf 9002902895471056437256) (lf 1827019) (lf 1827019)) (node (lf 3408159) (lf 135255903092846) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138821) (lf 3178801) (lf 91264834207782) (lf 1138821)) (node (lf 1269787) (lf 131951999451166) (lf 1269787) (lf 1269787)) (node (lf 12953559221) (lf 1269808) (lf 12953559221) (lf 12953559221)) (node (lf 1826911) (lf 78074720927756) (lf 1826911) (lf 1826911))) (node (node (lf 84122371432581) (lf 3195245) (lf 1153029269094957112) (lf 84122371432581)) (node (lf 12416508041) (lf 8265042163909842763828) (lf 12416508041) (lf 12416508041)) (node (lf 57729259987013) (lf 1098969578946330662) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 675621313334919188) (lf 7449927719) (lf 7449927719))) (node (node (lf 9731956871) (lf 8855301925681393827856) (lf 1044953867785797712) (lf 9731956871)) (node (lf 62126769446959) (lf 738675560167014408) (lf 62126769446959) (lf 62126769446959)) (node (lf 1062970472097415308) (lf 1071965573368102982) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 1974385) (lf 135249997512726) (lf 1974385) (lf 1974385))) (node (node (lf 1237015) (lf 6420241642551826022428) (lf 1237015) (lf 1237015)) (node (lf 135802102669479) (lf 85221681004558) (lf 135802102669479) (lf 135802102669479)) (node (lf 9076770979996205891734) (lf 8559964864919107715080) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 141303419248833) (lf 127555697705016) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 140748629082150) (lf 4630814725)) (node (lf 846763051944411276) (lf 7527091331768779194412) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953575583) (lf 16846258284) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457315920) (lf 738667310071709708) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 11476787339) (lf 5756068777307456864272) (lf 9003056044246666379320) (lf 11476787339)) (node (lf 15772000427) (lf 8855337975369133785142) (lf 15772000427) (lf 15772000427)) (node (lf 57729796874249) (lf 138004547862576) (lf 57729796874249) (lf 57729796874249)) (node (lf 7584161865) (lf 828743699055116308) (lf 7584161865) (lf 7584161865))) (node (node (lf 26939175854089) (lf 5829873772398985314328) (lf 1108019656671526992) (lf 26939175854089)) (node (lf 16308953267) (lf 1130531058946473992) (lf 16308953267) (lf 16308953267)) (node (lf 53331750395921) (lf 138005084799056) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507124990184) (lf 972859988790345750) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 100615582834823) (lf 8264952078723155656732) (lf 100615582834823) (lf 100615582834823)) (node (lf 35737953558553) (lf 1098963530759962638) (lf 35737953558553) (lf 35737953558553)) (node (lf 5973286937) (lf 7305658325498614562824) (lf 5973286937) (lf 5973286937)) (node (lf 3547567) (lf 127556637229126) (lf 3547567) (lf 3547567)))) (node (node (node (lf 4764803079) (lf 3457353) (lf 140750642249776) (lf 4764803079)) (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 1153027620231151800) (lf 882795697320525860) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1925351) (lf 1071933684510752780) (lf 1925351) (lf 1925351))) (node (node (lf 95118293049483) (lf 6346391609265000529936) (lf 1044942872669454404) (lf 95118293049483)) (node (lf 130303739076749) (lf 123158187999296) (lf 130303739076749) (lf 130303739076749)) (node (lf 1044953874296258696) (lf 1130533261190987832) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 9224444023324234301610) (lf 9076680871163843870740) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1204243) (lf 95667712540696) (lf 1153056760107286632) (lf 1204243)) (node (lf 103916265447573) (lf 16845471756) (lf 103916265447573) (lf 103916265447573)) (node (lf 16309182611) (lf 1130537662458789992) (lf 16309182611) (lf 16309182611)) (node (lf 958517) (lf 129753378816036) (lf 958517) (lf 958517))) (node (node (lf 1253401) (lf 112160655638556) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 1044920335634071572) (lf 12953526425) (lf 12953526425)) (node (lf 778323) (lf 7305793433487435923464) (lf 778323) (lf 778323)) (node (lf 3178773) (lf 134154915053656) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1122313) (lf 3318163) (lf 1062968266563715120) (lf 1122313)) (node (lf 1324114369164197927) (lf 109962840309806) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 1468229559387750471) (lf 140748495478820) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 15638241477) (lf 6789149494732342476814) (lf 15638241477) (lf 15638241477))) (node (node (lf 7527046286980976582794) (lf 7379481334988652527632) (lf 972886377069412422) (lf 7527046286980976582794)) (node (lf 91277957943850287122169894) (lf 131955757547606) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 59928820162573) (lf 1130533261996294212) (lf 59928820162573) (lf 59928820162573)) (node (lf 1080994217999302828) (lf 9003056024455457079316) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3556974613) (lf 109961363914776) (lf 3556974613) (lf 3556974613)) (node (lf 31339772796967) (lf 1130531059214909452) (lf 31339772796967) (lf 31339772796967)) (node (lf 103367511432038939215151174) (lf 78074452492296) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 7986913385) (lf 17181229094) (lf 7986913385) (lf 7986913385))) (node (node (lf 84122774184073) (lf 95668115193886) (lf 84122774184073) (lf 84122774184073)) (node (lf 1564827) (lf 891797948437413910) (lf 1564827) (lf 1564827)) (node (lf 2056403) (lf 1044909887320621064) (lf 2056403) (lf 2056403)) (node (lf 3522847) (lf 17181884534) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1204363) (lf 3391797) (lf 9002839861568947552294) (lf 1204363)) (node (lf 1286299) (lf 7379481350381815316524) (lf 1286299) (lf 1286299)) (node (lf 12685058205) (lf 13154607172) (lf 12685058205) (lf 12685058205)) (node (lf 15101321431) (lf 9395634188) (lf 15101321431) (lf 15101321431))) (node (node (lf 110511187370117) (lf 3342703) (lf 972878680488017976) (lf 110511187370117)) (node (lf 15637880997) (lf 112162266251316) (lf 15637880997) (lf 15637880997)) (node (lf 44535120453641) (lf 140748629696550) (lf 44535120453641) (lf 44535120453641)) (node (lf 16040927463) (lf 101165002326036) (lf 16040927463) (lf 16040927463))) (node (node (lf 96217938911371) (lf 8855337954478412857360) (lf 1108004263508508752) (lf 96217938911371)) (node (lf 62125695672337) (lf 137997836484616) (lf 62125695672337) (lf 62125695672337)) (node (lf 14966907023) (lf 1107994370387132486) (lf 14966907023) (lf 14966907023)) (node (lf 62129856913489) (lf 747680006884605974) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 47830836387863) (lf 7379472334386467536924) (lf 47830836387863) (lf 47830836387863)) (node (lf 105015642742935) (lf 882790748645785614) (lf 105015642742935) (lf 105015642742935)) (node (lf 6510288983) (lf 101164197019656) (lf 6510288983) (lf 6510288983)) (node (lf 141303352131776) (lf 135252279214136) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 882806686598234160) (lf 13221568645)) (node (lf 8117414155484147122316) (lf 7527136367765052981292) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 864796144030826654) (lf 16509747227) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1153045214564942040) (lf 76971183046668) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 15944059559947) (lf 7379382255796850196496) (lf 9003074058645175894072) (lf 15944059559947)) (node (lf 1053937981860438154) (lf 117659958689846) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 128106595147973) (lf 138005084799024) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257865) (lf 972858889278455828) (lf 15638257865) (lf 15638257865))) (node (node (lf 44531361882121) (lf 85772107743256) (lf 9003056061838852423768) (lf 44531361882121)) (node (lf 31339638464533) (lf 1098963530357309448) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843385361) (lf 17181925456) (lf 62127843385361) (lf 62127843385361)) (node (lf 1990771) (lf 9076770944255903072278) (lf 1990771) (lf 1990771))) (node (node (lf 118208171532435) (lf 100066027552796) (lf 118208171532435) (lf 118208171532435)) (node (lf 4362543157) (lf 698140415546802196) (lf 4362543157) (lf 4362543157)) (node (lf 123709622509769) (lf 882780298319101960) (lf 123709622509769) (lf 123709622509769)) (node (lf 3293449) (lf 135253218738246) (lf 3293449) (lf 3293449)))) (node (node (node (lf 4764917767) (lf 3178833) (lf 1062958370958917680) (lf 4764917767)) (node (lf 1315106070263537668) (lf 98967723868206) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 1613893) (lf 972867689868099620) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 6124994650483552600078) (lf 1876069) (lf 1876069))) (node (node (lf 95117487743109) (lf 86871082516496) (lf 1107993268392165444) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 1572928) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1486246156249423882) (lf 1130537659237564472) (lf 1486246156249423882) (lf 1486246156249423882)) (node (lf 132507057873101) (lf 9002902902068126203924) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 12013707411) (lf 7379508360984463310872) (lf 12013707411) (lf 12013707411)) (node (lf 134702591025301) (lf 85221546786828) (lf 134702591025301) (lf 134702591025301)) (node (lf 7852466197) (lf 1130537662727225452) (lf 7852466197) (lf 7852466197)) (node (lf 134706416615604) (lf 17181212708) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 31337759301641) (lf 131951865233436) (lf 31337759301641) (lf 31337759301641)) (node (lf 499755) (lf 1130537656821645332) (lf 499755) (lf 499755)) (node (lf 680011) (lf 8707745983091911983112) (lf 680011) (lf 680011)) (node (lf 3424537) (lf 130857453863016) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3473761) (lf 1108013059601662000) (lf 40133852274697)) (node (lf 12282355879) (lf 131953073193006) (lf 12282355879) (lf 12282355879)) (node (lf 1468229559387742214) (lf 882796796832153638) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 15906676901) (lf 828740402130911246) (lf 15906676901) (lf 15906676901))) (node (node (lf 17043571204107) (lf 95667175669776) (lf 1098987168514834502) (lf 17043571204107)) (node (lf 105015105872015) (lf 1835104) (lf 105015105872015) (lf 105015105872015)) (node (lf 130305886871749) (lf 1130537660042870852) (lf 130305886871749) (lf 130305886871749)) (node (lf 1648379043718709350) (lf 1153055654958497812) (lf 1648379043718709350) (lf 1648379043718709350))) (node (node (lf 99516071190675) (lf 8855401009271242670104) (lf 99516071190675) (lf 99516071190675)) (node (lf 65424767508503) (lf 1130534357749841932) (lf 65424767508503) (lf 65424767508503)) (node (lf 119311441748119) (lf 6789068426640514777096) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986815033) (lf 655408) (lf 7986815033) (lf 7986815033))) (node (node (lf 119307280507017) (lf 98966650126366) (lf 119307280507017) (lf 119307280507017)) (node (lf 2056371) (lf 1044920335768289302) (lf 2056371) (lf 2056371)) (node (lf 9224371956932425629850) (lf 1107960283043332104) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3309861) (lf 9002839860469435924516) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1409359877) (lf 3424567) (lf 8560172046994641551398) (lf 1409359877)) (node (lf 1286173) (lf 95669054717996) (lf 1286173) (lf 1286173)) (node (lf 4362592311) (lf 655387) (lf 4362592311) (lf 4362592311)) (node (lf 14967038111) (lf 9395896332) (lf 14967038111) (lf 14967038111))) (node (node (lf 13490069641) (lf 3424633) (lf 1098979471933440056) (lf 13490069641)) (node (lf 127555698213028) (lf 123157382692916) (lf 127555698213028) (lf 127555698213028)) (node (lf 48933703852101) (lf 138001863180336) (lf 48933703852101) (lf 48933703852101)) (node (lf 16577847527) (lf 118757188632596) (lf 16577847527) (lf 16577847527))) (node (node (lf 10671480967) (lf 112159850332176) (lf 1099005860212703312) (lf 10671480967)) (node (lf 11216124826914795126800) (lf 1130511267736879112) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 130855441318030) (lf 118757658394704) (lf 130855441318030) (lf 130855441318030)) (node (lf 62129722695729) (lf 1062931982679670806) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 47832447049751) (lf 94568469331996) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651925142) (lf 137998239399950) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332287348761) (lf 118756383326216) (lf 53332287348761) (lf 53332287348761)) (node (lf 3187075) (lf 118760409858116) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 1107986671322202160) (lf 11074183301)) (node (lf 10551960982613777399830) (lf 7527172396562072010796) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1441187619047702584) (lf 2097307) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 140752589652184) (lf 8707691942095406694412) (lf 140752589652184) (lf 140752589652184))) (node (node (lf 42333143965709) (lf 6420169578360718196752) (lf 891820483728162884) (lf 42333143965709)) (node (lf 59926672416781) (lf 7527172407557188288576) (lf 59926672416781) (lf 59926672416781)) (node (lf 128106595147913) (lf 1130511270958104632) (lf 128106595147913) (lf 128106595147913)) (node (lf 1080992019110461640) (lf 7305739396888977145876) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 10035389090457605750796) (lf 7379472332187444281368) (lf 9003074076237361938520) (lf 10035389090457605750796)) (node (lf 93091568025198314593337364) (lf 140747891343368) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12396716465226405969936) (lf 1071975468972752984) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 16443662515) (lf 8781713111068560949270) (lf 16443662515) (lf 16443662515))) (node (node (lf 118209782210711) (lf 8855301932278463594524) (lf 118209782210711) (lf 118209782210711)) (node (lf 12416639157) (lf 747682760227078164) (lf 12416639157) (lf 12416639157)) (node (lf 123159866687688) (lf 1044909887320358920) (lf 123159866687688) (lf 123159866687688)) (node (lf 3162383) (lf 15838576720) (lf 3162383) (lf 3162383)))) (node (node (node (lf 11208302727) (lf 3424597) (lf 118753162035248) (lf 11208302727)) (node (lf 15369347237) (lf 7896026214343152943150) (lf 15369347237) (lf 15369347237)) (node (lf 112713432342661) (lf 1062939682415673380) (lf 112713432342661) (lf 112713432342661)) (node (lf 7047258149) (lf 9529851918) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552868493) (lf 6715389541134645952528) (lf 8781623064364780814404) (lf 112711552868493)) (node (lf 1433647) (lf 123158724870216) (lf 1433647) (lf 1433647)) (node (lf 1925323) (lf 891820488761327684) (lf 1925323) (lf 1925323)) (node (lf 132507057823917) (lf 1062930883168305172) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14161436819) (lf 7084369463003828371480) (lf 14161436819) (lf 14161436819)) (node (lf 134702322458773) (lf 882790748511567884) (lf 134702322458773) (lf 134702322458773)) (node (lf 1761367) (lf 1130538762373087342) (lf 1761367) (lf 1761367)) (node (lf 135805995245751) (lf 108862791794726) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 48929945329673) (lf 7084324430306089467934) (lf 48929945329673) (lf 48929945329673)) (node (lf 94905178124558540946620442) (lf 16845553686) (lf 94905178124558540946620442) (lf 94905178124558540946620442)) (node (lf 1810635) (lf 891787498379329544) (lf 1810635) (lf 1810635)) (node (lf 3440925) (lf 134156257230956) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205143287027277830) (lf 3162467) (lf 1108016358136594480) (lf 9740205143287027277830)) (node (lf 15503515783) (lf 7379517383576880857140) (lf 15503515783) (lf 15503515783)) (node (lf 127008023060679) (lf 91269867634726) (lf 127008023060679) (lf 127008023060679)) (node (lf 9003074085041038983332) (lf 1153030365788028942) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961448974183116652550) (lf 98965710602256) (lf 8781623065464292442182) (lf 9961448974183116652550)) (node (lf 1071961176664260774) (lf 698134917183275016) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 121509793800333) (lf 140754334285892) (lf 121509793800333) (lf 121509793800333)) (node (lf 16175194347) (lf 107762206408726) (lf 16175194347) (lf 16175194347))) (node (node (lf 99516071190661) (lf 131951596797976) (lf 99516071190661) (lf 99516071190661)) (node (lf 93696104703966975552176150) (lf 1130538755796418572) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 119311441649815) (lf 9002677715489687502856) (lf 119311441649815) (lf 119311441649815)) (node (lf 7852466233) (lf 15972810800) (lf 7852466233) (lf 7852466233))) (node (node (lf 119309428007061) (lf 105563719991326) (lf 119309428007061) (lf 119309428007061)) (node (lf 9224227824150015983770) (lf 1130534358420930582) (lf 9224227824150015983770) (lf 9224227824150015983770)) (node (lf 6510321693) (lf 8781623031379431981064) (lf 6510321693) (lf 6510321693)) (node (lf 3227943) (lf 8560181053094384680996) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3359023) (lf 9076843009546522525732) (lf 90119)) (node (lf 7969822186296669536392) (lf 112160789856286) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4094074925) (lf 16845668388) (lf 4094074925) (lf 4094074925)) (node (lf 15101304989) (lf 9003056017858387312648) (lf 15101304989) (lf 15101304989))) (node (node (lf 10268778631) (lf 3228009) (lf 8707746009480191049784) (lf 10268778631)) (node (lf 12416508069) (lf 105565196386356) (lf 12416508069) (lf 12416508069)) (node (lf 1646665) (lf 1130531060959739942) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 1153049057485979662) (lf 7047274535) (lf 7047274535))) (node (node (lf 9731956875) (lf 100065222246416) (lf 9076843028238220197958) (lf 9731956875)) (node (lf 26941189365777) (lf 1130485978969063432) (lf 26941189365777) (lf 26941189365777)) (node (lf 1062962225558880396) (lf 1044943975603830854) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16040943791) (lf 129752439291926) (lf 16040943791) (lf 16040943791))) (node (node (lf 810731505810817156) (lf 8855148809891132719132) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015777091751) (lf 16845488142) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076798002144061571270) (lf 7231799291609604079624) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1693417238545760312) (lf 108863999754296) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 1071947978161913894) (lf 4630618117)) (node (lf 85837127663780156267462668) (lf 8855247897879028072492) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 4228243487) (lf 15570526312) (lf 4228243487) (lf 4228243487)) (node (lf 12986944728738600517712) (lf 135249326424076) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9597722763) (lf 3219847) (lf 1153040264211398712) (lf 9597722763)) (node (lf 3154485291) (lf 105565330604086) (lf 3154485291) (lf 3154485291)) (node (lf 57729259970569) (lf 138003205521456) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 135249863294996) (lf 15503777959) (lf 15503777959))) (node (node (lf 9346855575561) (lf 131951059927056) (lf 140753326932048) (lf 9346855575561)) (node (lf 12148170899) (lf 972862740790706184) (lf 12148170899) (lf 12148170899)) (node (lf 62127843418185) (lf 130852286480464) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363565) (lf 9076626829067826954262) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 87421443301511) (lf 95667980976156) (lf 87421443301511) (lf 87421443301511)) (node (lf 35737953558581) (lf 1130533258372415502) (lf 35737953558581) (lf 35737953558581)) (node (lf 794713) (lf 135249057988616) (lf 794713) (lf 794713)) (node (lf 3449251) (lf 17181474884) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1006706695) (lf 3227975) (lf 1062957271447273520) (lf 1006706695)) (node (lf 999903581552459926) (lf 112161729380396) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 141300197728441) (lf 137999715532836) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 972854491232206860) (lf 1892581) (lf 1892581))) (node (node (lf 86321394720907) (lf 8855139796094808195088) (lf 9076689904751377694788) (lf 86321394720907)) (node (lf 130303739125901) (lf 112163071557696) (lf 130303739125901) (lf 130303739125901)) (node (lf 1044953874296258756) (lf 972878684984377400) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 15906726059) (lf 882786896194338836) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731948684) (lf 94568200896536) (lf 1153051262549065832) (lf 9731948684)) (node (lf 99517816152213) (lf 698140415009931276) (lf 99517816152213) (lf 99517816152213)) (node (lf 712787) (lf 1130533264412213352) (lf 712787) (lf 712787)) (node (lf 2007157) (lf 108862657576996) (lf 2007157) (lf 2007157))) (node (node (lf 7896026202252887867526) (lf 109961632350236) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526453) (lf 891797948303196180) (lf 12953526453) (lf 12953526453)) (node (lf 123159866572952) (lf 828737103596027912) (lf 123159866572952) (lf 123159866572952)) (node (lf 3490065) (lf 127557845188696) (lf 3490065) (lf 3490065)))) (node (node (node (lf 11208417415) (lf 3440987) (lf 135247849717808) (lf 11208417415)) (node (lf 1026919682631049348) (lf 105564793733166) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 125357748953220) (lf 1130537657895387172) (lf 125357748953220) (lf 125357748953220)) (node (lf 6778560549) (lf 130851414065166) (lf 6778560549) (lf 6778560549))) (node (node (lf 6346382602072256233604) (lf 94567664025616) (lf 1153049061109858372) (lf 6346382602072256233604)) (node (lf 34637770711055) (lf 131955086458956) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928820162635) (lf 1130522266879852612) (lf 59928820162635) (lf 59928820162635)) (node (lf 8855504637150434525356) (lf 9002983966861419020308) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1946329107) (lf 7896107267041817853976) (lf 1946329107) (lf 1946329107)) (node (lf 9002857884217955877012) (lf 137998105182220) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 47834326425623) (lf 76974940848136) (lf 47834326425623) (lf 47834326425623)) (node (lf 1112522164304265398) (lf 130853024677926) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 10330573028832560988180) (lf 94568603549726) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 2056381) (lf 1130504671606538262) (lf 2056381) (lf 2056381)) (node (lf 2056415) (lf 9076689871766028861448) (lf 2056415) (lf 2056415)) (node (lf 3440927) (lf 17181818990) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204357) (lf 3211569) (lf 1107976775717486630) (lf 1204357)) (node (lf 237595) (lf 131951999451166) (lf 237595) (lf 237595)) (node (lf 12953559213) (lf 2056240) (lf 12953559213) (lf 12953559213)) (node (lf 6510338135) (lf 82472767504396) (lf 6510338135) (lf 6510338135))) (node (node (lf 9731907717) (lf 3244397) (lf 891813886658396216) (lf 9731907717)) (node (lf 15637880999) (lf 8855337974269622157364) (lf 15637880999) (lf 15637880999)) (node (lf 40136939708425) (lf 1130537658029604902) (lf 40136939708425) (lf 40136939708425)) (node (lf 7986798663) (lf 90169885884436) (lf 7986798663) (lf 7986798663))) (node (node (lf 96217938927759) (lf 105562780467216) (lf 1062968266563715152) (lf 96217938927759)) (node (lf 62125695688721) (lf 1130493675550572552) (lf 62125695688721) (lf 62125695688721)) (node (lf 16040681671) (lf 1130534361642156102) (lf 16040681671) (lf 16040681671)) (node (lf 62129856946281) (lf 17181098006) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 17044108140563) (lf 6641602571436743295004) (lf 17044108140563) (lf 17044108140563)) (node (lf 135802102669463) (lf 137998239137806) (lf 135802102669463) (lf 135802102669463)) (node (lf 9076798002144061472918) (lf 90169080578056) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248944352) (lf 129754720993336) (lf 17248944352) (lf 17248944352)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 9076770953051996094502) (lf 9463472261)) (node (lf 990878240020267148) (lf 7896026213243641315372) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 12819292335) (lf 15973179502) (lf 12819292335) (lf 12819292335)) (node (lf 1585320401323098192) (lf 7969732107153134878732) (lf 1585320401323098192) (lf 1585320401323098192))) (node (node (lf 13624270987) (lf 6346364587667236257808) (lf 9076843020541638803512) (lf 13624270987)) (node (lf 11745452171) (lf 109963377180726) (lf 11745452171) (lf 11745452171)) (node (lf 57730333745161) (lf 130852286480432) (lf 57730333745161) (lf 57730333745161)) (node (lf 13282160193960349040712) (lf 882786895388868628) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 44531361898505) (lf 7084252369413516525592) (lf 140753863868496) (lf 44531361898505)) (node (lf 16308920467) (lf 1130533257969762312) (lf 16308920467) (lf 16308920467)) (node (lf 62127843418129) (lf 135250333057104) (lf 62127843418129) (lf 62127843418129)) (node (lf 140753663541484) (lf 1044917583902015510) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 118207768879239) (lf 98966515908636) (lf 118207768879239) (lf 118207768879239)) (node (lf 4362543159) (lf 1130537656418992142) (lf 4362543159) (lf 4362543159)) (node (lf 729113) (lf 747672310303211528) (lf 729113) (lf 729113)) (node (lf 3178761) (lf 129755660517446) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617368583) (lf 3293515) (lf 108857020432432) (lf 2617368583)) (node (lf 1315079681447600132) (lf 131952938975276) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 140750441922748) (lf 1130511269615927332) (lf 140750441922748) (lf 140750441922748)) (node (lf 1990887) (lf 8560262104693537964044) (lf 1990887) (lf 1990887))) (node (node (lf 112710479093899) (lf 6641539514444890226704) (lf 1062957271447371844) (lf 112710479093899)) (node (lf 130304812884109) (lf 123158187999296) (lf 130304812884109) (lf 130304812884109)) (node (lf 1044953874296242312) (lf 1071957876786708536) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1941613) (lf 1153029266679037972) (lf 1941613) (lf 1941613))) (node (node (lf 1543675923) (lf 95667712540696) (lf 9003083094431732973676) (lf 1543675923)) (node (lf 134702859493557) (lf 738675560435449868) (lf 134702859493557) (lf 134702859493557)) (node (lf 133055269986450) (lf 1130538761970434152) (lf 133055269986450) (lf 133055269986450)) (node (lf 16443654372) (lf 130852890460196) (lf 16443654372) (lf 16443654372))) (node (node (lf 13745439023113) (lf 117658213859356) (lf 13745439023113) (lf 13745439023113)) (node (lf 864792845495992472) (lf 1130531059751780372) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 778315) (lf 882780299124572168) (lf 778315) (lf 778315)) (node (lf 3162391) (lf 135254426697816) (lf 3162391) (lf 3162391)))) (node (node (node (lf 40133315338247) (lf 3375457) (lf 1108004263508508720) (lf 40133315338247)) (node (lf 1324114368627269638) (lf 8855355985369596788782) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 1468220762355195910) (lf 91269867372582) (lf 1468220762355195910) (lf 1468220762355195910)) (node (lf 15638241445) (lf 747675608838094862) (lf 15638241445) (lf 15638241445))) (node (node (lf 7527046286980775231620) (lf 7527055287578597376016) (lf 1044943972181082182) (lf 7527046286980775231620)) (node (lf 91277957943850287122169870) (lf 131955757547606) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 59928551661581) (lf 1071964473856475204) (lf 59928551661581) (lf 59928551661581)) (node (lf 1957999) (lf 9076843000750429503508) (lf 1957999) (lf 1957999))) (node (node (lf 3557007381) (lf 7896125281440327368728) (lf 3557007381) (lf 3557007381)) (node (lf 34638441930791) (lf 1062934733606715404) (lf 34638441930791) (lf 34638441930791)) (node (lf 103366625961301253300994070) (lf 6789041405042750504968) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 7986913369) (lf 12348489776) (lf 7986913369) (lf 7986913369))) (node (node (lf 101715094462613) (lf 7527082316872943042590) (lf 101715094462613) (lf 101715094462613)) (node (lf 2056383) (lf 1130512368188047382) (lf 2056383) (lf 2056383)) (node (lf 1728667) (lf 1062924286098538504) (lf 1728667) (lf 1728667)) (node (lf 3178789) (lf 891802890870849572) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 80273610948740) (lf 3424565) (lf 9076626837863919976486) (lf 80273610948740)) (node (lf 1302683) (lf 7527055302971760164908) (lf 1302683) (lf 1302683)) (node (lf 12684992669) (lf 16845930564) (lf 12684992669) (lf 12684992669)) (node (lf 1843423) (lf 101164465455116) (lf 1843423) (lf 1843423))) (node (node (lf 13490004101) (lf 3457393) (lf 1044936275599687736) (lf 13490004101)) (node (lf 15637717129) (lf 112162266251316) (lf 15637717129) (lf 15637717129)) (node (lf 57730333745223) (lf 140754334040102) (lf 57730333745223) (lf 57730333745223)) (node (lf 16577798375) (lf 107762072190996) (lf 16577798375) (lf 16577798375))) (node (node (lf 10671480971) (lf 109960827043856) (lf 140751984590928) (lf 10671480971)) (node (lf 62126769446929) (lf 828747552714588168) (lf 62126769446929) (lf 62126769446929)) (node (lf 16040648847) (lf 1130538759688732742) (lf 16040648847) (lf 16040648847)) (node (lf 62129856913457) (lf 828744798566744086) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 30238247673863) (lf 7527046286976412385308) (lf 30238247673863) (lf 30238247673863)) (node (lf 135801968320663) (lf 1130511268139532302) (lf 135801968320663) (lf 135801968320663)) (node (lf 729175) (lf 107761266884616) (lf 729175) (lf 729175)) (node (lf 141303352131776) (lf 17181376568) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 101160438923312) (lf 10000375941)) (node (lf 1302559) (lf 8855301941074556616748) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 16510050422) (lf 1581121) (lf 1581121)) (node (lf 123709958095064) (lf 972854491231944716) (lf 123709958095064) (lf 123709958095064))) (node (node (lf 24740957888523) (lf 8855121781696298680336) (lf 9076897063737167347768) (lf 24740957888523)) (node (lf 1417261) (lf 123157516910646) (lf 1417261) (lf 1417261)) (node (lf 110514274869385) (lf 135250333057072) (lf 110514274869385) (lf 110514274869385)) (node (lf 16175145189) (lf 1044916484390125588) (lf 16175145189) (lf 16175145189))) (node (node (lf 44533509398541) (lf 86871619387416) (lf 9076843038133824847960) (lf 44533509398541)) (node (lf 64325255864357) (lf 1130537656016338952) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192721) (lf 1044953871208480856) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986913395) (lf 8707908120375079010326) (lf 7986913395) (lf 7986913395))) (node (node (lf 118209782145171) (lf 100066027552796) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825639449) (lf 10403086356) (lf 3825639449) (lf 3825639449)) (node (lf 123709622509721) (lf 891787497708060680) (lf 123709622509721) (lf 123709622509721)) (node (lf 3326217) (lf 17181491270) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3211601) (lf 1071965570347876400) (lf 4765048839)) (node (lf 10773348927599370608644) (lf 7084369475098456277038) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 5167980613) (lf 1130522264732368932) (lf 5167980613) (lf 5167980613)) (node (lf 7315726437) (lf 6789077437138304417806) (lf 7315726437) (lf 7315726437))) (node (node (lf 112709673787525) (lf 86871082516496) (lf 140750642348100) (lf 112709673787525)) (node (lf 1062952877763674252) (lf 8855355999663247949896) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 1679563) (lf 1130538758749208632) (lf 1679563) (lf 1679563)) (node (lf 132507057873069) (lf 1153030366190682132) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14161191059) (lf 8264952076524132401176) (lf 14161191059) (lf 14161191059)) (node (lf 103915996881045) (lf 137998104920076) (lf 103915996881045) (lf 103915996881045)) (node (lf 7852302357) (lf 1099009161364930670) (lf 7852302357) (lf 7852302357)) (node (lf 16443539636) (lf 11140464678) (lf 16443539636) (lf 16443539636))) (node (node (lf 48929945346057) (lf 1277980) (lf 48929945346057) (lf 48929945346057)) (node (lf 1007677) (lf 1130538756333289492) (lf 1007677) (lf 1007677)) (node (lf 104576584825608356753915930) (lf 9002893888271801679880) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3490073) (lf 134155988795496) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9739988966106397196292) (lf 3490145) (lf 140753058463792) (lf 9739988966106397196292)) (node (lf 11745419399) (lf 131953073193006) (lf 11745419399) (lf 11745419399)) (node (lf 14430052551) (lf 1130511269750145062) (lf 14430052551) (lf 14430052551)) (node (lf 16443547845) (lf 9076626824669780443150) (lf 16443547845) (lf 16443547845))) (node (node (lf 25840603766799) (lf 6715425569931664982032) (lf 1107994367903793222) (lf 25840603766799)) (node (lf 131404458746023) (lf 1966192) (lf 131404458746023) (lf 131404458746023)) (node (lf 112713566560397) (lf 1107993270875504708) (lf 112713566560397) (lf 112713566560397)) (node (lf 13503521126143666995246) (lf 91269531746326) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 99516339626131) (lf 117657945423896) (lf 99516339626131) (lf 99516339626131)) (node (lf 65424633159703) (lf 1098963530625744908) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610110881991) (lf 7231790284410349322248) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986683961) (lf 14496235568) (lf 7986683961) (lf 7986683961))) (node (node (lf 119309428007063) (lf 7084369466302363254814) (lf 119309428007063) (lf 119309428007063)) (node (lf 1400987) (lf 1130531059885998102) (lf 1400987) (lf 1400987)) (node (lf 1810525) (lf 140746615816200) (lf 1810525) (lf 1810525)) (node (lf 3326245) (lf 7305793448880598712356) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 2483101701) (lf 3506487) (lf 1153029267886997542) (lf 2483101701)) (node (lf 10478020865789331144716) (lf 6715425585324827770924) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 4362592303) (lf 1269840) (lf 4362592303) (lf 4362592303)) (node (lf 1826975) (lf 118756651761676) (lf 1826975) (lf 1826975))) (node (node (lf 13490135177) (lf 3449251) (lf 1107986671322398776) (lf 13490135177)) (node (lf 127554490237064) (lf 131953475846196) (lf 127554490237064) (lf 127554490237064)) (node (lf 57729796874309) (lf 108862053597232) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 127553281785876) (lf 16040911047) (lf 16040911047))) (node (node (lf 11745222791) (lf 112159850332176) (lf 1108013059601662032) (lf 11745222791)) (node (lf 11216124835161333678096) (lf 891797947497889800) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 130856783528078) (lf 138003205521488) (lf 130856783528078) (lf 130856783528078)) (node (lf 62129722499121) (lf 1098960780235505686) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 84023517546404981246148614) (lf 6715398554930970476572) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 9076626847213796245654) (lf 972862741193359374) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 5973401673) (lf 127552476479496) (lf 5973401673) (lf 5973401673)) (node (lf 3195139) (lf 127556503011396) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221666949) (lf 3293509) (lf 891820483057057840) (lf 13221666949)) (node (lf 10551960982613777399822) (lf 8855337969871575646252) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1441187619047702576) (lf 2097403) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 843877) (lf 882782498147827724) (lf 843877) (lf 843877))) (node (node (lf 42334217707533) (lf 6641530507245635469328) (lf 7969885260326791331908) (lf 42334217707533)) (node (lf 59926403915789) (lf 8265042170506912530496) (lf 59926403915789) (lf 59926403915789)) (node (lf 128107668906181) (lf 891813891691561016) (lf 128107668906181) (lf 128107668906181)) (node (lf 1925227) (lf 8707691946493453205524) (lf 1925227) (lf 1925227))) (node (node (lf 79724190736521) (lf 7527046284777389129752) (lf 9076870059731589120088) (lf 79724190736521)) (node (lf 93091568025198314593222676) (lf 140754333794312) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 12396716473473078755344) (lf 1130534362850115672) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16577880275) (lf 91270471270436) (lf 16577880275) (lf 16577880275))) (node (node (lf 118209782145159) (lf 105563585773596) (lf 118209782145159) (lf 118209782145159)) (node (lf 101717107974297) (lf 1130494775867523092) (lf 101717107974297) (lf 101717107974297)) (node (lf 1008925627905540248) (lf 1071931485487235080) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3211535) (lf 15972810832) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13355786375) (lf 3539285) (lf 127550328799280) (lf 13355786375)) (node (lf 12148056197) (lf 8855256906177794457646) (lf 12148056197) (lf 12148056197)) (node (lf 125907571875973) (lf 1130533259848810532) (lf 125907571875973) (lf 125907571875973)) (node (lf 7315693637) (lf 107761669537806) (lf 7315693637) (lf 7315693637))) (node (node (lf 95118293049477) (lf 7084324422609508073488) (lf 9002983993249698086980) (lf 95118293049477)) (node (lf 26941189316623) (lf 131954818023496) (lf 26941189316623) (lf 26941189316623)) (node (lf 1663115) (lf 1130512371275055172) (lf 1663115) (lf 1663115)) (node (lf 132507057627309) (lf 1098959680724140052) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 7748434236364146507923) (lf 7896026202248525037592) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 6936804533563976614036) (lf 1130511268005314572) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 48934106587207) (lf 1130538762775740532) (lf 48934106587207) (lf 48934106587207)) (node (lf 135805189939383) (lf 11140726822) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 48932092846101) (lf 7379472335485979164702) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564861) (lf 738675561106538518) (lf 1564861) (lf 1564861)) (node (lf 2056413) (lf 7969885227341442498568) (lf 2056413) (lf 2056413)) (node (lf 3473693) (lf 135255768875116) (lf 3473693) (lf 3473693)))) (node (node (node (lf 9740205143287027277828) (lf 3309923) (lf 7305793459875714990136) (lf 9740205143287027277828)) (node (lf 100617059360903) (lf 7527091336166825705524) (lf 100617059360903) (lf 100617059360903)) (node (lf 15503909063) (lf 137999850012710) (lf 15503909063) (lf 15503909063)) (node (lf 1892455) (lf 972855590743834638) (lf 1892455) (lf 1892455))) (node (node (lf 9961448981879765196810) (lf 98965710602256) (lf 9002983994349209714758) (lf 9961448981879765196810)) (node (lf 1071952929991475342) (lf 1130480481410842632) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 130305886822541) (lf 108862053679174) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507192090799) (lf 108861718052886) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 99516339626117) (lf 1245208) (lf 99516339626117) (lf 99516339626117)) (node (lf 93696104730989123407757334) (lf 140747891376140) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 135804250415255) (lf 1153002877594271752) (lf 135804250415255) (lf 135804250415255)) (node (lf 7047159865) (lf 16375513136) (lf 7047159865) (lf 7047159865))) (node (node (lf 119309428007049) (lf 105563719991326) (lf 119309428007049) (lf 119309428007049)) (node (lf 1548349) (lf 1098963531296833558) (lf 1548349) (lf 1548349)) (node (lf 761933) (lf 9002983960264349253640) (lf 761933) (lf 761933)) (node (lf 3309863) (lf 8707755005684329529380) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3408175) (lf 1153049058962374692) (lf 1161938600137375748)) (node (lf 972878684850667656) (lf 117658348077086) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 4094074909) (lf 11141341222) (lf 4094074909) (lf 4094074909)) (node (lf 14832738461) (lf 9076842994153359736840) (lf 14832738461) (lf 14832738461))) (node (node (lf 110511187370119) (lf 3309929) (lf 8781532985775163473976) (lf 110511187370119)) (node (lf 11208532105) (lf 105565196386356) (lf 11208532105) (lf 11208532105)) (node (lf 44535120453701) (lf 1130533259983028262) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986864231) (lf 82473304375316) (lf 7986864231) (lf 7986864231))) (node (node (lf 87420906365063) (lf 100065222246416) (lf 1153049061244076102) (lf 87420906365063)) (node (lf 62125695688749) (lf 10402988040) (lf 62125695688749) (lf 62125695688749)) (node (lf 1062970472097464460) (lf 1130531063107223622) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16040911023) (lf 130851950936086) (lf 16040911023) (lf 16040911023))) (node (node (lf 810733704834072708) (lf 86871887822876) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 135802505339063) (lf 738675560569667598) (lf 135802505339063) (lf 135802505339063)) (node (lf 8191327264458147414166) (lf 7305586267904576503816) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2056435) (lf 12348686392) (lf 2056435) (lf 2056435)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 1098969576328790054) (lf 2483200005)) (node (lf 103914386137229) (lf 98967589650476) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575607) (lf 16846225512) (lf 12953575607) (lf 12953575607)) (node (lf 1585320401457348696) (lf 17181016076) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 11476770955) (lf 3416479) (lf 8707908139066776682552) (lf 11476770955)) (node (lf 11745468587) (lf 105565330604086) (lf 11745468587) (lf 11745468587)) (node (lf 57730333810761) (lf 127553751547952) (lf 57730333810761) (lf 57730333810761)) (node (lf 9076870068535266164902) (lf 17181081620) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 26939175854093) (lf 131951059927056) (lf 1099009158747635792) (lf 26939175854093)) (node (lf 16308936883) (lf 1130522262853320712) (lf 16308936883) (lf 16308936883)) (node (lf 44535388905489) (lf 138004682096720) (lf 44535388905489) (lf 44535388905489)) (node (lf 141303419363561) (lf 882787995705966614) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 100615985504407) (lf 7379508363183486566428) (lf 100615985504407) (lf 100615985504407)) (node (lf 31339772813337) (lf 1071941932995690510) (lf 31339772813337) (lf 31339772813337)) (node (lf 6510288921) (lf 17180983304) (lf 6510288921) (lf 6510288921)) (node (lf 3482023) (lf 13288210502) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1543577607) (lf 3293511) (lf 1071964470836232240) (lf 1543577607)) (node (lf 999903581552459918) (lf 117659287601196) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 106115624304824) (lf 828752501791981604) (lf 106115624304824) (lf 106115624304824)) (node (lf 1925349) (lf 1044912086343876620) (lf 1925349) (lf 1925349))) (node (node (lf 95117487743115) (lf 85771570872336) (lf 1153030369411907652) (lf 95117487743115)) (node (lf 103915460010125) (lf 117660629778496) (lf 103915460010125) (lf 103915460010125)) (node (lf 972888033719779464) (lf 1130522266074546232) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 7969876226739257507860) (lf 16040943819) (lf 16040943819))) (node (node (lf 9731948680) (lf 6715398552731947221016) (lf 9076897090125446414440) (lf 9731948680)) (node (lf 134702322573461) (lf 10403020812) (lf 134702322573461) (lf 134702322573461)) (node (lf 16309215443) (lf 1071984265065775208) (lf 16309215443) (lf 16309215443)) (node (lf 958579) (lf 11006509092) (lf 958579) (lf 958579))) (node (node (lf 7896026205551489900678) (lf 8855355975473992138780) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 106115288703129) (lf 85222083919892) (lf 106115288703129) (lf 106115288703129)) (node (lf 778333) (lf 8560117987306438590472) (lf 778333) (lf 778333)) (node (lf 3522833) (lf 129756868477016) (lf 3522833) (lf 3522833)))) (node (node (node (lf 13355901063) (lf 3473755) (lf 17180524592) (lf 13355901063)) (node (lf 1368103) (lf 7527172397661583638574) (lf 1368103) (lf 1368103)) (node (lf 125358017388676) (lf 1107975678689460260) (lf 125358017388676) (lf 125358017388676)) (node (lf 15906709733) (lf 135249460641806) (lf 15906709733) (lf 15906709733))) (node (node (lf 7526974222789667537028) (lf 94567664025616) (lf 1153052359644790852) (lf 7526974222789667537028)) (node (lf 61026049777679) (lf 1671244) (lf 61026049777679) (lf 61026049777679)) (node (lf 59928820162629) (lf 1044942876092203076) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080994218401956012) (lf 1153040261795479572) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 29139004497941) (lf 8265042148516679974936) (lf 29139004497941) (lf 29139004497941)) (node (lf 9002857885867424645268) (lf 972862741059141644) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232641372183) (lf 7231754255613330292744) (lf 52232641372183) (lf 52232641372183)) (node (lf 135805122822326) (lf 134151559610406) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 10330573028832560988168) (lf 8855220868584682405918) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1564851) (lf 882790749182656534) (lf 1564851) (lf 1564851)) (node (lf 1826971) (lf 1153030365385375752) (lf 1826971) (lf 1826971)) (node (lf 3473695) (lf 135256305746036) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 7231952430489609371686) (lf 1138823)) (node (lf 253979) (lf 1294366) (lf 253979) (lf 253979)) (node (lf 12953559197) (lf 12349300792) (lf 12953559197) (lf 12953559197)) (node (lf 6510338079) (lf 90169349013516) (lf 6510338079) (lf 6510338079))) (node (node (lf 110510650499205) (lf 3309933) (lf 7969885253729721565240) (lf 110510650499205)) (node (lf 15637733513) (lf 109963242962996) (lf 15637733513) (lf 15637733513)) (node (lf 48933703852103) (lf 1107976778201088038) (lf 48933703852103) (lf 48933703852103)) (node (lf 7986798631) (lf 91269397528596) (lf 7986798631) (lf 7986798631))) (node (node (lf 10671497359) (lf 105562780467216) (lf 1071975465952673872) (lf 10671497359)) (node (lf 35737416605713) (lf 747682759421771784) (lf 35737416605713) (lf 35737416605713)) (node (lf 13624729743) (lf 1098987171132375110) (lf 13624729743) (lf 13624729743)) (node (lf 62129856946257) (lf 747680004737122326) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 17044108140551) (lf 6715389547731715719196) (lf 17044108140551) (lf 17044108140551)) (node (lf 100617327796375) (lf 828747553117241358) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 91268592222216) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248944320) (lf 130854232637496) (lf 17248944320) (lf 17248944320)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 1153040263003439142) (lf 10000343173)) (node (lf 990895282651873428) (lf 100067101294636) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 12819292319) (lf 16846274670) (lf 12819292319) (lf 12819292319)) (node (lf 141302345490649) (lf 8560036924712169029644) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 7453250302387237781643) (lf 6420151563962208682000) (lf 1153049060304551992) (lf 7453250302387237781643)) (node (lf 15772016811) (lf 109963377180726) (lf 15772016811) (lf 15772016811)) (node (lf 99135754527527676485861384) (lf 138004682096688) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 891794094777827348) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 44533509398543) (lf 7379400274593406222360) (lf 8707908156658962727000) (lf 44533509398543)) (node (lf 1089971177462849682) (lf 1071941932593037320) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 62128917192777) (lf 138005219033168) (lf 62128917192777) (lf 62128917192777)) (node (lf 140753663541480) (lf 1098960780235767830) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 118209782161559) (lf 98966515908636) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825655833) (lf 1107970730014720014) (lf 3825655833) (lf 3825655833)) (node (lf 6510288969) (lf 8560036922513145774088) (lf 6510288969) (lf 6510288969)) (node (lf 3211529) (lf 130855172161606) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764852231) (lf 3391821) (lf 972886377069330480) (lf 4764852231)) (node (lf 1315106070263595045) (lf 1409068) (lf 1315106070263595045) (lf 1315106070263595045)) (node (lf 140750441922744) (lf 891802896575283236) (lf 140750441922744) (lf 140750441922744)) (node (lf 1990891) (lf 8707836057283482812428) (lf 1990891) (lf 1990891))) (node (node (lf 112711552835723) (lf 6715326490739862650896) (lf 1071964470836330564) (lf 112711552835723)) (node (lf 846771849111306380) (lf 131954281152576) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1663051) (lf 1130534360702631992) (lf 1663051) (lf 1663051)) (node (lf 62129722466349) (lf 891794095449096212) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 82814444134824463330082835) (lf 6715425574329711493144) (lf 1153056760912593012) (lf 82814444134824463330082835)) (node (lf 101716973625493) (lf 1130493675819008012) (lf 101716973625493) (lf 101716973625493)) (node (lf 7852466245) (lf 140753058881640) (lf 7852466245) (lf 7852466245)) (node (lf 134706416615604) (lf 134151425392676) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 31337759301653) (lf 123155772080156) (lf 31337759301653) (lf 31337759301653)) (node (lf 516157) (lf 1071941933398343700) (lf 516157) (lf 516157)) (node (lf 1007711) (lf 7969876220142187741192) (lf 1007711) (lf 1007711)) (node (lf 3375385) (lf 17181638744) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852209159) (lf 3408225) (lf 140751984590896) (lf 40133852209159)) (node (lf 1324114369164140550) (lf 117659421818926) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1468229558448218118) (lf 137999849750566) (lf 1468229558448218118) (lf 1468229558448218118)) (node (lf 16443613413) (lf 9076545759876487626766) (lf 16443613413) (lf 16443613413))) (node (node (lf 7527046286980976582788) (lf 8855220860888101011472) (lf 1062958370958999622) (lf 7527046286980976582788)) (node (lf 96218744414351) (lf 1753174) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344237589254090412032012) (lf 1130534361507938372) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129856929839) (lf 1153049057888632852) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 83417800140907063963435012) (lf 112160387203096) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 31339772698647) (lf 1130533258238197772) (lf 31339772698647) (lf 31339772698647)) (node (lf 103367511432038939215151126) (lf 81372987424776) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986913337) (lf 13153894448) (lf 7986913337) (lf 7986913337))) (node (node (lf 119307280507029) (lf 8855247890182446678046) (lf 119307280507029) (lf 119307280507029)) (node (lf 1466539) (lf 85222218137622) (lf 1466539) (lf 1466539)) (node (lf 2056395) (lf 1071931485487497224) (lf 2056395) (lf 2056395)) (node (lf 3195173) (lf 972867685371478052) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1089541) (lf 3359031) (lf 882796791798988838) (lf 1089541)) (node (lf 1269907) (lf 8855220876281263800364) (lf 1269907) (lf 1269907)) (node (lf 864795044384964764) (lf 13288824902) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15101321375) (lf 107761535320076) (lf 15101321375) (lf 15101321375))) (node (node (lf 10268844169) (lf 3482023) (lf 1062950674377605176) (lf 10268844169)) (node (lf 15637880969) (lf 117659824472116) (lf 15637880969) (lf 15637880969)) (node (lf 48933166964745) (lf 138001057775664) (lf 48933166964745) (lf 48933166964745)) (node (lf 15638257863) (lf 108861583835156) (lf 15638257863) (lf 15638257863))) (node (node (lf 11745222795) (lf 109960827043856) (lf 1062977062656868432) (lf 11745222795)) (node (lf 11215908654132681342992) (lf 1130504670667014152) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 130856783528134) (lf 140750777180230) (lf 130856783528134) (lf 130856783528134)) (node (lf 62129856716849) (lf 891795194289455126) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 47832447000599) (lf 8855211860285916020764) (lf 47832447000599) (lf 47832447000599)) (node (lf 7010591510958326464662) (lf 891797947900542990) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 5973401625) (lf 108860778528776) (lf 5973401625) (lf 5973401625)) (node (lf 141303352131776) (lf 108864805060676) (lf 141303352131776) (lf 141303352131776)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 972878680487821360) (lf 11074117765)) (node (lf 10551816850382935736334) (lf 105564659515436) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 11806208975238779568176) (lf 16509788278) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 140752589668572) (lf 7231952416195958210572) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 42333143932939) (lf 83572547584016) (lf 1153055657374416952) (lf 42333143932939)) (node (lf 26941055082509) (lf 131953610063926) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107668906183) (lf 138005219033136) (lf 128107668906183) (lf 128107668906183)) (node (lf 15638241481) (lf 1062930883168043028) (lf 15638241481) (lf 15638241481))) (node (node (lf 44533509398537) (lf 86871619387416) (lf 1153049062452035672) (lf 44533509398537)) (node (lf 64325255864341) (lf 1107970729612066824) (lf 64325255864341) (lf 64325255864341)) (node (lf 12396716473473078755400) (lf 1130531064315183192) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 16577896691) (lf 9076843001849941131286) (lf 16577896691) (lf 16577896691))) (node (node (lf 100615985488007) (lf 7379562406379015110684) (lf 100615985488007) (lf 100615985488007)) (node (lf 4362543129) (lf 738675560972320788) (lf 4362543129) (lf 4362543129)) (node (lf 119311441666201) (lf 74772159791112) (lf 119311441666201) (lf 119311441666201)) (node (lf 3195149) (lf 14496235600) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9597689991) (lf 3244369) (lf 1107994367903711280) (lf 9597689991)) (node (lf 12148121765) (lf 7379517380278345973806) (lf 12148121765) (lf 12148121765)) (node (lf 11953940561512800755716) (lf 1044925283906158628) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 7852597349) (lf 9076473702282449567758) (lf 7852597349) (lf 7852597349))) (node (node (lf 95118293082253) (lf 6420241635954756255760) (lf 8560262135479863541828) (lf 95118293082253)) (node (lf 8707709974640019669132) (lf 112163608428616) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15772262603) (lf 140749837656120) (lf 15772262603) (lf 15772262603)) (node (lf 130307900154029) (lf 972858889278717972) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12013723795) (lf 98966247473176) (lf 12013723795) (lf 12013723795)) (node (lf 134702859460773) (lf 828747552983023628) (lf 134702859460773) (lf 134702859460773)) (node (lf 12544200349672228290580) (lf 1130537662861443182) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 2023543) (lf 101166210285606) (lf 2023543) (lf 2023543))) (node (node (lf 48932092846103) (lf 6420241643651337650206) (lf 48932092846103) (lf 48932092846103)) (node (lf 516147) (lf 140747891441684) (lf 516147) (lf 516147)) (node (lf 1827037) (lf 9076680864566774104072) (lf 1827037) (lf 1827037)) (node (lf 3375389) (lf 135255500439656) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9740205138888510980100) (lf 3514795) (lf 1099008059235991600) (lf 9740205138888510980100)) (node (lf 15503581351) (lf 1425454) (lf 15503581351) (lf 15503581351)) (node (lf 15503794375) (lf 891803996086911014) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 882783597659455502) (lf 16443547813) (lf 16443547813))) (node (node (lf 81604190059559036492267526) (lf 7084360451406527102992) (lf 140750776565830) (lf 81604190059559036492267526)) (node (lf 131403384938639) (lf 85221547401228) (lf 131403384938639) (lf 131403384938639)) (node (lf 130305886871693) (lf 1130538759554515012) (lf 130305886871693) (lf 130305886871693)) (node (lf 1648379043718709294) (lf 10066722838) (lf 1648379043718709294) (lf 1648379043718709294))) (node (node (lf 86321931657349) (lf 8855446045267516456984) (lf 86321931657349) (lf 86321931657349)) (node (lf 93694038668630720082395158) (lf 1130537656284774412) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 135804653084887) (lf 7305577260705321746440) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852597337) (lf 15570108464) (lf 7852597337) (lf 7852597337))) (node (node (lf 101715094446217) (lf 8855256897381701435422) (lf 101715094446217) (lf 101715094446217)) (node (lf 2056363) (lf 1130533258909286422) (lf 2056363) (lf 2056363)) (node (lf 794717) (lf 8560262102494514708488) (lf 794717) (lf 794717)) (node (lf 3162407) (lf 7969876235535350530084) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 4630585349) (lf 3359035) (lf 1153030367398641702) (lf 4630585349)) (node (lf 10478164980977407000588) (lf 7084360466799689891884) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 4362592287) (lf 1007696) (lf 4362592287) (lf 4362592287)) (node (lf 1843297) (lf 127552744914956) (lf 1843297) (lf 1843297))) (node (node (lf 7379382255801213173892) (lf 3506553) (lf 8560262128882793775160) (lf 7379382255801213173892)) (node (lf 1044936279761125512) (lf 131953475846196) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 44535120437257) (lf 138001997414448) (lf 44535120437257) (lf 44535120437257)) (node (lf 16040911015) (lf 129752305074196) (lf 16040911015) (lf 16040911015))) (node (node (lf 11745353871) (lf 8855401004873196158992) (lf 140753058463824) (lf 11745353871)) (node (lf 11216124835161333661712) (lf 1130512367248523272) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 130856783495310) (lf 127553751547984) (lf 130856783495310) (lf 130856783495310)) (node (lf 62129454063665) (lf 1107967979624464406) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87421443301523) (lf 7084333436405832597532) (lf 87421443301523) (lf 87421443301523)) (node (lf 9076653869361651826838) (lf 1130522263255973902) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 48934106505241) (lf 129751499767816) (lf 48934106505241) (lf 48934106505241)) (node (lf 3219847) (lf 129755526299716) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221798021) (lf 3342661) (lf 107757508788272) (lf 13221798021)) (node (lf 105014031999119) (lf 109962706092076) (lf 105014031999119) (lf 105014031999119)) (node (lf 1441187619047669808) (lf 747687708499165220) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 7969876222341210996748) (lf 876645) (lf 876645))) (node (node (lf 42334217805837) (lf 6715317483540607893520) (lf 8560181070686570725444) (lf 42334217805837)) (node (lf 90671650296583557193433100) (lf 109964048269376) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 119310502109321) (lf 1130512370469748792) (lf 119310502109321) (lf 119310502109321)) (node (lf 7449976939) (lf 9002839851673342902292) (lf 7449976939) (lf 7449976939))) (node (node (lf 79724123619464) (lf 7895981166252251250712) (lf 9076897081329353392216) (lf 79724123619464)) (node (lf 101716973740197) (lf 698136016963354636) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396716473473078722576) (lf 1130537661385048152) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 16577880243) (lf 11006246948) (lf 16577880243) (lf 16577880243))) (node (node (lf 6715326495144419672198) (lf 105563585773596) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953526455) (lf 828747553519894548) (lf 12953526455) (lf 12953526455)) (node (lf 123159866687640) (lf 140746615554056) (lf 123159866687640) (lf 123159866687640)) (node (lf 3244303) (lf 16375513168) (lf 3244303) (lf 3244303)))) (node (node (node (lf 10134610055) (lf 3359063) (lf 129749620490288) (lf 10134610055)) (node (lf 15369412773) (lf 100067235512366) (lf 15369412773) (lf 15369412773)) (node (lf 125358017413317) (lf 1071946881670430756) (lf 125358017413317) (lf 125358017413317)) (node (lf 7315693605) (lf 108861181181966) (lf 7315693605) (lf 7315693605))) (node (node (lf 112710479093893) (lf 7379472327789397770256) (lf 1153040265016705092) (lf 112710479093893)) (node (lf 61026184060967) (lf 1638472) (lf 61026184060967) (lf 61026184060967)) (node (lf 15772246155) (lf 107762542051396) (lf 15772246155) (lf 15772246155)) (node (lf 130307497500845) (lf 1107966880113098772) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759972) (lf 891797947766325260) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 65426915254343) (lf 140753864188020) (lf 65426915254343) (lf 65426915254343)) (node (lf 135805928259798) (lf 118758396592166) (lf 135805928259798) (lf 135805928259798))) (node (node (lf 48932092846089) (lf 7527046288075924013086) (lf 48932092846089) (lf 48932092846089)) (node (lf 1548467) (lf 747682760361295894) (lf 1548467) (lf 1548467)) (node (lf 1810587) (lf 8560181037701221892104) (lf 1810587) (lf 1810587)) (node (lf 3522845) (lf 17181802604) (lf 3522845) (lf 3522845)))) (node (node (node (lf 84122371432583) (lf 3342691) (lf 882806687403638840) (lf 84122371432583)) (node (lf 127005875364007) (lf 100067638165556) (lf 127005875364007) (lf 127005875364007)) (node (lf 14430036103) (lf 972868789379727398) (lf 14430036103) (lf 14430036103)) (node (lf 7449944167) (lf 1071934784022380558) (lf 7449944167) (lf 7449944167))) (node (node (lf 9961448981879765196806) (lf 7084369458605781860368) (lf 1153040265150922822) (lf 9961448981879765196806)) (node (lf 1071961176664260750) (lf 698136016694919176) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 130306960629901) (lf 138001997496390) (lf 130306960629901) (lf 130306960629901)) (node (lf 16175194343) (lf 10066984982) (lf 16175194343) (lf 16175194343))) (node (node (lf 6641530511650192507012) (lf 6346391615862070296604) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 101717107957927) (lf 698140415144149006) (lf 101717107957927) (lf 101717107957927)) (node (lf 118211661586583) (lf 82472499068936) (lf 118211661586583) (lf 118211661586583)) (node (lf 1693418338862825528) (lf 16509747248) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 828746454143238280) (lf 109961766567966) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 4362575925) (lf 1130537656955863062) (lf 4362575925) (lf 4362575925)) (node (lf 761885) (lf 1153040260990173192) (lf 761885) (lf 761885)) (node (lf 3326247) (lf 1153030367264423972) (lf 3326247) (lf 3326247)))))))
set_option maxRecDepth 524288 in
private def p37574 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x289a0e3c1c71d26076c7c441c783b2077c74d41c3838e00440e14d8d9ade368c19c8d8ca56b107c3079204a567135428c475582a205fa3a8c7550c921d42375c013019a45f2373c6eb0c8e1b9a401c89710054ac628f8517015a0482957c2a505d94ab633c8264a5570294072424787c60f7430b8246870f045400a4383870e0e0c1fd52a98dda145a953c42f08620a0a952c42d072d4a8e0a881c0a543191432387088e1b425484c870d212d4a7e2f285189113209c444529d8ce246ba94dc79b11014a5e94b911b22161dec84a529980460af41285297a52e44443bc9092a52f1df43bb909aa52b05440c25293814a0482948c6190be54a3e05280e88ecf1cdc3a947638ec619343b3528da0be4184386905ca31708548c585f2a51719c4944c4fd08cd4a1e3518282a50b180c90a52838852474a93fc5d724fd4a0630a863524ff176c28b463b8c06119a122c61d048918e631d85d70c71206e44e881aa4fb1d644af527b8cea119a93cc2d105b20aa407351cd88624732118c213046149de30b8634a4eb029407352018432084c0735039a40240e2939c2a9002949160259244a4e30dc4137526f8852111a89fc10b028d21063d6879b8f36210423750b58d2211ba851d0b50ef21ddc85150b5a16a1df489f526d80aa11c2935c03308cd49a619183faa13f1dbc3b6909ea4cf0f8c1fa82cea4cb00f40c052638d3e1942930c26f24bf45c43d6525d82b215cc2a6525b89821aea92cc6150a31495e02b920c9ad304d409b8d68a4ab1d2c47d525380ee1fbe3f79251914a1eba407c899101d493e356826d249b45c4440524b9146202a924c1351c45491e9168852a48b11bc921c0772483210445187aca47f1dac697523d8956124458f523b854e0be291cc0570a31216e44e885aa46f12fc91ac03308c9487e32887870e7a17ca909c66f0e4a1b8490f84f909e613f4371923524261e3a90bc4bd0d75484e90b862f0eaa1d3490883eb07ea484a91ac7250f19484e206921323411cee39d874ca4670ebc1db8aa2a463107421c489b880610ea3d2c7a5113548be3f6922d91462102915c5df0be2140a914c0050185489e02c809ea44b015c02e8518a447163c2e052218d261aea90fd21f0e4a19bc37186e10f1a18bc3189221042e08641f583f50be2140c070874d0c9a1c2400a811d05f201a428c52218e4a1e34318862f23be19bc27b874d24231e1c908521f8e4a19bc370878d0c06485a90ec659093a115a90dc7b90fe14866337874ca42f1e3490ac6150c69484e1a882cea4231ce42f9520f8666196c0138252a41b0a9c0558120a417482c09a81271cc1482e705812f1c3503be0a8818081d703ac00580eea2ef10bc8bb5205a40a189a904c20f0846064411d52078c52481621e920390ea21dc41851bd842a0912228c56f031346f43f24183830600340c4444f88a20f742275069807a11823cfc7af0f3b001c3cf879c8fa722743e95039a0d240e43ba9072a403480481b877320d948063be8771207547fe335845ea3fb196c12851fb826247e60998f72a3ef15e4241501586560fea808d0110ee24052816c77d0ee640b28fac323073147ce01e8184a3e347c484990950ee242728f8d1f122161dd488e51f18efa1dcc88951ef82a207128f6c03f002947ae33884f908bd47a633884f908cd22464518890974f2ea45d385f2a3cf478c44151e58cf200fc231483d90d620f28f1c8a50fdd478639b876482a7054c1fd47f582a200ec1ad81848f471e8c3fa40af843202ba8efc60323af135428147eb84b200523d5c7eb0c521eac43c47e1a3ae1f828eec157037d476e0a881bea2b718148ad51d9823e0bfa8ebc8a910d94756327874ea3a70a9c17f51d18a2a3e9a8e7c3cb2341473630e8215023e091a8ddc2132375472e3528282a393103c22647b991321ee28dcc2132371223644c888ca38f1cdc3a651c58c06140a8e1c8a510714706000865d0da2115c44688991075217e454885ea37f1f1443751bd8f4a21828ddc6072373103c11851b7907a21ac3f951b5881a46628aec60722b9205640a889d0fb546ce0d48206a36320e44528882a35f1b0437151ad854e0bea8d5c6950d7546a6334874f0c9a1aea8d3c6450ec146968d287770ef23e228d2cf8b0ef63f128d1cf911f961df47ea48958d361d823d3c7a7112946862068446a33f0f2c223519d878e45828cdc0df0461466615382d4a32f1dbc3b68f88a32b13642f9519387c20bea8c8c76d0ed63f128bdc41b22f5463e3d387c302751f6641587c5914e1f623d4c83102761ea43e2518d84ae1044167518b82b20912409c8a7102546262ca85450ab1461e2a2856ea30b0c8c8c051838806270a8c0c2a708220fea8bfc41302f208ba8bec231045a104c0c2517b86420de28bcc3c3040d45de10a81a7048945d633a8464a2e71fb48b8c8a30fed20ce3d5883290f71e6c43d86429013225c404516f88521e3a402c8a9100945b60a88014a2d7085412351699052459e45487e08fd321dc3f4516587be0e628b1c3c522c3102c223515f88220b428aec21301c6456e20a8230a2b3083405c82230276392e3ec88a70f8111067248e330e22392a117c213045d10fe22083cf087d455e10685fb080608828aac20f0c1e107c11d462d813a0822315c62d0b8e18aa8a9c6cb07ea17ca8a8c4db0a2d) (ReplayFast.packedGroup 6 0x9ba9dcc53b0d5a13849dc53c180664efe3358462a77b178c31b52c585ba4b129ddc40f045d4ee63298462a76f10bc12053b586de4bb29d9c51d09aa4ec605480e6a75f0c940ae53ad8e4e1aea9d5c32902b94ea631e8456a74f178c31a483b909a20ea9d2c61704854e8e3389372a6f700cc02e937aa74301748be539f80664e763358464a73713640575399989e31442f953978c3a090a926c4e908ad3fee8d893929ff349349c94ff59ff23fec24e8ff48b8718542e149658b3216c44b25353809a4d4a9cac68504d94e4e32c86aca7231a74241537b8906191423253718d061c7c23792470a7d4d7e274921c9ff312442438ff8a57b013c95e52f1a5e242d2555c67108c52a365558969074e2a32801c71f0e3a400a9a2c15123494cfe2f085e90a314cb60628014a60f1e2c22752cf8c2e45aa963c60504594b1607d92c504d94af685a869105ba4bc290bd2150c2a4e1a909c615256546960e081c5085e468e30e916aa3371a94241517d8d2e120a8bdd2150c2a4dea8acc05f258d454e02492bca13f084c8be502d88124562808c68526e122a632a9344914f1a6c9af48a580aa4c1a451c6c1242522668169010912f1e248a9487fa34a468a43ec04526a521de388933e90eb0124979486b80aa4b3a434c0552659219e3b5909e90c719ac90b4221841a088211bc20f046d08f6107823c90af181c8cd4223841a088a112c20d04490876106821c843f083410f4835874a45ea11dc20f047508e610782388fbf20d43ef47c7906a1f1a0a7c877029d209e43b88748fab21dc3ea47b5904e1ed2269c86b09a51e8643587a0908f21ac4234851912e2142425c89710951f0e44b87c29043229c4104799914e1e62427c8a7109d205e4548816909b226442b47b7914a1eda003c8a3000d190e43f8642904b21f432145d590d21752411c8670ba9208643185d489a7213426943db904a0f6a3e4c82307b51e6641083da829f1f240a740078f32001a3d0c7a1000d4b6e33792daa71f193c3715311809e4c429c6c60524ed4be602a92f8a61f125c98752998cbe4a6285ac05521694e2e21491a0a2b7084c8ad415d842e05723a1c7870e8508ae109822a845b084c1164233842608ca365c7890d95090e10a8242849308541244241842a0902445c6a11115472e03491caa7130fbc1f483988deb067c00a463f820200521a3c63f0de90b661a383fa85a70b4c1f082d8a70f176c28e53858cea16329c1c7030e554e0600980e4a6ff12e42bc92caa6fb175c9bdc5db0a314c4e3389312a30b10b48c25379866206123ffc8270ffd4dde26c8506a6eb0dfc1fd537389aa141a9b8c2df0e2a493a9b7c6c122a148d63419234a6db1a0c94d536ba5be1ab29b4c4d50a2d1bae30386eaa6cf15ec2e0536590de21664538858a6c71f6421b51e18d460e2c8f0536182aa17ca9afd2e10ebd4d76342932490831a0c420535b824a01da9acc065072a4a1a9abc66f238d4d56341846e913b006c0ed807890cb045c00a48618ac211c22b5c56b0baa218444e8864a6a71a149795351815217ca9a7c6590cfe1c54356534d826201da984c7370cea4c229a5c6c10dc122263da88890d594d2644487b4a68f07ec2e053458e361ab29a1d25f00e94b0e03392c2a683144c2f9488b80ce160c241451f914a222a28dc51b0bc6147a3ddc8a30f754cfe15d865d09da4c7a99ec7f70635224e37a87ff104e224a97bc66b25ed4cee01c8464a6730aec27680c2903f22a440f83daa66f072c2e053058d2e4c1299ac6150c654cce39b875ea60f158498353318cce1b0439186e4a65f1ed4413884908d94c1e3489307265b0dbc97c532b83f24ca6017809ea5db015497692f8a5d7015497552eda5da1ffa983d2e708e11efe07d87bf1089492e2f485e30b0920e641c88a500aa4c1a18ec26d063a1fde92587f6a64f0f8417c47cd91461f32992c36f04dd4c8e2f48584a62700e4989434186960d041fd52eba5d64b9c03e52efa5de01e2990c4d50a394c7e35f86d0a63b0d4c0c1531b8e7e1d8298cc55b0ec509161229292a62f05340ce52c38d2e12dc961438187020fea967c375259e4be4973d2e7108d4c56333803909664c4e27e8462a60b19ac98251f78d2a12dc8fb53118d1211ba987c04b25d54c3631e9244a617000c07d530986a61d4a983c843216949c600980ec80fb1a3c938407b80f6000403e530589661aea981c69124894c0696c86e0a5ff04440a347e38f8a1f8a97ec515028d49469288838a5f7089c0c352f7807a4bda97cc69104dd4bde25e8464a5eb074c1b7926100f54bce16e826ca5e3211c973826ca5df1ed4976c827109242d2975c68d0abe11c2974d1c3108548d691a87fea5cf21ac3fe52e58bc61402971c69b112a4b8632787088ae715cc2f952dfa45a220296ec2df04d94b6e37192d98c9e1d3291ac827109211ba2c6c4b52469162e2c585e10b194b5e39b86750ca14b562e284750b7d4b4e33a9236a5a30dd41b34e2b803a006471552cf8d1a15a423852cd910e01e43d9c86b0f654b2e350839f80ba120a1cec39d07ce0e7a964c02d027a4a3a963c1c503860034087809ea58b1fec3dfc8990f7d4b0e2bd8482a583003400481bea57f00240e052bd84da497c03c43678d0a0144137436386ce0f7c1b152bb8c3211d42c252b98c2a18da95bc3ff0802)) (q (ReplayFast.packedGroup 6 0x6e400a556b8b8a162aa9bc35b2a6d55a615682feaacf10bc30d81bb237955963068ac8aac719343228752aac310bc0d38240aabf186c0d48242aabb186c0d491bcaab710bc0db8240aab317ecaa555578bf6552caaad1bf0c4d554e2fd954b237e18a23e3c62b02761f1c43c55518bd2178c2c4554f847a55363f08626aa97102405c8222aa93183c4fe554784e60bf2aa2c6450c961ba439555438102051aaa0d44d0a3154fe2a285970ab154f64158438aa77175c2ed9500aa6310041819530aa73025c0a455378cee0992a9ac27505310c061e1827905310bf618083e905f9545e2099516aa67044438182feaa630a94160552f84e60e72a96c3b3075a29ea9c4c27327120beaa95c66d04c954a6302917eaa4f036411655258f1618e2a91c1712a4315240ae551f8852467aa8ec47f2565546e0d7839aaa331374057551782f208aaa8ac429233947568ea86e4a5c3193497055138c0a4852a88c73d0a99543e1c4806523b554361e88376aa17181495c55098d361c22311c5f70b4a188aa83c0d9237554162d28558aa07135428055018e06044428e54ff812e0f2410454fd8a8a16542b754fb8c2618daa71c4dd29c553e636d86d50ca153de04581488d8b109c36254f582220be2a79c3bf088d53c6413889ea9df095c192835ca9db019c10354eb8c0618d2a72c0d329c953a612b835ca9cf1a6435d54e5818e0052a71c105015d538612b8298a9bf0c8c1b054dd8f1e18e2a6dc67108c920d640b87591069536606d8148a9af18148ad822f006a032c0b88014a9ab206c3f254d38c0a08baa67c415299d21763ef885ca9a320cc45054cf8c0a527aa66c3cb010a081aa65c25706bd532620694aaa98f11f432854c5a74e141aa61c5b5242953060308014a92b1924a4a54bb8c0a52eaa5fc3530ea152f603391daa9771e2c95c54b98c2e45daa51c431294552de2cc862aa96b059c11054b386ca52c61f782d0a95f111ca56c3e905a152ae214844ca95318149dd54a7832e0de2a52c4050bfa02fc112c16d0449528e08692cea9430f2c227549f81ae08c2a4ec7c50fa1526e3389499859e525e15586e0a92b193c3705493884e45861dc91609e2309cc17c4dab8c0a46e26c3c6050461112e21383c1089536067888d8700aa014c6c04d879e2236ac0288d869e23011c024804b1e21524602484970d2201e49208470a91f1994a0e548d83d64a8a9d0c4bb2741522e022812b00e952260ec941b0fde01ea8b6c05f22d9521e09b807aa90b1a441365483a83a04c492954818f6601eaa3fc26501c6060aa3ec06127dd51ee20a8186a8f30074098925328c147ee30d91bc901347ec03d47c98d0a01249ca826f0642108417688090f9151de342865b0e3e1ab2a39c52d28e5207e44386ac900300dc0a442e583321e72171c65b003a1a1402287af0f5a478c8b891fd04a621f49ca826f0642101417182e5103e2004160547586660932a39c83908ad51c63fe84850f6601daa37c663067201d4a36c7ef04a54de63329378a8d7186c8b55469828e03aa97dc03525f515ae30685450ad5519e01c8460a8cb12c4232546389621182a30c65b2839517e33c803f08cd5176213919c8bab15142ea545b8d06126400e94598cb62222364c6c90565515e00f8078a8ab05542a654538cb619fc38a941328394d6e00c804526b551462bd84b1233522264448076a89f19e401f8464a89b15d42b885f2a6d719fc9b5544b8cca115c12884e1056a4a3aa24c03d22e9208e27888511045511e27091fea88b198ca0e544389661192a20c66b28514d062879340a5bb1a2c96e543f8a7650f642687b0a8770adc0615435866a50d237cc6690d751bde37b86410df150e627094378cca115aa1ac66304a54936332924ca8671a2400c81332489135e26b86caa8630c8c1cd542f8d16012409682e7285b01dca15d25f04d950a62598462a84f1c7c24886aca84b213429d542383e6489aa10c04d22e64bca974c4e108de4ba422b51b188ae46c4356541f80ae04f40f9809ea83b008c15b8250a83700a4a0cc33304a54c960289324a82f175c2c4541583460572a09d1e311061ab2a08c66b0b19503e2f08634a81b015434892dca8174f243f654098e161aea9d6c6932759501e01882d2831b06340035405881a111c1f482d4a80700cc23054018c324c829ffc6190b094ff68f18252a7f718748de53f982f2104c303822ea7ef00ac32d86ad1106470c8f1845704a2138415a92c8a6f300ac9bc82529ff31a147fc53df87124f7c8e5450b8c3e1e52282c5050bb6142a9fac69100aa0b7c97853f38dba1caa9f8d1d709aa175c28b53b98d0612442378845245a213444093b8a7df0bdc9f6c69f05054fae0a8863f25454f7e139811f03853fee7fd935e90c3014c43046c58782111a162c2c50d8a4f7a9f4c4e10dc14f9e21384489043189c410886e8f7f013c98882e10f7d0abe191835c81ff0abc32840fd81fe001407e53e582ba00529f1c5e70be214629f0c64b0dc14f7e05382b2a7bb4d7c27493d2a7b74f2c9c953d9885611328d1c42b23454f5e30393baa7ab139c90e53d3907614ea99ad37d26694f463e29156a79f0f8411853cd8ce2119a9aec05126b93fe69a9871f1ff14dae237871326d54f2e44093c9a45a42d29e3c6030a014d7e012935ea78b065c23853c3a2e2) (q (ReplayFast.packedGroup 6 0x2d5c1ae83b51445218e8fe87f3107a4f545b147a1a7a6115a002c005168d154e025871b0caa12643418888800b001409882bb00d61e84abe801707c60fd416a85f10bbe141c2a9887709d6561468f8cfd007e3d1ca3087ed0fe61ecc28a814317320114431948a90ef17c42ef850702620aec03583e307ea0b5443b4d018956145468245538be2177c283800502620aec035957d07c60fd416a855310ef05244704553809604c427595851a3e00fc38d945b1e8d001609882bb0f4255f400b83e307ea0b542f882130bbe0fc443b824b0cbe50743f687f30f664ce428380050096520c03a848d0926337c694803d06ca2f1c19c898d144602dc0b08006800b17c42ef85072672197ca0e87f30f661fc43dc87ed0d2604c415d806b002e0f8c1fa82d51a02001403a8863028614542a987271a2d218e00b821311c222e42759585016e00f40038161178d0016002804510c5340632f941d0fe61ecc3f887b902620aeca41935b000a218e06184eb262d154e1f182bb07ea0b542a985f10bbe218c2848cdb09da290a2a9cd0f1a02128c66d803d0aa62f1299cc65f283a1fc43dc81310576005c99c80c3000a520c242866902620aec03583e307ea0b542f885df0a0e23840a18515275a34c42498d16a673197c00b84eb2b0a511c24284b32906012c67e53179732145467e48778f420aec1f183f505aa085c10c887723da177c2f885092b0a290a43bc2bb07c60fd416a93170be2177c2838f470e3a29043938c6a9023494403b47a187ea1e8416d957d002e0f8c16a881110ee4ce4a8d82b90cbe09443f8888d2af62cbc0198cecaaf7546c32f82b90d7e1c44368958d0066561299cc3e307ea0b5416d88770be2177c2298509267255ecac6cafb026a2c82abdc03118054ce632e801704260ae412887f1111a4ce45b88b2f09da00bcabd8994a673197422986bf0e22564243bc01726721c4443b8afb006600c45ad8b6d169a197418d82512533478c40648778e220aec18d880d0a3e478c43b92992a37546c01f80331615546e58c803118954ce62f885df16e22cbc15d80330a1233b4276808d11c120461fa83eb0f420bec16d957d002e20445b6951b0cbe09443f8880f23820c6c388871d1a4920461fa83eb0f420becabe83e305aa17c410b85df043247b42848811238304dc0988b62902300ec10c821723da0b6c00b821523824ce4388958d2b2e0aec18d880d1022147c3d9887700ea2f040e581cd03b22f9c65c959987124b02ac6c7110432085c8f680770f5e1ec48e1880f2b314ce65b88ced057613b412e8273050a288c51583a91999470610c821723da0014ac691c100f61ebc3d891c30f6e203cacd8b71267233b2acdc7112b330c6c15d8b5b0cba561422b51c1808e012c10c821723da08540e59599238207040df959b07122f140ec8cbcab37011c8e082852b3615ec0ec81df1791470638886bf168a47045f3559b8e221afc5ab8cb923830aec27691c0ab332f3c0ec82851999563600295972b1a33b424f8d24ab2f2d6c24f8b62ab1b1c4415d831b101a1edcac280c2aa37005c5b68b4d18be04c4388831b101a204428f87b70f6621dc625803d176e250403a800501864c5e2758f469283085c10a81cb03b207346238bdd111f0e240df47a1911e1e846014897a69201da3d0d58d160e4c5c4478c2d0d7e2db4388865f25321fc444686d109d6203c3f9813106360b7c603958502622db4abe801707c60fd416a85f10426179c01e8bc70a2e472c44b8997016e1e8424284b328a6347a3d0c213132e1ecc51e919b2a3625040b0806f0f41546e0e581af00ea011c5f748978d4a2f1c2ef85e70be217b444b83e307d60fc4395828d0cd61ae48be8cc106ba194419981d90eb6546c49c55958c1e553a98bd58d07c60fd416a957d111e30b45b68017169a2bec32f82510fda45c498b8b512b27012496e53178d7e1c445a6865f002e09443f8888d0da2478c44187ed0f9a4c5c5b4828d2b0a2d5c5a683e307e200f45a0835d066628a298bc67f0d5a12142528499095a2d6c5af8b67007a51448cd91cb16822d142ad8369008e073498b558d968e177c2f8957d006614241f183f505aa223c61687110d7e2db4ac6865f25321fc44469591ab0a1b42ac7c2e1024e0c6aac6c0330432085462584ed142a0b840468121170d55ee0488bcf112705a449e488f985a177c2f88219042e47b4284957d07c60fd416a8711007600c410c821723da005c12e88930576223c58c8bc1026255ec63982df0d16012418d87f704d955ee10c821723da0a141448cb919ce076433f8c5b11524d244044c5b8956337a447c2bb042613b432e8877142a2654511888f05be20f422b816d17762c0414484a51795224e38886bf0062086410b91ed002e2d6c57d889316a20a245b484a50cfe22a45b1888323864f52449c2df0d160124449826c96db316cabd8b6c98b70adc15d8c5a974f2e9c17082dd19112e9e2f885e70bbe17b45c482df174d562e63982dd17251e6e242879aab13497c03b5587883e10eaac2d58509d6139c5ad558596c613b466f558381360a72ac0c683248955fea0991fcaafb085c10c8014aaf70ae45a64239832608e2abcc0bf044555de139957587860a82ab9c6d30db21942ab8c41b06ee10ec40d882c8d8f1e2436385f2aadf17eca5a556d8366) (ReplayFast.packedGroup 6 0x4b743fd87fd101e1ecc18d8077056e127c62b91ed19cd05fe10b821300760d3c0fd817e8f7f2d446448c770f7e2e226afc019003e2d6a485c3e307d6111a474c8e911de2374183890a91df0c0c18588e291d3235c477831111d134a6344924498b71ebc8f1948f19f1192e32586ba963b486c0614aff803a00645a6491f8a2a2e82465c03b2a6d14260259243261d07b624281ed091a488468241ed890a4884673418d800a247c0f684851816085c10c8b9d0ce247b40c68afb16162c8415b802328c212443f88b1d0f72145457f850909c2117a0c6c3e307ea086410b81ed173a47b4167891f090a302c10a84ad095612648e08d1b16c638ac7a38cfd056e518428a93910fda1fcc0a18b990af61ecc46580a3008a2fbc0c6948a923f07b410b8219123e47b45cecb9d094a316a5cecb21093a2c6248fc1ed1816086410a891f15f62cbc5858b210e2a0adca3081350fe2203cac7831b15fe0b6c57bc1490241247e10b8219095a129425584992382337c68d8b631c5634947a38cfd0e2a0adca3087f10fe6203c3d9831b05be31eca28801517de00f44498bc68ad702fc46b44e39a764d3c67141ed9a52302c58381ed000a082c8e08b9d15ee2d9c5b1871f2a1e56842348b4d0cb60074ad387b10f66213444386ad0cfe1a045b88d5f0af24e44258851516b614fc29d81430bee138c2b5891e973b302c5838b9d23aa56d438f8c1ca3ab17c42ef8219042e2e748f68503000a19cc694934b0be2177c10c8217173a47b42818c0b160e470469481ed0d524fbc38f91d519c613342748ad4a3ab302c0f68b0723822e749f7871f0432085c00a803b0be2177c8f68503049634a400295ab178233b4ad7867f0d5a195c678867304ba09648ea559fab222f9a9f7c219042e47b468d8d2519be1c54ad54b9d98162c1c8e081ed2b3e4fbc60195ad173934a66058b0703da001438591c12b52006469495b52b024fbe35485f10bce177c2f6939928f2514c0248045008e342c63b8b9717d64fbcadcc389054556de66d945b189556d600c91c10d5217c410b85df043247b428184c92b6a560466d55b5803256d467e86830096225aadac217042608649af84e91ff620fc4e086830f6a005412e880900762a240b38bc49a532c1c0028c0b03da56a435485f1042e084c2ef82191a52346c5ce8c5323da00546718503099a00ec9af84e9179220fc4e081690f6a20225ced47928a6011469d8515173934a60028c0b03da2c1cad495ad1a52300aad8c0b5000d34a60028c0b160e07b4ad48d290e164704ad68217043247b400a803b2b5633b45e0867f2b5e1ab432b95b119e156ce32786e8ab63001410c821723da4d5c67a877319720d443a855af8032220c44391c30f66202444981cb2b2256baad5c0192b56220c44391c30f6656c49af88091126072cac88beeab574d3c9ee8d249a531c2c8e095ad042e086436087250d3a56ac3d787b32386221c635867323da56c43288cf926be4e4c2aa86811a521cdc69655b1842e08648f6801500762f1c9af8bc0ab5f085c10c8bdd17de47b49af8be6ab570064404935b00ee072c02395912b5556b6a30947928a61fcc02280470f6620240e5959117f256ae28a8b7eab5347043858b672a1e56845a6865b003a569c3d791e304a60cc43a5875116e9569ead180770396011cad355a1aa1e085c10c867323da00545ad801700762d04ad095a31126072cad3d591168956863d988870aaa4d3c9c98b7516e21a0434286c116f22d4439b9262aa1f085c10c8b5f2a1e1a0c02591ed16b6007c44bc8972725567e00c9580aa1f2d345af945b8096516a98ec0770096305a8f0c5f10bce145a6b1c05520211efe05181270f7d334628a8142966715e48f041ed981600141fa821707c608640f68b3315f62c6433891ed059e2c2ca298b2f0d822cec39286e2911f006410b8215101201dc0e581df03aa01246238bdd111e30fa599cc0b000a085c10c877d0eee1dc459991ed1abe4d5c5ba8cd118c651e4a298049008a35546458bab07164fba6afcb7918ce51e4a29804b008a35646898515175d2cce678935719e907b600287770ee207b45999357166d07b660580050efa07b43b887770f5e1ecc8e18887269e4c74a8787251ac64d5c6af550f803e196422b84e12b42567c9af8b74a63b35649ab8d5497fb012c23841ed803e114c2a8854f181e07b4098880900ee072c5fe80490426322c98e8bba97fb07b440481d50396085c10c828517fa010400a4bfd842608545fe41ed84262d045ba83530306072c0f68079008e2d125fed50f03060d4c5fe55a5842e084c01d8180ab4701ec404813716c5568600f854f08ae1384694959f8cde4d5c9a58d58ab3b1b04931559b9a264d5c6875597842e084c0c05591842e08542bd81c0ab1b196432d8c99007e310aac2c48508c955ee025944783be01e29e9c5f10bce1a4c34b8516a673192c37453178cce2db639186ba932b4be43fe884708e500160028c0a927b04d427488e0800b00146144893808e073403a486387c6084c1f8899502da218c51183c906b9218e44989948a13028c09380c2800b0f8c1fa82d52afa001458388630066304c2ef85f10066142415d84ed10ef023447081351839218e00b85f107c6177c1f88afb006600c4017850916b62db45a6886316d256140488297127a)))) (q (q (ReplayFast.packedGroup 6 0x1aea512c2b50be2085c2f385df043247b428189c1a662145a49dc2b7056a17c410b85df0432313c8f685032662342c96e828918ed24e6605818d016e24e40b2491f98160adc0c680b702ca247c49cc04b009231dc1448c4e923f302c00c91c100ed05962f882170426177c10c8b691652347c68280192382124c025891f12720adc62b91ed0a0613244e080b5002a00ec5e581650f5e01da0b2c1650f3924e65b48b291a3e34148e0891f092617c410b82130bbe086449c8c5723da140c26489c11476005401d8261179605b454449398096124c00c8346923f012c2498019042e08642748ce723da315c1a3d30d290502de0c680b71849058e24f91d4816f02dc00283f507c6199c0b186c10e460a2416786e5260a48aa0b1c0b7051a001433380b70d4a058c242891f068e058c59d8cf9093e34c2447c88f19c6127c68d488f894612a466f4163868e086410b80151816001444784b702c624e43948b7d19ae350c0ef95a318b633e4635803b0aa22f5a49cc5f10bbe0d1c28180b7000a0fd41f1893882c717c42ef83470a06001405b83f507c6058c49cc28911b70b3c373488f8be2177c1a38503181600144478afb16422cbc58c871709d2058c56a488f816e0a24605834707ea0f8c167888f25862d1c46d8939056e28fa49ccc4703be314a46dd5a30f5e478c609948f1805223e51f8b47056e47047a38c5f188e2f74625871703a613a4a1f95a2868f001410c8217016e005460585f107ea0f8c10985e707e247b4259803d059e14741a391c111b62894146835d1272222c1028a5912760adc7a38c53111e317c5db87b10e2e2504426892f017e14ea49cc3e307e20d748cd85e70bda162449c91cb035e296449d82b718a6311c3ba8c669277084c4c98a211276059c533cbc903be2efa52cc3e307e20d745a68b4116ae07641998952944b12cc14686a514260a0c49cc111122d236e6058005016e0f8c1fa8219042e47b41678347238212cc8cd855b002a00f400b88db16c62d042548b6723ee4b0c5bc8b45008e05340e688930f5a1f340ce828d06e62d5a46dc5e70be212cc28e919b0432085c00a803d23da005c1f183f111b63d1c5e382b714b2346c0ed8a25051a0d74660833311b224e408881af239529669618a2597de224c3d791e328ea0a3466048db8966466c10c8217002a00f48f683e307e212a446d91cb051a0d745098c531792331415b81d9066624e40d7820494270fac1f891f725860e6a46dc4b30432085c00a803d23da199c35281111426317c15b940911b5284e2598219042e005401e91ed0cce1a9438b88db056e31ac48fc7290d75236e471872907c60fac1f8828d04e60d7422488db11b223741d28cd6868f086410b8015007a47b42298afb16422cbca8d8717056e2c041f183f1051a2c541ae8333144a058e3948b3a816f302c1fa821707d6086448f80b715f62c8458781351426058c17d8b2f05be1a2c38b8a5923da2c2c01182b70636203440591e311220d1c1284a59961e2c8457d85f107d6177c1f885031632126c2748b2523ee4b0c59b83a116060dd452c4163923e058ca9b922a9427247c2f882170bbe08645098a6723da140c0b14a67800a247c50987230d82199c2f883f507c6177c1678e2b0a061b92509c0b7161e2c8457d891f18160fd410b83e307d6086417d8b2f05be1c5c53391ed09660b3c58582b71425299e5908afb0be2177c2818b1909d2299c35c8a6c816f302c8e0891f000a199c2f883f5042e0f8c2ef8219016e2d440248af727de140c6af80770f5a45c496e921b16e14fbe57b80b716a2012460591c1042e08648f6953715fe2dc49e1c07724be4b7257bc0b716a22d8c60591c1123e085c10c849f09522d6c5b391ed2a6e4bdc9618aff16e22d045a281cd261d02de60591c1123e085c10c8019016e4fbc8f68af718f630fc25482b718fe4bdc9618bbb17be011c0e6889328de1ebc64591e3049a2fe6198875095ef302c8e080b7123e4fbca9b801900922bdc69284a91a76543c8fb92c300ea35645fc87ad0d1e0dd49e15537923e38ac002550f9a764bdc9618bcf039a2fe257bc3f5043217c42f383eb042a1bb457b53ef8be20fd42f383eb0bbe086410a850302c62bde17d8af70a394d0e63d849f18e54c3e024934325b9058e002866707ea085c1f18219243502de60591c1123e001433385f107ea085c1f185df043202dc281816324371b0439186e50fd60b3a0b1c0190d2e085c10c8163002a00ec90d804900ee1eb43d89171109a4b746928ced179e13a42aa85511aaa34ec25b86f90e1614ea90dc1630432085c00a803b003231ec6448c7317761c5c274943f00f6224c0ed8bdf258631fa0b1c01902c631ec6398c3f23ab523c8db924c82c7006402480770f5e1eb48f1917125ba317ca478cec816f302c8e0891f0d2e00141fa821707c608648f684b3059e38ac05b804902c502de10c821723da199c05b816398f6322461f8717056e28f43948c92816f006403b87b1109a1eb48b887af23c6086410b91ed04264b7462f82b7049a264c00a803d179e1aec0b1870b0f3a02dc29d8d249c571c8c982491f831a302c10b821916d22ca468f8c83123e339c8f6829c923f38ac6a3804902620064274849f00ee1ebc3d691c322e2115c31e8875123d38ae02481310032085c10c871705be) (q (ReplayFast.packedGroup 6 0x2da45f98c83161e347c00c80a3095203dc69a87ad02fe224c5e54bab80c6019c034804317562da45f98ba119062c3c6234bab808601a4033806317ba17c42f38bab0a392f765cc8bef16c631ec658801901460b745ee4bab98521b04339869d0ca2018c033806900861c7c65a8b8916fe2cfc342801900ee1eb43d99171110e4b443568baf0cae1cdc5d54cb580d232c43d6917126a6301a658d35b168d2f861f5800500c60fd403482f900ce30a46368b8b194e2d4c5f08ca10d0a0064255942f26b632b43d787ad0f661b0434e91c322e2221c9af92d1193232d496b8cb10cae1ab438587088f7f1efc6364ce78c6a1e3266bc67108bd31ae0d7820298b704f40024c57801200b40024c4780324d6c0518bdd81ee1eb25ebc2dd03a60dbca45925f04d12f268b98250977f0fd41f182130432039c075803705a120e641c943696fb085c10c806900292d6e25993ac969b19940158b37a4a60942597c5f10426177c10c80eb01ca00e42804b2983a601ea0ccc03d030d03de3dd917104d203dc0cc8006964b12ac3429458962b0b744764b0b89263402581c6550d59225e5ce889719bd2bde0998b469513328469292dd18f529668b4843a9327200c417493d89224dc246cc5f10bce147246bd46111874a6418d48b9a69222a2456c4932865229616f933d25b921de24b88a483db00146058b47024e04c45c18057160d0636015866511ae523a05bc04d2589001605b8005132606345b185f10bbe140c60583f5042e0f8c10c828b050e0b3c0f680151e8e33041f1821307e200bc0468bc706ba21dc199898d017623620c6c5f10bbe02dc00289930a06302c1fa821707c6084c1f88219168e04d4147828b050e0b3c00a802f011a0254048835d118624f424e818d178222e4456816711b124f66738c57056e24f246bd1b708ad0d1ea30865b282507b65b182b71e8d06360f68b5a800b02dc60583f507c60fac10c8215031a0b3c0028b03068e0bec090812311ae2a245a348d791ae55f21a3c005181602dc60e818d068e296457b4b03800a0d1c0c68c1d016e302c5818a5915f6302a581caf715f7301c16f8c2c95ef17c42f385df0bda14545af93991a0a51843f9883d26be264c66d400587c60fd40c682cf183a02dc605800515f62bdc5d38b0316162c3ca3087f3107a264c9af958a961f2e8416e8c82961730fc16e8b86960717c42f393310e4648ac982851895ef30746058afb026a0fac1fa82f907c6063416780b7000a17c410b85df0432264c2818af7002a2c0c46b82b71896127462b48d7811a235a581c5f10bce2c0257bcc1d18162bec09a83f507c6063416780b70be2085c10985df0432140c57b801496034cc428e4afb87ea0f8c0c682cf183a02dc60580050be2085c2f385df04322d4459f851d002a00cc2818b5b15f64cc47fc8b6895f717c42ef850316b64cc424e8b68868f11a41f183f5031a0b3c60e80b7181600142f885df068e478452c89930a062bec248848719cd2bee09a82132afa2bde04a808d1187244446180bf11bd264e10b821913252a2615b8c0294b300141f183f5031a0b3c05b866727a64cc4391925b24550d1e23485f10bce2d445a68347245629645b484c110c6145a52cc49113834f2ca3b4347842e08641a38b5b132700cc00a43478d22121c9fa8b7126622da438f93da83db0adc625418d8432085c05b8031002905961fa83eb04320854090851505f5058e23491e0816f058c59080b719fa012c4e08c0b23822d8c0c681650be2179c28b81ed260631ec14483471e8d07b605b8c0b031a0594002848510c5058e0028c0b031a02dc0b286670be20fd410b83e30bce08640b184e1132647044e085170e464cc416791ed03da0a2452c84e919b629b69818c7294b32d7c9818b509383085c10c8aff23da357a4c9c16309c2302c0c680b702ca00142f883f5042e0f8c2f3821915f613a458c91ed059e27020b1c0051816063405b81650cce17c410b85df0432058c4c98b0b23da140c8f086c10e461b82512c3c90531264e05b85f10bce145c1f183f504960b3c6058005031a02dc0b2893b8cce1b0439186e290c7199c49d4163800a302c0c680b702ca199c0b184850926218c685893b8e464882431c5f10bce4aa20b1cc0b2382063405b816502c62d7c02582170432218c5a691ed1abe2d6c48fc0770f5e470c986845690c7012c002866718160fd41f1824b003a0b3c03b87af0f62470c426943716b624e45b8872314b24cc20b1cc0b031a02dc0b280050be20fd41f185df003224ec1258163059e218c2818cdb266250cc6764863923e302c49d83e307ea092c16791c1016e264cabe803d10c628945e24993842e086400a83e307ea092c1678c0b0032470405b8213007a116c4c98a25178a05a40b6807b0fde0932512c01900960d1a49dcc0b031a02dc0b280050be20fd41f185e70bbe17b449d82cf2732199ca198a6c9277006460591c1000a063405b8165042e08648f6893b19b60a241498c77197a012403b87af0f5a470c8b8845700fa1984acd493b8032302c8e0804b2486012c10c821723da006460591c1031a02dc0b280770f5e470c14490b508de4ea463949398e2e14ea48fc91f0f5a45c460582b7056a00140c680b702ca199c49c893b28662894536cc5f0e464cc49158a598d26085c10c801508b6) (ReplayFast.packedGroup 6 0x2e62105c75316fa03dc01a80370cb225040bf806b1852084c10587af2386478c5bc82e30a2a3d1c8fe82b528d1082e5be8035006e19644a0807704161454171cd25269e302a105c045173105fe3a980f7118a05fc01c8035006e082c1718c0b0e3e1f2428a883f0cb225049a7939318be2f3c34094891ab233349a785550aa2355459984e29283002410a8883110e478c3d9807700f6011c0e5894117665664ac88a6692832c944a0483f842a312c5e0865b19da19fc3568883110e478c3d9920f00f6224c65c81cb2b322f9a3e4c71f00720b8c01b8035185220fc6258bc11726196c02280770f5e1ecc8f1888704a61ab419c86810cfe33c467a87c919d920fe38f803905c600dc01a806b1852084c41f921d09c2051c07582b5168e1ebc3d991e3110e47f49a79393176e1a042aa8af8968f01dc0228b82907f085441f91c30f6a220c03b807b2726011402381cb0d022dfc5d7839525812c960b5825295f3317c6338c630f931b0439b866f24c50b8e6148213024604dc0968c9917161454656867f0e264e4c44191c323c62da45b180ea841705fc00487530416048c09b812d02ca2e2a105c0f702fe00d400488c50ea6082c03b807b0092011c0e58bbb17be56440ed8c7e841703dc0bf8037006a00e4462875301621ecc4438b4705c6012410542e38f66221c6148c6d18e62c3c5dd871f0d821a742aa939319161a043378c8f0e6e1942105c65b0f5e478c12991fd080a1ecc44387ad22e2082ca3b8b25272a2be438982a505c61f225a3cc4b188630fc32c871f0d0a1ab20bfc8c50ea603dc614821704322df45a384e109fa2f845d08bcb00ee1ebc3d691c322e22da490e8c7310fa0054031817e9797085c10c804300292e8607b88c5168e2f843a98b7d17962e825f0cc2904260864091813701ca2d8c8db8b68979730a427e84e10f5e1ecc8e1888716d24874a3b8c72968f1d4c5be88c501ee084c10c80ed24020ad40918b4723fa1fcc3d98ba180ee01246034b47a402048c6148219042603b416582b516fa310c61f871f00921a14452807718be1eb43d99171110e21f49c98b46918b1d4c07b806b1852005c00f801d00362df494588c4968f14540bf48c598962f0433982cb04ca0d3c150475381ee30a48f088c50ea6005c00f801d168e2d4e27e8c12968f084c10c80ed05964f3462547539852084c10c8753168e2e8409180e701ca2de415a82cb107e2d4c7a34ba1968e560467e4b7989c232c45854b478ea604dc5a387af26392d1e09b8c290be2084c2f385df0bda08648e191e3168e304c90e84e101da0ad416591fd2b024e625a3d28b18511d4e61486c1001200e401b8b790ea6138406a8b47238632c466d8b0b18962e5e09b8b878e3e516a5bcc03700120ad40698b4723c647f46014b47968e210c9aa8c16968f086410a804b0092011463b8b9705ee04823a9c037006a00e4109821501d6048c3a987af00ee01ec0258049008e072c66d8bc5189e31dc5f586592912566465e47539852478c3a98bc12b6e312c385865b04a61b9419c866f19e11d4e8f18c290cb256045e28c4f0aaa094c687833102d619bc03d87530dca1ecc39b870b110e344c3409392918b30a41098219193a012c3418b47118a01dc3d787b32386478c4438b6316d203b4ac686ad0e161b9a5b4c4e109fa328490e8c9896c730a415a82cb23fa310a462c213043223125a3c04b1852084c10c8123168e005c00f80e709fa32625a3c1231852084c10c8b4701ce039427084fd19420ad41658c99243a310c41f8b538f4647f25a3c1230d06084c01b8c43168e00e464c958d0d064ba25a3c0eb056a47f4917846e961713f466f417f842608645c9817f170d231600b801f003a3264621817f89fa0b2c07640f7800a03dc5d0806102fe2f2c4628b5118ee3224a198c7a918b00145d0806102fe03dc5e588c500be010c0f686851616357c00c801b16a62d7c5a28b7916e22d046b192f50cae2d5c9848b7496171a14002804303da01dc3d69171272a2c2c16f924519392c2e34281ed248a342a462c005008607b46538b691906351c00c93c282ff00145d0806101ee07b4585817f1a0a2da46418019260505fe07b8ba116160014021800903da05fc3fe87b300ee01ec00c801b0396565c5a0417f81ee2e845f08b0b18521b04002804303da05fc341924508de357c00c88450ce22d4c5b1884d0e3e4fa429d417f81ee2e845f08b0b02fe30a4002805f00c231dc5f592d11a261a6c5f98d1682ff001402f806100860b6c084817f1a0a31dc5a3939482ff001402181ed02fe2da464180190d2250b20bfc005008607b40358213196a2d1c9ca8c6d16a22f7ca3c871f003230fc462891300ee0a8426587ad0f6205fc4078bbb06360534ad84b47800a010c0f687fd0f662d1c03b4cb596c631ec00c958927292c2e5858d1f093233f25bccb69168a2d445bc849910d52f865f08b4780322d1a5f0c1ed000a03dc5d0806118521c9468b8cb517c24c0c6414cb58d0612640f692449963196422b4c478d2221d25f9c6c10e4a1c225e5cbcb09322f862498d1e979734142558cfc97572e1c9888c5e97434f8c07bc00500d601a407b829c961f320c644934f18e503de035800500d20a840318067008600240f68be1175603dc5d084ab173103de242806b185203dca6d8b9c81ef))) (q (ReplayFast.packedGroup 6 0x1b45be8c0b04260864021806700c6138c1728ba7033a0b2c14980ed09c21efc00f80770f5e1eb48e1917108ae0fac31e88b104da324a3dfcbe718e633b465c868b25e90fae00f84570c7a19841368c8a85cb1a5c333872308f21aea0cec4e305ca067466f8a89003e5622172c2130432317c676801d169a01dc15a87af01da470ca1c419d8426086438b819d056a03b427082e525ba50943fd42e5987e31cc00e8811286d06764528c3f169a31ca0b2c163181601b461480f70be2179c00281ed0f7e06740b2806305ca499c58041659816058c00281ed008630a407b8b5f003201dc3d6917127c6018463b92dd02ca342a172c06d1816058c00281ed0f7e06740218c2901ee199c03583f507d62df4033806328520be40a18d5f00ee1ebc14982e516a22d1459f8bd716ad0b961f883eb072e085441c8c7317be2e2427480a311a20b94481483990ea20e45f3883f16fd21d665c8b8f107f13a458a483987d60fc41d1836f17ae0e5c5c984e912051efe0218cfd16fa019c0318bdc833b48ac270800503da302c0368c2901ee01ac1fa83eb033a1efc5be806305f2050c4758e2b174d1efe002804303da058c60580f718522d7c431801900ee1ec442687be833b48ac2708005008607b40b18c0b01ee30a42598b5f003201dc3d8884d0f7e1a4c0ce8d168f7f24e4685416380da03dc10b821302c6006400d87bf1abe2bfc5a092f705262d9c5ab818706b61dec5ba47bf985203dc0368163003a007c33387bf2512312a3dfcc2900da058c00f821304320b2c5a980ec82c7058c3df8469181630a407b86670bce1b0439186e10dc6138427e82b50596036c41f92b310ea223c09b8c7b10722c2a447c04b169a29b243ac219042a0bdc030812089c704dc271483f80963d1c6258137123d1efe2348c2901ee00143df81658d821c8c34981648f7f012c0f680770f5a48b48b88c0b01ee20fc3df92450c7a1a245b8948305122eaa3dfc4690f7e2e9ca42483f809607b403b87ad22e200140308c2d25ba301a0b2c5f10bce0594384475388ae46dc128419d8be2179c5f98165823a1462036cc0b00da478407b81650d3201b461485f10bce1d4c17b851882cb05940368009000a00dc01c8017185203dc1fa821307d631cc61f8c77009612348f086930ea631ec17c8111026e01dc5a687af056a470ca1c80ea82cb01240368017185203dc0b291e10d261d4c16d819d0f92344c67e868f026e50b23e4c69125e10676614806d01ee05948f086930cce1b043288009000a00d401c80170e6e067409b8c1c833b4c0c66d8bc50aaa343a0b2c009000a00e40b2848d093e33f20b2ccdb0926337a036c009000a00e407b8c2907ea0fac34b806d04ce05948fb92c3096e4c5c17d819d183a127c609419d87e20fac13383a115f630d45ec837514ad05960248697006e00d401c8017001230a4333888f02ca06745db8bc7026e01dc5a687af0f5a0ad48e19171286e4b742709331179d067601c888f009200dc00b8c290f921ebc3d691c322e24b740ce8137107e154422b8c531a7613845a682b5266120fe01b8c290c7a19941368c5f05b61d4a3e4c077113a04dc68d47538d821c8c38442e38dc203843714165911e01246148bc11896337c67182e3026e2274987946f0f5a33b467891710d82194439b8cf50d1e21d428a8b9280db301c03680f70012001401b8035007230a40b287c9026e1d4a3e4cc2901ee00240028035006e01b4603816500721f2414688ab03b601ec3d791e3107e154465c483f8012001401c8037002e20fc2a88c4a907f30a441f9475286a0ad46788cf911631ca496d48ab99c6314c662887d8cca522241fc66528351f363e688b102d222f23e6c16d02d622aa3e4c009000a00d45da475399be2f1c0cec5511a35059634b80090be20f8c2f383f123ee4b0c25b9317051a14741ae8a132396044448b8137178e3d1c6968bef19820ccc1b98a7a80db03dc0048005006e00d401c816500da4d0c07b8009000a00dc01a8039002e127c4478bc71e8e4b0c146866517de330444987ef283501b624f8c7b178e01b4039849f090a45f42ad888f1e8e47dc96186651a5a2fbc0a6828d1982506c1b987ed0f9a06720b2c009000a00d401c8bc118e60b8c0b2813719bd0b8e0ed82e319c505960048005007200d45e080f7090a005c447917d0ab647dc9618cf517ce011c449814d0f5a1f340ce828d06e632e207bc06b185203dc0b2848526262e7461242e383960734acf420b806e00520b2c165184905fe33880392511059607b8c29042608640bf8165002e007c00e8b0b01da0b2c7a3416582fe1d4c07b820b02ca0b8c462416581ee1d4c0bf820b02ca0b8e5be803919bd05963a9817f04161f2410b821902ca47b47a38d25194231ec32d82e282cb32646398165009232645c9812b00ee32645d3883e8f93010c034887c841705fc3a9820b0f92010c43ec063194221f463d47c9841605fc3a987c9118b31ec0248ca10a2a21f65cc812b2b1221f23e4c20b0cb2114c0bf8753194205945d387c9008a20fc44bc12b00ed20fe3d687b322e2221c9ca8b0e8f932e2469282e3809240420b2c06b02ca3494091867f0e2a31ec0248896841705fc3a980f704161f240918b7d006e30a410982e31106470c8f18b7901d60ad48fe8f468f93145465084e38256) (q (ReplayFast.packedGroup 6 0x17c0df54898d320a0aa42c0392555520e9498009255551fe2738bc0a8eb10ac8b554738c3a4c82a37c6a10ec151a630e91768adf1d642a28595033615baa32c6a30ec11e7e3cf8078a8b310ac8ce54518fb210ea228c61108a1511e7db8fbf0a9e3e62a1fd49d03d150b62ff942ca8734a4c0049274a86f06949cb54338bfe100ca16c169044150a60b4953ea84f104413092c4a84b1a7c384541b8176087aa09c5e32813032c0574e6b870e4e5a729ce6b06e6394a9f7c4770a354fb6a7c8cf999f219429f4c4d526b54f6e3c6844ea7a7151422853cd8e061e329e1c323072d4f063e981e6a76f18749d4d1bd00be45aa9d1c41102fa037411553999eaa396c1738f7aa3f336448fc8e12a72b08541228240a6e301640df536b8d621942906d20d25260b529adc4752687186428b533d826e3982954c257082200bc01692a8a63b00b404f4b2f8c322cba98ac6950ec14c360058120a61315342f94345868a0fea980c8170fad48be30e91bd245e45aa536c02d059d098e1318a6ca5eb10ac8b152f385460a6c02d9286a5e3016c9f652e9805e0d8a96bd2672309192e333864b0dc1476615391d8a30310c48c04c538db6314a8ecc43123b14b1606e82cea30f165c8c352ad831646f2954d18d07de0d72945d33f0b0d4a2620d83ab087549c63c88f80a4cf1e4461e525b905210fa8ecc70323b1494e3ca8f94a49b18645c7524384ae0b4a917c19f070d48ae12b92218dba0b4a597cb2f0b0d0ba615282e89327264ca98521d88ea131a90dcd4311b1482e12e835ca3ef09741b151e182f60d728eac40311b1470602b805f0401466e0fa91bc8f2f1e5c7c0518f88ea146a7fdc61d0e063fea851c7c5061e40b6415843c9ff7047c9904b5f83522d7a7fcc4ed20fd3c460bc94e88deb069437a47e7a31e1f9a1c3c11b070d38ae212823c90cb04744324d63842e0c948c04d0f8232343a63fc0f5084a31fa6afc8030fb935669498009251d35563a683609a8f05d40be80149a871f6421e4d3ba2d210f2644c6b9191134d633b874c9a5b45a411e4d25aada46f268fc6c105a1346e25c85189a27181c9b94d0f82260052685c173002934168de918b03893406193874299fb1f544184cf989b61b2a67ac325002933c68c083270ca133b60ba8014965f17a428b45f18bbe17c4597850699c700e42664ccd845e33341184cdf81fe0fea66dc0372555333601a80e8998b08c41178035251d33063ec843e997b095c14e4cb9a416384c7b981291cb532d69069293231932b619383fa993b066c11b47658c9219143b242d785ae0d92645c4111915326613182d28de722443794437a2d210da649c0130389323e8f1824e856702ac1594c8b85a20cfe19f83fa991309cc04e82a099070aac26b4c7f8c2208f263dc41501c60b5263bc25715120d72639c3b7087531b60cd86110475319e12f82a285af0fbc16b4c638df61bfc3284c5f882608ba62dc2570545315e30c851c98a710441318c4f854e0b42625c4750b151bf637e87010ca1310e2999472987f00d4a3f4c2d804e51ba60bc48726d90df6245837c97af01245eb493d825e24f2581c6851605304e0249446980f125cabd4509892e1422601c5f72a092fce248936a97df1a0ca134beb893a3fea5f3c49d1ff11bae00586ea96af13545ab4afb8c1a2bea3a9c6630ea52d6e3358b5a91df0c244774301810a0c0211cc6110471224e00d889297c3101ca5a4bdf8822532a5eec02728e92f3e011924c92cb16bc4b24211809a4bca0a7c211029d2dfe2048b7e979718549904bc78c2a2d025e2c60326e52f06015943697771a6c5f94bb780aa52125d9c0672b212ebe02c948c97571054a4f4ba7807a51925d0c06728a12e7621592ce9733428c3b587730ee2428242bc21310ad2d7e30e8b5e918b19cc46248638cea218a5c9c4c127812e3e034919a971700fc9564b89885655725c1c5f90a5218a25bfc6012af12de6300843b0fb255e25bac5fb080e16c431391bf2add2dc68f29313059d2db613c805705392da613992a496cf1004187843696c717fcaa548d98c0223625afc431023e09225abd3a30a052d4e20a94d696a3035ca8b4b478c1a17ec3134b4583764eda5a0c6030c651146228823a967f0fa4599c3dd05a12c96308819304752c562cd862a961f0c4c8164b0b8c2e1e2c31b4b018c3a2bfe087916a95f7164c8c34af9885a3c42544c3ef07be095c1684a7b85f60bfc05294c094db1044a58835e94cf26dc05d8aba91a3234428e4a13807a536a4a0c607046124e6a278504923f1eac11e48d98176088a468d29300c6145a462c0370596099245ec4f309f217ca455c66f2b390df600f86830b5a01e43d6922d0b2a2ff21bdc37d07ae0dea44ed2a72379223e01a822724e24bea43ac0492729218e01e8466907f19aca21483980b205440f581c49023085c10c820a8f9315e43b147bf8cde4c023a9c33904a5179e02f81c889c7015c62d42e5810200520b1c66502c501b603682e500ba315cabe43eb813e07f414d42e580da315c2f885e7247255f20b2c0550f91058e015875280db01b458340f780561994128406d985203dc0b1848510c64784036821704320594031801482cb058c2428c2901ee1a5c3338b6d11b1058e0b28163182d067610b801482cb01b410c8217002a059407b8c29262a) (ReplayFast.packedGroup 6 0x19d41b148eb9f921b4c30f88eb09aa1e44205949322c60f9c21584290016587cb4d957b030259646aa82a10c9a0184141569b801646ec30392932d16018415048eb8c3e1e44205949322c65a5421488eb00c25a6614186b12a8923ae30f85c50b4a23aab4bccd70e5555eeabd92aaa5b319bc96c86e8ad2b55ec9475689922e148c48e4fc98c3e5a2218ecfb71eea366c7e48f5f026e012416f868b06395a1eb438460ad171ca49ce85008da7187c35c86d304ae5a2ab49c03d06c53cce3ac8f328da71ae439580f10c3e1b4c26484cb0b225a141e282a328be135427e851726b618742df85f7233a47e420c959511a55a460b481e4ad1b239c4798303121d1b4e35c872b0d9a01b430f84772d0a102c1e282a12d1a1b4cab9968f195a0bbc159568f884e10a48e5568d878a0a8c150840b28be133496a94932a3e472ab45c2a32d130f143c842d7807e0b5ab43c41302fa00e411551f9acb647e2984c325261156ce32495b2ad0b187c3c847a189ce19743d0530987e60c9c9845683a6b21612b40c18b2a9959fe20d9204acfb1a8c9ac889c92ff02ec4bf567b84ba0102b3cd5b501d959de06a8014a82b0c94a0a53398c8a4ce2b3ad5b1025604bc6cc56738bf617e44e4400b801600240904abb8a562aea48ac9152ce314ac56b4ff99ff2425a685c0351a151abe35c82a30542517c3578282acdf43ac88584991bd152ce20894b2a6474c8c28b566d805e0d92b35c17b008159a6201840113315996b328d652cd2386a9f2c1f703e24f92b34c1251b313596094812d1ac9599e3f0823aaccb398470581331ad556c672d95b11ee55536307954d0475598e05e80b913050cfe1a4833eacc305ec0b98386acbf19d43a642d7882200e401e82d6a36f46dca3f565d9f723e1c3bc8fbeacb7596c70d81311b31596e09a81371ac92a2654483c917bd596639486b508ca1412b2bc6b90e55496e8b3925aacab120c326854caca705cc0bd8864aca3017c03093c291d73dd470e8fb71f923d7c09a82df11d6148c476564f81762642b26c5f91405592e10481ff0af616eab24c2e105ba3d92abdd5b52af61cec33786690e55591e3268fef8c8a1d32512c2571449250606c89409c6b38d415e8feeac8b183c20f891eac871094aca554f8c1e107caa756418bd21482b1fcdb11b720764759563d86c21cdc6aa4db1a06e36c40ed8eaaa93b10044724d55a93a3552b1dc3af11fd324e0078c92ac73043caaf563796fe1f64a6b5635812e051ab19c42f160158c623e858e902b1d2c40a4aff8c3a10ac57f54f584e653d21bfc3fb06fe0be2b17c3af03cd1d3e33b874e95331d2c54c562d80f21fbc128562b877e0f14197530d80ae4c3404f45e7ac3e179ab14d61f29194b1612c92c4ac4f1c64833562581ba588e0bb822a82af0e440ab562183e246f2b0fc01300220482b0ec5150989055e0ab873f065d586e19094d588465352b0ac11d05f9089620385ff0449563630381772c291b260d086c89a4b186c692437783220dda11bd58d046d586603291dcac2f10ac9fd433b87fe0ceab0ac0df0459584e2738ad4ac23569c98e5437870e50dc00a560f8d42487ab06c16b2a7d1e6615284050f31582e20793d898f71b7463d5609a35e1b04aee560782b217cab02c25b05354dae35a936aac070b3c36086730dc1205620388152b791e063ac85950f010de61d38378ac031d042a4832eabff0e94add55fd86560e629c3c5d7270d57ee139842d235957e62a58742abef38547c381351ed955c61909570abeb3e04734812f1f8557ce6d381371f8555c61d29570abe31e1c19683faabdf004c00680e6abdb004c07355eb8f1a5322af4c2a7023e2be2a79c42729e5579e35c85b72bcb11d4265521b8806486aaf1c3b128a22f82af0c25901220a8a40ac16d1029577e01680e6abbb1914384519f8856467aaedc42b2bb3103422647a98f5210fa8a9c4970d22454aaebc6b90e6108760b3821cabab10a4a7955d38e6e1d82ae8c427077e1122ae7c6970ca14bee01a938125f5573639b95630ec15726ae48af886ef108c40b916706ee08dc13380f105f1572e17d83c32b930fbc5b455c78e06551aa63d4c70fb557161d9843a8d930ca45b442f185e21b22ae1c3bf089d570613e82f8ab7f19b416955bd880e17fc0b68220ab77106c21d4c6d884631b2adbc7c5044153560cd861106f2535411d4815902a0ceaadac037006a0d72574c75915d156c60968d90ab5f1ae415155ad80120602ad5c36100760d7aad4c02f0531569e007800901d1478612e91e08d5f1abc23b84c8ab4712145e049678b5a16a44b355a1a582489aacfd1db045d566e3c88f94ab33102c93755978e064c82ac8c61b08ea047c959558f88ea4a2e30c928aab1b1f4c3f2558b8cde1b8aac4c2730535560613b82fc8e0b1c143838650836f06dc0d88014995b1e1c656557b806a00dc1b155798bb6137466646c981561b22a9bc83b0a6d264e4c994d6aa631ae4397551b8f8a552aa87c737234e1d32a53c759294d54162a485f2a417104c0be920aa9af100421e54cb8fca531e3e981e4a983104c109860727f2215c3758ced99da317aa5ac74502be54faa58c51d0a36136ca63549f8b7e3c02a4ec35d0cee0d829e9c6110b2e4f4aa47c29b0546016c1414d5f805e0602160cd5f058147de0bd91f6a91b))))) (q (q (q (ReplayFast.packedGroup 6 0x5c5c16d971b18f231d432c8bef18f95c6e0b28cdd27261c7c67f5717ae325c5c65f8cbb0cb22fbc66157198d061a1463c57178f1222a4b8b869b0e121c2c9c98ceb177633eab8bc77319ee345432c8bef1a5d5c563c487870cf2194434d970aae2731c4b88c77319215c2eb85970f8efa1dc466a570bae16331c66a92d30ed6334ab85c7792e165c363b98d40ae174b4c3b98d5cae135c2465f8d0d269e1de43be8cdd1a224b4c6815709ae12333c3bc8d572e1633bc969877d1a795c2e32c8bef1a4d5c263418715269e1ab432b970927ea31d2b84d3f518e232343be92d319015c1e32c865719e554dea3f84e72a6d493e02a924e863303dc94c8318ae0b0ae41285703809a0b749274e2d857238b244ec38911395c0649286cf12355bfe207822aadfb1a4c34f829ca49f1a1492756fba40656eab7cc169298e50b2b7bc60325715bd620f860f240d5bce1d695baade3185c21591bcaddf064490483a7299558b615c962ca59b007c34192cd272548a61b492f89dcf48a403a4d7d9dce37fc0ee8d7c9dcf077c0ec8ee6addb015416f92dd0fef1fdc18c56eb81b21412b74c057013d4d3600c934cadcf007403b56e5809201da936c69124d95b8e344887aadc348b42394255805609526a1cd4322ad25de1ee83df11162e3c1cb45e18bc218ca48cc9771226148c48c49778a6214ac56a496992ee168c4b456df8a5e14d448855ad802256b2b6ec5b10c555b6e2fb860d2a7e4d943124d2588563492b6cc19108465532b6bc60504655b5618894d68f4f103436247218e421e9c4394439874a10e2b69c6b10e5557161ff95c4ad8b18342cc86269ad735ac28d456f8c2215baa0dc601283532261e18c8886fb012c1be493d809e24f2603c01d180d1bae10986ea946f100c51b4c9d88463272364c3c30d9147de1e491f68ea7009c3a9556f880e55baafcc32d2bf15a4e1fa806d0d9a0f8c16a568b803a3d1aa25c02b2895550630c9540a7d7017c9f54cf58826351c67a8364ac974b54b2554158806505218ed685078a0c72af8c2172be1592e26485c48da7043c0a3431d8c3e1e44369831d2c960444085968b0d625384a498282ad17316c18e42638cd2098a18ec31d0e4e0a84b25861f0f22524ca3e53238af65b12535c61926452456b5580ec8d5f107420d8a60863b5a14205831d0e521abc223968f05411abe18e87290da6592c085811101e22bfcb4986af09960524a499313122a541c26a85170c322594b2c8a6aacf3373c24e8df699db444486e849f1bf90c7639586b919da102c21a96930d5e1c2c223968f267a0c72676c72b24fe33b426a93732a0600e435c968aacd70d7ca24835c99db1b4c93f964b020a042c205966b088e0f9cada8ced2cf15aae0098180ad275aac39486af0c3e4b542e285bf09924d6c26a9692ad571cac357861f0d721712b4ec409044559ae0a486d28d5f1abc393861f2c960f24150947d28ba1e4251bc409146d592e0a386d284c30984b3546af8c3e1abc3c85415a8a2088a685c17328291abe36983c70292051c052810b0d5e342c10446af88161b4c0a483c7088e0f9c0a3810b014a524ca8a861f0d5e1354b6a82832d3a18642db85171a16592ab4ec5bb2d56135439584bd096e49fc28046af8da60f1c0a3810b2926545430f96d30d5e5a72b69c40b0da605241e3844707ce56d40a3810b014a5b4c07656d58c9a342c6aa56d3814a342ca7456d18c1e183450346d392521b4c365564381ea590ab67c60f11a95b3620f8b249137107c44d4e2b81ea38aab65c5e50bde1472b64c7270a355b1e30c8586ac831784b2056c580ce120ab61c00f00120392b33d6670c515b063528650ad2719c4a2f846725b25a4ab3ac60f0fae1f148b3886f047a04bc31455b18072118a99ec5b10b5e25aa6b5cc57090533e61f7832719f11b2ead89675267a35aa158c2b10d950b5e16b8460a7db194415593ecacb34fc46e796591bed5afe3228482ad7b10241105579aaf21462b5dc30514715ae6184830f14355ade26e8518ad6b0f9c1ee835ead6718acb58d203087d5abe009800d01d1302e2f98c1d181604dc58356ad89da386a7e4c15503011b4e7e486d30e4e5a14b54d49328fa0a82b52c4c908b219429f9d45f099129ae9f98a6b2c862802b51c5e50bde145a9f9c5fb138532d603981e696f3129486448eb88122de2369c8eb08221b4cb4296a325ea32d408e93f30dba1354005920d2d16018c93f56a3ad0a1b4cb528cb500be018cb518591165e25941e38206ad475a9465a806324fe1b4c004846100c2017c08e88eb2d0a1c2cb5496a32d571ca415056a38e165aa430f9405287245fc2e296a2ad5310d430f83c70b8a0c7265ac8eb2d0a32d41e2938aad4f351c1174cb5996a23aab52d2f52d095a8eb448de92192424c795902121d612349da5689ace25a22b4ac40304454fc69f890d7091a43e2b2cc48b1bb94fc624c84a521792456150872b26720a0a475c6d30c3e23ac1e489150f22102c8cf951f27f2458ca41800b2cb21cac15094db2d1e4fc2a0ac54928292646b4a89910612262ab4ac30f060a267a48ac61f0f22102c47583c90da65a54b4e91f90b4a232448e88e716fe1f14437862b0a462452b38c5312ce15a863529572ad3f06bc9e1569d878e45fc0bc964b24fd5a6e15c82b71c9155ee8f2845f20d2) (ReplayFast.packedGroup 6 0x4d4c96e8bfb9a4e33fc5eac51517352f4632b8d2a908311243c38cdd186211245e68841181a01245ea88870f6621d496e868504de0da43b58bfb003e5b943a5830917a12f56b8386850d5a1c7c695887506162f525fdc78719ee22546774bd58e962f4656983c515412c0e3c38cdc908330340248bcd0d0a112496e88411a4e1c7c09b8b0306a20d3c6ab8bd10cae006c5d4c6ad26925b92581c04925ba4d4c5d486790d0a09bc1b487890bde0fe42f285dd1802356cb078d0d19d24d3403d8b73118a35445818881245a49b40cb8bfb00be2f52674c7ad245a4c649364c0180924b743c3876b1a052f5602488c5014a35448f68b0302a2221c5e887b3003601da420cbcd26a6295c342804904de11243c3869b1a2a21049a68bd5180233a43b58d371a8223143a78b769a831e1c3a78d529a6f19e43c4835104ae354c5bb84fd0dd130065e6844900924db468a4bd580924d341b48bb11a5e2dec38f813700ee01ec00d81cb17aa0d3c4628fdd16062204916926d0ab6065c600805f23dd345652b869b0d3a1e1c68a876b19ba3442681c74f1aad33a638d8b0299bb0d443a74be58d3a341a5e6c4490526309a551c7111149112666e8c27182211c41f683f3179a1ac434a86b307322f941f283ed1132112455783ad15812a0ea968aa307522a0a5f2c66d19ca513c44c8be51a3133963c487872b9d337623886a90541336633c87870e9933263bc8b34998f12c4a274cbf8ed6591c6694c7991323362638c4ed08ad2fd6242944e97e31294a2b4bed85be29825f2ccfb091a2cf25e6c66d17031e243c3865091330f941f684470f1d11ee3c3931488e31e1c1f683f3050e0a44238847b11320e5c5c0946f17992ef65de8ce5093a34725e6cbcd07e60fb41cb85e50bd6161c3b14bcd890a4dfca2783f307da0e5c5e6848b19761e1c3bc87611fde33ca5e6c3f307da0e5c3c38cbf0ef21d847f78d10977b12842538ce0972b19e42c64b8188f60a44608877318712266238848505220a1c1f683f300b22e044458399113215ec8ac93912d9522661488471090a2e04445847b11322e0423884850522222cb87847a970311c423d8485289e251e4a38491093a33724a3ccff0916338244cd70d198d11ee14a8c2688e30a44143829507da0fcc5e6917108e233246428ca911322fd45c08d07128e4dfc25c8d4d073211ec9914b8188e20a545e68287279232124a3c471052a2f348b8829119920a1c6428ca911322fd43c3894717460b74026821104d201f433e836918f235324a3c295050e0a442388ca92e162f348b88cc9190a1e242f783f90bca177428a8d490d160b7c135894706e2583c6a6494799d234dc33b854f1a952266028886906de4b746838269128e3522238cbcd245a45c4148828707da0fcc9148471072e22643429353172a2e04028932525ba2e446678cc710c2145465f4b818f0e17942f58be517022fc45de8c0118e22fb42c380550ed24b7434d8bfa98e31e242f783f90bca1774350960f14ae19dc5f4854f17fd2ef65f8837125d631c25cad3530d0a2e545f28b81177a30041b892f918e309ac5f682df0a2a2fea5ded37f216a2fb25cac685264a4b4466a937f216a32fa44cc287181111c6238867d0d0a2ef2238c28705222f3491491710f0e22645ca935304de0da463884710d4231e62c1876888e348b48b892dd04de0da463c878708e21da434d90b51a1911c62ad857d08e21df46814c798f0e333c34d87690ab6160c2388cbe98e32f348b892dd052231c45c88ccf0a2a4f2465f4c71979a45c496e922d00fa2ec46ad8515216a34525cac899050e2f349168b9508de31e25cac287052231c45ca9710977b0a1c01887890f0e295c3288c750cee097c6468555177a07ac94a4b958f1217bc1fc85e50bba1a849bf960f14ae320433b971291330a541438291179a48a48b887890bde1e1c1fc85e50bba22646a086a126fe160c445960f14ae1da433b8369172a3204b89cc750a9e32325cad35304d60b7cb898b9f172a153c5d65713ac3a30ba6a0c2872e252266143829111323504b8880550ee63452b89cc1900aa30226a0ccbf00aa31c244cc28705225c4cb8c83ed07e60e648ac889922b23504b8b8cd49a8345641b8877d1a815c66b89828705222f34914917118124d4c5d8837117215c4e1438291179a48a48b897192e264d4c5d8877317215c661438bcd22e25c641358c08ae330a1c1488bcd24525c6464882df0a2a356ab8cc3f307da0a1c148839922b25c5e3b98771198d48a68b8922918dd456625c857b03e64562b8acc970ee632da914cc9726ba2f8c3b98cb70efa32949bf857d193e48a43b14bcd85220a545e68ca9192e1de465986770ee6471c65b57098e26327c34e8cae979b22041488287052a5c246134a578f121e1c33c8650928f0b7428a8ba288f732141b883f707da1a7417d8d4905be295c23d809d0972296c4a38d370ac607745fa883917995c2e6428cc90f120fdc2f7878707f217941f685dd07e619e425a960f0ca235341cc869d06e20bec6a482df14ad5c263c485ef07f217942ee97092e2a19e4b07970aae2b5c546388cbb0d0a4e4c38f8cc2ae2b1e242f7878707f217942ee97152c1e194434e97170ee633dab8bd34f0ee6356ab8ac6730cee5c54342877919195c5645487791aa55c26b8497152e32)) (q (ReplayFast.packedGroup 6 0x2943f555b5885a0a9c19191851ac60864b4995b5002a5944ae0573d87de0f841ae48d7856e235a7facff51e8d59de0649676a65b0344996573b9df2364c0e68e929023204400252bf801a4afab9cc76f2245393e72797391c8a139c71f573989d613b48644e4fa21a393c27490d8ae6f169c4a25735861e535ab99c4032de55ace29a83152d655cc63ab8afaae5f5ac4b6e53d1a7a221bab96c10d0862474ab95c3ff076210eab94c4012b0d5c9e30d8feeae4b1e3c95c57238bba179431b539981e24e62b88c4272e215c862d896faae3f10a48d65649881a547a9ccd64927315c7606b82ceae3706449145719881a53cab8bc7c510de5b72b89c40928595c461dc9430aa37546c437570f8b62189ab86c40f0d89417e15e82b720bd5c2e04c8148ae130d9c7a382b9194558b61fb962cae0f10bc8de570587824e2a9b6c40b26d952b6a5695d8adf7413cab756ef8572058ab6ac659005646c27f7c10d1fdd453e0588144a29713a42738e20a173107cb6a50b7a16e42e48a5876f215d42e63b58779217142de85b914f0ee64522b6fc3cb29a95b060588142ad5b58ac1fd569f883a10f2b33cf992d5a3eea390c7210c5558b61b382d0abbb02640a355cfa4760a2c9c554ab8f1a52aaa96c5a50c55549e1b383f707ca0b423f3c7e7047953562078446a2d35b348b49586a8df064c786546b8bf6100cb7a53c5882a4f1248cc9190a525b7aa2bd42d02d250fa3f0c59b0fc25b32a06d20308754fc62df8fcea7cf05acb7747e18fc218929e2c0d7233146262ff874b23114ed63a58ea28ab356f442e8558a6eb181c06c8232a6db0ee49f353498c0e549a997cf851b2612647c55319891a367298ac32107521d64a6a47d98fb20882975c3230772109c1cb52d196fe413e8df862a9a7f34fc82752cd8c26161a94fc28305393fb6215946a9c63414c7f682bd1c6148ee214923aa537175c117526dad6a458a91fc2b71c9d48f69f88497095a128c85f5239891212546e852358942377a914c60f0846599a8f7d6fb0c5547b69da8f929fdf10c48b54d618c2a17ca6aec3231aaf1044a744d4d877a5a7a6a5c4eb1f3d338e0168ce29a83197cb164d3fa0da15a478c4d378956196400f845724a234721c2c38526e934d610886410da13476022812d095601da686c0471a1934568b8922d278a09ba59bc04b003a2cda688c65b0d59343600e81d300f10636274818c9a071cac1698a3c804b19740124cdd99ba3f147db84911f5133ce6798efd0ac63eca679c5610abe3c2a674c65f2e09337666e8fb9092a3e9a66ec4a7091e3eaa66cc65b17dd335636095dd0dc1334e25e944e9993187c3c64b7b96f61dcc5ac4aa3809204dc5514cbf80922a8a64dc0db28bd31c6638845697531a1409b871f1751325e2f785e52471323659a8b398ed61ddc59c8b03164d31e616f887498e34944b724be99a562f563b587771a5e2c0c68e4bc38bde4a7a5c8c04f26a92d7639396a2804b00946384b3d8096006c0ec807887171e1c351838b0ec12c5e58b8493091a338258bcb23090e2c6a33bd23d1646126467f44718bca17bc290436788e20d9c142828914ae19dc6138c310ef23042238c4711831295e3c487872d811d3e09b853a88e31d3c238836705122cac1428b170f0e295c3bc874d1669295e1b3828908e21d3c5958285162e19dc664474f8e9e0d9c1448c268feb4cbc03c474f86ce1d3c52b86a30fea1de43b98cd91ab92c7e38f8713195d1fd61b3874f14ae1a8c1428cbf19a91d3e24c868300960d9c1428b3d0fea325c65d8cd30e9e097412b8b5d163e4e4a5aec01f1106221c8e187b3196201dc2708123026204ac5ac928f17211fd659e8367050a1fd41be8b5d1a7e2f0c0e98bff0ee635745e6c57d17992f0e24c804b259a1c2c44c8d6096bb1e1c69a474f8f0e1d3a3facb3d19e62d740e581d903a62f0c3fa8be896bb2cf46798c9b09321a0c025846f1092211c3da888700f22024454801b16ba33ac5e18bd186b6231259ec367050a2cf43bc8cba967b0d9c14284990d06012c94d8b3c979b1e1c5824b3d8d064e4c3bc8b1f8e1631e2582c6a30ebd2c0e3c38cdc90831dac646436786ce3022224c8c502910d9e59e888122e211c4224884116262f345818b350ed61ddc59c8b27163e0da41c6836716092c7e3c387c9112a2c7ca068b30967b11c4224884116262f3434287890bde0fe42f285dd167a2c6c33c8bd116062cd432b876b0d5a2ce4b07923d16452f4638f8b22967b11c4224884116262f343428bd1166a1ddc59387870ed62ce459e8bd509162c7c66ec6a10af21d7a5eac78727264d3c3858b310f1e0efc44a4bd196061122420cbcd10822f4424c804924692f46420917111021ff43d987f923862f3434284490f0e2f445ea8cdd14ae19e43c485ef07f217942ee8d030cae344469f960f0ee235725eacb0317a92f46420917111021ff43d98bcd0d0a11245818ce90cf2295c68180490caa195c5e88cb31a22354c255934d09624c4c5bb4d039a0612ac356871f2e11340e3c485ef07f217942ee8cff1a56583c91f4ce988922c0c420917111021ff43d987f923862f345ead70717aa12ac2528ce097ab1a143568bd519361c7c6704bd58d0a1ab4024801f196201dc2968ca319fe40440958bd51a4d21060248bcd108212ac24c8c019946) (q (ReplayFast.packedGroup 6 0x154c00b93b88cef22b433b8a3e915b34846a28b2b1a0e04dc32f88ab89262cda371c8750f1219c437187252d450e2e43a83670f120e2c33893130dc61c2c39288ab1e8e2c346288b4f115a3182455c2b716d62d9457e8b61026e516a1c5c36711b6237c09b838b18ba35145c38d088717237c09b83a100720d9c15c871d18b2314402593b8863f11ec0b28c3d06ce22ac18f838b18b20ae46a248df86ce2c3415c8b2c871730f40b2847b11560c7c615836705720a741b38a570cea31943b5838b18d1236eb848d22863f11a41b3831f11be3d1c591801d11b647f246fc31f115621d4584871f095604dc51e88df25fa1caa18fc94711560d9c62c8d211a8a2cac38e865f026e007412887f1101e213418f843528ce1384b42853c928f22ac43a85ef0bba141c1d089471a4235145958b6b0e3a13ac09b8a4111c23344395494791560e8443a8367128e2a8c57e8b270cea295c14e4aa38e3e12ac09b8aa2964f1c7c1d08367026a2a8c2558c8c87430d9c59383a118b92c9e15c82b716dd2a8e6818cd111bd251e23483671e8e2c8c5b2946111b71fb48b888db18fa295c33a8aa291b7012460048ab90ea0d9c3c487870ce21b8c37496a1053921d61b383f707ca0b3c989962c89db1c94b04447b82ca309c2768c3d06ce1e2423d8f4719c200ac33288751a4e19fc38a88ab11b64d3cb6a888309c2478c37482530cde1d2c69548db928e1e1c5ea92191a5522ae38a83671e8e338401583f707ca0ad416791fd0fe2478c4078883269e251c5de84a5164600b402e81fd0516027c63e812305be0c6a43acce106ce3d1c3c4872511562c8c2528b27056a1b9cb04958b09c20b6c6958bc1106e45c443a88da964f129439283671e8e00ac3c4816323fa13843f68cd50dc245c416d866f10ea2a8e69588db8ed62d72455caa306ce0fdc2f783e50bba236a23dc4ed187a0d9c1fb85ef07ca177460a88ab08f61c9455188db8a06236a551cad507ee0fb45518501005a0fcc2f5813d014a4f9404f4aa39546582256ac05d192d11ee6178b8d0cfe127438f8789031a5b5468884e11106478c07b82b50dd219bc23d93f72d9511ee32c802b08f522ae61e84ed182a127432c871f06ce1e241fb85ef07ca17744558503059e1ba4373866f0e4a2b5400f8b270cfe4d3c5f58883169e11ee23d8b76964f0d9c630818d16e52b565dc8b30915730f40b284ed182a127438f87890bde1e1c2f28ad5164e2ee459887251156509459a82f7167214625dcc367161a00ac32c87890cfe4d3cb6a888309c2478c07b8253056a1ba4337874b16692c9e2768c15164e2e361b38c04964f30f424e871f15ba1c7c09b801f093a19643c48725185e19fc9a796d51106221c27091e30f6603dc129807b00ee0ad40b580470dd219bc2f785e50a3a02943a58bd317fe2c6e01a916c95ab0d9c14e4aa3805a1e242f283ed0e12335434e92b301b6015c3b6c09f2c424a4a280c28b05f113b660a85dd0bde14040b283670eda13b433d8aa316362b547a38d2b16222f544a34ad596361c6c1b387890f0e139c24e8ad516221cac63286510d361dac6344b1b86ce0fdc1f282d10f121e1c62c8d210572139c38e8a3b1482121c3958be50ca12a8e3c48787154513b60b2876d0bba17bc280836707ee0f941688b1b09da1a043428b2716ba139c51d82b918d20e2c6204b5d9a5e0e2c63e4b27893a251c5de8b031a5d2c6e1b383f707ca0b440b28c5916363482276c65d0bba17bc280836707ee0f94168871b164e122c24e84a51e8e5c24591802b23fa1fb43f89171111a2d742768b6525922e6c108828b18f92d76b84931f05162fec1088c7c964f1c6c32e836716223d1c2738367236200a4a5f8bb896231c6c32e802b057255fa3b6c3671a4631746a2871f0056199424e876d16224e4c44191e317f2094a588c6810d0a3f741c58c868edb35141b387890f0e19ec6a9876d154719f4328476d86ce3174332802b2726220c23dd1e30e96094a0b2c28d02c90e8615d8b4e82cb30f43c483f707da05941d086970a2a1c9c17c870887430e841b383f707ca17941f685dd052e339c17d82d108f61db45988d3d1a4e3544ba484a90e3a2d7451e476d86ce2c443b68c5519022c9c5518d3896230d9c7a38c7d1a460ae416f871117191db61b387170eda2c445868b2d05be0ae45c6cb5d142d1db61b384a9026e1db46438c5d162f0b7c345804928565b9a3b6c7170bde1774672866b0d6a1404b098b1688f70a5c1b38ca518de328c6228caf16261a2c254801d285e2e34031917d08f6222c65b876d196619a4672447b86ce311400e8049194a17942f5858917c611ec0ea836924c201e21d0c3f707da2c0c17d8c0d07e60fb496183a1181231345f68c38989b4b0c5ed4bed985e0dd45f64b5d8d6a339258dc2b909ce291258bc36719c231d46758b1b189a33bc551c2b91545059661e8b5d052e30643c485ef0bca145c9d686930cd61c2458b82db02ca3022ba4c36718c20ae46a84ce78e52339a4cac69100aa2652b70d6e10fd95d1e16f8a16ae8b049c46b5743805e01640f5809eae8319143af573f8ea230c4b3ac74b151d462e0aa918b07ba08ba2b9c2150c0a4e342b991bca05b107c20185fb04461f14b3a902caca30ec48b455c182d2087a509c5071426475a903c3150a6a481a3f5c2d505a2) (ReplayFast.packedGroup 6 0x5052617c5b90c7130ae201841f0c1e51ac21e81291a59308e2958e1a9843396473282df1cb530662018d42982f101c46c4c158b6648525eac3bb17a93046087921697e7043c8d24be98b6618e215ecbe91c420af45f98e0e981b183c5bb4b0988062c22604c5a1163d0b9e17382e120152a8e2d386808f0710eca688782953b30245518a9d1e292a8e1ba8aa32011302681d8aa31e3d301624e91b0980307d45ce4bff8c06531258fc61103262c7a5fdcbfb17fe3b3c24f8ec297ff12342498ec497f735dc6ba84871af12fe620395e297e70ae47094bed852e1b2a5f4c2bd1e960adc7bc42bd857a0aec79f439787ba0e5a1bcc32106f12f961d2961a97c7024412c829897ab09cc8fa4bd3817a02ec4cd4bcdae0223925e4c2ff2b3a0be25ded2391b952ee668782fe9763003c00480e6975b186423a92b294b3296411d48518c0202eca0a45d39f263e243b88f8a89df18040b495c108aa1f743ed885110b613bc2e98556974b107418196369747107c1848d3b1c552e7e0c9859b2a992e760879396973710c40868240971b14c4b6e4b878a5617e4b7a4b2788622c9a5c2c30324612dee33491c696ef16943404b738852458a5b7c5c51f9d2dae2cd862696cb103c3028d8716aa08ba5b0c60d0d012d762a481b30b112d662cd8b4696ab5bc451d8b9c969f183c7154b4b81720b04aac4b43880602e4851969c8fcb54fc3f28b24967311d4b634b37854e032c08b9518966b16b41db96f8966707a467e843a96630444b1a4b2ba2ce4552593c617259e45b48de4b1f883e2c6ea65823a961b100c1db8b09a8a250b22acc5ff02da156257ec19327a51f9642d87e484df00740248bc904dd2b5616182c907f52a8e1b9836f20192a7678f83711e1d021e04980870029295e2488537248e4d5251fc01f093e31c251dc0a5163528868b5893d87ba08c246fc30f1982552a46dc2a7166646b2454c04d25b9225e02288969133073451f4799a6a6497ca4547898d821a74328412d9f82399c0968da4827304e472582228d0317dc31345e588b6037c28144718c0618da1fcc493290d0fde24f947e874304b4922438b8d2201546218c171a2105960b2879907160d9c354829a871724f454e8899187a05943cc88db14ae1aa41fc83ed00b60fdc0f9809707420e2c122847087ef2a7444c8c3d02ca1e6446d8a570d020e841b38c19180a30bc6108bdb0cb6014c5f943a187da179402d8899187a05943cc88db14ae17bc1fc8519074204f412243a186ce0fdc1f28c3d0f122264a12872505a21e1c9318a9d02ca1e6446d8a570bba4dcc1d08a3b154622a45a5468194ae0d9c3c483f70bde1e1c1f285e50bba2f343409263284a1c94168851916064dcc1d08a3b15462dec454c36711be3d1c67f8d2328c21a0c8f388a891bf0d9c1f283f309d213ac46f8ccb18ba0d7c6a9833514412a8e6558ca309d62d52340cbcd14ae5c5456a868115fa1c545518883171a478c58183e50bba514c5ac920f168600bc11880ee960700b4a0f4afd9ab61dcc6674ad58d025c54617871515462b5460c4aa386ce34445514ad5910248b49888b8487170e2c6064aa398921dcc6344a9d987a05943cc8a9d11b5226644c893d8f321aa40b283670545226661e816511b61e6444c870b14ae0d9c1f283ed07e6016c54e84470f2224f4995835d2e7d24f630f82db06ce048c6068c19180a308446b893d169604f45c24a9d94ae30642488c2094af2a8c5c783f30af21aa457e8a5715aa19c41b383e506be2a74b9f4afd94ae19bc5518ad58e562262551c3f3171e15e41f686a526460e6c8e5870311312a7654e8773197612746614a9d99ee127469746818d0219fc6ad4a3f803a011c03c4947825e03ea46fc6750cde33aa46dc79902ca308c3be8c10915b2a4c51386cf153921d60ef91528f331e6461348418cce1b823cccc3d02ca0fb41f284470f1e1e243c3936a87430d9c1d08c4516aa0af46554233813e00bc119476da45a11aa371d6e10ea519de1e2875088f71e1cb2f431f8f3220aa0b2cc0d08f60c7c01994db02c9154ea3091e728ed0e2e1b38c05185e309ca298b4a82cb0c7c145838b02ca11ec5c6887507ee0fb42a982db05f60be428a8a3f11b60ae46a28d09190e196c38f924e8aa7059423d831f171a1b8c1c5803310ea1e243b685532d9619dc34e865b0e121c2c51f82b9174a5c0c643476d87161b8c23d831f006621d42f785e50a32154e2a983a1147d1b8e56a831e87170c7c2f785e5244a059423d831f07160a2c371803306ce0fac2f785e50a3200cc2f785dd027a141c23046e399ba0e2e5c6887507ee0fb4145838b1a42351464282b90e3a19dc28a872b1a920becba346779a42351438e865f057232145d182dd009a04bc18d880d1016478c3dd930b04a10e2e145838b18fa129c6408b0325a62104648438b971a0a2c01988750f120fdc1f6838b05f25b2c34e87090e1619dc37182dd1736129c5cf8b0325a62ec43b58bac8dc71e243c386510cea1b8c5cd8bad094e2e7c581876b17611b8e9a987fb101e0c6c0978be88cef0ae4615438b87ee0fb428a872b05f6154c1c58b1f0e36348a2a9c5e507da04f43b6438b8bde177428383a11482285c16f8d511a4e13ac5b9431f88f621d40b28c3d06ce0c7c1c586e30cee3d1c8018c5918ba2c3462881370096)))) (q (q (ReplayFast.packedGroup 6 0x389415b828d1f2613dc5ee87ef29151b967e08f7f0dca0a3c7b48023052a3d42372cea51efe0ccc733812f1b4a006c24993031ed20a347c98b3d07421ebc31e91e3051a0a247c994191ea10e8624983a086670ccc7a886e519a63f32372c3331ea21ee43728fb28f7312cca2746e586663d443728da505123da475281db0036012424b92ee8dcb1304a2743339f823a941f58f691efe009c33586e51f9a12f41478da5026e0a347c984f70666117c23284e10072389415b824d0fe21fcc3dc87b31dcd1b9675283eb1ed21b947bf87f90ff6164403581370952076c459828d04111fe62c88ea50dca3dfc0138485098212cc6d28fb3026e076c02583f91a5235043d78fe31fba478c17b8723051a18b47c988af116a0c1c5ee46e59efe009c3728fcd0ff2121426084b31b4a05247d981db00963504455c17f1fb91fe63728fcd1efe1fe43fdc28f1b491fe6091802700d612a40ed814900f64c4c3d78fdd23c633a2372c1231efe12f41478da5029200e4989883f1fba3ecc32f82b9115513de0ef81d91f9a4bdc75243eb80463dfa136cfcd25a607c63bc8fe68047008c7d9826d1b4a13dc7d194111fae3f0438f86e51cce14547f182df03e2048c09e88d71c4907c627b8fa304da36940118fb30dca399c28a8fe31f8250447eb8033096a0174125826707d607c42538fcc8dcb09b46d280231f6613dc7d194111fae3f0438f84b505ba4d4cba2812f0ff63894407931306360ae47ee44f79f821b9473380231f6628fc3728e6704da36940118fb30d161c5c27b818d1c4a00b409e93f71fae12ec48044f78e2e13dc3728e6700463ecc1368da5186a30e4242849d09363f5c7e6869727424c8c2b88f0b2682014445282b505720adc7ee8e2509fe4b2227bc6e51cce1994015826d1b4a008c7d98c351872048c7e081351c4a00b43fc8ce901ee3f7415a8313251e138427f84f7169a3f8c3458cfd180a126c7eb8fcd289a4e825a6c6e51cce008c58bc5151f651fe63728e6700463ecc3f691710ff228fe28a8fe28ff33f043728e6704da36940118fb30d160b7c67e92dd04d6126c02883691f9a456478546e58dca04bc7e046e584da36943fc8e25005a013416e80231f6601747e08be71fae1a5c25d86e5147e03dc3f687f10f76203c4a3831b01421c2c38e8fdd0cce1be43c495f9002928fe0118fb304da369425d869705724c5c7ee46e580463ecc1368da5097601749d086190d2e3f0402680f11fc635ac990871709b6229415a82b91fba199c37287291fd51fe633282b7024e028c58e84e91f8109b61368fa319de1fe47eb826d1f4619940248fc1026e2c5c51f8b4d1fc6138427382b526623f723fcc26d1f46199400e84a519fd09b602480231f6609b47eb86850ff24b749a98fe31383145473347f9803a1fe48b891e31382518467484851c4a4c4c7ee426d803a01240118fb309662e9c6818e6705ba225c3d787ad23c645c4674826d1fba18f4989941d1c49340e0118fb30a2a3f0458b8fe2974f008c7d984b30cd61a5c0248d031cce14547e08fe3026e12a496e8fcd0ffa2e9c99187b31d4a224c7854d039a063f342548fc09a0704ac0118fb3096619ac34b801d174e4c8c7528f0b112607343d7930f23c63f8c9828ce90e463f72677c49f1f81008e0118cef1b4a124c7e04cef804633bc7d184871f8133be0118485273e33ba011cd0300463692681cfc1003a33de09b930299df3f5c32d8cef19ee369400e8cff97523f0267bccef0047008c7e04cef9fae12447e049c1803a196c3d687ed110201dc12883130d59008e01189c11fad20de9e58bee80474af473380231c4a00b49e4813d0fda20dca258fa309824c4c7ee82970cbe33a415c8f93004e093c752833528923f9a011d3f51fc606347d184c12816008c3498ce9288a3f747f387230df10d1e38f83469203240467b8059284633bc04f4cf79f660a5c8f68f0a9203099c02e809f052e3e4c67b8f0b073a0dbc4808cff1fc614547e0812f1ccd33fe7e08cfda7ea3ecc58b8da500ba1c5c3458123025e04d47338e25005a07c47d193f71fae12ec04f82971f2633dc78593250ff2470c8f1944a99ef4b0c677c1eb19cf3f34670c5511d4907c602e824b04ce504425a8fd7013e196c808829b03e201447854b17826e2c5a444c7150cfe04dc2558d2911121ab47d98047110e3c2c3d98a3b00f63a940e581db27be15ec7e648a9850e0b2c7bf8f69259222a47334cdd8ef23e4a668c77d1f25333e1e08762927b090c12085d71279332e10b94e52d25330eab791bf16b132ee1538af8996f100c9024cb387663162657c403105220ac8b387c522aa07441104caba0be38ca113c22725f5264e181899295ab0d9c56a45e58c0e1792652c3ff2ca1328e2ff95c0992f05b48c44c91842a4602646c4972471321e024934c96bb186c5ae4b9189222e4212ac66504a9320e36b8c8298bb0d9c62e4c85a75234121bfc42d06fd320630c94b0932710744c942d799ae0b5a63ec4132d4d31ee63193ec87e30fc49844c7587fe55c2638c3af294d098e3338262867f0d9c19f4c6f87924782634c6192b2d319620f973498c30a9c63d4c59a81a189a62ac32903424a92628c0db2441313620a971c989310b4a7a4b1d80462c741284c21a7323082622c665147d310e09e82ce98834e449594c3d8c02) (q (ReplayFast.packedGroup 6 0x9c6778fa28183009c7d1828f1b4a33bc0138fa3051e369400f828d1f263dfc1448f51029e1ebc8f18ce901ee50d47ee82b501823f9a0a7c14f1d4a009c7d1828f1b4a007c1468f931efe0a247a888971a1a399c7858a3b1f820634712414f804e3e8c1478da5051a3e4c1448f511f82053c24f887c866b123459e414f9f82369409b8f7e818322c47f54027818236940138fd7029e0a3c7b4414f804e3f5c0608da501870a5427b4027829e3d440608da50c823f0425f8fcd090a030c7d98683004e0cd4440922d10c22e447858e6714763dfc1a38e24866b053c7a88fc101863ecc66c8f7e829f19040608da5004e053c7f3886311960d6c8ae809d0305053e32080c11b4a12fc45940c381823694a0884b50c823f5a060c3f91fae0cd47a880c10f723eca060c02707f23f5c19a8f5105263e4c01e83a11e160a247b4804925ee3f340ef815f186630dc24b863d1cce28ec8b68e2501420064404879f10ea52443d787ad0aba1edc8b892f906da0dac0a7945f09c23f0409980c10186102415283da8c7b0cd47a883f91fae009c1448f6925ee3f3424b82931f26077c7bf8c47025652043fe43a1804e0fe47eb92f71f9a0cd47a882931f260e847d9887705123da21d0c02707f23f5c97b83351ea20a4c7e68f93096651243bd8fe6866b009c1fc8fd70cd600f419a94431f650cd601383f91fae4bdc7e68497009611a400e83351e1633cc0ea87f4866b0fac7b4802707f23f5c97b8fcd092e012c19a84e1003a01ac01e8151051a01947c98015180e02843d787ad0f621edc8f187bb109a3f0432b8e67025a0e8407d853b0c7a3dfc18382508caf28ec7bf8e251ad250ea19ac83f004e0fe47eb92f71f9a00f4a208fb310c63f9c19a828d1f250cd6331801d180e0cd4a3643f987f23da432b8fb30c8212140358fc10dca3d44368828500c201947c98e67025a3c2c5c8924116511b9632b8fb3172e3dfa1fcc6410dca13841fc87b1109a12147e08f7f0e3e1d3a372d45f09ed0fe61fc84f787d63d421fcc3f90c8212140138679069e3dfc6438e2528be30fc7e081cb290d0fe67bf8f930d5201ac1fc8e250542006432084850cae3ecc02594791ea21b4403080651cce3c2c0e984f687f31b9432b83f88dcb1aa403582a087f33ecc7c986e50da201941fc46e58d5201ac15146d19efe195c7d986830c8212141428f930da2389400c813124891b467d986d107f33c2c0e986830c8212140bf8fc11fba22e41fc46d1804e00f40a880150da23f340f788b528bd1b4603586410d52164426546578c8212c47e680270efa1ddc7c994bf1fcd190601394491fce1de43fc8f93004e51247f38657007a1b941f58f6905163dfc6d2801d20d2536c2708fdd19d21c6c15c87f123c6223444186d10c821ab245ac6eb01dd1b9641f828b0dc922ce3bb8fcc907f0fac7b447f9a89e3d42372c7f91b490cce322846283e31c647e040279efe009c7a8867903e248dc19981f1004e3d4414886e48f3342d47b446e58dca3f5a0f8c0271ea207c473383331d4a369400d8799107e3ecc5fa8da51ed201247eb8fc1026e01dc3d6917118f228fa41fcda50f323da41998fd71d4a006c24c8cf71f811e661998fd7107e1e647f1483f907e3f741998fd7004e3d440f88e671d4a0a147c98b1709321a0c45c8b3c907f009c7a883331fae20fc7f182851f2622ae3bc88a39fd622664518fe6907f0ccc7eb87999d4a006c0138f511f8212ac09b8d291f660a147c9877d198e3f32136c4ab026e01ec0ec82851f25009e0f88e6706663f5c75280270f3220fc7ee826d1106478ca30817f1c4909b67eb88ab1b4a3f5c3fc851504d920fe6d280231ed23f5c013824b0e3633a43f991e30f66220c3fc8d11113219fc7858fe32b7251f23fcc4ab1f811e667eb865b0f321fc48f1888d11061fe47ee871b057220fc455cfb3112733647e0483f9fba00cc28a84b51fc64c7c27084608ff3196c3388fc117de16347d94799a8c247f46748e25056a3f7427e92c883e30ccc7eb87991ea2196c0f887f91b4a12d47d98fc117224b7c5f747f983e212143cc8f5106663f5c022812b28f220fc4558e2484db3f8c33f87151a2107c63cc8f5100463da41998fd71d4a009c3fc8fdd0e3633a48f1888303e23694095883e83e30ccc7eb828b1f2609b47d9938503e109b63418d11092a09b241fc3331fae1e647a88ea5004e33a43f987b30e36008c7b488971126516c2568f0b1f662e847e647f98f323d440118f6906663f5c75280270ff20b847f1869f05b6196c33893131c4a049c0519461056e2c743f984e10f66118c004803305063694151889307123c2a3fcc7f91b4a04ac41f8fdd26263894ba288af8e3e3f0241fc71b0ff733a415c88c28ff3008c7b480330ff638943fc8fb3270a3f9c1458cdc8ff7196c09380a32e8a0adc58e871b09c22aac7ee47f9a6263f7467487ed245a1fe23ccc3331fae3a943cc801b1b4a0a1c3fd47998f32369414387991b4a0ccc7eb87fb9ed24d4c3fe8847172a3ecc3fccb911f811e6633c803f06663f5c752812b09ee07647c982851ed24d4c3fe87b32b0a5b9227bc7991ed2513c27b8fb309620a14372ccd11f9913dea27848529161eb4916804526a90cce75283331cce3dfc3728fb309ee3da401187b91ea113dea088da5003620fc3dc80391ea2) (ReplayFast.packedGroup 6 0x4fea44cc47f013d225e01c9174912755b49d2489182ca17ca446c41522b6032c11780dd164d22263a58fca91071d8c000487d88c2117c00496be90ef00cc02e809e90eb05c4a1b486982d62cca431c315243521862d994dc90ab0eac584483f8c0a10548ad8a3b045d15663a58558906f0f4463848098ec60d4222ec4752d8e2cbc94585470a921c9cb0e8c6308ba0e1a3fec5d916711fe642e942c8feb1e2caec47b98c0a18d23dbc09902811ed60bf8fa484df0dd413747b184b61ad4151420b854e0f7c19482d1041646623cfd1bf182d1e6612b92f286f32f8498083788efb11a49094779885a4e223bbc3ad075e0ea44a8474f9f063e2c2458f848def018c8be46e5a65a4f3c0574335ad3632aa0f8c1f106691b460b8932c898300cc260939c830300d4af681808cb3185c0db91bc8caf187426a8607070e19041f683e5237a45b411746418426462c2f9463d86c60a54104455d882a08c22a8c61526d114ee74984ff89fe05ac0b6892e89ff269c0b4895284d30b74026826889ef19bc361865087f31c3c38c907087d708ac11683dd0bae46f21edc4b926f90e860e881dd1e290df630f927086db1ae4ac1436b8c0a530a1a8c75900010d1e2098940866b452c70b426d81b2181c30e810f144108a606c8d1283e3599c8a58d4a829f0edc5b3412d8b724852061c25b189d03060eb81d31b3501e613a9614808b0a84018829a804f0e4c1c783fa804b1dbc0004023890e2f3a000c0271f4601e47eb8001093a3f02000cf7f000236940138fa3003e011444387b3112e399c44191c300463da401280791fae19647e084c9026e4d7c28a807700f638947f1804711123c2c7c98a3b0259028694d91bc808b01e47eb88af029e3f740508fcd00f23f5c0138fa3269e3f8c0008da5003e196435686831f663f0409b804500ee1ebc3d891c3109a4d7c712853f0c3e592c4558f9303f63a942aa8fe70182030c7a84045808a27020a7c0791fae009c7d1934f1fc600046d286590e361ab43418fb31f82139c69b89c0814301e40138001004a16442664023804e3e8c0008da5003e01e47eb865919fd00067e080011fba3dfc0a78f6900463d4401880791fae1a140138fa30e3e2fac0508be71c4a3ecc733813d014a2314165805d25924aac27f8c7c800301e47eb814f1ed21a147bf80271f46196438d86ad2e06220c4408e6723864f247d98fc127aa00048088a3e829f3dfc0138fa31f8207c47ee84e72dde053a0f8c0791fae00940f886831f6612e47e6867f1fc601e47eb8777114507c67bf80791fae22bc0f88025004e3e8c03c8fd70cb21ab48d8888109c248b47e084e717d63f74712822909723ecc5c88e6727ee4b241658f508453009c7d180791fae07c432c86ad1f822fac71291b11106470c8f184e1004a3f343bb85511fce3a9419a8f51013a03dc15a802d26f2026cb5741f1804e3e8c015814f850e3d42096c1d91d4900960128fea81830d444624025804a36940138fa300f23f5c00f814f238632c47e084e91c4a4f547ee81f101823ecc2708659025a3f8c33f86ad1102221c8b887b31a3a399c03180a504523d444628037059603b47bf8d4718f23a941368f688453478c0138fa300f23f5c32c82530e96030c7f3412d804e3e8c0128da5003e053c8e180791fae3f049ea8fdd03e203047d985150e4a04b40a3891283e301e47eb8fc10e3e3dfa060cf7f00f23f5c0138fa3004a369432c837d1f9a0304341804b1102221c91687b317fa2fc42ad9336829f3dfc44187af004e3e8c0128da5003e01e47eb8659269e225c7f18e670a2a3ecc060cbef1f8100960128f6901823ecc7bf80791fae1a0c0138fa3050e3d445888fdd05163e4c3bc8fe70186220c44940c3a386478c5e080f709c20ad496c40c181823dfc0128f69171e01e47eb80271f4630d461c828705163d447c980c31c4a3f0438f814f1fc614542868e67289a04bc0f888550a76139c3bc8feb11323f720f8c0271f4600ac03c8fd70cb2478c90782531d4a0cc40fc82290305053e03c8fd70e3e009c7d1867f269e4fdc4408e6711220b8437b40c3804e3e8c0c68fc081833f340128f6905163e4c03c877d1fad00967bf80251f663f04050c0791fae009c7d18659106d00967bf80a1004a399a050c0271f4601e47eb8be71f8100961f58f51004a3f747bf80791fae1a140138fa30cb214547f190110e2a4d3c0008881236245c427088a91c4a2fac7e0402587d63d4401880791fae1a140138fa30cb2028435688831102470c8b880251c4a0a447bf8f9326a64d747338f0b027a28eca118ce6814301e40f88fd680f301e46d280c101863da203cc0791f260d1c1498f5080f303047b48049004e3e8c00f814f01421ff43d98847182601e47e681d31e164b0c1b54335804e3e8c22b855109ce13a47528fdd17a23892050c0c11ed2009c7d1801f06da399c0508f0b17ae3dfa050c0c11ed201240138fa3003e0db403583351f6604b403b87ad0f763f0473383471ea24b0c0338fcd19c203047b4803b02a200540508f7f05ba251a1b6c3351f6603047b485151fc6564c7bf4335868e3d440608f690092009c7d1801f10d22edc97c8f0b05b60da41b688490f6a0cd403c80771d4a072c091803b02a20e841c39628874301ac096436d81821e621b5d0b51f650d1e060883e829f))) (q (ReplayFast.packedGroup 6 0x478c12a4007800e24a2827cbad01e2553a816c331056a095c7a9824f01ee196c7d284bd1fb131de0169278972b104463b4a5d8d421a5426542d788be19d416b400794ba001c2fd8b95141d405620d89f8a023172c5bb4f7f8c3e1e5a52eca5d23b23dfa806c4530a093dfe0038f7f2ace100c357843d20130c2453b4f7f800e20ac3e285fb2d2a02c452e8f7f24564022805d56d2a414026003882b0f8a47545734a5da39a001c20195670d5e402443c8833087a10ec18a8309075a2972804caf50a6a54b2801c61f2005268e18489a2a00717147db4b4f93122d3c4d24007800e27527f5c3092d3d3f9e2d28c589fc750b44ac4fd78bf62e527e6ca872b7a26fa7e0caa12b7a27527d9d44f05a53e8e33686ba9f271ad43954f7f8c3e3da63c8875115421d2c7f44f51861248127a5c03724e939962d28e649e23413cade4f0faace3c2e1e687771f293b9e2958ae69d8714ac3d54ea588062752735cfa71f72122c24c8f99006636626e5d45f08ce1b6c9c182d32872372a733c4750c321174ab681152d6d39960c18e9b1f6e14c427f4e6180662aaa286c50d2899396e48c8fc29cb3396472d848b2631396e7d584a51b2d39667cb8f9d09323652725c2172a0938ce019803d0401142e2858fc29c4b28049148aae9a5f0f343bb92528e9f4cbc019874e819f34bc06780149b974ec428c4da58996131c33584669aeb0aac16a4d69883e571447d4d63876e58ea6adc2d505a600ec9394d5380be476a48fc60f123d3546995847f00ae256e99f858e929f03cc115432d865a54823bbc95b0eee253a0dec1bd036a00526a5c5b70d72352604e95e49a87095c8af4a798e161c9c3928fbb1f6e39843658f731f7219542e2828b090a5c0c7ae494f876e0ecc4a7495b8eee256c1da8a789a831d2c5424d3d874a241a66cc82b0b96216466c46df8bb2505a003c00712511b5e36f86d70ca134be69780149a771714ab58587112a59021a2c367068934e62958ae49a6f0eac1d88a809a5f49cc9cd4abb8a622aea670c5db015d12061538ce084f7120413d86a69a5b151c3a14d21a682163a670c4152589258e065814c8abb0a9c8c68963284e15724b1c3c904ae0214a9a47cb87fe57fa0b7c879106657120a6c1ad1a4103ce0658ce0800f084c30f896324ce34b400380f30bee1694aa780f512fa5b6455c918514ed03ce2fb8d2e80871c0cafd400792c634b48ae821b0c3e072c61b85f71a6e0cc48bf81791a16545c3c885d90bae032c7538015008606b4786814d1a7216442db954f2d0e03cc7d2802902de001c3e54d39835a161c02e82009a6f258c6968d2f883e183c2d2862710f220ccae28aa09a5b4574562852b1a23187c687c7911f851576065801481bb10542ec85490aba08bc06e818492c7283c6888d0f12c6559c8ae861f079a34b41db959a9a5b25c44af89590a5616941d283ff23dd258e687915d158a14acab38d2d12c62a9c1d78331079a3e1a696cd11150d34ae15382ce9a530fa49d492729a1f343c5074d27835a5332691c47f0b1534860d180149a3b068c0b882029a270b3c1698667292d344645c93a31cd60e1c0dc956d24e62f02687cc371a1b55741f3955f03520454a1b88752a411e8e20a8f108c871e8c3214d078a2a1caa682c4272bb1340e21494d49a0300440048184824f391482d81271cf933fea429502871700ac332838a902b0ecc5b188150f8a0f5ca9e4cfd876e3306660943299ef1d2c3c24cf387ae2052677c0110905339e2d293f09907320c328493f887e0edc49f4ce181ba005266ec82716ed33663a5816b18051cf639e81590a99334e2d285bf20dd0cee3a5816b067533463c594a091570c841d48814814310c41538415186e02844558d0f0dea504c8b540a1833e05c40504cc7880e088a444c5a5111132c63e295bc995719249c74c8780b2072263cc5b929d5311e3c58f80988310348cf4c3f881e547a61cc45b0a0930de20a9624986b032c2ec94370dea0572066c61d2b1a181c32b9397019a28823f1c7e32ab11eae30787ab169d30ce0bc8202985705dc06e96fe982703945eb49938d9e264a603c4592a05301620d8ab297fb1e1c80a4bf5883e281a446c60511192fc66208bca97df105432c4bdda70207021c0c429081a0a9c1c0938a97af2f14a6d91de83e307c4b3344ef8176149c2d584ee97a3519c83492c6979f1d447df4bb98826196259ec30f16792e9e20e8a6e82330a9c20a8431042a314c65694270dfa0bfc5dc811902262e9c6b14bc189ba50225d3c5dd18f92ba65748000974332b43af4b97a76e53025cad02d1856049c09a9644972358f4b884b678b625b6232cc6051b0e08bc01a842f0cb20294967420ba9f2082a5a6c427077e535259ec3b72e5d033606686f496530edc62c4b27a65a588a58ed2032de52c5e20192889623025c1024a3f8cea117a4e0c3b92b31269e201819b0c2229624a9c5471a01251e303821309aa18645d685e50be6041408585490029230e215861b11863fb249ec0910d92021400a492f836e0902489c61b2ada0922480d55118ad037e06680df0029235e01c927a9197029410091c1005a005232bc1150cad230e51d91bc917315240d98175275d06860d081ab265922d649e863f820e18fa459c30f2cfd22be215922e915710c468782409153041caad48a3885e) (q (ReplayFast.packedGroup 6 0xdfe1958007081a033cae8947d053a396c39882cb23f10aae1558d1e8657033cafa427d8bee27a2105c3cb0541055e13e820b10220fea067c007019e59240ab4319854e10347a54157800e033c21482a7081a187c9c591cd06320e048da952701c20e0c1fd8157065221941bf415788520e04a9382a70706322c20683fb02ae462423a832a87070e048da80e1054e10a410b93cd14f5055e1fd8c8b02ad0e0636e878c8633033c8e680070c3e07b418c878d0e062d3c08b928286571864195811d23ba163c39f889514da5c7a18cc007019e07b430f816507020c620f6c06d03da1b345df4381a7160a9c206838307020dfc1c2956b0a2a5c7a18cc0cf000e4e2c206843512321c0cb8f96710e160a9c16d82b5050a313c5b88f731e8e0c647cc4919800e033c8e684290c3e246460e9163081a059421482a707f6055e2e28156969f11d430c8429054e1034381927f26b64a0cb8f91810bd204741fd820b23ba29b439f8d2086571864941923b0e0e586498d858e84170cac13f820a94db4774a32858e82af18648ad91890e7e055c3b0847d0b0d253619f82ce9203074c79548998cce56fa3ccc5d725c91b1e1f7815d24e5182623a93e30d8e486a1f6c649234d06b638a8fbc81bb39cc81a812b1b89033e0678007081a0374223842b07d2186423a8cc90d7206b4b0f91e70fd61c9495841ad800e1034223842708562eb4365809d0b4a1d72067c007081a0374223842b07d20f9c30c80cf199206b402b920d25261b6c3928729231a4ac423e8c7b0a8e1d443a1857910fd06b6003840d01ba111c21580cf19921c2c30c8435056a47e4949806100c6372c69c93692ce1033e0d68619000e103406e8447084e0fa41f38cc90d96033c12b8bdf22be0d7433787250f32354448040cf800e103406e844707d21b2c4a78cc9035a0f9c44c808507da033ca0087512a421c9c0fc887e87db1b2c44c8085000e103406e844707d2253c0d68619084e0fb41f3861f0c124caca90801517821374a8c894d0a3118263658899010a001c20680dd088e0fa44a78cc9035a0374003840d088e109c8d8915907da187c30c8cb9251611f463d85470c1234740794899800e103406e844707d21b2c4a78cc9035a109c30f91e10b8a017430c88990a8e34ea4a7c25914d906b630c8007081a0374223842708560fa40c58cc9035a002cb0f805f2c52302c94986dd0e4a1ca48c692b123f215ec2c1894f169e47c409a9038835b001c20680dd088e0f9c91c86cb03d653a400380dd1992103422384272472483c0a684dd07d254640d681a3019e2f041f6861f24312d3eb389673169e16bc7125219a8ce1d4490c5239888e109c21595a10d95478604f8259005a0b4c39491e125e6472cab552318a8e1d82912c25724435cf48c64799aba61d9c3588798982f2b9c60b8aa09dcf0fbc155839b0eb619425a7c62b10da21bc8b387c5169d25362ba857123962f8c304475d8bee3b9c4a646c78c32480c28d933f0b1e1d74363521b8c32146c99f92e30b1d486662b92190e4a1c9c12d867aa433186462b86090a8e318a907d5e117c6472cb64520388ea4df2900c4c7099600e435b8466a3fb471c1b14fa38c32146c28c924b09b65422732c2a11f460a626e5c2a1053219b49d64b4f969e088c2038aa09a733dcc7d38f5d2dda3ef2371c0550dc5302e93987ea94f30a74b7e828281bb001c1e5861f01ba171466486b90886103453c8dcb1a52302c04482911a71302e2e284750c321ae48fc964b252605fc03095270e560a7428886fb0dfe517cb5284fb0a8e302a6e5c5c5012a47e401c964a94f3001c1e5861f01ba171423a8cc90b222eb428d8ee714f134e69499257059d349629a8d3898ef0a4463b82d281bb001c66480dd08861864003840d078a0f2c73286b91a4a11d426584c5011202546e586dd241a2eb28f6d2c1176247b2733c25b053934a630c91bd03660e1a692c40d0c363fb48de81b31a523fb48fc80a51a4a00e490e46098c12039c90093509a5302541488d292ada029416740dd800e0f141e580dd199247f435c83c5077e0f2c23a8b3909960254733929523de4df49dd51fda2ba59c48fe49e98b4a25364a687ab141d25364f4894ca3fb16947db51efac522ce24a4c5b112913d2e8da8f4b05a147b6af681be9afb11f4349934294bf35f46e48a5f2149479e03080570541478612c829a838f071c6b78d9303ba366a6d8d63f1b62077c0ee8d70a38319149f04d839b72075c6c15121a51a446488b871522414466388871b2231054e10b815292d3526416946c38d86315a4a4c61f12920c344b451b1a3964a1c2c54ec197624c7252fc1db1d8127a6315886d22ce27a4307920914bd25262d18948a34b536c8eb519f9d6640dc0e78f18a31715ec9be4d759dae37a40e68f2a8d8f1b1c3844d23a526017c6914673ac3e002c0c242d585aa19cc16746d7a5c21c2436b8d74a2b7462430c92bb22b605941fd51898bd658041fd51818bde4d6c0b25175802a03cc057489996722264b63494f835a07ac4a7515bac0216142c4847f23b9456635a9604a2a716dc59c514b91562a9a85ac4ad09423732851c1b3065d001e0038ad2a0bf131401984ca991f1c2c19882b504ae1ae418d8f531fb2203432d8c8e8f6b417c7d24255856a3d4c16782550f6941c620188baa0bf) (ReplayFast.packedGroup 6 0xb6c15a82a704ae1044647831b1a863d4c5b887b5101934965ba817c98af21b4437887922ce1f144198c8b22aa34e44cd83b718ad322e64589be99932dfca198a3898af2dfcb9489be96eb0444ae34b6780d6051a539c42914331e348e448bb943205f421488bb1992472250cc17d085222eca6a81110e06051c14582fc899f183c267494d90da21bc8b387c52412409245dc8bb141d252e506898b0a525c5a45dc9d502fa22ec2fc85b1223124d65b38a7e91772704439c60f16ea2a8240fc5f90c4e4cf40888703231d1f1e436886f22ce1f149048be115011f06058894c8f5710a415395328e431b3c4e842c183220ebc58d40bf96fe02fc1604673811a0a72267c5a727cd05f6573817d099e1736295892882fb19cc0be84cf0a462bfc2fc85cd141e25f42d88b4d223119ce267852915e9173656f897d13aa283c2d8860f22322dd45508e5b26d9133e33985cd0f561f0405e894b14e60c4c3678a730bf216c4b6e87c710de1c84078884f0dda13c42678c568f83173480188f08f5717348018007143117362fc817d200619cc49487ab103e0c1405e88bb126a186ca3a80f102761f043e1884f10e618a42e684f10d9e25ea49ac5b1126922ee05e83050bf21eac3e380f11fda283a40fc007149d19ce53b85a51f6e05f430c870b2006001c2ad861f0b2219cc21588bb081e51d466285c525aa46f42ed84850afa3f0c9ad8fa700021c9c392868d08d63ee47dd88470caa207a45dc62b10de1f1400385f91176293caa589d48ce734940be840f0c32400c003861f0b8a4b547e19579198a356493f96ff0e4a19cc0f884bf063934962c8862b10de1f1480180070bf234943d5898a92ff02f44bf4d25a00622ee00388ba85c33dcc1708d24a00705f4801915915fe283a8acca770bf2109448f80f10136051a830d061126d326636d8c98a0074cf4801511992fa39feb6c8ab89ce326d4b6c89329a4b03c46928f729cdb1f144ea8b7f2e4228a2173ce7f05ce39c416f8e6c9a4b0b7469250b79ee63ef416f8f5ca0c32624b7d89f2a04b26d45bf8a30a02b4a849d6497b8b4e25ea4c5c9e516fe262245dc8c911ce1694968456b8ad602ec05e898a8ad715ac45d4fe397a6232405f88e69f270c141868a4c9e972984b6c89ea9cff418481282dd1cfd05f60be8ae69a23073c9e8475d80961d72657d27322e90cee1db833a967b14d459e49a78846269a593c00d164d21d60bb8874942317ec657405380a63442477ca11024623ba605d2e118153cae38e911886ab1b6c7c9434586aa0d12619c3c718653c3e20894ee8f470f243d14b618b262d8232dc65b04a539ce1c796189c4b107c80a412d8c0a04b268ac00715dd12d625a937a90ef12d443b4bd5885a2f520f6c12303d925369c582a708525a4c206894c94b3107c52c45738c2615ca688c6911a292ea62cd96da969710245a5495b882256d23f0c6110fc11d6e2558ba88c13100c594417d9a22148c56f860902fa25f456984750bf2187c2d883b70f222b7450796d92b2a553471280f10316100455c918f12b6293c37f875b29f2575a72dc09b06392b7620e841f13d5182668885290a462b745698d110a5205f44f3897d0bf216c43048a0c93cf107420f89e682fb25f4688852b15a624a430f879102fa043c5a286af161a2752479c41d11e5389620f860f1fcd372e2008b289aa3100c4e44b298b622ca269dc5fb080631624adc61912b51826aa69595031603c43044d398806455c0e795869a4b051c7de92f11eb9347e181899a99c302fc46e4c8b96fe28e263bc3af2d212e16200928894c72f847f14a35883a0c0ca6b417d82fa3c3a510c401170922d6a72918c82fb186c45c817d01a2031431f956d048505f630d88b902fa22d4ab6863f09bd05f6209817d045528465108a6306262842510c30d060a28d250bd6bb14c9137e8b583e919c22882158c4df056123be18a88ef061e285a616d1cb05061bfc28d4c0ba5421e225f6ca3704452f06148867a976f1b2c98e8cb882af0a9c0ab4b4f8c3225268e589492d8d29ee34b858494db2e6489949e9808e07346164949a3965a0a003c007125109f63ad95fc84df47945b882d0819f1a3c1374007800e033ca64827c92334b9c5db486b9bea3cc40e68ee08fef1c6c89242abac8e42da13ec00704fa033ca50427d8fee001c20680cf2ba209f4155848527d211d4a3e95db2c5221ac36e95d690d74b8444a80011ed63c344358fb48557001c13e80cf081a0aac36e8731089e0a4ca5647f7800e033ca50800704fa033c3fb86dd0e622fb422747f784fa2eb4155c0cf0c3e3e044a48b6e84fb001c06794a1000e033c206844d0856109c15a8435089e3e041558fe50fee39a413e8f812a624c34af9427d9a4a09f23fbc2e10256369c14b828b1fb23dac38a867f0fee08423aec68908e64b9cac9458ba462162a1c1c14d22a50dfe93982ce8557033c00394a105550cae337836485570cac0678007081a5744155837f012a0e0c37f86b90e6253e42a3891923de16443ae4919885634a21c1c44f19aa015c206920d2c1631da1bfc32b0556001c20680cf27b24c32155c007019e113c1958007081a033cae8947d0a2a0dfc1c1869305260aac35c870887071324a2f829c86ff001c20680cf06fe0a4c1c1872329590e0e1bf869325421aea1c0c69108e5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x166c313886f10b2077419183bb04ae0d74a5a8bde83bb262c2fc860d0b36189c43691672d9a286449481dd021a283a50cc98b0bf218342cd862710da459cb6688791066286447e88f32e55286650c972b083a29da50cd63313e5262e49088551316182454b89c181ae0eec12b918d2e7a0aa46a3808104f253824c5cba717ea04340ee4855ac665b42304d72b0a5320c44138aa281fb090c0be80fd0a562bbc58a886f0f8a47544ea40fd93aa090c0be80fd15de17e4306859b0c4e21bc3e28435199103f62fc80fd0a5218342cd862710da21e48b3881710665b343048855119226244d289b5054e10c408683ab0836065c17c95bb04ce543242ac62710de1f14a1946098c1a166c313886d102e107430483d1080631c44da4609883a2ca2294c9cd180a215455940fd8a5203f42fc860d0b36189c43691672d9a182419184350c3e283c53b926719211826191841d13aa189c43787c50822100c8ab8c5902be0e8ca7440fd9242273407e8a070c1229cc5374609883a2c32294c6090bf22bbc306859b0c4e21bc3e2898b143221b48b396cd16ce5cb4595852913812d9e4c48be113e52cae30485f90c1a166c313886f0f8a262c43691672d9a4184539c10d1975286647e956f119127063818a9f2ade274a4c5ca532ade2692304c5f9083a262c306859b0c4e21e4419972b0c1226ba4c5ca9717f227324a6c3ef07c20d82312c3230776482c0db8b688487090c30f879102fa2bbc2cd861f27e1090e121817d0c4a2bbc0be8b4d10731d8c1a8c35115711eae5778809120d189649486251fc614ac4ea9717194518962fc89291a2a166c295860d0c4a21bc3e2886d102e05f43d588390ec625344da8759075e0f1484e494d91b20f3c1e88c71157120e64948d150bf2166c295860d0c4a21bc3e287ab081a0ee4191825706ba057ca0d89d48f57305c4ea42438f56090c5698aff02fa187c53985f91072253429489c10b363d2c4c58a0e9383281cb8d8ab2929b2adc5768a0d0b365b6241cc61f10711ef63ce87bc9073109c50c47c1a232283a121c2430f82166c57f89bf16b221c43e99633154e065c63b47c1848605f459542438f5605f41218ad32da220e43e087c7901227e23e0c5f90b36189c43787c5173e262c738894d0f8e0f3c7a587c1044520e6b68859b10722834294949320c120e62fc859b0c4e21bc3e2898b13aa17e45f08aa1138229da121d6d10bf22bb456489cd140e2e0c436886f22ce1f149048be11566524c54b4241848620e409f422d885e45ac12085d7115206c4996909f027e00bc11645bd8b7a3f3a4c7c76306a22a9a3d5c17d0f56263c5698b67021a3fbc5cd85d7277646e40a8932d00b2051a5b3c42929aa0e8c2fc96d115de166c313886d10e2459c3e98a0f032608e40f380f116cd263e0be861f131e16c43c893f0931f05f457f898f15dd2dc63ac89f8931f17e44c78a0e9297065c0c989f88107042c04147ab93aa252c2fc817d0f560854218810d16e255942d8862710de1f145f08c8b150e0a9c8e98c53082232b437e4b7195fe1eae4a585f902fa5b443d585b10c4e21bc3e289fd15922e7c1e7942c8f572dc45ac886f0f8a2dfc3d58a4e96e305f4b6885f90f5616c4313886f0f8a2dfc5234b2b95fe2b224a5c94b14232bfc569494b9296283a4c7ca77131710945cf494b82fa17e453b8425173e2bba49ac41f140922fe20083ff144503f620185fb0c1e107c07e862718b23444aa648bbaa3618aa0bec0fb15cd02fe3678311017d03ee0be91cd01f50f664cd8c8f146102fe200963707b202fa40fc09b02911eee30f95ea8107020c0a345cd861e10045c340fb81f625f20a7c7012b0103ee07d85cd141e03ec00385f9029e1eec295881e909f10b4934481f8c1e243c473841f1b951eee30f8d0f029f053c43691670c1e48245a68ab88f6b22fc05e898e829f03ec0a785cd8b9a5b3c295952c8b9b17e42d28626829f03ec003886f0f8a262c43c883310de1f14436916701f6001c2e6841f22aa34e4464814f1335173607d85cd10de1f140038c8a8b9b03ec2e680fb0c1e21bc003894d292639b2278c2a71899054e0a9818481f703ec507418f8206042400a40fb8bf2183cb87818f01f613c4307886d22ce482455b887910661ed485c8a310bf221e4419817d054e035c20f972b231a24d23dac4f10c1e21b48b3920911762a9a278cd2502fa03ec278860f083e21b48b3823d01e207742fc831689e322ec569415786ce055a0c7c18f0c1e03ec0be84f1103e21b48b39209157113c620f860f0bf2207c4369167047a03c40ee8317965209562008a4e83bb10b41098415054e035c9e28bfd05aa2f220c7c8bb02fa17e42d296d916ea2a9a07ec40301fa2844ac387d703ae2caa07ed157080628440ee958681f703ec3da894b01f622ec62b8d2481f722ec3da817d16e203ec30f87951a5e16947e785c502460b6c81687ed0f7603f40888e6881f70a9c30f812305b61e546978d2510da21bc8b3884f08220cc47c082b50bf2095c8c682d101621b3412a87ed0fe21eec407831b062e14a48aa964509e2063c26880fa9a4b183c2fc970e96e305f41538c488f6b349445d8d590f6a34945b8817c9ab327e44c489fd191f106c58647b59a4a22ec0be81230c3e1e443da8f0a96e3183c4a6881e8f6b1e447c083310e16) (ReplayFast.packedGroup 6 0x50c28245e381b61b7449c8c50809b013453b41018ec60004530875914dd01361be804d0202178a18ec0970639178eb1c83d98ec60cee00082eb95de05863ac8ab8823329243ac8a30820355841de81a71152040205ac5f7165101363db80b502c210d430f879102320d1c02689d4816b02d43db80db245502d621a861f0f2202d40be80fd0c7e24cc2df85a5021e58cc2f181471d06334c97882dd205d02d61a3966905d6275420e85fb016a0c0c524833b12890bae1758d1f086a187c3c8861f021e343a175c0b506060f6205ac41d0246043c05a82ea8c7f25bc5d28942820f041c31f967718711ede07e897c82c3036c208810f0c3a4c84959869d0dae036c36e85051932050e2c68142814758e4087861d173a067c0d292b32cee4c843db9390809b1874087841d024608d426a851d0dda0084175830b149900862fd841d06060a9451a8c19105220ac40281610f8a4abcb4a80a300420132175cc1902d2251205ac5fb083a08d418182a5174a28d460c8829105620143e29695004202d40b0804d0dda51cc07e8970809b0bac02682ec82c305844be437d86fa29da692c59915dd344601692aa86fb24a4184843506f9343e5d685c5267a41ba4b2c61f12ca16f21ecd56707b225125a5c2a51695341e4ea8a4f2ab224a267bd6690bee481265bc5fb196d092612481e299cf03640a24cab99561532664d4e317572eac0a04b9f8c0e2e7a63bcc9318ed3276030851a992f003400481c89927324c85a89029927126c25384a91ba132467e38d9f03b63a7a647ce9b1d0e07546b74c8b9bd659bc24a8dda98ef59e46f44c71807a118a3dec15124c903e60008e9b0ee23a72026c04d0f7a03e262bc6970a35314e2af856903c9313610181ff182f02642dd428187d20ef40d78d0b1a9a3b9c140927298131ae468384c8980b31ec63196d297f3025c0ff439787be0e5a5face4b2ced2f8e2d68cf69793025c8bc492f885e24ba5dec14913ea59da5cfc94726e92e6e30c8e4a95d3043c30e932118164aca55ac76315d22ad2509c3b71811251e06c84d5128e284a489c4dd12250aa618082a902e515be5cf808b173506262b7818919390406080809702e607fa5d5c10b00292e9e900814897430444aee4b9f96022e741f4819f034a1bd4a7294e297372e74087819f034a539409f4b858b76081a5b5cb9b021a067c0d294e516d52dd613986c919760f0c084810317c600525b5c097027d05ce0b9817b00292d9e12b83c924412cae15494e2962b15142ca855890bb325c42e94a4956711d493f8c1494e75394a038148945716cc2624a19a5c215324fac10b2a8527ae37b851c93531e2caed49a7877e4c1a0bac41318be05d49968230863f10741d28321063e28824c5c3a5134d25a6300969492a32024577492d8b66487248ac7171fa5240e865910b094637aa47bd659247a2ef2474c92d02da2542195d18d248625a41f7832a919f1e3c7ef47e18fc22f8242ad6af2b4e070241bc16902d626a2228c4230eb2114207ec0fd15cd1a6e34d87d6902f240c05c8a2a8fc3059c1da94c68dcb00d448a42498316065c124842f15711a6e42f91868c4b065c0c989f48bc7043c5ce93870a36324c62f80671a8d0f5e3068b6a87a323bc47443b987764f0a1d5c3bb29bd0cee3068b2884871074b95424187720aba0eec1970326233a08cc17d0c3e339a089c3b511ed03f60be824303ba14ac5778b1510da21e440b8833023203f41db843f061e28c420d88372b7503f612181dd02fa2bbc29585f90fc203f4120833b141e104c21682130c4a2f5408982ad2ad21a6c5d0433b84860edc12181dd02fa2bbc2958b1510f220cc08c92b710de204c21f843b061e0f5c19d8a288233090c0ee817d15de14ac2cd85f90fc203f41d583d10bc61b941db81190f835acc57a46e595de166c30f81c313f2065ca4f45e38a562c5443c88330b3617e43f08d372d66178c55087cb23b22ada2f1ce252e5627ca1e8caef0a562c5443c883310da205c2fc83b70d5e166c306843f18b20c241e88c7114c10eae12181dd02fa10d4577852b0b3617e43f080fd0426187c12092d72bd227cc1d895fb2d661c0c506424184860edc121817d03ba2bbc2958b1510f220cc804843e845b2b74b9541dd81fa090c2fc817d03ba08b4577860d0b36189c436887922ce20ccb668241239a27945c289f8848318342cd862710f220cc35784f107560902278ca31146a2982120c60d0b36095462c422d8bf208b4278824115de241c306859b0756189c62c886d07a2205c6384241882a035c577859b0f824e8c5d5822b0bae05d431f8240845b13c469b822c89e3106420d86af1c4a241c153810d01ae0be42788287027d08b62fc8aef0c1a166c62c83ff1541077607e82430bf205f40ee822d1316178c306859b0c4e21b442f832307762f545b48757031653f22f1c921149221544f5810d1fde22a45cd85d70bc606c43728c7c93d710042fc8bf51651262e0ee85f9131618342cd862710f220cc53b8a35149d262e2fc892114922e9c42a8dca845b05f412180fd03ba17e44c5860d0b36189c436886f10f2459c40988332d9a08b450c88fc845b27ac539810d045929ce4f98a19ae560f5c19d49ebac66279451a89ea931707744908a49131658cc5fa498b90aa10042fc8b2883bb17e420a898b0c1a)) (q (ReplayFast.packedGroup 6 0x5e430f8d250f2255347e7818b0b7602740ff45a796e62084577860f0b4a189c436916710be31b422883c90b4e2a9a410c5f70b4a293c42d84010c1e189c95a830f08a220842008b1d1209216e5b98ad286b316941ac41a1877a06821acca4f06b22b4c2fb841f0802183caa7954d256a3164078818b0622188242cc32316d118861d68621156d20862168820902f293c40b85a50bee2164307862710f220cc436916708a254544de84012a9e4554078818b0c425bcc4d948598bee169442c860f0c4e102443691672a9e4554078818b163a188455c485988a25454569484f8c32146423a8ac0904b555c4ea482184e6353240bd1cd141d169e1918bd50b4e2da2402c79121491b664bf966313bd15a60cd8a5886b3545422842d986b20b6226cc0bb102d1146081897c862f000477f85691f4d040e07e83170662049415381030dba350a081c31708220cc409282a708a2187c3c694c90206136468a800724ce1b6461d884e89b30cc4092831701fa0a9c06d918c862f25f408184d90bee183c20f831689b3136456945a783165cc226cc103292617dc2d38e7e8207114450740c9855a040c26c80c9015d200e07794de8db3070ca3786d88fb756dc4374797acb223dc91e8c8d24691d2688a8f310ac243da3a3c49321f11d0630e92b28df300c4b3646ef84ba4ba236cc55b0ec649f400046b39d4e07646d3435f850e0d7a310c3bb2b91172635986b70ca116fe12e95a92e79162e2c5858688a30cc48e68124863b066c7994125863a524c09280fb0ab600840e189370ab6187c2df85a51e02066c4af43d798da066c8b3886d296e5b142e4862108a1049607d8a7700420494507431d92fa03ec53b8021024a0c7407e85f707ae21bc43c87c510661b648ae9433130d1b6618e8a3513c50c7609289fa84630edc7c44125884a2c948b3886d16c103ee57780b3846202cc27080fb024a0c7453b85f90042283c76189288daf1ae42654347aaaa2dfa092c2310166138409280fa816702cc1a38ae71a16172a31fc147028a01fcb3b434794ee0d1c3774125878e187c9ed40b38dde116c0be8231024a541c53b84250b4a05f42fb959501e22eb436c897d0c1e17dc313886f0f8a02cc4ea412594ee102c2d2817d0c32541c307863f01e2500495985f708fa189c43789d512fa049406d86d68c7f10942fb959488b729dc1a3c9290c1e38ac8b3886d16ed0c063c694a0850328ec103423195de1bbc5698a77046205f41a386f908b618fc68a85f90b4a0a04307862710f220cc4ea973315710a061de83230822342c12b80970f6231bc1808281116918fe0be87410b4a183c2fc862710f220cc51a886f0f8a1094aca80f113360f544b4445b82fa116c0be8d0b0c7e1d062fc8ec3293a1694b4692b48df308c4573445b96a23452118c23115dd08a6303822901b24692118c6ef068e29dc0108ad304621be4685845b0b4a10943078cf70606293a37cc61f0f2217dc2d2861f209e2dba378c0a500291bbe0108a0e8b47168c4ee46d98bc634522e5c0971779116e68a85e30b6e116a118d3f90b4a08c42e582290f0e460436c8c628463135430c86070826084c30f9267046217cc46887910a8e1bfc7e78c632ae6301c2e245cb88262e7a269d6470df10df606d82d2868f29dc269802106fa0d1c56985cb0b4a183c4e985fb2a9e189c07886ed90de1f148a796948b97169418584250c1e32dc4ea4557820a146222dc47501322eb4263810b020a116a269c0210b9629da1a3c5cb0c1e155c269834716a203f44b6897312c22e0c1858879106610fc1d689c112b91a0630c951c8aaf172c2ab8ac70d02545c9fc80b115d6291c4c98ae08d032bac2d284250c1e0c2c2fb8681240a21e42008833127d155e2ab8d0b0c7f05e4a8b80d1018a4cb40a6807f079207fa2e5cf7f13fa0c2c50544d396a2134a2abc41302fa4dd43038947045258248c044d3868e05f21bec61f15de001c1be41a182f2545c0d08bf888b7116c00a431d878e0c7422743d5812e5b021e9c19b24510df61e887968043008453b42a58bf60a921b0c741065d0bb666d91f88043008455042bfa52a34049ca42a58a6a2c3a106c3c506c10136a3e872a80430134010820c84931d64483420da8b22b4a026c04d00422b4c106897c834b06940be420d81fa10ac5cb89d4834b181c9dd88c3046104963e280b3ae26293a026c02114221edc02681a50c3a13842d28aef12522bd44be830d0a6a2d1c43887d310de21643e2886d100a18342fd820d0a8a05a4651942d1752155c05983d3079e0f5441082a505da03c40928248854b198437886ef09a61d1c41241a5800e086c4948af512fa341c29a9716809b01340d28aef0bf625f4527859916b21b7443787c510b215140b48ca30aae02c480641a595de1834494897d0b36555a026c007149e001c2d282a5081217ec10d892912fa341c1828b4b0172555c0b487dd0fb61f142e5880310b621bc6018557057e18ac5c68749005646dc1294021804201345294143875a2872010c37d0c7e01341be802102860692010c04d0042069607e8958833f043c30e8b01173a0f740cf81a5265a2c9c26f94368c7f043cb1a414384da26ba010c021080617ec0268959152e0f5c8df8a628043186c026837d024608d408792b3175a4c8437680211452036c2f18ae92542) (q (ReplayFast.packedGroup 6 0x29fa278c3590146021c50284010bee2a4c21cc41f0c1e1e7a1d4c60d09e10a96200841f0ad108a620d8438817f08a457780a3010e0d6415296d12c9a28144f9852b017d08a61d480a306b208a446a44f18b3232ca1d2caa1074a2ae21d4c0a32da2100430f8a0f0bee1e442d2861f0752305c7e743a9883e187caa7954d18b203c40c583a32bba2e12043cad3149e05bc043860f09e23192152cc651062209c5b04087810e24a2114caef16c221e44198d6882df028c50740bf861e0a92043c0bf12820f849a481712b1a0364a718cc9010e08a205fc16f017e0d6418f8a8686231094532416f937e02fe05f87810c1e03c420f823d22ce21b460640bf81460d6437680bf02de17ec18883a913b623745198a1f0c1e14ac31143a981461bb405f816f062203ac4fe860f121e02e4aa98e0b157602746b24311817e28e405180bf2a9213540b783112aae554c298884f1a490c4637680bf121d05be4df80bf81461b640b78fd7017e279405185a2817f05bc05186d91fae0c441ac80bf07522792188c6d902de3f5c051831113ca168e2fd8b4315ba571c71243119fae028c1ac831113c2276429a86290c1a2bbc5d685a31e2118a67eb89e10a6a0c541ac89d90bf60a96152862886233f5c2fd88df076627ca0b7c6ed11ce0c4437687c30f96183c36c85fb06b223f40b7862906b223f420f87e3123a5a24b4688eb191234f23f1c41f2c6e24723e1c7cb0db21bb4188835911fa1f0cb46870318d2551c490898b120d1f0e20f87c286231f2c36c86ed11ce0d6447e841f0622249a3e5c6d90dda1f2a36cc6ed01461f8c40a80eb0db2266c200830f170e272a36cc9830db2308a3f1c99b0bee1f8c40a860f08022e8c1878821083e48144d28c691a4920863f1881506b220844cb898d062a14d41ff85f72de920863f188150bee100420f860f240e274a40ac6ed11911f2e0518359063e23323cfc3b31fcd1bb62d286ed0bee0d6405187ca8ddb1bb43cf87808fbb0d64514479f8f3e169420185fb083e183c69d954d0c4e0e8c0c5886f0f8a08840af8b108ad3183c65943a5874a15a23cfc60f16ee1e7c0b7c41f02dd0c4618887c382da306205fc9ef13b227b405f89808f03028c3e187808ddb164405183590fba164437687c30bee107c30783ff19651f8e05189888ddb164405187810c1e1e7c2fd86ec8fbb17dc3e5d5490c4e21bc3e28fcc8f87028c18f89888ddb1bb4313479f86b226ba3c0c35913e518fe0c3821726c1188e3cf86288ba33f8c48e45cf8e9644aa1f5d47d24fd067e006817711960faa051c0a3033e16ee5c48ad2833f173c0cf8aef239a0084a348929027718345738ab90a5604e4a7886228147173c0cf80a306b24adc2dd8aef2abe06a4aae8b5f01e20f7420c8cc50bb224a4b5c843d105e1f0c2e8813b149e02f457345d1a2a65a222ddc19f0b2618342fb94690b75173e06680a28b770d6495b8a4f125222cc55c419f833e028a1d4c5fb0766237a18fd5bd0f8a21bc2d290110ab10a961d996b082731d2c1d440a381460c7c2e785f706b216ec3ee87c50f8621bc5b085d1080e473431f8aef17122d14532890f147203c418280b9054a04ec09c8ad10a6201acaf38ac08c7f0d642dd87c510de2d842e88aef1712452a2e8ca8717122a5a2e7c31f0146473401095bd0f8a20ac0b684030b9e3facb5c88151435173e21a88f32d1a30622ddd5bd11fa2d8c514431fa8d20c7c2dd8b89137d16ee30e831f139a26fc5b0842b10da46f442f818b0b4e2bea18fc61d22ee473401085bb0b9e17444cd89b5063e26922ddd1cd00420f6c1ff8435014623244c8843d09e3337441843db883a26920d3c3c32a5d028e8e6802107b656f43e2882b10de028c2dd8b61004217dc278863f22ee069c30586270b222f22278d56700421f2c278463f8f96296c51a8a2c87b72bfc8e696392c660f6c4e645bb95fe16ecb1c8ac88b770d645628a3910ba2a1a2d3c75913690f6e1ed8b9d0316266c4da89bf134a0e94510883510510ea61d4878082830354047814087b7473401043c7819218fc084967729ee00521acc33106b20084507833106b203ec2fb859907b60f1c198835914ee10943f180fb0c1a1144313954d10f2066c41985a703422a9451a8a2e8b4f266451a8ad287b70cc41ac80fb0ab617dc692833106b229dc07d83c70c1a189cb218879121a20cc51a88e4878f0cc41ac80fb0b320f1c19884510bee0d6453b84250fc603ec2ad861f2a9a062c0cd882102f251744d943c7866217dc1ac80fb078e156c69243c7866211441e3835914ee10943f180fb0ab6187caca96432a9a03c4463818b02f245fc61985a707b616ea3f1c33106b20084507833106b203ec2cc8a4f06620d6453b84250fc617ec07d855b08a2187c5a3954d10de21e40c587c510665af451a815f15a620861e38c4c8fc70cc41ac80fb0c1a00843f185a51042555c469482186620d6401089e28fc717ec198835901f6156c53b8451084a208419183bd10b61f8c6928b472a9a21bc43c818b0f8a20ccb5e8a3502be24342058b908fc71f8c63f485b8bf61694b2188e4904310942fd855b10423494aa6819b120920862fd85992c85205e1b382ae86b347341ac8a0e8b4f08240ff85912d010d6622888170b4e0d64a9d917e8b4f17dc2d3841f08a2205c5b983c91042) (ReplayFast.packedGroup 6 0x4960ab8086821b02fc043860f07620ffc29495868193021c2cd855b01fa072c010861f019204344978793028216f205fc0bf027e2b4c04380fd024a13542988adf00421c0c9ad8157847a2bba092c157157205dc507812512a1055e010808701fa318452784050b6218ac43887a510de204c1da802102d618a43a5833d0d52092c1df9588827f055c09f4177899e021a0abc40f0d02008209fc0bf15a214d428540bf8a5e24a2043c97d017e008404380a1141d02fe2b781770bee02fa07dc2a7085a2ff437e8156817f02fc20f813f01f62ae40cd85932a9903ee05f8021010e105410980fb154205e48c283bd102d03ee20f80fb027d02fe0438415042600840d280bf166e04ee3818156817f04fc01082232a2a04ec05f4223958a2a9c29583d2827704ec09f4157854e10b45fe91ad04fe055ca7c82d0834b008456987bb010d05de1118928827f021c0598d148043008453b412597120692010c177045a048c09f80fd039604940108331054a10ac303840f23764eec42b82be82ef04fc092802115a605dc66c8242845b0494136822d15fe04942b4802084db04fc0928021045a2754ab787c51056090c569422d827e03f4092826d125105de569841d0c1104fe09f81771266049418f802082ef04940108087016605dc1ff841d1a2a18342fb845b0ad105de043812518822b4a09fc13f024a03344be413f827e05f4577860d0bee0494010822d07fe05dc20e88b708b716947a8422d8c3a2b4c2159475237a04544be86f5186e021a092ca0f045a116c059812510e6088a116c9d508b602cc092852f04462a843078529045914be2978ad288b7116c50745a7843204822ccc8fb152647544d6417782ee021a2b7d15d010d15660aa818482fb05f400380868a8b4644000452faa0e04fa26fc699073905de26f817110ea05dc00780f289bf30dc91783e7082a08ac61a822e82ef18740bb817110ea0e1c26f4523ac9e28ca278c7d51969067eaaf8d0d0352067a26cc5a713991086a8188c523ad1006b61931c87b701640e043d789b210021eac14d2a4600521d4c5450b321562188c16911d1087e3ac8aa6816b088c05a810382062a8205ac223027e02d41889507043e0b82188c2231986275211ec60d154617dc3a593652c1902d61118cc3027e02d4a8389d4816b156c09f861f016a03643c8823c85c32b4c6528a0e847b02cc40f8964816b088c66182230c1a26fc1ff83db0169088e059897c843f0434673413f81661eda07dc3ff075103165328421154d02ce0598ba10189031e00986ec818b02cc04c80c70bf61e043078149028e02c407880c514ee1094aca859909e22a82062ccc70fae459c11e842514ed02ce56f8223010e187c05995eb0446021c0598b6b018e16bc062852f01f618ac43788790f8a20cc09f821f2e662b4a10fc5fb154e107cb4a91572b8a02c40af8b67150104fe0598b75010d03ee0438b6b018e27f4315887910665ccc5ba89f8818b17ec5688a0d2a9e183c20f954d01e234ec0c583b30c422a7a059c0c70446031404387a705c229dc2d785fb062214bc315886d10de459c3e280b30c1e109448f823b01e2062c04b813f0162087c0af83cb03fd02ce4fc88ab13e603ec05988088623031c5068ab707ae13c418f8a9e85c32bfc062c223018e16bc0628ad30bf6100c53b8a0f256a0c2c57a40c58c3e1e5456985af1f9e021c06283b318023e52111cadf1662021c2f1856f044629dc04387a7018e17ec2d78a0f084a5654573852305c1088e043856f018e17ec2d78a0f0c1e0c44aca862701e22b4c43784030f8a0f541114781810e15bc50746ed879205cc78746d9877a256a368d2112bf11a0630f94aa870715241c140c793aa021c06b8415045605c461b8097018e2eaa26cc12309b118a61da8be28c475ae450b422987fe08a22fcc5ff2851069620781a48b9b164464945b7a67a259a188c41f062102ce2ad80b28b47042c34041038396040a092c331024913c619880fa86c3056c1b040c7818e2caa07ec1cb01f90d6630c8d20818b2dac01040a3866a3d1a043ca4f06b213c43a88087154216dc4444087810e028c57780c5141e2d84436916718da5c3455c40c5818a168c577860d0b2620922d1c35911f615a618f88c689e317dc04380a309e2103c2b485a30b4a2804b21951f14d1168e2b483590a621d44550874b1f7d15a6062892889e3169405184f10ad227fc3079557138515a627885f70a6222ec4ea44f1818a028c1ac88c90812235447d85f702da0d1a200c7b513610cbe1978e35057638b2197d001247e41aa140c1a3035e0cba0b7c281041103162d280870802103c0b796df13ea54e41f38b27265a0314368814d2a410d1e30787db0c4d05be043835902de0d1cb868aa115de10e698a8ab8868f10e40b789d50c1e17e41a34439810e028c1ac84012a0e5c3454a8a0515c64c54558440186b22a84152c31f13a902fe1eb8a80810f2b4c15280bf010e0d6420087dd0bf2107c30785a506b24adc6594401917e288c2fb8438854b02fc05189e4817f05bc27885f9017e0d6420085a5054910062e688fc860706bc8bc40bf89e202fc1ac816f0606100420f860f0766561c4149167047a03c4b1a43038bf2107c30784010ad21694aa792b518b203c418183a3075a29dcae48a7e8ad3062c0d78a59075a)))) (q (q (ReplayFast.packedGroup 6 0x9cc09d8259012a0a6209dc27301ae57ec021840507be4a9408e8415081a0a9c8c68cbb02760f4c169878f052a08744be87550d663e5209dc42d04e60f7c1cc92a5082a1034153918d05420a6c04e809b0592096c3aa87670f1e3e547e18fd91c4e3e047f48fdf1d4e1c6c09a833711f1047606b80432bf6101409d811c868f05a44e442e19d323a742488e96823b32ecafd851504e60a9c08e8c4910ca1b2404f82e123f20a7416491e503e23964488413b997657ec28a80d700861014206827304b20b4c9a586670f1e04ea188c40705a50b86afd869311321aea10ec6c910c904ee7ec8fc31f6a124409d41b7836e04d470f8e171c2238641c58e0e836f3dc47aa8f6f1e7e0e2c7bb413b9ea63f647138f811ed6154c7e140fb9b4e073475340d79976029407d8213082a04ec21680fb082a0a9c1098bfd0902035c1a38cbb014a57ec1398369043a2d343c782e1036e017c0e083290a2a1c141fd80c30ce234cc68c8cfb192a121c97642e184e610b41dc80fb169a035c10e8aef068e25f4064888d05c22a82163c78f29521e3210ec00704e603ec65d841501ae0d1caea821d058e0a745b6931d10c22bca163c0fb085a1054153821317fa57ec12d8704843b03ec20a842d054e084c5fe95fb07a6030c38240fb9976044465d80fb081a10441638273086e0a640218311078625f41d183fd016210e410e87c5105610fc57a8315125110e605880f11392231c4e8852d062a1ea2188c9bd24ea00d41e1878f062235043a88ef2886f029409e95de843b08742cc40fb99760294afd82a7085a10dc07d82d1018600dc37e80e72be2063a07dc6cd0db601b407d4437abf632ec13982a7022202945d895ef24ea577c3f58259080f4d2c333829c880b0a9cb01919882af18148bf815687af184c5ce810f231618da17fc5b3048503fe37e80ff05fd091e30881930b2e2bf43f2876f163503369c680cd0b82033426a86050bca195c9d282470e82019c9a2822e87ab1904aa083dd10ae0e1a1e9c66726950ea6201936328650e9609183d68553095c208918d05520aba192d2930d95032e091817d01420f243d1817915de0c94a8b8c37019603cc0a6808503fd0d1e0be87a3064a157219ec50f28990c7e3028c5e860b4a1454943018c0649da15fc007139d09fe13f8aee854b1aa43c1427f95422c544ea427ba9ca0522136c74b13e1090e30994ea847b08f4121424b8ea21b9c92a8bcd20ed090e5368b9921561dd48a3423d8e8a219c5cc91350ef642b2115cfcb04563f52116c12f044508ae3b88000845308a41158e05094e37c2115c4ad0952446a114cdfd226612ac8884223800e2b6a097cc770b9a04bc481849f21ad04be2558b7881bb037409781371ad9066e8e58c9d050505f60ab84152a3e055c0508aef02fa16d46938b5282fb066c0be815701422bbc5a683cb2942349cae68d1d01e650143c6872910fd066e0508aef02fa15e42bb815718562e24b6f83cb29420f9c0cd83d5019650145dd92b08337001c0be8157169a57340428a99016a06267df8da3026e3df20bec1570ea206240508aef02fa05c4b6f83cb29420f9c3c68d2d1a4e03cc8dc94050bb2175ca7c847d0b0906260c481570ea20284577819b0601069636580b48337186461596df07960f9c1ea8d2d01965bfc8dc940503de1764b1894f88313028457781570ea20c04b6f83cb010a1ec41f38d2d18f6318c358827a82fb30dc20a822f0456258c36f41579ed2050630281398142530c57740a1814203f6a9480c88143028455040798e0601e2059d513019102860508c3f016502860a080fd02ae02cc4948ab9141e028409c830f149d055e07e814102ad03f607e814195a60ecc3a8874b028105de39f87010ebd055e1ff8611074904e609c94d1045105061e18f90827f001c55a412d800e292a092c2732b9502ce05980c92a522a82086ca950a4e2a42081c007153503f62ad898e816702cc06680b312520324a5c855b0ec62ae45738759066204b456f85270ea2173a064c00715e502fe0038acc816702cc53b40bd800e29c2059c0b312520ffc1d98a0f0612107421b8c7e816b001c49140b3800e084c059860715a6103c8dd93bb02e2037c4948af3141e29dc07a80b50f16112c0c48ab8816b001c5078a7701ea2bcc2ad8189157206aca6685b902ca135430a85f314322342059c00701662b4ca5d8af2816702cc4948a0f149e29dc5738af50c220c1405e842501ea14b43f340b3925202ccb868439141d02ce003841506622b2c5678ac31b0e04b42968abf28ce35043a8845521a1008608886190b4613545fa8144800f00848e680fd000e114405980212a2a24a45078fd715a5001e55085a5000e02fc01080fd0bf602d4ab787c510de189c3058fef141d02d605f80070166008449b80b52e4e25d2003c0bf0166001c4ea85fb080e0d1c0b3897c817f02fc010892901fa0ea457780c92b7a183c3e2886f0c5614c4507959115bd03f600389d4819317ec3138cb110dd02fe003817d2ce62bbc306862710de1f140038fc0810f13549484007800e040c04340078042021c07e80071ff604345074007800e043401080bf2e4e283a05fc0870b4a001c08680bf07fe0ec421a85f715de283c30680c918b2106c55c4007817e021c09280071252072c09f897b167a5cda09fc3b10f81) (q (ReplayFast.packedGroup 6 0x501a020d6a30192154430d821507f62c0496791bd2752045469481b301ee01040cf89a922a2111c12c87eb2c560b3c32482e2833f49fc064855116024b3c30d91bd022a03dc07580411566111c58586e7033e2b9456b8551123a14cc8fc82972241067e064855116024b3c30d91bd022a03dc0208b0b0dce03ac559819f124e245c29285d108810c1695c80c8833f032458092cf0c3646f408a80f716161b9c0758d29033e07c2115c6e701d607c456b40f78c0a20fc666404181924b3c30d91bd1a522acc9d48b012ace473410a83fb023a15444be855b068249fc8a89281257215f43c7870b060a01049198f8700023e3c7c28f830d0e11ac421884523c6213411584e909ce38547c680eb05960ad407b8f40860b117cabd864906090106020803b006e00c45fd91f92cf61f32020c78f00824c7435987770dde1cecb238669291d1ace3c7874f0e521ac435a8cf92bee116a020ce590e520b440758041030632b49b54341842a0d041fd46858d0a1acc88e848721c51ace248848b21a51a1687a90c5093a4412011c0230d0a1acc3b58ed080471a3401146b38d0a1dac2aa90be8d0b440c879849d2185008e2398055004612443b59026804738bc811802320350d0e141828d0516191422f8e58868303249678d29002e2acc30d93a9237a559c8e68551023a08542ad86850d6649fc1e6921504ba0cc41a083430afa00043038283051a0a2c322845f1cb2010a303c6c70c0e3ebc7b28fe11e9a1a3437146078d0e181c7d88f450e6a198c3a987ed10f61afc3b58fad0e523eaa303c6870c0e3cf402a847310921ffc96e8f3e8c0f1a1c36f8f6700aa11cc42191e304a6194c22f86068dbf1a1c39a86630ea61fb491696e308e61afc3b580551ec61ca47b046c79d423a5c7518e8f1d1a1a1c02a84730cc64ff442146b38f1e1a1606485bba4fe4ae2267c7cd24aa3bca22ec52700e60d1c75d8d73090e00cc75c445b8ea2060c3e692551d7d0ebe1d289270a4a2472021c60900863d0c7a785551d19010e02182530d1a1db43f643a58a4e14cc5724383876e0ebc1d288fe860b06ec851419f806647e208ec11d028716d4064411d83521acca5c8143023a543c2d841438d662e24a6e411d860a117435985bb16be06a4a5c955f2aba0fa41ee819f070658e45c4861b0b6204741f6847d0ec2193c0a14305aaba0f9caaf81a9099d050e31c92150bea4a14a5c815f2cc2050c103830514d2460c48b868513850c1609782930e520b4407591f924aa16a46764143886e07dc0a1829510fd050e38582cf0dd2050c36383052cea42247f9845b21650c1636f874b06091b7e844849b21410c1647d852706091b1e54183b3075a23d42938a7c82873d1c19a8f870766050a22ec6b303522e24430845d17d1133e1009521099d1ace5c48f690d6606a4aaf966104011aceaaf8d0b099f02441c34383835238ccaaf8115070e0e0cab384cf16b90816834846100660812342c7d91fd50cae208832a8d030eec6ae46619e7238240e68eee8caf1c3432b90b10e3242a232bc70d0cae1c4c85346578e1e1c3232acf231b8a075484946418c5612446fb462b8c4e18a4253848f1bbd18a625584a90e8d189e645966f095a125c87646218bb2503a30fcc1508c9183e782860f1b3d187623f84790b8118665d9853e8c1f073474f460d9e06073474e460b9e0e073475046098c0e3d3c3308f428c0f19943318fa08bf7421484b84e91c7517dea2696548b9f323c2e781cd03b63c022e7cd9b03a235fa2e6c5db277916f62ed93a68b631b7ca6145af82d2284a2d3c16b153d16962a481848b3741e4b1390748b3300e49df421f843e2b222cbd07b0e3a44a22c9ccd71f650f5e1eb86388b17100c59a44ef947a238c2778a408aef04f40b7456f877621622b4c4d50c2a484c605851c8abb180c67f8bc48aa75b0c9c892128a8b08542d345418c06540a29eca41061a285229ccfe30172272a1f1ca4f15ea1b3c5734197932e1c844e34109842e042429e8864831f064c0cb89f6821314e410b83e3042a063c08484e3000a53cc01a948d12fa14fe5da8b07039a2f6229cc3cb07c649ba1fac00510220fd41f1806d0d9a14e229ec06d0d9a0fd41f18009000a204429ccbbf05a217c21aec3f306ce0d7229bc02f005a5bfa29acb65019114c67c68d9f03b23a7a05fc0bf05b505e619180a102f2104c57782af2c7a06bc1ce828703fd02fe1db80be84c319ac338873081a7034c130452f9e56448438b871f228114ae0b28e4a8a531524a9086c707be0b42285c49f0f41133e1f68464800f001c52b445b800e54da228c0071531112e00385388873001c2a04407800e14fa202c00715510e2e0038abc866f001c4aa4311800e24c216dc00712f10b2600389aa84d7001c29e422b800e14da10ec007141106360038af082c7001c545413b87da46aa08ec58b0dfe2cba06bc5450455010e7d88f970aaa3a5a00cc11d090a035cafd804304e60ad416d83690276006414b829101360b4c9a5866f0ce206340b18e1b1e8e3dcc7ae94610d0a45cc1354163890a08747098f6f1e7e13a40b1421d890a1c7c49281b7026a12e470e8e170a9e388a0c6cf491eee3ee470f818d1f39006609d82732bf6035c0218405081a0c4416482930f1e3f646d38fc31c4e3e047b58fdf0caa00643ad413b823a) (ReplayFast.packedGroup 6 0x184c31085bd0bba252415680af05e60fea07cc28b01fe0a34af280f882c71c7c8a240f981920a2c14680f905c203fc2bf812f07120d549608b7d0566118207cc1a50712019414191cd03160e2407f806502c6088c2c1924d051a476c4b580f9078a2b042c587b9138903e64b583cd152252a44e2816701f1058e06480ff02c6186c10a86210b0908561c48065034a0a0c0b192a701fe186c1c1826703160e8c3ab823b06f6206440d87c5105a25f4a5182150c6a086c2ee85f50c062f8454783c50ec20fb43278cf1162e24345338bec84770e24556416387060e2403280ff04ce062c0b18757155e0e8c1bd881d10361fa441689ff084608ec4b585c706f22a441e2889b15810e0e1c48065034a0a1407f83552582476c0df81630026088c4e294a9079a574c67a435580ca06941c4834da39a0a0a0d2c0ff0d4a1a8c34f8a6a82c706fc0ac85850c26088a0a7c147034904fe202838b18ea058a07fc13f0c72053c145828d171e133409f80ff0712472c8e681c307961e3a07fc615171e0e248e5828d270619c407f91cd18f2325c23340ff8712472c0e193df1ff64764ad980fe827f0e2409f414f851a0a2c265834d0712053c441434d851a0a2c170414f95b21d645574125885a049207fc431029e03fa049c093115d0906205824086971e2c61743498e962a7a1a3c5b504010d0e1ba8e5482f30ef40bc43359d6a1c6475b41b3836625f2148d2ff27160a9c20695cf0522310a185c94b24f90b8e3878f7285c3189c31586290c82377216bc08d10010ace0b2811484bb3f742cb87110e1e4192125c2a329ce0a62115c429089a0f8422781110a024bfa0ddcefd039a3a5a0dcc6492e8106de21483bf088e0f8462441b38306071a099cb8119bd02662dc970b013215dc0a3411b81921e2c57a41158c0613546b040f7856a14e42e840b98d2e5512029d1ff2d2d008e28d80b9002e0024011842f085610c420c83e907ba0f9c08e80c90aa225f430d855b047e2acc08d927f0a2e08bc2f4858f2cfa0fb422f80f7246604547498e871d2e3a5474783cd00a60cc412e87ed1d1a1994129411589fe0974a87836481ef49fc117810f12fa04cc2a8897d24fe08bc0d98009001a06dc29380f7068e0b8207bc55107da117c93f92b912fa1ca43f580eb01ee0a5c08a41b780e6002474c8e6b1dfe36640e7931d052e57da0d9c13b074a39aa099c90d161a231a08dc0c9004602e401a803d005e08fc0878009085610c430d855b0a2e17a42c7967d022902e601183e70266046c05c41338192186c29084dd1125046e011842f085610c408e80c90c36156c087811b047e0e1c5598549013e163cb3e813311720f343bb8f8f1f0a3d5c6c9875d1ed904ce30d8023047e0e1c2a4858f0192046c218967d15661544834811d021e027c215855b24ea04566c085510b761e3c08a81331cb1045608a81338e5247e40f8891a822b1c2c08a8f5b1f4e3ebc7d58f971c321a2c5f541158e1611b44228847109a221c08a8fbd1f323ee43449392822b1c2c8fc84068047008c69480230c36244c29040b9822a402c1c34043a33e0e8474481d71d5501065e98523017226e2011c023023a03242a8861b0ab64734ab38b01237a2acc93f92b9250215f4020878b0086104c5e88751079a1ddc7c38f911f0a3e0c2439674808716440c5801700120ff44be8043082206cc09980eb1c362f4c57341b39ac65be4464413388220cc42c8818b07fa25f40008133069a0d2c1a496990c0d04ce075957b01ee2b0491986af087638544168133278103de07595f7070638642438e16808725f40c183cd0eee14ec22d845d1f0d01064be878f0a6a102c20684450dce03ac0208043075e03dc8fc80311e8e0cd44cd84ef0a7a02ec22040f783061f345e68eda8087060c27f8e931d423a7c74c870f15190106075824b23f200cc7b983a50455008e2ad811d019201048fd81bb036606e430d91510a36145c2f485bd156649fc182857d0086047c15982b50aa2043c08a80f7070e0fbc12c82e306aa06dc8b18677030634b401184ff00023a8c3b58e9c8047032428d861b0a2e16f42be81b3070e005c559811f021e45440dc81bb023a15442ad83430d4e0a74328931d0066194c7fa868504a21fb43f9922d107a008a0dbc11d0376186c8a8851b023e0acc06481b3070e09645598551021e045407b83ef079a0b5c185872b058a06dc72c974312fa39ac170846b0a4e2b9a0dbc91715ae47e4560828b0d5e21440db90b713410c2e06485510a362acc0dd811d079a0b5c0d9838704b2186c28b85bd0b22043c08a80f7023e06e427487bf06ca1be418544e992fa067c72c8ac10d5e2c244e2435584b20a8cba192a90e9e14ea171c2590746111c15192a90eed010e2c8851b023e0acc1c382590aa247fc354810f022a03dc0c583ef12fa000402187f50e521ac41aa82e3033e301414182990e860e8c3a284e909e21acc560816917f51ace4dc89b7133e149c85b44f18d5e2c243c2889f09e2270a274c91717f611ae0b488c88087146c08f82b3070e096400b8551021e045407b80428617062c4be815f030207948fc87d3124e20b448786af087e10ec1859070808747fc4be878f09a6344c8b18b55086e010c5fd87cd074a01cc6cc4043922e010c27f8d8d06833a4409b8e9885c706046ad419fa63a))) (q (ReplayFast.packedGroup 6 0x540a297c4751455149e308819322ce217c11c856d01e21df2292c4370a39147e28f8fab1f8a12247ce45238a4612742508fb68a473e6c2538f988a430dbc7dc451f8a3e12542508f968a3f3ea42458f9a8a271ff490a450ba4064852242c4850a16434424491108a17123c24390dc890b43f4861836f21e50aee30a85568147028c197848f057501de24280768a0312143564439890a10e2203c485080d115e242845688df121423744af895e2b7a038c07115bd128e2518ade894b129456f44a189422b7a27fc52715bd13e62d48ade89e314cc56f449f893e2b7a24ec49d15bd01be0378ade895312a456f44ef8b3e2b7a274c59d15bd126624c8ade892f125c56f4495892a2b7a249c49315bd12462488ade891f123c56f448d891a2b7a245c48b15bd12262448ade890f121c56f44ad895a2b7a255c4ab15bd129e2538ade89af1aac56f40f79fc603da266c5b50b61132e393901485530f24154449b8c465a32236c4bd23fd068624e93dc82f306840bc40d3a8ce164a00fc01f0a15022e04580d288d714d4569445d827a34421ebc3d701910f4e39183d28897048c0ab40c78022031a062c6af018910662c0873c86bb0f941ae42458a8a09121c9c605258e00bc84f438f8cd631c21b7c49b15bd0d5ea27823a86870d5c1a18e5706de39d21a1c37106850d5e7298e6e868b16ac56f42ef9a7e15842af8f1e850b0ae432f82dd06362034405851f22e234d206ecf171a7e158c82b40c1854e103421483fa80f7268c4dd407380e62b7a034c6e702460f8c7108bd301ed00fe03480c10cf2163401f8147016900fe33c803f289e185431d84b10c6901a60348679007e0d9c5be80c105ee01ec177945f09ae1a9406e865081c718ec30f40dd90ca04442a58115016901a6034807b82fe513c40f944f0182517c06e8513096218d405a40698cf20a24a2782850182517c03480dd09c212c4242858d00f6144c31a40dd8c0613ec22e407b8a2a1cac0c686570a5e448406e841900f501a68e5945f09c203041b3803f16fa513c2588485050a19e42c6828901c60d1403481590a2a0e4c08a84f90e560634297912101ba36c403dc44b287a01ea034c03f16fa472c071838f26b2517c0608367289e12c4142806905120054055802708d62e2c1ab823c88d7029456a93770c06117640f80b4868b00fc33c836702a245b40558027068a51ec132439382b24d02060c6790b1a03048fc40e385e60e4c8e540dd9b6e36ec3898dbc81830304091803f16fa1a94034867906ce0374052801503be13ec0718cdb2682152c28a8c8281c700fc06080dd03be13ec03480a501c631f45c541df824625f494780cb24e9037633c858d0d950306a2784b1050a19e42c6845d0182077c0eb80dd1ed9077e060944f09620a1433c858d0caa11ac09b903703aa3c520ebca3b038d030622e944f096219e42c6846d03ae1b2c0608a3b03be076476b446d8cf21634365944f0962030409b81df1ee90306060845d8cf216348fc40c1a89e12c414286790b1a071c060845c88d70a1433c858d1b25117651d8d7e81ef03dc52244558476145439744518d2e110619e848282270edc089443b876e2422172c08d05c910c610481c712f90de656f858523561e5a10ac60b1b4106b61bc81ad04290dfea72837e8833360c0ef81d31e310f5638e87172161075e0eb81df120107466ba83d503a2076c6c444138d4a1a6411d440583fe25f43bb973a87f3172415143ef82de05221eaced71d1607546bc412f825e133456f43af867a59521d4c52515bd06b638f81ac874b13ac7fc438383e22b941c18f791f761c7c7e84383870e0e0a171cf7905c63dea1d0c52f22420fe47bc438b867a17021c3c7190e363dca1c1cf9d1eee3ee438e84e715c90dee0b589ae86f33ddc48a8fb886ab4eb462b86ba80ff01fc89f433788ee4fbc349823a83af37a40eb8d88838300240068bf303810c46338923685c3107c59942c98492248215dce31057638a415c8e4285770adc15d8ffc85672f840b3943e81ff16dc2e287510306114407f8ee4855b132c1708ade8503098423242438bf638dc2738e3884771324116ce5915bd08a622a8ade84471a6ca1642159ee61c4c7bd41a5876e0ea20d1c55d26e6154c5e5418982ca4e3430a86050426062426a83d50199062626a85730199053e2ec85e0827f173c4be40ff81fe0c440b6833681ff05ac0b482c881f3513cb3540af8316099c0328389051a03fc14580f9034602bc0a48147265a5394b3b947d014a00546718039025e0f2c1e4813f2986184c31094dd0bba177c4a4872b2b66105c17782f305020fea057c0ff01f20a2c14680af07921d440a7925504522b7c265858301ad053e3a891f902fe04bc2669675031102be07c80ff015e0dac1e583c91ed102be07f80f903460a2c146838900ca02bc00a814f0c2618844a483cb0445053e05a91f919c600e411640af851602bc05a91f9014a053a057c215034a0fbc07c80ff051a0e24a6186130c4216f43018949050a0f2c62794dd01d61caca3e80ae842b03e4145828d0712019410a828b051a0e24a3e80a50e5647e405a8639088a537210ac2150796053c111d38329b9085614183cb0d3e08520d2c06507ea03fc07c828b0712069405380a5050a0b440a7824301d508560a7872b29b906968fc80b52986) (q (ReplayFast.packedGroup 6 0xf443188533077655ea2a2cfb709d63872299c3451f350f4625083d101911286a4980c90c0608a4561445188be41a4a01957b0cea173c1c680d688973f0c24f8da687a3180c1decfa51f8647fca018fd90956369a1bfc37f0192180c02982210c620ee67d28fc3090e3ed21bfc0c90c06014c31882eb12fa15e42bd83bb073a0dfc7868f9503a6369a1bfc221051e06d67d28fd9093a3f0a029c2eb0192180c05f8053036a0884063837f1f6e3e6c24f84871b363ea46af829511160eec1d9c2af07ba0a3c8fa437f85d60d144be4221a8ce500c0a441d7827a075a029c0c92926559c30182eb017e176c2eb85d90b0e5374a80837f0a2a014ca4994dd0c72180c4be85f5018e2754394822102be173c09e81f115cd08864be8ad315ba100c11087c5105631ca1bfd49329ba18e43019217028e1c9ca0180c6864b155c820905b093e36e2175c0c90b6a06bc2ec85d70b12180c1de8205040e0bac063c523018d0bae1de828f16f60a54b5a8d4c82f30bac0bc8f9d090e3eaa0bcc49d09223e5a05fc3bb0c0a524c0bc80bf06490d6e2468dc8864b16dc2e2880486134aec1c68b3883cf01cc0f342eb9f4e3e642458fb8859f004c0068c128553018c22842658c06051c0a4805f2cee185426a82172c0d058e38e816284c7475c5ab9237029109661ee9326826f04dc38e801e849705649b8422dad924cd2105c4a11b2907be69583dd23a5069e6cb84891b2904ee3a8823c820300d494292748197467426996b480d338f472384a11c890116064804d034e0f2c080804503de0002022ccd125c61d8c0228ab3027501161e587631a4e4a1c1f68cd102464bcc1508045013a119428f888b0d42080c3b092850c9e1cfc37080cb2a522f7c075806881970f2c09182650196154ca0241018202543c0004101819233440d3804d0eae040410583cb035504065778101061a1582105c3cb19a2349c3a8964709a60a0c04e862d06b60a620f7d1971f221dd47e541ab8002174c3ba87731f89069e064842907964e2c0a0919d009a048c3a8822d0c5a07bc0d581a7041507be3a8930703de0c4c1a4837e83df4e2c0f7422d819210a48ce8751088e4e2c9838141009a048c113858106920c4c0f7820b9c2a1dec70e41ef97a64a1452141ab9c46069e94280ea828303240918140809b013408cc5b901910136064804d0b6a046498381ab03721d8c8e391ab29e6524c1ab83df12ee07cc91b8b69034e229c0efc1ad069106ae0268119024616d4050856d0002077ca7984270f4e06ac1ef8399051e09cc13141df8b6a0baa0d5c12301421b1421383df081a0e641cd8b8f03e6048c8fc86cb290a08ea08cc3cb009902860508aee822f0f2c184820a815b375c2438de480f7434c87a848d1be50136056807b019216d408b8119009904c614681ee8233112c2b681cb23f21b2c11681310232325c9ce81ab03bd08b612582628263048c36586f7089647e4098811883df0a4c46d41318c2a1c0c9b485bb24ea1ca412c803511b60a340ff404d815a01ec06485b5022e0d5c1e4804d171e0a742bb91f9118a4e0a095cfb9094a3e62026c22d289e0a740f781310256157c1679313009907be6ce8d9709223662056c0c90b6a045c1e1835700f6032422581170ada07bc05682a904c50bb66f184871be10aa6064811700f607bc2b680ad0896092e09191f90d96002ca1c939d0357180c29940ad8d6a0f0c2da812504e61b240d58299289e092c1328015197602b400c80a52389092e01b91f883df1ac41e181230b6a112c2b6824b04c604945ea827303de4ccc14c894d05da2be2131c12323f2520c365424b8d6a1ac45c08123144a1b641548279064901ee08b807b07920ecc1dc88ef04ae316c131824a80f7045c064844b0b6a2bbc03d856307730f0c13995771cca1a54349877880f701ec18a83b880f72a7c58a807a87730c345288b150ae50ece06485b50ac50d5e150830985462e3c1ab42cf9cbe126473141a79f423ec42458fd4822f032408b81230b6a112c0488085197205de30a817727224eca0bbc61525664ec492c41178b6a02140fe81f303f215b41678177022e24f42b141778ada07e40f981fd010a16d418482ce824b04940d3817716d10c265778703024a20e2167c12325260b3c1848577077250c414381b923f90c263a88308859f048c09084dd01564a4c1ee83b307a20b3c143861508660e7445392cb0a2d0ece30a84330766145c24dd37f0a890ece1ee83e70dfe126c999963d061357dc2c08d4106120ecc5294581a4923efa24dc43307ba048c1ce8287059e126a2b6c56d0b1a0324a5c8617239a16d48cd842b0aed15b62b680c9297247342c9878b0b01164e31c80c88b1f16d48d9458d819215b498394b9239a160608e85778ec604040008309043d15b608e8aef0ada0324a5c855b0ac515ce4dd830d133d15b68e68c411f2629d41898a1a8ac72bbc3b18001043e0c542b0c759156d04663b18001043e0c3c08c455f9c32126470f45578aae12a41b78db28aaf36dc251903e8aa757bc0c3446f8aa611ba0a7c14f2599154e92384068a43148403b4545971e0e72290c79b0f5909c68b8827086ff13e47e540c79f3a14847e2408b8822095c1e480c7013255ec045837e87ff0ffc434453da70e4ae229dcd931f12075477c4539a57e5b0c5ee45338dba) (ReplayFast.packedGroup 6 0x33e112903e816f069c25184971f2d01d67d08da309463f2a02ac055070101be35b866b00060a5c14682e90cda3d1c03785530cce076c67487ed22e248b41338dcd202e42ec02492f906d216fc2ad87650eb201ea037c0b700de19b40018f4705d20a3414b866b0cce19a435b8653258601d48668dcd202e43447628f270572033c4f490d3009a15e42e04075816e01bc00186670cd201d489185551db501d6001828d016e4b0c10882bf00de19b414b866b0aa63d1c17486690d6e194c67482b90fe61ecc1348075039617042bc82e70aaa0b6a173cea91d16033c76f42bf8092011c7894269809a01cc4be4211816e01bc00182970cd237c42aa8d78816f19b400182970cd6154c7a382e9051a199c33486b70c920b9c15f80b70a9e37a205bc2e7016e128c810910d19d21fb48b89593221e145473e826904220da4347889522250b9e05b90c9219a373480b8ce90fda1fcc8b887b32b26433c28a8e77068a522a05bc0b72192373424b90ba816f02dc251848d21d502de6ed84891bd101be0fd80b70cda000c7a382e9052e19ac2a986b70cce076c67487ed245a25f403785c083b7076c866406f8ab60a3414b80030cd61adc0378ddb1b5a01542df406f8ab61adc00182970cd60a3403785bf1f4d0b762d490ce816f000c35b82dd0cd6199ca8186b702ca0b9c05b437d8aea170a173c00318390b760fd85c50c623f0a05bc1fb00060a5c33582e9051a199c35a86b705520b7417382fd028e3eec36580b7124e1c4486740b7852e051c36580b711d90ba60018f7285bb14342e042db839a3cba15fcdf109464442133c6b700060a5c0c642259b6e1234826421d9f7a1c4417141dba1de12346f6418d9b3212347d3412d93ea45f205ec3c904fd02de35b8228816b0d2417640038d6a1adc05a80bd15ca08a40014025812e040a001c6b70cd6009400182970205000e35b866b004a000c1478102800702d435a86b7017a2b9427f866d0cce19ac01280030cd6199c0f840039f3e3d644938299027a3dbc7cb8f431cba1a4416e80b700061fea012c0b50d6a1adc05e8ae509fe249c0c681650cda19ac3338669025a025c0468081052e0a3c4be957d068a3e849d08f9b258615e401290852066422c8078ff11e4218c415c80510a1a2294843412d816a1ad435b80bd15ca13fc493818d0cd6199c334821d0952076c4be8147020a1bdc2da812d21b9076e35b86b5016a02f457284ff124e051c0e586b70d6a19a4333866b0cda02d405e8ae5043a12a427f8927031a044428a86f7044a158c1928ff70b3e0ae465f92150c4240640ed8b4e844b1adc05a86b5017a2b9427f892702924b0c35a80b5031a19ac35b86f7017a2b9427f892702160594112833d0c623e92112d57d006a14fa10ec4ff124e06340b28b191baa374c6ec84eb1ace051c05286f7025a25f41a28dcf0c620cf2096c18d0b6a16341a441039b2a124c7cb40ff893e367a05ec66b0d6a02d405e818c81971c7438785d0817b199c2a040b58d6e0ea4278866b0cce02f405a8541123502f635b83a915ce175c35b866d0cd6199c33486b50a821414058837d2dd60afc09680cb100e02f407f83c524d902f657f821d012e0f2c0a392ff053203c405e8267060e109417440cb8f8a0894651810305b60f2406545d78cce1ad42eb871d119d175e7c086b50f1d174e2e3871d0e1e411c24f8dbc8ba3411c24390548b8f171c24384931ba5171e860849f1bc116fe23986911b5a123480b45bb86ce2e2ca959341047516de28a823a8943026cad7412b894204ac6ca849d1b3904ae255812a8b6316dc2d8849f093a371a2dbd07f1b8a129484a45ab9b2616ac7c345b19b8212ac84145ab893e3e0a2d4c48d093e43c22cfcdfb221e12ac24f84932262436c98290fa82573e7424f812a8b3b18140ba4597a4b65b322c6d4ff079253b40b945818b02121c2498dd88b03379c24f90c685db0bb48798df1091a4342181c5b5060515de3a589ac8ae7448c8a184a7227515b66d38fa5091a3ed22b1c49f095243622b0c43120d204ba2afc063020a143c0b9801502e218fa2abc65f0cca43322a9cf472d1600ac6e642ed85da430c2498dd485db127c176419982a206622a2c3491d4514ce44185238ac22bb2083c1070c2e53aca5c85c0874b12646cc42438bf60e9412141078c2e10bc96791bd0362041a0cbc19713361b3c4e444a18256366221dc16902d62602216c1691359076e05f8605030625f40ed842d106e10ec8f594670a8a3242228d1370956445221dcf9b093e3eda216ced70956127c77191ff1d8d076e0ed84a3095a12a476291ff1db10ef627f883686ff0dfc86f9115093e37fa1bfc37f21aa12a46ec437f86de128c6fa40bf8192180c175837f017e18c41de82af07a3500c1dc42af877615e42bd805d2652027ca18803107ba0aba1dec44b077902fe064860305d625f405f91ff08a1082e6ce820b1b3502feab380c905d60dfc1e88435018e02fc147842d0c721c9ca6e442d8776485c98696e9085a16fc17d40bf8bb203241bf83d1086a18e405f860305d625f406385232ace175c25085cf0b1206043ab91f90f1e1ca40f889351aa210ec2d68782894303241bf83d1086a02fc30182eb018e0eec31c897d038e060407791f90076537439482bd03e20b4c47043d18192180c175897d0942))))) (q (q (q (ReplayFast.packedGroup 6 0x322317c861019115462a880c88c57484c0644629a9d60322313cc1501911896a5d80c88c472ffc064461f9822032230dd6f7019111c623880c88c2f5c8c0644615a9520322309cbcb0191182e5e380c88c0f530c0644605a60e0322301cd87019117ee6d580c88bd7533c06445e1a42e03222eed2c70191175e8bd80c88ba318ec06445c7a4ee03222e2d1df0191170e30980c88b7f18bc06445b38b6603222dcc615019116d630b80c88b631e2c06445ab8c6e03222d4c6350191169631980c88b4718c4064459f8c0a03222cdc603019115ce1b7907c8ab315647d384891f311566247836f1f2d14ee04b8200892b3e9c2538faa8903123c24a8fb8870f3bfc781871f1ded058e2cd81630fee447a1c1c4a9225d0de67bc83871eed0ddeb0786d086434a14064430bab46494413442f582463cfc7b98f6f1b2231147aa42f385d201741374189819213540c4827685d30324942824323be09bc09e82e8804303240b286150c0604440108bf085d34e445e542778192180c60a91c50a0e0baca6d4275897e12e4137c0c90c06475c09e92128487032430184b5242604f4131422f845e090c6f9849d1c0d090e252849f223908be8718dd70956434a10fc491093237ca0eecbc501910696282838282fb14140f8883682a73af4121883681e70f143c740c385920ba203cc5590be5006600c8415054e084c139807928ca1e1c39f83fb05ea0bcc05987c90a3501e60648079003209d424094cf02fa105406187512bf203cc0c296d68273485406440c384ee53e4627828901861bf439540798192006413b827504e6120409c94cf02fa1054153888d04261ddc1e68153061606942f485eb07f60bcc657854902b2152c3b48078834b032444681390616533c0be801904e609dc13a8481034a1d8c1f681dd0f9216cc232809f0a5608ea0eec0c9027253720d2c0c9299e05f41e68777082a1814acf80c90c0a084c03c86130b1216cc04f81650a5617cc15184d528be16c20a9c0c9299e05f42408415054e0f9c1f98153049101e610f8aee80330324a67817d12fa0324a67817d003204e41e681dd00f20a840d286b9045e0b1c52f422f8192533c0be801902720f3403c84810eee077494a853a834b032409c807903ba0064a67817d0eee0f3412482a100060a64240888d0a76070c6a994bd0c26513c2d2837905fa1c9c0d241e5a9a603220eec0c9082a181411780c9299e05f400c8139079a1ddc446815f03ba16cc577875112fa3e441368a131a81077606494cf02fa006409c83cd0eee01e420a82a722ba09bc2d5418faa16032203cc0c90166006409c94cf02fa223424080790b6612e42618777079a2bbc0e187510536096c185824903ca06143b181dd2bf21a9c63d818e86170324a67817d12f907960648751111a0064a67817d038604e457783cd0eee09240c2876303ba57e437e818e80f3032424094cf02fa105415386052dd2027c17e82f900ba08bc0648011003204e4a67817d23e61ddc1e680790e0e45bc29581e48493032420a94d2843f07740c7c7630386087c792903b0c4a0c540c7421f8386087c291830b062a3c520eec24903ba3c920c3c06f030e24720f0c66719c904e65a680c9111a283c064857302724e2ca67817d074610a4a54815f12fa0a9c5508ab903220c840f083770f9d15ce06494cf125114ae00186ba89bf102c1b2448d884e459436240b7816e366c7d4848d1f351126224829c88731cc40a38439029111ae8be8009277d0c0e9ce82eb806611aa00cd15d0031081609c80c880770a64150803b2a5504e60918605040a04e44be42058c0a01cc60a8b4d07b1062630184d50c2a168c60a852b2ced03363018189182a03320d7c67124d5061e1d4806f124d055e06485b502ae549494297190dce06bc26f830301220f0c63580850b1a04741b5921501d60bac3a8818700261b240908cb924aa2f342b9415781920c0c04885b5250a0f0c63580850b1a04740ab8639242a167c1758205030e004caf786c9024232e490b925509963f52102c205094e16a2102c0c90b7206bc2da9285078608147cd459f819216d42cf92148b7312742d4c6a901920f0c2da9215252e167e17587508b1b03242da81af1791089615e82248aeb0cbc7278a4489bf0f0c001855309be1aea2b1d2f703fd0ac6177872905624daa2a9c0032355153e3e68edc88d700e40a4443d85a6239a20ec191068a58ba1add40317810796857908b091642420d2d09106b6422a0bed52902f9047e0d280c9085e4b3c08f8a76834b0324a5c897d0a9e07944ea8ad3083a06920f2c0c90c2e10bc3028659237a0ff40c5921508d6164420e843d105a1f4c55083b102d607922a7cc47019108ce98e823289f716e44be44eb81b2207a257c555095d10e60bf8454884b127c6cd4381887220ec22b42ef80064eb2174cbcd0dce3f72173c40b078a458c12b96b50f7e52ba06ec2ef01b9076e2e381da85bb05fc11d42db827a1454282872b07050afe27d8bf484d3007403b426784ce09a48808487222d09a624e848b21dd099e87090c109224332037c4f109fe2b92001c06f00063f0a037c66700063eec35a806f0f1d08960f88a4480df01bc333866b0d6a1e342a0840d07c5084638880ce80df199c33586b50f1a1504037866d0f1e52bc1f1418d831a3e620d3c2dd1bdd) (q (ReplayFast.packedGroup 6 0x45b49a082fd0349034e83481050216052451d8035002a03b410b81712682170411d855306b102d6082810b0b46066c0b28ccb03de005406982af056241a40aa9341047614ac108832b02e6591c05a432ba0d216fc0aa823b05fb154c91142118ba6069c0ed85d304210ac60cd810b055e07bc0698105002a332c2df85a302ca0ac4165945f0716145c11d85e92756057412b829307ce468420242cb8a521702158c19b055e07fc1588b3f239e1e3a158c29303360e8457a42af827a0b4ca2f8295034907be0068a7281a7042c66581050b46066c0b2916d002a05649a081ef01a64efc0ed82af03ea174c0678711034d0abe0798f0e83eb46a405a40d381a608ea0f7c13d05a60a54a2f81788337066c394804d19ae05e2089c2b102261702026c2b1009a4d9c089c729009a0ac406681f303ea335c11d8b8f05410136158819b0e52335c089897d019a0abc57782cb02f203340fe81f905fa2e3c1cf937f05364ce41ce825703de495402681612092419424e907285fb19bc39d87511aae4b62165c19b0562044c4be80cd055e335c394823b05962e3c0fd82a0859707fc1e480cd0e5208ec5c795750ec60a7411788c523f20b220f7c1ef1f410abe089897d0336033439482af171e01fc2419339012e0524165829c855f044c4be819b19ae1ca404b823a8227044c0cd85b10562168c3948cd7091605e4366806d02ca15e4a2684dd067a11f40a382e500020abca7c95f9065a52fc17e83b715a50bf67c38f8b093a3e0a157d2d915ce08a419541ef9f7e12747ea41138396335c0cd87250e5216c415884a30b8205e40e5847f176e04ac995931d013e00c42ee811303de551c17e92d91ac60a2c1b1845a822711fc0e58bb702263084478411388fe072c98e932b0ae230b414582af27560e4c089845a8947059415885a303361ca4366806d19ae05e419e848ba66e0ac2195c32b1f3912266c48d85093a362a0cdccd703351106826848b207d066e0cd91c10a5605e21d4d36f108208ea0cdd1c103361b9a195c76b1f410b0e3a5822921a10a46031844083371e3c29582b10b7e168c3668165292a066c148832b0bd601b460582c3028e14741cf80ab26fe13dc4be82e7030612241d48e9d093a3b2c3b58ec88753169c1d488368913060c0d682d98692169c76e42c3821611020cdd495081a14ac15885a30d9a0594b8c806d0912066c5c78483053a0a8400882c308865ab20cdc6cd00da0cf428682d92506066c73344898d9a01b40c3840d0562168c0b28e6100ba0e7c055932b067a4c7411987bf05ce32e492a854e890b406416f90da8563335c15880c688c34afc913443384163f142518f9c827f14ec09f432b85d62aaa17ace3f093a393216cc6e126961b0a158c7290c95089639491aa83ef1ca42c941eb8ab21a8a0d5c5c30b52188426285d107da1612048c0ab013a02440a1832108c102ae055809d028613e47cd40ab8286027406381430b26170c04b85bd019a1a3c04e80ab030e0dbc1b582950e4e14940ce40ab8286027406381ab288e02ac3a841ab8286188434d81aa833b0b4c2ba417b8b8607dc0ce8086829b0bd47b784e71ef102ae053847503d5029e0f586970286055c295800319ca0f24053858f0c0e164c10482070bbe1c9c0bd8583029a178415880ab2ca6254c21982d8814f342c066836b09820a540488085012e150400a80a704070b4c11241eb8b86050c310858516f607ac1e4863c83d7050c2e1817b0c42161c0f580e30403131c05b40e38cd6038a0fbc59b043246520d7c1ab0a5617a46be41ab8b8614ac2a98a7a807f0a8401f82a283531d446a08074819b050c2c986070b3606a425980cd0ae61a7a0d4c607019a15cc0a1812f03ee07ac2669357028621fa066c6070b36050c2c981a9096603340a181a904024d5c0d540cd835208040a182030c0e166c0d7859309660cac262848509121dec06644b38e52470404e852a8657160c11e42018c0e166c0d78143013a0a5c06341a98286181c2cd86a519ae5794352860723d20bac0bf859b19ae517c0a18209074608040d485930c42170c35484b30e521614373875706560f2c8fc8d13121a49541fe877f114220ccac388d28d4b050c2c986070b3604bc34fc7290cce470490e86ba8ae700f48f440a781d6029c8af44898d3e12242478572891341fc244908c8d473e6c7d484871f6d1a7e8479093090e4202066c0cd219242f424890d6819b0334875848b22150336243849d21f1032606680c88a8315040644107820e03222cec59d019114be29780c8868f0d1c06444fb89f6032234dccd10191144e28980c8829f053c064434b86960322293c5270191040608080c8859f0b3c064453d8a7a03220bbc1770191142e28580c885770aec064422d845a0322132c2650191022e04580c88b1f163c064469597de032217fc2ff01910e4e1c980c88347068c064468fa78e0322345cb4101911a2694080c886d70dac0644685a4b2032208ac1150191026604c80c88abb157406444cd899a032233cd4fb019119b65dc80c88cb31ee406440e381c6032232bcbe9019117362e680c88c43188406445bd8b7a032232ad4dd019115a62b480c8863f0c7c0644641985e0322180c301019118feb9280c88c772acc0644639934e032231bc92d019118d65e880c88c672f5c0644631aa4a) (ReplayFast.packedGroup 6 0x4fac57a871d0e363d1c134804700963cb425b8f28803f0464014897d049a01240dd811912fa048c3a882d91e9e007c1348ec9009612c476940498b4e051c091871d0e360a147a3821d1f7209a414685150092012c7ad4171828e052408c8029049a048c0b8818f06921c747a3821d04d214540258fa68377051c091871d1e8e0874134851500963b3a0c7c029049a3cfc0c78a9f06723a420c7c01d028e048c17185151ee2012c03b87af2386478c3a98eb1066a0fdc25e8eac82e3060c2f580d90e9622b2014c24d0b6604642c8870b0052063c0a4814709f6029415884b1097a0bac398872b0b7e168c2d8875104b612841b696fd07460f3413c838905ee05c400a82170a2206ec0af807915de30c46a08b1f04d906ee09181bb009609a47a3846f0d063d22134c01d19d21fbc13442b19812051a14cce99050b07647c3418f853213ec2c887511b4635041db86d31a8209b420f83ff154100a66c886b9005204640c181470292063c2df803509d6167c109870b02461cac28a851127e601e479f8c9f28b632a2014c70b049a048c0148d711d62007c75684b1097a3abc75a945b1e7e096e12d93f280531c2c1268123050a1cc425e80291ede007c7b94029824636dc6d984e70cba00a41c042859b2213ec2d8870b0232048c0e681d91ee63bdc7b6801f079a0e247b7836d28be096ea6c8b8a849b046412d81830b3e0c1412d8285013609343c742858232060c04d8149006a051c091818f2cae16fc38581190306167c61485150e4e144403c8b2d1a123514a2d8c5c84b713ec04d814904b60ac414288ce85630a1404d85b30232093457f8615028e183c30b8265014a070c68280ec850b0a1414cc5b12bad0a1604d8119028e14c430783cd07121ae41b6872b0a2a08ec9f980db1715096e04d85b302321b4c95f860e849b1d4408c897d0b662bfc7ed834904da0934298860f088a53cc0e1424d828e052461485a30b7e00d494a8aef1f76064c5fb8f1b00f21c5c2888f3a83b7174409c40ff84b603fc12681da84b703fc12d8de11bda1244700425b84b612ac249910084b7445c24c90ee843f0e3c21840ff843e096c07f8dec84b7087c24f8fba843f30a410f825b05620a640ee854100720ad49ce8284856b150426a859b289a07e2158cd4519d619ac67242999f3e0a6443e42afa2e61d4a14cc25b043e11f414c932320d207d48ff8ee9039a3cd214cd1ff050b0e0c88b425b843e374c700824d8cd6117c335933b03b9087e10f8dd3049a37e42538dec849b09342bd825b20d2183c0fa425b849a15c45968c29022909365968c2903f221f210fc4ab1f75082e2b8811483f3077408a803908ca19243228cef0a9907d64be814310f907be25f940283af017417441bf843e379425590f480f701ec056c0ad093e124c86241a9888241720d2d1070956379a0cbcfc509223eda015c5b9005618a411040ab8156065c6f3848f1be9065e254849721ed02ae88a8dff092643fa015c0c703d600ac038c6970a55014e27382848057031c2de85930e521a3c39385b103d604b409c802b0bea167c9c3811100a625f405580a70b1a0fbc03a8149035203141d180b1282a15da029c3450b261ca40298fb7084a3e6a029c5bd0b261c9c344868f00ba1a5c14a8d6b016610dc0ce402b8b262dec33485c30cb2066c39385b10e9a1d4439c80a70b1225f4033861f00560a54046829701de2e541d981bf002603b41a2819c80571c9c2e18b7b0cd21d3439c85890c3e019c2d88751014e25f4198819b0cb21c2c09c85db270e014ca808149020a4b04a4481d701da0a4c15a83451ebe00ac7a38da9093e3fda015c325024600ac12687f10fe6203c41e831b090a0b7c887913907ee37ea015c0710056373a0bec6930a5505c62da829d054622741414153841610cc25284ad1f35043e2c981cb0b8219e42cf810f136a0f5c0c88988821f164c0e585c10b8611c411085c308e20f5c0878191140a05a41148ecc821f2ac40b482291d29034e035886b0956198205ac05d02f102a605a8147028a146c01694630152000c1aa40a9816a051c2df851d028a02a4016819b01a603b4087809712f9043e28d814700ba16fc28e8145015200b400a81cb021e054c12d85c10af60cb464041538b7e2cfc165916b0af6070cb8c878e821f072c0878b3f0f1e458c0c1410f8396095c0c140d383360e8405a851b028e01742df851d028a02a4016801526fe16741638751153e07e40a895f912fa17041a48c810cf60d6c143839d156e2a741d383432112404c84d8be7215502d60b880b5044205e205ac0b505d64efa05ac0d3058e14ac34c8105022202d40b8810f0336054c0cb817d016204f4076821103ea00dc572829907460f1456989e7187905f60a481f1052a2b9415e80cb216e28520a9c0d30aa60b1c08280b502e206944be819b03b63f7409e8295052e134c1b1817d02a61dbc77841a5812e08840cd8149047608440fa84d3058e47dc076417181a6041408585bf0b46059428781712682085c2718811002a05cc0a18b8f13d619ca0b9c61912f905c606980b5020a168c0cd81650bda0aa4148864502e2003423182c701da0b6c0a441718b4605942f6810b075d034e08585bf0b46059406985e90bda05542fb851681a741a405a81050b7e168c0cd816501a600bc271813d03f2))) (q (ReplayFast.packedGroup 6 0xbbc13c40d5825616e45d89665123a07c40cd87230b9a1472042c103031901fe0a1807b014204640b2807f0b46021407f805d096a03548eb802d2af903fe042807f0b4607cc0a1807b0142046407f8311289e18ac9b985510aba015c3818b3f048903fe042811901fb033c0bc40d580ba4e4425a82b523ae184c36e845c81170e7c9d096472cb902160f7807f00f60464045937f02f2050c3b1946926fe04642df81fd03e60bbc09280852561022e0f78119028607f457781f3011600040bc828f073a0582045caef09360d4203fc1fd0232050c03f937f073e4e84155407f8232186c0f783b880f7025c0a4807b01aa04642cd814702ca050c03f85150dee16e42e584d50e56157c10b84fd0be605640ff81bf0792108203fc08b029201ec06c80d50232178c2cd814702ca050c38580fd289e0c0c140846509fa13d4101821d0b7e1cac178807f0b9655f42f9815503fe0f2420b81bb070a55d207ec11900f608ec067c61b05de1542045c11900f6178c2cd81470292050c44b964700fe186c088950309aa120c276822e80f7051c08c8143044208a4096827f05da19a45bd874d00fe044403d864f0e661d4408c8221028604b406781470292029401280fd0ada022c26586e901da069c07f8017006e1afc3438f470aae190c674427f85621d1408c8221028608a409680cf029200942b6872904fe03fc2f580d12a563d1c15c8a450586289a158c14302320884114812d0ada03f43a28119044208a40a38149014a1ca48fb8a8901d908961b580a083f343dc883849d218d06960d2849309563eaa004c59b03f222f4a6d8225001a00242fb42919f4e0e947dc42859bb212ac872427989aa16e44f5855084e33404995426f82d22602134c26f263a1712133c15f03c908462e6821084bb4a842a8425b807200f42ee4251add218aa119c59f0c2a103c6808232849b05ac2164243881a026c14a8297295e066c227422f8b72145a112c4f319ad080e01c84650c924974a33814702ca017cabe811483b313d42e1814702ca017c15f41a59b3a12446cb417183b206940b884931c11076688f90f7093237d20b8c4910349058e863849121c9033e0b180ce8207040c2438170817b1cac05440ad8a0a080a012c119028602f40968303015a009205ec0970179075e0eb9391044a076205ec0bd0232050c1ab40bd845e046405e822103fa050c1e4824d04762e3c2248242849b08bc08c80bd0a564704121c04715e908be08c81fd017a08840a18229025a02b40814229828e08ec21c8515044b066c395421d8b620a0205ec1fb2692050c05e41bf83fa04640a1823b171e0a720ddc765053a51f45c7872b0a46048c0df8f371dda451c70389e9200902b608c8487015a050c0dd809702e106ee229812d00fe15049c8872b074208a457240ad8232127424f845302ca050c09186cd00da06ec270859b043a05240a380ad025a2e3c031939109064d046dd8daf2cee380c33e86a105be056438b822f091209ac1ba805104e2214a056c21d0232127c243845304860bb405685551aed02b608c821d08a6090c17681bb093e121c0fd8dc308a608ec333861b044a1dbc0564243843a114c11d81bb0292036c458861a843b06ec08c845302860bca108c13d0d0907669d093910e5d06ee08c819b093a127c2298143012e382409685808353167c2d5418f8052063c2c0818f00521a5c29592fd0e59063e01485a302ca051c0c7869725861bdc0a1829112fa084c0c1853e831f00a4181818f090e040a0c7c303020605c624f8d9682c7058c243849f1b69058e6d984932079011e02381630742051c28a823b0052058c1d080470e16051c11082eb08ca4a84085802082c700a4023870b02fa14ac34b83030421011e3858029008e05c40b1818f052e154c29590971fba558cb9c418f9852099c1d0805d272206a4892416382e2011c6148029031e099c1d0805d2722058c0d4c5a302ca14320c7c171008e1c2c01482970aa605f42958fdd0d2e558c0c79053090e41120c7c71707aa1dbc8a64047808e05c601494030312090a065c1890b81011e0148751008e0e84065871d0e3232a48218163194e121c2d1814d20a1032e0148751008e0594065871b1f71053602e850d2721032e1d081a9194201749c881630b461432023c70b052e154c0be852b04ba1a5c06580470e2240d43b79062808f42643b791268053026c00e401f8ea20d246bd401d828e0524014824d0232007400f8183006a084c2cf8af5029a1c743878b131b7e011c6de414d9b6e2c8c3888df5008e37ba00fc24d005200740a6801f1b31053608c897d0b4e35ba00fc71d1b21007608c802912fa093400e82d70092007c0b884bd05260a6438e814c82e3046400e82d70092007c0a3802902e2096c11d4171823225f412684b10a2a0e840a6c5a70ea20b641a481371d9101260a38183030a0554ad2859f0bd616ea00fc01d023200a44be8e9103b23db414983790b4d007608c802912fa093400f8f3f009200742d38e90803b197c00e814702460b8c28a8f71009601dc3d791c323c60944367845706f212f47b74049803e05c40a38149023200a44be8183006a036457a804903a63dcc7b68f7d06f20a3446b814c809304642d993eb0ea23c72023c5bf0a2201e200fc171028e0524014824d0b660464091801f006a) (q (ReplayFast.packedGroup 6 0x4640c38fc280070f2c001844e8023102c07c40038796000c08c8091007e00ec0098059002207cc0814011807e02440018119079600ec00980590022019c12e923680cf00fc048800302320f2c00980590ac6049202cd44f260a2e3c25a829e802700ec00185bf0026004408c8091007e01140f9961700b20e7c26a85c50d3a234202cc003023203f401dc09100262bbc00183cb023200fc0e58187007601140f9808b062e154c0bc4045810a01c4095403b88da07bc0fa812480632dc450340218b720022009c3cb000604640088091007e113c04b8117099609e405440118006004430a81fb1a05004601080030232059400880130b3610a4048803f0c36467401884450076068c2a082a7289e0b4201dc6cd00da04541b080c1059e32aa018c59b2716242c16781a319560452010c3c10042000cabb951f04e607cc1cb40218852000c08c803f0a5605f434c91932a3d0046009800302320f1c00880208027000c08c8091007e004c01281b7045654540cd87510ec6011c29183492255004e0018119012200fc0c380132e0a1eac0228f72802700fc0018119030e03ac07b8e1a800702440018097014200fc577803b002600c4362840d11ce249c190891d0dce03ac5e685951c3a41ac183856a8063004c01f8003012e00ec49380910796113c57780a10ec60b241908059081a111c21588d50b2a41b4018913d19aa5014af78c87063a2412018c7150e2244d42598fdc8027000c1e5809700764e2c048844f00ce004c1908058802710a400183cb088e0f8417d8259271600ec048809715de028401f848d18aa06e48d7832110ca00c400940678006025c01d83cb27160244227832104e601663b1805880770c8401d80910006025c1e58aef014257bc0758437081a468c3628763008a321c06e93a1207100ee04883cb089e2bbc01d819b280a019c2748e1c80cf02440018097014203da01dc09d0005004e075807a8007004c00183c129265c341048199040d000e00182ad0796004c0488209040e00f40a88067115e0722009c12f000700fc009803b01320f04104848d0d3214ac09c84c7000600f42e84099802600ec048833a8077024401f85530372333c2638209007a076a009c0910026333c3b18209040e0e543d394930075004e06a8593012200fc1e5820706420264373938b0f4e004a04cc0d501220f2c1038067041205442c9809915de03643629493091a1034113828923f201ee2ca807a81b302440e491cd0025035634b803f0a550246048803f01aa050c0d740d5879602740a180d4812302441e581430642050c2b081431a91026604c802a8187166c33c409382aa3f2493280350b89004e08c80990142004c2f385b5085618a4223840d01d6016404991f880b316c4061401380b204648d18013041205440e480670bad016608c805900ce03648d181c902a218b206cc0990232179ca2c813a80b3026408c905f0bae22bc2f340138386026408c8059190e004c09084bb0bad03462a385c0819b15242e040b98b8200aa032c0b70b6600a4032803908ce174406c84f501de02e40e183bb06ba099205cc5b5020e0fc40a3823f190a0f941b3847b06c90196322825f18ce0a741dd8065069a070a05bc5c10af608ec0ec94668147367405185b10871028e05b81830426167c0a48147147616e409c80a30052143c16e40b78292029c151829d079a0e2430640a7918a00a40978c9b1715028e27d80a303061832051c59f01a2309c03c860c80eb00fc4be406999c2230201fc03f00d20d2c569403f80ea283c05380690232027435c80a3078600fc09740a780d2029c35c809d01460464097803f0792058455c8be5154101d603a94691072029e03a8aee814701a408c809d0dad01ee16980a680d301a403d80cd0b2602e407f80b7055a1ca431191f923ca028a07fc29701fd02e603d859300ea044c080839f06421934322869d0172066c60241138b261bdc17785e0820301d403d812f064221f2034c07500d204045c7811323ca11ac14f803306660e7a089c07b0641040603d80cd0202166c9b985510e4a182a080c11d00d1028e01580a3087901a603a807b00560284066810100561714098812f073e1934322869d022603dc03482f5094e0dbc7204113980a044c397413195de4e8437b837f0b8a00ac0cd9665123a13a4727411d80f601d408e8b93043d0476156803308c619d40dc823c820301ec0f540cd80f6033207fc1010902065a066c0cd01fe147c1909466820312547d440ff81fe00b49ce81010b3607dc3cc85a8820303fc0168075005602845d8843702ed03fe03a80cd02020ab407f8592820302dc2cc82ac819b01d401580a1064200ac5d8848322fa1914ad8812f086e00b40bb40758b86050c31480751a9628fc8ff814302ae117c1f680d6814f0cbc4734075828601d4048812e80eb050c318860706d6352c01580a70ea203342c981eb05de160c9c38091068e01d419281012cb64952066c1430b26050c6a5802b01221d4403a9255019a15041b5811d05de47e42f08d2301d604c40b740d5841201fe23a82ad098e00f4071407b80fe050c03d80a10232072c06a8085020647fc092c1a50521040e067862b0aa206947dc83a523a103560b285b901aa07d4004861b183a2c1c2558c2516b609e206ac12b22fa1bdc06a861b01ff) (ReplayFast.packedGroup 6 0xd4c1a78f470cb6094c3328663223612f4868402bab661caa012c0210056009402880330102168c0b2805305ca085c066814d022a00ec09681d7015100ee028803302ca014c1728217004200ac0668115033625f42d1804f0be6136c012838b028a05349bf808d0af6018c07680a90e560a3c14a829726d62cfc13e88db048600ec06280011842016452a8b0d133900ee010802b00c60144019816500a60b9410b80cd022a066c04080250af602342d1838b028a03b40a680a90e560a54165818306620a5c147870b024630847c68f6d00763d02031c0510066059402982e5042e008401580cd022a066c2d1804f0be6136c012814d26fe02040ba8751015257e49b5872a80a7014401981650056168c012804f0432041426e814d0a390146012802b00420144109859f02ca0e2c0a34051804a051c031816500560084028859b000a0e2a028c051004a051c28a802b00a60c140cd80bc80a701440a4802b0042168c05b801280a300940a381650056014c15485a300a1014e012812d028e018c0c4802b0292008466586e502e50146012802b2586004a01dc65f05720c6c94c824e804b014c028852b004a47040be803b0a36029414a813d01590096029802500a1014e01d8179014a01f402980a5052a01f4394803b0159029601d808480fb00cc01d856c80a704f4b64405182f200ee01d8220809f00842e180b8807700ac01080ca8067164c7e180330972084401984bf09863f647138fa501f23e02019c013015600cc2298fc3090e01440fc40339f86004c055803b0066058a01dc033002602ac7e180c300a6048c863904b1cf2013c069826b10a645c4916803b014a156c2be84730d1a43a201dc52b052e154c34c803b21d201f480e40d38e161c5c0be90e68187004c7e180ab004213845c990c70b82156c2be90e9052e00ec147901d06e22652055c0210af602e2029c013160600842e085cd04ee0f42028c4530b26130c1dc403ba122121c8454013815600ec4be80510156004c7868593077206d402e829726563e540e78ea680a302ac78681230186014c28a813d01a61c2c3978295051e3e047f28f6b1c4e3d4c02882b71149034e061801301a5014e05580c30026014c069c0710369014e0da853d0e16048c14a828f0e463e947e18f6b1fbe39a47c080531ea5030e1dc80138156004c019c0330b8611c4a014033813200aa009c0ab0026034c055803310ee027cb74805b02020a5c07f8107018603ec08440c3a0d2030c9a340fb815621dc0a78aef01aa1d2407d818681ff02ac01988770cea03fc2314109a1ee441c25390fe820f041c7ff8ed5203e39ec884910702124162083c10709223a04770902b225a3d1c8338109855e4d4a083d1491d0a40c48038eef20ea1d4c3489420820302ac019809f00b6034c260829a81ff094405540fb815600cc07d40d38156479401980d301f721dc12840d3802602aa068c0fb1e1902ae05580d10d5205c46d380090d52059425284ab21aa34c407f800901a503fe10585c081a303fc70480d123fe112c6ec40d181fe38240558b3b1bea059408085810cd60342080c0ab0b36002408040ff9f8603fc083849f1f49041e24980ab02ca19ac8ff81071a2e03460048551022a05f40688c62820f00248ff859b02030df42d540ff893e02ac004828501fe034e4be906901a503fe05580090b82353c0b88165041502ae055837f01fe0404083911f09523822083c4ad094e37d2080c0ab06fe03fc2288dfe81ff03fc2e185a50b3647fa07fc60b08d503f6001897c81cb00d4b5580e481f31c7c09a81a0805b0034016839281cf170c2d9868a81bb1fe42fc40d98132147a06acaef007e03644be80d5014a11a427780dd0b82147c14a822d00ae4c7409c927f0e46067206ec0d52806036606a80a508d200fc2dc92b300ae5ba4019826881ab11a406a80cf08d2036404c820081b347fc06ac46901320ab2060c16b02da24aa052c03f017102762d3897c813300242e04005842e0014b3b83f4812f0d140f34061950a01844f8841f02460edc4ab803f0012089454f89ad10c62a4c3c7860a80c32a141db83ad12ae51a453f40478c4a16c4001895703060934753401d881a10dc00e85b1014a039caf79439007200d401b938b0632022c8e08091292a026404b83f303c219bc26f81df18610076227801d07be0f9c226401d803a102c206888f1d4e0c142cf8003049a25f200ec061060a167c21b800312fa029404e80eb01da1b9401c8037089a109c960801d0dce0db40878efb1dfe127c6bf401d8006164c4be8677078a19cc00e818f008e0b64396851501090276182859f086e5324a1c810b29ca11341f4809d02fe517c168409d889a109c182859f0bb20272050c57b038502762c98003078a060c0ae81c30cae15ec0424061860a167c21b80a500c20274aec80eb01da08ac01c84132b860a0a04ec4272d1e0faa04cc1092c56030204bc109085258ac09940918b720ea2045c3d30b6d01eea4d82d280db10346894067ab5a4ca2012c17d0aa1008603380098232002401f817d00e215448ff803b00890026010811902ca00ec0a18125025621f42dc8009183a12ac5834021823200fc0b2803b02863ee40128187184a0494010812a80cf00fc001865480b30dcc1b88ef48077000c01f878f0027025c30d803f0b26)))) (q (q (ReplayFast.packedGroup 6 0xce09280330109001e1b4895115a6014c03a80070b3e189c2dc80730b3e16a42c883ad083601548ae82552b762ccc416815f0fa6079420e809707ba4ab450740558b72167c2d5863503362b9c006803f09fe07c46cc8f872c22009c14b80b4800f16e45698053075a106c02c805515a6014c03a83ad0b6601cc75295bb105a1f4c04b8375032a001c6cc8f8705163d72003c5b90b6601cc03185a302ca00fc27f8ae709aa392c00387270e52033c99081dd0a82187401240078b66059438580650ed6001c24e807700d2303ca268f8480ef16cc0b28b07289a0492034c28b1ece4b4c7ac40659f1636741458f6080c716e42d5859b1f8613fc573405595a6014c1d6841b06d2018c00085790b6616441f68ea5054a0152031c5b900b318a4573885113a90156092923702f1014e00689288083003402080691239009e006802680a30cc412687510006060c9da404f88160832025c5b3020500ee006862b09aa166c2dc81cb175a11fc03984f100764c745908b232a822244725857f01be024c0e8403b801a184c315869d09aa166c283850316ae1e2443b8b81160e151c0434037818209ba019c25b01c500ae2d9958e8053167c84f4027833e027a012c0390de100862d980b280370edc21f882f105a212c3e987a50b5a01cc27884d703d212bc3c240178c22064c2d081690bfe091c1e780dd2df21dbc11140159b3e139c6ca400d801a006c00b80150066164c7e1814708aa0154028872324fd0056006801b004a168c00a809b025d005601286b9002d003600b80250d7216e42d4803b002e0094313801b0042014c4be8083002a003404781c104f605240138029005600dc01a872b0a9a14fc96c85f3184e182402c403b8b72009408284dd1a36051a00ac025002a026c014c01b004a051c28784c8802b00940418015042e005c2dc85a90c4e014c014822f0e5612e423b8149007603b40ba8aef009e194c32385b90b52009411784b90292029c00b872b00a64b6401584772a0216ac2d8802112fa020c025836d07f2028c14183a30712016403c8c311a8209b495b916880b3005c00d870b004225f40128123042a19fc2808885109a101c7cc8e990aaa3efa027c5b90b52009411784b90292029c00b872b00a611dc01d92d90056085c010897d170219442f980790d7a0564051801b002e1c2c010897d004a182410a867f0a021bcc440403b842e53e436d86d506ed00a6012801b0136009e01281470a2a132200dc01700a600942dc808305d6517c93d84670cd655f4338872b003616a425f8029028e05242ce81050a220054076952726c252ca00dc01705d6014c012846704c219ac2ed85a3003611d428982bb037a06aa00dc01705d6014c23386490c8a1d7c13085a30cd649ec06b4017802e00942d984750c76144c28586210b7a00ec9ff82bb0222023c0de92e2802f0084029897d0b72006c01981a9028e05240828017004e1b9407681c101a1009e01285b900a600cc0d48149028e04140278111060a177c30b85cd0b2600844be8083009601640c1802901a20b3416280270385016662d8257077629e48e5822e809f009414e8037009e029a00bc053003600cc2c98025096e12f400b809100ab369c7c08fa5026e3f7a00dc78f0042014c02580550386006cb8c86e680370094025802100aa070ca4980590052006c1df81b280ab009404d805900a60094010814702920154031817f0dce022c04881ad096e04fc173818280c7018ca4983d880c700940108183005204fa02ac05900aa1d44a49853280b3014c01280830b72167c2f5865902ea1b9c0144055804214cca498183013a1512029c0250b72020c2cd80050c520bfc23882632cee014c0a3811100aa12c425b84772a060b1402c957300c605640ad875f0f1e019414e82a10892110c19f4065a3965a3c1df839a80c7009402a84770b3616e431484b12a06020c00282632cee0164ab98053028e12dc0888471022a0f941b3878f29e64a7a02cc7870a96045202ac5b9004a18a402981470222020c2cd82632cee036c26a8471000a08bc02a845900b21bfc37d8c63243e1b4202cc5b9004a18a42cd826308e2036c041967700a6051c08884d5045e01540bf8029097a1e3c07996a880ab166ca8184c90e4a4b6c5dd86c12bf21722029c275004901460198025096212dc22a404f997a03b2025c02501361b4a01dc03b055a0804335804b05d61742025c04f0096189c012404b804a012c01092bf1b49013e0a382ad040219ac0128a5d1702106402f80050229012e100802506020bac6d240499232015201dc62127fd005e00b8d990037026c01240179f4e0084035803b0036052400b8049047605fc0324049851a0a4c7ae869100960094091968b0a41005e00b8efe8037005c77f803b00d60ab47d38025003601242cd8ba68093009401085c70c4e070a00dc0af06d20e3400d82932d15006e091801b20421424814401b80960094091801a807700844be80171dfe01ac0a3814914760a6200bc017009e074c7c3401ba8e24be200bc03b002e5a2c00d806b00423a641a78048807700ec027c02112f900ee0ea8fb700d605240e68fa71d3202c401285b30096048c03b87af23c6008401a803b00520614366817f118a2bbc0a58c1b183e3e647a385670aca0c2c2fe879d09a2208a01dc0250662) (q (ReplayFast.packedGroup 6 0x2ac0848ac4803300cc95f806502a200a200ac01d0c2216840af8015001a064c2ad8033046a105401581c3257e4a8c5d7847900be1a1428d85ef09b6006405280d708ce0cda015ceff01562b145588109084e111c6bf8297070d00762cf862715dd005e001803312f9004e001803312fa02a407d8003006608d403980130ab6064c6cc810f1dfd004e0548345000a041c34c80710216154403980fb000600740158017002500ae039899500920644211841d016608da00ec0711f4d005e01986150bf6363c0348f5e8007000c4ea401380e6005c016807d0025005e03e8da6801b0edc0438596801301cc0f4400589ae03ec7dc4003800a086c001800d00120264190800c80130c840b284d50b362e6c0048017008a040c23f944d00a62c1c60e80250171005e2cd80ff26e60c442e2400d8436029c07b806f1c35000e002821b0006003403180a6801b000c02c8aef0006003400181dd0c2228dc10d820f003a005c0208ac50156386a00ec0830c0202bc05e8e1b169238843ef84e50ba9005e20f80d1148a17fc066400d80c60282001c01d000607742e280cb0aa212c4190400381fa00ac08d8a4f0116000c10d800d02d2005c2d68aef0b663aca015c01d0006086c11a80e715de0404a37401d95ce02bc10d80a7014203ac7288e490156046a002c03b000a0154573800312fa086c11a80af003a005c57785b308ea02a406f80ab017e386a00ec601000625f410d8235003a2bbc0c985a10fc22dcc550401d81b610a4153840d000611d400e802b05f22f0c73983fa803b0a9c20680e1003a03a416a80a280ab00ec02b8055158a02ac03e8fc280ab015c04040058076001402b8ad2800b000c4be840d043600148f28027020a01ea013c07300de3662002c045000625f41a2840d00de086c11a8105000a05e402e8027013e066c4a78d0500aa02dc06e4005852a001202ac23500aa004a02bc43500fa107c586897d0c82002421a807d09f23f3a01dc61b007601f2029c62b0642011406184fd00a60ad201dc0fd0152103400182350076005c577403b8b36189c03980fb1b3200ec02b80b7129e027a029cb0700e625f201dc03b00a5006e00d8052801b00340724005800a01b203dc00500f5019e0068066821f0034230401d801a0072038c00500e104360068232803f001400f410b800a05f2084c20500a5041e002852a80f316e403c4105801a3b02037c00500de014a080c00d0a7103de00680f681ff003420040fb89e2014a039c07300a503e6006932881eb00142d340f3800a1952076c00509a503ae00283e281d316e49b740e1801a0c6206fc0051f450376093805281b707b402940d7800a4a8206ac00d23d9034e00695ee81a3218c02940cf801a0602066cb4300a5032e002929c818f003466d40c5a3f2014a061d66500a502fe0069438817b236402940bb800a1efa05ccaf700a502de0069256816b003493a409f801a027a059c0f500a502be05d8052815b04a402940ab8a5a014a054c00515e9029e00680ea814b001438440a3800a1b82050c0050dcd027600680e88137001455b4097800a2832049c00513ed02460028a9e811f00144e9408d800a2612045c31300a5021e18a8052810b0c340294083800a2b92040c005159d01f6002878e8033084c00c407780ca1772016c053001a0504016922680eb40240294069801a001413882e72c2100668c2801880c716e4002859b0f1e16aa025c00912f9002e00685b905fe1354190806300165ba431988d10a2a012a031c5b9000a003426a859b0a3215a4aa085710c3a4dcc2f880e100c501960068854808b001402240638b3605ea030c0050c7d0166002862e80ab0024050404d8b662ce2023c5b3257500fe39c945480670034112401588460b02003c00d00ba4c72002c00515a616e40298007007e18142d8863907460f142d585930bea167c2c8818312fa26cc02c8a7e800b00fc4be80690ea2015401f80050b3e15dc0c1824d1d4500162dc805300d201843a8804700ca559c02a803f0b5616a4313807300ea275400a83fd082a01342ee80630066366403b80050219018e00680650c4e011c01f80632c2101de6c68b8b052604aa026c00d0b221d440af827105c200d61368da2802b003401f81e50c0609c401a80331b3200140269463002a2b9a03ac05300ca01a403a8061886a0ec40304069808e01941dd8069076e01d6313804700a63e1c27f8ae700c716e431380630b5101a605f85b30b5a08c2032caef076e01544ea8065141e45a450983fd04cd0196023805513aa014c34a866d149e0c3c08f40558b72011c02a807500ca16cc57785af0b16062cb838a0e80cb011c03a83b7043600fc0328aef0b423e241dd818302d23a6a032c04700aa01d41db85ad0c420c247c440558b72011c029821b007e015403285a90c5202fc4be8183068a3a6c1de8fb680cb100c029803f12fa0edc2c8807328ad018eab380050b72003401f81030c564da4381930c800b166c0b2803f0ae2021c30e800480ab2bbc27480990b7203543148fa9022621f406340479572001e2dc800d000e16c430285ab0cee00fc2cf83c50306133c2dc803f000e16c42d5897d0c0a167c1e281830b2616442fa83a300aa011c02cc16706820aca02ac5b9000e16c42d58605078a00fc4be859f030619dc2bb837b1d45) (ReplayFast.packedGroup 5 0x14d400181cb00161ef4008800d047615ec0a940118012072c007d4930389002e0048535000b072c0c1400380060014010800b0006001404a81cb01de3f24026400b8002000c00285b300260224004800b0396003c00c840b009e0eac1e28363129a0f9c19391dd04ae0a541438043047a022c042889505f6275a002c001002600240058011002e09b475180010012004c0058011002e001421d401788160eac00340118012004c002800b03962ebc00b8183081600440034017802600240e583c5000a060a008c32306be4baa007c0010012185400985ad0016072c13680371dc9002e0058003001e2dec39b965f0a5d003e004800b0ec61cdc3a8800f160a4baa007c00900161d4420587630e6e004c1c88baf071a3552005c0130012072c0058007084e003c1ed8baf06520efc1cc828704821d42007c0090026002c00397110ea1002e00580030b66312c00980030396092c023400b8012109c8b08750800f220c0008030800b00045a687c715dd000e0e580130012000c30a85fb0a6e04340b2916316e603e400383c507ce003c02d8011000a0a6c06c825700160272002c29501da5ad2001c0010026006400b81cb00ce000c1d18005020e0a54b23836313e1000e0008013002e072c03389870002004c1a2806b001205a4a2b800308121f4455089e30f8a0f1465180b1244900660008013012d005e00081cb00ce004c0048331076a03043a587511d7e0a5c1df8eeb09ae023445580928027002429a8051001210ac8b18aa08013000400480630032025c00080870026280a00ac54112761542004c01500120284075807d1fbd0026064800913a900560318009002e00640478087002a016400d40198012005c4de4015802a10bc45193b7036200643a880bb08221a0400b81cb019e356a00cc8a3002e072c00c841107760c8cad588028033005c0e58183001215dc4e48ea301ea02ac5e74015802a005e2cf8060802b002426c8882802702ac7b9400d80e2042c011400980122b4c1db80871981002604083b7001a0024048400d99fa162c586818b083601d42b7809a801333cc5864003868a0022000c0a90006167c0098017003a0034182800127ae01f2000c0330dd6167c26a85e5032616842ad8213046a057c00a8bdb022a01e42a18155007e5444a6085271e12000423c87cf0ede314c77e4015a54645b423c862a801b00742ad8033046a0054006824900ed003600681930c2a0c7c3a88d411e11005600e81930b42156c2cf823502be005400c802900d600bc0f187cf22ce08e407881391dfe12e405686851c1a137404e4029846a00742ad80150032064c0068eff1afe))) (q (ReplayFast.packedGroup 3 0x4edc8d18003000a173c00086150396031406980b500720714100812f0c6e01c2000c009084e001430a80030002468cb0b956703624edc005800d038e026406280c7004a029c15184b7002900361df800880175c6400440018012524c0058009077e00040028e928003000400480050c2a10ea005c009292600041da89f0800b00140398003001605940228d99160e4bdc01e94db20d20ad40d2400b800a01cc1a280031b350016001800d0012002c0029493000d001600480050212000400580030ea200d2005c009039614d40c180092c2e05448d1805f0396003c0058003001b16cc03f400b8012585c0a891a300be) (q (ReplayFast.packedGroup 2 0xc0068009000e007a004c00d01ea001e00492f5000d003600480072c2e002c2bd80730006135c07d80231bd60bbc6fa4007801a002c00180070b6601cc0b28045160e00e4071817f004e0ad409240078002001a006c0030189002e00480050c2a00040e5800b0006173c19080d50189002e19080090856) (ReplayFast.packedGroup 1 0x301e60004025400381fa000600580030b662bbc00088388007002c04c8073000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37574 : (runProg 6 (evenMask 217) (s37574,get4 s37574 0) p37574).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit003356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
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
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.pinC 28 0 (by decide))
  have Z1467 := (m.pinC 28 1 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30] (by decide))
  have Z1469 := (m.upC 28 0 [29, 24] (by decide))
  have Z1470 := (m.upC 28 0 [29, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 60] (by decide))
  have Z1473 := (m.upC 28 0 [30, 24] (by decide))
  have Z1474 := (m.upC 28 0 [30, 20] (by decide))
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
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2302 := (m.upC 44 0 [46, 40] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2304 := (m.upC 44 0 [46, 60] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2423 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [12, 60] 1 0 (by decide))
  have Z5907 := (m.poolC false [23] [12, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [12] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [12] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [12] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [12] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [12] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [12] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [12] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 27] [12] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [12] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [12] 1 0 (by decide))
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
  have Z6030 := (m.poolC false [5, 6] [12] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [12] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [12] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [12] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [12] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [12] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [12] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 27] [12] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [12] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [12] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [12] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [12] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [12] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 53] [12] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [12] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [12] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [12] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 58] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [12] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [12] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [12] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [12] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [12] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [12] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 27] [12] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [12] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [12] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [12] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 43] [12] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [12] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [12] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [12] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [12] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [12] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [12] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [12] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [12] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 27] [12] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [12] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [12] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [12] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 43] [12] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [12] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [12] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [60] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [12] 1 0 (by decide))
  have Z6234 := (m.poolC false [10, 15] [12] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [12] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [12] 1 0 (by decide))
  have Z6246 := (m.poolC false [10, 23] [12] 1 0 (by decide))
  have Z6248 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [10, 33] [12] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [12] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 39] [12] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [12] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [10, 53] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [12] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [12] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [12] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [12] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [12] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [12] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 33] [12] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [12] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [12] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [12] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 51] [12] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 53] [12] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 53] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 54] [12] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 57] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 58] [12] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 58] [12] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 58] [60] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 58] [60] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [12] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [12] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [12] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 27] [12] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [12] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [12] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 43] [12] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [12] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 53] [12] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [12] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [12] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 58] [12] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 58] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 63] [12] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [12] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 33] [12] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [12] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 39] [12] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 43] [12] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [12] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [12] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [12] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [12] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 63] [12] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [12] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [12] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [12] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 51] [12] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 53] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 54] [12] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 57] [12] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 57] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 58] [12] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 58] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 33] [12] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 33] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 34] [12] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 39] [12] 1 0 (by decide))
  have Z6504 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 43] [12] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [27, 53] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [27, 54] [12] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 57] [12] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 57] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [27, 58] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [12] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [12] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [12] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 43] [12] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 51] [12] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 54] [12] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 57] [12] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 57] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 58] [12] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [12] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [12] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [12] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [12] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [12] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 57] [12] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 57] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [12] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [12] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [39, 43] [12] 1 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 51] [12] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [39, 53] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 54] [12] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 57] [12] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 57] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 58] [12] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 58] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [12] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [43, 51] [12] 1 0 (by decide))
  have Z6632 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [43, 53] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [43, 54] [12] 1 0 (by decide))
  have Z6640 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [43, 57] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [43, 58] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [43, 63] [12] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [12] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 63] [12] 1 0 (by decide))
  have Z6676 := (m.poolC false [53, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [54, 57] [12] 1 0 (by decide))
  have Z6692 := (m.poolC false [54, 57] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [54, 58] [12] 1 0 (by decide))
  have Z6696 := (m.poolC false [54, 58] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [57, 63] [12] 1 0 (by decide))
  have Z6708 := (m.poolC false [57, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 63] [12] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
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
  have Z6865 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 27, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 15, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 15, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 15, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 23, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 23, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 27, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 39, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 43, 58] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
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
  have Z7448 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 58, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 58] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 58] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 39, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 43, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 39, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 43, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 58, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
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
  have Z7750 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 54, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 57, 58] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 63] [] 0 0 (by decide))
  intro h16 h60 h62 h63 h64 h80 h84 h88 h103 h104 h106 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u29 := Z1466
  have u93 := Z1467
  have u39 := (R u103 Z1977 103)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4729 u62 62) u63 63) u126 126) u127 127)
  have u81 := (R (R (R (R Z4730 u62 62) u63 63) u126 126) u127 127)
  have u33 := (R (R (R (R Z4731 u62 62) u63 63) u126 126) u127 127)
  have u97 := (R (R (R (R Z4732 u62 62) u63 63) u126 126) u127 127)
  have u42 := (R (R (R (R (R Z5852 u62 62) u63 63) u106 106) u126 126) u127 127)
  have good : Claims4 f s37574 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3527,Z7547,(R u1 Z3 1)⟩,⟨(R Z613 u80 80),(R (R Z5276 u63 63) u127 127),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u29 Z1502 29),Z6288,(R u29 Z1502 29),(R u29 Z1502 29)⟩,⟨(R u45 Z2338 45),Z6869,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u84 Z173 84),Z3793,Z7690,(R u84 Z173 84)⟩,⟨Z982,(R (R Z5597 u63 63) u127 127),Z982,Z982⟩,⟨Z1811,Z6424,Z1811,Z1811⟩,⟨(R u49 Z2577 49),(R (R Z7151 u64 64) u104 104),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨Z328,Z4839,Z7782,Z328⟩,⟨(R Z1199 u88 88),Z5962,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R Z1971 u104 104),Z6574,(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z2820,(R (R Z7300 u16 16) u80 80),Z2820,Z2820⟩⟩,⟨⟨(R Z507 u106 106),Z5060,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1389,Z6108,Z1389,Z1389⟩,⟨Z2231,Z6766,Z2231,Z2231⟩,⟨(R (R u60 Z3075 60) u64 64),(R (R (R (R Z7433 u16 16) u64 64) u80 80) u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,(R Z7605 u104 104),(R u1 Z40 1)⟩,⟨(R Z694 u16 16),Z5433,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u29 Z1564 29),(R (R (R Z6320 u16 16) u80 80) u104 104),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2446,(R (R Z6941 u16 16) u80 80),Z2446,Z2446⟩⟩,⟨⟨Z194,Z3864,Z7715,Z194⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R (R (R Z5652 u62 62) u63 63) u126 126) u127 127),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1832,(R (R Z6462 u88 88) u104 104),Z1832,Z1832⟩,⟨(R u113 Z2615 113),(R (R Z7198 u16 16) u80 80),(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z347,(R (R Z4893 u63 63) u127 127),(R Z7808 u104 104),Z347⟩,⟨(R u29 Z1255 29),(R Z5998 u104 104),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨(R u103 Z2029 103),(R Z6608 u104 104),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R Z2864 u64 64),Z7343,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z541,Z5105,Z541,Z541⟩,⟨Z1412,Z6146,Z1412,Z1412⟩,⟨(R u60 Z2252 60),(R (R Z6789 u16 16) u80 80),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3325,(R (R Z7450 u16 16) u80 80),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3642,(R Z7645 u88 88),Z87⟩,⟨(R Z771 u80 80),Z5477,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R (R Z1632 u16 16) u64 64),Z6352,(R (R Z1632 u16 16) u64 64),(R (R Z1632 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),Z6995,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z269,Z4757,Z7736,Z269⟩,⟨Z1119,(R (R Z5716 u63 63) u127 127),Z1119,Z1119⟩,⟨Z1860,(R Z6502 u104 104),Z1860,Z1860⟩,⟨(R u113 Z2708 113),(R Z7247 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4962,Z7833,(R (R Z401 u80 80) u104 104)⟩,⟨Z1336,Z6034,Z1336,Z1336⟩,⟨Z2056,Z6648,Z2056,Z2056⟩,⟨(R u113 Z2939 113),(R (R Z7400 u16 16) u80 80),(R u113 Z2939 113),(R u113 Z2939 113)⟩⟩,⟨⟨Z560,Z5148,Z560,Z560⟩,⟨Z1445,Z6194,Z1445,Z1445⟩,⟨(R (R Z2292 u106 106) u124 124),Z6829,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3393,(R (R (R Z7466 u16 16) u80 80) u104 104),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3719,(R (R Z7663 u88 88) u104 104),(R u65 Z126 65)⟩,⟨Z926,(R (R Z5531 u63 63) u127 127),Z926,Z926⟩,⟨(R (R Z1760 u97 97) u106 106),Z6388,(R (R Z1760 u97 97) u106 106),(R (R Z1760 u97 97) u106 106)⟩,⟨(R u49 Z2530 49),(R (R (R Z7074 u16 16) u80 80) u104 104),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z292,Z4804,Z7754,Z292⟩,⟨Z1158,(R (R Z5805 u62 62) u126 126),Z1158,Z1158⟩,⟨Z1924,(R Z6540 u104 104),Z1924,Z1924⟩,⟨(R Z2781 u126 126),(R (R Z7271 u64 64) u104 104),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z460,Z5006,Z460,Z460⟩,⟨Z1356,Z6068,Z1356,Z1356⟩,⟨Z2198,(R Z6708 u64 64),Z2198,Z2198⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7417 u16 16) u80 80),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R Z586 u16 16),Z5218,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u93 Z1486 93),(R Z6246 u88 88),(R u93 Z1486 93),(R u93 Z1486 93)⟩,⟨(R u109 Z2318 109),Z6851,(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3460,(R (R Z7483 u16 16) u80 80),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3540,(R Z7567 u88 88),(R u65 Z19 65)⟩,⟨(R Z617 u80 80),(R (R Z5305 u62 62) u126 126),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u29 Z1508 29),(R (R Z6300 u16 16) u80 80),(R u29 Z1508 29),(R u29 Z1508 29)⟩,⟨(R (R Z2381 u106 106) u126 126),(R Z6873 u64 64),(R (R Z2381 u106 106) u126 126),(R (R Z2381 u106 106) u126 126)⟩⟩,⟨⟨(R u84 Z177 84),Z3800,Z7694,(R u84 Z177 84)⟩,⟨(R u84 Z1019 84),Z5608,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1820,Z6434,Z1820,Z1820⟩,⟨(R u49 Z2587 49),(R Z7176 u88 88),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z332,Z4850,(R Z7795 u64 64),Z332⟩,⟨Z1209,(R (R Z5972 u16 16) u80 80),Z1209,Z1209⟩,⟨Z1975,Z6584,Z1975,Z1975⟩,⟨(R Z2835 u127 127),(R (R Z7304 u16 16) u80 80),(R Z2835 u127 127),(R Z2835 u127 127)⟩⟩,⟨⟨(R Z511 u106 106),(R (R Z5072 u63 63) u127 127),(R Z511 u106 106),(R Z511 u106 106)⟩,⟨Z1394,Z6118,Z1394,Z1394⟩,⟨Z2238,(R Z6771 u104 104),Z2238,Z2238⟩,⟨(R u109 (R u93 Z3151 93) 109),(R (R Z7437 u16 16) u80 80),(R u109 (R u93 Z3151 93) 109),(R u109 (R u93 Z3151 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R Z7610 u104 104),(R u1 Z44 1)⟩,⟨Z715,(R (R Z5442 u63 63) u127 127),Z715,Z715⟩,⟨(R u93 Z1581 93),(R (R Z6330 u16 16) u80 80),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2459 u16 16) u64 64),Z6950,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z227 65),Z3881,Z7719,(R u65 Z227 65)⟩,⟨(R u93 Z1076 93),Z5667,(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z1836,(R Z6472 u88 88),Z1836,Z1836⟩,⟨Z2628,(R Z7219 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z357,(R (R (R (R Z4903 u62 62) u63 63) u126 126) u127 127),(R Z7813 u104 104),Z357⟩,⟨(R u93 Z1292 93),Z6006,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨Z2044,(R Z6618 u104 104),Z2044,Z2044⟩,⟨Z2877,(R Z7362 u104 104),Z2877,Z2877⟩⟩,⟨⟨Z545,Z5118,Z545,Z545⟩,⟨(R u60 Z1417 60),Z6156,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u60 (R u42 Z2256 42) 60),Z6799,(R u60 (R u42 Z2256 42) 60),(R u60 (R u42 Z2256 42) 60)⟩,⟨Z3337,(R (R Z7454 u16 16) u80 80),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3651,(R Z7650 u88 88),(R u1 Z91 1)⟩,⟨Z776,(R (R Z5498 u63 63) u127 127),Z776,Z776⟩,⟨(R Z1654 u88 88),Z6360,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2508 113),(R Z7011 u104 104),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z277,(R (R Z4767 u63 63) u127 127),(R Z7741 u104 104),Z277⟩,⟨Z1139,(R (R Z5742 u63 63) u127 127),Z1139,Z1139⟩,⟨(R Z1867 u104 104),Z6512,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2720 113),Z7254,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R Z405 u80 80) u88 88) u104 104),Z4969,(R Z7841 u64 64),(R (R (R Z405 u80 80) u88 88) u104 104)⟩,⟨Z1344,(R (R Z6043 u16 16) u80 80),Z1344,Z1344⟩,⟨(R u109 Z2122 109),Z6660,(R u109 Z2122 109),(R u109 Z2122 109)⟩,⟨(R u60 (R u42 Z2960 42) 60),(R (R Z7405 u16 16) u80 80),(R u60 (R u42 Z2960 42) 60),(R u60 (R u42 Z2960 42) 60)⟩⟩,⟨⟨Z564,(R (R Z5163 u62 62) u126 126),Z564,Z564⟩,⟨(R u84 Z1453 84),Z6206,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u45 Z2298 45),(R Z6838 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3408,(R (R Z7470 u16 16) u80 80),Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3741,(R Z7667 u88 88),(R u65 Z130 65)⟩,⟨(R (R Z957 u17 17) u20 20),(R (R Z5549 u62 62) u126 126),(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1765,Z6396,Z1765,Z1765⟩,⟨(R u113 Z2550 113),(R (R (R Z7081 u16 16) u64 64) u80 80),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z296,Z4815,(R Z7768 u64 64),Z296⟩,⟨Z1169,(R (R Z5856 u63 63) u127 127),Z1169,Z1169⟩,⟨Z1937,Z6548,Z1937,Z1937⟩,⟨(R Z2785 u126 126),Z7278,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u42 Z472 42),Z5017,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1360,Z6078,Z1360,Z1360⟩,⟨Z2209,Z6729,Z2209,Z2209⟩,⟨(R Z3051 u127 127),(R (R Z7421 u16 16) u80 80),(R Z3051 u127 127),(R Z3051 u127 127)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z5233 u62 62) u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u93 Z1490 93),Z6256,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u109 Z2322 109),(R Z6856 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3465,(R (R (R Z7487 u16 16) u64 64) u80 80),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3550,Z7581,(R u65 Z25 65)⟩,⟨(R u45 (R u29 Z637 29) 45),Z5420,(R u45 (R u29 Z637 29) 45),(R u45 (R u29 Z637 29) 45)⟩,⟨(R u93 Z1531 93),(R (R Z6308 u16 16) u80 80),(R u93 Z1531 93),(R u93 Z1531 93)⟩,⟨(R u45 Z2395 45),(R (R Z6933 u16 16) u80 80),(R u45 Z2395 45),(R u45 Z2395 45)⟩⟩,⟨⟨(R u84 Z181 84),Z3818,(R Z7704 u64 64),(R u84 Z181 84)⟩,⟨(R u84 Z1029 84),(R (R Z5616 u63 63) u127 127),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨Z1824,Z6444,Z1824,Z1824⟩,⟨(R u49 Z2591 49),(R (R (R Z7190 u16 16) u80 80) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u103 Z336 103),Z4859,(R Z7800 u104 104),(R u103 Z336 103)⟩,⟨Z1216,Z5980,Z1216,Z1216⟩,⟨(R u103 Z2019 103),Z6592,(R u103 Z2019 103),(R u103 Z2019 103)⟩,⟨Z2844,Z7323,Z2844,Z2844⟩⟩,⟨⟨Z518,Z5091,Z518,Z518⟩,⟨Z1402,Z6128,Z1402,Z1402⟩,⟨Z2242,(R (R (R Z6781 u16 16) u80 80) u88 88),Z2242,Z2242⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7441 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,(R Z7622 u64 64),(R u65 Z64 65)⟩,⟨(R Z721 u80 80),(R (R Z5453 u63 63) u127 127),(R Z721 u80 80),(R Z721 u80 80)⟩,⟨(R u93 Z1593 93),(R (R Z6340 u16 16) u80 80),(R u93 Z1593 93),(R u93 Z1593 93)⟩,⟨Z2473,(R Z6973 u88 88),Z2473,Z2473⟩⟩,⟨⟨Z247,Z4738,Z7723,Z247⟩,⟨(R u93 Z1088 93),(R (R Z5679 u63 63) u127 127),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨Z1846,(R Z6482 u88 88),Z1846,Z1846⟩,⟨(R u84 Z2661 84),(R (R Z7230 u88 88) u104 104),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z365,Z4916,Z7819,Z365⟩,⟨Z1307,Z6016,Z1307,Z1307⟩,⟨Z2048,(R (R Z6626 u64 64) u104 104),Z2048,Z2048⟩,⟨(R (R Z2892 u88 88) u104 104),(R (R Z7376 u64 64) u104 104),(R (R Z2892 u88 88) u104 104),(R (R Z2892 u88 88) u104 104)⟩⟩,⟨⟨Z550,Z5129,Z550,Z550⟩,⟨Z1425,Z6164,Z1425,Z1425⟩,⟨(R u60 Z2261 60),(R Z6818 u88 88),(R u60 Z2261 60),(R u60 Z2261 60)⟩,⟨Z3353,(R (R Z7458 u16 16) u80 80),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3675,(R Z7654 u88 88),(R u1 Z102 1)⟩,⟨(R (R Z906 u17 17) u20 20),Z5510,(R (R Z906 u17 17) u20 20),(R (R Z906 u17 17) u20 20)⟩,⟨(R (R Z1658 u80 80) u88 88),Z6368,(R (R Z1658 u80 80) u88 88),(R (R Z1658 u80 80) u88 88)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R Z7030 u64 64),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩⟩,⟨⟨Z284,Z4775,(R Z7745 u104 104),Z284⟩,⟨(R Z1143 u88 88),(R (R Z5749 u63 63) u127 127),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u45 Z1880 45),Z6522,(R u45 Z1880 45),(R u45 Z1880 45)⟩,⟨Z2757,Z7259,Z2757,Z2757⟩⟩,⟨⟨(R u65 Z434 65),Z4980,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1348,Z6050,Z1348,Z1348⟩,⟨(R u42 Z2151 42),Z6676,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R Z7409 u16 16) u80 80),(R (R (R Z2995 u106 106) u124 124) u126 126),(R (R (R Z2995 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z569,(R (R Z5188 u62 62) u126 126),Z569,Z569⟩,⟨(R u29 Z1469 29),Z6220,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u45 Z2305 45),Z6842,(R u45 Z2305 45),(R u45 Z2305 45)⟩,⟨Z3433,(R (R Z7474 u16 16) u80 80),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z156,Z3760,(R Z7674 u88 88),Z156⟩,⟨(R Z962 u17 17),(R (R Z5580 u63 63) u127 127),(R Z962 u17 17),(R Z962 u17 17)⟩,⟨(R Z1789 u33 33),Z6408,(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨(R u113 Z2554 113),(R (R Z7110 u88 88) u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z300,(R (R Z4824 u62 62) u126 126),(R Z7772 u104 104),Z300⟩,⟨Z1190,(R (R Z5865 u63 63) u127 127),Z1190,Z1190⟩,⟨Z1948,Z6558,Z1948,Z1948⟩,⟨Z2794,Z7284,Z2794,Z2794⟩⟩,⟨⟨Z486,(R (R Z5028 u63 63) u127 127),Z486,Z486⟩,⟨Z1369,Z6086,Z1369,Z1369⟩,⟨Z2217,(R Z6752 u88 88),Z2217,Z2217⟩,⟨(R u60 Z3060 60),(R (R (R Z7425 u16 16) u80 80) u88 88),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨Z599,(R (R Z5245 u62 62) u126 126),Z599,Z599⟩,⟨(R u93 Z1494 93),Z6268,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2326 109),(R Z6860 u104 104),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3491,Z7512,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3574,Z7590,(R u1 Z36 1)⟩,⟨(R u109 (R u93 Z664 93) 109),(R (R Z5429 u62 62) u126 126),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1553,(R (R Z6316 u16 16) u80 80),Z1553,Z1553⟩,⟨(R u109 (R u103 Z2419 103) 109),(R (R Z6937 u16 16) u80 80),(R u109 (R u103 Z2419 103) 109),(R u109 (R u103 Z2419 103) 109)⟩⟩,⟨⟨Z185,Z3854,(R Z7708 u104 104),Z185⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5645 u62 62) u126 126),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1828,(R Z6454 u88 88),Z1828,Z1828⟩,⟨(R u113 Z2605 113),(R (R (R Z7194 u16 16) u80 80) u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z4872,(R Z7804 u104 104),Z343⟩,⟨(R Z1223 u20 20),Z5990,(R Z1223 u20 20),(R Z1223 u20 20)⟩,⟨(R (R u103 Z2025 103) u104 104),(R Z6600 u64 64),(R (R u103 Z2025 103) u104 104),(R (R u103 Z2025 103) u104 104)⟩,⟨Z2852,(R Z7336 u88 88),Z2852,Z2852⟩⟩,⟨⟨Z524,(R (R Z5100 u62 62) u126 126),Z524,Z524⟩,⟨Z1408,(R Z6138 u104 104),Z1408,Z1408⟩,⟨(R u60 Z2248 60),(R (R (R Z6785 u16 16) u80 80) u104 104),(R u60 Z2248 60),(R u60 Z2248 60)⟩,⟨Z3317,(R (R (R Z7445 u16 16) u80 80) u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,(R Z7637 u88 88),(R u65 Z68 65)⟩,⟨(R Z746 u16 16),(R (R Z5463 u63 63) u127 127),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1628 u64 64),(R (R Z6344 u16 16) u80 80),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z6984 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z261,Z4753,(R Z7732 u64 64),Z261⟩,⟨Z1108,(R (R (R (R Z5707 u62 62) u63 63) u126 126) u127 127),Z1108,Z1108⟩,⟨Z1853,Z6494,Z1853,Z1853⟩,⟨(R u84 Z2673 84),Z7238,(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z374 u16 16),Z4953,Z7823,(R Z374 u16 16)⟩,⟨Z1327,Z6024,Z1327,Z1327⟩,⟨(R Z2052 u39 39),Z6636,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u113 Z2927 113),(R Z7387 u64 64),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z556,Z5139,Z556,Z556⟩,⟨Z1440,Z6180,Z1440,Z1440⟩,⟨Z2286,(R Z6822 u88 88),Z2286,Z2286⟩,⟨Z3375,(R (R (R Z7462 u16 16) u80 80) u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3708,(R (R Z7659 u64 64) u88 88),(R u65 Z116 65)⟩,⟨(R u84 Z921 84),Z5523,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1750,Z6380,Z1750,Z1750⟩,⟨(R u49 Z2525 49),(R (R Z7069 u16 16) u80 80),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z288,Z4800,Z7749,Z288⟩,⟨(R Z1147 u88 88),(R (R Z5778 u63 63) u127 127),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u109 Z1906 109),(R Z6532 u64 64),(R u109 Z1906 109),(R u109 Z1906 109)⟩,⟨Z2772,(R Z7266 u104 104),Z2772,Z2772⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4990 u63 63) u127 127),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1352,Z6060,Z1352,Z1352⟩,⟨(R u42 Z2159 42),Z6694,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u60 Z3009 60),(R (R Z7413 u16 16) u80 80),(R u60 Z3009 60),(R u60 Z3009 60)⟩⟩,⟨⟨Z579,Z5209,Z579,Z579⟩,⟨(R u29 Z1474 29),(R (R Z6234 u16 16) u80 80),(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u109 Z2314 109),(R Z6847 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3452,(R (R (R Z7478 u16 16) u64 64) u80 80),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3764,(R (R Z7681 u64 64) u88 88),(R Z165 u20 20)⟩,⟨(R u84 Z970 84),Z5587,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨(R u103 Z1798 103),Z6416,(R u103 Z1798 103),(R u103 Z1798 103)⟩,⟨(R u113 Z2558 113),(R Z7136 u64 64),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R Z322 u39 39),Z4834,Z7776,(R Z322 u39 39)⟩,⟨(R Z1195 u88 88),(R Z5907 u88 88),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1967,(R Z6566 u64 64),Z1967,Z1967⟩,⟨(R (R Z2812 u39 39) u63 63),(R (R Z7296 u16 16) u80 80),(R (R Z2812 u39 39) u63 63),(R (R Z2812 u39 39) u63 63)⟩⟩,⟨⟨Z497,(R (R Z5049 u62 62) u126 126),Z497,Z497⟩,⟨Z1383,Z6094,Z1383,Z1383⟩,⟨Z2223,(R Z6756 u104 104),Z2223,Z2223⟩,⟨(R u60 Z3067 60),(R (R (R Z7429 u16 16) u80 80) u88 88),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z606,(R (R Z5257 u63 63) u127 127),Z606,Z606⟩,⟨(R u93 Z1498 93),Z6278,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u45 Z2331 45),Z6864,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3500,Z7525,Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3531,Z7552,(R u1 Z4 1)⟩,⟨(R Z614 u80 80),(R (R Z5283 u62 62) u126 126),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u29 Z1503 29),(R (R Z6294 u16 16) u80 80),(R u29 Z1503 29),(R u29 Z1503 29)⟩,⟨(R u109 Z2357 109),Z6870,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z174,Z3794,Z7691,Z174⟩,⟨(R Z988 u81 81),Z5598,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1815 u97 97),Z6426,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u49 Z2578 49),(R Z7157 u64 64),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z329,Z4840,Z7784,Z329⟩,⟨Z1203,Z5966,Z1203,Z1203⟩,⟨(R Z1972 u104 104),Z6576,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u103 Z2823 103),(R (R Z7301 u16 16) u80 80),(R u103 Z2823 103),(R u103 Z2823 103)⟩⟩,⟨⟨(R Z508 u106 106),Z5064,(R Z508 u106 106),(R Z508 u106 106)⟩,⟨Z1390,(R (R Z6110 u16 16) u80 80),Z1390,Z1390⟩,⟨Z2235,(R Z6767 u88 88),Z2235,Z2235⟩,⟨(R (R u60 Z3077 60) u64 64),(R (R Z7434 u16 16) u80 80),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3594,(R Z7606 u104 104),(R u1 Z41 1)⟩,⟨(R Z695 u16 16),Z5434,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u29 Z1565 29),(R (R Z6324 u16 16) u80 80),(R u29 Z1565 29),(R u29 Z1565 29)⟩,⟨(R Z2456 u64 64),(R (R Z6943 u16 16) u80 80),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R u1 Z195 1),Z3866,Z7716,(R u1 Z195 1)⟩,⟨(R (R u84 Z1041 84) u88 88),Z5653,(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1833,(R (R Z6464 u88 88) u104 104),Z1833,Z1833⟩,⟨(R u113 Z2616 113),(R (R Z7199 u16 16) u80 80),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z353,(R (R Z4897 u63 63) u127 127),(R Z7809 u104 104),Z353⟩,⟨(R u93 Z1281 93),(R Z6000 u104 104),(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨Z2041,(R Z6612 u104 104),Z2041,Z2041⟩,⟨Z2867,(R Z7345 u104 104),Z2867,Z2867⟩⟩,⟨⟨Z542,Z5111,Z542,Z542⟩,⟨Z1413,Z6148,Z1413,Z1413⟩,⟨(R u42 Z2253 42),(R (R Z6790 u16 16) u80 80),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨Z3328,(R (R Z7451 u16 16) u80 80),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z88,Z3644,(R Z7646 u88 88),Z88⟩,⟨(R Z772 u80 80),(R (R Z5479 u62 62) u126 126),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1639,(R Z6354 u88 88),Z1639,Z1639⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),Z7004,(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩⟩,⟨⟨Z270,Z4758,Z7738,Z270⟩,⟨Z1128,(R (R Z5723 u62 62) u126 126),Z1128,Z1128⟩,⟨Z1864,(R Z6504 u104 104),Z1864,Z1864⟩,⟨(R u113 Z2713 113),Z7248,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4964 u62 62) u126 126),Z7834,(R (R Z402 u88 88) u104 104)⟩,⟨Z1337,Z6036,Z1337,Z1337⟩,⟨Z2083,(R Z6650 u64 64),Z2083,Z2083⟩,⟨Z2942,(R (R Z7401 u16 16) u80 80),Z2942,Z2942⟩⟩,⟨⟨Z561,(R (R Z5155 u62 62) u126 126),Z561,Z561⟩,⟨(R u84 Z1447 84),Z6196,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R Z2293 u124 124),Z6830,(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3395,(R (R (R (R Z7467 u16 16) u64 64) u80 80) u104 104),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3735,(R (R Z7664 u88 88) u104 104),(R u65 Z127 65)⟩,⟨Z927,Z5538,Z927,Z927⟩,⟨(R Z1761 u97 97),Z6390,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u49 Z2531 49),(R (R Z7076 u16 16) u80 80),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z293,Z4809,Z7757,Z293⟩,⟨Z1160,(R (R Z5806 u63 63) u127 127),Z1160,Z1160⟩,⟨Z1925,Z6542,Z1925,Z1925⟩,⟨(R Z2782 u126 126),Z7272,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z465,(R (R Z5011 u63 63) u127 127),Z465,Z465⟩,⟨Z1357,(R Z6070 u104 104),Z1357,Z1357⟩,⟨Z2199,(R Z6710 u64 64),Z2199,Z2199⟩,⟨(R (R Z3048 u124 124) u127 127),(R (R Z7418 u16 16) u80 80),(R (R Z3048 u124 124) u127 127),(R (R Z3048 u124 124) u127 127)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z5220 u62 62) u126 126),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u93 Z1487 93),(R Z6248 u88 88),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u109 Z2319 109),Z6853,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3462,(R (R Z7484 u16 16) u80 80),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3545,(R (R Z7570 u88 88) u104 104),(R u65 Z20 65)⟩,⟨Z618,(R (R Z5308 u62 62) u126 126),Z618,Z618⟩,⟨(R u93 Z1527 93),(R (R (R Z6302 u16 16) u80 80) u88 88),(R u93 Z1527 93),(R u93 Z1527 93)⟩,⟨Z2382,(R (R Z6886 u16 16) u80 80),Z2382,Z2382⟩⟩,⟨⟨Z178,Z3811,(R Z7696 u64 64),Z178⟩,⟨(R u84 Z1023 84),Z5612,(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨Z1821,Z6438,Z1821,Z1821⟩,⟨(R u49 Z2588 49),(R Z7180 u104 104),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u103 Z333 103),Z4855,(R Z7797 u104 104),(R u103 Z333 103)⟩,⟨Z1210,Z5974,Z1210,Z1210⟩,⟨(R Z1976 u104 104),Z6586,(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z2840,(R (R Z7305 u16 16) u80 80),Z2840,Z2840⟩⟩,⟨⟨Z512,Z5088,Z512,Z512⟩,⟨Z1395,(R Z6122 u88 88),Z1395,Z1395⟩,⟨Z2239,Z6773,Z2239,Z2239⟩,⟨Z3310,(R (R Z7438 u16 16) u80 80),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R (R Z7611 u64 64) u104 104),(R u1 Z45 1)⟩,⟨(R Z718 u80 80),Z5445,(R Z718 u80 80),(R Z718 u80 80)⟩,⟨(R u93 Z1582 93),(R (R Z6332 u16 16) u80 80),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6951 u104 104),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z232 65),Z4733,Z7720,(R u65 Z232 65)⟩,⟨(R u93 Z1077 93),Z5668,(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z1837,(R Z6476 u88 88),Z1837,Z1837⟩,⟨(R u60 Z2645 60),(R Z7227 u88 88),(R u60 Z2645 60),(R u60 Z2645 60)⟩⟩,⟨⟨Z359,Z4904,(R Z7815 u104 104),Z359⟩,⟨(R u93 Z1293 93),Z6008,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨Z2045,(R Z6620 u104 104),Z2045,Z2045⟩,⟨(R (R Z2889 u88 88) u104 104),(R Z7370 u104 104),(R (R Z2889 u88 88) u104 104),(R (R Z2889 u88 88) u104 104)⟩⟩,⟨⟨Z546,Z5122,Z546,Z546⟩,⟨Z1419,Z6158,Z1419,Z1419⟩,⟨(R u42 Z2257 42),Z6809,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨Z3339,(R (R Z7455 u16 16) u80 80),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3656,(R (R Z7651 u64 64) u88 88),(R u1 Z92 1)⟩,⟨Z883,(R (R Z5502 u63 63) u127 127),Z883,Z883⟩,⟨(R Z1655 u80 80),Z6362,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u113 Z2511 113),(R Z7012 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z281,Z4769,(R Z7742 u104 104),Z281⟩,⟨Z1140,(R (R Z5745 u62 62) u126 126),Z1140,Z1140⟩,⟨(R Z1869 u104 104),Z6516,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨Z2731,Z7255,Z2731,Z2731⟩⟩,⟨⟨Z406,(R (R Z4977 u62 62) u126 126),(R Z7842 u64 64),Z406⟩,⟨Z1345,(R (R Z6044 u16 16) u80 80),Z1345,Z1345⟩,⟨(R u109 Z2128 109),Z6664,(R u109 Z2128 109),(R u109 Z2128 109)⟩,⟨(R u60 (R u42 Z2962 42) 60),(R (R Z7406 u16 16) u80 80),(R u60 (R u42 Z2962 42) 60),(R u60 (R u42 Z2962 42) 60)⟩⟩,⟨⟨Z565,(R (R Z5164 u63 63) u127 127),Z565,Z565⟩,⟨(R u84 Z1456 84),Z6210,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u45 Z2302 45),Z6839,(R u45 Z2302 45),(R u45 Z2302 45)⟩,⟨Z3412,(R (R Z7471 u16 16) u80 80),Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z141,Z3756,(R Z7668 u88 88),Z141⟩,⟨(R (R Z958 u17 17) u20 20),(R (R Z5550 u63 63) u127 127),(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨(R (R Z1786 u33 33) u39 39),(R Z6398 u64 64),(R (R Z1786 u33 33) u39 39),(R (R Z1786 u33 33) u39 39)⟩,⟨(R u113 Z2551 113),Z7096,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z297,Z4816,(R Z7769 u104 104),Z297⟩,⟨Z1170,(R (R Z5858 u62 62) u126 126),Z1170,Z1170⟩,⟨Z1940,Z6552,Z1940,Z1940⟩,⟨(R Z2786 u126 126),Z7280,(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u42 Z475 42),(R (R Z5020 u63 63) u127 127),(R u42 Z475 42),(R u42 Z475 42)⟩,⟨Z1362,Z6080,Z1362,Z1362⟩,⟨Z2210,(R (R Z6733 u16 16) u80 80),Z2210,Z2210⟩,⟨(R u60 Z3054 60),(R (R (R Z7422 u16 16) u64 64) u80 80),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z593,(R (R Z5234 u63 63) u127 127),Z593,Z593⟩,⟨(R u93 Z1491 93),Z6258,(R u93 Z1491 93),(R u93 Z1491 93)⟩,⟨(R u109 Z2323 109),(R Z6857 u104 104),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3467,(R (R (R Z7488 u16 16) u64 64) u80 80),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3564,Z7585,(R u65 Z28 65)⟩,⟨(R u109 (R u93 Z654 93) 109),Z5421,(R u109 (R u93 Z654 93) 109),(R u109 (R u93 Z654 93) 109)⟩,⟨(R u93 Z1532 93),(R (R Z6310 u16 16) u80 80),(R u93 Z1532 93),(R u93 Z1532 93)⟩,⟨(R u109 Z2409 109),(R (R (R Z6934 u16 16) u80 80) u88 88),(R u109 Z2409 109),(R u109 Z2409 109)⟩⟩,⟨⟨Z182,Z3825,(R Z7705 u104 104),Z182⟩,⟨(R u84 Z1030 84),(R (R Z5623 u62 62) u126 126),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨Z1825,(R Z6446 u64 64),Z1825,Z1825⟩,⟨(R u113 Z2602 113),(R (R Z7191 u16 16) u80 80),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z340,Z4864,(R Z7801 u104 104),Z340⟩,⟨Z1217,(R Z5984 u88 88),Z1217,Z1217⟩,⟨(R u103 Z2021 103),Z6594,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨Z2846,(R Z7324 u104 104),Z2846,Z2846⟩⟩,⟨⟨Z519,Z5092,Z519,Z519⟩,⟨Z1403,Z6130,Z1403,Z1403⟩,⟨(R u42 Z2243 42),(R (R Z6782 u16 16) u80 80),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7442 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R Z7633 u88 88),(R u65 Z65 65)⟩,⟨Z722,Z5455,Z722,Z722⟩,⟨(R Z1604 u127 127),(R (R Z6341 u16 16) u80 80),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2482 u104 104),(R (R Z6974 u88 88) u104 104),(R Z2482 u104 104),(R Z2482 u104 104)⟩⟩,⟨⟨Z249,Z4741,Z7724,Z249⟩,⟨(R Z1091 u81 81),(R (R Z5697 u63 63) u127 127),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨Z1847,(R Z6484 u88 88),Z1847,Z1847⟩,⟨(R u84 Z2664 84),(R Z7231 u88 88),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z366,(R (R Z4920 u63 63) u127 127),Z7820,Z366⟩,⟨Z1321,Z6018,Z1321,Z1321⟩,⟨Z2049,(R (R Z6628 u64 64) u104 104),Z2049,Z2049⟩,⟨Z2893,Z7381,Z2893,Z2893⟩⟩,⟨⟨Z551,(R (R Z5136 u62 62) u126 126),Z551,Z551⟩,⟨(R u60 Z1426 60),Z6170,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨Z2273,(R Z6819 u88 88),Z2273,Z2273⟩,⟨Z3357,(R (R Z7459 u16 16) u80 80),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3689,(R Z7655 u88 88),(R u1 Z103 1)⟩,⟨(R (R Z907 u17 17) u20 20),(R (R Z5520 u63 63) u127 127),(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1712,Z6374,Z1712,Z1712⟩,⟨Z2522,Z7055,Z2522,Z2522⟩⟩,⟨⟨Z285,(R (R Z4782 u62 62) u126 126),(R Z7746 u104 104),Z285⟩,⟨(R Z1144 u88 88),(R (R (R (R Z5752 u62 62) u63 63) u126 126) u127 127),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R (R Z1894 u33 33) u39 39),Z6524,(R (R Z1894 u33 33) u39 39),(R (R Z1894 u33 33) u39 39)⟩,⟨Z2763,Z7262,Z2763,Z2763⟩⟩,⟨⟨(R u65 Z440 65),Z4981,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,(R Z6054 u88 88),Z1349,Z1349⟩,⟨(R u42 Z2152 42),Z6680,(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R (R Z2996 u106 106) u124 124),(R (R (R Z7410 u16 16) u64 64) u80 80),(R (R Z2996 u106 106) u124 124),(R (R Z2996 u106 106) u124 124)⟩⟩,⟨⟨Z573,(R (R Z5189 u63 63) u127 127),Z573,Z573⟩,⟨(R u29 Z1470 29),Z6224,(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u45 Z2306 45),Z6843,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3434,(R (R Z7475 u16 16) u80 80),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3761,(R Z7676 u88 88),Z159⟩,⟨(R u84 Z967 84),(R (R Z5582 u62 62) u126 126),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨(R (R Z1791 u33 33) u39 39),Z6410,(R (R Z1791 u33 33) u39 39),(R (R Z1791 u33 33) u39 39)⟩,⟨(R u113 Z2555 113),(R Z7120 u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z302,(R (R Z4825 u63 63) u127 127),(R Z7773 u104 104),Z302⟩,⟨Z1191,(R (R (R (R Z5868 u62 62) u63 63) u126 126) u127 127),Z1191,Z1191⟩,⟨Z1956,Z6560,Z1956,Z1956⟩,⟨(R (R Z2808 u39 39) u63 63),(R Z7291 u64 64),(R (R Z2808 u39 39) u63 63),(R (R Z2808 u39 39) u63 63)⟩⟩,⟨⟨Z488,Z5043,Z488,Z488⟩,⟨Z1370,Z6088,Z1370,Z1370⟩,⟨Z2219,Z6753,Z2219,Z2219⟩,⟨(R u60 Z3061 60),(R (R (R (R Z7426 u16 16) u80 80) u88 88) u104 104),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨Z600,(R (R Z5246 u63 63) u127 127),Z600,Z600⟩,⟨(R u93 Z1495 93),Z6270,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2328 109),(R Z6861 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3495,Z7519,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3575,Z7591,(R u1 Z37 1)⟩,⟨Z671,(R (R Z5430 u63 63) u127 127),Z671,Z671⟩,⟨(R u29 Z1554 29),(R (R (R Z6317 u16 16) u80 80) u104 104),(R u29 Z1554 29),(R u29 Z1554 29)⟩,⟨(R u109 Z2421 109),(R (R (R Z6938 u16 16) u80 80) u104 104),(R u109 Z2421 109),(R u109 Z2421 109)⟩⟩,⟨⟨(R u84 Z186 84),Z3860,(R Z7709 u104 104),(R u84 Z186 84)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5646 u63 63) u127 127),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1829,(R Z6456 u88 88),Z1829,Z1829⟩,⟨(R u113 Z2612 113),(R (R Z7195 u16 16) u80 80),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u103 Z344 103),(R (R Z4874 u62 62) u126 126),(R Z7805 u104 104),(R u103 Z344 103)⟩,⟨(R Z1224 u20 20),Z5992,(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨(R (R u103 Z2026 103) u104 104),(R Z6602 u104 104),(R (R u103 Z2026 103) u104 104),(R (R u103 Z2026 103) u104 104)⟩,⟨Z2853,(R Z7338 u88 88),Z2853,Z2853⟩⟩,⟨⟨Z531,(R (R Z5101 u63 63) u127 127),Z531,Z531⟩,⟨Z1409,(R Z6140 u104 104),Z1409,Z1409⟩,⟨Z2249,(R (R Z6786 u16 16) u80 80),Z2249,Z2249⟩,⟨Z3318,(R (R Z7446 u16 16) u80 80),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,(R Z7641 u88 88),(R u65 Z69 65)⟩,⟨(R Z747 u16 16),Z5464,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1629 u16 16) u64 64),(R (R (R Z6346 u16 16) u64 64) u80 80),(R (R Z1629 u16 16) u64 64),(R (R Z1629 u16 16) u64 64)⟩,⟨(R (R Z2487 u80 80) u104 104),Z6987,(R (R Z2487 u80 80) u104 104),(R (R Z2487 u80 80) u104 104)⟩⟩,⟨⟨Z262,Z4754,(R Z7733 u104 104),Z262⟩,⟨Z1111,Z5708,Z1111,Z1111⟩,⟨Z1854,Z6496,Z1854,Z1854⟩,⟨(R Z2675 u124 124),Z7239,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z377 u16 16),Z4956,Z7824,(R Z377 u16 16)⟩,⟨Z1330,(R Z6026 u64 64),Z1330,Z1330⟩,⟨(R Z2053 u39 39),Z6638,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u113 Z2928 113),Z7388,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z557,Z5144,Z557,Z557⟩,⟨(R u84 Z1441 84),Z6182,(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6823 u88 88),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3382,(R (R (R Z7463 u16 16) u80 80) u104 104),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3710,(R (R Z7660 u88 88) u104 104),(R u65 Z117 65)⟩,⟨(R u84 Z922 84),Z5526,(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1751,Z6382,Z1751,Z1751⟩,⟨(R u49 Z2526 49),(R (R (R Z7070 u16 16) u80 80) u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z289,Z4801,Z7750,Z289⟩,⟨Z1148,(R (R Z5782 u63 63) u127 127),Z1148,Z1148⟩,⟨(R u109 (R u103 Z1911 103) 109),Z6534,(R u109 (R u103 Z1911 103) 109),(R u109 (R u103 Z1911 103) 109)⟩,⟨Z2773,(R Z7267 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u65 Z452 65),Z4991,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1353,Z6062,Z1353,Z1353⟩,⟨Z2189,Z6696,Z2189,Z2189⟩,⟨Z3041,(R (R Z7414 u16 16) u80 80),Z3041,Z3041⟩⟩,⟨⟨Z580,Z5211,Z580,Z580⟩,⟨(R u29 Z1483 29),(R (R Z6236 u16 16) u80 80),(R u29 Z1483 29),(R u29 Z1483 29)⟩,⟨(R u109 Z2315 109),(R Z6848 u104 104),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3454,(R (R Z7480 u16 16) u80 80),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3765,(R Z7683 u88 88),(R Z166 u20 20)⟩,⟨(R u84 Z972 84),Z5588,(R u84 Z972 84),(R u84 Z972 84)⟩,⟨Z1799,(R Z6418 u104 104),Z1799,Z1799⟩,⟨Z2574,(R Z7144 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R Z323 u39 39),(R (R Z4836 u62 62) u126 126),Z7778,(R Z323 u39 39)⟩,⟨(R Z1196 u88 88),Z5954,(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1968,(R Z6568 u64 64),Z1968,Z1968⟩,⟨(R u103 Z2816 103),(R (R Z7297 u16 16) u80 80),(R u103 Z2816 103),(R u103 Z2816 103)⟩⟩,⟨⟨Z499,(R (R Z5053 u63 63) u127 127),Z499,Z499⟩,⟨Z1384,Z6096,Z1384,Z1384⟩,⟨Z2224,Z6761,Z2224,Z2224⟩,⟨(R u60 Z3068 60),(R (R (R Z7430 u16 16) u80 80) u88 88),(R u60 Z3068 60),(R u60 Z3068 60)⟩⟩,⟨⟨Z607,(R (R Z5266 u62 62) u126 126),Z607,Z607⟩,⟨(R u93 Z1499 93),Z6280,(R u93 Z1499 93),(R u93 Z1499 93)⟩,⟨(R u45 Z2333 45),Z6865,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3501,Z7533,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3536,Z7555,(R u1 Z8 1)⟩,⟨Z615,(R (R Z5284 u63 63) u127 127),Z615,Z615⟩,⟨(R u29 Z1505 29),(R (R Z6296 u16 16) u80 80),(R u29 Z1505 29),(R u29 Z1505 29)⟩,⟨(R u109 Z2359 109),Z6871,(R u109 Z2359 109),(R u109 Z2359 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3795,Z7692,(R u84 Z175 84)⟩,⟨(R u84 Z1017 84),(R (R Z5606 u62 62) u126 126),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1818,Z6428,Z1818,Z1818⟩,⟨(R u49 Z2579 49),(R Z7162 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u103 Z330 103),(R (R Z4847 u62 62) u126 126),Z7785,(R u103 Z330 103)⟩,⟨Z1204,Z5968,Z1204,Z1204⟩,⟨(R Z1973 u104 104),Z6578,(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R u103 Z2829 103),(R (R Z7302 u16 16) u80 80),(R u103 Z2829 103),(R u103 Z2829 103)⟩⟩,⟨⟨(R Z509 u106 106),Z5069,(R Z509 u106 106),(R Z509 u106 106)⟩,⟨Z1391,(R (R Z6112 u16 16) u80 80),Z1391,Z1391⟩,⟨Z2236,Z6769,Z2236,Z2236⟩,⟨(R (R u60 Z3078 60) u64 64),(R (R Z7435 u16 16) u80 80),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R Z7608 u104 104),(R u1 Z42 1)⟩,⟨Z696,Z5439,Z696,Z696⟩,⟨(R u29 Z1567 29),(R (R Z6326 u16 16) u80 80),(R u29 Z1567 29),(R u29 Z1567 29)⟩,⟨(R Z2457 u16 16),(R (R Z6944 u16 16) u80 80),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R u65 Z221 65),Z3868,(R Z7717 u64 64),(R u65 Z221 65)⟩,⟨(R u29 Z1044 29),(R (R Z5661 u62 62) u126 126),(R u29 Z1044 29),(R u29 Z1044 29)⟩,⟨Z1834,(R Z6468 u88 88),Z1834,Z1834⟩,⟨(R u113 Z2617 113),(R (R Z7200 u16 16) u80 80),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z354,(R (R Z4899 u62 62) u126 126),(R (R Z7811 u64 64) u104 104),Z354⟩,⟨(R u93 Z1286 93),Z6002,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2042,(R Z6614 u104 104),Z2042,Z2042⟩,⟨Z2868,Z7351,Z2868,Z2868⟩⟩,⟨⟨Z543,(R (R Z5114 u63 63) u127 127),Z543,Z543⟩,⟨Z1414,Z6152,Z1414,Z1414⟩,⟨(R u60 (R u42 Z2254 42) 60),(R (R Z6791 u16 16) u80 80),(R u60 (R u42 Z2254 42) 60),(R u60 (R u42 Z2254 42) 60)⟩,⟨Z3333,(R (R (R Z7452 u16 16) u64 64) u80 80),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3645,(R Z7647 u88 88),(R u1 Z89 1)⟩,⟨(R Z773 u80 80),(R (R Z5480 u63 63) u127 127),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1645,(R Z6356 u88 88),Z1645,Z1645⟩,⟨(R u113 Z2506 113),(R Z7009 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z275,Z4764,Z7739,Z275⟩,⟨Z1131,(R (R Z5724 u63 63) u127 127),Z1131,Z1131⟩,⟨(R Z1865 u104 104),Z6506,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u113 Z2714 113),(R Z7249 u104 104),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R Z403 u80 80) u88 88) u104 104),(R (R Z4965 u63 63) u127 127),(R Z7836 u64 64),(R (R (R Z403 u80 80) u88 88) u104 104)⟩,⟨Z1341,Z6038,Z1341,Z1341⟩,⟨(R u45 (R u42 Z2084 42) 45),Z6656,(R u45 (R u42 Z2084 42) 45),(R u45 (R u42 Z2084 42) 45)⟩,⟨Z2946,(R (R Z7402 u16 16) u80 80),Z2946,Z2946⟩⟩,⟨⟨Z562,(R (R Z5156 u63 63) u127 127),Z562,Z562⟩,⟨(R u84 Z1450 84),Z6198,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6831 u104 104),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨Z3397,(R (R Z7468 u16 16) u80 80),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3737,(R (R Z7665 u88 88) u104 104),(R u65 Z128 65)⟩,⟨(R Z934 u81 81),(R (R Z5541 u63 63) u127 127),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R Z1762 u97 97) u106 106),Z6392,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨(R u49 Z2532 49),(R (R Z7078 u16 16) u80 80),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z294,(R (R Z4811 u62 62) u126 126),(R Z7758 u64 64),Z294⟩,⟨Z1165,(R (R Z5813 u63 63) u127 127),Z1165,Z1165⟩,⟨Z1927,Z6544,Z1927,Z1927⟩,⟨Z2783,Z7275,Z2783,Z2783⟩⟩,⟨⟨(R u42 Z466 42),Z5015,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1358,(R Z6072 u104 104),Z1358,Z1358⟩,⟨Z2204,(R (R Z6716 u16 16) u80 80),Z2204,Z2204⟩,⟨(R Z3049 u124 124),(R (R Z7419 u16 16) u80 80),(R Z3049 u124 124),(R Z3049 u124 124)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z5221 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u93 Z1488 93),Z6252,(R u93 Z1488 93),(R u93 Z1488 93)⟩,⟨(R u109 Z2320 109),Z6854,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3463,(R (R (R Z7485 u16 16) u64 64) u80 80),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3546,(R Z7576 u88 88),(R u65 Z21 65)⟩,⟨(R u45 (R u29 Z628 29) 45),(R (R Z5309 u63 63) u127 127),(R u45 (R u29 Z628 29) 45),(R u45 (R u29 Z628 29) 45)⟩,⟨(R u93 Z1528 93),(R (R (R Z6304 u16 16) u80 80) u88 88),(R u93 Z1528 93),(R u93 Z1528 93)⟩,⟨(R u45 Z2383 45),(R (R Z6917 u16 16) u80 80),(R u45 Z2383 45),(R u45 Z2383 45)⟩⟩,⟨⟨(R u84 Z179 84),Z3813,(R Z7697 u104 104),(R u84 Z179 84)⟩,⟨(R u84 Z1024 84),Z5613,(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨Z1822,Z6440,Z1822,Z1822⟩,⟨(R u49 Z2589 49),(R (R Z7188 u16 16) u80 80),(R u49 Z2589 49),(R u49 Z2589 49)⟩⟩,⟨⟨Z334,(R (R Z4857 u62 62) u126 126),(R Z7798 u104 104),Z334⟩,⟨Z1211,Z5976,Z1211,Z1211⟩,⟨(R u103 Z2015 103),Z6588,(R u103 Z2015 103),(R u103 Z2015 103)⟩,⟨Z2841,(R (R (R Z7306 u16 16) u64 64) u80 80),Z2841,Z2841⟩⟩,⟨⟨Z513,Z5089,Z513,Z513⟩,⟨Z1396,(R Z6124 u88 88),Z1396,Z1396⟩,⟨Z2240,(R (R Z6779 u16 16) u80 80),Z2240,Z2240⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R Z7439 u16 16) u80 80),(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,Z7616,(R u65 Z62 65)⟩,⟨(R Z719 u80 80),Z5448,(R Z719 u80 80),(R Z719 u80 80)⟩,⟨(R u93 Z1590 93),(R (R Z6334 u16 16) u80 80),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2461 u16 16) u64 64),Z6952,(R (R Z2461 u16 16) u64 64),(R (R Z2461 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z233 65),Z4736,Z7721,(R u65 Z233 65)⟩,⟨(R u93 Z1082 93),(R (R Z5670 u62 62) u126 126),(R u93 Z1082 93),(R u93 Z1082 93)⟩,⟨Z1838,(R Z6478 u88 88),Z1838,Z1838⟩,⟨(R Z2651 u20 20),(R Z7228 u88 88),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z360,Z4910,(R (R Z7816 u64 64) u104 104),Z360⟩,⟨(R u93 Z1299 93),Z6012,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2046,(R Z6622 u104 104),Z2046,Z2046⟩,⟨(R (R Z2890 u88 88) u104 104),(R Z7371 u104 104),(R (R Z2890 u88 88) u104 104),(R (R Z2890 u88 88) u104 104)⟩⟩,⟨⟨Z547,(R (R Z5125 u62 62) u126 126),Z547,Z547⟩,⟨(R u60 Z1420 60),Z6160,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u60 (R u42 Z2258 42) 60),(R Z6810 u104 104),(R u60 (R u42 Z2258 42) 60),(R u60 (R u42 Z2258 42) 60)⟩,⟨Z3351,(R (R Z7456 u16 16) u80 80),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3668,(R (R Z7652 u88 88) u104 104),(R u1 Z100 1)⟩,⟨(R (R Z904 u17 17) u20 20),(R (R Z5505 u63 63) u127 127),(R (R Z904 u17 17) u20 20),(R (R Z904 u17 17) u20 20)⟩,⟨(R (R Z1656 u80 80) u88 88),Z6364,(R (R Z1656 u80 80) u88 88),(R (R Z1656 u80 80) u88 88)⟩,⟨(R u113 Z2512 113),Z7016,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z282,Z4771,(R Z7743 u104 104),Z282⟩,⟨Z1141,(R (R Z5746 u63 63) u127 127),Z1141,Z1141⟩,⟨(R Z1870 u104 104),Z6518,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2734,(R Z7256 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4978 u63 63) u127 127),Z7843,(R u1 Z408 1)⟩,⟨Z1346,Z6046,Z1346,Z1346⟩,⟨(R (R Z2133 u97 97) u106 106),Z6668,(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R Z7407 u16 16) u80 80),(R (R (R Z2993 u106 106) u124 124) u126 126),(R (R (R Z2993 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z567,(R (R Z5182 u63 63) u127 127),Z567,Z567⟩,⟨(R Z1462 u124 124),Z6212,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R u45 Z2303 45),(R Z6840 u104 104),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨Z3422,(R (R Z7472 u16 16) u80 80),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z148,Z3758,(R Z7671 u88 88),Z148⟩,⟨(R (R Z959 u17 17) u20 20),Z5555,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨(R (R Z1787 u33 33) u39 39),(R Z6402 u88 88),(R (R Z1787 u33 33) u39 39),(R (R Z1787 u33 33) u39 39)⟩,⟨(R u113 Z2552 113),(R Z7099 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z298,Z4817,(R Z7770 u104 104),Z298⟩,⟨Z1172,(R (R Z5859 u63 63) u127 127),Z1172,Z1172⟩,⟨Z1943,Z6554,Z1943,Z1943⟩,⟨Z2787,Z7281,Z2787,Z2787⟩⟩,⟨⟨(R u42 Z478 42),Z5023,(R u42 Z478 42),(R u42 Z478 42)⟩,⟨Z1365,Z6082,Z1365,Z1365⟩,⟨Z2211,Z6737,Z2211,Z2211⟩,⟨(R u60 Z3055 60),(R (R (R Z7423 u16 16) u80 80) u88 88),(R u60 Z3055 60),(R u60 Z3055 60)⟩⟩,⟨⟨Z594,Z5238,Z594,Z594⟩,⟨(R u93 Z1492 93),Z6260,(R u93 Z1492 93),(R u93 Z1492 93)⟩,⟨(R u109 Z2324 109),(R Z6858 u104 104),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3488,(R Z7503 u88 88),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3566,Z7586,(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u109 (R u93 Z660 93) 109),Z5422,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u93 Z1534 93),(R (R Z6312 u16 16) u80 80),(R u93 Z1534 93),(R u93 Z1534 93)⟩,⟨(R u109 (R u103 Z2410 103) 109),(R (R Z6935 u16 16) u80 80),(R u109 (R u103 Z2410 103) 109),(R u109 (R u103 Z2410 103) 109)⟩⟩,⟨⟨(R u84 Z183 84),Z3829,(R Z7706 u104 104),(R u84 Z183 84)⟩,⟨(R u84 Z1031 84),(R (R Z5624 u63 63) u127 127),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1826,(R Z6448 u64 64),Z1826,Z1826⟩,⟨(R u113 Z2603 113),(R (R Z7192 u16 16) u80 80),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u103 Z341 103),(R (R Z4866 u62 62) u126 126),(R (R Z7802 u64 64) u104 104),(R u103 Z341 103)⟩,⟨Z1221,Z5986,Z1221,Z1221⟩,⟨(R u103 Z2022 103),Z6596,(R u103 Z2022 103),(R u103 Z2022 103)⟩,⟨Z2847,(R Z7332 u88 88),Z2847,Z2847⟩⟩,⟨⟨Z520,Z5093,Z520,Z520⟩,⟨Z1406,Z6132,Z1406,Z1406⟩,⟨(R u60 (R u42 Z2245 42) 60),(R (R Z6783 u16 16) u80 80),(R u60 (R u42 Z2245 42) 60),(R u60 (R u42 Z2245 42) 60)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R (R Z7443 u16 16) u64 64) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R (R Z7635 u88 88) u104 104),(R u65 Z66 65)⟩,⟨Z724,Z5460,Z724,Z724⟩,⟨Z1606,(R (R Z6342 u16 16) u80 80),Z1606,Z1606⟩,⟨(R (R Z2483 u80 80) u104 104),(R Z6975 u88 88),(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩⟩,⟨⟨Z255,Z4747,Z7730,Z255⟩,⟨Z1095,(R (R Z5701 u63 63) u127 127),Z1095,Z1095⟩,⟨Z1848,(R Z6486 u88 88),Z1848,Z1848⟩,⟨(R u84 Z2667 84),(R Z7232 u88 88),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨Z369,(R (R Z4935 u62 62) u126 126),Z7821,Z369⟩,⟨Z1322,Z6020,Z1322,Z1322⟩,⟨Z2050,Z6630,Z2050,Z2050⟩,⟨(R u49 Z2895 49),Z7383,(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨Z554,(R (R Z5137 u63 63) u127 127),Z554,Z554⟩,⟨(R u60 Z1429 60),(R (R Z6174 u16 16) u80 80),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨Z2275,(R Z6820 u88 88),Z2275,Z2275⟩,⟨Z3359,(R (R (R Z7460 u16 16) u64 64) u80 80),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3690,(R Z7656 u88 88),(R u1 Z104 1)⟩,⟨(R Z908 u17 17),Z5521,(R Z908 u17 17),(R Z908 u17 17)⟩,⟨(R u42 Z1723 42),Z6376,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u49 Z2523 49),Z7057,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z286,(R (R Z4783 u63 63) u127 127),(R (R Z7747 u64 64) u104 104),Z286⟩,⟨(R Z1145 u88 88),Z5757,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u109 (R u103 Z1899 103) 109),Z6528,(R u109 (R u103 Z1899 103) 109),(R u109 (R u103 Z1899 103) 109)⟩,⟨Z2764,(R Z7264 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u65 Z441 65),Z4986,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,(R Z6056 u88 88),Z1350,Z1350⟩,⟨(R u42 Z2156 42),Z6690,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z7411 u16 16) u80 80) u88 88),(R (R (R Z2998 u106 106) u124 124) u126 126),(R (R (R Z2998 u106 106) u124 124) u126 126)⟩⟩,⟨⟨Z574,(R (R (R (R Z5192 u62 62) u63 63) u126 126) u127 127),Z574,Z574⟩,⟨(R u29 Z1472 29),Z6228,(R u29 Z1472 29),(R u29 Z1472 29)⟩,⟨(R u45 Z2312 45),Z6845,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3437,(R (R Z7476 u16 16) u80 80),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3762,(R (R Z7677 u64 64) u88 88),(R Z162 u20 20)⟩,⟨(R u84 Z968 84),(R (R Z5583 u63 63) u127 127),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨(R u103 Z1796 103),Z6412,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u113 Z2556 113),Z7126,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z308,Z4826,(R Z7774 u104 104),Z308⟩,⟨Z1192,(R (R (R (R Z5871 u62 62) u63 63) u126 126) u127 127),Z1192,Z1192⟩,⟨Z1957,Z6562,Z1957,Z1957⟩,⟨(R Z2810 u39 39),(R (R Z7294 u16 16) u80 80),(R Z2810 u39 39),(R Z2810 u39 39)⟩⟩,⟨⟨Z491,(R (R Z5046 u63 63) u127 127),Z491,Z491⟩,⟨Z1380,Z6090,Z1380,Z1380⟩,⟨Z2220,Z6754,Z2220,Z2220⟩,⟨(R u60 Z3062 60),(R (R (R Z7427 u16 16) u80 80) u88 88),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨Z601,Z5247,Z601,Z601⟩,⟨(R u93 Z1496 93),Z6272,(R u93 Z1496 93),(R u93 Z1496 93)⟩,⟨Z2329,(R (R Z6862 u64 64) u104 104),Z2329,Z2329⟩,⟨Z3496,Z7522,Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3578,(R Z7596 u64 64),(R u1 Z38 1)⟩,⟨(R Z692 u16 16),Z5431,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u29 Z1555 29),(R (R (R Z6318 u16 16) u80 80) u104 104),(R u29 Z1555 29),(R u29 Z1555 29)⟩,⟨(R u109 (R u103 Z2423 103) 109),(R (R Z6939 u16 16) u80 80),(R u109 (R u103 Z2423 103) 109),(R u109 (R u103 Z2423 103) 109)⟩⟩,⟨⟨(R u84 Z187 84),Z3861,(R Z7710 u104 104),(R u84 Z187 84)⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5648 u62 62) u126 126),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1830,(R Z6458 u88 88),Z1830,Z1830⟩,⟨(R u113 Z2613 113),(R (R Z7196 u16 16) u80 80),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u103 Z345 103),(R (R Z4875 u63 63) u127 127),(R Z7806 u104 104),(R u103 Z345 103)⟩,⟨(R Z1226 u20 20),Z5994,(R Z1226 u20 20),(R Z1226 u20 20)⟩,⟨(R (R u103 Z2027 103) u104 104),(R Z6604 u104 104),(R (R u103 Z2027 103) u104 104),(R (R u103 Z2027 103) u104 104)⟩,⟨Z2856,(R Z7340 u88 88),Z2856,Z2856⟩⟩,⟨⟨Z536,Z5103,Z536,Z536⟩,⟨Z1410,Z6142,Z1410,Z1410⟩,⟨(R u60 Z2250 60),(R (R Z6787 u16 16) u80 80),(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨Z3319,(R (R Z7447 u16 16) u80 80),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3639,(R Z7643 u88 88),(R u65 Z70 65)⟩,⟨(R Z748 u16 16),Z5469,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z6348 u16 16) u64 64) u80 80),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨(R u49 Z2490 49),(R Z6993 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z263,Z4755,Z7734,Z263⟩,⟨Z1114,Z5712,Z1114,Z1114⟩,⟨Z1858,Z6498,Z1858,Z1858⟩,⟨Z2681,Z7243,Z2681,Z2681⟩⟩,⟨⟨Z380,Z4957,Z7828,Z380⟩,⟨Z1333,(R Z6028 u64 64),Z1333,Z1333⟩,⟨(R Z2054 u39 39),Z6640,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨(R u113 Z2933 113),(R (R Z7398 u16 16) u80 80),(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z558,(R (R Z5146 u62 62) u126 126),Z558,Z558⟩,⟨Z1442,Z6184,Z1442,Z1442⟩,⟨(R Z2290 u106 106),(R Z6825 u88 88),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3384,(R (R (R Z7464 u16 16) u80 80) u104 104),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3715,(R (R Z7661 u88 88) u104 104),(R u65 Z118 65)⟩,⟨(R u84 Z923 84),Z5528,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1754,Z6384,Z1754,Z1754⟩,⟨(R u49 Z2528 49),(R (R Z7072 u16 16) u80 80),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z290,Z4802,Z7751,Z290⟩,⟨Z1154,(R (R Z5785 u63 63) u127 127),Z1154,Z1154⟩,⟨(R u109 (R u103 Z1912 103) 109),Z6536,(R u109 (R u103 Z1912 103) 109),(R u109 (R u103 Z1912 103) 109)⟩,⟨Z2776,(R Z7269 u104 104),Z2776,Z2776⟩⟩,⟨⟨Z455,Z4996,Z455,Z455⟩,⟨Z1354,Z6064,Z1354,Z1354⟩,⟨Z2191,Z6704,Z2191,Z2191⟩,⟨Z3045,(R (R (R Z7415 u16 16) u80 80) u104 104),Z3045,Z3045⟩⟩,⟨⟨Z581,Z5212,Z581,Z581⟩,⟨(R u93 Z1484 93),Z6238,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u109 Z2316 109),Z6849,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3455,(R (R Z7481 u16 16) u80 80),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3773,Z7688,(R Z167 u20 20)⟩,⟨Z979,Z5589,Z979,Z979⟩,⟨(R u103 Z1808 103),(R Z6420 u104 104),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2575,(R Z7145 u104 104),Z2575,Z2575⟩⟩,⟨⟨(R Z324 u39 39),(R (R Z4837 u63 63) u127 127),Z7779,(R Z324 u39 39)⟩,⟨(R Z1197 u88 88),Z5956,(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1969,(R Z6570 u104 104),Z1969,Z1969⟩,⟨Z2817,(R (R Z7298 u16 16) u80 80),Z2817,Z2817⟩⟩,⟨⟨Z502,(R (R (R (R Z5056 u62 62) u63 63) u126 126) u127 127),Z502,Z502⟩,⟨Z1385,(R Z6098 u64 64),Z1385,Z1385⟩,⟨Z2225,(R Z6763 u64 64),Z2225,Z2225⟩,⟨(R u60 Z3072 60),(R (R (R Z7431 u16 16) u80 80) u88 88),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨Z611,(R (R Z5267 u63 63) u127 127),Z611,Z611⟩,⟨Z1500,Z6282,Z1500,Z1500⟩,⟨(R u45 (R u42 Z2334 42) 45),Z6866,(R u45 (R u42 Z2334 42) 45),(R u45 (R u42 Z2334 42) 45)⟩,⟨Z3505,Z7534,Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3538,(R Z7556 u64 64),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z616 u80 80),(R (R Z5302 u63 63) u127 127),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u29 Z1506 29),(R (R Z6298 u16 16) u80 80),(R u29 Z1506 29),(R u29 Z1506 29)⟩,⟨(R u109 Z2364 109),Z6872,(R u109 Z2364 109),(R u109 Z2364 109)⟩⟩,⟨⟨Z176,Z3799,Z7693,Z176⟩,⟨(R u84 Z1018 84),(R (R Z5607 u63 63) u127 127),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1819,Z6432,Z1819,Z1819⟩,⟨(R u49 Z2586 49),(R (R Z7173 u16 16) u80 80),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z331,(R (R Z4848 u63 63) u127 127),(R Z7786 u64 64),Z331⟩,⟨Z1205,(R (R Z5970 u16 16) u80 80),Z1205,Z1205⟩,⟨(R Z1974 u104 104),Z6580,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R u103 Z2832 103),(R (R Z7303 u16 16) u80 80),(R u103 Z2832 103),(R u103 Z2832 103)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5071 u62 62) u126 126),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1393,Z6114,Z1393,Z1393⟩,⟨Z2237,Z6770,Z2237,Z2237⟩,⟨(R u109 (R u93 Z3150 93) 109),(R (R (R Z7436 u16 16) u80 80) u104 104),(R u109 (R u93 Z3150 93) 109),(R u109 (R u93 Z3150 93) 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R Z7609 u104 104),(R u1 Z43 1)⟩,⟨Z714,(R (R Z5441 u62 62) u126 126),Z714,Z714⟩,⟨(R u93 Z1580 93),(R (R Z6328 u16 16) u80 80),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6945 u16 16) u64 64) u80 80),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R u65 Z226 65),Z3875,Z7718,(R u65 Z226 65)⟩,⟨(R u93 Z1070 93),(R (R Z5662 u63 63) u127 127),(R u93 Z1070 93),(R u93 Z1070 93)⟩,⟨Z1835,(R Z6470 u88 88),Z1835,Z1835⟩,⟨Z2626,(R (R (R Z7201 u16 16) u64 64) u80 80),Z2626,Z2626⟩⟩,⟨⟨Z356,(R (R Z4900 u63 63) u127 127),(R Z7812 u104 104),Z356⟩,⟨(R u93 Z1287 93),Z6004,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2043,(R Z6616 u104 104),Z2043,Z2043⟩,⟨Z2871,(R Z7354 u104 104),Z2871,Z2871⟩⟩,⟨⟨Z544,Z5117,Z544,Z544⟩,⟨Z1416,Z6154,Z1416,Z1416⟩,⟨(R u42 Z2255 42),(R (R (R Z6792 u16 16) u64 64) u80 80),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3335,(R (R (R Z7453 u16 16) u80 80) u104 104),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3649,(R Z7648 u88 88),(R u1 Z90 1)⟩,⟨(R Z774 u80 80),(R (R Z5497 u62 62) u126 126),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1653 u80 80) u88 88),Z6358,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u113 Z2507 113),(R Z7010 u104 104),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z276,(R (R Z4766 u62 62) u126 126),(R Z7740 u64 64),Z276⟩,⟨Z1138,(R (R Z5741 u62 62) u126 126),Z1138,Z1138⟩,⟨(R Z1866 u104 104),Z6508,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2719 113),Z7250,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R (R (R Z404 u80 80) u88 88) u104 104),Z4967,Z7840,(R (R (R Z404 u80 80) u88 88) u104 104)⟩,⟨Z1343,(R (R Z6042 u16 16) u80 80),Z1343,Z1343⟩,⟨(R u109 Z2121 109),Z6658,(R u109 Z2121 109),(R u109 Z2121 109)⟩,⟨(R u60 (R u42 Z2949 42) 60),(R (R (R Z7403 u16 16) u80 80) u104 104),(R u60 (R u42 Z2949 42) 60),(R u60 (R u42 Z2949 42) 60)⟩⟩,⟨⟨Z563,Z5161,Z563,Z563⟩,⟨Z1451,(R Z6202 u104 104),Z1451,Z1451⟩,⟨(R u45 Z2297 45),Z6833,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3399,(R (R Z7469 u16 16) u80 80),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3738,(R (R (R Z7666 u64 64) u88 88) u104 104),(R u65 Z129 65)⟩,⟨Z936,Z5542,Z936,Z936⟩,⟨(R (R Z1763 u97 97) u106 106),Z6394,(R (R Z1763 u97 97) u106 106),(R (R Z1763 u97 97) u106 106)⟩,⟨(R u113 Z2549 113),(R (R Z7080 u16 16) u80 80),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z295,(R (R Z4812 u63 63) u127 127),(R Z7765 u64 64),Z295⟩,⟨Z1167,(R (R (R (R Z5816 u62 62) u63 63) u126 126) u127 127),Z1167,Z1167⟩,⟨Z1936,Z6546,Z1936,Z1936⟩,⟨(R Z2784 u126 126),(R Z7277 u64 64),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z471,Z5016,Z471,Z471⟩,⟨Z1359,Z6074,Z1359,Z1359⟩,⟨Z2207,Z6721,Z2207,Z2207⟩,⟨(R (R Z3050 u124 124) u127 127),(R (R Z7420 u16 16) u80 80),(R (R Z3050 u124 124) u127 127),(R (R Z3050 u124 124) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),Z5231,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u93 Z1489 93),Z6254,(R u93 Z1489 93),(R u93 Z1489 93)⟩,⟨(R u109 Z2321 109),(R Z6855 u64 64),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3464,(R (R Z7486 u16 16) u80 80),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,Z7578,(R u65 Z24 65)⟩,⟨(R u45 (R u29 Z634 29) 45),(R (R (R (R Z5312 u62 62) u63 63) u126 126) u127 127),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u93 Z1529 93),(R (R Z6306 u16 16) u80 80),(R u93 Z1529 93),(R u93 Z1529 93)⟩,⟨(R u45 Z2386 45),(R (R Z6932 u16 16) u80 80),(R u45 Z2386 45),(R u45 Z2386 45)⟩⟩,⟨⟨Z180,Z3816,Z7698,Z180⟩,⟨(R u84 Z1025 84),(R (R Z5615 u62 62) u126 126),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1823,Z6442,Z1823,Z1823⟩,⟨(R u49 Z2590 49),(R (R Z7189 u16 16) u80 80),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨(R u103 Z335 103),(R (R Z4858 u63 63) u127 127),(R Z7799 u104 104),(R u103 Z335 103)⟩,⟨Z1215,Z5978,Z1215,Z1215⟩,⟨(R u103 Z2016 103),Z6590,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨Z2843,(R Z7320 u88 88),Z2843,Z2843⟩⟩,⟨⟨Z517,Z5090,Z517,Z517⟩,⟨Z1400,Z6126,Z1400,Z1400⟩,⟨Z2241,(R (R Z6780 u16 16) u80 80),Z2241,Z2241⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7440 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,(R Z7617 u64 64),(R u65 Z63 65)⟩,⟨(R Z720 u80 80),(R (R Z5452 u62 62) u126 126),(R Z720 u80 80),(R Z720 u80 80)⟩,⟨(R u93 Z1591 93),(R (R Z6336 u16 16) u80 80),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2467,Z6965,Z2467,Z2467⟩⟩,⟨⟨Z244,Z4737,(R Z7722 u64 64),Z244⟩,⟨(R u93 Z1083 93),(R (R Z5671 u63 63) u127 127),(R u93 Z1083 93),(R u93 Z1083 93)⟩,⟨Z1844,(R Z6480 u88 88),Z1844,Z1844⟩,⟨Z2660,(R Z7229 u88 88),Z2660,Z2660⟩⟩,⟨⟨Z363,Z4911,Z7818,Z363⟩,⟨(R Z1304 u81 81),Z6014,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2047,(R Z6624 u104 104),Z2047,Z2047⟩,⟨(R (R Z2891 u88 88) u104 104),(R Z7374 u104 104),(R (R Z2891 u88 88) u104 104),(R (R Z2891 u88 88) u104 104)⟩⟩,⟨⟨Z548,(R (R Z5126 u63 63) u127 127),Z548,Z548⟩,⟨(R u60 Z1423 60),Z6162,(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u60 Z2259 60),Z6812,(R u60 Z2259 60),(R u60 Z2259 60)⟩,⟨Z3352,(R (R Z7457 u16 16) u80 80),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3672,(R Z7653 u88 88),(R u1 Z101 1)⟩,⟨(R (R Z905 u17 17) u20 20),(R (R (R (R Z5508 u62 62) u63 63) u126 126) u127 127),(R (R Z905 u17 17) u20 20),(R (R Z905 u17 17) u20 20)⟩,⟨(R (R Z1657 u80 80) u88 88),Z6366,(R (R Z1657 u80 80) u88 88),(R (R Z1657 u80 80) u88 88)⟩,⟨(R u113 Z2515 113),Z7017,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z283,Z4772,(R Z7744 u104 104),Z283⟩,⟨(R Z1142 u88 88),(R (R Z5748 u62 62) u126 126),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1871,Z6520,Z1871,Z1871⟩,⟨Z2750,(R Z7257 u104 104),Z2750,Z2750⟩⟩,⟨⟨Z429,Z4979,(R Z7852 u64 64),Z429⟩,⟨Z1347,Z6048,Z1347,Z1347⟩,⟨(R u42 Z2150 42),(R Z6670 u64 64),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R (R Z2994 u124 124) u126 126),(R (R Z7408 u16 16) u80 80),(R (R Z2994 u124 124) u126 126),(R (R Z2994 u124 124) u126 126)⟩⟩,⟨⟨Z568,(R (R Z5186 u63 63) u127 127),Z568,Z568⟩,⟨(R u29 Z1468 29),Z6218,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u45 Z2304 45),Z6841,(R u45 Z2304 45),(R u45 Z2304 45)⟩,⟨Z3432,(R (R (R Z7473 u16 16) u64 64) u80 80),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z150,Z3759,(R (R Z7672 u64 64) u88 88),Z150⟩,⟨(R (R Z960 u17 17) u20 20),(R (R Z5576 u63 63) u127 127),(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨(R (R Z1788 u33 33) u39 39),(R Z6404 u88 88),(R (R Z1788 u33 33) u39 39),(R (R Z1788 u33 33) u39 39)⟩,⟨(R u113 Z2553 113),Z7105,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z299,Z4822,(R Z7771 u104 104),Z299⟩,⟨Z1186,(R (R (R (R Z5862 u62 62) u63 63) u126 126) u127 127),Z1186,Z1186⟩,⟨Z1946,Z6556,Z1946,Z1946⟩,⟨Z2791,(R Z7282 u64 64),Z2791,Z2791⟩⟩,⟨⟨Z480,(R (R Z5027 u62 62) u126 126),Z480,Z480⟩,⟨Z1368,Z6084,Z1368,Z1368⟩,⟨Z2212,(R (R Z6749 u16 16) u80 80),Z2212,Z2212⟩,⟨(R u60 Z3056 60),(R (R (R Z7424 u16 16) u80 80) u88 88),(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z595,Z5243,Z595,Z595⟩,⟨(R u93 Z1493 93),(R Z6262 u104 104),(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2325 109),(R Z6859 u104 104),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3489,(R Z7505 u88 88),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3572,(R Z7589 u104 104),Z35⟩,⟨(R u109 (R u93 Z663 93) 109),Z5427,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R Z1552 u126 126),(R (R Z6314 u16 16) u80 80),(R Z1552 u126 126),(R Z1552 u126 126)⟩,⟨(R u109 Z2412 109),(R (R Z6936 u16 16) u80 80),(R u109 Z2412 109),(R u109 Z2412 109)⟩⟩,⟨⟨(R u84 Z184 84),Z3830,(R Z7707 u104 104),(R u84 Z184 84)⟩,⟨(R u84 Z1035 84),(R (R Z5642 u63 63) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨Z1827,(R Z6452 u88 88),Z1827,Z1827⟩,⟨(R u113 Z2604 113),(R (R Z7193 u16 16) u80 80),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z4867 u63 63) u127 127),(R Z7803 u104 104),(R u103 Z342 103)⟩,⟨(R Z1222 u20 20),Z5988,(R Z1222 u20 20),(R Z1222 u20 20)⟩,⟨(R (R u103 Z2024 103) u104 104),(R Z6598 u64 64),(R (R u103 Z2024 103) u104 104),(R (R u103 Z2024 103) u104 104)⟩,⟨Z2850,(R Z7334 u88 88),Z2850,Z2850⟩⟩,⟨⟨Z522,Z5098,Z522,Z522⟩,⟨Z1407,Z6134,Z1407,Z1407⟩,⟨(R u42 Z2246 42),(R (R Z6784 u16 16) u80 80),(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R Z7444 u16 16) u80 80),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R Z7636 u88 88),(R u65 Z67 65)⟩,⟨(R Z745 u16 16),(R (R Z5462 u62 62) u126 126),(R Z745 u16 16),(R Z745 u16 16)⟩,⟨(R Z1627 u16 16),(R (R Z6343 u16 16) u80 80),(R Z1627 u16 16),(R Z1627 u16 16)⟩,⟨(R (R Z2485 u80 80) u104 104),Z6982,(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z256,(R (R Z4750 u63 63) u127 127),(R Z7731 u64 64),Z256⟩,⟨Z1107,(R (R Z5704 u63 63) u127 127),Z1107,Z1107⟩,⟨Z1852,(R Z6488 u88 88),Z1852,Z1852⟩,⟨(R u84 Z2670 84),(R Z7233 u88 88),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z372,(R (R Z4936 u63 63) u127 127),(R Z7822 u64 64),Z372⟩,⟨Z1323,Z6022,Z1323,Z1323⟩,⟨(R Z2051 u39 39),Z6632,(R Z2051 u39 39),(R Z2051 u39 39)⟩,⟨(R u113 Z2921 113),Z7386,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z555,Z5138,Z555,Z555⟩,⟨(R u60 Z1432 60),Z6178,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨Z2277,(R (R Z6821 u88 88) u104 104),Z2277,Z2277⟩,⟨Z3373,(R (R (R Z7461 u16 16) u80 80) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3691,(R Z7658 u88 88),(R u65 Z115 65)⟩,⟨(R u84 Z920 84),Z5522,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨(R Z1735 u33 33),Z6378,(R Z1735 u33 33),(R Z1735 u33 33)⟩,⟨(R u49 Z2524 49),Z7066,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z287,Z4799,Z7748,Z287⟩,⟨Z1146,(R (R Z5759 u62 62) u126 126),Z1146,Z1146⟩,⟨(R u109 Z1905 109),(R Z6530 u64 64),(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2770,(R Z7265 u104 104),Z2770,Z2770⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4989 u62 62) u126 126),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1351,Z6058,Z1351,Z1351⟩,⟨(R u42 Z2158 42),Z6692,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨Z2999,(R (R Z7412 u16 16) u80 80),Z2999,Z2999⟩⟩,⟨⟨Z575,Z5208,Z575,Z575⟩,⟨(R u29 Z1473 29),(R Z6230 u64 64),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u109 Z2313 109),Z6846,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3451,(R (R Z7477 u16 16) u80 80),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3763,(R Z7679 u88 88),(R Z164 u20 20)⟩,⟨(R u84 Z969 84),(R (R (R (R Z5586 u62 62) u63 63) u126 126) u127 127),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨(R u103 Z1797 103),Z6414,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u113 Z2557 113),(R Z7129 u104 104),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z321,Z4827,(R (R Z7775 u64 64) u104 104),Z321⟩,⟨Z1193,Z5879,Z1193,Z1193⟩,⟨Z1960,Z6564,Z1960,Z1960⟩,⟨(R (R Z2811 u39 39) u63 63),(R (R (R Z7295 u16 16) u80 80) u88 88),(R (R Z2811 u39 39) u63 63),(R (R Z2811 u39 39) u63 63)⟩⟩,⟨⟨Z496,Z5047,Z496,Z496⟩,⟨Z1381,Z6092,Z1381,Z1381⟩,⟨Z2221,Z6755,Z2221,Z2221⟩,⟨(R u60 Z3066 60),(R (R (R Z7428 u16 16) u80 80) u88 88),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨Z605,Z5254,Z605,Z605⟩,⟨(R u93 Z1497 93),Z6276,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u45 (R u42 Z2330 42) 45),Z6863,(R u45 (R u42 Z2330 42) 45),(R u45 (R u42 Z2330 42) 45)⟩,⟨Z3498,Z7524,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3589,(R Z7604 u64 64),(R u1 Z39 1)⟩,⟨(R Z693 u16 16),Z5432,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u29 Z1556 29),(R (R (R Z6319 u16 16) u80 80) u104 104),(R u29 Z1556 29),(R u29 Z1556 29)⟩,⟨Z2435,(R (R Z6940 u16 16) u80 80),Z2435,Z2435⟩⟩,⟨⟨Z189,Z3863,Z7712,Z189⟩,⟨(R u84 Z1039 84),(R (R Z5649 u63 63) u127 127),(R u84 Z1039 84),(R u84 Z1039 84)⟩,⟨Z1831,(R Z6460 u88 88),Z1831,Z1831⟩,⟨(R u113 Z2614 113),(R (R Z7197 u16 16) u80 80),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u103 Z346 103),Z4890,(R (R Z7807 u64 64) u104 104),(R u103 Z346 103)⟩,⟨(R Z1227 u20 20),Z5996,(R Z1227 u20 20),(R Z1227 u20 20)⟩,⟨(R (R u103 Z2028 103) u104 104),(R Z6606 u104 104),(R (R u103 Z2028 103) u104 104),(R (R u103 Z2028 103) u104 104)⟩,⟨Z2859,(R Z7341 u88 88),Z2859,Z2859⟩⟩,⟨⟨Z539,Z5104,Z539,Z539⟩,⟨Z1411,Z6144,Z1411,Z1411⟩,⟨Z2251,(R (R Z6788 u16 16) u80 80),Z2251,Z2251⟩,⟨Z3320,(R (R Z7448 u16 16) u80 80),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3641,(R (R Z7644 u88 88) u104 104),(R u65 Z71 65)⟩,⟨Z767,(R (R Z5472 u63 63) u127 127),Z767,Z767⟩,⟨(R (R Z1631 u16 16) u64 64),Z6350,(R (R Z1631 u16 16) u64 64),(R (R Z1631 u16 16) u64 64)⟩,⟨(R u49 Z2491 49),Z6994,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z267,Z4756,Z7735,Z267⟩,⟨Z1116,(R (R Z5715 u62 62) u126 126),Z1116,Z1116⟩,⟨Z1859,Z6500,Z1859,Z1859⟩,⟨(R u49 Z2682 49),Z7245,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z4960,Z7830,(R (R Z400 u80 80) u88 88)⟩,⟨Z1335,Z6030,Z1335,Z1335⟩,⟨(R Z2055 u39 39),Z6644,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u113 Z2934 113),(R (R (R Z7399 u16 16) u80 80) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z559,(R (R Z5147 u63 63) u127 127),Z559,Z559⟩,⟨(R u84 Z1444 84),Z6190,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6828 u64 64) u88 88),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨Z3385,(R (R (R Z7465 u16 16) u80 80) u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3716,(R (R Z7662 u88 88) u104 104),(R u65 Z125 65)⟩,⟨(R u84 Z924 84),(R (R Z5530 u62 62) u126 126),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨(R (R Z1759 u97 97) u106 106),Z6386,(R (R Z1759 u97 97) u106 106),(R (R Z1759 u97 97) u106 106)⟩,⟨(R u49 Z2529 49),(R (R Z7073 u16 16) u80 80),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z291,Z4803,(R Z7753 u64 64),Z291⟩,⟨Z1155,(R (R (R (R Z5788 u62 62) u63 63) u126 126) u127 127),Z1155,Z1155⟩,⟨(R u109 Z1917 109),(R Z6538 u104 104),(R u109 Z1917 109),(R u109 Z1917 109)⟩,⟨Z2779,(R Z7270 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z459,(R (R Z5001 u63 63) u127 127),Z459,Z459⟩,⟨Z1355,Z6066,Z1355,Z1355⟩,⟨Z2197,(R Z6706 u64 64),Z2197,Z2197⟩,⟨(R (R Z3046 u124 124) u127 127),(R (R Z7416 u16 16) u80 80),(R (R Z3046 u124 124) u127 127),(R (R Z3046 u124 124) u127 127)⟩⟩,⟨⟨Z585,Z5213,Z585,Z585⟩,⟨(R u93 Z1485 93),Z6242,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u109 Z2317 109),Z6850,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3458,(R (R (R Z7482 u16 16) u64 64) u80 80),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z172,Z3774,(R Z7689 u104 104),Z172⟩,⟨Z980,(R (R Z5596 u62 62) u126 126),Z980,Z980⟩,⟨(R u103 Z1809 103),Z6422,(R u103 Z1809 103),(R u103 Z1809 103)⟩,⟨(R u49 Z2576 49),(R Z7148 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R Z325 u39 39),Z4838,(R Z7781 u64 64),(R Z325 u39 39)⟩,⟨(R Z1198 u88 88),Z5958,(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1970,(R Z6572 u104 104),Z1970,Z1970⟩,⟨(R u103 Z2819 103),(R (R (R Z7299 u16 16) u80 80) u104 104),(R u103 Z2819 103),(R u103 Z2819 103)⟩⟩,⟨⟨Z506,Z5058,Z506,Z506⟩,⟨Z1388,Z6106,Z1388,Z1388⟩,⟨Z2230,(R (R Z6764 u16 16) u80 80),Z2230,Z2230⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R (R Z7432 u16 16) u80 80) u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z5275 u62 62) u126 126),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u29 Z1501 29),Z6284,(R u29 Z1501 29),(R u29 Z1501 29)⟩,⟨(R u45 (R u42 Z2336 42) 45),(R Z6868 u64 64),(R u45 (R u42 Z2336 42) 45),(R u45 (R u42 Z2336 42) 45)⟩,⟨Z3506,(R Z7538 u64 64),Z3506,Z3506⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37574 ok37574)
