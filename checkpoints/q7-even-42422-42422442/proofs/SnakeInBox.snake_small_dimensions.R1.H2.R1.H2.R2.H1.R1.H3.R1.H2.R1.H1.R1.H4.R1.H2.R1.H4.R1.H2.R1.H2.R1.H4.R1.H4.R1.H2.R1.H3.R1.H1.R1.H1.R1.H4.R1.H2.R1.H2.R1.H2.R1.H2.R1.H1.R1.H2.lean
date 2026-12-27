import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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

-- A reusable local statement. The two lists of six distinct neighbors
-- certify the decomposition directly, without choosing a cube isometry.
def neighborhood (x : Nat) (ns : List Nat) : Prop :=
  ns.Nodup ∧ ns.length = 6 ∧ ∀ y ∈ ns, adjacent x y
instance (x ns) : Decidable (neighborhood x ns) := by unfold neighborhood; infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem exclusive_demand (w : List Nat) (x y : Nat) (shared left right : List Nat)
    (nx : neighborhood x (shared ++ left)) (ny : neighborhood y (shared ++ right))
    (dx : w.countP (adjacent x) ≤ 2) (dy : w.countP (adjacent y) ≤ 2) :
    4 - missing w shared ≤ missing w left ∧
    4 - missing w shared ≤ missing w right := by
  have a := demand w _ x nx dx
  have c := demand w _ y ny dy
  rw [missing_append] at a c
  omega

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem pair_geometry (b : Bool) :
    odd6 (fstPort b) = odd6 (sndPort b) ∧
    (List.range 6).countP (fstPort b ^^^ sndPort b).testBit = 2 ∧
    (common b).length = 2 ∧ (exclL b).length = 4 ∧ (exclR b).length = 4 ∧
    (region b).Nodup ∧
    neighborhood (fstPort b) (common b ++ exclL b) ∧
    neighborhood (sndPort b) (common b ++ exclR b) := by
  cases b <;> decide

structure PoolCut (w : List Nat) (b : Bool) : Prop where
  eight : missing w (columns b) = 8
  left : 4 - missing w (common b) ≤ missing w (exclL b)
  right : 4 - missing w (common b) ≤ missing w (exclR b)
  outer : missing w (outside b) ≤ missing w (common b)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs b
  obtain ⟨_,_,_,_,_,_,nx,ny⟩ := pair_geometry b
  obtain ⟨dl,dr⟩ := exclusive_demand w _ _ _ _ _ nx ny
    (degree _ (by cases b <;> decide)) (degree _ (by cases b <;> decide))
  have sub : region b ++ outside b ⊆ columns b := by cases b <;> decide
  have nod : (region b ++ outside b).Nodup := by cases b <;> decide
  have bound : missing w (region b ++ outside b) ≤ missing w (columns b) := by
    apply List.Nodup.length_le_of_subset (nod.sublist List.filter_sublist)
    intro x hx
    obtain ⟨m,u⟩ := List.mem_filter.mp hx
    exact List.mem_filter.mpr ⟨sub m,u⟩
  simp only [region,missing_append] at bound
  exact ⟨eight,dl,dr,by omega⟩
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s26808 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 113262785364046) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1044931881915957412) (lf 1144006674933071902) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 131405666967695) (lf 8781587005880947834894) (lf 131405666967695) (lf 131405666967695)) (lf 2007157)) (node (node (lf 7379382255801213173892) (lf 810734804009205776) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 7449403407) (lf 1008918477992099916) (lf 7449403407) (lf 7449403407)) (node (lf 679959) (lf 6494019616045590200356) (lf 679959) (lf 679959)) (lf 3178773)) (node (node (lf 44531361882121) (lf 123155503644700) (lf 44531361882121) (lf 44531361882121)) (node (lf 106115557187765) (lf 927847088837476410) (lf 106115557187765) (lf 106115557187765)) (node (lf 778319) (lf 1071964476071067716) (lf 778319) (lf 778319)) (lf 3162467)) (node (node (lf 3959676955) (lf 927828389891653660) (lf 3959676955) (lf 3959676955)) (node (lf 57729259987013) (lf 12617580552) (lf 57729259987013) (lf 57729259987013)) (lf 128108541542568) (lf 123158389784672))) (node (node (node (lf 1089541) (lf 109964250579016) (lf 1089541) (lf 1089541)) (node (lf 26941055131685) (lf 1008905283181477918) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523123217) (lf 104464745218086) (lf 44535523123217) (lf 44535523123217)) (lf 206715971502168)) (node (node (lf 13624500363) (lf 810742500590714896) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 7527109346167288709164) (lf 1466419) (lf 1466419)) (node (lf 9076798002143725928598) (lf 9003074047650059616292) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 3457325)) (node (node (lf 936828446616682632) (lf 112161461567564) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 1040447) (lf 954873085050912840) (lf 1040447) (lf 1040447)) (lf 1892581) (lf 3187075)) (node (node (lf 10551960982613777399822) (lf 105564659351580) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 7969930299079227113608) (lf 12617613324) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 893029) (lf 113262784528412))) (node (node (node (lf 13221798021) (lf 954876383787122766) (lf 13221798021) (lf 13221798021)) (node (lf 95119232770189) (lf 7822338308443889827870) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858284177) (lf 127555160834096) (lf 114912858284177) (lf 114912858284177)) (lf 208914994790492)) (node (node (lf 112711552835717) (lf 864793392700669968) (lf 112711552835717) (lf 112711552835717)) (node (lf 103915996881045) (lf 9371873825534146887724) (lf 103915996881045) (lf 103915996881045)) (node (lf 761883) (lf 8707718980185845383210) (lf 761883) (lf 761883)) (lf 3490121)) (node (node (lf 117108257235091) (lf 112162266873932) (lf 117108257235091) (lf 117108257235091)) (node (lf 1614019) (lf 8265096220299510841420) (lf 1614019) (lf 1614019)) (lf 7047258181) (lf 107212585435152)) (node (node (lf 1351717) (lf 900822184887795740) (lf 1351717) (lf 1351717)) (node (lf 59928551710789) (lf 7674638245168773726220) (lf 59928551710789) (lf 59928551710789)) (lf 8523735119) (lf 1144021518340046878))) (node (node (node (lf 9740205138888510980100) (lf 954846693550620688) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288686631) (lf 105565599891514) (lf 3288686631) (lf 3288686631)) (node (lf 1728659) (lf 127556100358206) (lf 1728659) (lf 1728659)) (lf 2080960)) (node (node (lf 113809185431687) (lf 7822338300747308433424) (lf 113809185431687) (lf 113809185431687)) (node (lf 11585104751532957843482) (lf 918844287226576968) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956932425629850) (lf 9002866888664269963312) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3490133)) (node (node (lf 10671562903) (lf 954873082366558280) (lf 10671562903) (lf 10671562903)) (node (lf 8412634141899923931268) (lf 116011094638640) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 7047274567) (lf 11275624600)) (node (node (lf 8412526040113556504708) (lf 1144024264971190300) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 130306155323533) (lf 104463134605326) (lf 130306155323533) (lf 130306155323533)) (lf 7449747505) (lf 878304193461829676)))) (node (node (node (node (lf 1335429) (lf 116561320247380) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 7379472335485979164702) (lf 1400875) (lf 1400875)) (node (lf 8781650092566125297862) (lf 8560054943508725055508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 134706483601589)) (node (node (lf 7379454317793767399556) (lf 7526983229984559317008) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 401453) (lf 1008922876038611028) (lf 401453) (lf 401453)) (node (lf 1827033) (lf 9002776810074652622884) (lf 1827033) (lf 1827033)) (lf 3473693)) (node (node (lf 10035389090457605734408) (lf 98966650945566) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 105565801365684) (lf 7822320309438543102010) (lf 105565801365684) (lf 105565801365684)) (node (lf 1827023) (lf 1062977068025610344) (lf 1827023) (lf 1827023)) (lf 3375473)) (node (node (lf 12550627475) (lf 94569274638364) (lf 12550627475) (lf 12550627475)) (node (lf 57729796874249) (lf 846770197561163784) (lf 57729796874249) (lf 57729796874249)) (lf 7181262891) (lf 11275624476))) (node (node (node (lf 4630618117) (lf 116561118134307) (lf 4630618117) (lf 4630618117)) (node (lf 59926403964965) (lf 7527109338470707314718) (lf 59926403964965) (lf 59926403964965)) (node (lf 5436448841) (lf 96768432144426) (lf 5436448841) (lf 5436448841)) (lf 8523833403)) (node (node (lf 15944059559941) (lf 7600833256674315042832) (lf 15944059559941) (lf 15944059559941)) (node (lf 133603213615283) (lf 918839888643194924) (lf 133603213615283) (lf 133603213615283)) (node (lf 729173) (lf 882808892198256678) (lf 729173) (lf 729173)) (lf 3391803)) (node (node (lf 936845489248239752) (lf 98967590469676) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 140200686117051) (lf 1144026468424073292) (lf 140200686117051) (lf 140200686117051)) (lf 1876131) (lf 3441021)) (node (node (lf 105014032031887) (lf 954857684640038940) (lf 105014032031887) (lf 105014032031887)) (node (lf 8560262142083443753096) (lf 129751768203276) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 7315497005) (lf 139651063988252))) (node (node (node (lf 4764852231) (lf 1008922877850550356) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577765) (lf 837764099965665324) (lf 130304007577765) (lf 130304007577765)) (node (lf 123709085556881) (lf 12617924658) (lf 123709085556881) (lf 123709085556881)) (lf 14093884496544365527102)) (node (node (lf 918828891648401546) (lf 8264979093723850162192) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 846776247694688404) (lf 105565599989818) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 614427) (lf 9003056036550084984874) (lf 614427) (lf 614427)) (lf 3440973)) (node (node (lf 117110136316053) (lf 139650057568382) (lf 117110136316053) (lf 117110136316053)) (node (lf 46734412161093) (lf 116011094310920) (lf 46734412161093) (lf 46734412161093)) (lf 7852564549) (lf 107214464483344)) (node (node (lf 10773348923200854310916) (lf 1008908577555300380) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827885064449117683724) (lf 882808890453426188) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 140203773485263) (lf 102265857007674))) (node (node (node (lf 110512261111943) (lf 92368640638992) (lf 110512261111943) (lf 110512261111943)) (node (lf 3288653839) (lf 1144016571208810554) (lf 3288653839) (lf 3288653839)) (node (lf 102762089264516544363790356) (lf 114362363281476) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 3252619)) (node (node (lf 711647915559436422) (lf 8265096187314162008080) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 138001394393259) (lf 927853685504589900) (lf 138001394393259) (lf 138001394393259)) (node (lf 6510321693) (lf 8707908134668730171440) (lf 6510321693) (lf 6510321693)) (lf 3424599)) (node (node (lf 711652314142883974) (lf 954875281389813836) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 5302198343) (lf 116011228954686) (lf 5302198343) (lf 5302198343)) (lf 15638257831) (lf 107213927677996)) (node (node (lf 126455112851618) (lf 1144027563506122780) (lf 126455112851618) (lf 126455112851618)) (node (lf 130306960629901) (lf 846766899428884494) (lf 130306960629901) (lf 130306960629901)) (lf 7047094321) (lf 927848737165393964)))) (node (node (node (node (lf 1335431) (lf 107215270133818) (lf 1335431) (lf 1335431)) (node (lf 102815948431499) (lf 8264916051025648255006) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092016033906830) (lf 96768029491236) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 134706416484532)) (node (node (lf 9597722763) (lf 774711504548495376) (lf 9597722763) (lf 9597722763)) (node (lf 97318390276241) (lf 105565197271084) (lf 97318390276241) (lf 97318390276241)) (node (lf 1728711) (lf 9002803831672416895012) (lf 1728711) (lf 1728711)) (lf 3408159)) (node (node (lf 97316511015049) (lf 927828394858102814) (lf 97316511015049) (lf 97316511015049)) (node (lf 1564735) (lf 8265060181606887161914) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 1099008064067895404) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3482023)) (node (node (lf 10478164980977407000588) (lf 109962437656604) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 110514274869385) (lf 78074720927756) (lf 110514274869385) (lf 110514274869385)) (lf 15906726059) (lf 12080930844))) (node (node (node (lf 10000343173) (lf 123158390112352) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416781) (lf 900825489194156062) (lf 59926672416781) (lf 59926672416781)) (node (lf 6510223433) (lf 129753781469226) (lf 6510223433) (lf 6510223433)) (lf 16846315707)) (node (node (lf 42334217805837) (lf 837768496401563664) (lf 42334217805837) (lf 42334217805837)) (node (lf 8929061900174174208146) (lf 7822320301741961707564) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 15101272277) (lf 7010555475006696325162) (lf 15101272277) (lf 15101272277)) (lf 3350935)) (node (node (lf 12013707411) (lf 918828892184739884) (lf 12013707411) (lf 12013707411)) (node (lf 139650863194270) (lf 7822338331533634011208) (lf 139650863194270) (lf 139650863194270)) (lf 1892515) (lf 3359103)) (node (node (lf 999903581552427150) (lf 12886376476) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 99740291179273090748661770) (lf 6493992581253686394892) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 130307833233580) (lf 837759151492251678))) (node (node (node (lf 13355786375) (lf 92369178460176) (lf 13355786375) (lf 13355786375)) (node (lf 130303739076749) (lf 1008900885806055468) (lf 130303739076749) (lf 130303739076749)) (node (lf 1008921229322190992) (lf 13154877508) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114816751)) (node (node (lf 1140973575) (lf 954868683783176208) (lf 1140973575) (lf 1140973575)) (node (lf 1098981675319459988) (lf 1008908583192756282) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1810635) (lf 855787295105073200) (lf 1810635) (lf 1810635)) (lf 3408207)) (node (node (lf 954862087250813074) (lf 954865385785163834) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 117111747322053) (lf 14966669354) (lf 117111747322053) (lf 117111747322053)) (lf 15638241477) (lf 107215269789712)) (node (node (lf 99517145063557) (lf 113262583201820) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724082885) (lf 1071960074803331084) (lf 114912724082885) (lf 114912724082885)) (lf 131407344877774) (lf 116559508168788))) (node (node (node (lf 92919001325701) (lf 105562780172304) (lf 92919001325701) (lf 92919001325701)) (node (lf 4228210727) (lf 116561118822484) (lf 4228210727) (lf 4228210727)) (node (lf 9003002018649834406084) (lf 129756331606096) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3514795)) (node (node (lf 927828394321764486) (lf 94568200896540) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 102816351084699) (lf 954876382780489806) (lf 102816351084699) (lf 102816351084699)) (node (lf 761933) (lf 9003083061446384140336) (lf 761933) (lf 761933)) (lf 3318163)) (node (node (lf 972861642219094152) (lf 1008922874964869204) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13893181639) (lf 127557510332520) (lf 13893181639) (lf 13893181639)) (lf 15503777959) (lf 107214867202106)) (node (node (lf 92919941079177) (lf 98967322083358) (lf 92919941079177) (lf 92919941079177)) (node (lf 8707854109071898132620) (lf 8781415869095107444750) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 1657385142991847472) (lf 1008913530458210348)))) (node (node (node (node (lf 1597579) (lf 954870335869190202) (lf 1597579) (lf 1597579)) (node (lf 1053936882281627786) (lf 900818892124389406) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5436465229) (lf 127554355527716) (lf 5436465229) (lf 5436465229)) (lf 17114783975)) (node (node (lf 10403045515) (lf 918826692624613392) (lf 10403045515) (lf 10403045515)) (node (lf 97318323159184) (lf 954862088592457772) (lf 97318323159184) (lf 97318323159184)) (node (lf 1826967) (lf 1062952877159186468) (lf 1826967) (lf 1826967)) (lf 3522847)) (node (node (lf 114908697043081) (lf 12080971928) (lf 114908697043081) (lf 114908697043081)) (node (lf 4228341791) (lf 8265096210403906191418) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457315920) (lf 8707908152260916215888) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3424633)) (node (node (lf 1279072873654419468) (lf 123156577386524) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 114912455598217) (lf 90169349013516) (lf 114912455598217) (lf 114912455598217)) (lf 16846250155) (lf 13087801372))) (node (node (node (lf 11074117765) (lf 954875282128011340) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786243596) (lf 1144019869072605214) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 114912858317001) (lf 12617908272) (lf 114912858317001) (lf 114912858317001)) (lf 208915397509228)) (node (node (lf 112711552835723) (lf 927840488949137424) (lf 112711552835723) (lf 112711552835723)) (node (lf 134702859460787) (lf 7822338316140471222316) (lf 134702859460787) (lf 134702859460787)) (node (lf 15101272217) (lf 1044938479052324906) (lf 15101272217) (lf 15101272217)) (lf 3375433)) (node (node (lf 46731190509587) (lf 1144008873553674284) (lf 46731190509587) (lf 46731190509587)) (node (lf 12953559217) (lf 8265096218100487585864) (lf 12953559217) (lf 12953559217)) (lf 1990851) (lf 3473791)) (node (node (lf 1351843) (lf 116560312827932) (lf 1351843) (lf 1351843)) (node (lf 13893197963) (lf 6494019602851450667020) (lf 13893197963) (lf 13893197963)) (lf 130307430383788) (lf 918841536971112478))) (node (node (node (lf 11208417415) (lf 105563317993488) (lf 11208417415) (lf 11208417415)) (node (lf 8707655931444491223180) (lf 109963243749448) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 680003) (lf 15973449838) (lf 680003) (lf 680003)) (lf 17114718399)) (node (node (lf 5301854223) (lf 7822320286348798918672) (lf 5301854223) (lf 5301854223)) (node (lf 1396149972701069334) (lf 113262584037454) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 1728667) (lf 1062952877964492848) (lf 1728667) (lf 1728667)) (lf 3539279)) (node (node (lf 2080563219) (lf 112163072180300) (lf 2080563219) (lf 2080563219)) (node (lf 125908377247941) (lf 14161526846) (lf 125908377247941) (lf 125908377247941)) (lf 15906676901) (lf 1008913528579162128)) (node (node (lf 6641602578041397330052) (lf 918844280247222300) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 130306155323589) (lf 91268994875406) (lf 130306155323589) (lf 130306155323589)) (lf 7449976913) (lf 123156577386563))) (node (node (node (lf 110511187435657) (lf 1008885487810871312) (lf 110511187435657) (lf 110511187435657)) (node (lf 7449600043) (lf 954873083440300104) (lf 7449600043) (lf 7449600043)) (node (lf 9003002017000365523092) (lf 134155988795496) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3440913)) (node (node (lf 26939175854093) (lf 109961363914780) (lf 26939175854093) (lf 26939175854093)) (node (lf 9224227824150620029082) (lf 1144030865665278036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101305037) (lf 1062953978281427006) (lf 15101305037) (lf 15101305037)) (lf 3473761)) (node (node (lf 118757524668552) (lf 98966649946140) (lf 118757524668552) (lf 118757524668552)) (node (lf 13893165191) (lf 76974940848136) (lf 13893165191) (lf 13893165191)) (lf 860233) (lf 109964250251336)) (node (node (lf 128104984289445) (lf 918826693564137502) (lf 128104984289445) (lf 128104984289445)) (node (lf 100949364644900102929465414) (lf 1044938477173276686) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16443662515) (lf 12886376483))))) (node (node (node (node (node (lf 1106053) (lf 116560312827939) (lf 1106053) (lf 1106053)) (node (lf 1044928033423917192) (lf 810742501530239006) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 113813078204559) (lf 9002947934765865107470) (lf 113813078204559) (lf 113813078204559)) (lf 958579)) (node (node (lf 7379454313395251101828) (lf 6862900443329807499280) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 7449600015) (lf 1144026466813460556) (lf 7449600015) (lf 7449600015)) (node (lf 581655) (lf 846770199440212004) (lf 581655) (lf 581655)) (lf 3375389)) (node (node (lf 82209907429028706310520840) (lf 139648178307100) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 106115557187757) (lf 954868686601748538) (lf 106115557187757) (lf 106115557187757)) (node (lf 1040479) (lf 1044949475376562256) (lf 1040479) (lf 1040479)) (lf 3228003)) (node (node (lf 10671579283) (lf 954849988058529820) (lf 10671579283) (lf 10671579283)) (node (lf 57729796874309) (lf 104462731952136) (lf 57729796874309) (lf 57729796874309)) (lf 128108541313192) (lf 139648916717694))) (node (node (node (lf 872488965) (lf 112163072270412) (lf 872488965) (lf 872488965)) (node (lf 26941055131661) (lf 1144013272002838558) (lf 26941055131661) (lf 26941055131661)) (node (lf 6510223439) (lf 114360350015526) (lf 6510223439) (lf 6510223439)) (lf 2056315)) (node (node (lf 7453250302387237781643) (lf 6862963493724590800912) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3959840787) (lf 8264979109117012951084) (lf 3959840787) (lf 3959840787)) (node (lf 1777753) (lf 846770199574429734) (lf 1777753) (lf 1777753)) (lf 3457327)) (node (node (lf 7674638247921714299016) (lf 116559508078676) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 8523341855) (lf 1144024269400817736) (lf 8523341855) (lf 8523341855)) (lf 1925349) (lf 3375485)) (node (node (lf 10551960982613777367054) (lf 900814488306286620) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8560226109437932765320) (lf 104463000387596) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 893005) (lf 116559171977244))) (node (node (node (lf 7231862348606289805445) (lf 1008919579315667022) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130303739125925) (lf 7822347315643144585246) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573265) (lf 129754184122416) (lf 123709085573265) (lf 123709085573265)) (lf 2089087)) (node (node (lf 774698310208405636) (lf 7379535378184181071888) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702859460773) (lf 8265096202707324796972) (lf 134702859460773) (lf 134702859460773)) (node (lf 680011) (lf 9002866885365735079978) (lf 680011) (lf 680011)) (lf 3244363)) (node (node (lf 117110136283283) (lf 113261778501710) (lf 117110136283283) (lf 117110136283283)) (node (lf 1630403) (lf 9371900864724097204300) (lf 1630403) (lf 1630403)) (lf 7047258149) (lf 107212047613968)) (node (node (lf 1315106069726666786) (lf 918836583665713180) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 59928551661581) (lf 8707655913298387664908) (lf 59928551661581) (lf 59928551661581)) (lf 1040495) (lf 94569275613228))) (node (node (node (lf 84122371432583) (lf 1008889889079164944) (lf 84122371432583) (lf 84122371432583)) (node (lf 4228259883) (lf 900822191330361402) (lf 4228259883) (lf 4228259883)) (node (lf 1744981) (lf 129755123646526) (lf 1744981) (lf 1744981)) (lf 17047486656)) (node (node (lf 113810124972175) (lf 9371864802941729341456) (lf 113810124972175) (lf 113810124972175)) (node (lf 11585104749883086422042) (lf 954873084245606472) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510321749) (lf 8560226095687728234544) (lf 6510321749) (lf 6510321749)) (lf 3539285)) (node (node (lf 10268893319) (lf 1008916277895102536) (lf 10268893319) (lf 10268893319)) (node (lf 8412670170696942895236) (lf 950367285326413872) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040927463) (lf 13087604888)) (node (node (lf 1368103) (lf 954875276826345500) (lf 1368103) (lf 1368103)) (node (lf 130306960629957) (lf 114358739402766) (lf 130306960629957) (lf 130306960629957)) (lf 7315726417) (lf 900814494413422636)))) (node (node (node (node (lf 1597573) (lf 123157383241824) (lf 1597573) (lf 1597573)) (node (lf 3959791659) (lf 7527046288075924013086) (lf 3959791659) (lf 3959791659)) (node (lf 8191291231262545068174) (lf 855787293226024980) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 134705544077493)) (node (node (lf 2885787659) (lf 7822131135164449013776) (lf 2885787659) (lf 2885787659)) (node (lf 401425) (lf 1144030864859971668) (lf 401425) (lf 401425)) (node (lf 1777863) (lf 846773497975144484) (lf 1777863) (lf 1777863)) (lf 3490077)) (node (node (lf 79724190736521) (lf 837756402310529054) (lf 79724190736521) (lf 79724190736521)) (node (lf 105565801365676) (lf 8265042167208377647162) (lf 105565801365676) (lf 105565801365676)) (node (lf 2089183) (lf 1071984267280367720) (lf 2089183) (lf 2089183)) (lf 3408241)) (node (node (lf 12550627467) (lf 12080971804) (lf 12550627467) (lf 12550627467)) (node (lf 99135754527527676485877828) (lf 882808890184990728) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16040960235) (lf 13087604764))) (node (node (node (lf 4630683653) (lf 116561118781524) (lf 4630683653) (lf 4630683653)) (node (lf 59926403964941) (lf 7822257243650597011486) (lf 59926403964941) (lf 59926403964941)) (node (lf 6510223437) (lf 12617859114) (lf 6510223437) (lf 6510223437)) (lf 17114816755)) (node (node (lf 24740957921293) (lf 7822194185559232315408) (lf 24740957921293) (lf 24740957921293)) (node (lf 837768498751226002) (lf 927847087897952300) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 6510288969) (lf 8781505954281794551846) (lf 6510288969) (lf 6510288969)) (lf 3473723)) (node (node (lf 3422724115) (lf 837764098891923500) (lf 3422724115) (lf 3422724115)) (node (lf 140200686117023) (lf 954876383585796174) (lf 140200686117023) (lf 140200686117023)) (lf 1925351) (lf 3473789)) (node (node (lf 999886538786652302) (lf 1008900880973791260) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1663051) (lf 130851279847436) (lf 1663051) (lf 1663051)) (lf 130307900154029) (lf 92369916772382))) (node (node (node (lf 9597689991) (lf 1144030866671910996) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577741) (lf 105564660367404) (lf 130304007577741) (lf 130304007577741)) (node (lf 123709085524113) (lf 104465550524466) (lf 123709085524113) (lf 123709085524113)) (lf 1720444884026638398)) (node (node (lf 918828891447050372) (lf 900825488254631952) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098981675319574692) (lf 900822192135667770) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1007643) (lf 9003074050948594499626) (lf 1007643) (lf 1007643)) (lf 3457357)) (node (node (lf 117110136283269) (lf 105565599760442) (lf 117110136283269) (lf 117110136283269)) (node (lf 97926681079912863791333380) (lf 122608164077576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 6778560549) (lf 837759150552727568)) (node (node (lf 99517413531813) (lf 1144016568389681180) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114947084) (lf 936852085981970444) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 140203773452495) (lf 107214867333178))) (node (node (node (lf 84122371432581) (lf 774698303697944592) (lf 84122371432581) (lf 84122371432581)) (node (lf 7449485351) (lf 109964049055816) (lf 7449485351) (lf 7449485351)) (node (lf 102762974726248130400632852) (lf 129755526299716) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 3293443)) (node (node (lf 7600770206283894702214) (lf 9371900831738748370960) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 105015911276715) (lf 954875283268862028) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820749) (lf 9003056039848619868208) (lf 6241820749) (lf 6241820749)) (lf 3359067)) (node (node (lf 84122774184073) (lf 1144026465739718732) (lf 84122774184073) (lf 84122774184073)) (node (lf 6912811079) (lf 116011631607876) (lf 6912811079) (lf 6912811079)) (lf 16040911047) (lf 12080930968)) (node (node (lf 1035920284480454790) (lf 1008922871206674460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707854109071898132676) (lf 8781388847497343172622) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1657385143260479568) (lf 954857689941966892)))) (node (node (node (node (lf 1597575) (lf 900827140340645946) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 9371720695450234617886) (lf 129205167038635) (lf 129205167038635)) (node (lf 1712209) (lf 12617809956) (lf 1712209) (lf 1712209)) (lf 1103514964915290292)) (node (node (lf 10403029131) (lf 98967321968656) (lf 10403029131) (lf 10403029131)) (node (lf 106114751766673) (lf 900818893063913516) (lf 106114751766673) (lf 106114751766673)) (node (lf 2023635) (lf 882808892064038948) (lf 2023635) (lf 2023635)) (lf 3440927)) (node (node (lf 114908697059465) (lf 954849992622374942) (lf 114908697059465) (lf 114908697059465)) (node (lf 516155) (lf 9371864826031473524794) (lf 516155) (lf 516155)) (node (lf 12986944728738600517712) (lf 8707746012778725933118) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506545)) (node (node (lf 1279072873654468628) (lf 112161460944924) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 114912455614601) (lf 846754804666581004) (lf 114912455614601) (lf 114912455614601)) (lf 16846282987) (lf 13087703068))) (node (node (node (lf 11074084997) (lf 927851487487967304) (lf 11074084997) (lf 11074084997)) (node (lf 59926403915789) (lf 918839887703670814) (lf 59926403915789) (lf 59926403915789)) (node (lf 53331750363153) (lf 130853293113386) (lf 53331750363153) (lf 53331750363153)) (lf 16846250171)) (node (node (lf 81000834017446539126980612) (lf 105565197041680) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1089973376418857106) (lf 8265042159511796252716) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 14564368585) (lf 8707655929791062081578) (lf 14564368585) (lf 14564368585)) (lf 3547567)) (node (node (lf 12013723795) (lf 927836091439497260) (lf 12013723795) (lf 12013723795)) (node (lf 139650796044446) (lf 8265060189303468556360) (lf 139650796044446) (lf 139650796044446)) (lf 1990891) (lf 3383707)) (node (node (lf 8191210140077751713934) (lf 109963242962972) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 13893214411) (lf 846766899294666764) (lf 13893214411) (lf 13893214411)) (lf 1067481769849749676) (lf 105564056305694))) (node (node (node (lf 10134610055) (lf 774702708455473168) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884109) (lf 1144008874627416108) (lf 130304812884109) (lf 130304812884109)) (node (lf 1008921229322158224) (lf 13960183888) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 17114816703)) (node (node (lf 2080514063) (lf 1008911879311720464) (lf 2080514063) (lf 2080514063)) (node (lf 516147) (lf 1144016572014116922) (lf 516147) (lf 516147)) (node (lf 2056413) (lf 882808892869345328) (lf 2056413) (lf 2056413)) (lf 3440975)) (node (node (lf 954862087049461892) (lf 1008908581313708090) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125907840344261) (lf 14966718512) (lf 125907840344261) (lf 125907840344261)) (lf 15638241445) (lf 900827137522073616)) (node (node (lf 125906229469349) (lf 116561118134300) (lf 125906229469349) (lf 125906229469349)) (node (lf 130306155323595) (lf 8707800028486463782924) (lf 130306155323595) (lf 130306155323595)) (lf 139654017663182) (lf 116561320149076))) (node (node (node (lf 110511187370117) (lf 900799095143366672) (lf 110511187370117) (lf 110511187370117)) (node (lf 2886000655) (lf 123158188589152) (lf 2886000655) (lf 2886000655)) (node (lf 8117540287063797563540) (lf 134154378182736) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 3326217)) (node (node (lf 927828394254614662) (lf 12080840732) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 138001260109995) (lf 1008919578309034062) (lf 138001260109995) (lf 138001260109995)) (node (lf 6241755165) (lf 8781505960878864318514) (lf 6241755165) (lf 6241755165)) (lf 3375457)) (node (node (lf 118757524684948) (lf 1144030863786229844) (lf 118757524684948) (lf 118757524684948)) (node (lf 15503794375) (lf 127558315638888) (lf 15503794375) (lf 15503794375)) (lf 1908841) (lf 12886237336)) (node (node (lf 128104447402149) (lf 837761900271321118) (lf 128104447402149) (lf 128104447402149)) (node (lf 8707854107422429315212) (lf 846773496498749454) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1657384043480219696) (lf 102266661453859)))) (node (node (node (node (lf 1335443) (lf 1008908582051905594) (lf 1335443) (lf 1335443)) (node (lf 8633913990596238000266) (lf 918833290633904158) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535523155985) (lf 129753378816036) (lf 44535523155985) (lf 44535523155985)) (lf 139654554599654)) (node (node (lf 11476787339) (lf 954855489643642896) (lf 11476787339) (lf 11476787339)) (node (lf 105564995944592) (lf 1008905284121002028) (lf 105564995944592) (lf 105564995944592)) (node (lf 2023623) (lf 8707718976887310499876) (lf 2023623) (lf 2023623)) (lf 3309861)) (node (node (lf 114910844559501) (lf 102265856917562) (lf 114910844559501) (lf 114910844559501)) (node (lf 8523341883) (lf 9371900854828492554298) (lf 8523341883) (lf 8523341883)) (node (lf 15101305041) (lf 9003056057440805912656) (lf 15101305041) (lf 15101305041)) (lf 3449251)) (node (node (lf 1302559) (lf 139649252048924) (lf 1302559) (lf 1302559)) (node (lf 128106595131529) (lf 91268860657676) (lf 128106595131529) (lf 128106595131529)) (lf 15772246187) (lf 109962102112284))) (node (node (node (lf 13221601413) (lf 954875284275494988) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 7600959365160463040542) (lf 97318390292645) (lf 97318390292645)) (node (lf 123709085573325) (lf 104465416306736) (lf 123709085573325) (lf 123709085573325)) (lf 208915397509212)) (node (node (lf 95117487743109) (lf 954862086713409552) (lf 95117487743109) (lf 95117487743109)) (node (lf 99517816152213) (lf 8265060173910305767468) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564270233) (lf 1062952877561839658) (lf 14564270233) (lf 14564270233)) (lf 3408201)) (node (node (lf 46731190509573) (lf 102266662223930) (lf 46731190509573) (lf 46731190509573)) (node (lf 106115624304816) (lf 9371900862525073948744) (lf 106115624304816) (lf 106115624304816)) (lf 1990819) (lf 3506559)) (node (node (lf 1368227) (lf 123157382692892) (lf 1368227) (lf 1368227)) (node (lf 15772246155) (lf 846770197829599244) (lf 15772246155) (lf 15772246155)) (lf 1957999) (lf 927848736225869854))) (node (node (node (lf 13356032135) (lf 900803498022076432) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486540) (lf 113261778632782) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1745107) (lf 16376103028) (lf 1745107) (lf 1745107)) (lf 9408965512754617893054)) (node (node (lf 87420906365067) (lf 8265042144118633463824) (lf 87420906365067) (lf 87420906365067)) (node (lf 1531963) (lf 116561118920788) (lf 1531963) (lf 1531963)) (node (lf 2056395) (lf 1071960077219250224) (lf 2056395) (lf 2056395)) (lf 3391829)) (node (node (lf 2080563207) (lf 113262583808078) (lf 2080563207) (lf 2080563207)) (node (lf 117111747289221) (lf 13154017348) (lf 117111747289221) (lf 117111747289221)) (lf 16443547845) (lf 1144021517400522768)) (node (node (lf 8412526040113757855906) (lf 927851479636181020) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912724033677) (lf 93468018163726) (lf 114912724033677) (lf 114912724033677)) (lf 7449976881) (lf 123158389915744))) (node (node (node (lf 110512261177481) (lf 1143993478645252112) (lf 110512261177481) (lf 110512261177481)) (node (lf 7449436175) (lf 1008916278968844360) (lf 7449436175) (lf 7449436175)) (node (lf 729159) (lf 130857722298476) (lf 729159) (lf 729159)) (lf 3457297)) (node (node (lf 44531361898509) (lf 112160387203100) (lf 44531361898509) (lf 44531361898509)) (node (lf 9224227824150619963546) (lf 1144037462735044704) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 14832804045) (lf 1098982775300456510) (lf 14832804045) (lf 14832804045)) (lf 3490145)) (node (node (lf 1269787) (lf 105563719712796) (lf 1269787) (lf 1269787)) (node (lf 8486430125394151096454) (lf 846753704886501384) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 128108608430249) (lf 112163273506892)) (node (node (lf 128104447385737) (lf 927833892818894878) (lf 128104447385737) (lf 128104447385737)) (node (lf 100948774286038799349235726) (lf 1062952875682791438) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16577880243) (lf 12886376611))))) (node (node (node (node (node (lf 1138821) (lf 116560313475156) (lf 1138821) (lf 1138821)) (node (lf 1044931881915957384) (lf 6862963501421172195358) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 131405532717199) (lf 9003056021156922195982) (lf 131405532717199) (lf 131405532717199)) (lf 958565)) (node (node (lf 7379454317793297612932) (lf 864777999537651728) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142328850567661928462) (lf 1008919577503727694) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 12617996333166321254422) (lf 7010528450110397169700) (lf 12617996333166321254422) (lf 12617996333166321254422)) (lf 3391773)) (node (node (lf 10035389090457605750796) (lf 92369581178910) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 103916399665325) (lf 1008911882130292794) (lf 103916399665325) (lf 103916399665325)) (node (lf 778271) (lf 1062963873886077008) (lf 778271) (lf 778271)) (lf 3309923)) (node (node (lf 10671579275) (lf 1008893184392282140) (lf 10671579275) (lf 10671579275)) (node (lf 44535120437257) (lf 114358336749576) (lf 44535120437257) (lf 44535120437257)) (lf 128108407095464) (lf 139651064201342))) (node (node (node (lf 1409392645) (lf 112163273834572) (lf 1409392645) (lf 1409392645)) (node (lf 59926672416811) (lf 864793393640194078) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412305) (lf 127554489745446) (lf 53331750412305) (lf 53331750412305)) (lf 1040507)) (node (node (lf 1155085) (lf 864785696119160848) (lf 1155085) (lf 1155085)) (node (lf 7718002739) (lf 9371783753541599313964) (lf 7718002739) (lf 7718002739)) (node (lf 6510288981) (lf 846773498109362214) (lf 6510288981) (lf 6510288981)) (lf 3424567)) (node (node (lf 936845489248256140) (lf 123156577845344) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 8523341855) (lf 927853686309896268) (lf 8523341855) (lf 8523341855)) (lf 1990885) (lf 3391869)) (node (node (lf 86441664369572064459407374) (lf 918828887084204060) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8560262138234951729288) (lf 107761535320076) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 892973) (lf 116561319460892))) (node (node (node (lf 1006706695) (lf 1144027568137027662) (lf 1006706695) (lf 1006706695)) (node (lf 130304812884139) (lf 8265096195010743402526) (lf 130304812884139) (lf 130304812884139)) (node (lf 123709085556937) (lf 130853695766576) (lf 123709085556937) (lf 123709085556937)) (lf 1720444884832075870)) (node (node (lf 918813498284261508) (lf 7527109330774125920272) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 134702859460757) (lf 9371900847131911159852) (lf 134702859460757) (lf 134702859460757)) (node (lf 1007699) (lf 7674728333653995716650) (lf 1007699) (lf 1007699)) (lf 3375437)) (node (node (lf 99516071190661) (lf 116560313385044) (lf 99516071190661) (lf 99516071190661)) (node (lf 1663171) (lf 9371900865823608832078) (lf 1663171) (lf 1663171)) (lf 7315693637) (lf 107213659176976)) (node (node (lf 10773348923200854310916) (lf 927843783054671900) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 100344827939109294114947140) (lf 9002803818478277361676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 909391) (lf 107213927809068))) (node (node (node (lf 92919001325703) (lf 1143997877900525584) (lf 92919001325703) (lf 92919001325703)) (node (lf 3288686607) (lf 954865386858905658) (lf 3288686607) (lf 3288686607)) (node (lf 64327135043605) (lf 130854635290686) (lf 64327135043605) (lf 64327135043605)) (lf 1835200)) (node (node (lf 113810124955787) (lf 7822347307946563190800) (lf 113810124955787) (lf 113810124955787)) (node (lf 103916399648923) (lf 1008916279774150728) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321741) (lf 8707800048277673082928) (lf 6510321741) (lf 6510321741)) (lf 3359063)) (node (node (lf 10671546515) (lf 1144024266716463176) (lf 10671546515) (lf 10671546515)) (node (lf 8412670172895966150788) (lf 1062965522348212272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16577798375) (lf 94568200896547)) (node (node (lf 843815) (lf 1144026463994478620) (lf 843815) (lf 843815)) (node (lf 121509793800333) (lf 130851414065166) (lf 121509793800333) (lf 121509793800333)) (lf 7315726385) (lf 900827139401121836)))) (node (node (node (node (lf 1138823) (lf 123158390014048) (lf 1138823) (lf 1138823)) (node (lf 3959775243) (lf 7600833264370896437278) (lf 3959775243) (lf 3959775243)) (node (lf 8781650092566125297806) (lf 8707800032884510294036) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 134706416615636)) (node (node (lf 5033271307) (lf 8264852992934283558928) (lf 5033271307) (lf 5033271307)) (node (lf 3288702993) (lf 1144037461929738336) (lf 3288702993) (lf 3288702993)) (node (lf 2023641) (lf 7010555471708161441828) (lf 2023641) (lf 2023641)) (lf 3522845)) (node (node (lf 97316511015053) (lf 105563720712222) (lf 97316511015053) (lf 97316511015053)) (node (lf 103916332548268) (lf 9371846811632964010042) (lf 103916332548268) (lf 103916332548268)) (node (lf 1826975) (lf 1099005865044639848) (lf 1826975) (lf 1826975)) (lf 3441009)) (node (node (lf 837756402512576650) (lf 102265856147484) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 99135754527527676485877768) (lf 936852085713534984) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16846266603) (lf 94568939094044))) (node (node (node (lf 4630814725) (lf 116561118134339) (lf 4630814725) (lf 4630814725)) (node (lf 26941055082509) (lf 8264979101420431556638) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750395921) (lf 104465013653546) (lf 53331750395921) (lf 53331750395921)) (lf 17114816747)) (node (node (lf 42333143965709) (lf 8264916043329066860560) (lf 42333143965709) (lf 42333143965709)) (node (lf 1089973376486105250) (lf 954868685662224428) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 794713) (lf 9002866883166711824422) (lf 794713) (lf 794713)) (lf 3506491)) (node (node (lf 10134659219) (lf 105564660236332) (lf 10134659219) (lf 10134659219)) (node (lf 140200551866527) (lf 1144027567935701070) (lf 140200551866527) (lf 140200551866527)) (lf 1990887) (lf 3506557)) (node (node (lf 999903581552459926) (lf 1144008871808172060) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 5302231115) (lf 134149814779916) (lf 5302231115) (lf 5302231115)) (lf 130307497500845) (lf 107213659291678))) (node (node (node (lf 10134560903) (lf 83572547616784) (lf 10134560903) (lf 10134560903)) (node (lf 103915460010125) (lf 918828893258481708) (lf 103915460010125) (lf 103915460010125)) (node (lf 1008921229322191048) (lf 134152364916786) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 14093884496544365527102)) (node (node (lf 918828891648401540) (lf 918839886764146704) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1098981675319574676) (lf 927843789899939898) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 104576584825608356753915930) (lf 9003083058147849257002) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490125)) (node (node (lf 810731505810817156) (lf 900822190256619578) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 97926681115941660810297348) (lf 950356288330924052) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 15906709733) (lf 878304191582781456)) (node (node (lf 95119098552453) (lf 109964048269340) (lf 95119098552453) (lf 95119098552453)) (node (lf 100344827939107644646129676) (lf 1044938477039058956) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 1144045712696983758) (lf 13087801512))) (node (node (node (lf 92918464454789) (lf 98965710405648) (lf 92918464454789) (lf 92918464454789)) (node (lf 7449600049) (lf 112163072311372) (lf 7449600049) (lf 7449600049)) (node (lf 134704738771093) (lf 134153572876356) (lf 134704738771093) (lf 134704738771093)) (lf 3326211)) (node (node (lf 927820697673220230) (lf 86871619387420) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 105015911211163) (lf 1008918478797406284) (lf 105015911211163) (lf 105015911211163)) (node (lf 761941) (lf 8781713125362212110384) (lf 761941) (lf 761941)) (lf 3391835)) (node (node (lf 119307280490633) (lf 954876380901441614) (lf 119307280490633) (lf 119307280490633)) (node (lf 6912860231) (lf 122608701374532) (lf 6912860231) (lf 6912860231)) (lf 16040911015) (lf 13087703192)) (node (node (lf 126455045701766) (lf 1144030862041055260) (lf 126455045701766) (lf 126455045701766)) (node (lf 8117504253868195217548) (lf 846767998940528654) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1657385143260479536) (lf 954870334929666092)))) (node (node (node (node (lf 1204363) (lf 927848738104918074) (lf 1204363) (lf 1204363)) (node (lf 837764100167843978) (lf 837768497341087774) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 44535523156041) (lf 104464611000356) (lf 44535523156041) (lf 44535523156041)) (lf 134705476960436)) (node (node (lf 11476770955) (lf 837761899331797008) (lf 11476770955) (lf 11476770955)) (node (lf 106114751733905) (lf 918833291573428268) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728663) (lf 936852087592583204) (lf 1728663) (lf 1728663)) (lf 3473695)) (node (node (lf 114910844559503) (lf 1144001176972279838) (lf 114910844559503) (lf 114910844559503)) (node (lf 4228341791) (lf 7822347331036307374138) (lf 4228341791) (lf 4228341791)) (node (lf 1585320401457348696) (lf 9003083069142965534782) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3375481)) (node (node (lf 1279072873654468620) (lf 113260972589084) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 128106595147913) (lf 8781289767206029213708) (lf 128106595147913) (lf 128106595147913)) (lf 16040943819) (lf 107214866432028))) (node (node (node (lf 13221568645) (lf 954873085252239432) (lf 13221568645) (lf 13221568645)) (node (lf 11068532859376786292772) (lf 927847086958428190) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5436416017) (lf 134151828045866) (lf 5436416017) (lf 5436416017)) (lf 1144052310303654074)) (node (node (lf 95117487743115) (lf 900818891184865296) (lf 95117487743115) (lf 95117487743115)) (node (lf 103915996995749) (lf 9371846803936382615596) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564368537) (lf 9002803834970951778346) (lf 14564368537) (lf 14564368537)) (lf 3293509)) (node (node (lf 7748434236364146507923) (lf 954857689203769388) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953575613) (lf 7822347338732888768584) (lf 12953575613) (lf 12953575613)) (lf 1925315) (lf 3408255)) (node (node (lf 303139) (lf 112162266251292) (lf 303139) (lf 303139)) (node (lf 13758980235) (lf 8707601870102859120652) (lf 13758980235) (lf 13758980235)) (lf 130307833036972) (lf 107215269904414))) (node (node (node (lf 11208351879) (lf 98966248226832) (lf 11208351879) (lf 11208351879)) (node (lf 6936768500368374268044) (lf 102266662355002) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1008921229187940496) (lf 15570796648) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 17114783983)) (node (node (lf 43432789811215) (lf 7527172381168909221904) (lf 43432789811215) (lf 43432789811215)) (node (lf 417831) (lf 109964049154120) (lf 417831) (lf 417831)) (node (lf 1810587) (lf 936852088397889584) (lf 1810587) (lf 1810587)) (lf 3457359)) (node (node (lf 954862087250813060) (lf 1144016570135068730) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 125908377215173) (lf 1540179) (lf 125908377215173) (lf 125908377215173)) (lf 16443613413) (lf 954852740864573456)) (node (node (lf 99517413499013) (lf 123158187999260) (lf 99517413499013) (lf 99517413499013)) (node (lf 130305886871749) (lf 8707908114877520871436) (lf 130305886871749) (lf 130305886871749)) (lf 139654017630414) (lf 123156577386531))) (node (node (node (lf 110512261111941) (lf 927820693310242832) (lf 110512261111941) (lf 110512261111941)) (node (lf 7449436199) (lf 139650863005822) (lf 7449436199) (lf 7449436199)) (node (lf 9003002018649834406036) (lf 129757942218856) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 3244301)) (node (node (lf 1187857) (lf 102264782405660) (lf 1187857) (lf 1187857)) (node (lf 7010609527555859234970) (lf 1144027567130394702) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 761885) (lf 9002866889763781591090) (lf 761885) (lf 761885)) (lf 3408225)) (node (node (lf 972861642219094152) (lf 92369580179484) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 13490512007) (lf 1062977069569114216) (lf 13490512007) (lf 13490512007)) (lf 860263) (lf 13087801496)) (node (node (lf 97318121824393) (lf 105564391850014) (lf 97318121824393) (lf 97318121824393)) (node (lf 8707854109071898083468) (lf 8707655914397899292686) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 16577896691) (lf 102266662314042)))) (node (node (node (node (lf 1597587) (lf 1008913531397734458) (lf 1597587) (lf 1597587)) (node (lf 1053944578863022218) (lf 927840489888661534) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 53331750412361) (lf 96768163708966) (lf 53331750412361) (lf 53331750412361)) (lf 958569)) (node (node (lf 13624270987) (lf 1008898685172187152) (lf 13624270987) (lf 13624270987)) (node (lf 105564995911824) (lf 1144013272942362668) (lf 105564995911824) (lf 105564995911824)) (node (lf 1630359) (lf 7674728330355460833316) (lf 1630359) (lf 1630359)) (lf 3326245)) (node (node (lf 114910844559497) (lf 12886278296) (lf 114910844559497) (lf 114910844559497)) (node (lf 69823216705567) (lf 918844288031883336) (lf 69823216705567) (lf 69823216705567)) (node (lf 1013431976714764496) (lf 9003074071839315427408) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3473785)) (node (node (lf 10551960965571011592206) (lf 98967589584924) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 128107668971721) (lf 93467883945996) (lf 128107668971721) (lf 128107668971721)) (lf 1941613) (lf 109964249595932))) (node (node (node (lf 11074183301) (lf 1008918479804039244) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 7822320294045380313118) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912858316945) (lf 107763951239216) (lf 114912858316945) (lf 114912858316945)) (lf 208915397443676)) (node (node (lf 112709673787525) (lf 1008905282241953808) (lf 112709673787525) (lf 112709673787525)) (node (lf 134702322573477) (lf 9371864818334892130348) (lf 134702322573477) (lf 134702322573477)) (node (lf 761931) (lf 1071960076816597034) (lf 761931) (lf 761931)) (lf 3424585)) (node (node (lf 1243039678052057092) (lf 12886376600) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 565315) (lf 7822347340931912024140) (lf 565315) (lf 565315)) (lf 8929278100447367282850) (lf 3539327)) (node (node (lf 1400995) (lf 139650057355292) (lf 1400995) (lf 1400995)) (node (lf 8634004080183119200394) (lf 8707628891700623392780) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 7449927759) (lf 954870333990141982))) (node (node (node (lf 7305658333200028598407) (lf 918817896531591184) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 123157383282784) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1728707) (lf 107764890763326) (lf 1728707) (lf 1728707)) (lf 17114603713)) (node (node (lf 113809185431691) (lf 9371846788543219826704) (lf 113809185431691) (lf 113809185431691)) (node (lf 34638576115755) (lf 123158188687456) (lf 34638576115755) (lf 34638576115755)) (node (lf 1663131) (lf 1098981674983522352) (lf 1663131) (lf 1663131)) (lf 3424597)) (node (node (lf 253975) (lf 116561118691412) (lf 253975) (lf 253975)) (node (lf 8412670172896167502018) (lf 15973736558) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443547813) (lf 13087473692)) (node (node (lf 8412490009117514285188) (lf 954873077803057180) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 130306960662733) (lf 96766553096206) (lf 130306960662733) (lf 130306960662733)) (lf 7449944145) (lf 98967589773356))) (node (node (node (lf 110512261243017) (lf 756691608480759824) (lf 110512261243017) (lf 110512261243017)) (node (lf 4228177935) (lf 1144024267790205000) (lf 4228177935) (lf 4228177935)) (node (lf 729111) (lf 134156257230956) (lf 729111) (lf 729111)) (lf 3490065)) (node (node (lf 26939175854089) (lf 113259898847260) (lf 26939175854089) (lf 26939175854089)) (node (lf 9224218816401005428890) (lf 900825491073204282) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 123160135106764) (lf 936856487249707076) (lf 123160135106764) (lf 123160135106764)) (lf 3514795)) (node (node (lf 2080612379) (lf 900806791724777500) (lf 2080612379) (lf 2080612379)) (node (lf 1646665) (lf 78074452492296) (lf 1646665) (lf 1646665)) (lf 128108474212521) (lf 113262785134670)) (node (node (lf 128104984289417) (lf 954855490583167006) (lf 128104984289417) (lf 128104984289417)) (node (lf 100949364644900102929465358) (lf 1098981672701820942) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16846315699) (lf 112162266964044))))) (node (node (node (node (node (lf 1204357) (lf 116560312827971) (lf 1204357) (lf 1204357)) (node (lf 1044931881915941000) (lf 864785697058684958) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 131405532684431) (lf 12617678868) (lf 131405532684431) (lf 131405532684431)) (lf 958549)) (node (node (lf 7379454317793767399558) (lf 7379409277394614468624) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1450033) (lf 1144027566325088334) (lf 1450033) (lf 1450033)) (node (lf 1777875) (lf 8707628904894762926116) (lf 1777875) (lf 1777875)) (lf 3440925)) (node (node (lf 10035389090457605750792) (lf 774706007527227422) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 106115557138605) (lf 7600959380553625829434) (lf 106115557138605) (lf 106115557138605)) (node (lf 1843423) (lf 1071971073140834384) (lf 1843423) (lf 1843423)) (lf 3342691)) (node (node (lf 12550660251) (lf 1144001175226662940) (lf 12550660251) (lf 12550660251)) (node (lf 57729259970569) (lf 846766899026231304) (lf 57729259970569) (lf 57729259970569)) (lf 7315742763) (lf 107212987154460))) (node (node (node (lf 2483134469) (lf 113262785462350) (lf 2483134469) (lf 2483134469)) (node (lf 24741897609229) (lf 7379535385880762466334) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465169) (lf 130853024677926) (lf 5436465169) (lf 5436465169)) (lf 1007675)) (node (node (lf 15944059559947) (lf 7527046280379342618640) (lf 15944059559947) (lf 15944059559947)) (node (lf 102816485367955) (lf 900825490133680172) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973385289) (lf 8707655927592038826022) (lf 5973385289) (lf 5973385289)) (lf 3359035)) (node (node (lf 936845489248256136) (lf 139649252262014) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 106115691405471) (lf 954875284074168396) (lf 106115691405471) (lf 106115691405471)) (lf 1876163) (lf 3416479)) (node (node (lf 87421577519247) (lf 927836086473162780) (lf 87421577519247) (lf 87421577519247)) (node (lf 8560262142083443769480) (lf 114358605185036) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 7315497005) (lf 123158389325852))) (node (node (node (lf 2617319431) (lf 1008922875703066708) (lf 2617319431) (lf 2617319431)) (node (lf 130303739125901) (lf 9371900839435329765406) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912724066449) (lf 134152230699056) (lf 114912724066449) (lf 114912724066449)) (lf 1720444884831944766)) (node (node (lf 7527046280383705464964) (lf 7822257235954015617040) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 134702322458773) (lf 9371954890327439704108) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007691) (lf 8560172049193664806954) (lf 1007691) (lf 1007691)) (lf 3391821)) (node (node (lf 117108257235077) (lf 123157383151712) (lf 117108257235077) (lf 117108257235077)) (node (lf 1613893) (lf 9371954912317672259668) (lf 1613893) (lf 1613893)) (lf 7315693605) (lf 98966986424336)) (node (node (lf 1315106069256880132) (lf 954865381221548060) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 100344237589254090412032012) (lf 855787292689154060) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 8523735119) (lf 12080971939))) (node (node (node (lf 110511187370119) (lf 711647907975233552) (lf 110511187370119) (lf 110511187370119)) (node (lf 7449485355) (lf 1008908582387449914) (lf 7449485355) (lf 7449485355)) (node (lf 102762974726248130400632900) (lf 134153170223166) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 3162371)) (node (node (lf 113810124955783) (lf 9371873810140984098832) (lf 113810124955783) (lf 113810124955783)) (node (lf 103916399583387) (lf 1144024268595511368) (lf 103916399583387) (lf 103916399583387)) (node (lf 794717) (lf 9002947953457562779696) (lf 794717) (lf 794717)) (lf 3408215)) (node (node (lf 10671546503) (lf 927853683625541708) (lf 10671546503) (lf 10671546503)) (node (lf 1630279) (lf 1098994319367241776) (lf 1630279) (lf 1630279)) (lf 15638257863) (lf 94568939978796)) (node (node (lf 92370185240710) (lf 954876376337989660) (lf 92370185240710) (lf 92370185240710)) (node (lf 130305886822541) (lf 134149948997646) (lf 130305886822541) (lf 130305886822541)) (lf 7315529777) (lf 918841537910636588)))) (node (node (node (node (lf 1204359) (lf 105565599850554) (lf 1204359) (lf 1204359)) (node (lf 7181131819) (lf 7822194193255813709854) (lf 7181131819) (lf 7181131819)) (node (lf 8781650092566125265038) (lf 93469494558756) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 134706416615604)) (node (node (lf 5033287691) (lf 9371657637358869921808) (lf 5033287691) (lf 5033287691)) (node (lf 106114751766697) (lf 837768498280611884) (lf 106114751766697) (lf 106114751766697)) (node (lf 1777815) (lf 8707655926492527198244) (lf 1777815) (lf 1777815)) (lf 3359007)) (node (node (lf 114908697059469) (lf 900806797093830686) (lf 114908697059469) (lf 114908697059469)) (node (lf 105565801316524) (lf 7822338323837052616762) (lf 105565801316524) (lf 105565801316524)) (node (lf 1843297) (lf 1071986466303623276) (lf 1843297) (lf 1843297)) (lf 3457393)) (node (node (lf 1279038238836817932) (lf 12886278172) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 99135754527527676485861384) (lf 1044938476770623496) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726091) (lf 107213926793244))) (node (node (node (lf 9463472261) (lf 116561320345684) (lf 9463472261) (lf 9463472261)) (node (lf 59926672416805) (lf 9371783745845017919518) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436448785) (lf 114360618450986) (lf 5436448785) (lf 5436448785)) (lf 17114816699)) (node (node (lf 42334217707533) (lf 9371720687753653223440) (lf 42334217707533) (lf 42334217707533)) (node (lf 1089970077883973778) (lf 7527172396562072010796) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 729161) (lf 846773498377797674) (lf 729161) (lf 729161)) (lf 3522875)) (node (node (lf 10403094675) (lf 900814493675225132) (lf 10403094675) (lf 10403094675)) (node (lf 105565935583390) (lf 7600977402648716738632) (lf 105565935583390) (lf 105565935583390)) (lf 1892547) (lf 3539325)) (node (node (lf 999903581552459918) (lf 102266661453852) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 7181295691) (lf 6272631652368769122316) (lf 7181295691) (lf 7181295691)) (lf 130307833233612) (lf 107214464598046))) (node (node (node (lf 11208302727) (lf 711652313672171536) (lf 11208302727) (lf 11208302727)) (node (lf 130304812884133) (lf 954857690277511212) (lf 130304812884133) (lf 130304812884133)) (node (lf 941365585509941392) (lf 12752224318) (lf 941365585509941392) (lf 941365585509941392)) (lf 17114816759)) (node (node (lf 1171471) (lf 927847086018904080) (lf 1171471) (lf 1171471)) (node (lf 1098977826827436180) (lf 954865387664212026) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810643) (lf 8707664940288851722288) (lf 1810643) (lf 1810643)) (lf 3359055)) (node (node (lf 954846693886673028) (lf 918836588766134330) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 97926681115943859833552900) (lf 14966620196) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 16443580645) (lf 105564056190992)) (node (node (lf 125905692598437) (lf 112163071557660) (lf 125905692598437) (lf 125905692598437)) (node (lf 100344827939109294114897932) (lf 1062952875548573708) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139654017663206) (lf 109964250382408))) (node (node (node (lf 110510650499205) (lf 837748699420655632) (lf 110510650499205) (lf 110510650499205)) (node (lf 7449485327) (lf 113262583939150) (lf 7449485327) (lf 7449485327)) (node (lf 134704470204565) (lf 127557308317776) (lf 134704470204565) (lf 134704470204565)) (lf 3350935)) (node (node (lf 927828394321764490) (lf 11275534364) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 138001528610987) (lf 1144026467618766924) (lf 138001528610987) (lf 138001528610987)) (node (lf 6241820701) (lf 9003074054247129382960) (lf 6241820701) (lf 6241820701)) (lf 3490139)) (node (node (lf 84122707067016) (lf 1144027565251346510) (lf 84122707067016) (lf 84122707067016)) (node (lf 5302181895) (lf 127555966140499) (lf 5302181895) (lf 5302181895)) (lf 16577781927) (lf 102265521373242)) (node (node (lf 97318121824421) (lf 774711505488019486) (lf 97318121824421) (lf 97318121824421)) (node (lf 8707800064226900869260) (lf 846770197963816974) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 1657385143260282928) (lf 1008900885470511148)))) (node (node (node (node (lf 1335435) (lf 954865386523361338) (lf 1335435) (lf 1335435)) (node (lf 1053944578930204834) (lf 105565197156382) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 53331750412365) (lf 114360215797796) (lf 53331750412365) (lf 53331750412365)) (lf 17114783987)) (node (node (lf 13624254603) (lf 105564391735312) (lf 13624254603) (lf 13624254603)) (node (lf 105564995944616) (lf 927840490828185644) (lf 105564995944616) (lf 105564995944616)) (node (lf 2023647) (lf 1044938478649671716) (lf 2023647) (lf 2023647)) (lf 3490079)) (node (node (lf 97316510998665) (lf 94569275523116) (lf 97316510998665) (lf 97316510998665)) (node (lf 8523341883) (lf 8265069188806141919290) (lf 8523341883) (lf 8523341883)) (node (lf 1585320401457348688) (lf 8707800059272789360708) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408249)) (node (node (lf 10478164980977407000588) (lf 116559507521564) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 128107132035269) (lf 6493920523659648335884) (lf 128107132035269) (lf 128107132035269)) (lf 16040943787) (lf 12886237212))) (node (node (node (lf 10000375941) (lf 1008916280780783688) (lf 10000375941) (lf 10000375941)) (node (lf 11068532859376786292748) (lf 954868684722700318) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 6510223377) (lf 97868346441776) (lf 6510223377) (lf 6510223377)) (lf 1711434936395595868)) (node (node (lf 112709673787531) (lf 918833289694380048) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915996995733) (lf 7600977387255553949740) (lf 103915996995733) (lf 103915996995733)) (node (lf 15101272265) (lf 936852087995236394) (lf 15101272265) (lf 15101272265)) (lf 3342661)) (node (node (lf 1220629) (lf 1008900884732313644) (lf 1220629) (lf 1220629)) (node (lf 12953575601) (lf 8265069196502723313736) (lf 12953575601) (lf 12953575601)) (lf 1925283) (lf 3441023)) (node (node (lf 352291) (lf 113261777895452) (lf 352291) (lf 352291)) (node (lf 15772278987) (lf 846767998806310924) (lf 15772278987) (lf 15772278987)) (lf 1067481769849749676) (lf 900827138461597726))) (node (node (node (lf 13355835527) (lf 837753103238774800) (lf 13355835527) (lf 13355835527)) (node (lf 8707709976289488486564) (lf 12886376616) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 696403) (lf 15839232108) (lf 696403) (lf 696403)) (lf 17114783935)) (node (node (lf 5301739535) (lf 7600959357463881646096) (lf 5301739535) (lf 5301739535)) (node (lf 516135) (lf 112163072409676) (lf 516135) (lf 516135)) (node (lf 2056403) (lf 1044938479454978096) (lf 2056403) (lf 2056403)) (lf 3490127)) (node (node (lf 1237015) (lf 109964048924744) (lf 1237015) (lf 1237015)) (node (lf 117111478853765) (lf 1728700) (lf 117111478853765) (lf 117111478853765)) (lf 15906676933) (lf 954870333050617872)) (node (node (lf 125906229502117) (lf 139650862661660) (lf 125906229502117) (lf 125906229502117)) (node (lf 130305886871693) (lf 9003074034455920082956) (lf 130305886871693) (lf 130305886871693)) (lf 7449976937) (lf 123156577935456))) (node (node (node (lf 92919001391241) (lf 954842291477118992) (lf 92919001391241) (lf 92919001391241)) (node (lf 4228210703) (lf 918844286421270600) (lf 4228210703) (lf 4228210703)) (node (lf 9002984002601856041108) (lf 130857453863016) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3375377)) (node (node (lf 9346855575561) (lf 12886147100) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227824150620029098) (lf 1008922876843917396) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101305045) (lf 882809993186279486) (lf 15101305045) (lf 15101305045)) (lf 3440993)) (node (node (lf 118757524684936) (lf 774706000279355420) (lf 118757524684936) (lf 118757524684936)) (node (lf 15503843527) (lf 1071986467847127148) (lf 15503843527) (lf 15503843527)) (lf 860261) (lf 109962102767688)) (node (node (lf 128104447402121) (lf 900812295054622750) (lf 128104447402121) (lf 128104447402121)) (node (lf 1695823) (lf 882808890587643918) (lf 1695823) (lf 1695823)) (lf 16846332147) (lf 107214867431482)))) (node (node (node (node (lf 7158066364012550996100) (lf 1144021520219095098) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1417261) (lf 954862087652933662) (lf 1417261) (lf 1417261)) (node (lf 5436465225) (lf 12617826342) (lf 5436465225) (lf 5436465225)) (lf 958553)) (node (node (lf 11476885643) (lf 1144006673993547792) (lf 11476885643) (lf 11476885643)) (node (lf 864788446778294416) (lf 7379535393577343860780) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 2023575) (lf 8560172045895129923620) (lf 2023575) (lf 2023575)) (lf 3391789)) (node (node (lf 792713258540826760) (lf 109962438312008) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 516127) (lf 927851487286640712) (lf 516127) (lf 516127)) (node (lf 106994141370981130044981282) (lf 9003083094431732973676) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3506553)) (node (node (lf 10551960982613777399830) (lf 837764092583575580) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8560262142083443769540) (lf 96766418878476) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 893035) (lf 112163272884252))) (node (node (node (lf 13221666949) (lf 1144026468625399884) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 9371846796239801221150) (lf 130304007577771) (lf 130304007577771)) (node (lf 123709085573321) (lf 114361021104176) (lf 123709085573321) (lf 123709085573321)) (lf 1711434936395595868)) (node (node (lf 112711552868493) (lf 1144013271063314448) (lf 112711552868493) (lf 112711552868493)) (node (lf 134702322573461) (lf 7822347323339725979692) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007709) (lf 1098981674580869162) (lf 1007709) (lf 1007709)) (lf 3457353)) (node (node (lf 99516071190675) (lf 109963243618376) (lf 99516071190675) (lf 99516071190675)) (node (lf 614467) (lf 8265069198701746569292) (lf 614467) (lf 614467)) (lf 1876069) (lf 89620399390736)) (node (node (lf 1466531) (lf 105565598990364) (lf 1466531) (lf 1466531)) (node (lf 1679437) (lf 846773496364531724) (lf 1679437) (lf 1679437)) (lf 909415) (lf 1008913529518686238))) (node (node (node (lf 1122313) (lf 927825095786348560) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488437388) (lf 139650057699454) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1990867) (lf 114361960628286) (lf 1990867) (lf 1990867)) (lf 2080992)) (node (node (lf 87420906365063) (lf 7600977371862391160848) (lf 87420906365063) (lf 87420906365063)) (node (lf 11585104751532957909018) (lf 139650863104126) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2056347) (lf 8707718983484380266544) (lf 2056347) (lf 2056347)) (lf 3473749)) (node (node (lf 10268893331) (lf 918844285347528776) (lf 10268893331) (lf 10268893331)) (node (lf 7822338331541218279556) (lf 116011094556710) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 15369543845) (lf 107212988153886)) (node (node (lf 8412526037914533249156) (lf 1008916274136809500) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 121510062301325) (lf 12617629710) (lf 121510062301325) (lf 121510062301325)) (lf 7449944113) (lf 837764099630121004))) (node (node (node (lf 6198790635083801870468) (lf 6346391609265000529936) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 7449600039) (lf 954875282463555660) (lf 7449600039) (lf 7449600039)) (node (lf 680007) (lf 134156391448686) (lf 680007) (lf 680007)) (lf 3522833)) (node (node (lf 26939175837705) (lf 116558433779740) (lf 26939175837705) (lf 26939175837705)) (node (lf 9224227823600260169882) (lf 918839889582719034) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 1044942878306795588) (lf 794719) (lf 794719)) (lf 3539297)) (node (node (lf 3959660571) (lf 918821190502694940) (lf 3959660571) (lf 3959660571)) (node (lf 44535120453701) (lf 96766150443016) (lf 44535120453701) (lf 44535120453701)) (lf 128108541542600) (lf 116561320018004)) (node (node (lf 792726454291169416) (lf 1008898686111711262) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100949364644900102929432590) (lf 8781505941087655018510) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 9224480056519836713138) (lf 113261778591822))))))
set_option maxRecDepth 524288 in
private def p26808 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x30a70cc5031c3135be0de8d6e9c33170c2f8864b1c2f372c3844e15899612fc0c9447188b611c2709c0ad083604122b8c45b0ae11c3e388870e9b3b0cb42858d9c9c2310dc2f84e0f82c214340d5817702e6036c09f8a4e9c1b14346ce46a38e221a8a23ac45b08e9382e18e8d2f8a0634ba448c4ad09fe13a444841438296050c00f46478636191a704c5790719381e05681909c0b0ecc2704dd389fe139c3128dd28db713b436d4e038d161bf439646db8c4a115c25486070db534be697819e9bf312d40b94def826e064a6f4c4570c0e11aa6d5c06b02dd294e25c817294a301e469d46db88d61b6c37087270dfa1c5c39a872d0c4219142eb8636949f01ac031801e949b189c6de4a4b89fe12b42738daa8d531c9c35449ef86d21b9639986e50909262630b86190a79245e39c86d58e221b52200c401122e27ba3e1c17d0a0a1f0a48bc98902fa292c48b8a51149219745294a498a0a0c8c6fc491793121f160be8505095a1f0e27485150de61ccc3478731863e348a392c0ad17511a1625684e90a2910064c487310802294425c89168803128c247848d090e14343e187c509fe143c2748a4b1bea29240bf8dc714a60cac0d681b11b36135426e84df0306145432d86f50c4e1c9c34287250326065431d863d026e029430086070b3a168c5278a4d08f212cc1f8835b0802007c06f84529b8f13fc3148891862e374a398c9890e62294c5258e050e62294c27f84ad09d2224452485150dea1c9c342872502fe189c31e863b0326168c6f448918656143470447319496381c5288dc71122189470187330e6237ba701c4f50d061c8c7018a4902fe06540c9863b015a37a609b86010c0e37a2704cd9d122d381e28184ad09d2145437987330e620c8428186470c52380c5244e058cba29426e3c4f50c4a140c7018a49062e191c39887330e4618ec31e8607149e16e42248dc69c0737d40b089169c0314341968d2888eb052423a4511895610c42884dff81c634c26fec097003d37ee3128dc49bdf140c6f74df58a1a37d26fcc6251bda348a6fbc497093e37d61938d289be7170c2f84d8f88b6363a34cc6b30d3137c627c84490a3937be19086468d4b1c6c3524ded85ee37126f5c7270e4a18f26f4cde9149937566ea868e8bff117c31585fe9bd337945274de78a1618bc196865a9bcb116c27d84749bc7116c23a447186a211c26f0c54d0b61377e1d583f29bbb116c23846fb8dfa1bea044c17f0325021e04380030111376e28280d3034536b622b8dac9bb3189c31d4dd78a06374a6eac7330de5374e28a86f30e66374639886469b9f061406d81aa9b5f36bc36d4dcd8de6372e39987309b93061c2868d2905f205941574dc78b4629326e2c5030646191a324c5c30c91370e1b883a69b831c9c3924dbf8dea34926dec6e10dfa1cb431d4dbb815a36e62d18ba89b6f1c9c35d4db58dae349236ec71b0db936ce28186251b46191c6d8c7251b5f1c9c39a4dad88d61b7438d8687032536ae31d85150daf1b5c3924da98c0218ea34bc6fd0d2d369e39386849b4b017c083471f8df61bf438f4da38c4a18ea6d0c1931b3f1a3c39986829b3b058469443bb83160eec27045b98a0e16e26cdc1850359071601681c48ae313ec1a884728adf15c42b784a09b3312741d04d978a9a16026c2c5691b09033604f84e08193032400280cc87eb15b42cb83f503d936562c882169b27156c3074d9181d2014c2504d8f89ee11d26c6c09b04311ad637886b487af0f5c1f484e086eb0dd400f4d8b896612826c4c58b0b61361e0c58189003d361602a81ec8ccf199c0004d8383120be26c0c5590b6135fe2cc84e08a930cf42a48465069d35f60dc803d058207821b2c34106c935ee02d84a09af301540f54d77837201042af81de8e0f158c2c0466f8a3e19bc38340578686015c203856b06f535d62d78d738b1a163c2704d718b16173a6b4c1ef037235c40ee85210a4635a26b8c003000a07ac29582189adf164410c4d6d868201042af83609ad70d04020855f06c535a60f583f5801a08621f7c3f509a20fba6b3c1b90082157c0ee47038b36028410d46698cd21c0c28f4d658b2e08622dcc4f709621472129c2530b6b16d429185b89ac719dc6b0c7330d1d357e2b1857e91bf15442bf40f189ba0fb2077c0ef001a03c246ac8df086a10a446a48df91be235420c88d691bf10bc2138b2e91ab237c20f88d49abb08140ff85530afd356e05084e09ab317e46abc54f0c19355604e84e09aa7026c2c8821c9aa315e44fb4d4f8e3a1afe38886be9a9b141c25b844b0a39352e2bc890e8b0b15e450c45838b0a14842c14d498a0e116c25884a09a8f141c21d83b30815351604a823d0185350e2cb85d09a83166410c4d3f85fa18c631986310a7916560c2801e87530dcc1ba81ec87470ea424583a28b2716542c984e09a7b12ec0ba4d3b897605da69cc6f51a6f1c9c36d4d35830a028a699c6850daf1c9c37a46718ce21b5a207c659081d34c62848371076610e4205440f8a0e10fc1b8840e8bab165c10e45d38baa14ac2e94d2f8c8e0bde34b86fd0e7505e60bf82de82df05e4247816e85cf0b9c04f821a85eb0bdc26f82f49a5b073c2be82009a57153c2bf4d29830e06b2693c5dd0bb23422692c4ff094a138c28a4d2382ba067a04bc093012e1382690c131055d) (q (ReplayFast.packedGroup 6 0x10ec5558369094e104c6f888a501aa05cc0ab8ee10ddd3c7e02580ec9db73b6c0ce4f1d812e030a709ce130bb60f2a78dc54f1a563c66296860e9e2f0b7c357c6af0e5d3c562fb860e9e27058c0414f118122030a787c62f0cb53c3602f81769e170dc42044f099b9e1bb2783cde51e0b18043104f03898e0f2a780c6e70c413ade2d18eb707893bfe0be81929dfb1bec28b4efb875a1ada77cc49f02e53bde26e83f09deb0da46ef4ef381c2007a73ace7508d53bc61b1855707e13bbe02a81ec9ddb37542894eeb80ee05ba774c59d07e53b9e02f816e9dcb01dc0bb4ee387fe03f42f84e1d89163872770c6e71cfd18561b486149ab30b246ac82d09dbf127c0bb4edd82c205da76dc48307f53b661a383a49daf0c540c08e429dab13240ce4ed39b963aaa768c58b0b653b3e02782009d9b0d1c3008ddc9757174c5d54ecb8362033c30a4ec9851617ba763c347078d3b162dd86449d87391431b4ec19d221ce275fc3f9122e191275ec711040d3aee1b480d50dde38b41c64eb987963ade26386369d6b02941f94eb381a60672758c3cb1d5f1b2c3444ead80960202755c6251d413aa60408ea7801e0532752c6d50d2938863008e209d470a2c2f84ea18b82191274fc3470ae60e9274ec035005e0fba74dc3eb00760d8a74cc57d06c93a5e01b80c29d2b131c3224e938e6a370472f4e918daa0ff2336c457074e0e8c1b383470cda34dc2334e8f830e06ca746c03101013a2e00a814c9d13153c6958e878a5a1832742c09b1ac91bbe34986d30ddd38ce31486488b27180471944058b2610141de4e83876a0fb2740c03506bd39fe3038e7d8af2188273dc5550b6139e604880ca9a73138c3038d251a72119a73bc4e90a2a05f43798d61033939d669b86f50a2939ce48b83f888d30d2423483c50d961b7a738c6f50a2539be2e28e6d87f217ac338c6710e2536de1c58db7078938261b48e089cd7059400f4e698b4617ba37ec5c50df9399e2ad83609ccb0ecc20446158b8a0ffa308c6150a4a1842374c4e30c0e144c69c846a8cd719ac3744e638b86192a730c55106c1397e27a8dd89cbb02540654e578082157c0f04e4986d60e2a6efc3ad07f1371e01f83609b2b0ecc20547338b861c9e190864a8e430f4c270471b86e20e7a38cc1371bc91c46018803508e51c1602884a08e0310642d183c507f21b3c36246fd8a02377a377c5011cad1bb625a8e488dd712b46e341c58a960712342c4ff0d091ace0de8d9487eb06f41fa41a18a0a068228cc4ff0a310d2e19e834a869b0cf41a6434f867a0d3a0e1c1b5038507260da81c887f714041fd446b88ae11aa233c45708cd145e27f8516834b14140d2419d8a0a06720d1c5050345191628186448c9b140c32643ff8a020ffa1fcc50107f10ff628083fc838f06d40e346af8d661aba266c6fd099919f637e867c8d171bf434546c18dfa1b02365c7110d951a8638886a08cf71c4433d44858e361212373c71b0e311b0e39386c28d8f1c9c363469f8e4e1a7a35bc7330dcd1a9e39986a68d631ac435b451f8e42147a333c7210ccd147e380851e8dd31c1428f44cd8dde1332373c6eb09991b0e37684cc890b1ba4242466d8dce12121d8c6c30761000633680009c1718a40c08e0a8a2313fc2884e5b8a9e183a721c15d033f14140cf451389fe144a238c4b309f611c2715c1610359192e281864a9be3141c6f84d9b897638aa2a4c50d1b3500ae01585489b0b06ec6c24d8d837a36326bcc1bb1af1354e0de8d52875306ec1d44d41837a35022eac1bd0ba907860dc81e083bf06e40ef435d86820d721b1c34106c50b9e0de82e6826b118409a41db8372076a0eec1b903b907660dc81d883db06ec0f64215837a085228ec5070a3907ae0dd81ea83d306ec0f441e78376079a23cc45b08f111ce22d847288ef116c23b43bd868a0ef21afc34106bd0d861a0836088171424205437b86860dea10ec1bd0439085e0de8216843706f410d4219837a0862206c50908191026284840888231424208465b8a16196a158c1bf05610ace0df82b2855f06fc15742ab837e0aaa156c1bf055934860df8d20836314340d841ab8a1a06aa694c50d1a5106b628681ac835f14340d74d69896e390a2ffc6170bfd1c0e0de8702847708ec6b44e5982be05c20d9c50d0365395e0ce84c907f539561b88441074d394e1d983f09ca3373c00f4e4f8a120dc42504e4d8642374a725c6a90d2139260b981770282293a6e7c50d1b9d2d9e2328b669c87141c721408989ea02226d6c17d14911af66d686bc9c8f1cb4366c6fd0d993916370872c9b6f36dc36340db81b6037c00f4e4389f2111428e468f8e661a3c398451589fe1452720c17d0e6138fe24e83a69c7b189c5254e3b876638e627c843b07d538de38b86209c6b10c42f84e33826e378a718c13702e538be21e83ea9c5b1c6c35e468d8d661a32715c16100f205c26e8c7330a063742324c5030c91375e6eb847d1a5d377e2f583f90b3a377a714c4ad0c520c746eb46478c52140c3234e27817a007a234c45708d1224631488909c4b02b40ca4e2386d20e32703c4f31c0d36b638d870c8de313bc6d6466b80021bc43354d65837a3592691c5050646348a710c457026e11aa398c5050e61387e1d08e1d893a05c2370c6fd0dc119fe359867e8d9f1ccc3674e1b805e) (ReplayFast.packedGroup 6 0x37040ca82e1045618fa81bc4b91be140d61b4841d07f540ce2e2842307f92cbe2158b2e9667106420f8b32965f108c2188b2ea063162c2d7502f869210a468b502d8736154401a8362895712ac20e8512a05704bc04c801ea05312ac28c502780aa3f32812c4af0af23c02811c4230b82191423dc7390e761b5437d83f908f6144a810c4ab0862374280fcbbf191608cc66c501d842e087404a825ea03700d42a8839b06c140662bc8a7aa02f31ec62285e518ed09061208039019540562bc879ca027087412a4fcb895a3f2c28c50118e1e1be27e5cfcb0df1403e1be857ea01b002400b80c294b315e452c500b992e2f341168cd6a01300c40425007802a0aba802cc95044e2f2a801c2d102620aca7f4d0031fd22eec1148bb29fd308ac7f45003979e32641138cbaa003043408d840a9fff000c007814e9ffb006400580ca9ff7228c4cf80ad15413fe62bc88369fef15640ee4ff5906e107c4214ff38cfe1bfa7f8c0ad0211076e2ae81da9fdb3fb47f7c0b1015623127f6c86f015e270a7f5cc95179608b466a4fe98466320a738c0971d2d328669981949923369c7384c89991232841128c909fcf01c4032801e8d1f05f477f868f0d053f9600a81529fc7025c7da80c29fc337740a94fdf81c61742777c03702a506662b68eee831f063c26081989fbb159430d4fad9f5a144a7edc4e50a253f6619580da9faf139421585129fab02540624fd389aa3d6423b4041807a01042394fd18a5e14d42e84fcf8a4617427e6c1ed0c3215b432d4fcb8e1e17ba7e2c5a50b462a52242c6950daa1a4c28280d506d2121426183fa9d9b13c47664fc3898e0fe2766c6250b4612c427b85b908260eb475587350d8e37041e28ecd0c6d281e1d685c10796281c3224d21896213dc7e185f91a423f127e4c5550c1d3f1e25884f71f8337747e08de29f8b183c2ad84729f87378c6ee81311f8300fc0a64fbf89a6135417d42f786460bdc5484fbd8ade07b27ddc45308a215c625985709783031421780ad17813ee61348c269f6f14ac2bf4fb5806e00ec2394e738b8e0da41d68e730c99036e0b280db0b2b05940d881af02ce16527b3c0391ecd3ece04880ec9f630a346214faf8c6e02bc7814fad8a2210ac21b8423127e250442a8dff12853eae3148dd09f53061c0d74fa7891e12741d24f339e66390a7d2c37901c2102a642c22f19093e8e18a8ad29f43156c1d246138a66184a0b2c18302ca06b273ac4e31ce93e7e555834a9f3b0c9c0d74001815200027cdc3ad07f93e66069828b02093e5e2fe82ae9cd7059c7354f95895212bc4b04f938b8a2d126a9cd5304a93e4625b844b074d3e3e281850111cd27be28089ee9f1b15e45734f8b8b4618f27c4c5a30c4e18f27c3c3bd09c13d067a081a49f0b13343964dbd89da181c6de846a9f0718b432d4f818b5218f27bfc2551aa6097a7bec60715ed3dde7bb8f7f1efa32ba7bfc221045a2eea7bec227177d3dde6458f7719053dee110822f19753de61148cd89eef088c5d94f75825a05a27b9c03d1ee315740f04a2f863e0c4c1908a2e9edb12b47b64f6f8c9637366e685129edb12a44b84f6b8ace15942504f6989c611aa764c5c31d9137466e885129ecf156412881e09ecb143428583329ec739146d14d138b520d246894f618df6144a7afc2f91a820bd2123c2471add3d76147825e9eb7084c29e4f59891e06b25c8c17f09ea06525becb9116fa03fc5ee4f57886e145a79ecf3d073d3d56312831d1cbe36c43244ddb82ba376a6e8cdd10de505566d38dbe82a3055400381509ea715a40f64f519cbe3d3e6e086909e9b00140404469894e11a27a5c65d1271000605680a706961ac40004f498072030a6f9c28b1be53d1e04d801e9e8b01a400f43b18cd20ec26e9c31b1ba53d0e34786f29b0316446c04f419d4a0ffa79fc09504313cf601a83649e770d142704f398aba183279bcf290a293cd627185129e67375469242f785ee192a798c5c507f93cbe32e89ac9e5b3bb476b4f2b8516034c0834ddb863e376a794c31503021bcc6b08e429e4f166c05082189dab0c640d04e9f8af615f429e4e998c5e0be2691c0d51daa0ff2635c0d503392ab62d189a495571ac434e4aa98b96172429e40e5830a03940d54a9182fa348a496c5b518ad1bbe25783690a0205f406a83ff0da61b6478686990902067236fc6df125a1bbc0a48a90954f1c440b7419f82fa067a377c6ef0dbe199427b892d097211cc6f1855b080205bc388807d06c122961bd84a08ddf24b433286df09ee12e46f185b908e635a4553843b15560da43008347082612bc2bc86bf87161afc38e86208dbf2a4455686ef114a100409b8665125a051436f8aab1d322a9c1af8aa90692168c2da8c6a9d3312e421f807d06e20e8474c83a68dbf2aa41d68e9f09521b7a74fc41915511b7e27586df154e168c23446df89d624b433284b900fa34ec24e85a30c0e11ac36f8d370d961c5c1e28e9f0c412e963918636940f1b3439d48a58dde22924d0ca0708cd22965548aad125a2684200816f00ee01f403888a501922a9c1af80ad06922e92792c6270d6d3c367168485071a055c78646ef8dde04dc55684ed0cca35a455384a70c0e15e4791c46b140f34dc71b46ef955a24b433284b90dde281c790c16102e51bbe3328d69154e24b425c84f90a3a))) (q (q (ReplayFast.packedGroup 6 0x435631384f121a9452620c80d91f35451e10482549d4b106406c81a51d4a3e6a8a2c3ad0d9e1adc6efc47f1bbd450e294853b0c1d450610e82589e33148478c4f179e2e376289fc5270a72183a2b6c1ed06ee15b4208513d894243a430d90fb8a4243ea89dc52f0a72186c72c51398a4e14bc2bf51379ed615fa6c2c1ff1b0a081a89ac60715f141be29783430a6a0d14837513382c607b2898c5290a6206ec0dc857f040144be048912d809603a2895c5230a561602894c03d03bd449e0e582d0a007400c1655125812203a2034cecf00d2081a891c5791c3144866b69082a23f17d430785210c3544760f381e900b215ba88dce611e36420a733c4b11b1e399c82e511987321c441b05117851a02bc5e151159b961cca889c0a104391c0e38184e0879f06e40de825487930f2425e83cea223081c0ff85691a55443e17582569c330a2c70c510d9c2e17ca885c2a10595441619d83290cbd3d760e58f5c8c6744142ab84e10c6616ba730c3971cc1442607c819ca20f12a46f451058aae163c2d751038ab2077a880c58d0cb543fe2c885aea1fb15342bf90fb8a5616ba87cc5f70c6943de29185330c1d43d68748fc89e2b17dc31a85231e2943ce025807ea10f18948434c7d8b4631f2878c5230a66183280ed01d04ad432e10090cb040d4076291901ca1c343a487050ef8516218a843d0871cc543b612585b48913122427050eb8bf24332874c5250a6616ba792c5051e49439e20b8fda9de715640f040dd81ba3bca872c21105f5438e2ae81de87830f0439a50e18aaa183286fc33306753b3e7678206a1bb1b5c6ec50d5a1b2082c86a50db8636374286cc6271f01435e83181cb1d9f3b3c04050d58d5e0b82869c31d1c65434629081eca19f033c20850b386e20ee21e0cdc11a6e13c4254860708ce0f0485950cd8aba183a7c1c55520623e0c2d74d5b8a1618bc6ad82fa87830f0431b50cb809e07b27d7cdc10d8e13c42d48fae8c27148c30950c983720b22863c20b05c143163888170a18717147cd86710bdd430621785c51f3619c47344f9b8b8a3e6a85fc003000a03a268ec4b7087e370a68bc1370c020b42606cd1d181a119468b50bd9e0618f285dc7090e16372c36386491e0712fc78150b99d3e3d1625b843f06e20e7c1d380351e8942de6b08dcb0342132c3244b7786d2428a5bac60715b52d965b28b750bbe2dda72cc34308ba1282665c0b50176007a65ac4b502823962644c2a702692f166448bc5045e08846654bc599de08a465a4b97978a11945cb413582be04d277cc48d1df133ee0b1805c9817302c67b846519f541b603c908920d942d61d383a10aa20d92859c45709d61b0a858c7a30f4a007a857c579132142b60a48eeaa157170432589171f353c960c08f249d8712a476150a985a20b242fc82b2a14f058c0338170a14b01f40b750a38c52170475f50a18c2e0aba736c5a30af210a41d683691cd9427e25b843f0a3942760d881af091e135428e509b8916147284cc4430a3a122c247840b09ba06aa7fdc579123d3fb67f68ffa9f1313c47c44e2589e638922d9c5910b652cce2118b329ef308847bc4a2f8c8628ba69cc4a51a713bfe2748efea0b3156c82c4f75809a3dd2120c0950481425e04d8214838b06d40e245fb8bf614cc29685d10bfa196a36dc5030db542560b08df4a0bb12c482e4f73858e3dca849c2a90bfd362e28884310df21c3c2f9440588b6362a1fcc41d06d20fe204ec4e1013a10121c8c05107220dea380c3ad09e21c02829d05305a142460c381aaa11f05840bb8dcf149d42362209064a0ff0d041a1852f0a4e12cc83f508b8c0e2022844c52f0a4e16027b0cf610e5936f62528dbc8fcf168c2d287e6a10f1cd46e08636940f10645034e3986820d1471c508586220cea841c4b109ee3772838c3450a6a0d0c297844320e10fae1a0834509f211241f5508186820d0c2978527096e112c83fc39f074201ec2c0507d888e419283dc3410a72149c25a84731bba052430750799c8a18e2761c6071d8541de0b584a0a0eb1f6c839c07d20d941c62e78408a0df173c20847798af21de2836c341068612ec1d2506b9f4e34ea802d005196d41a617684e0a0cf407412b506586820d0c03c84bb074116ce11f85b2a0c7072c1478206a0c30a24659505f860a072c16546bd883e388c35e85f2877303741dc840a9d8713b4761846a9cd310bc734505d89ee11ca82dc0ab015a282a82cc46f06c5415e254846a8c830a3482b46398c7212fc32050578b4a17ba374c4ad0dd1375e0be8dd6a0ab0b442aa9053859217e430650518c0e29c2084c05f0211413e001800501e5091e04a8246a09b14ac10c4b5180723fda5a7cb51169d2d4e04a821496a32d4c1108b50a097154c0fd903d806607720fbc1f7207941264e3831713d9408e1d686252045411e2b681e8a08b01540f350438062020a820c04f03d540fe02781e6a07b013c2b481ea9e6b142428585c51e6940ee190831f140127ee06b80d313f538a62738e289e6b170c5434dd78c4a375a68ac04b01e533c628585070cbd175604d85d4832305f4274819099c312b428c4ccd894a3cd2661c5090a16174a136c26d19c232d413c8cf084db09b468a8267198509b6131826d19993dd60b58f74a073164411f8d8c8c7f189c18a84f502fa390c3488da70d52) (ReplayFast.packedGroup 6 0x1bbe21086ee9e1b12bc7864f07895e3c1a771c4271dc53b8622d8fe29ce7129c77044858842121220ac4151ce548ce2578f009b9331cc6e451dba3b60fb286ec4e721ba461a918cdcb21a51b6606a86d907f92ece1188bb2a45f376c6ea8516a45b154c913c03d03c111be2379226a4570d141a083f2a453189431e4efd9dfa1cea913ce7b07e5489603e8174a1671104859417589763e9c0ba522383960b22910c42315e13cee1da80a288bb117479d4f399e720b2290fc4370a3104260528108a43b15e42f5521b87e60fbc1d98452997f344465f822519b943260df90c8a43316742f652178766103290ac6d70c79484e2718466a3270ecc8c98410a423189c907c5a50c7938162848e049db71b3c6b084cb098e3b6a906c35b08e5482e0e58256a41316ec2f75207851639a2691c0d51a45481630186050cd5480e06985c51a47348c24183fea40316948ffc28d0be547de0c091f6a3fb0ecc21c8f0aa3f70eb48fcc0d51db547de0698ed4a3eb3d0c28946fd86d21bf26c5c5791b15479e8f38734a3e701e40b74dfd892a058c6fe50b5893a42d401f83a0a3bb47743794edf891a3b7a8f8c15f027e05c28f7c097019547b603d8291105547ae6f18479096635b28f4c35b08f10dbe1b7866aa3cf1aa417051e58aae0d928e6c22918554646665811ea0b300fc82c51698466310a71ac5791c69446e09b8ef8991304fc64440f3823e04a422080f2a0f312ec0a38042a02340442f84d8f8c02459a639c1bf037a0bd2415c44723210dfe4159079105619946b489570af211246c784a90c0e13b423184570a0a0574310916f0e2a1b941bf8c729b1f20ac6c79079a06e19926f4cf43230d363e415895d235a199263cc325034120ae282866518f220ac4ac8b270972115c30384a91b1e2c742bc815d0c421c546b086e506ce0da459284430a3a134418f840b139e033c0be81a49b1f181c2769078905719946c7882b0c0e446c4d08de8a237181c278907980f2112c2548457097214140ae866d223615cc8f24de9905612a43038d8f09e2168c5358eeb026e41e46f44e6f839646ca415cd8f18f219948b48b2115b610a42bc85a3105620bc25c8a7100ee46c47758177027e12740b1801f239a110c73751cd88520ee4737ce6f165545a663c8adb1b1e01e4332844b097231e48b491b123074734528516998f229c28b1c0b117a5446e03c86210ae6294424e8f909b1f19942788c790a0a257430384a90b4626844ab84b7089605746c785730cda01ec48e4d8f8952181c31091630e2d31e663c895915ae42b45364c798cca460c2dc84130896110c8b491e715aa168c2bc8d8f028e446c63c4d8f8962363c78d8c78a3cf16e42258413215a052482e834714d6409436487291d6d31e663c90f518e9460e2dc84130896110c4ab918312b545a627884b10c02363c841834723ce052456a916915b1479e278895712b645a62d184af0af20eb48b451e5a2de1c541a386e506ce0e828f1c0a5032d47862ab85551bb9477e01b814e8db31b6434c819c9e83107c1b480d91e8147763679148a3b7155c2d851d983960a4412f4e6f875a0da473751d78b4a315a757d1d523563abc78151d589ea16a48d591d39c0618f26cac43d1b293b1e1d68ec6a3a314ac2d851cf8862108c5834b358862108c59a51cd893a42d28e5cf010e6d46de29481b90a7646da8e4c59105cd36be7318daf220d471e2d28d10a38b1cb437d9196a38714dc2d84f41863217147a051c18e5a1bec28851bf852a0cea8dec293067546ee38785eca373181c4d04eb789e23ada8dbc60d059d46d62bc88f8991306246444ef19de20fb28d9c077052205dc10381ff02c63d4a8d8c071235f05140b74f6b9ed634aa8d6c4490b7146ae27980b10329358e6b181a0a3530ecc21e83f08393150c0e451a7a2c61bd2553c4b909ee05245538e66a34b12740bb51a3829216e427b84b920ba378c2ad911902dd46863218660a33f23c40e588ee8ce31714338519d81560652639cc731d1231ba8cdc5a50c7145567da80c486af0f148aa863680870d5c3888fb50082010a8ccc5a309ea02b42178195217b1a2434686cb0e5e42f277ac4151de9460e1d683690b46460a8cbc4ad230d465609b910789da441a8c9c49109c133ae08a8cea94ef15e453b5191817e04a284dc4f90876426c732518f887614728c6c44b0b71462e25c851c86b30d648415189812204a28c3c4e70a2919c62f8867107fd46162e88f0e9b2711cc6c98de2a30715e473751819c0606528bfc70f0e5545f66e08f88a2f7181c62d51798e1e1a22758c0ad1d6238928bbc50f0cc945d62bc8a78a2e715e45355171869245c24d0c4eb069215e44d05171895213ac233516da2da138285bc0d3064a42da7d0c4bb00fa072c70e905305a235647d050cf8756433a4d0c4af134134f603e8d3ca2df12a44d0516d8c5e356c17d83bd8b360ef28b5ce2d071545a61b48db69e9f3d3c76b43cda2aa0f328b3c4b11b1d459625b8371087e0e821bac34306e9458e6e08638a2c3181c44d4eb98d8e370475c4f3d887e0dc425b8f3d1a39457e2ab854d073d45762bc8ad4a2b715cc1015159885e02bc2d383ca9ac7358c082515788fe1b0a8aac34722a718048415151888616e28a7c54d0afd442e300910aa1b313c486c514d8c0e18ea8a5c6190cb5)) (q (ReplayFast.packedGroup 6 0x1ce438787370d4a12e445d8301051e0cec06c85c311ca423c84385a311c2431e27c918ea11f072c300861d20be0a8417582d904ae09a490c508d89ea483a743c8d10eaa218484a888b095a1f0c43b4dd38a423a1a463cff30a291d563aa889a8eaf191c6d88f888eab22ec3ab81cb11a21d544758307118e0c5c32387350d52370443b81792216397a46cc17f17220b8405291468eab1d5484788e88eaf22ac46386270eaa23a4468865d11d621dc0bf84f50eae47544704757918e189c3aa88e924221c8c6e586451d5616ec84d88e48eab2184846888b1ba623ac46890c709ce22ec46387570eaa38ac0b084df036240ac24684bb0cb623642dd84310a2215e437a86f91b821c3c88985f1115645f614383070675423625688c703020c6443b908d230e22ac37991498d4e4192863cdd311d62344195888b062221dc0ae819f0d221aa44638627118e41ac84688aaa1571b5c7ed4dd3918e12b46e94c1d8ac630742e7508f8cba2342846c8c7211a423c4758e630e6a1aa46e081791cbe0a8445d86010596072c44d508f91a2423c445923b0cba23a2847c8d106560cec147889aa11b234418388baa0d705fc86350658c4e431a0bcc62702f13fce88a86f29fbf397c09b82a10c020b3a7dcc09d0cb53da612d82c104b13c5e25c8f13a48240ac0d64efb8c4e3c5a752c16300ce34ea709c6fb0d09030627b87111ccd02e605c80c1003d105e20b8fdb1df61bca6d4c6590ba53076291858097bb313c16e8c2a852f087c14b426b84d631147dc8be484d709ac1378281183909ae5ee826b17b134ce0618093035533d60068005010504f6006800500fd04ae095813c8a87150c0e34cb589760dd400f8067074132b609b8f689923012c7d94b3582c205dc8478113030606aa415c6cf1ac205f48fd48078886384a401c16301be06aa3ffc079097613ec1a88571088e41e41d0814106ea02dc74146d182e63c4c0b743b7876e10421b2c62f0cbd075e20c90aa832329fc36d8a82825f04bc0c640f3852601e469d815f06ca058c3ff906d1996047c923816f032220ac07980050136054c183825504b6075c8f290fb0da11ffe03c816f1a76057c0c884bb1cde46cc0e681528ffb138c27284e913c51eae7c483ad08ae3e123a3c5a313f10d960c88079052620ac294853100121c7c1b286d180f21604835419180f20a4c0c8871f231a1b443eb471f837206ec0ff46d180f2491c0c88079052606e40dd85310a5212ec69d816f03fe127409b8581074e104c3d5871f0f1106468c68079052620ac36880130a5e006429a906520da423420990ad1a7605bc9238edf02ae04dc83d856b09a620343d7865f01e61744052865b062206443ca81810f0e1e7c75287a08da301e465a86d11996058c528419189d206446d386f50a2d1b4603c8293025211042258413023e033c4158d3b02de491c0ab8137029215ac3688747135e060418989b51d4a26da3a3c17d0e3e0c7c0d286910d2a370436a87471622452458b47479f122bb238fc4ad09d2324477f46d18e3e286c50a917d0da11c7e50d8f9b143915ae181910486df4914082cff30209015e6d4916680430084246865d02c20cac0d68057101a202c815405780ae008425684f51df204dc28a836d9a66022202bc021091a058419581ad0f221e4c81540218cba058419581ad00ae00843c88793137626e4273860705be26cc25d902a85bf12b42bc8511041b1c7c31040218656015c3088161035a137c32d8199212a0594155865d00423df41898cad05aa33d2010c56b00ae0cac0b081ad09be196c2dd817b0a92059406787470ffa038c7e88a4f01b6008425684f50c4e1ffc30186050c0e201c4018af124420c4c28986f30d4e1b3c17082df07fe083c10682a306da0dba3ffc4ad09ea189c72f872d0df605bc9238513026e36f459a47fd89ea1d2445d86071cbe1cb437d902b0a2212ec45a4747895a033c8c386f50dfe10dc6d3867f011204dc0b7828b1b4915ae02b865d24b6202a02bc161065606b426f865b09b213542a481650cba143425a90c50942101c02b856b06ea14a429b853b10161e443ff860f1fbe12b421184710e8e44a43fe525ba4722012815c17702e6012c018902aa4b3118422d8152a18b12d40a390c4a4af245c1ff5255817a04a276ac1811da944a627880ad19222e42881c2c722510116022802301ee01820efcf7f007a440c0ef825b0a46407e04d821c9767407c5d9516d865a061c317850b22d911f623e84830719494e7e6902702ce06ca23ac4b508e9010e259804287fb1b3c6e583fc9b1f1a0c39180891cbe04dc6c752518dae397a927c409081a0de4074501fa49e407c1168bcea49f08cc1178bbe976732645d9901ea49b15bc452524b8b32085a924c3030675491e0b08d3aa3f31b3c6b091f88e3710e438d524589ca10b428b4efb8a02139477d5243825e053284cc07d1a390ff674a83fc9c27038c84c84d109aa102c24e81aa8db30eb420d80d509e602b40be819d0db21a4434a86c70cf6384a920c161036148fe29681ec9dfb3bf43994e0f9c1e060c847523d8b22363291dced71baa465a91cc6071c793ce679c82cc9e670c4479952379d7e48d62618f0c8e4b032439252138d9e3584691511389ce48427cdc4191f353da62528f68a14f12949094fe38976429a2cdc59b2225) (ReplayFast.packedGroup 6 0x210e6e08e36908315cc2bc9073104120ce2e28c00904f109c257857906d22de2400c2d51955067e776819e8f771e7c81b87428f4313dc22e463f8c7e209a3bec4b508e518fe3be863f10021bcc6b087a1212a39043dd48018f4220043428842902b12b473a48018f421df431f90950f7605f432e8a4910891fa627b907a8c7f205440087a10efa18fc09b81491f8518fe40a87a110661eec91d88431002007429c82b30682417479c8841060e181c31f87e890671e8440088150efa05846fc88410952181c4748e5f026e1cb43948a5302e61bec37086e7108612ec66690a70c420e0c419505b860e3d7255bc4b5156d3f0e47488409f0b14bc0098f849f1f47346094f85852a07aa6ebc3251bad3d4e25691f49dc702f4037812897ab02b45ea4eb58b8a2cb2471c0b10156238a73fcd731bc138fe01e82c103b131e669d84bb1c7d0ec621b8c7886d70da41b583b0894f129c73f4b799dc6388a07cc0f916f13a4e73186071d2537e60a48df89d2307fc7a982069c1307b46ae4d63885e358a6ddc369083e17047e186449b7312bc7044bab8b3a3ad255bc14908ed2ad625684cf82ba133a3f1c2950801133e0698e7687ef197436f43c1a0b61f8c6b486df0f5616d41e089a510d6168c2178c710cba146c74889ac878335a43d580c90b6a0f041fb8dbb0cba2af21fbc65d115d0f063d5864307ee0f0484a8dad10fd0fde6b487ab019236b46dc8161212a133c1fb8aa11da61a0c044813714a50fde1fb8643015a2eaa267cd691b7242542da8dbb1ad22adc550843f0b72133a3f2c62508320eb475585c10fca3afa453c0d5063a0604555888b09060692267cd690b6a12e421f909f099e229c5058ab902c223a488d8e4e914f02b421785a317a50f063d588a3078221aa3d5d18d15690f066b4817f0f5610fc84f85b909a22ad478588a7115e1d542dd85030c520f0439347ab9ad21eac8c688a7115e3b3445447ab82fe35a455a88a7115e22a47c7875509e618a43d54f179f0a3e2255acd690972112c03c8177216a05ba558c7231f112abe0b08a50953f428c3f2d1570e691f8e36f905b13461f8c3f2926b141219740b09095156a2a7c55787231b96398c1888f16955f397c7c486010c0e2a4c5578ab109f211d2935d26b1b5a268a82dc6df20b624ba5d5c5c11755416e478926d09e635a42da905b0cba168c49c862524de032442980ad085e281c5e9843f126549be2d1844b100e24cc20c8c70a4db35a44984e918b46189427884b7213e14746a689a7082621ac43bceab075a170450388770e7203e4748505b91e235a4498890720b649b4429505b89ea35a4498918d0cba24d449c86070b460c8c843473d8b6a416c55e46998d321cf4399526d8b6a416e2d187249b7303d4064905b141616d46dc526b8cba2ad220ac321082947560be8e07a3aa381a1afc35f1d0205ba75dc4211d7549a60dd81b9040149366bd924c8e4b03d43924d6382fa034c6b141db8586076a933d04b17093aa60188ea8a3eb13a40be91f49ac70a2c0568d6282d3004c00e81691cb1499609b91f2a4c732945f98273195d0d7e01f835ea4c307a482281e70a5e000c2ca445d803200740c6845ca4bf162c73d525d83520264927d24f01dd39861ed8e60a4b712d46ee52578102491e00680c2a443046c14d4c0f981e2e828e6d1cd18ad486661582271825484e90980af01622132909c85d015623ea607cc57045630aa5cecc0f173a08845cc4c0f845a088c6075035844630aa7dcc21f0b693dc610f80c89e570b0c7b84d679ace11da6f6ce03011132860a4916698f313a40bf80ab1942145a555c6990e7a3aaa1a6cded18f107162a5834d1556071233cc705208519de61d8339189d11f673584a0834710d479580d30cee19e46b08e2d08fa068a325c29500ee047a25fc36908420ffa23dc4250b8e226c32584bf08f52b363238acc9f0312b420e84bd206a1b3c36a86f30e72144c25f8648897b12b426384bd1ba122d691288b49d2b13d47c043f98956171c37986cf1b963a541fc4e758c0e39d2723ce01065a18bc24f8fb9035d1a26723863c879b1a2434686cb0e5e18f431c84c70799483e0a58042a3f700340624eb39ac23aca8f2c4f908760fb263cc0d318f104160828516a3ab20ac3414d9fa3ee367c5c851d1841630aa027c1cb009d46ce3008e3ca31f055c0b94e4b9c9641928a5c31b0b8e18a43265147a28e0c6418d8a00a28f27cc1928a68a217058478b51038aba440a872c1870c5e0cb417d504783d2411c8a550918a9a16ba847c07d1a753dee228847108a53de604980c49d83004400b80ec8ce3035c3384e878dbe0a3444b4b7f973e03dc5bf470582c61c12614cc29182132061158c809bfb14848e84c299852089c5cf4d27a1e239ea685c6070ea932663038a1e84a70f841294c8b82be37f2641cc831a4e340c2eb8d049907341c68585e31a1d23ae4758f7b1ef232ba475cc8b1932089464148e98c0e397c472ce45220d238603e9246809f0a3c8318201009e3f32033c06700e6234600f8d8721c9074e2be81d3040522ee213921291570584848489b8b8e035c76086449117170492b8eaa90ef17043128e690e1221866e586448eab21dc44d88d11d0e23a432e88eb0c4a1d544309095111637ec39a8dc1211a22ac0ae83230e761a5c0be81a509ea)))) (q (q (q (ReplayFast.packedGroup 6 0x405c14987e6890714e429387370682183482e81370fd218041fc819b0c7e14d400c852f002603ac32e85cd09061d0406a84271065120e1fd83f902fa18fc209877b088a120c3a9875b0f0b12bc2bc8f010da5120e3c280d511162aac2418c6a8ef7104c1fd83f90c7e05f43a08e070ef51cde1a0908307f20fec0be87371492197442547378c0e197431f85350a5e17342e28c7e87d714d429383ea883b183c180833a87f70fec20e87a70eba1e7c29a85390a4e1fa4255860d0b5e31f2255c3410c02181c3c98ab70f49107631f83fb07f21e7c25691dd21cd0fee3ae87370f4e139c1fc863f001614e400e80190a4e004c73a860d2162181c3cc907d0f3a107425586f30dea1b3c6e080d90f3a0da41ff83fb098e18dc80a91390bb6346c6758c048f33004c00c801d001642c430385390a4e18341fc819b0c7e03ac3a1879581aa2f9a39bc3bf0f320fe431f875d0f7635a432e80d50f51105e29c87370a6a18d420b881f07f2066c31f852f0cbe17342e085070f4214e429388190c1a181c63f4737882e18fc1fc87370cba1e5440e8423095a139c28986f51b821bcc6b0875f0e9a1ef406c8eda8f7b05f484687f70fc20c1c149833b0622390a3afc423095a139c28986f30d9e35849014737882e20421fcc41707f21cdc3b843f98ebe0fe439b87808ebf1d7c0c3801900261ef46fb8d228f531ea43ce85c111c1348e39b87748f7b18fc3af87371a46123c6f890811fa217143de88251cda20823dec5390a4e0c9c3de860d1c62422c63f4e31a2720c048df87cf18ed37de0768f9c9a471d7c39b8df50ee923861b487270e721b5420f83fe8e6f1d7c286816111c21cdc25c913a8e6f1d7c39b909507f220c2470c75f1b3a1cde3af83f9082e207447088108da71b4c39b8dba91c3058428684b91cb214e4297865d0c35204e09b86da87f31d7c8bb841711c2425428683f9102612ec77684d502c218fc83d8819084638c437443f9882e238484a863f0f2a10741b48161212a12b4274851307f21bcc40f86cf06563b2a470c41711c21dc2163cddd058e11ca5ffd13f029a11e25d5cbb308012ac619c90e50cbd23861938df70a1e1f9629a852f230a197a3dec1871bea123c19383410a6a00643db83010f791f061a08343073e044c1d247bd8f7e1f043de84728f830c0415f91bd1ebd1efe18083410a6a00646ee87bd9f7e46f410c47b78682002c00e814d227e11da3dacde70f0f127c700475f8f0e1d7c3da863f0f7e108c25684e90a261bdc37387bd0af21f043db47bd895a0d043d786210c02181c55b87bc8f8315cc83987ac8f6b1ed43e087bd0fd21d7a3e0c63f0fca19742e087c08fcb118c29c85270c1a181c29a852f0cba173463f43eb87d62eac3f2483f815e2f4a41ac65d1049202627290228fdb375467047e586820d1422484f907d91f360c38f9c88bb171c1908bfe882f1f3416d863f08ba12b420b842309ce144c37a8dc124221e3c3c983070a720074293878b0396400c854860d02921d723bfc6f319c1105e22e84e90c7e1f3425684230a261bd46e08da7082e189c9088e5f0c0e18f43f688090b3a0c1c5c880a51eba1f9220bc63f08ba105c27484ad0846144c37a8dc10efe3e243bd4827851e0cea3bfc42309f613a425685130dea370431392111dd218f43b487410b3a02fc915441788ba13a431f84ad0846144c3798d61082e0efc73a877f1dae49c447087e5a4721f4a3bfc63f0f9a117421187e5082e1dfc73a850f2272114c6378579247220d23bfd07d22721dfc3e78c548eff14bc0098077052a07b410244178c7e117420b845d09d218fc25684230a261bd46d3877e8fcb1174274863f0f9a12b421185130dea369c413877f082f13a425684230a261bd41a084170fc9209e73a84e9095a108c28986f51b82484472f926f060e422a3f2d23910751dfe25a84e902fe064c09b915688bb2ac43e6863f08ba1dfc28087e90f4a05fc27a865d1096170475587e50e6e1ce441d8e2d0daa1c3c81b8d690eaa209c41a477f86821dfc7e1875c88bb1f3431f845d0c4e181c3ae8e5f0e46372c750865d0f09117627684630a72149c3e6860d0c7e117432e86070c7e14d429785cd0f52170463f445d8c0e189c29c84b908ae141c16d853502fe397c78b87231b963a8432e8635107e44ec27c816108b92ac631f85c50f4e13d4313878102fe18fc2808d23109239d441e8419228a2ac2691c7a709ea1e040bf863f08ae12a430388e91e2e397c09b883d0e461cb46b086cf0d82348c7fc8ff5106e3b9c71152738c0e2122691d07d0eb2109c69187bf11c21f6a5d5c0bf0b612d6e27a8341068a369c6e08195175618f220bcdc11b4e13a40bf86271722105c31e83c316b53ba627484ad0a261bd46e08da706820d14313912917221dec31e80a509f63ba2938c7b91cea48e43de526fa4721fb2936cbd924d72f6c13a8be49ddb3bb48fac32b1c551f3e2bc87cea39b03541c38752a367181c3bf447b9ba212f4271847b0ea9455e1a091b308ed446e31390db8c0e211285ac57320e53f0e82e90831e8304dc3008ded9bda397a78bc6270a020eb478b4eed82c244ea73ac4fb20f5210631484ad21b51f3642087cc9c6f181c41748418eea21043324caba0ba3dcc8414b7983023d02420c79910821fa4313882f0c0e13d425488458c76) (ReplayFast.packedGroup 6 0xab66c682ad0b261f0c31584d30ca2197462b8c591892316c30e8c550b061764629839d072e37746d04c498c1e153c2eb8c54856305fc27a91811cbd06be0d785930f860ac4317862d042e47443e142b1920e0c6462742ad8c5e18b46c6828f042e1f0c31582ad17b906be6c687c30c5618b431784df06560ce40b281af0562407c5eecbdd18912ffe78880031f65007600e800b06822ffa242c48518d537be0018ea69b43251c91c89449a37369c6f745e182fe36848fb4517886e145a2c9cd5b0f8636343298d1b0b260c642f046238b0611da2f0c4d30cba137c8fa817f095a17843118e3d0c0237747038a1b06a228642188df69c0f10ac8558f888c4748e450f45e189ea12ec25a8a191932381a2c9c65109be47d40bf923b0c46292c33b8c65193217842c94d1b9b1a194c3e1865d1a3622f471c828b0ced38e632e84df23ea0c645104d1b9b1a197426f91f514421f0c18c8d8d09a6197426f91f51442356c3e1817f09ea18ac3118d1b153638c690891490e45346e0798ae5095e15e442286011efa12d46ee8d1b007e05040798ae502ba2034405820d016a297432580dd16f22bca703d1c11cbd164e25a851789ea145c2c986f49bef188c5108ce114961bd42c98c989b9b00147454dc3a19a44826c9c8031ca1363631783091ab61f0c0bf84df0ca624f46c684b50b261a447158ed7142d36365ba861118b535ee27a8e250b4602b485e47c38c5e2b246ad862f0cba2b446bd84ad0c5e137c8fa87c3142936060be8f429af718bc49d4d799d661a0a6adc62f135e356c4dd84ad09be26c447991f512f2139c3c987910c5618b44c58d7913663a7c03e8c7908263cb26bcc9b11ab626ec26f88f323ea25e42738f290a212aae55591969ab719744d84d5789be134c0d68165091e3f022a8c5510a9e3772691c4b11b25346e25a8d928b2713d431184d31b4e37040c985930c7533ae8ed85b4990f168c5054c7d88760ecc74d8e5298f705fc78b4c77957e17045624245848a1aca638c45f08b61832637c201080131a622f845b1aad313624a848702ed00ae34d86b50055312e08e811904b12a663038a989853162c2e84c25806e49625dfc03111152ef6182829a8913121c2444bb599b22efc1158cae975f2ebc11682310446321a5d7cbaf176a08845de4baf844a08bc5d74c05843e0a6a5cecd6d220637725ccc17d069b18941a64403881249742014b518a42148c2e74ab7802600640744aab9baa47da48bc4bb00fa370a201c5090922100c27048e1801e005407442ef85de41a2445c131029d212e28c84e7242920de5ce8c289067061c74c483189ce12b46e68726903f181c8b8475185161d42408c42d22511e0614587808fef111c77141c5805a0712060c4b101810d3e2a5834e8487090c6c047e58b1637823e7c10b225d1f0683780ea8f7f41c407547bd848a47223ddc25116a10ef605083bc8f6f38e407547a99af214ac6c6433d851e435a000c33d00011e862548f228f3314048a24069800601a23cac41921851e0606b90c08ef714248c944eb8316356a234c4eb08d10d3e016834e8c8b191425fc917097d1de67a88ed68eb73d940f680591af5067e274819e8eb306048fb83191c950dbe216836e8d9713cc36584c9098e474c71246cb89e602b41e58eb10d96132c395863c8ea705f48ce4749805e3c420edc1db1acd1d16117823117311cde27d920c8db314342708495035918fe0de80050032026c2ca43fba12e0fea241cc71078631a223bd01708df11bc2ed85df18e911be62185d71881105e25d807302e10fee0d7818504290fe63038a36874b0c9c0718fa88557112484e420d82a6007c0b186ec82d305941558c4a81d705a48bb81690eea05a4418863f07f205a40cd85390032149c00987e90c1a0dfc075882f0ea2181c3ca41698e6e05a424184170a6a14bc2938329074a08341809105237e3e1483685810f9e174463b8c2504fe3182106c16907f6083434286f51b4e1bcc6b084e907f205f41a08539003a44fc1578e4308de422c25a8def08ed11be1698c4c874b0fec10686850de635840b483f902fa18fc1d284510e910e9634286f70dce1bcc6b084e902fa0e94228c15d18d50e9625683410e8a0e9416f8621216a1d4a1d2c6010c0e2adc3aa420d890605a41fc83fb02fa105c31f820d0eb2057463586d90d2620f43738e75109249cc25484a70c4220dc2b99074841b20341948301237e1f6a0b4c41702d246cc3b185350eda0c04005801d029e14e4293860d05a2072c2d891c70ed107ae0e58d5882d3120c20b834100160d1429a8343003205a40f584b30f6e0c041069089220a0a3c0fe80c3074211447dd8f7b09f611ba106c41709661edc18084830682002c1a285350686006400983a5073e01fc2288fbb1ef613ec882828f018611ba0f5c3f90336004c00c80eb0c7e0d0400580812272114c0f58b8518de2f8c8e68c6883d718fc2118ff482d3105c3ad83010e6e0ca40b491bf211105a639b850b07f2066c1a083430a5e004c10684b320fe1f041d2811d00f607ac0b4865504d5083620b875b0e6e0ca4241820d0fca12343df420d89061de430083fb0f0212b410686848eb7105c39b832909061edc24687e48e6f197c241c63f0a6a14e429785270e6e1834241918d07d6197489c85cd0b8a149c29a85af18f6)) (q (ReplayFast.packedGroup 6 0x465c37a86f91b821c3c31b861d033b10dc2f9416b9236439409ec925120a2ad44774043802e08fc2ce865d066e05a41838293051e0a1c3008555008616ec818816b0fb209c40df85f9057e18342b8813d033a43943b18aa913f603bc7dd842117c509c617a8bdd033b27c4533416b82de0afc17a81da8087155400b833702d205ac306804300ff05240b74043851e05a419b865d002e15546388271047e092c124830705261f6402182bf05ea2f7448d40438aaa05ac3068601219209fc31790e51e1e3efc17d848d093e126c30c817b08e6365c1a083470a7a16ac03f8043074e361c209805d019e0dd4482815d03390dd63488d610d8e37043798ce11d6e2a0203fc36108aa1f5485f807e84ff42a40b2804884e315540b5860d049205a46788307051e411c88e81e70c5e11b400790a8827b38f4492407f970a2e9c07b8be2802f0a3c81f807f0aaa0cdc00b816b0c1a08fc1248169060e0a4c1478271027a05246fc8ef902be3c3c854413d8cba04f4879912d000e1012138c0ed04e230841418bd884e303b4140926c82d718ac2fa865a80ff005c11f824b0492197419b816919e20c1c149828f05a20b2c0988031037e01fc24684930936193c30b911d200643947df82fb09d61374896841101d603b40b5814900ce114c77888d518be09fc611416b82d20c1c11f824904960a3c6788493091a447416582d105261f644458f7b02d62e6c5ec80fb184505ae1408be104e22f6a076cc33184e09cc5f2407f9e1e196c3159002802f08fc124833702d233c41838293051e1954328807f002e0b440b6816b01da1c14250904306e6393c61440ed88be136417d9002802f05a4125828f05260c1c6788249047e01fc19b858b0ca2195432e8f830aaa31c4076801706ea34c4203816d0cf1101e82a84b509f6101a1bac5d106ea14b430684b509f60524203c7110da1005e00a801700320ed467a8d3500ce0122076c337051e0a4c0b4830719e2092411f807f0ca219540768015002e006404c8cf500ce47d425d90a91eea393c07740ed80960cdc32a865d225a03b40b28ab102c2101c854816d094101fe2c586550cba0cdc043813d00fe3e0c2aa83751a6244b48798165080b2ac401890a886eb03ac2e8852d0a620dcc3068581009a101203fc13d010e0b441658131006206fc1ba807f009a10147ff4d8d866e05a4539c307189d2926630861d18cd27c621b8fca8e0f2d4438388998ba62d4479e47d985260a3c42847d5886e10d453d47d3a21612e4009800b01d63b743e9851c82d30cdc0b447d3887e020a0b4c28f02d21f4c4f88e0d12311f4e14782931126262c5cc8a5f0cba2ad452e47d18b4622623e3c2f51f2e0bea34cc9931ea627e2156d03b189d05a6147829311261f1c52a87d10d3227c493082ad02d11a6606987d31daa1a6452f47d38cba297421b81a08fa30c4c52a41a181a606043f681a08f9705fc77d47c986260c84534466b863e27fa2c4c321124d158612f82550aaa43fa0edc04902c247d419581b103b61e2c3c4899909ce262c6fc902b132e12ec30382df1321076e02481db0ac229540b0832b004206c22b0c1611bf213d419581b123ea15043e587c914ca40ac30384bb05be298a2a0c1611bf20cac0d891f50306061431385411dba05cc09b8dbd0062012c3e987d1003d15060b08df909ea0cac8fa84df091a12ec32d85bb1c7a181c53c91750a2210c437a86f91b821c3c88985f122fa10020edc4f502c20cac0d891f50fae1f6c533862714ba37e48158a89094612ec303901910890126024808f13fd04e61899064811f27cc2738627120a292491c91971c7a27f437a8601096a05246e08de50e8e18f2024c04914ce1f144c64049833648ec4cc8a4914e61f543ec831500922a2449281490ef2180476b808f0d220a843548178811f12d40ed404989ea0c540c0862702ba141422b84a90c0e23a472f88451df604ec09c87230e5a0a946b086a71e4a1b943708ed505c2162404780490ac2119c2a0866a9afb0ee44ca4ba5a0ca16943538ba483b70b34167830703b529265248d7d14b929264f88a55030236345248a5e9b1b197452b4d7d93e248ec52a4d5b897639526abc42f0b460b520e8c003052a074474840bd89ba135405e843d01c60fb401a8120991f0ecc7174c6b9fce05ba542c7271c2e17aa419cbaf191e32cc1138bc28f8713d421780ad0b460b5471247038af210d42f8415182a2222c165468984323c9c10b818b09c10b9e17387028c5b0c4c18f8a248b27085c2758218884310dc53d8421150916060a185708ab7420c6e391668a8b3704361863b075618041f98d6b05a10d2e196883280531514014834a8a2f026c07644db821a3eca269c4fb1c09120e2a981f90b010e762418ba6849f15641278d7c85ab13242658689079509be0bf9198835f182c6f1401d8b261dac0d78d8d0cba164c3e18d5b09ea00744a38945095a181c9288fac803b363432e8593128e06bc6c68d5b0f8609bc2698593003a363419587c30c56137c26d88551fb212b40d68d571c0e123c7e4860f0ab625047da83f284df0cac0bf84df1eb2145a0d7c653035e164c3e1862d0c5e2424328831918763194133826f185a407c5f041af9b1a0ce40d742ad85aa30820d7c653035e0ab411f839c989309c460f439d8ca2313c62c82791855) (ReplayFast.packedGroup 6 0x15bc30582c501da0cec88e85310b6a35d42b08093025e06a431145318a0e116c8c684b10cba16e42218699008246b473385cd0ade0b1488e85830d6a31bc2988e5d17651ad68c691ad1cce173432e85b908861a64020856f058a12c422d85070ac2043c88e86238b72110c32e841d8ba609aa076d18d235a13dc2dc84430d3201042e6841d0606197422d85070ac20cec08785f7124e141c258804108b644742dc84430cba174c2e180ec883b399c32e84f708b6141c2da856f0c12182c162841d0a6217de1de82ee8adf297c2b78a5a8bcf2d4c5d945cd896216e4221865d09ee46b48c6855b0a42148c2e691e1231a0104311456f9d9a2482020c4f70b7246b4258918d052a0104163856f0bce156c2908551052a432a2f3c2c70c164464888456fa31a12c427b91ad00820b1c14a86990cba16e4221841308b6141c82e90830c02182416291110676046408983110ac216d45d9856f1eea1f342f3893909ea18942e1864d0e6a370431b8e5f0b462a822b7c56f1ed608022f3c9ad134a0d5c4d342c79ada0b1a020d18d09ee0a5434c85b9088646b4258845b0a0e19e40208e670d6a46348d684b109ee0a5433c80411cce160434c85b90886116c28381190bce373492187310bee312c1de8d7f04391cc627b85810b72104c32e8351152a2a741ab8a968adf49342b7861a8bcf16e48c691ad096213dc14a86790082399c34c844308b6141c2f346b5840e179e6b685e71b851a668d684b1231a2a9c33c86b5052a1a6235ad18d235a19742dc8443154e12c452f850308261ad453b8ae115d21894382c6d30b820da491b44c389863afa35ad18d235a19742dc8443154e297c7668a5a8d3b051c6d5404180823af234dc9670f0a257a34ccee500ee058c1038205247e370a33cc4f709623c6c2a8855a8cdf1894315cdc51bd61cd21abc5c10c4a13c42d183ad10c21b1439183568c3f0ef427045f7852a46b42fb84f7231a16042dc844308b6141c1818257077a0bbc19d45f78b72110c27b84b1231a116c2838d6d0082370c82e85e7a10614cc2fb81688bcb01045ce90e323d5162e29491430ab516268a583ad153d160625890f523c2156a2aac5c51cd905c625c816102e1154e27c8e048a8f3ddc12a84008a6323ac20044eb8ffa1452267cfa50766032a203c4071ddd11ce2fa861a8197000c00680ca88db361c17e4455844632e2210cc13082330ac1108c38854f0a9c6c14225976a08942088223179d104665d8225846208945dd4407802a001c065426984d2328a202c16d24b241da0e4c0eb01b5070e0e181c8873b076471f8daa86eb16941ce837518850e762d28c3086eb088460d435186a21d1460d822d17510d466089169173d0d3e01787491a6509c65d7827084ff05fc13f431b842a425c04f81aa84ff18a4105831b23ce191a138c83304e208cc6404271976208a45dc41c98392323211fc015000e030a0e4ccdf045232c20e2c0051fc9070e0e18c9b044233020e1c225190906d601981d882d701346a441699b9a490c7c340278672310a00bc32902d2005c6318027182a313c1818301067230ec0b58c671e563dcc019816f125105ae3008a991492176c7e2855318ca11c46af40278652009c630801718c6151c0da8169189e0c0c180865d0cee05ac6338a9903861f7454d84630d361a7430f8603232e179c2cf85a31f8a1ad437b866f08e20d3c7168e49152505ae78c86111a56118c1be81c518ba0d447e240278652005c63185e50ced005e19480270606005c19d402782d20ca45ac862f0a1616d41df816b182a08fc2c882470d1216c46f08ba307ba0f8c29f8c61004e317c62e81c907063e7a11fc329185a08fc3f2925f0652292211fc3290c5e319413a827b1842409c5f0416b865218bc2ac82430b6230b42c58c6504ea099c6108c3b03de411a0b4c3290b4a318c0b4824302d20ca42d28c63043e2d64616816b1746088c33b416b865218bc28580390f763d9c18091bf1f7e3c720b4c329182a05a461682210ced05a61948c150b4a318c1238ba3045a19da09ec17302be42a2021c33702d20c1c6278043051e162481d90950f91010e1478043066e04f43b0926102d20c1c60f833705ae313a09ec0430fb21974147813c80870cdc32e8169060e0a3c021816b029237e40b790c902c2057c13f823f03b618bc033423f82d205ac6fc8161029205bc25a8043002e1974149828f0da200bc01a87371b1a11543ea866b073a1a620b5c043066e19740b4830705260a3c143816b0c5e36741388583047e19ac80c8c60847f3674256823f1a4a1be43878815026e05bc77c8cf51e1e44b42dd837501a62f7a1bacd511c2109c613f8c7319123a94033827102dd09fe3ed878b156a1eb2138cc73191204dc0a282710fb62342138c4ad102a08fe4fe84cf132d05ae32e81da80871974149828f113a010c3aa8869232e1bcc6b09239112a3674720887c80870a3c32e8293113a465c3798d6102d237e40b0887d0e6205f443440178cba0cdc0b4830705260a3c143859d049208fc00b804305a204dc0b58edf029209c444e88150ea909c60a4813704e209fc5338a8921ca181c3358c6684ff465c40a86f914ca1c3c7878437241105ae0b483070492010c168823f0b3a197414782870fb205ac138c271026e189c4cc84f523a60222138c62709ce))) (q (q (ReplayFast.packedGroup 6 0x370484647458d5a1d1432e89728e8b23fc0ed827f126915860bf85608dd7170432246ad83b60efc0958ac30d03199c4f5467182fe13d471846678c4e1abc84645618c4e147e27a908d1c0646720edc51f03b613e481b84b90cba14746b484130876151432e875509721474209856116762d142eac5790b7f0da414586708ac319743aa8561051e170c14585d319b515863aa91750ac20c5c719873b0d2e2a444fe45618972147420981611dba05cc82180110fa60c4470c454593da27744f385030af21b4c1b492352145076e1df812b0a3e0b6c32f81db051e2bdc0e585450eaa02fc82d8d530c9515161458c3883b70b6c0ed451f8a3e19742a0c3bf025625c228fc973128a18a447f8647062e1cd46d386a91246072c14788d889bb167482d447b886a448a152d0d313d904ae1de8561011e274c47f812b03ca260c25682a50eaa1e8c3d284e7137211ec288851313ba108c25d807923e6279c8f8814501ba34c223dc6f30dea35846e08ed52422033c4d48997017e192a152cf29243d0a8e21b922e83cb1e8c3d282db02c20cac71581b109be139c4dc902b091a12ec32d89dd0b76175421890290af21bd437c8dc10e1e48442f8921d132e26a4143859d060e482a095c9d313da0b6c82482a311fe058415281e5132e033c071908f02550a964f686470e721c3c16d904911fe18a43aa84371be611ec3a289e6854727b4714898283cb265c14a8077024e104c223843d097a27745bb89e6825727747c089e6811f023c8bb40d186260a2c0bc82a5054604ac340851f0cce16fc0f280d105090e6e2748f56811f1bac2b083bd0c460e6c04743f3826e31aa1cdc161065606c48fa84d50a9205940bf84e907360fcc3aa86270d0a1bd40108da716b61e1404487eb026e31ac2a043f389d21a1431386ad0dea16946f5439b82c20cac0d891f509ba13540bf84e909fe189c3428a4b0dea00846d38dc1060e2e44044863d16aa029409b859d0c3a05bc2a283f307363152356c161065606c407180eb0fd610047ec91b10041023e2b08e130e5a1ab434286f30dea35846d3808e8273384c35686850de6358409c45db9c261cb43d684e905260c1c19d86590c4e30e462c85db0c791eb650f87a99e521a123c2c17f23391bae2b0895d0f0a1baa047ced709d20b6c09c8a1f0c4e2e4431e80a50b3a416c04747858a1e3db40bf84e9062625143c2832b1c6229cc49a478589d23cdc48946eb912225ca357c6af062641aa09cced702fe04e450745618ac21bac3c247458ae615e44ee8745132d1e164e389d3212a260c25687850eaa376c6ea921e8f0b143c4cb829513720c0488247638ae6111c63c46eb8dd6158428783bd0cca1f1451584e9095a1d8c28986f30df2372c38781611032205c3998b1b14ca0cac8fa908f0362137c584902b0af22b3c24691b10cb63f642dd8ea30ea91d8e21b843108461d545848dff1629185606c86148dd745dc37585608ec3445439147458872245a375d0950d6a1f145239095065213a43758755232e1bd450f8da71b820c044fe88270b9a283a375d09506521bac1808731a37e27f2375d095143d1ad67f986848d33190c311c50f0cbd183e2748dd68ac315844a245e5816e389a2e6d19d099642322b0c95112ba15842e68ce10dea1a7c2e68327030e0c0447f84e91dfa25cc31790e50696494c1048923237e1d5414585e5126a169405582368bcb0a3c0e5804f1ab22efc0ff45cd886e108c3aa83a512d9158647f850f09d7244c0be8f6d1bd111ee256847a877b13ac587856116860ef45a087fd0dd513ae59384eb148242544b444eb877a2d042b084ad0b9a1d5427586f3216e2d0a2e6c56116860ef45a084ad164e13ac3798dcb0b9a29041d28eab167917362b08dfb168515be18f80168ac30ef45a085611482465c3798d611c82278a2b0cb2712d2158458783bd16822bac31384e7065620ec41c816123ea137c0c18185036240ac24684bb0cb62cc42dd85d50af210c428886f50df237043878a7f242218f42f88c6b23622ae42ce82871ed23f647bc45619b3a25a21dec3bd0cba2c9a1dec9e312d213d45938b430c4a0ef4520883b107212e40b09095161e05fc32383170e6a2bac6d386a91b820b84846863d221605cc1048ab90b3a0cdc09b91e31ed1130e0138c56877b0ef43aa8b2713c619745cc8b42877b2c9c1de84c313c5151e91b86d289872c9c4b484b902fa189441d883902ba371419187350e76370434b908d034a2ae40678a7f15d63b9403b864b23e2058c66543bd8cba2d0a178c4c5098503b603c8d5a8083463425884f7235a010407682c70bc90ab66848c9704662f320d4c5a914ed03b602080ed0526100402080ed066e16e408a811b235a0a4c2da865d0f7e0ce40d48fe9037a165415641a98b6a16e422184f7231a116c283800508023fa41de82150432350427085230a660bc42ad860f02960b22076d18d09ee01048d684b10b9a03b400287111f6a047c0d485610a8e14c612f853104a9158627b854706060c1c2c090f72281151e2da87a904e210020d4c4f7096203b43888fb5023e463402085830d3216e4221865d235a06a42a385b518de09c484b83010add151e32e83070add06a62a381a904be14c68f090fe835316d45d540eda31a46b473385cd09ee010434c85b908861974258845b0a0e) (ReplayFast.packedGroup 6 0xc1491140ed891e37c204ec665002f005c04e80ed130642544e3812b077a13c431381a113d60794256842b13da41246e841a1802e04ac1de85a3013a03b44c19095138e1e8c3d284b90cba27b4323873913721c3c7078755085e3b22076c01702560ef42d180ed0eaa10bc0d089ed1bf61ce43878ec88343005c076812b077a1d54278865d054627aa082c339178503b6076801702560ef42d184f1020a19bc4f64105802e0414194833b052a265a082c017060226e2076c017138e03b43aa801702560ef408289ed054a1ce43878704820b04ac1de842f002e0c640d0865d13d503b600b89c702560ef4278819b01da041415287351b8248444d4829321bd041600b812b077a197436b89ea81db005c4dc8315030204ac1de830721aa26a200bc01702560ef40768755248a1bd46d387c281db005c082809d212a04ac1de80ed143e041400b856f0c4503b684a84f304ce168c2158415148e202431285c30642290c8108a85147a15cc076441586020ca43984267a12a183c2b786ef08561fb200bc017082a2bdc13388170eaa0274082909502560ef42d18547062218aa2a3c105025649242a3462b8b4613cc6b18a471932421a133c09d0f5604ac1de8267052a0a4c2c185b50b460ce43154267813a1eac25c812b077a099c87d87d500ee3b948998d5c84cf04ac1de85a3013a1eac30882670faa12e403b8eeb1dca04a40af8eee882b005c20a8805102f04ac1de85a30086151a402c755020a0c0404e909502560ef42d18547100a2a2c5cc89fc900b46c40e587dd21f6432c87e8ea50ffb01f474847dd8396416c392cfd504ad151e1de87550b6a1c9220ac017013a04142a3830102560ef43d58415052a0a4c2c185b50b4618aa20ac3010a8e176c25c8c89082a39bc1de87d5a2ea168c5458a790b8610a454247d382c605da20ac3bd0b6a168c20a85830c5745d468444158b461efc25c913100ee3bac7728163003e3a447b982672312049a133c41308861f742e987d31a3e18745424017813a041400b865d15ed005e84a865d002d04e62568810820b04ac1de82670b4604e404e81050cba2c6c31284150eaa02b421787d4882b197458d809d02560ef43d588070829041658c842b020a2c6c2e18830820b2c64215816109e60cac0d884ad019e3f5c37986cf0c561d54056828b020918ae06780e31f362c52133c12b077a18ac13347eb82fe13cc2d187c9a17a065a315c7c9027202740b0862b097219747728a8a8c5704e409583bd0dae02745a3884710923f6457b85db80d646ba133c26f0ea904e609c812b077a13cc1338a2b0a8318942d1862a84cf1f2409cc12b077a04e43aa82670fb228aa133c26f077904e609c8a2b16361f1432e8b18827302742a0812b077a04e452386270dae2d1c3d58b3b08520c642d18f890e461cac353870f05c248742bc82670be504e632e8541013a04ac1de81390dae291209cc7eb0bb604e23f5c7fd0c4e168c7c490d50e461cac5618d610d4e1c3c0798ed505c21fac59c827b24391ff618a8a448fd710ac2148b388daf10ac67086d71f111f6e21785a30c4a13c443b409d813a23fa275c00323f5027609583bd09d61d54056809d0cba10bc4b985a30fab0a2c2e18321217617ba275c7d5013a1f6c3e680cf0cba04ac1de880712e613ac4b647dd8b863e4a3edc09d0256244c1de85a309e6197433789728fb30c7c6b146c38e6a1ce436186d51bbd1056584841516291f5604e865d02560ef44a8875712e51e663cc87228fa72d142aa8b3a8f9304ac3ab83bc8f3317143cc454182fa05fc515409d813a23fa1b7c0ad06dd13ae19081d6813b04ac2a084fd09d625c41de84f3085602743aa80ad1aae35ea04ec327030e14341de8fa9035a0e9424a896d101225cc317809d0f691eb630e86368d97168c21786ca8e0b170c90344eb89d625c2377ce41148d1a066e08da72356132c74a454192a225c409583bd1eda381a25fc6271749076e8a585c701ae12fa095c12b09f2076c32e8d690a821a0481b84b9212a1d5428e8a47147a10d421d85790a0618943828a428d0315040958d6903b613e432e89131bea1f3424780cf1be214743aa843b12e618944b086eb12d919166f98e170e4d15060958d6909f219742a0903709721d5428e843b0d0227b44ee89e70dde189406a86448d031d54340817d1b5a12bc5a2815d090915062a088fe8ddf16ec2e0909b13cd1506095865d0a811a066d68b3a8a8336b44b941db825613e40ed85410972197428e8d691636104c21d8b090a06189458a85790e0915060ed895082570efc09581db163227ac2a08af70a8f425400bca45063e0c048828017168e18945cc8dfb0eaa1cd41498dc1211a2b0a2a2c2cd04b604dc8f141db8f921eb434084f903b61f4c81b84b90eaa147419a86271ad2104c21d85470a8a0c1c57c80eb09722b8c4028af10af2442c2e086ef143d1f4e0ed87ad126a0c1c4a247ad8d0213e43d69037097219743aa851d1ad2104c21d85610a891eb647f87c90c4e1eb432389728f9319743404745a11a45fc320468183b60efc095868115860c1c57b4681877e04ac34046ad883e48720edc1db0d5a13e43a29037097219743aa851d0c4e35a4209843b0a8a151c13f8b3b211a15e4395870f2401151e25c83c1158a31dc55f85790a060da42a347ad8e6a)) (q (ReplayFast.packedGroup 6 0x1d1246ac0ab01622332341c25911aa1a0c57d483b816e1bb40af81630bc91a0e56f89490d0626e489a8589117d1a0e25c817d008216e420988bf0ea620ec28f8683218e131c8fc8af4879b16a41e648d595f625245118adf212a2352082c105179d279e177825a908f389455d4503863a3a4a12cc2590a06211a491c45b1245140e2818dad04b12776312846b0952181c09b88451dd629624e3c0170c0e0c94522450384b219844a48a9d1372140c45f49b9a06e01043d58aef002e46e457345038a06184489a8c5b066a0c0c7d18c668a0703d425c85b90826140a4b8c8e9161a46e4589496990722bfa458d2311b1d1fae701864684cf106413347c98c6226e2375c003039a1faa369c5af20cd140e45f89e7107503f62bc84af086a1bac369836913ba38b407e838c85e31704281836905e1140e28185790da60da4786425984b22a6c12c87c91252280c36f88b1002e25a41908e93151d25a646a86de91631b7c1e08041153a2284190847a8f931b7c494909514051f1e2178d570f91191e27a8da28b0b12d483d902a84b309642c2894715f6288427a8ad10c8e1cd46e08da30c020c840b08f7d096a1f1c45e8f8908f6287c57647c79dca29722c2c58504b2251c84a8a208b0b2b7412cc7c70cc2271c12c8a23145e291464c80410b0a25a212cc8d502c212e4283913b0642058427a8625148a398c30086070e6a005c6d386a91b8201048b390830c7a04dc2ce88b102fe0b840cb8209014a096419c828f1aee097212cc25904b606e419a910a916322c423d89ea91ab2b4c313817f09ea058446a8017226a12a44748845026e3e340b8807d14bd235627a84b909ee01042dc90c5117e104c4f38aef0b461e04056897115ea065c21f88d4938f1f1c330894912760c843ab8a47148a250400b86011ad2271c23d893e948f3a4c49d4585864216124b4c4f50c4a398c39a8dc11f16286a2c2c4b909f235a428e84131cc6291439c8c990e1e25a42c28df2948b13d46d94a438b4625623e3c7c70cc20c0c02087cd8c2245ec00b47c78cc20c0c3e387cd189e0c8451147cd866e30e414588808f8f0c9c0c390950f9a37d40b28c4f091e059c3e38517218e0c8443286cb12d529060568a6c947f18043038475013928f60568f02882f051420b4a2b81d6038c3e04a1f88e22b92507c0c909f63b824fec4fb08e9278e00289e293f71894846414b8c02052c27d91e893e313bc27983bc93db2d443d249eb9596423c52a49dd8af227724f3cd69218e3e3457385bf15e911ae254860708d5201609f8804820f171408345898b4a16243a949e3876a3bc22eac4270ba917466018c011ba643c42e849dd8b8217c438486cf1b9636ea4e9cec720b9271e2dc841309ee12c46ee834708e237c4863885b10be12bc2bc836922d61b4a4dccf5b05f526a62bc8a3e90573aa4060441b883647521e1c41b10550b3e31782ce80530f0c014474982161d2215ec2bd21d5265e00b89d2909312d4424498380763982033cc7300cd0dae19f836a879b13c41e6497189e242f24b6c499191506ee0dd92608ea713d43a949698c0211d444049678a0e35a4863924c81f32df45bf80fd01f12586060816e92bf13dc258825f04ae02548aa494582c237e2491c09722a924862b882c508e1244e6d3919c86af22e445b8357117d23fe72b8caa91b3446482e48d5826e399a1aac60b06aa420a15bc2b70572459a1acc60b06b122960c38e468aa315442bf481782961cda02bc4f51b4e370440b8056913b0584784488b84c2307a43bc0e5089d212e14891908f9713d43e547198c021c62424c1470e6d211e6d68afa907713d45778839815a355c8cc483388b647846ba4135803e050409a48318c4e212a107c5a3041d20b62b88f4108e120a62d59012903335cc2d841ab8356147240bc137031d20262478e8e900b05846e7880701d6293c00f814502e11e8e3d182ca8fdb08cc5d047eb80da3a423eac0311d211f0e0b1806302ed1e9627c8c7c8f473884164479988763992398c44b074511ae7b1846a8e0b12e473746ef83961a440f2cda70d52079230ac41f0c2918ae2dd862a8d8713e421d8e528393038c0e44465980e31442328c5a8c5718ac6f3466f860a4392315c32d093e3a3a167c32d030e0bfa00dc00f02be2292004c1bf0012006c0dc814f059d1056296841483cb37040f2460f99a20b5c652428580be068a083c0d7084e0a1408385f103c6017c8ad41ab89aa06aa2f0c11d07dd162670186388a8f473c58591cf083e2c5a20ac5330ba10a960718d94841f10ac2f740e781ca039c00f41e582f23f7c0444103875a106427985c30a0605fc32386290d85034606f805c813b005c330809d03ca005c0688a3709723674581817f0c4e083c3aa828b06260a941de842f015a3e243f587230e5a1cac09b86a70cfa1c3c0b882e11cd2017c13d8102854b13e46b4851d1642104c21d85790b7e2caa107c62702fe13d481b8807077a2cac20c81a18f323e22068c017013a0dfc3aa817d09ea034472087d90d221a4c1de8da70dce1d4c36f8a7115b60c140e581a109ea12bc2bc86211a2e064a068c37f0eaa05f427a882d10522c0c313831923ee367c2f086910d2a02a405386a91b821a8c1708e5f041e181406842678c52140c2c440ed81da38020f2c01712b906866b48b208257) (ReplayFast.packedGroup 6 0xc0442688f5120623c42d2828d0c520ae400b82c5004d0ae6276914d09522bc452f4267860e0c041298adb0cba099c49c88650ac22552133c3070602094c56d865d0672099c16282b910a609fc42b42b9898612c431284f5078215e425780fd108a24cc30090c722ce1f1c49842678c4a13d41838017229a12a430387230e562c6452f8a451b961a842d285730af21c9c75585df04ce216c68e885e84cf0c1c18080ab15ee08dc15c82c31a4e333c10382dd1235094e32e825304ce0c76287825911e5099e1338307058a0c04129865d06720cd4191831c898716947d8431d909a23b447a890311e20c742d2828d19bd0c8e191893910ca169414684c28647147c483827f1215094e13384b102ee055c32e850f00fe09644bc87eb10da0c0c32e807f0a1e09644de85b906720cd4191899d161e1694146825319bd1fae4bc89bd1c1626ba133c0170cba143c13382590fd6143c12c84ed0952181c4de8a5f1b462bc62b991b50e4634746e58eab11f91fae00b816f05ab04dc36d89bc84cf005c32e833906020c1c58d8af1095216d427687eb0c0e2c642d28fb10c721cb43708467068e459442e921310ca215c42f826708320b5258dc3070602005c32e8d6915e21fae7ca8b190c0e169431c87231b961fac476890321a623d23f5c6070b4a18e4396868b09da1fac2bc8a5f122a1d4c43247eb90b625943f5890e963313b41e0857914be24e2578c16f026e0c1c18084ed0c0e2bc488386dd0e5218e46ec85a515492c5e51885d514692c562918fb69627170c75a4b0f98762e8c07f8b8283b3116c0ec48df86fe21c425c8d69218e237a584cadb16112c367428fa896130dfc4bd48b19162420a581caff23722bf257dc99709da2a147a78dd895f32564490895695ef0a346234a658b7235a421d88df939a17544e8475b8ad21d6a458c20703fe0e5c2b488de858b16d453282c514a9147e0be86251162215c28f892a95e305bc09b81490db6005a575c44924a91f1e09b87c695d3256441c885895c71694082429f853e2f0a53fc579237519064a691b912a117062e084270c81296e2d18a7e907f10bc2d3883e92e725544b2893912e6296c86c43bd89e20ef2570c9cf103e273256ec4ed10892b6e25c8edc95a702744cb4acf89da4532565c4a914bd2a561f08a94870b0e145654ac5958a2dea566c10b1921063611f818c9597340c5c6838719f92a3e5978a8e958b2e241138b868447088c5e54ac3801a3d3255fcc97179a089c65c4ab9a4322e82558c003248d2ab610f821884c309849314047843e030a011c047004504065c08ba10202314a550c4d51ded1a0e2d48682953f09946c84385870a33fc1c48b8a870b0e0c1c28b8e83d307a40f385210006077223ec1e703d20034826422997d208a45f742339a0a32541198bca84d340dc4e742658a1a11f20d9ce6b036509861328bef04c22fb2132c26504d11bb617985fd0565018637682068047008c0304a9d8c0e005a1b0c37d06c12a6607a80e8952f165c11ec23d1e7d2a5608d824b01912a4e1cb8d6c8b37170c2cd4a8f96662cdc2148b3e8183052406040d9951e034c06c88ce951f221406b8a349517034c06c8874951315e44be459b8b8a27a21a4c9e50692278210ec5910b36033410e4a858c0e265a53fc4f1245129e62d18a329113169455642e78b4a168c55d421ba1e243e410d850705ce026c28d81248a0702ac0588fef0a06222253bc2c3058247aa539c4b914e6431c0754a5594aa420a539c4b9221649048638ec094cb417452ac3d90b7118d625484ef0c0e297c52a8f551a9514ce29285330b6116662cc863494bf189486d4a55929a18945244a47986a311c1118bac945f01e42259182832f13bc88386e30dba1a34394819709964532503c13712722a940a488e901391f1e27a85a3015a1f1a4f8d2330e512776303895c938f12e479049b9856228924b0c885015a28ca45cc563040922de1168c128fdb315c3f68c128e8b00bc92b46ed805e3b3a341c0b1179d07668f08818836b06d40ec803d02dd0f3610f830c86af057c37642598cbe1a0c12c86610e8a26e445c8357002e27c41e687ab13b90f3610f80c91f8a16d4082821f0192184445b8d0b01622f5a1abc17d043e010447f85b90192104c2da89c7116e13d405883cd06ae065c21f813712c122e625c9037218e189484687230e5a372c34587531d4222e24e3c0ab148d26e631289c702fa010428f88548e8b281c4dc8745043e16d47e280170c2228bc64c8a1b016246e45eb8a190f560322517c21f0b6a3f1484a830d0c0e34423a2c4b909f240dc6b490c70a3a104c312908d0e461d146e590951da62b324dcc21f008223fc4dc80c90b6a28bc4408fc5020b02ac1468104945f087c84a830d17663fa419b83fa8e8b1d1444049b98c4a423439184b9218e010476989b911711d16312908d0e561c3c3a292010b8215e451d49b98b72104c4dc4a07945e005c277821f0c2229542da876b0eda24244a08fc50c4a181c2548a45016246e44228a0706222f5c49f85731286059406490b31e8a246252dce45103d295600b84ef1ad224fc3128607095229262bc8844945f010410f8a2f0192484c2da82891f8a0412523cba106720d42517c041096221543128d69218e24fc07e8942943f163c78547eb8fd61d4a4dcc6250b86))))) (q (q (q (q (ReplayFast.packedGroup 6 0x112427c88070556036c0d68acd006a03c2043c65d0a1e0b0412c89bd0cba143c160825906720cd401c8625010e05ac18182c502d2005c30884ed0952181c5678a5f0e46372c39385df188d0b1616284b91c56271c0b0924102ca135401881530a3a113c2c2843f0b150b164da8a5b0e46372c4d790d312f105ae043865d0a1e0b0412c8339066a0c342da80c9111226742e080c9212a21b444485b5051a445c66f832512fd021e312865d0a1e0b0412c8339066a00e46b4808706060b14754816b05a90b166b484f9097229cc863851d08260b141d48872858b0ea44e0897d114e276a043cd690c4a267416280871d52128c16ac01709da12a430391b510890b166b484f90972431c28e8413061626da160c65d067200e402f8307058a0b044d6887b0b4a0b542da80c9222e279216ac28d0b4a35a44f084af0af210d490086bd0e1a27a473990c70962005a160c2c5060e0c0432e82c10b6a032416a85a511c62ea216acaa5115e09bc55e42c1858a0c1c180865d06720cd401c805f1ad20b5416080170beb24e42d2860712ca18e4281ce730e510b566b484f9097229cc863851d08260b542d28a3f0c721cb4395868b0d821c3c28188e71b722372281c7531352480216ac3c1115e281c5098ac1095e15e452981571d750b16162830706020ce419a82d50a0616d4064888911e21706426911711f5140e19a833906020c1c16282d50c4a00e46b482c1002e13b447885a50c7a1c8c3948dcb0dce1c9c75084a70b760e4684d89da85ab189416a85b5019222248d1801709da18f43918dcb095219243938a5f0bbe2f0c18b8fec85ab12e427c8d6914e6431c28e841305aa16941858875138a276c4c0828d21a615e488642d5897213e428e8413218e0b52162c2c50ec227ea162c4f50c4a0e4416283070cba0ce401c83c106fa021c25785791632211400b8601096213dc53b87112106406c7674391860e0b1418083392346005c06485b509ea0e441e086db0a06147e09b89c68a0727ec3918dcb0e4e169427a84a914be140c2ef8bc287230df42578579154e297c00b42c5860e0ce401c8d69058a2b0c1608e1b002e13bc6b4865d0c4a3e5430386db159e2c6442281370e5a16942bc86e110b6119c14680ab020a349c5cb42c589f212e428e90c7066a29cc6b483070602189427a8a3f0722191c00b87230e5205241628dcb20ba3a841ed902507822b8c46b43918c4a12a45678a5f0e4615e46e58ea11476434c58341698a0e116c41584b109ee16e4388909f0732420c82e90f71e2a05a20b5cd6909f212c439b916720ba348c86380811e320e442fa816a894712c439b88ff22ce3c6c76742c1810e141c22d84b106b2205c040804d226e3b3c16182c122cd113e25c84f70b721c4422783990726141c841905d223e1012235c3c123722af21d4c2f1136d0c2e1788eab10e61ce438785c085ab12e41e082f1134d0b3e51891b9146d0ae621784351639094e7ca8957129627744ae862703cf15e456e40398072079c1298b0911ed079e01c82530cba010400b81e70082005c81b816f026e0b54183830111121b6c76186271395079e4818625057100e601c825303ce2b6c403895b0cc20b3c076832d0f6a3ea44ac8a43127a16ec0678e6d0f2a0c1414483c0859f2b6c184830b1296189c48e829103960ea410381ff096213dc8c685690aa1079e01c82530386079c15bc37f142d099e1bf89f483cf05bc81b84b900fe051404e8a2f06fe181c51889a11465070e1bf890c801314a429d860d001100e6129865d06720cd401c8adb0082005c277850f04b20c1c18081c303ce12dc2258d4d0252049c26a8e79035a00ec6cc41e7900e0c8c303869b0eae19020e1cadb0f7e37c45758d6901b61e0c13387768073094c19a83390a1e197412c8301060e0adc020801709de115c1678129024e032c73c85db007600e41be91650782070c4aa896b18f625ba0e1c62513f61c8c6e58ea11bf6244201cc1290072143c12c83070b6a0c040e88b5303ce160c637914703850b3e22582cf0c6a0c8e4b9896a859f05bc09b84ef08d625c215bc041002e19746f890371ad2128c277829b12aa25942bc911a853713bc1338607121e3d544a64267894615e452f42538536094c1338adb11ed0a6e13382530a1e0a6c12c83091b3a24f214dc26715b6094c42c82530cc20a6c13342b5856e13d441c87750ee6252c4ac8af90c4e0d642bc84af086a2114300908322ce17fc1a3813701121a1c716838b06ce0da44ad8aa90f310a6e56d8323060a0cb43da8fa905363a140cc82cf056a07fc48e43a989ea02744ee84a9229a211439685730af21b84101895708ce12dc1d48ed8864713d456d8839064602742dc84130962256457c90c70af216fc4ad432389ea20e42548607129625643138d69108a15e44ab426784ce094c4d8826704a622cc50b826704a613d449e817d097205bc0bb813702ae35e40c9426784a6099c47b825304ce25ec19189bf060a1b7c2d2807f02de265c54284c3826e239431c432380fe2bea16eced70ef235843038d8f0139099e12984f504ce243442c883912b235a44ab8579086a0b7436f830512960c5476b86ef12390b763a991792401099e03f816f013a04dc88386e30dba1a343948e15159d094e32e825304ce2b6c18e42678cba094c1338adb060e) (ReplayFast.packedGroup 6 0x381c39688fb0df6144c2888437084623e44268dff11f9079e14a87f683670c0400489c9051a45646c589c3124227020d7c0c90602002448088f50302465c37986a70345068627381a083470c64832414b89e23c5a087d1970df21c3c37a8dc10b4a10dc31c861d23fd0326064810f060e002449b84ad0ed21d9c180892b1c0e24c40d189071fb248e471e814b002d068e1838009126e0c0491d892a832f48e400b410f86020c1c0648339032e068c19a85a509ea06b43b7877112163f641fd82891b1625343fb85b5129e337c65980b1085609dc5e18ce5021e2fd20d6c6270d5e444a0d1c4f50012254c31386af2421065e19c84f5060e0c040cb923b0b4a465c14486f51b16310c6e0894d0b6a18e44908a9c832f0c0400481968343169409c419792a604ee18c8670827348548cb41058b6a009e144802681930c1c18080090192041449b892b0272214a064c0c9020a13d41838301001224dc49588530eca13fc21b8685095a05fc31392391c7a20c437986f50dee005c30286030b3a167c6d38e2d124213ec5c8892f014a029c2bc921b068e0e2c23f836b0d6d04161808009020a13d409d816b87361bd46d38dc10b9904ee00483010ac2254a082c86310ae471488940c9860e16d406489310b4a041442e411381a60a2c5fa40f18c4e05fc35b40c1a22222c2054c9810fb6261a046c4ed0779021e0408057809a01446a440399d5a06ca004c009011a002402b893d018202a40048661010e015c01c890d12b2290c403895b083203544a58305065a3ea436f85b50e92044c8b140d5883213d4313817f0341030605480090cc2021c02b890d01da46b406040a98012015c07884f9077e002406a83050dbe1694330862f010e015c283890d10b2061c14680ab01522164055828d0b4a13d44ee809d0c7212a40cb872d0e521cac09d86e10dce39cc35084670c4208e42bb8f9f038d0356004805701aa03c627a8ae881ab015c00488590012198415a80c1929605fc31384f909ea277404e82531bb2115c25484b7088a1cb442286e10ae60ac423380a5068e0fb438d83ab12b6140426640a9977a12c477081d91785021e0048087011b015c47b408780ae002449e800906fe002404383050dbe015c42c80ab0d9616242d289590c02277452a90830b720f6c5d440878012015c16e894a80af015c0438009061226c428782591b3a0ada02bc0870012015c4d888b30d962b5a02bc08700120c243308d9d00ae237c4bd4057810e00243308309007213e46ce84b900be431c6b4851d0826015c44288cf11960da42578579071a1ae4367861480af12e46b490c71b3a2c5c6b48ad509f212e402f8d9d218e35a428e841301822b642bc84af02fa141427a80d51c463aec35c86bb090205640ad8edb0d6e22ec02b8845067e02341d785bd01521fe490240c1942e02742548b7502fa1bc456c8ad5026e15e48c78eba810f002401c8661010e0dfc060903700f203c46ce8ad309da181c0b58b03149a2b82078c2cf1465021e0048661010e367418284b900721b7c2d281ad019216d40f381a3132e03c427b8149035e23620d1c4b9013a13dc3888149147e399c31c837d0e5a1a2c0d141e781921b7c2d286070c721cb4394868b0dc239cc0f381a38b6a1b7c46a81a300fa3a1c14f41ad810e0c1400486df0b4a19846ce803909f206b410d899708ea248430089cd0c7215e44f8421b89f216940048a3f013a18e4490872d0e521a2c37381a3095e39f20d6c6df0b4a181c31c87291ce6086c0d689cc84371b7c2d286070c721ca4739872d0d1636746b481a391961d4c51841698af2068a043c0090072021c43889bf0c4e05a44e78f890e5a1b848d1899703cf2b840d6c07d131d05a66b48a65139a2a144cb84af03cd021e0048039010e05a40b591a3013905ae08c8b0300fa29820b4c161001212e401c805f09f2431c6b4851d082605a46fc809c82d312a408c8afd160215e47118d4f094d046628f88e8810f002408c8169013a13dc51f808702d505a6303816902d725844dc41698c0e021e0b48779010d05a646082dd1109046627c8a3f0972002401c805f218e35a408c809d029205cc0ab8169095e15e481287291cbe23045128ebb1601046625c84f91ad2431c51f8009023239cc0b4cafd05ba28c208cc6930e522b3c72f84cb118228942288b00818340dc03c80c081e3273c36f883f10e1021e27a89688013197419c850f010e010400b800904b226f430884a90c4a13b43038a5f159e15e43918dcb0e4e3a842ef85dd19ce110c22589da8013021c02080170cba00e41808307001203c44e589ad09da181c25492110e5a1ca4370846702320d2403d899a823335a473989e081e300241838301010e010400b865d007203c425484ef08ae0104303846b0b4a18e439687290dc21b9c2338119068e25544b5832302fe3c5c03d84b7089635344b784d106e2102460e839e823301dc03c84a714f903c66b490370be900260438041002e19741808307001212a419c80390c4a13b43038a5f159e15cc2bc87230782372c2d287271d4216ec2ef85dd01e216d45b28cef19ca0b0c08c821b04e103c66b4839080130c1c01c83350cba021c18080090b6a010400b84ef067218942548a5f159e15cc3918dcb08de1c9a004c041002e1efc81b8df11ad2002414d8df1091e)) (q (ReplayFast.packedGroup 6 0x123423c893f0cb60d1c21985bb1c6a15e407f838e83cf00e44a488911275055601c9239127502f628786650072188c19584ad09d202f43da83a51f5216ec4a180cf0846144c37986f50d9e37047cd903307fe250426383691232423449f91ed125102f601c8623065612b43b5876d1fb2000c0b2801d09d224ec70389410bca079c00b845b06b613ec05e89430846055428982cf0de61be43fb86cf0e1e24fc2bc86fc83cf12b470389410c0e0b7c48c81e7127d0a0e2e18321100233ca0d9c0c923b100e601c9176831f189c32487351b4e1aa46e0820882130a8416640a79d1a3a42044c28b058a18ac08440398072029c31182830111059e0e584e9031e029482d859d0c7a18e40b38e14831f13a40ca818f099604dc0d98a4a85070a2c0e5828f086e338437c870f0dfe19fc19580c9021206ee1628cd105062fca078cb910c4e18f405284dc811300e4053828b00860224311891b01920cac1604089807210dc67086f51b82369c37986a70c460cac064817f0112397c31381370c020b34150817905c606ec62440a78c4600e4053832b0192101417040a780720e6c37b8e2d0dea37046d386f3086e03d427483b104de189c5c88e5f0c7a0294053859d0b42167c28784ff0eca24c425692390c0624d441684fb125e486c2bc8347071611fc1b580f08367180416841ad8512183a0b3c601026e0b4201cc623035a0cac06481b305ba072c1d587410e7e215c2568685030e19bc317834b02ce1bdc1098211009e0aa43738e9f0ae6188430082d1006200e216ec1ad10a20b7431141b3887a072c18981b30d0910f642882dd86560b720d6c623065603240d6843d0756101442b443d8656101448d41ad8c460cac06482db035a0eac0b283fb08022f742d282b30a66315a202c7b5161a43920d6c1ad10a503c627a80f08273139c09c418d81260632201c0c920050fce06490a8879b03241e643db819209621dec0c9224d0ebe2678ab0875703248df43a98192396a166c0c905990b4606482d08597032416542c981920b22186c0c906190c3e064830e841b0324612414d841a05321cfc0c90fb90e7627b85808723100c20641eb819207aa1c6c0c91f410db606487a28037118400d43498062101219fc0c907390c8e0648f388617032482a43098192414a183c50d11490c160048c4e860310d42df42e1827624aa0cec28b03390b5621b82d485bb03248de42d585160422104c625019205fc1048178859f0a4c3f142099b4648a417082a10c021674104854482cf0c9c0e5828f1d2236140b342c5819e36946c241098be217bc2b9859d040e042412f416782ce3a3a161cdb113f50b062868b610c1e4114404911c830b19dc16b8c1e817b0ecc21e8fa51c0a06140c180bd003d0ade2d28c62856b058478941d18c0e2542036c06d03a10aae19c88368193032414d42a386da461a14dc0090cbd09de09d8882811f169413b86391b6a023a13bc5a5016210ac75741a38302068a10dc5a520c107962d282890bd906ce0f286f4835f0cfc22c80f082ab139c88984231ec1032606480e380121992064c00906020c1c06480e302aa26ac4cf817b8c4e12b470389a51496043e3008607021d05560aa8307060200240d784f5060e0c0434281b30dea1f843ef8a051b4e0cac8fa81610a9205940bd840107e6064a0d9c62709ea38f491c8139147e005c26a84fb23ea321a0d7c7ef15461fc450881a1065605842a4816518d610020b5c7791dae18043038691002e369c23a84fb108d0556183816b036605540d741b3860e0c040048aa3034206be7758400834304dc0a488e9002d05ae27a8307060205ac91d82a3114505ae1838301001222b455186cb0ef206bc55d4155826e052477f8155002d04ee27a816a81c7038c0648301001204ec4e485a5034221bc0d98017215a26320d9c4e70c0e18e439686fb0dc214448839265138106862d283010012272425684e7086e144c37a86c71b8218f431c84c70c0e06cc00b413b8192038c313821b0342189c00485a502763bac4cc421b8c4e068431380e30192002443c85a502761d644c281611bf2005c00484ed229a1ca473989df214a266209dc13702923b0c00b410f93fa005a071c13b01920c04004810f0bb6086c14d82ab065605840d88aaf1bf2038c00b80eb0a8e036c13b86e885570024180813b021e03242ed821b053613d42d282ab002e42b44f942ab8c0e18e416f872d144e1b848ca91f2853728b440e881b1fb109de09b81bf236d086e0bf80c909ea086c8fa84d5147e0c4c25f421b84ee043e09d84f501920c04333829b021e0cac8fa8161036213540bd8a3f04361d343a5902b09760a7e16f88c2843713d410d9196821f043c441429b8602002451688c9103a206c19591f502c206c42d2828d09aa137c8158a3f091a12ec31c865b16161cac2dd8a7e8437244c37a413b833603241808009043604ec14d86850dea369c1298efe8537032418080090b4a0a6c00b90ad14cd0a6e00486070c721cb453386e1232a3baa13bc0c90602002413b8017215a012213bc8e904a704dc7758048843705f427a80c90602086c34286f51b4e3704340919d035a23142d281af0c71086e0648301001204ec46486cb0b122c440d7ca3f0c0e13ec00b40c9860e032447881af01920c04004890111da23d425684e72226) (ReplayFast.packedGroup 6 0x205c0cf42dd804226ba166c99b12ea15044c942a390ce21ec43a8a8b08b909e627580f084ef1f64541407380e60e4c89e818284c72bd43c08aee8457168c4f241d18a0e427c30f41b795ea22fc2ea8ae6821300640068005002a04220d7ca5d0002262a0d6c423086e21d20cfd1550a61065e55b87c082f33de44194167804a0c0c28781598086441209cc32902e9019e16880670599042663988d081e3095412f82130b5d022e304909280cf0aec6b340258116019c31387c5004a00e409c85a31435022e03387c5004a1b5c01c8627027216948cb86f51b82369c2748a0b01e227e2033c7c503a200e43e280251452465c37a86c71b821a045028001007213a421585a313e6242c0a483bd1dd618044418a3d0c6d013e7758077019e1f0c0a0884a804b013c55a8024809f013c01c8a1500ce022c0004067835a013e012800109f6019c25a8475029218042b8804f156a00e451386850af248cc37b4067804a019c19180c9123610dc17084ad02ba0a3c842819e80cf48ec012806700721a1437a89051b4e37040b340b384f23162012c7c50166009401c8883007200043d887ff144e12d427485110af21bdc3738f0702922852059c001004a022e25a804f895a0562012c7c50072242c3d48039071e2424313817f095a000427d83bf09d21a144168e3d054604e437a8601026e16746d38195014a46a408484ad054605fc27486850dea369c0ca80250df21c3c27f86f3035e1a9c71e86030c0a189c09c803902f20b8c0db808b0456161c059867504f2098c3348e350aea28ec211804e82eb032419d415985461c6486e413b83960a3c7f187fc80cf00e448583b1120d013e808851480030b7400b84a509d2023c000804f0a2a1be438786f50d8e09dc07a80390f5e04ec1458a03060605d4194862f0c22326469c8197068e286425d836b06e2056450d8d310872238403383a086d700e407a8a1d01de035c5fe4175809e00e400b84a509d214543798dcb0e66288a0adce4d1425013e16e8017094a13a404780390002188c28a86f90e1e1bdc37386f50d8e09dc02784bb02b60a2c0ba837102b220543038d39026e0d1c310838d0ae61c6c4fc41758c5e0ca464480c9094a03ac03388150c0e34e409b834702ea18820adc4a509d2145437b86e702b620543038d3904a704dc1a38252809f023c09d8017094a13a401c85150dee1b9c317832906d6129c40a8137009e27da1b5c4a71411065e73986f682eb15cc0ba415b827610020acc43709d202b42d1820f06de0f2c2dd90ce8003056c0ac81970fe6005c25284e9011e145437f867f0dee1b9c06980011ced056e00b84a509d2023c28a86f31ac247dc0acc197002e129427485150dea370401c81d11932397a000c15b02b210dc3038d39094e18847cc85770001065e16e819683a746540b74197802e1294274808f0a2a1bdc37386f51b4e09dc01c81d3032e281440a8137094e27cc1c68a2686b70ca4021833a84ef09dc16ec017011e349414fc6f31ac2376a13bc35b0072242404780c904ee143c882828f06d509de01c813b120d074e07a803909d21e1413b408f802e023c0e98d0b053e2154252845709fe34e48cb8815068e1bcc37b81370dce05743728621112615cc1c088b4853f00e444041d3802e0a7c0478039002e06b42748c9905be286403c80f31406169431c82dd0e5906b601c8908811f005c14f808e809f07ac027408f802e023c1c5839b074a00e444783290c5e36fc69b803909d2181c16f88870192441c8538137068e3f8c7e6887d00fa074c1c69225061221fc2bd848303590e9614f838e8737005c25284e9118d0e3e01c884e8717023c34c8017053e0324287838b052a44121c5c38b002e032401c84e90a1e181c88282df0526181c4fb840123e61694261438b86d600e448a832907550dae01c8904854f0324153408f802e065c04781d1053f360469241d180722852047c017032e023c69286f70dce129427481d10c0e205469c8137068e225414f82538c4215cc91241d1802e00e428782531029023e1ad819710ae05f400b8f330192074404791bd12550d6e0cb83238072242a16ec6e1195a05ba15fc2bf1fc50b3e2ea8afc858b05846c942b58a923c7c0d84083810605ba159cd6b20b20b2a0dfcf771fee08920ccc1bf03720b2a0c1c72504bd00e68bb82c5007242540b081830fea37e40f34183858a00e40b08623065606c48fa84d5212a060c8cb86f70dce16144f584a7002d060e01c81610c460cac0d891f50306137c84a8df9002e0acc15a848d0cb60664064833b030b0a1c0c242b38a720acc40a813706450b1601c81610c460cac0d880210c4600e419580c90676010c195833b050e05840d891f50306137c84a909717ba0acc30b865b03320612160c1611bf2079c0e4c1610362176c0e441739bf205bc041800f07e640f429282b306450536001800f0299020e0b984bb0106001c01983f2807b440c6bb803d1fc1079e0df8529037214ec30682ca82ab14b46e98402807300e48bb40ff86560cea05ec45b09a500e605e80ff030e00e40aa801d064e494c09d828b12522464181828f0c1d02f605e803910a9055601c86b5129103fe05e8039127621540aa801703ce00741958e3d232e12b430086f50dee1be415188111b4e38b4387813712822e446f284fb105a))) (q (q (ReplayFast.packedGroup 6 0x846b484b7007a15cc147800906760c4432e80a909aa0bb428e825b072e43d484180f0809700c405c800f000615cc01e828f0042002419d83110cba03a478d8fc7002e04d40258d8503fe016c6a38113036d012e0fb804b00a2351c20e4135a1fa060a074c0091ad215f413c40b9804219742878259007a0a3c01080090cba0cec1938197062202e40dc81cd03f607cc6c380a91c12158c2b3826b01de4494074809b0f3243f412d41139f2a0dba054c03d039e06e40108009051e197419d8327032e35a42bd86310152184463482bd09ee074417e40a9804235a401e8573051e002419d831101e2116c27b81d1015103c600b89bd09520dba05cce9101fe07dc0048d6900ea34b42bd818301e242442c890e9018a024c29b90071a7d010e13188be806300f4147802109720194004865d212a065c021839b006102a62dc800902d1010e0e58c8923623a4403e9131003e084412b8255017243f487d90ca806300f401084b900ca0024147865d212a065c018804324d23c6430890cb039e073415e80a880cb01943e940a99b0e34fc1088134808700f41478021006249a4004865d212a065c19d83110276073c0e680a9137a044c0b1815f003e08440bb816f02a6156c05c804282ef00f40108009051e197484a8197006249a419d83110276073c0e680a9137a044c0b1815f003e08446c3849d041212e428381f10692459c0bb8211001209440dd90e921f60abc69f41bb89f2431c4f183d301de028a0bbc25b0f9e0982089c28f00120cec18884b90a0e294c0bb813724b201946d781ba815349a40cb83110012141c6b4909900fa3a948478c791f4e02a40778d8702ae1254209851b068e2a2c2fb863304b602940898e630e6a1cec3638697034a130426483c71369044e43d822b02250826147800906760c4432e8507093e124c77c8edf211e04dc03281750377005c2dc84f72106156c0a080b914aa0f444f341759b5e26f209dc13b040d00c6004803d051e197484a81970676141c01891431e32184487b8f1b18d2153c31884f70a7a35a484f8ea520f217e42fb846c80630024147865d212a065c25c8031037207340fd816f02ee058c0af801f02a608442dc8169a106260c549804394aa096a018c5070972010c004828f06760c4401881631d2204ee03e80ff90da26f423d89b2806312e40048507051e294c8478177006201941a4856706f6453c86381828087127c2498fdd211e149489b40218cbe010c01080c9007a0a3c07f404380860e4c012803d00420a3c09d80c921de30e209dc04307260094010803d0276052413b413b8412072c14783bd02760b24300911105421f2c0ba805f145a05a45854175911a232418c87ca8043197c0218175128e0a7c19a8393008605d40dd81610362008456841bb8726010c0ba88bd09ea06ec25a8a2102fa2b443658284853f010c0ba803d051e0a7c18888bd05160e9214fc82700790a163bc8ed715da18043488d1b1bc906ee5108ad11efa1de20bac03d051e15ac012413185a204c4165408980061f52021c65f008600f4147832b011205d44dd4089850a00f4021832b051e022414f803d051e23cc0e580c9086e139c25685130df21c3c37f867f051606ec16a429f865605840ba816785ba06c2044c285007a010c1478303212a059c37f86f90cfe1c3c21b821f11e6467c044428580860cac01e828f02ea21b2021c393008600f414289790192072c13b84b507950a1601e828f07b60a7c10489bb039609dc0a483bd0276277c888857905090f6e43c923b10dd09de00b84ed04ed0a7e14f91968797052409e427783960a3c00b81550c0e432c2b9827703d50e4e01e828f0ad509de09b87a084130c4c18f8a2c82cf10dc6704043909a23d44808aab11d900f601e81670012010c19d865d04ee0c4449384f51cc61cd439d8da70d52370434b8a91120a0c9c48d82091231059e01e892502ce09de01e88ee831f00944c5407387b60cea01ec3ff0012010c32e833b0622143c1e58277031e271c1c9843d07fe09dc1e5850f0086002419d83110cba063c4e3813715b6058425c8507112a29a46d7847b002e298c22d89450b7213dc0a08d69007a01ca0c7c9f312ea280427a818e887b068412c43ff84ee012402183ff004a299c27a804308660c44195818f151910ce0ba8a5c87ff05844cc8869131a139c4c5894502ea005c188832b133621046d78433026e26447528082879709dc0cd804300920ec6004833b0cba0cca0c7c18f04b10e9661d833518710e6e28782588717170c3224277871609dc84a8303008640ec882839b0a1e09641c9439b896a05248d181d50ae21b421c9c8691336398c145847b0b861ce44c8870f1ad239a44c9438b86060d6a13bc04304ed0d362778aca84ef09dc181833b06520c4400b9095220a280443e847b09da181c4fb90871ad21d1a13bc38b0606010c00b833b06220ca41c784ef02fa09dc1a687d122c2421a13bc277113d0e3e4cd8993011a181c2d190868717005c181804309520cec8828311065235a425c90c7071e36bc1b78137071642ba1c7c89f14fa1754543438b8716055c52942fb8c5e361c17d40a992fe02a4433438b82fa18946974381891646921b7c6072396398a1b5d10f05950c8e2f48c5485c7112c3838f0a85c310ac4c941d583aa001400484b109ee) (ReplayFast.packedGroup 6 0x1644d5805123fa16ec21c84ad10d610dc28c86f905161c3c2f884010ae6245c478405b80b226ac47886df09ce267408782de80b301441fb89ad0c4a013c1e091b9094e269438a909b1b963b12028c8f100b226b41fb89a710d626ac028875f12ed01664d3886b01ae171c02c89ab084a0ff43bf40598c4a0f0407e886a80a321ac4d381610dbe42544cf8051135612b4212831300b226b419582b50a32267437a8df91a6e074c0264059884a18a425e889a80a30f0432e81db1359013e026804f0dbe010445088530082013c32e88af0b72104c1e0837d09620bc455390c71151013e02d8051009e12c436f865d14260f04312837d01fa280c02c8a0c80b70fdc02885b908260584287805b1bf2096202dc3c1135a15e41c5405187820fdc2bc8435071624e2027c4b107ee013c1e0837d00a226b431280fd133a269c02cd0c7154d01461e084af096205f40ae8dad090a2b04863873c809f23c41fb8dad1271013600b86de809707146b2403d8bce23aa019c4fb23c100862d2828d1b15003e010829b0066008418180c90012003c149803d00960cac375804d004a202c40680da809b003c3c987911fb1012e01080c90012251c0108303004a0324004804a807b00cc01080c90012251c01083030192063a019c00f01e600840648293007a3bac03b91310066093405a8e910026053201ec021066a00f2025c793009d00f6007802101920c0c0048293031e10ca019c00f01e6032400e829300ee192c76f83350cb6409c45c8d5c806313ec92d4021801e0a4c01891bd064e0cac5158059004201440198041002e0c44025803d009a249c749891a809b003c1498031237a0cac02c8327145600840288033008200f4188804c8097016c02c4033938e2b6c0b084b91c1e2cd403b81ab0216077a010c00f052600c48de832b00b240dc1938041017e112409280df025235a427c89e3009600cc042803d0042003c1498031237a0cac02c9037064e010405f8449024a037c0948d6909f2278c0258033010a00f44794059801e00c48de832b0cbd014629481b90a6e1b4a025c82904bd010e6a684d105c500c603a800f00860104149833b062201a401880590096005c27784a9001e0a4c303892706de421c2b9859d120a11bc17b404b801e0a4c02081cb00da012c02890cb1d1205440f54075801e010c020801705260cec02c80310666003c25c87c30082079c3df85db206e0a4c644801f1996084412d90e122f501a6034800f05260cec0188332809b003c020804d002d01a6007829300860cec1888041002e0164018804d03961c14036804b00a2432c695914f06d501364779037071d010e32f803186b601d402c865d0086021c32e800f05260cec32b800f05260cec0e584f504ee42b4034895312c600c431384af0af214b40268844810f0d6c040c65d009101d632e8043001e0a4c88280248087010c480804302b2465c3798d6111ea3b5c476406988b6072c0078293096601ec0ff875b20c5010e02c800f052603cc8828049039642b4021406185be270202cc05900b71974287800f0082005c149833b0622096425489bd09da181c1b790870af2168c4c589b323da26d202cc05902b22034012879280b305640278947009e2b4431389bb09ea28840ae880b001e03cc57284af0af22de44228af31efa12d43e180491dd601dc0a0814701ba212a027c00f004a25e44d7879109ce05740c0831511e603cc4d9851105be1bcc3038d61002e01240d284b5009d015e06980d713010136300840280870554018403d839603240aa80310086432a010c50f0cba0962007c021001e015c01e81cb00b60184258845b0a0e0a3c0ea805906b201a42dc8d6901820cf489b804d1d1901a622d81cb05920fcc2b88133226e0cf2030c4b100120f2a02dc03d00ae072c007802100120a3c0aa8031219635a40f58089007a072c147839f21d2438420140578042015c02d405989ee12c40048059000a067a02bc0570042197400780090a0e143c01e828f09720ec419d8065138e2b6c0b08311026e01f4038913b226201840a085b910ee007a030c01704b205d202dc65d0639015e01e828f00421974004850f067635a4188805a8063432c2bf914f2039003e0108031001e00f40e5828f00ae018425884f703aa0cf42a885650ad2021c0ff4061807a072c147807520c601a40308e8d0616416a03ac1cb03d63ffc0534057807a072c14784b700ae07546b4805989ee0024283895f02f214c202bc03d0097072c004828f0096418c03a90cb00a314846e981510611012e0e5828f0cba010e0f58fff1d2215ec25b80090a0e0e5403a8151029e31a4239812d0941003e0188021001200f4147865d009601440e680430f9a116c258800f1e32447c0408def00ae399c102805912cd02060408e08801f12c422d85071f8e459c007812d1d523ef41024043807a0084018804b00a207340e7828f24d2002432e833b064e065c6b48043015206241768f791f8e43d412d40439ad2005c30888991e7a010c30385c318fd02a66b484b70012141c22d85b909ee3484419843f0bee34fc12d8f19018a00547e34051807a0a3c004833b0622197428790cb040e016c0048d6900ea43ec0c1404b807a0a3c010800906760c4432e850f0172012c028805b84b203fa028c0210cba143c6b484eb04b2)) (q (ReplayFast.packedGroup 6 0x3102015c0a9077e003c01280c501ae088461782210056030c604402b805a030c0e3802b1991035e60b85e9183103160628c9f0bd23272062c221198e17a4662402181920024010801d0cbd0086005800f061a083401b80c91ece02a41f483390106031401040c78192003c2998fc90016163405483e9001e14cc19c80c91ece01441868083018a031c01b820d004339c41eb80211b0d031e06483e70182005c06383d705ca0cd433b82d3186d031e5b18b67169903160078b4f0049030e2a5802d07063e7c2a140c189f63f2423c40b99f521b640d38d28816b003c3f680248153003c05485a5004902a600781050049029e007830c8113003c2da408380da1fea03ac1bd03720f3c7bb802480db01b419c800f004a06f40dc83750a6e14a400785b080db003c0128537037a06e429485b11f1d01862908fce80b700241968dc880b3002c0de8f46809b0de40708cfa80230044031802102dd006600782951dd601dc01080191d2243449134021801600340a64019840a48b40ff401380320584009908f131500660b0801914a2004a00cd095001e058418d802101920094009908f1a760a641a781be8027002c00c8017128a004c3219095135e1e4418b889d01fd0066009909509c60064026860700c101360058629062e4084026879b086e10ac211887313b2276c152848b1c1d00664d789b30c520c5c8104013802600644de80218006058484a91b1028a176c041401982c242540078019236205142ed81728027004c4de801982c2425419581668027002c0b0800f0192251400b80130656079c2a4859501b6059419d80e7053206b463581370dd1004e4a2801709c6278430382de8017002c00980190fd2199200cc7750017002c010800f004a14d429385b71ffa00643d3883d0b5202c40608bce8033004c1a08009195601b2005c00f002603ac1a0800b0a6a006429384fb00b2016c0614021895a003c010807500b21e7c2158fd70dea1e4c3c5875d001e009400984ab02923ebc775874280b3004c29a852700b101d600980eb0682002c29a80190a4e01d2010c00f002603ac1a0800b0a6a0064293802100eb3ff406184fb00b716c46474021801e004c29a85270042016627d8074804300e40078025001614d429385b70042078406487c50d061ee2010c00f00da0ce4054401380262a7471b80138042016400980891049004e00980eb0a6a0d0c29785cf0f31016600980090a72149c3068535014e0fac3db805b0b6201641258cdc814f008441a80128043149c1df85350b5e004c29c860d01d60d0404480210b4642048b28f3d0ea242240fe8cee8113149c29a85af0026002429c860d001e1f9c6884021905e46e441040138cca02e43d3800f004a1694010800f0a6a149c2d8800b003208640098089052a0ce405a40138a6a003c00c80210a4e16c410c80250a721834075800b068a0d0c8008013178a07840648d10802700841a2834301d6400429a800f0032149c2d8865f04320094005852f0026422c0648289043623ac0f681dd194e0eac13a865919d9008600785350a4e16c405c80250016006405380c309ce03ac1a083ef08721d0c010879c814f003c00c800b018e14d429385b1014e003c29a85270b62006400580c7004a0ce410c8c0e8173000405c80c18192203205cc00f004a000493985390a4e183429a85b1238d02d60ee806c8153003c1a88024814f0864044c00f004a002c293806904e203240f040878002096203ac5b1245501b629a80190432013a034c22504b6009202dc0eb06820d148f240598ea2014600782890049013e12e8fe9004901362568faa804b014436f8025009a096432e8a9a809b0094028803914061f140284025809e01340128936809b009402880390f8a241a012c04f00b2014436f82db004a100402d804d095213bc31381a10c0e2b3c422872d0ae61b842338347244a15e4559405b80a21b7c16d802502fe052477588ad128a05ac508405980a21b7c02780c900b6013403a909500da100402c8069065201fc0fa818480b3016436f40758dbe0094551406d80a21b7c0279095027201a45088dad158d01a625687c502b5016e02886df009e118c0008aa30dbe118c0008059a12a28446d68ac70ade1b7a027c051009e118c02c805b03ce12e402783c10952115c36f865d00d22a948dc84a7212a2af438a8a13218e05744f78ac080d312e402783c10c0e12a427a86251b5a15e41b786210f420c4438a8717026e372c6e08069138e18dc8638c8680d303ac8858eab1419016e02783c1094e016c02783c10952115c36f87150e2e372c69b8dfb0e4e207c49589070b7624c46fa909b02ae27bc499405b9e961b7a02cc04f0782181c2818e5e80a323c402c8977063e014202cc05106223834189899e80a31b7c02889ab0782013c2bc84af06de3cba028c40100b223c4256899d00a201dc36f8eeb052a26b43c7878d0bb642b409f804d09c6170c7b784130846049c06e89a680b323c436f80590652267c0bd899c80b3100436f805107562672028c059135612b44358051134a10b47ed86f31b96016c39989ac80b701644d5886b00a2269421684ad1fb61bcc6b0805b1bb625da02dc05913561b7c256886b00a226942168fdb133a03242d186f90e1e1bd46e084e5065610144cf819d0c4e1eb2028c05b1346) (ReplayFast.packedGroup 6 0x4e0088041052a004c00b8001123e15e41a6402d8852169c68c4019a1362d446c487a48027004414a800111dd00460048001067600640088013124d00660088041002e0064007802509de0004254860723361cb439486e10dce119c2538621068e25942b9807b0e610066004833b0022004e188800f00960092008c0011206002419d83110b86003c0128041002e13b431285a50c9a1cd46e086070c6d00060008077189a0a5438f800f004a00441e6833b00263d9400c85db005a42b432e8653006600f4094811f00d2111c6fe8e0900aa357201ec00b001e000414a8077189a009400883cd00260cec7b2871f0032176c856802d0cba194c01980171fb23bac05b812f07ae00f47b9800f004a181c65f40338b6a13f48f78068805b01dc1998adb0cbd004e5a99097023d004600780250022002481b85b523ad00460008295220a032403b871f0031000600080110082197a000c0130022003c019800100e6012400484b9206e1f0c2da80870bb6079c01640498002003c01280930fae27ec04387230392372c81d8e62806700440198623133100ce005801113361e2400b8013001e00943d59037221626442da835f132625d41928d12802700440099095006640dc020804f011a0b32019c3110022003c01280490066024c025c2c31cc500ce005800f0026116c25a87c300da1a746c3804b0b6a00cc27d804d1e6a2062025c69d00da12d43e1804a809b002c27d8849096a1f0c0078d87009607646618b5c80970cd403f40499332266c14487330b86139c312873920421c3c4c8820f03ca01e43b189928027002c008800f0096031c2da903700922274049804d00262662026c00f004a000413f8a668097003c186804d206e012a026c00b001e0c340248161063600c40dc81b503d2176c707807f0916018c068404b80820cdc033808e8023004419583290101004632e805900a602a432e833b001e16d4012862f18e6411c00885db005a058c75287c300c6032c026848b091a05bc2268a8f00ba3c3c1198e8505760bd2008c053015231cc19d800f0b6a06d400880c5000a01ac6d58edf006e012a029c0a10652014c317904701470ce40c2404b80963c3a050c053206e0cdc02cc0490582063c52e4053a06e003c029830d06760cac0244053a06e142c0078025220a18bc064833f000e020c00881af0016116c42484fb1076361c13884e100b20ed4029811e8127266c0008a8c80b3002c04d835700b101fe016807e811f0cec1888017011e19741c7408f9332004c882804880ff003c01285a505123362033c33b009f0c443d590370082197400b8607148a2a0c8dc8a7c805b002c0078025052a0314016804f022e05bc1c08137027e007c049808f058a0cdc32e903b056d013e005802d002e031414a800f00ce04dc09f801f009e0e0404787ab206e2b6c1af80a1132601fc44489910826110c23483ad1329028681b8295001e00942d28bcf016227e418f800f004a169419b8cf8811f0a540078025011e00042d28337039219ac67c408f802e26643748413084635f2027c00b00ce04dc14a800f004a01e40b6811d0222383c0279037076a02840538aa1014635ac1b182b304660ab4291821705d6023c4c884311331023e00089ff0bc60c7c67c404f823a01e400b8295001e0094740807f0002023c027865d0d060642047c11d00f2017c14a800f004a08cc9338c570352340a03fc9931322168c8174067802e0a5400780f502de47cc08e80b51ad6077482580a10aba019c03f808f01ba42bc681407f809e0b9c6064067802e0a544e383370cba40ec605404f94f610a4540402d8016031414a800f004a010403f8945096a05246fc8079023a045c0248067093a057c6c3860b003e40f41dc82c90466013c3768a8f09f600b2062c00b052a003c0da80d7022e05bc0628141003e025401840c5822e05bc0628137052a005c40a8a5c81bb023c17040d7801e009414a81b50fd9031e29491c2818b003c81b8041080d030600582fa814f047408b80a107e213ec81640a1822e1782029c357149d00f6007803d0049012e6b2804e8063003c7c78024805b002c24c849509c225b4050804e8043002c24c849500a6361c6aa801e800f003c0128021005a37842c880310556003c29980c91de6001c1574031814e003c0168de10b22163c2c6853307521f940108335067202a4064859d05fe13540188e57049e0fb4060841304da03140254031801e00c2025c0c900123df2016c02d00420cd419c800f0a6602a401280c9001216741868fc90cbe00740258e571de6156412780c1000e16c42c782af05fe13541f68413018a3df452340c5802e333430391a68097003c016802100630aac012402d848a003c2c885b10aae090c01083391bfa14cc05480c9006200b491e90cb2082047c07c8892806302a400785910b620cd4004865f00623c3c2468033019207146b7403185d2003c2c885b10aae39ec3de824300420ce429980a901923a1406283f5040200b402584fb08e200c42448def07a6402409280f910a100b606480c10059031600785910b62090c19c80a900660fd4016c0c9001200b2025c00f0192012a016c201035d008612380208057124c24b83d6804303247b380a907ce0f8419c800f018e39ec6f085b10a7e008405483bf005630f46088c3f0186)))) (q (q (q (ReplayFast.packedGroup 6 0x1400a809f01ce03c40428a5902420b440a0845b029d00ae31780e9037a045c08d810d152e314c20680d1091a127c24d8145074e01745478a59054e016200dc01701460ce4007801b02362ae200dc017052a028c19c800f003600c40ac8c291b2e315462985dd18b1006e0518339001e2ae400783390146005c14a810d02663e3c87680c702b2485c69880591b2e042c0988a5918a9005e015801b01460cdc0078f7102a60ecc00b8095152e08f40ab91fd0a4614ac0179125016e15b42bf8202805f043c05c8fa907be014a00bc02f0056006c0078f710766142419c8037152a0fa41f3803d0816485c24584910216194409d812f002d00f600d800f1ee20f9c19b8153023e028c19c8091224a04fc0af803d0312005e2328016806f003c05183391f1d00ae00d80a3066e0ce4007802f00aa3e3c0078339066e028c00d802f01fe015401b8f710a16056454a83e907ce30a4015865b09ae137c07e83bf18a6314460980c318a900ae7b8849f0c9e00ac0d8814c806f054c08f8f7102aa0bd406080371f1e05646148f0f091a428439b830a80ab003c7b88095152e08f46a2813f01a2148c01d848d0e6e005c184861308c900be32f801b01460ce4007850f0cba015c017811f23ae015425c84b123be0c2c12c4057801e015c7b88d690876426c2dc89ec80af43b40ac8d71213500be19c83370146006c32e802f001e3dc46b4815b0b36054c2e980b70b4a343c0ac818503da080a017c5d3001e02dc01784b900ca015426d9241001e351415180570199015687684f907c2147200dc0d70166003c00d859101ce02dc07584b900ca056419c8337014619740b78fb9218e30a40f684f90a0e015407d8b5f05ae2da202ac2cb050606da00dc0b301d612e406b800f02b2141c0b78fb9218e050c32e8339066e028c05b8c290c36006c03280c7030a07b4101807100320dec02a80ef0a1e2afc79d811309b2062c12c84a11eea0322089c0ef0b362a245458b9517d6089c5f840fb8b2205dc09340eb81ae003c059816f030a02dc051833901f6080c56180ea81f705640f6800d01d704e455c40b38166035c00780b701460cdc063814302b203ac752807d1dbe07b410180f90092440432f40eb81ae02cc07580a3067203c60078ab90b2204e405080e7000a155c238801702a21192059c00f01460ce40598ab8807b031c07380f121ee00f41f940b381d6035c19c800f0b2240e408983e309f60444073801702d231542328137002e02cc1c188150c0e236c5d680fb17cd05a606b80eb02260f7419c8c528227035c00780df06ca035c2c8800f01d20414229841301ce050c09c809f066e005419c80eb2072037c2ce80a3050e0be405e877b0b7617bc3858d37002e0abc8ca82d081d7022406bc00f01460ce43f640d18cb63c3c07540b981d2044c31f80d10171014e07481bd01ae026c92780531a52000c24e84090a2d02ce30e8c6c8147003c051833706720a1c8eb8c2b0cee05a405941899fa611e2029cd290c7e014a051c23b066e028a0b7c16f001d03361148bfa816b03a417780e901d6033405a418582b2453a0b7cd691f7100be017803702dd060e06f87ec80b718bc02d404180820dfa0c0c00106fd05de2fe817680d706f403540118cba004209ecaad001d029e7bb80a68107066404141078516041a031cc7300c50326064813c81632ecc058417b895e1afa0bcc57322dd05de179859882eb30e445b8ba080d7158c035415f865a057a0b9c8d3007221c20b6c0e907e105ae145885882830f74390402782820062003c00f0b4a001c01341698ab205920b3c21f2441059610f8d88818f087c06340259efe0092084c1090049003e007802482c706cc012415f843e10120adc21f0e89056610f8dfc82af087c70d4155843e40320a9c21f1561053610f818c828b087c23e4143843e14ca09fc21f1d2d04ee10f8a0e80c7018c012412b8256009209cc21f1add04d638280248267087c1d7412f843e39c2096c21f1e91049e10f8688823f087c11f411d843e164a089c21f07f5044610f8de0821f087c5a9410b843e497a082c21f19d503fe10f8bfe81fb087c73f40f9843e1f92079c21f1da103c610f8d2681d7087c92540e9843e3c9a073c21f1cf503861c6802481bf087c35940dda0be009206dc21f2095035e10f909681a3087c6a040cb8b560092062c249004902fe10980248177072c01240b7843e0a6205ac21f042902c612f8024815316b401240a784aa0092050c21f0b61024e10f830e811f0a44012408d81760092043c02503960db2040c6c9079101fe05f802480ef0e640b84073801e00945d986b31eed01b662b8c13045e30e2035c597003d002e0058a9e80cf002c132406380161f2202cc00b0bc90156005910a80a7002c735404f801632d2026c00b2171012e00580da8093002c74f404380162aa201ec00b028500ce0058988805b002c707401f801614f200cc00b003d004e32f80118032004400985d3052a010400b80090002003c01684490b06320c6938ffb0c0e3432016c00f004a1694004892c8033004c0048001001e00942258d690b6a00642d28d0512d610644b740198012004c6b4800f0b6a174c01285a50b86343a009c011052a01040098d690085004e2218011052a0104000800f004a160c00c85b5002625942bc802d1505) (ReplayFast.packedGroup 6 0x40dc58e89cd03ae040c06788ab15f9031e0078a31007a0dfc46540a5801e00f44658957014a0604518403d801e1984007803d1462255c052c00f012627346ce8afd02322c844e3814915a900f600789cd1c82003c4e684f5018e2c84069817d01261a4434a8da71b821b540ca8e250326029458e813722ce180431d8639098e1674361805d007a3cc2063c00f0126031c59184a9139a13bc23180f50c0e2b540908b1d027e2bf40098e41063e29ac3488695017634dc33d86a30e1e441c2338107026e0d1c02e814b861638ea09fcf5123ed048600786cb1399031e0078b99139901760078b1e80af003c332800f2342031c02e815f0b72003c063805702aa29d402e91730b06057c27b845b14da110c1338a6f027e29840bf81210295057e0078a6b02be29b202bc00f00ba29ac0638a6d00ae057e8dc8a7080af003c063815500ae056c00784f702aa017453580c714da168c040839d008d02062d18429001a28fc1a39025010101760078a57001e05540638a6d14ea017427b815b147e353402b8897056229846ce87d913e9056e007891c80bb003c48e800f02aa4144063815b14c237b4158813700ba366c133415b801e05540638a6d14ea36744fa82670fb2225a063cd69001e160c8b98a6b02b60a7422480c7083e29bc403826682b7003c8b9858314d6056c44b90371239056e007843505161754671843b14dd055e007866082ab003c4c74153801e198a0a8c00f065d001e003838480a3001c0284011800e00420a7c007157d05360038ac480eb001c03a4025800e0092084c0070211051e003815e8203001c0804063800e018a08ec007023901a60038068828b001c1a54143800e48620a0c00721c904fe003916c8163001c058413d800e31ca09dc007201504ce0039004814f001c0534131800e2eda097c007179904b60038b72824f001c5b84121800e2dba08fc007178d044e0038b6c821f001c5e4410b800e2fda07fc00719ed03f60038cd281f7001c62840f1800e33fa075c007195103a60038b6a81cf001c68040e3800e341a06fc00717a1035e0038c5881a3001c64940cd800e2d22064c0071695031e0038d02818b001c66b40c3800e3352060c007174102e60038bec816f001c60f40b3800e30e2057c007170102ae0038bf88147001c5c9409f800e32f204bc007185501ce0038bde80cf0dcc0334071800e314a032c09d09de1e8202ec057131d011e0038c56807730142d2800704160a2465780df19b1004e00391d7008e3dc4009862f0a160fa404b803a808f001c0238c0500e1011e0038047048630140ba4047800e301403240319b3a00c201dc12d180a017403940318cca00ec27c8031014500ee04f86650c5e142c057848709622b4c003800901561d4c5d0868d025e025c023872f00761194300919a815f002404f819b0cca02ac0518007218e03640778bde814716947b88fb91751027e003815f121902560038fea8127003c3324017816e005a044c00718a9021600391d680e7001c210406d800e1fb2000c001052d00ae01580c480a32f3422a8cd6801f0004028806d00e602141238c43012a003c120812d027a165c62284770bb22c542238c3e810b00040368073001e0176003805c80e701b4000800f000e475c04483e1187210446098c2b0f76001c629888b000e07cc191406d8002003c003806d00e32e8481a8c3880db001c007800100ca090c0ba406598ae30e41188ba080bb091c0364059812a3a0a003c00701c5009e01384b500c9009e0a3802680af290444b4055939e10644e8403d884e10d458f403989ee1d5401c803d1195014e33080371b3a216201bc8c10c4e21c40298009006e1d544748acf026e1c8c4e38d611dae2212029c8d302e648ec4424037918222cc43884f5194218046ec80370e5223348128d69119500e625b860709da05742828009112e146c01c403d89f246e44664039895201f433685730f4245bc09b83471c3d00de7c4872d0df600e401b8008807321c434288d2806f3e24394872d0d9a13c42d18627006e1d542dc8039029222ca01cc41322ce41743008347204a0f1446583ad087e233a01bc5a31d8646e409b88cb214a225a00ec4f708b626c401c8ad9003a353445984271ad22b5c01e8a171d9a00dc56f403d89e602b420d83c3026e1b144e9401d80722b6456a8369083e26c427a803d235a2b5c1d685a322ba19e42578db7068e007201ec8b315aa00e42ea8ad8807312c427b909f218e2b5c2d1915d073a19e463a401d877e417409b85b90962420c27b845b0cc243d42d189b10072007456c4039936200dc50b837f083622ca01bc9b1077e0c1c06a8ac8803b110c84f801d116645745ea403191aa21c405789ce805f01f4101401d8a160074491400990b2003c00488650c4a21342e1908d10c21c8a004c00910b219740188862801300bc144800900022162004c84f006e215c0d186ab0d4e1a84391885910ae082c2d29113046e08d443180a5038200240394037909e15bc42c403180722132017c00f10b100ae0fc8296803700046024017801e0a72009c09316ad004665b822319a900360a4877c8003000400980168003005c008829501460cdc19c800f00360004895823d02221fb2000cc55001e000408781828003142c14a8001001e18bc01587ed0272164481c8fb9001a)) (q (ReplayFast.packedGroup 6 0x20b40244017801e024c0ab809d004e007427b918b029201dc006400f801e009c0ab400f82ae00b4004828b0126013400781611b3a016c08c804b034602348478417087e039400b8bc0801f013430384a909ea00b40b4817f0332007c06383131cbe003c3e5872d0542056c3708086803f00b40498031003d0136016800901261e040258d6902bd012e6ce805b0232051a016c09300b600b48c68d4d09aa055c04e804d009636746cd8119100604fc40281a28097057c0bf80d50096031a026c807155e05a2016c027007a024c02d88070af212bc02687151e0a024c403805b007a009c0cb804d0e1201842bc84af0d72020c016841f1c46017c56d8054805b201c0b78169097200b2030c5790bd61ab4214817c809b065c3678dcb0e66062477a816a8097201c1968145028238043da804b0bf61274030806b00de3e4200fc62f065a05140a082a702120aa405f804d02b50056222803c8017002c8fe8005002a007a005c371087e12dc2858d3123fa195485f88e10b92172c005404582460022015c0d917c100a608780d1045a03f2011c43f0079006e258850709ee248a003c20700ad0006000800701f20212000c0b30036008c0598001048e035c023811b0bb201c2011c0d70166006c00080b3021a01ca003c0cd000202cc0b380068003033c0008023019a00ac00380c300523ee2015c0010046164408840298b2203341ee8447007a032406280ab02a5000606080010285008e0368001819a02cc0678001000e07e402b4001882602cc14381c10046167401482390d3e1c2c0008131022a028c14085ee805302cc0578001004600a401580cd0166001c02280cf022a025a022c559007a006c08a8447017216cc079926a805302bc01185590002033407b80090052011400380b5007a111c07980b7050209cc04f40b5819a02d2022c023005602ca014c243004702bc00080cd01ba02cc0238007016a008c07580f1003600f408a84410bae042c13e80e71b5203fa011c03d003603d408a844101be00a43588673008a008c05c404580521ac4339804481bf028c09781310bae09f406f8da9023d037606e80b2800302cc0f7800081bb07e400040cd819a0212044c579011103360668fb9019e46b404940cd819a155c06e8d6b06c60d7400283d907c60f5409c803d026605341c48105162a053a06ec0dd07b23ee206ecfb901ba0334080800881bb0f8c6a68092819f006c05940cd87ce3ee2059c289016503260968113070e0322062c0cd01d20e1c09340c388923ee205ac0af01120e1c07d40ab816a047204bc0ab070e042a039c07304f6025a02ac5a302bd014e06180c5070603f2003c3a3000e00f2024c26f02bd00e66b48092806f05cc20f8055084600f46b4813c805f347401e401986e200f2004c009006e05d406781570206014c0bb80131c821a4469b801901ba04ac300813702921d5427790568033024c0ab80cf0206004c05d805302ee0c7c0ae8e410d261a9415082d903c606ac15486e7191218bc0c28507007228fc31084a9095e1d5401e845b194200bc02483bb20f20afc00c41ab8ae615e4017803c835315cc2bc9099007900ee25b803c801f003c01d4031801e00c2009c00f002500ae007802a80ab003c02a4037801e00da01cc00f0071014e0078052803b003c00e41a7801e26c20d2c00f1465068e0078ac882cf003c0b341a1801e28e20cfc00f038506760078ad68337003c4fa4199801e24f20cbc00f1625065600782b88327003c4114191801e29e20c7c00f12c1036600780d8831b003c1fc418b801e18b20c4c00f16510616007874e8307003c3d9417f801e1dca0bec00f164905de007888482eb003c44b4173801e27420b7c00f15b105ae0078b2c82d3003c4ad4163801e28d20afc00f12b1055600789be828f003c57f413f801e203a09ec00f13a9048600789ce8207003c43840ed801e23da069c00f13ad033e00788b2817b003c4bd40ad801e285a052c00f12190266007833081230e8c01e408d801e2c02027c07d0079010e6b4803c803f0dc469884b709f2141c2e585c90caa194400580910132394c2a9915f08be010a005c00b009e117c1a9801e80b7003c3308d69004f003c02d802711ed020632c86530721009e007805b012600f43cb84b902c202044e890c701ca273c8dc8057132e009c4e34081801e17542e280531cda09a202dc05b007a020404e86270a062b3a040c05b0c4e024c01e8081095e15e400784f709ea211451f801c8103003c040803d12b212bc049808109ee12c402d84f50c4e00f42d1804723c2156c3008a488103003c04991ad00a612c401e85790602431c4ad405b801e029402d808d11822c144df894b001e12e401e80bd1602431c57f80ad2372027427b8081159102f600782ce811b016c049800f1b3a23dc00787871b3a00f40b58de70b7615e402984350be21c3437387130cfa17544ad85cb030e18bc046805f123a02f42538ad2817b003c6ce832d030e18bc25884f7017a154449e9253058e080a046c00f086a39cc7f8895d017a256202dc0cf01260cb409e8141100e03b40a387b5009602346a1841521f6016c0b18056819f003c052803d160a031c0078807160240dc2aa8afe818f003c4a540a5801e45da02ec00f234100f60078093007a232c063880700ba0294591832112ae) (ReplayFast.packedGroup 5 0x18a001c093005601bc21d80410b46011c2ab85af20620d8401f8035000a000c030803d153238741db406f805601b62ea806280570d1c01580270082018c1b485c50e0101ae020878100c5019e00c80bb00ad00de01580928017002c01b406580162a12031c00b02e5018600580ec80bf002c0694055801602f2026c5570141012e011842f00e1004604a8243002100ee1d98e5301520fb401a801a802700ec0094049801e015a00bc3e5002d010600581208033002c0d340178082024a009c0190026005a020c03b002a1472004c02b001100f601a803f02e1002601680088073002c0aa400982520022018c1250011004e0098008801f003c004402d80fe0022015c4490011009e22180088043045c004401f811e002200ec4f11d71006e1be8362802f0e8401e4013888200f2007c07b0079003601e844b0011002e007800b033e003404e8093001e002c0c09037015a06948dc803d00f2000409a819a8017003404e800f0126002400580a5063e39046b1869302be1b9c6b484a70079002e006800f0126004c01e809d095213bc00580571c821a443498d370dce181c883825308cd002e04e80ad0016068402b807d0002204c070400b8012027425484ef031a002c0d2818f032210bc3c081631d721c5c31081a900ad002e0c1844500160634004816301de03642e284270ba1004e0498009001a027400785790baa015c00d830503160c7c00b8013015a058c8dc80bb034a06340158065068e04dc0a5401b80121754006809d001e024c04c91b90036390473986928037058c0d284f9076610ec040400d803600f42578579001a024c00780a51c821a4c37386210c02459c09b84f50d1d003604984f7003e003400e401f803e006c01e8093001e0084004804122a206942aa81628043006c00f8347007a003c04981950af2009c91986930d921ca475b8e410349007e00d8093001e007c81b8347001200f401091670c0200ae21a828b0af21754812817b0d261c341b387030b761e6472081628043052400e401f8036024c27b9083001a00f478d8088803700e400d918d0125006e02b8157001e007c0a8862f0622024c25884f70012004c00d8d631c82064c34a867b0d461c3c0af907900fa06748f880bb029234f40838021081e05f2013c4f7147e007200fc09302ae13dc007801f03160c7c3178d4d003706440d284b109ee00240c7801b0f0210bc0b1843f17a647848188a1f0b5d007e04984f7001e427c6a680ef0055005e190831f0341003e01680090126003c0ab8027096e027422d84f7002e05fc0cc8355241e007c063818700620cb4317808b00c6042430c8066803f))) (q (q (ReplayFast.packedGroup 4 0x15e41b48db7068e420c30086210e2a1c5c3728dc1098a18da004c00d00e10006000806a800f00040034005808200060008017086a00140384007860e00e2002c093002a000421d806c800300dc00480070002005c002806300ae107c00f81591852038a004c00100ae021400f40078126000427c800f07660fb436185572136059400f80568003055c000805b012500060078017001200040088045003601d401180a9019600cc7878067000e158c807401b80ce0092008c00f000200ac0078001012600c427c8017001e026c2dc803b1a2900060078017000200841f780b100223a742af84fb0035008601080a701b615e402840218b22090c088804d0051002632c8653002e15e4285800f012613e40088009076639941f6849106ee155c010900f014e0144033401180d205b40114009802e003c0048011083e018a004c00f001200ae03380a6801302a404984f90ca6142c007802b00b2002468a80308057005c00783d50042116c00d8035209e0112010c2ef0439005e0218092801f00b400780490001003e01685a5001e011c2a68159201d003e016800f00420002007c02d05121694007801707ce15e46744017805a0a24029800f80ae003c00b80908053025401483830275008e03380b08007000c049800d0046005403540058b8a) (ReplayFast.packedGroup 2 0x3600291b9001a2b4a007c093001e004401385b880230014049800f09ee015427885a302ba10bc00984af0af2018400886210e2a1c5c38e8d611b82007438786370be6132c884401380960012008c60108ea0062007c005012613c456980652372012c0248013005e0d1c0bc400d800a0eb427885a3095e)) (q (ReplayFast.packedGroup 1 0x2b4c22d84b109ee001c005851d0006454a005c00509e2210c6ec4009812600040308057009e2b6a000c05502ba1414049800f0016018c00680010011) (ReplayFast.packedGroup 0 0xa017402f80930002002425785792372))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26808 : (runProg 6 (evenMask 217) (s26808,get4 s26808 0) p26808).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h27 h28 h30 h56 h60 h62 h64 h78 h80 h87 h91 h120 h124 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u92 := (R u28 Z1413 28)
  have u26 := (R u60 (R u28 (R u27 Z1417 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1420 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1422 27) 28) 60)
  have u12 := (R u60 (R u28 (R u27 Z1423 27) 28) 60)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s26808 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4444 u26 26),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1037 u92 92),(R Z5207 u20 20),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2032,Z7160,Z2032,Z2032⟩,Z2946⟩,⟨⟨Z189,(R Z4771 u26 26),Z189,Z189⟩,⟨(R u23 Z1167 23),(R Z5392 u20 20),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨(R u43 Z2218 43),Z7411,(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3412⟩,⟨⟨Z366,(R (R Z4916 u12 12) u78 78),Z366,Z366⟩,⟨Z1546,(R Z5710 u32 32),Z1546,Z1546⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7779 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3765⟩,⟨⟨(R u45 Z634 45),(R Z5066 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1840,(R (R (R Z6770 u16 16) u30 30) u80 80),Z1840,Z1840⟩,(R (R Z2676 u120 120) u124 124),(R Z4104 u12 12)⟩⟩,⟨⟨⟨Z35,(R Z4556 u32 32),Z35,Z35⟩,⟨Z1096,(R Z5242 u26 26),Z1096,Z1096⟩,⟨Z2056,(R (R Z7312 u16 16) u80 80),Z2056,Z2056⟩,(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,⟨⟨(R u65 Z239 65),(R Z4800 u26 26),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,Z5456,Z1254,Z1254⟩,⟨(R u107 Z2241 107),Z7484,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3531⟩,⟨⟨(R Z401 u80 80),(R (R Z4944 u12 12) u20 20),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u27 (R u23 Z1590 23) 27),(R Z5755 u32 32),(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,(R u113 Z2506 113),Z3866⟩,⟨⟨(R Z748 u16 16),(R (R Z5092 u32 32) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1885,(R (R (R Z6923 u16 16) u30 30) u80 80),Z1885,Z1885⟩,(R u62 (R u56 Z2745 56) 62),(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4652,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1127,Z5286,Z1127,Z1127⟩,⟨Z2082,(R (R Z7338 u16 16) u80 80),Z2082,Z2082⟩,(R (R u62 (R Z3184 u30 30) 62) u64 64)⟩,⟨⟨Z292,(R Z4849 u32 32),Z292,Z292⟩,⟨Z1350,Z5493,Z1350,Z1350⟩,⟨(R u45 Z2301 45),Z7608,(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3658⟩,⟨⟨Z489,(R (R Z4983 u12 12) u26 26),Z489,Z489⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5823,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2525 49),(R Z3976 u12 12)⟩,⟨⟨Z883,(R Z5139 u78 78),Z883,Z883⟩,⟨Z1949,Z6976,Z1949,Z1949⟩,(R u56 Z2795 56),Z4252⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4745 u12 12),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u23 Z1149 23),(R (R Z5363 u20 20) u32 32),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7372 u16 16) u80 80),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u128 (R (R (R Z3312 u120 120) u124 124) u126 126) 128)⟩,⟨⟨Z333,Z4877,Z333,Z333⟩,⟨(R Z1490 u30 30),(R Z5617 u26 26),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2328 109),Z7665,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3713⟩,⟨⟨(R u107 Z545 107),(R Z5023 u12 12),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1780,(R Z6458 u30 30),Z1780,Z1780⟩,(R u49 Z2578 49),(R (R Z4058 u12 12) u20 20)⟩,⟨⟨Z934,(R Z5164 u78 78),Z934,Z934⟩,⟨Z1985,(R (R Z7060 u16 16) u80 80),Z1985,Z1985⟩,(R u56 Z2850 56),Z4328⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4448 u26 26),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1042,Z5213,Z1042,Z1042⟩,⟨Z2043,Z7222,Z2043,Z2043⟩,Z2982⟩,⟨⟨Z193,Z4776,Z193,Z193⟩,⟨(R u56 (R u23 Z1205 23) 56),(R Z5403 u20 20),(R u56 (R u23 Z1205 23) 56),(R u56 (R u23 Z1205 23) 56)⟩,⟨(R u107 Z2227 107),Z7421,(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3455⟩,⟨⟨(R Z379 u16 16),(R (R Z4924 u12 12) u26 26),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1568 u78 78) u126 126),Z5719,(R (R Z1568 u78 78) u126 126),(R (R Z1568 u78 78) u126 126)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7787 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3826⟩,⟨⟨(R u109 Z663 109),(R (R Z5073 u20 20) u78 78),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1856,(R Z6809 u30 30),Z1856,Z1856⟩,(R u49 Z2700 49),(R (R Z4126 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4565 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1102,Z5260,Z1102,Z1102⟩,⟨(R u56 Z2061 56),(R (R Z7320 u16 16) u80 80),(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u45 Z3121 45)⟩,⟨⟨Z258,Z4806,Z258,Z258⟩,⟨Z1287,(R Z5465 u32 32),Z1287,Z1287⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z7532 u30 30),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,Z3591⟩,⟨⟨(R Z405 u80 80),(R (R Z4953 u12 12) u26 26),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1602,(R Z5767 u32 32),Z1602,Z1602⟩,(R u113 Z2510 113),Z3876⟩,⟨⟨Z764,(R Z5096 u78 78),Z764,Z764⟩,⟨Z1889,(R (R Z6928 u16 16) u80 80),Z1889,Z1889⟩,(R u62 Z2754 62),(R Z4188 u78 78)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4676,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1134,(R Z5316 u20 20),Z1134,Z1134⟩,⟨Z2090,(R (R (R Z7344 u16 16) u30 30) u80 80),Z2090,Z2090⟩,(R Z3235 u64 64)⟩,⟨⟨(R Z297 u78 78),Z4854,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1354 u92 92),(R (R Z5598 u26 26) u32 32),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2310 45),Z7625,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3674⟩,⟨⟨Z501,(R (R Z4990 u12 12) u26 26),Z501,Z501⟩,⟨Z1742,(R Z5994 u30 30),Z1742,Z1742⟩,(R u49 Z2530 49),(R Z4000 u26 26)⟩,⟨⟨(R Z908 u26 26),(R Z5143 u78 78),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1966,(R Z7002 u30 30),Z1966,Z1966⟩,Z2827,(R Z4270 u20 20)⟩⟩,⟨⟨⟨Z177,(R (R Z4752 u20 20) u78 78),Z177,Z177⟩,⟨(R u23 Z1154 23),(R Z5372 u20 20),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2177,(R (R Z7377 u16 16) u80 80),Z2177,Z2177⟩,Z3322⟩,⟨⟨(R Z347 u87 87),Z4889,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1501,(R Z5625 u26 26),Z1501,Z1501⟩,⟨(R u45 Z2333 45),Z7678,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3719⟩,⟨⟨(R Z559 u91 91),(R Z5030 u12 12),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u43 Z1789 43),(R Z6570 u30 30),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u113 Z2605 113),(R Z4064 u12 12)⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R Z5177 u78 78),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1989,(R Z7073 u30 30),Z1989,Z1989⟩,(R u56 Z2859 56),Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4516 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,Z5217,Z1076,Z1076⟩,⟨Z2048,(R (R Z7295 u16 16) u80 80),Z2048,Z2048⟩,(R (R Z2995 u124 124) u126 126)⟩,⟨⟨(R u65 Z221 65),(R Z4784 u20 20),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1239,(R (R Z5433 u26 26) u32 32),Z1239,Z1239⟩,⟨(R u107 Z2232 107),Z7432,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3462⟩,⟨⟨Z385,(R Z4930 u12 12),Z385,Z385⟩,⟨Z1572,Z5727,Z1572,Z1572⟩,⟨(R Z2456 u64 64),(R Z7792 u30 30),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3830⟩,⟨⟨(R Z693 u16 16),(R (R Z5079 u20 20) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1867,(R (R Z6885 u16 16) u80 80),Z1867,Z1867⟩,(R u113 Z2714 113),(R (R Z4138 u26 26) u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4572 u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1111,(R Z5268 u32 32),Z1111,Z1111⟩,⟨(R u56 Z2066 56),(R (R Z7328 u16 16) u80 80),(R u56 Z2066 56),(R u56 Z2066 56)⟩,(R u109 Z3150 109)⟩,⟨⟨Z267,(R Z4827 u26 26),Z267,Z267⟩,⟨Z1305,Z5475,Z1305,Z1305⟩,⟨(R u107 Z2269 107),Z7570,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3613⟩,⟨⟨(R u65 Z440 65),(R Z4958 u12 12),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5790,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,(R u113 Z2514 113),Z3880⟩,⟨⟨(R Z775 u80 80),(R (R (R Z5117 u26 26) u32 32) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1913,Z6934,Z1913,Z1913⟩,(R (R Z2782 u120 120) u126 126),Z4210⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4735 u12 12) u20 20),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1140,(R Z5322 u20 20),Z1140,Z1140⟩,⟨(R Z2099 u120 120),(R (R (R Z7363 u16 16) u30 30) u80 80),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u128 Z3239 128)⟩,⟨⟨(R u23 Z306 23),(R Z4862 u32 32),(R u23 Z306 23),(R u23 Z306 23)⟩,⟨(R Z1359 u92 92),(R Z5603 u26 26),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2315 109),(R Z7652 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3682⟩,⟨⟨(R Z508 u78 78),(R Z5006 u12 12),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1768,(R (R Z6244 u16 16) u80 80),Z1768,Z1768⟩,(R u113 Z2551 113),(R Z4012 u32 32)⟩,⟨⟨Z923,(R (R Z5150 u32 32) u78 78),Z923,Z923⟩,⟨Z1970,(R Z7006 u30 30),Z1970,Z1970⟩,(R (R Z2836 u87 87) u120 120),(R Z4290 u20 20)⟩⟩,⟨⟨⟨Z181,(R (R Z4758 u32 32) u78 78),Z181,Z181⟩,⟨(R u23 Z1159 23),(R (R Z5376 u20 20) u32 32),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2202,(R (R Z7384 u16 16) u80 80),Z2202,Z2202⟩,Z3337⟩,⟨⟨(R Z351 u87 87),(R (R Z4906 u12 12) u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1509,(R Z5632 u26 26),Z1509,Z1509⟩,⟨(R u62 (R u45 Z2337 45) 62),Z7685,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3756⟩,⟨⟨(R Z613 u80 80),(R Z5042 u12 12),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u107 Z1815 107),(R Z6582 u30 30),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2617 113),(R Z4080 u12 12)⟩,⟨⟨Z1018,(R (R Z5195 u20 20) u26 26),Z1018,Z1018⟩,⟨Z1993,Z7104,Z1993,Z1993⟩,(R (R u56 Z2865 56) u64 64),Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4532,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1091 u87 87),(R Z5238 u26 26),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u56 Z2052 56),(R (R Z7302 u16 16) u80 80),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u65 Z231 65),(R Z4791 u20 20),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1250 u87 87) u120 120),(R Z5437 u26 26),(R (R Z1250 u87 87) u120 120),(R (R Z1250 u87 87) u120 120)⟩,⟨(R u107 Z2237 107),(R Z7457 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3467⟩,⟨⟨Z392,(R (R (R Z4939 u12 12) u20 20) u26 26),Z392,Z392⟩,⟨(R u23 Z1586 23),Z5738,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7833,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3860⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R Z5083 u20 20) u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1876,(R (R Z6917 u16 16) u80 80),Z1876,Z1876⟩,(R u113 Z2725 113),(R (R Z4152 u32 32) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4626,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1121 u30 30),(R Z5276 u32 32),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z2076,(R (R (R Z7334 u16 16) u30 30) u80 80),Z2076,Z2076⟩,(R (R u62 (R Z3180 u30 30) 62) u64 64)⟩,⟨⟨Z283,(R Z4831 u26 26),Z283,Z283⟩,⟨Z1340,Z5482,Z1340,Z1340⟩,⟨(R u107 Z2275 107),(R Z7600 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3652⟩,⟨⟨Z466,(R Z4965 u12 12),Z466,Z466⟩,⟨(R u128 Z1666 128),Z5802,(R u128 Z1666 128),(R u128 Z1666 128)⟩,(R u113 Z2518 113),Z3884⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5121 u26 26) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u109 Z1931 109),Z6959,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R (R Z2786 u120 120) u126 126),Z4224⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4741 u12 12) u32 32),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1144,(R (R Z5343 u20 20) u26 26),Z1144,Z1144⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R (R Z7367 u16 16) u30 30) u80 80),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u128 Z3246 128)⟩,⟨⟨(R u23 Z320 23),Z4870,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R (R u27 Z1386 27) u59 59),(R (R Z5610 u26 26) u32 32),(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u109 Z2324 109),(R Z7656 u30 30),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3688⟩,⟨⟨(R u43 Z525 43),(R (R Z5013 u12 12) u32 32),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1774,(R (R Z6262 u16 16) u80 80),Z1774,Z1774⟩,(R u113 Z2555 113),Z4032⟩,⟨⟨Z930,(R Z5157 u78 78),Z930,Z930⟩,⟨Z1981,(R (R Z7054 u16 16) u80 80),Z1981,Z1981⟩,(R u56 Z2843 56),(R Z4295 u20 20)⟩⟩,⟨⟨⟨Z185,(R Z4763 u78 78),Z185,Z185⟩,⟨(R u23 Z1163 23),(R Z5384 u20 20),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2206,(R (R Z7390 u16 16) u80 80),Z2206,Z2206⟩,Z3394⟩,⟨⟨Z356,(R (R Z4912 u12 12) u78 78),Z356,Z356⟩,⟨Z1515,(R Z5642 u26 26),Z1515,Z1515⟩,⟨(R u109 Z2357 109),(R Z7772 u30 30),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3761⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z5060 u26 26) u78 78),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u107 Z1828 107),(R (R Z6715 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u60 (R u56 Z2645 56) 60),(R Z4088 u12 12)⟩,⟨⟨Z1028,(R Z5200 u20 20),Z1028,Z1028⟩,⟨Z2017,(R Z7140 u30 30),Z2017,Z2017⟩,(R u113 Z2928 113),(R (R Z4429 u26 26) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z4445 u26 26),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1039 u92 92),(R Z5209 u26 26),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2035,Z7161,Z2035,Z2035⟩,(R u62 (R u60 Z2947 60) 62)⟩,⟨⟨Z190,Z4773,Z190,Z190⟩,⟨(R u23 Z1168 23),(R Z5396 u20 20),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R u43 Z2223 43),(R Z7414 u30 30),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3451⟩,⟨⟨Z376,(R (R Z4920 u12 12) u78 78),Z376,Z376⟩,⟨Z1547,(R Z5711 u32 32),Z1547,Z1547⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7782 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3769⟩,⟨⟨(R u109 Z657 109),(R Z5067 u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1849,(R (R Z6771 u16 16) u80 80),Z1849,Z1849⟩,(R (R Z2679 u120 120) u124 124),(R Z4118 u12 12)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4558 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1098,(R Z5246 u26 26),Z1098,Z1098⟩,⟨(R u56 Z2057 56),(R (R Z7314 u16 16) u80 80),(R u56 Z2057 56),(R u56 Z2057 56)⟩,Z3105⟩,⟨⟨Z244,Z4802,Z244,Z244⟩,⟨(R u27 Z1266 27),Z5459,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2242,(R Z7492 u30 30),Z2242,Z2242⟩,Z3540⟩,⟨⟨Z402,(R (R Z4946 u12 12) u20 20),Z402,Z402⟩,⟨(R u27 Z1591 27),(R Z5760 u32 32),(R u27 Z1591 27),(R u27 Z1591 27)⟩,(R u113 Z2507 113),Z3873⟩,⟨⟨(R Z749 u16 16),(R Z5093 u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1886,(R (R Z6924 u16 16) u80 80),Z1886,Z1886⟩,(R u62 (R u56 Z2748 56) 62),(R Z4166 u78 78)⟩⟩,⟨⟨⟨Z87,Z4656,Z87,Z87⟩,⟨Z1128,Z5292,Z1128,Z1128⟩,⟨Z2084,(R (R Z7339 u16 16) u80 80),Z2084,Z2084⟩,Z3211⟩,⟨⟨(R Z294 u78 78),Z4850,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1351,Z5494,Z1351,Z1351⟩,⟨(R u45 Z2306 45),Z7610,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3665⟩,⟨⟨Z495,(R (R Z4984 u12 12) u26 26),Z495,Z495⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5827,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2526 49),(R Z3980 u78 78)⟩,⟨⟨(R (R Z905 u20 20) u26 26),(R Z5140 u78 78),(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,⟨Z1962,Z6978,Z1962,Z1962⟩,(R u56 (R u23 Z2796 23) 56),(R Z4254 u20 20)⟩⟩,⟨⟨⟨Z172,(R Z4746 u12 12),Z172,Z172⟩,⟨(R u23 Z1150 23),(R Z5364 u20 20),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2155,(R (R Z7373 u16 16) u80 80),Z2155,Z2155⟩,(R u128 (R (R Z3315 u120 120) u124 124) 128)⟩,⟨⟨Z335,Z4882,Z335,Z335⟩,⟨(R Z1491 u30 30),(R Z5619 u26 26),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2330 45),Z7673,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3715⟩,⟨⟨(R u107 Z547 107),(R Z5024 u12 12),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1781,Z6466,Z1781,Z1781⟩,(R u113 Z2602 113),(R (R Z4060 u12 12) u20 20)⟩,⟨⟨Z936,(R Z5166 u78 78),Z936,Z936⟩,⟨Z1986,(R (R Z7062 u16 16) u80 80),Z1986,Z1986⟩,(R u56 Z2852 56),Z4334⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4450 u26 26),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u23 Z1044 23),Z5214,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z2044,(R Z7257 u30 30),Z2044,Z2044⟩,Z2992⟩,⟨⟨(R u1 Z200 1),Z4778,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u56 (R u23 Z1211 23) 56),(R Z5407 u20 20),(R u56 (R u23 Z1211 23) 56),(R u56 (R u23 Z1211 23) 56)⟩,⟨(R u107 Z2228 107),(R Z7425 u30 30),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3456⟩,⟨⟨Z380,(R Z4926 u12 12),Z380,Z380⟩,⟨(R (R Z1569 u78 78) u126 126),Z5720,(R (R Z1569 u78 78) u126 126),(R (R Z1569 u78 78) u126 126)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7788 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3827⟩,⟨⟨(R u109 Z664 109),(R (R (R Z5075 u20 20) u26 26) u78 78),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1858,(R Z6849 u30 30),Z1858,Z1858⟩,(R u113 Z2708 113),(R (R Z4128 u20 20) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4566 u32 32),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1105,Z5262,Z1105,Z1105⟩,⟨(R u56 Z2063 56),(R (R (R Z7323 u16 16) u30 30) u80 80),(R u56 Z2063 56),(R u56 Z2063 56)⟩,(R u109 Z3143 109)⟩,⟨⟨Z261,Z4807,Z261,Z261⟩,⟨(R Z1301 u91 91),(R Z5466 u32 32),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2247 43),Z7543,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3594⟩,⟨⟨(R u1 Z414 1),(R Z4955 u12 12),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1608,(R Z5768 u32 32),Z1608,Z1608⟩,(R u113 Z2511 113),Z3877⟩,⟨⟨(R Z772 u80 80),(R Z5097 u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1890,(R (R Z6929 u16 16) u80 80),Z1890,Z1890⟩,Z2770,(R Z4190 u20 20)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4692,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1137,(R (R Z5317 u20 20) u32 32),Z1137,Z1137⟩,⟨Z2093,(R (R Z7345 u16 16) u80 80),Z2093,Z2093⟩,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z298 u78 78),(R Z4859 u32 32),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1355 u92 92),(R Z5599 u26 26),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u45 Z2311 45),Z7628,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3675⟩,⟨⟨Z505,(R (R Z5002 u12 12) u32 32),Z505,Z505⟩,⟨Z1754,(R Z5996 u30 30),Z1754,Z1754⟩,(R u49 Z2532 49),Z4006⟩,⟨⟨Z920,(R Z5147 u78 78),Z920,Z920⟩,⟨Z1967,(R Z7003 u30 30),Z1967,Z1967⟩,Z2830,(R Z4272 u20 20)⟩⟩,⟨⟨⟨Z178,(R Z4753 u78 78),Z178,Z178⟩,⟨(R u23 Z1155 23),(R (R Z5373 u20 20) u32 32),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2178,(R (R Z7379 u16 16) u80 80),Z2178,Z2178⟩,Z3325⟩,⟨⟨Z348,Z4893,Z348,Z348⟩,⟨Z1503,(R Z5626 u26 26),Z1503,Z1503⟩,⟨(R u45 Z2334 45),Z7680,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3733⟩,⟨⟨Z593,(R Z5035 u12 12),Z593,Z593⟩,⟨(R u43 Z1792 43),(R Z6574 u30 30),(R u43 Z1792 43),(R u43 Z1792 43)⟩,(R u113 Z2613 113),(R (R Z4070 u12 12) u26 26)⟩,⟨⟨(R Z985 u87 87),(R Z5178 u78 78),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1990,Z7079,Z1990,Z1990⟩,(R (R u56 Z2861 56) u64 64),Z4346⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4520,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,Z5221,Z1077,Z1077⟩,⟨Z2049,(R (R (R Z7298 u16 16) u30 30) u80 80),Z2049,Z2049⟩,(R Z2996 u124 124)⟩,⟨⟨(R u65 Z225 65),(R (R Z4786 u20 20) u26 26),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1241,(R Z5434 u26 26),Z1241,Z1241⟩,⟨(R u107 Z2233 107),(R Z7454 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3463⟩,⟨⟨Z386,(R Z4931 u12 12),Z386,Z386⟩,⟨(R u27 (R u23 Z1583 23) 27),Z5731,(R u27 (R u23 Z1583 23) 27),(R u27 (R u23 Z1583 23) 27)⟩,⟨(R Z2457 u16 16),Z7799,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3831⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z5080 u20 20) u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1870,(R Z6892 u30 30),Z1870,Z1870⟩,(R u113 Z2718 113),(R (R Z4140 u26 26) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4596,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1114,(R Z5269 u32 32),Z1114,Z1114⟩,⟨Z2067,(R (R Z7329 u16 16) u80 80),Z2067,Z2067⟩,(R u109 Z3151 109)⟩,⟨⟨Z270,(R (R Z4828 u26 26) u32 32),Z270,Z270⟩,⟨(R Z1306 u91 91),Z5476,(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u107 Z2270 107),Z7574,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3620⟩,⟨⟨(R u65 Z446 65),(R Z4959 u12 12),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1624 u87 87) u91 91),Z5791,(R (R Z1624 u87 87) u91 91),(R (R Z1624 u87 87) u91 91)⟩,(R u113 Z2515 113),Z3881⟩,⟨⟨Z776,(R (R Z5118 u26 26) u78 78),Z776,Z776⟩,⟨(R u109 Z1918 109),(R Z6937 u30 30),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2783 u120 120),(R Z4214 u32 32)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4736 u12 12),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1141,(R Z5326 u20 20),Z1141,Z1141⟩,⟨(R Z2100 u120 120),(R (R (R Z7364 u16 16) u30 30) u80 80),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u128 Z3241 128)⟩,⟨⟨(R u23 Z308 23),(R Z4863 u32 32),(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u28 (R u27 Z1361 27) 28),(R Z5607 u26 26),(R u28 (R u27 Z1361 27) 28),(R u28 (R u27 Z1361 27) 28)⟩,⟨(R u109 Z2316 109),(R Z7653 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3683⟩,⟨⟨(R Z510 u78 78),(R Z5007 u12 12),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1769,(R (R Z6248 u16 16) u80 80),Z1769,Z1769⟩,(R u113 Z2552 113),Z4016⟩,⟨⟨Z924,(R (R Z5151 u32 32) u78 78),Z924,Z924⟩,⟨Z1972,Z7023,Z1972,Z1972⟩,(R (R Z2837 u87 87) u120 120),(R Z4292 u20 20)⟩⟩,⟨⟨⟨Z182,(R Z4759 u78 78),Z182,Z182⟩,⟨(R u23 Z1160 23),(R (R Z5377 u20 20) u32 32),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2203,(R (R Z7386 u16 16) u80 80),Z2203,Z2203⟩,Z3359⟩,⟨⟨(R Z352 u87 87),(R (R (R Z4908 u12 12) u26 26) u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1510,(R Z5633 u26 26),Z1510,Z1510⟩,⟨(R u45 Z2338 45),Z7709,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3758⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R Z5046 u12 12),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u107 Z1818 107),(R Z6584 u30 30),(R u107 Z1818 107),(R u107 Z1818 107)⟩,Z2628,(R (R Z4082 u12 12) u32 32)⟩,⟨⟨Z1019,(R Z5197 u20 20),Z1019,Z1019⟩,⟨Z1994,(R Z7109 u30 30),Z1994,Z1994⟩,(R (R u56 Z2866 56) u64 64),(R Z4425 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4534,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1093,(R Z5239 u26 26),Z1093,Z1093⟩,⟨Z2053,(R (R Z7303 u16 16) u80 80),Z2053,Z2053⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u65 Z232 65),(R Z4793 u20 20),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1251 u87 87) u120 120),(R Z5438 u26 26),(R (R Z1251 u87 87) u120 120),(R (R Z1251 u87 87) u120 120)⟩,⟨(R u107 Z2238 107),Z7464,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3495⟩,⟨⟨Z395,(R (R Z4941 u12 12) u20 20),Z395,Z395⟩,⟨(R u23 Z1587 23),Z5742,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨(R u128 Z2475 128),Z7835,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3861⟩,⟨⟨Z724,(R (R Z5087 u20 20) u78 78),Z724,Z724⟩,⟨Z1879,(R (R Z6918 u16 16) u80 80),Z1879,Z1879⟩,(R u113 Z2726 113),(R Z4154 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4628,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1122,Z5278,Z1122,Z1122⟩,⟨Z2077,(R (R Z7335 u16 16) u80 80),Z2077,Z2077⟩,(R (R u62 (R Z3181 u30 30) 62) u64 64)⟩,⟨⟨Z285,(R Z4832 u26 26),Z285,Z285⟩,⟨Z1341,Z5483,Z1341,Z1341⟩,⟨(R u107 Z2277 107),(R Z7601 u30 30),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3653⟩,⟨⟨Z477,(R (R Z4980 u12 12) u26 26),Z477,Z477⟩,⟨(R (R Z1672 u80 80) u92 92),Z5806,(R (R Z1672 u80 80) u92 92),(R (R Z1672 u80 80) u92 92)⟩,(R u113 Z2519 113),Z3885⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5122 u26 26) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u109 Z1936 109),(R Z6962 u30 30),(R u109 Z1936 109),(R u109 Z1936 109)⟩,Z2787,Z4228⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4742 u12 12),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1145,(R (R Z5345 u20 20) u26 26),Z1145,Z1145⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7368 u16 16) u30 30) u80 80),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3263⟩,⟨⟨Z328,Z4871,Z328,Z328⟩,⟨Z1466,(R (R Z5611 u26 26) u32 32),Z1466,Z1466⟩,⟨(R u109 Z2325 109),(R Z7657 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3708⟩,⟨⟨(R u43 Z530 43),(R (R Z5014 u12 12) u32 32),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1775,(R (R Z6265 u16 16) u80 80),Z1775,Z1775⟩,(R u113 Z2556 113),Z4048⟩,⟨⟨Z931,(R Z5158 u78 78),Z931,Z931⟩,⟨Z1982,(R (R Z7055 u16 16) u80 80),Z1982,Z1982⟩,(R u56 Z2844 56),(R Z4296 u20 20)⟩⟩,⟨⟨⟨Z186,(R Z4767 u78 78),Z186,Z186⟩,⟨(R u23 Z1164 23),(R Z5385 u20 20),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u43 Z2212 43),(R (R Z7392 u16 16) u80 80),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z3395⟩,⟨⟨Z357,(R (R Z4913 u12 12) u78 78),Z357,Z357⟩,⟨Z1516,(R Z5646 u26 26),Z1516,Z1516⟩,⟨(R u109 Z2360 109),(R Z7774 u30 30),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3762⟩,⟨⟨Z618,(R (R Z5063 u32 32) u78 78),Z618,Z618⟩,⟨Z1833,(R Z6722 u30 30),Z1833,Z1833⟩,Z2664,(R Z4092 u12 12)⟩,⟨⟨Z1031,(R Z5201 u20 20),Z1031,Z1031⟩,⟨Z2018,(R Z7141 u30 30),Z2018,Z2018⟩,(R u113 Z2934 113),(R (R Z4430 u26 26) u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z4446 u26 26),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1040 u92 92),Z5211,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z2038,Z7165,Z2038,Z2038⟩,(R u62 (R u60 Z2957 60) 62)⟩,⟨⟨Z191,(R Z4774 u32 32),Z191,Z191⟩,⟨(R u23 Z1173 23),(R Z5398 u20 20),(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨(R (R u43 Z2225 43) u59 59),Z7415,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,Z3452⟩,⟨⟨(R Z377 u16 16),(R (R Z4921 u12 12) u20 20),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1550,(R Z5712 u32 32),Z1550,Z1550⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7783 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3773⟩,⟨⟨(R u109 Z659 109),(R Z5068 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1850,(R (R Z6773 u16 16) u80 80),Z1850,Z1850⟩,(R (R Z2680 u120 120) u124 124),(R Z4120 u12 12)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4560 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1099,(R Z5258 u32 32),Z1099,Z1099⟩,⟨Z2058,(R (R Z7315 u16 16) u80 80),Z2058,Z2058⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨Z247,(R Z4803 u32 32),Z247,Z247⟩,⟨(R u27 Z1267 27),Z5463,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u43 Z2243 43),(R Z7503 u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3575⟩,⟨⟨(R Z403 u80 80),(R (R Z4947 u12 12) u20 20),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u23 Z1592 23),(R Z5761 u32 32),(R u23 Z1592 23),(R u23 Z1592 23)⟩,(R u113 Z2508 113),Z3874⟩,⟨⟨Z750,(R Z5094 u78 78),Z750,Z750⟩,⟨Z1887,(R (R Z6925 u16 16) u80 80),Z1887,Z1887⟩,(R u62 (R u56 Z2749 56) 62),(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4672,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1130,Z5298,Z1130,Z1130⟩,⟨Z2086,(R (R Z7340 u16 16) u80 80),Z2086,Z2086⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨(R Z295 u78 78),Z4851,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1352,Z5498,Z1352,Z1352⟩,⟨(R u45 Z2307 45),Z7612,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3671⟩,⟨⟨Z499,(R (R Z4985 u12 12) u26 26),Z499,Z499⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5842,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2528 49),(R Z3988 u20 20)⟩,⟨⟨(R Z906 u20 20),(R Z5141 u78 78),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1964,Z6980,Z1964,Z1964⟩,(R u56 (R u23 Z2797 23) 56),(R Z4256 u20 20)⟩⟩,⟨⟨⟨Z175,(R Z4750 u12 12),Z175,Z175⟩,⟨(R u23 Z1151 23),(R Z5367 u20 20),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2175,(R (R Z7374 u16 16) u80 80),Z2175,Z2175⟩,(R u128 (R (R (R Z3316 u120 120) u124 124) u126 126) 128)⟩,⟨⟨Z341,Z4883,Z341,Z341⟩,⟨Z1498,(R Z5620 u26 26),Z1498,Z1498⟩,⟨(R u45 Z2331 45),Z7674,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3716⟩,⟨⟨(R u107 Z551 107),(R Z5028 u12 12),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1782,Z6478,Z1782,Z1782⟩,(R u113 Z2603 113),(R Z4061 u12 12)⟩,⟨⟨(R u27 (R u23 Z954 23) 27),(R Z5171 u78 78),(R u27 (R u23 Z954 23) 27),(R u27 (R u23 Z954 23) 27)⟩,⟨Z1987,(R (R Z7065 u16 16) u80 80),Z1987,Z1987⟩,(R u56 Z2853 56),Z4336⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4452 u26 26),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u23 Z1056 23),Z5215,(R u23 Z1056 23),(R u23 Z1056 23)⟩,⟨Z2046,Z7279,Z2046,Z2046⟩,(R (R Z2993 u124 124) u126 126)⟩,⟨⟨(R u1 Z201 1),Z4779,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u56 Z1217 56),(R Z5411 u20 20),(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨(R u107 Z2229 107),Z7426,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3458⟩,⟨⟨Z382,(R (R Z4927 u12 12) u32 32),Z382,Z382⟩,⟨(R (R Z1570 u78 78) u126 126),Z5724,(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7789 u30 30),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3828⟩,⟨⟨(R Z665 u78 78),(R (R Z5077 u20 20) u78 78),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1862,(R Z6850 u30 30),Z1862,Z1862⟩,(R u113 Z2712 113),(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4567 u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1107,Z5263,Z1107,Z1107⟩,⟨Z2064,(R (R Z7324 u16 16) u80 80),Z2064,Z2064⟩,(R u109 Z3145 109)⟩,⟨⟨Z262,Z4808,Z262,Z262⟩,⟨(R Z1302 u91 91),(R Z5467 u32 32),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z7544,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,Z3595⟩,⟨⟨(R u65 Z434 65),(R (R Z4956 u12 12) u32 32),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1614,(R Z5773 u32 32),Z1614,Z1614⟩,(R u113 Z2512 113),Z3878⟩,⟨⟨(R Z773 u80 80),(R Z5101 u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u45 Z1892 45),(R (R Z6930 u16 16) u80 80),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2779,(R Z4192 u20 20)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4733 u12 12) u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1138,(R Z5319 u20 20),Z1138,Z1138⟩,⟨(R Z2096 u120 120),(R (R Z7351 u16 16) u80 80),(R Z2096 u120 120),(R Z2096 u120 120)⟩,(R Z3237 u59 59)⟩,⟨⟨(R Z299 u78 78),(R Z4860 u32 32),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1356 u92 92),(R Z5601 u26 26),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u45 Z2312 45),Z7630,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3677⟩,⟨⟨(R Z506 u78 78),(R Z5003 u12 12),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1755,Z6186,Z1755,Z1755⟩,(R u113 Z2549 113),Z4008⟩,⟨⟨Z921,(R (R Z5148 u32 32) u78 78),Z921,Z921⟩,⟨Z1968,(R Z7004 u30 30),Z1968,Z1968⟩,(R Z2834 u120 120),(R (R Z4276 u20 20) u32 32)⟩⟩,⟨⟨⟨Z179,(R (R Z4755 u26 26) u78 78),Z179,Z179⟩,⟨(R u23 Z1157 23),(R (R Z5374 u20 20) u32 32),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2197,(R (R Z7381 u16 16) u80 80),Z2197,Z2197⟩,Z3327⟩,⟨⟨(R Z349 u87 87),(R (R Z4904 u12 12) u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1506,(R Z5627 u26 26),Z1506,Z1506⟩,⟨(R u62 (R u45 Z2335 45) 62),Z7682,(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3735⟩,⟨⟨Z606,(R Z5036 u12 12),Z606,Z606⟩,⟨(R u43 Z1801 43),(R Z6576 u30 30),(R u43 Z1801 43),(R u43 Z1801 43)⟩,(R u113 Z2614 113),(R (R Z4072 u12 12) u26 26)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z5182 u78 78),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1991,(R Z7086 u30 30),Z1991,Z1991⟩,(R (R u56 Z2862 56) u64 64),Z4348⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4528,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1089 u87 87),(R Z5236 u26 26),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2050,(R (R Z7299 u16 16) u80 80),Z2050,Z2050⟩,(R (R Z2998 u124 124) u126 126)⟩,⟨⟨(R u65 Z226 65),(R Z4788 u20 20),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1244,(R Z5435 u26 26),Z1244,Z1244⟩,⟨(R u107 Z2234 107),(R Z7455 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3464⟩,⟨⟨Z389,(R Z4936 u12 12),Z389,Z389⟩,⟨(R u27 Z1584 27),Z5732,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7815,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3858⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z5081 u20 20) u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1873,Z6898,Z1873,Z1873⟩,(R u113 Z2719 113),(R Z4148 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4600,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1117 u30 30),(R Z5270 u32 32),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u56 Z2068 56),(R (R Z7330 u16 16) u80 80),(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R Z3153 u126 126)⟩,⟨⟨Z276,(R Z4829 u26 26),Z276,Z276⟩,⟨Z1338,Z5480,Z1338,Z1338⟩,⟨(R u107 Z2272 107),Z7576,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3639⟩,⟨⟨Z455,(R Z4960 u12 12),Z455,Z455⟩,⟨(R u128 Z1655 128),Z5796,(R u128 Z1655 128),(R u128 Z1655 128)⟩,(R u113 Z2516 113),Z3882⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5119 u26 26) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u109 Z1925 109),Z6942,(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R (R Z2784 u120 120) u126 126),(R Z4216 u32 32)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4738 u12 12) u26 26),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1142,(R (R Z5341 u20 20) u26 26),Z1142,Z1142⟩,⟨(R Z2101 u120 120),(R (R (R Z7365 u16 16) u30 30) u80 80),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u128 Z3242 128)⟩,⟨⟨Z309,Z4868,Z309,Z309⟩,⟨(R u28 (R u27 Z1362 27) 28),(R (R Z5608 u26 26) u32 32),(R u28 (R u27 Z1362 27) 28),(R u28 (R u27 Z1362 27) 28)⟩,⟨(R u109 Z2317 109),(R Z7654 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3684⟩,⟨⟨(R Z511 u78 78),(R Z5011 u12 12),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1771,(R (R (R Z6257 u16 16) u30 30) u80 80),Z1771,Z1771⟩,(R u113 Z2553 113),Z4026⟩,⟨⟨Z926,(R (R Z5152 u32 32) u78 78),Z926,Z926⟩,⟨Z1975,Z7027,Z1975,Z1975⟩,(R (R Z2838 u87 87) u120 120),(R Z4293 u20 20)⟩⟩,⟨⟨⟨Z183,(R Z4761 u78 78),Z183,Z183⟩,⟨(R u23 Z1161 23),(R (R Z5381 u20 20) u32 32),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2204,(R (R Z7388 u16 16) u80 80),Z2204,Z2204⟩,Z3375⟩,⟨⟨Z353,(R (R Z4910 u12 12) u78 78),Z353,Z353⟩,⟨Z1513,(R Z5637 u26 26),Z1513,Z1513⟩,⟨(R u62 (R u45 Z2339 45) 62),Z7710,(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3759⟩,⟨⟨(R Z615 u92 92),(R (R Z5057 u20 20) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u107 Z1819 107),Z6674,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u60 (R u56 Z2633 56) 60),(R (R Z4084 u12 12) u32 32)⟩,⟨⟨Z1021,(R (R Z5198 u20 20) u32 32),Z1021,Z1021⟩,⟨Z1995,Z7114,Z1995,Z1995⟩,(R u113 Z2921 113),(R Z4426 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4536,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1094 u87 87),(R Z5240 u26 26),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2054,(R (R Z7308 u16 16) u80 80),Z2054,Z2054⟩,(R u60 (R u28 Z3067 28) 60)⟩,⟨⟨(R u65 Z233 65),(R Z4794 u20 20),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1252 u87 87) u120 120),(R Z5442 u26 26),(R (R Z1252 u87 87) u120 120),(R (R Z1252 u87 87) u120 120)⟩,⟨(R u107 Z2239 107),Z7468,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3496⟩,⟨⟨Z398,(R (R (R Z4942 u12 12) u20 20) u32 32),Z398,Z398⟩,⟨Z1588,(R Z5753 u32 32),Z1588,Z1588⟩,⟨(R Z2483 u80 80),Z7838,(R Z2483 u80 80),(R Z2483 u80 80)⟩,Z3862⟩,⟨⟨(R Z746 u16 16),(R (R Z5089 u26 26) u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1880,(R (R Z6919 u16 16) u80 80),Z1880,Z1880⟩,Z2734,(R Z4156 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4632,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1124,Z5279,Z1124,Z1124⟩,⟨Z2079,(R (R Z7336 u16 16) u80 80),Z2079,Z2079⟩,(R (R u62 (R Z3182 u30 30) 62) u64 64)⟩,⟨⟨Z286,(R Z4833 u26 26),Z286,Z286⟩,⟨Z1342,Z5487,Z1342,Z1342⟩,⟨(R u45 Z2299 45),(R Z7602 u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3654⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R (R Z4981 u12 12) u26 26) u32 32),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5817,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2521 113),Z3886⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5126 u26 26) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1939,Z6967,Z1939,Z1939⟩,(R u56 Z2793 56),Z4232⟩⟩,⟨⟨⟨Z139,(R Z4743 u12 12),Z139,Z139⟩,⟨Z1146,(R (R Z5347 u20 20) u26 26),Z1146,Z1146⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7370 u16 16) u80 80),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u128 Z3300 128)⟩,⟨⟨Z330,Z4875,Z330,Z330⟩,⟨Z1477,(R (R Z5612 u26 26) u32 32),Z1477,Z1477⟩,⟨(R u109 Z2326 109),(R Z7658 u30 30),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3710⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z5015 u12 12) u32 32),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1778,(R (R Z6284 u16 16) u80 80),Z1778,Z1778⟩,(R u113 Z2557 113),(R (R Z4052 u12 12) u78 78)⟩,⟨⟨Z932,(R Z5159 u78 78),Z932,Z932⟩,⟨Z1983,(R (R Z7056 u16 16) u80 80),Z1983,Z1983⟩,(R u56 Z2846 56),(R Z4319 u26 26)⟩⟩,⟨⟨⟨Z187,(R Z4768 u20 20),Z187,Z187⟩,⟨(R u23 Z1165 23),(R Z5389 u20 20),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨(R u43 Z2214 43),(R (R Z7393 u16 16) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,Z3397⟩,⟨⟨Z359,(R (R Z4914 u12 12) u78 78),Z359,Z359⟩,⟨Z1517,(R Z5708 u32 32),Z1517,Z1517⟩,⟨(R (R Z2381 u78 78) u126 126),(R Z7776 u30 30),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3763⟩,⟨⟨(R u45 Z622 45),(R Z5064 u78 78),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1837,(R (R Z6732 u16 16) u80 80),Z1837,Z1837⟩,Z2670,(R Z4096 u12 12)⟩,⟨⟨Z1034,(R Z5202 u20 20),Z1034,Z1034⟩,⟨Z2020,(R Z7143 u30 30),Z2020,Z2020⟩,(R u113 Z2937 113),(R Z4438 u26 26)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z4447 u26 26),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1041 u92 92),(R Z5212 u32 32),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z2041,(R (R (R Z7179 u16 16) u30 30) u80 80),Z2041,Z2041⟩,(R u62 (R u60 Z2958 60) 62)⟩,⟨⟨Z192,Z4775,Z192,Z192⟩,⟨Z1201,(R Z5402 u20 20),Z1201,Z1201⟩,⟨(R u107 Z2226 107),Z7419,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3454⟩,⟨⟨(R Z378 u16 16),(R Z4922 u12 12),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1556,Z5718,Z1556,Z1556⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7784 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3774⟩,⟨⟨(R u109 Z660 109),(R Z5072 u78 78),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1853,(R Z6784 u30 30),Z1853,Z1853⟩,(R u49 Z2688 49),(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4564 u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1101,Z5259,Z1101,Z1101⟩,⟨(R u56 Z2059 56),(R (R Z7317 u16 16) u80 80),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R u62 (R u45 Z3115 45) 62)⟩,⟨⟨Z249,Z4805,Z249,Z249⟩,⟨Z1286,(R Z5464 u32 32),Z1286,Z1286⟩,⟨(R u43 Z2244 43),Z7508,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3589⟩,⟨⟨(R Z404 u80 80),(R (R Z4951 u12 12) u20 20),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1601,(R Z5762 u32 32),Z1601,Z1601⟩,(R u113 Z2509 113),Z3875⟩,⟨⟨Z761,(R Z5095 u78 78),Z761,Z761⟩,⟨Z1888,(R (R Z6926 u16 16) u80 80),Z1888,Z1888⟩,(R u56 Z2750 56),(R Z4172 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4674,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1131,Z5302,Z1131,Z1131⟩,⟨Z2088,(R (R Z7341 u16 16) u80 80),Z2088,Z2088⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨Z296,Z4853,Z296,Z296⟩,⟨Z1353,Z5502,Z1353,Z1353⟩,⟨(R u45 Z2309 45),Z7613,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3672⟩,⟨⟨Z500,(R (R Z4986 u12 12) u26 26),Z500,Z500⟩,⟨Z1731,Z5856,Z1731,Z1731⟩,(R u49 Z2529 49),(R Z3998 u26 26)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R Z5142 u78 78),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1965,(R Z7001 u30 30),Z1965,Z1965⟩,(R u23 Z2807 23),(R (R Z4262 u20 20) u26 26)⟩⟩,⟨⟨⟨Z176,(R Z4751 u78 78),Z176,Z176⟩,⟨(R u23 Z1152 23),(R Z5368 u20 20),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2176,(R (R Z7375 u16 16) u80 80),Z2176,Z2176⟩,Z3317⟩,⟨⟨Z344,Z4888,Z344,Z344⟩,⟨Z1500,(R Z5624 u26 26),Z1500,Z1500⟩,⟨(R u62 (R u45 Z2332 45) 62),Z7676,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3718⟩,⟨⟨(R u107 Z556 107),(R Z5029 u12 12),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1784,Z6486,Z1784,Z1784⟩,(R u113 Z2604 113),(R Z4062 u12 12)⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R Z5172 u78 78),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1988,(R (R Z7066 u16 16) u80 80),Z1988,Z1988⟩,(R u56 Z2856 56),Z4340⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4514 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1057 23),Z5216,(R u23 Z1057 23),(R u23 Z1057 23)⟩,⟨Z2047,(R (R Z7294 u16 16) u80 80),Z2047,Z2047⟩,(R (R Z2994 u124 124) u126 126)⟩,⟨⟨(R u1 Z207 1),Z4783,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1238,(R Z5432 u26 26),Z1238,Z1238⟩,⟨(R u107 Z2230 107),Z7430,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3460⟩,⟨⟨Z383,(R Z4928 u12 12),Z383,Z383⟩,⟨(R (R Z1571 u78 78) u126 126),Z5726,(R (R Z1571 u78 78) u126 126),(R (R Z1571 u78 78) u126 126)⟩,⟨Z2435,(R Z7791 u30 30),Z2435,Z2435⟩,Z3829⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R (R Z5078 u20 20) u32 32) u78 78),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1863,(R Z6851 u30 30),Z1863,Z1863⟩,(R u113 Z2713 113),(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4568 u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1108,Z5267,Z1108,Z1108⟩,⟨(R u56 Z2065 56),(R (R Z7326 u16 16) u80 80),(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u109 Z3147 109)⟩,⟨⟨Z263,Z4812,Z263,Z263⟩,⟨(R Z1304 u91 91),Z5473,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R Z7569 u30 30),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,Z3596⟩,⟨⟨(R u65 Z437 65),(R Z4957 u12 12),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1619 u87 87) u91 91),Z5789,(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,(R u113 Z2513 113),Z3879⟩,⟨⟨(R Z774 u80 80),(R (R Z5116 u26 26) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u45 Z1904 45),Z6933,(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R (R Z2781 u120 120) u126 126),(R Z4204 u26 26)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4734 u12 12),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1139,(R Z5321 u20 20),Z1139,Z1139⟩,⟨(R Z2098 u120 120),(R (R (R Z7362 u16 16) u30 30) u80 80),(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u128 Z3238 128)⟩,⟨⟨Z300,(R Z4861 u32 32),Z300,Z300⟩,⟨(R Z1357 u92 92),(R Z5602 u26 26),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2314 109),Z7639,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3680⟩,⟨⟨(R Z507 u78 78),(R Z5004 u12 12),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1756,(R (R Z6236 u16 16) u80 80),Z1756,Z1756⟩,(R u113 Z2550 113),(R Z4010 u32 32)⟩,⟨⟨Z922,(R (R Z5149 u32 32) u78 78),Z922,Z922⟩,⟨Z1969,(R Z7005 u30 30),Z1969,Z1969⟩,(R (R Z2835 u87 87) u120 120),(R Z4280 u20 20)⟩⟩,⟨⟨⟨Z180,(R Z4757 u78 78),Z180,Z180⟩,⟨(R u23 Z1158 23),(R (R Z5375 u20 20) u32 32),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2201,(R (R Z7383 u16 16) u80 80),Z2201,Z2201⟩,Z3328⟩,⟨⟨(R Z350 u87 87),(R (R (R Z4905 u12 12) u20 20) u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1507,(R Z5631 u26 26),Z1507,Z1507⟩,⟨(R u45 Z2336 45),Z7683,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3739⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R Z5041 u12 12),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u43 Z1802 43),(R Z6581 u30 30),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u113 Z2616 113),(R Z4078 u12 12)⟩,⟨⟨Z1016,(R Z5193 u20 20),Z1016,Z1016⟩,⟨Z1992,(R Z7098 u30 30),Z1992,Z1992⟩,(R (R u56 Z2864 56) u64 64),Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4530,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1090 u87 87),(R (R Z5237 u26 26) u32 32),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z2051,(R (R Z7301 u16 16) u80 80),Z2051,Z2051⟩,(R u107 Z3037 107)⟩,⟨⟨(R u65 Z227 65),(R (R Z4789 u20 20) u32 32),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1249 u87 87) u120 120),(R Z5436 u26 26),(R (R Z1249 u87 87) u120 120),(R (R Z1249 u87 87) u120 120)⟩,⟨(R u107 Z2236 107),(R Z7456 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3465⟩,⟨⟨Z391,(R (R Z4937 u12 12) u20 20),Z391,Z391⟩,⟨(R u27 Z1585 27),Z5733,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R (R Z2459 u16 16) u64 64),Z7819,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3859⟩,⟨⟨(R Z696 u30 30),(R (R Z5082 u20 20) u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1875,Z6905,Z1875,Z1875⟩,(R u113 Z2720 113),(R (R Z4150 u32 32) u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4604,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1119 u30 30),(R Z5271 u32 32),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u56 Z2069 56),(R (R Z7332 u16 16) u80 80),(R u56 Z2069 56),(R u56 Z2069 56)⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z277,(R Z4830 u26 26),Z277,Z277⟩,⟨Z1339,Z5481,Z1339,Z1339⟩,⟨(R u107 Z2273 107),(R Z7599 u30 30),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3641⟩,⟨⟨Z459,(R Z4961 u12 12),Z459,Z459⟩,⟨(R u128 Z1660 128),Z5797,(R u128 Z1660 128),(R u128 Z1660 128)⟩,(R u113 Z2517 113),Z3883⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5120 u26 26) u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u109 Z1930 109),(R Z6950 u30 30),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2785 u126 126),Z4220⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4740 u12 12),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1143,(R (R (R Z5342 u20 20) u26 26) u32 32),Z1143,Z1143⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7366 u16 16) u30 30) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u128 Z3244 128)⟩,⟨⟨(R u23 Z310 23),Z4869,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u28 (R u27 Z1365 27) 28),(R (R Z5609 u26 26) u32 32),(R u28 (R u27 Z1365 27) 28),(R u28 (R u27 Z1365 27) 28)⟩,⟨(R u109 Z2323 109),(R Z7655 u30 30),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3686⟩,⟨⟨Z512,(R (R Z5012 u12 12) u32 32),Z512,Z512⟩,⟨Z1772,(R (R (R Z6258 u16 16) u30 30) u80 80),Z1772,Z1772⟩,(R u113 Z2554 113),Z4028⟩,⟨⟨Z927,(R (R Z5156 u32 32) u78 78),Z927,Z927⟩,⟨Z1979,Z7032,Z1979,Z1979⟩,(R u56 Z2841 56),(R Z4294 u20 20)⟩⟩,⟨⟨⟨Z184,(R Z4762 u78 78),Z184,Z184⟩,⟨(R u23 Z1162 23),(R Z5382 u20 20),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2205,(R (R Z7389 u16 16) u80 80),Z2205,Z2205⟩,Z3392⟩,⟨⟨Z354,(R (R (R Z4911 u12 12) u32 32) u78 78),Z354,Z354⟩,⟨Z1514,(R Z5638 u26 26),Z1514,Z1514⟩,⟨(R u109 Z2356 109),(R Z7769 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3760⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z5058 u78 78),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u107 Z1827 107),Z6690,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u60 (R u56 Z2639 56) 60),(R Z4086 u12 12)⟩,⟨⟨Z1025,(R Z5199 u20 20),Z1025,Z1025⟩,⟨Z1996,(R Z7138 u30 30),Z1996,Z1996⟩,(R u113 Z2924 113),(R Z4428 u26 26)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z4552,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1095,(R Z5241 u26 26),Z1095,Z1095⟩,⟨(R u56 Z2055 56),(R (R (R Z7311 u16 16) u30 30) u80 80),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u60 (R u28 Z3068 28) 60)⟩,⟨⟨(R u65 Z237 65),(R Z4798 u20 20),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1253 u120 120),Z5455,(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u107 Z2240 107),Z7469,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3528⟩,⟨⟨(R Z400 u80 80),(R (R Z4943 u12 12) u20 20),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u27 (R u23 Z1589 23) 27),(R Z5754 u32 32),(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u49 Z2505 49),Z7849,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3863⟩,⟨⟨(R Z747 u16 16),(R Z5091 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1884,(R (R Z6920 u16 16) u80 80),Z1884,Z1884⟩,(R u62 (R u56 Z2736 56) 62),(R Z4160 u78 78)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4648,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1125,Z5284,Z1125,Z1125⟩,⟨Z2080,(R (R Z7337 u16 16) u80 80),Z2080,Z2080⟩,(R u62 (R Z3183 u30 30) 62)⟩,⟨⟨Z289,(R Z4837 u26 26),Z289,Z289⟩,⟨Z1343,Z5488,Z1343,Z1343⟩,⟨(R u45 Z2300 45),(R Z7603 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3656⟩,⟨⟨Z488,(R (R Z4982 u12 12) u26 26),Z488,Z488⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5818,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2522,(R Z3974 u12 12)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5138 u32 32) u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1943,(R Z6973 u30 30),Z1943,Z1943⟩,(R u56 (R u23 Z2794 23) 56),Z4236⟩⟩,⟨⟨⟨Z141,(R Z4744 u12 12),Z141,Z141⟩,⟨Z1147,(R (R Z5351 u20 20) u26 26),Z1147,Z1147⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7371 u16 16) u80 80),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u128 (R (R (R Z3311 u120 120) u124 124) u126 126) 128)⟩,⟨⟨Z331,Z4876,Z331,Z331⟩,⟨(R Z1489 u30 30),(R (R Z5616 u26 26) u32 32),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2327 109),Z7663,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3712⟩,⟨⟨(R u107 Z542 107),(R Z5021 u12 12),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1779,(R Z6366 u30 30),Z1779,Z1779⟩,(R u113 Z2558 113),(R Z4056 u12 12)⟩,⟨⟨Z933,(R Z5160 u78 78),Z933,Z933⟩,⟨Z1984,(R (R (R Z7059 u16 16) u30 30) u80 80),Z1984,Z1984⟩,(R u56 Z2847 56),Z4326⟩⟩,⟨⟨⟨Z188,Z4769,Z188,Z188⟩,⟨(R u23 Z1166 23),(R Z5391 u20 20),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u43 Z2216 43),(R (R Z7395 u16 16) u80 80),(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3399⟩,⟨⟨Z365,(R (R Z4915 u12 12) u78 78),Z365,Z365⟩,⟨Z1518,(R Z5709 u32 32),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7777 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3764⟩,⟨⟨(R u45 Z628 45),(R Z5065 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1838,(R (R Z6767 u16 16) u80 80),Z1838,Z1838⟩,(R (R Z2675 u120 120) u124 124),(R Z4100 u12 12)⟩,⟨⟨(R Z1036 u92 92),(R Z5203 u20 20),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z2021,Z7149,Z2021,Z2021⟩,Z2942,(R Z4442 u26 26)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26808 ok26808)
