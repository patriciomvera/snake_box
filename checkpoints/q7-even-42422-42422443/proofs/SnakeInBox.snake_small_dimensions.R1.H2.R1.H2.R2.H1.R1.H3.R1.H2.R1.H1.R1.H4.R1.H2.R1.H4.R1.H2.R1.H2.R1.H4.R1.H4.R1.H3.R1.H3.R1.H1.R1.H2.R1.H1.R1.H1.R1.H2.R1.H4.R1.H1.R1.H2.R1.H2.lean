import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit112466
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
def fstPort (b : Bool) : Nat := if b then 0 else 52
def sndPort (b : Bool) : Nat := if b then 3 else 56
def common (b : Bool) : List Nat := if b then [1,2] else [48,60]
def exclL (b : Bool) : List Nat := if b then [4,8,16,32] else [20,36,53,54]
def exclR (b : Bool) : List Nat := if b then [7,11,19,35] else [24,40,57,58]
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
    (degree : ∀ p ∈ [0,3,52,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit112466
namespace Q7.Orbit112466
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

end Q7.Orbit112466
namespace Cert112466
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
end Cert112466
namespace Cert112466
open Q7.Orbit112466
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,52,56]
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
  if b then [13,14,21,22,25,26,28,31,37,38,41,42,44,47,49,50,55,59,61,62]
  else [5,6,9,10,12,15,17,18,23,27,29,30,33,34,39,43,45,46,51,63]
def which (s t x : Nat) := if x = 1 ∨ x = 48 then s else t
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
end Cert112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 3 52 56 = [1,1,2,4,6,6] := by decide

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
end Q7.Orbit112466
namespace Q7.Orbit112466
open Cert112466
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,3,52,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit112466
open Q7.Orbit112466 Cert112466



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
private def s17427 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 963882482926272588) (lf 548871) (lf 548871)) (node (lf 66524279136297) (lf 107764756545596) (lf 66524279136297) (lf 66524279136297)) (lf 1013430876934635680) (lf 3457381)) (node (node (lf 79174300680324) (lf 1022435873407041568) (lf 79174300680324) (lf 79174300680324)) (lf 7047028807) (lf 2056363) (lf 17046683655)) (node (node (lf 10268893333) (lf 81373390077966) (lf 10268893333) (lf 10268893333)) (lf 8781650092566125297862) (lf 8523800631) (lf 11677761582)) (node (node (lf 3154485291) (lf 6936714450018637217824) (lf 3154485291) (lf 3154485291)) (lf 135804653068439) (lf 3277077) (lf 139653010145376))) (node (node (node (lf 172037) (lf 8265069198701746569292) (lf 172037) (lf 172037)) (node (lf 16980091061) (lf 15571058792) (lf 16980091061) (lf 16980091061)) (lf 131407277777063) (lf 3482023)) (node (node (lf 2214731791) (lf 15235153968) (lf 2214731791) (lf 2214731791)) (lf 15638143177) (lf 7584211023) (lf 8926396470)) (node (node (lf 6509830161) (lf 114358739402766) (lf 6509830161) (lf 6509830161)) (lf 114912858316945) (lf 136905775456441) (lf 1523766)) (node (node (lf 11879702699) (lf 7969876233336327274528) (lf 11879702699) (lf 11879702699)) (lf 14564384969) (lf 3260721) (lf 918829986595848236))) (node (node (node (lf 335879) (lf 9298276029010826690656) (lf 335879) (lf 335879)) (lf 4765294659) (lf 62129454227529) (lf 3391869)) (node (node (lf 14027071633) (lf 16846028880) (lf 14027071633) (lf 14027071633)) (lf 114912724082829) (lf 13577312605488510992432) (lf 1117010364258517078)) (node (node (lf 92370051022980) (lf 7674593213570546450452) (lf 92370051022980) (lf 92370051022980)) (lf 1728659) (lf 139104127525053) (lf 15436562534)) (node (node (lf 1466419) (lf 101166076067876) (lf 1466419) (lf 1466419)) (lf 139103322218701) (lf 3211591) (lf 1144040757645852716))) (node (node (node (lf 1384593) (lf 16845488142) (lf 1384593) (lf 1384593)) (lf 98531217821735768226848774) (lf 909411) (lf 1105974)) (node (node (lf 5838921751) (lf 87970325725196) (lf 5838921751) (lf 5838921751)) (lf 1695823) (lf 1859795) (lf 12080021548)) (node (node (lf 3825541159) (lf 7305658333195195957270) (lf 3825541159) (lf 3825541159)) (lf 120960776175764) (lf 3416479) (lf 126457662455886)) (node (node (lf 103915996995733) (lf 103365904662576) (lf 103915996995733) (lf 103915996995733)) (lf 193520556703776) (lf 3277145) (lf 918836590645182516)))) (node (node (node (node (lf 1335429) (lf 1117004870257147980) (lf 1335429) (lf 1335429)) (node (lf 11511308765289616048152) (lf 14765490236) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1859779) (lf 3457383)) (node (node (lf 3154255887) (lf 16845635616) (lf 3154255887) (lf 3154255887)) (lf 5973352521) (lf 7584194661) (lf 112155286667271)) (node (node (lf 10805780629) (lf 7674566188674247294990) (lf 10805780629) (lf 10805780629)) (lf 8781650092566125265038) (lf 17114800375) (lf 138550143057966)) (node (node (lf 837765199679471754) (lf 7674593220167616217120) (lf 837765199679471754) (lf 837765199679471754)) (lf 9076798002144061571222) (lf 3178785) (lf 16912449636))) (node (node (node (lf 1220741) (lf 112157703045196) (lf 1220741) (lf 1220741)) (lf 2089135) (lf 9076870068535266394278) (lf 3424627)) (node (node (lf 3288473613) (lf 124809335242812) (lf 3288473613) (lf 3288473613)) (lf 647243) (lf 7449927727) (lf 123157785346053)) (node (node (lf 123156108083344) (lf 14899331086) (lf 123156108083344) (lf 123156108083344)) (lf 123709085556881) (lf 136905708339384) (lf 15033172022)) (node (node (lf 11879702671) (lf 7969930276531855818784) (lf 11879702671) (lf 11879702671)) (lf 136903762043081) (lf 3408183) (lf 139646432886828))) (node (node (node (lf 598033) (lf 1022395190134030348) (lf 598033) (lf 598033)) (lf 14161600707) (lf 66528037642281) (lf 3506557)) (node (node (lf 12013707411) (lf 127558584336488) (lf 12013707411) (lf 12013707411)) (lf 114912724033677) (lf 958547) (lf 1117015860944044039)) (node (node (lf 1368103) (lf 103364025614356) (lf 1368103) (lf 1368103)) (lf 14564352197) (lf 1139548160517701820) (lf 17047175294)) (node (node (lf 12148170899) (lf 127554355527716) (lf 12148170899) (lf 12148170899)) (lf 140202833862871) (lf 3408207) (lf 918829986595913774))) (node (node (node (lf 1646761) (lf 1022405086409916438) (lf 1646761) (lf 1646761)) (lf 127007486173379) (lf 13355938164704931299370) (lf 1523847)) (node (node (lf 117657945956486) (lf 7674638245168773726220) (lf 117657945956486) (lf 117657945956486)) (lf 12322920480632667160590) (lf 8389599349) (lf 14362001452)) (node (node (lf 7046832169) (lf 7969822184643240591382) (lf 7046832169) (lf 7046832169)) (lf 12618104419557713788998) (lf 3178761) (lf 139651802185806)) (node (node (lf 846777897163571364) (lf 114361021104176) (lf 846777897163571364) (lf 846777897163571364)) (lf 123710025179345) (lf 3440987) (lf 963882476215304246)))) (node (node (node (node (lf 1204363) (lf 1117005969768775758) (lf 1204363) (lf 1204363)) (node (lf 1116994424494424216) (lf 14899789894) (lf 1116994424494424216) (lf 1116994424494424216)) (lf 107598678076773038304280612) (lf 3359083)) (node (node (lf 113811198713999) (lf 124809335046180) (lf 113811198713999) (lf 113811198713999)) (lf 14027399367) (lf 8389501029) (lf 963865986695086126)) (node (node (lf 14563942553) (lf 7305658328797149446158) (lf 14563942553) (lf 14563942553)) (lf 62127843434573) (lf 17114783959) (lf 112162266251316)) (node (node (lf 33538124849165) (lf 7674638256163890004000) (lf 33538124849165) (lf 33538124849165)) (lf 1777753) (lf 3260711) (lf 138553901154406))) (node (node (node (lf 188423) (lf 9150593984532266614870) (lf 188423) (lf 188423)) (lf 1548449) (lf 62129454243941) (lf 3375481)) (node (node (lf 5436219409) (lf 15235317828) (lf 5436219409) (lf 5436219409)) (lf 13893197963) (lf 17114718439) (lf 138550948438140)) (node (node (lf 11208532131) (lf 7969669061156398088212) (lf 11208532131) (lf 11208532131)) (lf 1008921229322190992) (lf 2072827) (lf 16643981366)) (node (node (lf 8781442908838841073806) (lf 999917875270189088) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 16711885001) (lf 3309881) (lf 1008918473160097836))) (node (node (node (lf 1187975) (lf 15234859020) (lf 1187975) (lf 1187975)) (lf 97926681079912863791333380) (lf 136355080093896) (lf 3441023)) (node (node (lf 945853788350218387) (lf 78074720927756) (lf 945853788350218387) (lf 945853788350218387)) (lf 130306960629957) (lf 811091) (lf 136347495727109)) (node (node (lf 783718705347707014) (lf 7674566193072293806102) (lf 783718705347707014) (lf 783718705347707014)) (lf 14832836805) (lf 210015244697710) (lf 13691027532)) (node (node (lf 1482805) (lf 7674728331454972461094) (lf 1482805) (lf 1482805)) (lf 123160269340878) (lf 3244369) (lf 1116994973847191598))) (node (node (node (lf 13624254603) (lf 1044959918186889238) (lf 13624254603) (lf 13624254603)) (lf 8486430125394151096454) (lf 1941675) (lf 1089636)) (node (node (lf 3825410071) (lf 103363488743436) (lf 3825410071) (lf 3825410071)) (lf 131405666967751) (lf 8389566517) (lf 16643981356)) (node (node (lf 12416524455) (lf 999913476552523798) (lf 12416524455) (lf 12416524455)) (lf 122610110881991) (lf 3293449) (lf 14362214486)) (node (node (lf 846777897163456660) (lf 127555160834096) (lf 846777897163456660) (lf 846777897163456660)) (lf 123709890961569) (lf 3375457) (lf 112157702848566)))) (node (node (node (node (lf 1597587) (lf 1135024766324801622) (lf 1597587) (lf 1597587)) (node (lf 68723570810925) (lf 14765719640) (lf 68723570810925) (lf 68723570810925)) (lf 108203214782563847118798918) (lf 3285391)) (node (node (lf 927837190414786694) (lf 1022435873809694758) (lf 927837190414786694) (lf 927837190414786694)) (lf 14564270277) (lf 7315497005) (lf 1116991671687872519)) (node (node (lf 2214780943) (lf 101164599672846) (lf 2214780943) (lf 2214780943)) (lf 62127843418129) (lf 13872496543863466164312) (lf 12080414772)) (node (node (lf 26941189316623) (lf 999900283083882528) (lf 26941189316623) (lf 26941189316623)) (lf 12691792317210438467608) (lf 3457327) (lf 17046683760))) (node (node (node (lf 1237127) (lf 123152819322976) (lf 1237127) (lf 1237127)) (lf 12685090977) (lf 62129454243913) (lf 3473785)) (node (node (lf 14026940559) (lf 1022435876628267088) (lf 14026940559) (lf 14026940559)) (lf 12248998395249496195084) (lf 17114718383) (lf 113258758275150)) (node (node (lf 12013887651) (lf 6936696429023057936404) (lf 12013887651) (lf 12013887651)) (lf 712787) (lf 208915598835820) (lf 13825949774)) (node (node (lf 11216124826914795094032) (lf 14899478560) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 680011) (lf 3227973) (lf 1144031961552699436))) (node (node (node (lf 1187973) (lf 1022425976594284558) (lf 1187973) (lf 1187973)) (lf 1630279) (lf 136355079848104) (lf 1089580)) (node (node (lf 12147925139) (lf 6493974566855176880140) (lf 12147925139) (lf 12147925139)) (lf 8707800064226900869260) (lf 2023635) (lf 1117019160351539302)) (node (node (lf 1035923583015338118) (lf 6789140491931134230550) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 120960776290500) (lf 17114783967) (lf 139651667968076)) (node (node (lf 33538661720085) (lf 1044957170481561638) (lf 33538661720085) (lf 33538661720085)) (lf 1843297) (lf 3490135) (lf 9150503890549486485550))) (node (node (node (lf 1206988890464952324) (lf 1022413883174158368) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 1646665) (lf 1958059) (lf 16912449541)) (node (node (lf 5972893717) (lf 14899314700) (lf 5972893717) (lf 5972893717)) (lf 122609439695047) (lf 8121147479) (lf 11677384750)) (node (node (lf 15637749925) (lf 1044957169407819798) (lf 15637749925) (lf 15637749925)) (lf 119311441649815) (lf 3260685) (lf 15033204832)) (node (node (lf 11437512781245968695318) (lf 114361557975096) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 8302034753247350751392) (lf 3514795) (lf 1117015860944044086))))) (node (node (node (node (node (lf 1161964990027055108) (lf 1008918479200059468) (lf 1161964990027055108) (lf 1161964990027055108)) (node (lf 66524279136281) (lf 108864268189756) (lf 66524279136281) (lf 66524279136281)) (lf 827491) (lf 3359079)) (node (node (lf 918813498284261508) (lf 124809335013408) (lf 918813498284261508) (lf 918813498284261508)) (lf 5436416069) (lf 1663147) (lf 98964972404780)) (node (node (lf 10805780631) (lf 7305586271203111387150) (lf 10805780631) (lf 10805780631)) (lf 8191291231262545068174) (lf 7986798679) (lf 126455514972206)) (node (node (lf 11745452171) (lf 999889287967440928) (lf 11745452171) (lf 11745452171)) (lf 135804116066455) (lf 3293461) (lf 15435874404))) (node (node (node (lf 303109) (lf 927853680941187148) (lf 303109) (lf 303109)) (node (lf 138551150198964) (lf 15571075176) (lf 138551150198964) (lf 138551150198964)) (lf 128108608413863) (lf 3506545)) (node (node (lf 3288473615) (lf 16845766704) (lf 3288473615) (lf 3288473615)) (lf 1663051) (lf 7584210991) (lf 136348368306230)) (node (node (lf 1297089471455625232) (lf 118756785979406) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 123709085573321) (lf 136905775325369) (lf 13690830902)) (node (node (lf 97318524510351) (lf 999906880153747488) (lf 97318524510351) (lf 97318524510351)) (lf 16711885015) (lf 3309873) (lf 1144009971319816236))) (node (node (node (lf 598023) (lf 9372063005305799114848) (lf 598023) (lf 598023)) (lf 5570601027) (lf 62129454227497) (lf 3416479)) (node (node (lf 14027202705) (lf 124809335472216) (lf 14027202705) (lf 14027202705)) (lf 121509793849485) (lf 13577312605488510795824) (lf 123154228707424)) (node (node (lf 810740302977712260) (lf 91269397528596) (lf 810740302977712260) (lf 810740302977712260)) (lf 14430134467) (lf 139105000063196) (lf 1523824)) (node (node (lf 3691421747) (lf 999902482375606308) (lf 3691421747) (lf 3691421747)) (lf 16980353229) (lf 3391821) (lf 139646433361964))) (node (node (node (lf 1646737) (lf 1022405086275698708) (lf 1646737) (lf 1646737)) (lf 118211393167559) (lf 909387) (lf 1523717)) (node (node (lf 10256777044238889312262) (lf 7231862344203410636812) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 44535523106831) (lf 1859763) (lf 442412)) (node (node (lf 3288670245) (lf 91269531746326) (lf 3288670245) (lf 3288670245)) (lf 1761367) (lf 3514795) (lf 13825343566)) (node (node (lf 99517816152213) (lf 107763951239216) (lf 99517816152213) (lf 99517816152213)) (lf 123710025212121) (lf 3342681) (lf 102266661896244)))) (node (node (node (node (lf 1597573) (lf 1135019268766662732) (lf 1597573) (lf 1597573)) (node (lf 16711622837) (lf 14899707964) (lf 16711622837) (lf 16711622837)) (lf 1859747) (lf 3506535)) (node (node (lf 5301739535) (lf 1022408385884373028) (lf 5301739535) (lf 5301739535)) (lf 7047094345) (lf 8389533805) (lf 8926298156)) (node (node (lf 12416393365) (lf 999887087736193038) (lf 12416393365) (lf 12416393365)) (lf 8781650092016033906830) (lf 16712130791) (lf 139649654702126)) (node (node (lf 33538393350181) (lf 999890387479085088) (lf 33538393350181) (lf 33538393350181)) (lf 9076770979996205891734) (lf 3211553) (lf 17046683748))) (node (node (node (lf 1351813) (lf 1117004865827799116) (lf 1351813) (lf 1351813)) (lf 17047175342) (lf 8781695141208057757862) (lf 3473779)) (node (node (lf 5435957261) (lf 16845865020) (lf 5435957261) (lf 5435957261)) (lf 13893214411) (lf 8523735119) (lf 12483338340)) (node (node (lf 1335331) (lf 127552879132686) (lf 1335331) (lf 1335331)) (lf 1008921229322191048) (lf 136905708208312) (lf 819254)) (node (node (lf 131403519221903) (lf 990906277968871456) (lf 131403519221903) (lf 131403519221903)) (lf 136903762043033) (lf 3424567) (lf 112162668904492))) (node (node (node (lf 335897) (lf 1022405085738827788) (lf 335897) (lf 335897)) (lf 8338874188302428700867) (lf 108807751488355205487591464) (lf 3359103)) (node (node (lf 14161191059) (lf 1859804) (lf 14161191059) (lf 14161191059)) (lf 130306960662733) (lf 958515) (lf 1117015861950873696)) (node (node (lf 56628540137507) (lf 14899380244) (lf 56628540137507) (lf 56628540137507)) (lf 14564352149) (lf 1139548160517701820) (lf 113263388508236)) (node (node (lf 12550824099) (lf 96768163708966) (lf 12550824099) (lf 12550824099)) (lf 140202833862863) (lf 3440975) (lf 918836590242529326))) (node (node (node (lf 7379454317793767374980) (lf 1022408384944848918) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 127008023044291) (lf 1958125) (lf 13691297868)) (node (node (lf 117657878806662) (lf 96766418878476) (lf 117657878806662) (lf 117657878806662)) (lf 114912858300615) (lf 8121131109) (lf 15033172012)) (node (node (lf 7046897705) (lf 101165136543766) (lf 7046897705) (lf 7046897705)) (lf 12618104419557713788950) (lf 3211529) (lf 123159664394326)) (node (node (lf 846777897163571348) (lf 118759067680816) (lf 846777897163571348) (lf 846777897163571348)) (lf 123710025179297) (lf 3473755) (lf 1008918473160097846)))) (node (node (node (node (lf 1335435) (lf 1135020368278290510) (lf 1335435) (lf 1335435)) (node (lf 12550824107) (lf 118761215164496) (lf 12550824107) (lf 12550824107)) (lf 107598678076771388835266596) (lf 3391851)) (node (node (lf 783705509597364358) (lf 15235055652) (lf 783705509597364358) (lf 783705509597364358)) (lf 14564270279) (lf 7315693613) (lf 95666438012974)) (node (node (lf 14564139161) (lf 91268994875406) (lf 14564139161) (lf 14564139161)) (lf 44535523155985) (lf 16577781975) (lf 113261777895476)) (node (node (lf 1433647) (lf 96767761055776) (lf 1433647) (lf 1433647)) (lf 66526963769431) (lf 3359023) (lf 139653412798566))) (node (node (node (lf 319495) (lf 1117010363385938006) (lf 319495) (lf 319495)) (lf 1515697) (lf 66527500755045) (lf 3408249)) (node (node (lf 9731956877) (lf 1022431477910601798) (lf 9731956877) (lf 9731956877)) (lf 1679437) (lf 16040911055) (lf 1117004866700378188)) (node (node (lf 12013838499) (lf 82473304375316) (lf 12013838499) (lf 12013838499)) (lf 1008921229322158224) (lf 2089211) (lf 16912449590)) (node (node (lf 1450033) (lf 118757993938976) (lf 1450033) (lf 1450033)) (lf 16711884953) (lf 3350935) (lf 1035940071326973996))) (node (node (node (lf 1253511) (lf 675618016075104270) (lf 1253511) (lf 1253511)) (lf 11953940559313576148996) (lf 136355080093864) (lf 3473791)) (node (node (lf 1220629) (lf 6051198665889813790732) (lf 1220629) (lf 1220629)) (lf 130306960629901) (lf 679987) (lf 136348368306276)) (node (node (lf 8486285992611741450374) (lf 7969714098252183502870) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 14832836757) (lf 25636626550) (lf 13691125836)) (node (node (lf 33538930286629) (lf 7674737338654227218470) (lf 33538930286629) (lf 33538930286629)) (lf 139653010940118) (lf 3408215) (lf 1135009372356706350))) (node (node (node (lf 11476787339) (lf 16845553686) (lf 11476787339) (lf 11476787339)) (lf 8486466154191170060422) (lf 1958115) (lf 819207)) (node (node (lf 5972893719) (lf 108861046964236) (lf 5972893719) (lf 5972893719)) (lf 114912858267791) (lf 7852564533) (lf 16912449580)) (node (node (lf 15637749927) (lf 114359276273686) (lf 15637749927) (lf 15637749927)) (lf 135804653084887) (lf 3326217) (lf 136353804124246)) (node (node (lf 31339772796967) (lf 103366441533496) (lf 31339772796967) (lf 31339772796967)) (lf 123709890896033) (lf 3408225) (lf 1117004865827602486)))) (node (node (node (node (lf 1597603) (lf 1117015865373425760) (lf 1597603) (lf 1597603)) (node (lf 12685107381) (lf 14899937368) (lf 12685107381) (lf 12685107381)) (lf 108203214782563847118798886) (lf 3375473)) (node (node (lf 927837190347636870) (lf 15235072038) (lf 927837190347636870) (lf 927837190347636870)) (lf 15638012101) (lf 16980484301) (lf 1135006071070359604)) (node (node (lf 188431) (lf 103363622961166) (lf 188431) (lf 188431)) (lf 62128917192777) (lf 13872496543863466164280) (lf 12080513076)) (node (node (lf 11142328842871013457958) (lf 101165807632416) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 12691900403601495359512) (lf 3506479) (lf 138555109113976))) (node (node (node (lf 1368199) (lf 1117015860944076896) (lf 1368199) (lf 1368199)) (lf 12685025441) (lf 62129454243881) (lf 3187075)) (node (node (lf 10805715085) (lf 124809335406672) (lf 10805715085) (lf 10805715085)) (lf 12249124497688531386380) (lf 16040714415) (lf 1117005966212005966)) (node (node (lf 1351717) (lf 7969714097152671875092) (lf 1351717) (lf 1351717)) (lf 680003) (lf 1711436585663037500) (lf 14362820694)) (node (node (lf 11879702697) (lf 127554087092256) (lf 11879702697) (lf 11879702697)) (lf 23220338762) (lf 3260741) (lf 1117015860944044076))) (node (node (node (lf 1384581) (lf 1022431474152505358) (lf 1384581) (lf 1384581)) (lf 56630687948871) (lf 909421) (lf 1105964)) (node (node (lf 12147957909) (lf 6789122472035066576908) (lf 12147957909) (lf 12147957909)) (lf 8707854109071898132620) (lf 2023603) (lf 1117019159478976519)) (node (node (lf 1384489) (lf 6936714444521079078934) (lf 1384489) (lf 1384489)) (lf 120960776290452) (lf 17114718431) (lf 117661569302606)) (node (node (lf 93091568025198314593337380) (lf 14899527718) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 53332287299617) (lf 3178841) (lf 1008901980754280494))) (node (node (node (lf 1207006482650996740) (lf 1022418281220735008) (lf 1207006482650996740) (lf 1207006482650996740)) (lf 4899528773) (lf 1859787) (lf 16912523388)) (node (node (lf 3825475609) (lf 127552744914956) (lf 3825475609) (lf 3825475609)) (lf 122609439694991) (lf 8121147447) (lf 12483674158)) (node (node (lf 12416589993) (lf 14899396630) (lf 12416589993) (lf 12416589993)) (lf 135804250415255) (lf 3326221) (lf 126458870415456)) (node (node (lf 11437512780695877238806) (lf 118759604551736) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 1013431976714764448) (lf 3375461) (lf 136347495727158))))) (node (node (node (node (node (lf 1138821) (lf 112162669101132) (lf 1138821) (lf 1138821)) (node (lf 66524279119913) (lf 114361826410556) (lf 66524279119913) (lf 66524279119913)) (lf 843875) (lf 3408231)) (node (node (lf 112159649513604) (lf 1044959918857977888) (lf 112159649513604) (lf 112159649513604)) (lf 5973286981) (lf 9224444023323630321834) (lf 12483338284)) (node (node (lf 12416393367) (lf 82472901722126) (lf 12416393367) (lf 12416393367)) (lf 8781587041621250719886) (lf 7986798647) (lf 11677859886)) (node (node (lf 12550758563) (lf 90170691190816) (lf 12550758563) (lf 12550758563)) (lf 9076798002144061571270) (lf 3326229) (lf 917604))) (node (node (node (lf 565253) (lf 9150548943038434689100) (lf 565253) (lf 565253)) (lf 1532079) (lf 135805189808295) (lf 3359091)) (node (node (lf 5435957263) (lf 15235219512) (lf 5435957263) (lf 5435957263)) (lf 5302231115) (lf 8523735143) (lf 138547391594550)) (node (node (lf 15100813465) (lf 14765113358) (lf 15100813465) (lf 15100813465)) (lf 123709085573265) (lf 136904835801273) (lf 13825065014)) (node (node (lf 11879702695) (lf 107762877497376) (lf 11879702695) (lf 11879702695)) (lf 14564384921) (lf 3375413) (lf 98959670804524))) (node (node (node (lf 204817) (lf 1117019159478976612) (lf 204817) (lf 204817)) (lf 13356277955) (lf 66527500738601) (lf 3441021)) (node (node (lf 7674638256168252850316) (lf 1044959922616074328) (lf 7674638256168252850316) (lf 7674638256168252850316)) (lf 121510062301381) (lf 974965) (lf 1117015860944044037)) (node (node (lf 98967120789636) (lf 96766955749396) (lf 98967120789636) (lf 98967120789636)) (lf 14430134419) (lf 139105000063164) (lf 16644522104)) (node (node (lf 12550840499) (lf 103365099356196) (lf 12550840499) (lf 12550840499)) (lf 138553499295948) (lf 3457357) (lf 1144050653250650156))) (node (node (node (lf 1384601) (lf 1022431474555158548) (lf 1384601) (lf 1384601)) (lf 127008023060679) (lf 811083) (lf 1523845)) (node (node (lf 83573018345606) (lf 90169349013516) (lf 83573018345606) (lf 83573018345606)) (lf 12322920481182758551622) (lf 1728691) (lf 1523756)) (node (node (lf 3825541157) (lf 96767089967126) (lf 3825541157) (lf 3825541157)) (lf 48934106587207) (lf 3547567) (lf 136353267253326)) (node (node (lf 103916265447589) (lf 108863462883376) (lf 103916265447589) (lf 103916265447589)) (lf 123710025212113) (lf 3359067) (lf 9150593965840568942644)))) (node (node (node (node (lf 1138823) (lf 1144026468021420108) (lf 1138823) (lf 1138823)) (node (lf 16711622825) (lf 127555966140476) (lf 16711622825) (lf 16711622825)) (lf 57731139018789) (lf 3539303)) (node (node (lf 5301985295) (lf 1022425978070679588) (lf 5301985295) (lf 5301985295)) (lf 7047159881) (lf 7584194637) (lf 8926396460)) (node (node (lf 14563877013) (lf 87970459942926) (lf 14563877013) (lf 14563877013)) (lf 1712209) (lf 16712130775) (lf 12080037940)) (node (node (lf 26941055082509) (lf 91270202834976) (lf 26941055082509) (lf 26941055082509)) (lf 9076798002144061472918) (lf 3244321) (lf 15435956326))) (node (node (node (lf 1613957) (lf 9150621000632472748108) (lf 1613957) (lf 1613957)) (lf 1548473) (lf 9076870067985174806694) (lf 3506547)) (node (node (lf 3288604689) (lf 1022425980218163268) (lf 3288604689) (lf 3288604689)) (lf 13758980235) (lf 8523735087) (lf 12483338352)) (node (node (lf 2617548835) (lf 5903633724897170210836) (lf 2617548835) (lf 2617548835)) (lf 8265082710607389065360) (lf 1121531562716496056) (lf 15435874358)) (node (node (lf 11745452175) (lf 999913477223612448) (lf 11745452175) (lf 11745452175)) (lf 15101272265) (lf 3211577) (lf 12483166252))) (node (node (node (lf 598057) (lf 1022431474018287628) (lf 598057) (lf 598057)) (lf 1613893) (lf 136904835915977) (lf 3383707)) (node (node (lf 12013723795) (lf 2056414) (lf 12013723795) (lf 12013723795)) (lf 121510062301325) (lf 974947) (lf 126452763508836)) (node (node (lf 56628540203047) (lf 127553281785876) (lf 56628540203047) (lf 56628540203047)) (lf 14832787653) (lf 2089087) (lf 117661435084876)) (node (node (lf 12550824083) (lf 101166210285606) (lf 12550824083) (lf 12550824083)) (lf 140202699579599) (lf 3457359) (lf 963872586516316206))) (node (node (node (lf 9597722763) (lf 1022435872735952918) (lf 9597722763) (lf 9597722763)) (lf 127008023109831) (lf 1941731) (lf 14362386518)) (node (node (lf 1677910037) (lf 101164465455116) (lf 1677910037) (lf 1677910037)) (lf 114912858300559) (lf 8121131061) (lf 819244)) (node (node (lf 11342766245) (lf 103364159832086) (lf 11342766245) (lf 11342766245)) (lf 12618104419007622332438) (lf 3227913) (lf 14362116182)) (node (node (lf 828761849185206420) (lf 14765391920) (lf 828761849185206420) (lf 828761849185206420)) (lf 123710025113761) (lf 3490139) (lf 112156897542198)))) (node (node (node (node (lf 1597579) (lf 117660227338326) (lf 1597579) (lf 1597579)) (node (lf 1126003273486450858) (lf 14765654096) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 1892455) (lf 3457387)) (node (node (lf 927820697673220230) (lf 1022424878693253158) (lf 927820697673220230) (lf 927820697673220230)) (lf 15638012103) (lf 8389501005) (lf 1116988374025961518)) (node (node (lf 270359) (lf 96766553096206) (lf 270359) (lf 270359)) (lf 62128917192783) (lf 2039929) (lf 117659824472116)) (node (node (lf 26941189349415) (lf 6936804522011184791584) (lf 26941189349415) (lf 26941189349415)) (lf 66526963769417) (lf 3408175) (lf 16643981424))) (node (node (node (lf 581639) (lf 9150621006130030886998) (lf 581639) (lf 581639)) (lf 1515681) (lf 57731273498665) (lf 3424633)) (node (node (lf 10805715087) (lf 1044959921408114758) (lf 10805715087) (lf 10805715087)) (lf 44535388872717) (lf 16040911023) (lf 113258623959118)) (node (node (lf 11476983971) (lf 6051252713483388846100) (lf 11476983971) (lf 11476983971)) (lf 1008921229187940496) (lf 2056379) (lf 17046683702)) (node (node (lf 62125695688749) (lf 14765260832) (lf 62125695688749) (lf 62125695688749)) (lf 136904298930377) (lf 3178821) (lf 112157702848556))) (node (node (node (lf 1384583) (lf 1022405085873045518) (lf 1384583) (lf 1384583)) (lf 13758931139) (lf 128108541313192) (lf 3506559)) (node (node (lf 151734215417860) (lf 7231790286609372577804) (lf 151734215417860) (lf 151734215417860)) (lf 8707854109071898132676) (lf 13651122103079349665842) (lf 136347495727111)) (node (node (lf 1035920284480454790) (lf 999887088273063958) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 14564237461) (lf 25636626542) (lf 136353133035596)) (node (node (lf 33538930286613) (lf 999913477626265638) (lf 33538930286613) (lf 33538930286613)) (lf 139653010940110) (lf 3424599) (lf 918829988206706734))) (node (node (node (lf 13624270987) (lf 1022407286104293408) (lf 13624270987) (lf 13624270987)) (lf 8486466157489772093574) (lf 2056431) (lf 1089648)) (node (node (lf 2214797333) (lf 114358605185036) (lf 2214797333) (lf 2214797333)) (lf 131406606508239) (lf 8523817079) (lf 17046683692)) (node (node (lf 11879653541) (lf 118757322850326) (lf 11879653541) (lf 11879653541)) (lf 122610110881943) (lf 3195149) (lf 138552827412566)) (node (node (lf 31339772698647) (lf 108863999754296) (lf 31339772698647) (lf 31339772698647)) (lf 123709622460577) (lf 3473761) (lf 1117010363385823286)))) (node (node (node (node (lf 7158066364012550996100) (lf 1135030263882940512) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16980091067) (lf 127557845188696) (lf 16980091067) (lf 16980091067)) (lf 108203214782563297027211302) (lf 3408241)) (node (node (lf 1187857) (lf 1022431476434206768) (lf 1187857) (lf 1187857)) (lf 14564335817) (lf 7584211047) (lf 112159112134710)) (node (node (lf 1318945) (lf 108861181181966) (lf 1318945) (lf 1318945)) (lf 101553310987325458780586000) (lf 13872496543863466033208) (lf 138550545711156)) (node (node (lf 11142328842871013457934) (lf 103364830920736) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 12691900407449987383320) (lf 3522863) (lf 139654620758136))) (node (node (node (lf 1630343) (lf 9150621011627589025888) (lf 1630343) (lf 1630343)) (lf 12416589985) (lf 66527500754985) (lf 3219847)) (node (node (lf 11879456909) (lf 124809469624400) (lf 11879456909) (lf 11879456909)) (lf 12249124496039062568972) (lf 62129454063665) (lf 117656670470230)) (node (node (lf 55528894341157) (lf 999887088138846228) (lf 55528894341157) (lf 55528894341157)) (lf 1761491) (lf 208915598835772) (lf 15033909344)) (node (node (lf 11879702673) (lf 91270471270436) (lf 11879702673) (lf 11879702673)) (lf 15101305037) (lf 3342661) (lf 1144037459110920236))) (node (node (node (lf 1646725) (lf 124809334865934) (lf 1646725) (lf 1646725)) (lf 98530627489893313900199942) (lf 893003) (lf 11678031918)) (node (node (lf 810731505810817156) (lf 7674566187574735667212) (lf 810731505810817156) (lf 810731505810817156)) (lf 8707854107422429315212) (lf 2056419) (lf 138547391594608)) (node (node (lf 2751782949) (lf 90170020102166) (lf 2751782949) (lf 2751782949)) (lf 118761350267028) (lf 1148555360443678942) (lf 123159127523406)) (node (node (lf 93091568025196665124454420) (lf 101166881374256) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 193520556769360) (lf 3211609) (lf 9150593962542034059310))) (node (node (node (lf 9887797121270329483268) (lf 1022425977802244128) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 5436416071) (lf 1859755) (lf 16912449543)) (node (node (lf 5972959257) (lf 5534689832924518449166) (lf 5972959257) (lf 5972959257)) (lf 122609439662223) (lf 8523800679) (lf 112161863598126)) (node (node (lf 15637815465) (lf 127553416003606) (lf 15637815465) (lf 15637815465)) (lf 118211661586583) (lf 3178773) (lf 15033303136)) (node (node (lf 1515577) (lf 14765457464) (lf 1515577) (lf 1515577)) (lf 1013431976714698912) (lf 3391845) (lf 1117019159478976566))))) (node (node (node (node (node (lf 1204357) (lf 112162669199436) (lf 1204357) (lf 1204357)) (node (lf 11511308765289750265880) (lf 118759872987196) (lf 11511308765289750265880) (lf 11511308765289750265880)) (lf 1892579) (lf 3424615)) (node (node (lf 112159850864772) (lf 15235022880) (lf 112159850864772) (lf 112159850864772)) (lf 7047028805) (lf 1941613) (lf 112155286667269)) (node (node (lf 14563877015) (lf 6493974567954688507918) (lf 14563877015) (lf 14563877015)) (lf 8781650092566125297806) (lf 7986667575) (lf 136351119769646)) (node (node (lf 12550758539) (lf 6789149504627947126816) (lf 12550758539) (lf 12550758539)) (lf 8191327264458147414166) (lf 3162391) (lf 16643981412))) (node (node (node (lf 1155205) (lf 1035940071327170636) (lf 1155205) (lf 1155205)) (lf 2089147) (lf 9076870068535266394310) (lf 3391859)) (node (node (lf 2214731789) (lf 16845832248) (lf 2214731789) (lf 2214731789)) (lf 630859) (lf 7449927759) (lf 112162669371468)) (node (node (lf 15100813457) (lf 1044957168870948878) (lf 15100813457) (lf 15100813457)) (lf 123709085556937) (lf 136905708339416) (lf 14362001462)) (node (node (lf 97318524477583) (lf 108862389141536) (lf 97318524477583) (lf 97318524477583)) (lf 136904298930391) (lf 3424565) (lf 112155286749228))) (node (node (node (lf 335889) (lf 1144050653250650224) (lf 335889) (lf 335889)) (lf 13624729795) (lf 66528037642313) (lf 3473789)) (node (node (lf 10134659219) (lf 15235481688) (lf 10134659219) (lf 10134659219)) (lf 130306155323589) (lf 958563) (lf 1117015861816655968)) (node (node (lf 98967322140804) (lf 101165002326036) (lf 98967322140804) (lf 98967322140804)) (lf 14832836819) (lf 139104999932092) (lf 16912957564)) (node (node (lf 12148170915) (lf 999913477492047908) (lf 12148170915) (lf 12148170915)) (lf 123710025162959) (lf 3359055) (lf 102266258767918))) (node (node (node (lf 1646745) (lf 15234924564) (lf 1646745) (lf 1646745)) (lf 118211393151171) (lf 614443) (lf 1523719)) (node (node (lf 963853893275631750) (lf 7674593209172499939340) (lf 963853893275631750) (lf 963853893275631750)) (lf 12322920481182758551566) (lf 1126035161941164210) (lf 13690830892)) (node (node (lf 3825606697) (lf 6936804516513626652694) (lf 3825606697) (lf 3825606697)) (lf 48934106488855) (lf 3383707) (lf 138552290541646)) (node (node (lf 101716973625493) (lf 999913478297354288) (lf 101716973625493) (lf 101716973625493)) (lf 123710025212065) (lf 3391835) (lf 112162668904502)))) (node (node (node (node (lf 1204359) (lf 113262180827214) (lf 1204359) (lf 1204359)) (node (lf 16711622809) (lf 118760544075846) (lf 16711622809) (lf 16711622809)) (lf 107598678076773038304280644) (lf 3309929)) (node (node (lf 113809185431691) (lf 1022435873675477028) (lf 113809185431691) (lf 113809185431691)) (lf 13490512069) (lf 7584194605) (lf 138547391594540)) (node (node (lf 12416458905) (lf 90169483231246) (lf 12416458905) (lf 12416458905)) (lf 53331750412365) (lf 17114783975) (lf 12483723316)) (node (node (lf 33538393350157) (lf 6789194540624220913696) (lf 33538393350157) (lf 33538393350157)) (lf 9076798001593970114710) (lf 3309861) (lf 136354877866086))) (node (node (node (lf 122887) (lf 9150593980134220103758) (lf 122887) (lf 122887)) (lf 1548465) (lf 1908841) (lf 3252619)) (node (node (lf 5436088337) (lf 124809335308356) (lf 5436088337) (lf 5436088337)) (lf 13893198019) (lf 7449731119) (lf 136351925182584)) (node (node (lf 2886000675) (lf 6789077440436839301140) (lf 2886000675) (lf 2886000675)) (lf 941365585509941392) (lf 136904768684216) (lf 917558)) (node (node (lf 11745419407) (lf 114359947362336) (lf 11745419407) (lf 11745419407)) (lf 16711950553) (lf 3277113) (lf 138550948364332))) (node (node (node (lf 79791760605869320014184452) (lf 124809469067276) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 11953832472922519257092) (lf 136904835915945) (lf 3408255)) (node (node (lf 14161207443) (lf 15571116136) (lf 14161207443) (lf 14161207443)) (lf 130306155323533) (lf 974931) (lf 8926396516)) (node (node (lf 88858040197222780681601030) (lf 6789122477532624715798) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 14832787605) (lf 210015244697710) (lf 123158993305676)) (node (node (lf 837768498751226002) (lf 103365233573926) (lf 837768498751226002) (lf 837768498751226002)) (lf 1144037465621446862) (lf 3490127) (lf 102266259243054))) (node (node (node (lf 11476770955) (lf 124809334931478) (lf 11476770955) (lf 11476770955)) (lf 7896134315035445444742) (lf 1941707) (lf 819205)) (node (node (lf 2214797335) (lf 999902480764993548) (lf 2214797335) (lf 2214797335)) (lf 122609573945543) (lf 8389566565) (lf 917548)) (node (node (lf 11879653543) (lf 107762206408726) (lf 11879653543) (lf 11879653543)) (lf 119311441748119) (lf 3260681) (lf 126458199326806)) (node (node (lf 846776247694688404) (lf 14899609648) (lf 846776247694688404) (lf 846776247694688404)) (lf 123709890961617) (lf 3318163) (lf 1035940071326974006)))) (node (node (node (node (lf 1335443) (lf 1117010367815286870) (lf 1335443) (lf 1335443)) (node (lf 1548349) (lf 14899871824) (lf 1548349) (lf 1548349)) (lf 57731273252903) (lf 3539307)) (node (node (lf 7600842263877932630150) (lf 1022425978204897318) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 14027399365) (lf 8389500973) (lf 98964972896308)) (node (node (lf 270351) (lf 7674674275065304383502) (lf 270351) (lf 270351)) (lf 62128917192781) (lf 66527500640313) (lf 123157382692916)) (node (node (lf 26941189349391) (lf 7674674284960909033504) (lf 26941189349391) (lf 26941189349391)) (lf 66526963769369) (lf 3440943) (lf 16912449648))) (node (node (node (lf 1171591) (lf 1035951066443448416) (lf 1171591) (lf 1171591)) (lf 1450145) (lf 66528037642343) (lf 3449251)) (node (node (lf 11879456911) (lf 15235334214) (lf 11879456911) (lf 11879456911)) (lf 12249124497688531386436) (lf 17114718415) (lf 113258624057422)) (node (node (lf 12013854883) (lf 6789122476433113088020) (lf 12013854883) (lf 12013854883)) (lf 1728595) (lf 2072701) (lf 13691732044)) (node (node (lf 11215841098488869093392) (lf 1044957170078908448) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 9150593986187843141784) (lf 3195205) (lf 1144027563506122796))) (node (node (node (lf 1646727) (lf 1022413881966198798) (lf 1646727) (lf 1646727)) (lf 918844288368394372) (lf 1117020816129196200) (lf 136348368306183)) (node (node (lf 1243022086067363844) (lf 82472767504396) (lf 1243022086067363844) (lf 1243022086067363844)) (lf 8117504253868195217548) (lf 2023651) (lf 138547391594596)) (node (node (lf 1035923583082487942) (lf 87970996813846) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 14832672917) (lf 210015244697710) (lf 138552156323916)) (node (node (lf 31339638464533) (lf 118758396592166) (lf 31339638464533) (lf 31339638464533)) (lf 139652943757518) (lf 3473751) (lf 8486421103894734667822))) (node (node (node (lf 909820592747806859) (lf 1022408385615937568) (lf 909820592747806859) (lf 909820592747806859)) (lf 8486466157489704943750) (lf 1958091) (lf 16644087928)) (node (node (lf 3825410069) (lf 118756651761676) (lf 3825410069) (lf 3825410069)) (lf 122609573945487) (lf 8121147495) (lf 98967723868206)) (node (node (lf 12416524453) (lf 14765178902) (lf 12416524453) (lf 12416524453)) (lf 135804250415303) (lf 3244301) (lf 139652339056726)) (node (node (lf 11437512781245968695334) (lf 999913478834225208) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 1013431976714764496) (lf 3490145) (lf 123152013983798)))) (node (node (node (node (lf 106501) (lf 138550948364400) (lf 106501) (lf 106501)) (node (lf 139100906021045) (lf 1818844) (lf 139100906021045) (lf 139100906021045)) (lf 131407277777095) (lf 3457393)) (node (node (lf 1140973581) (lf 124809335144496) (lf 1140973581) (lf 1140973581)) (lf 15638077641) (lf 8523751535) (lf 117656670355510)) (node (node (lf 6509830169) (lf 999913476015652878) (lf 6509830169) (lf 6509830169)) (lf 123709085573325) (lf 136905775456473) (lf 139650057355316)) (node (node (lf 11142328842320922066958) (lf 7674728328156437577760) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 15101272279) (lf 3211569) (lf 139654889193596))) (node (node (node (lf 204807) (lf 1117015860944175200) (lf 204807) (lf 204807)) (lf 103366442483872) (lf 66528037642341) (lf 3375485)) (node (node (lf 14026940557) (lf 15235416144) (lf 14026940557) (lf 14026940557)) (lf 12249124497688531337228) (lf 13577312605488510992464) (lf 117656670568534)) (node (node (lf 88253503491431971867082756) (lf 87970862596116) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1728707) (lf 208915598770236) (lf 1523812)) (node (node (lf 97318457376912) (lf 96768029491236) (lf 97318457376912) (lf 97318457376912)) (lf 16980386013) (lf 3162439) (lf 139646433263660))) (node (node (node (lf 1253521) (lf 15234875406) (lf 1253521) (lf 1253521)) (lf 98531217821732469624815622) (lf 892971) (lf 12080685108)) (node (node (lf 1237015) (lf 999887087601975308) (lf 1237015) (lf 1237015)) (lf 8707854109071898083468) (lf 2056403) (lf 1135043454465704056)) (node (node (lf 3288670247) (lf 6789149499130388987926) (lf 3288670247) (lf 3288670247)) (lf 120960373522580) (lf 3162371) (lf 13825245262)) (node (node (lf 101716973740181) (lf 999902483180912688) (lf 101716973740181) (lf 101716973740181)) (lf 193520556769312) (lf 3227993) (lf 1035923579323858990))) (node (node (node (lf 112709673787531) (lf 1022431475360464928) (lf 112709673787531) (lf 112709673787531)) (lf 5973286983) (lf 2056395) (lf 17046741118)) (node (node (lf 5973155865) (lf 5903624714399380570126) (lf 5973155865) (lf 5973155865)) (lf 131406606491791) (lf 8523800663) (lf 123156980039726)) (node (node (lf 15637881001) (lf 6789140497428692369440) (lf 15637881001) (lf 15637881001)) (lf 122609976533143) (lf 3195157) (lf 138553498501216)) (node (node (lf 66524279136309) (lf 14899675192) (lf 66524279136309) (lf 66524279136309)) (lf 1013431976446263456) (lf 3424613) (lf 927853685907243084))))))
set_option maxRecDepth 524288 in
private def p17427 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x65e25781968c4300dc57b4593836a164a30fc503154d0dbe26c836e834b00ec0d24619894629c2301c23514a9103e201840e8833101420c413f804604fa128c02504a1093e012824e84a70094129407d803e01f203cc01f00f101ee00f807a81c700c4071414f8066053a06bc02101ad035601080d484bf00d412f425d806a0972130c03504c1106e202841a8b87190c2e145fd8c8617f22b9c64d0ae517e632686028b7718642dd45918c3216422bcc6190af1168630c85a08b7318bc2dc45d98bf2176230ac6210c29183e310861e8b7b18dc31a45a78c6e169a2d9c5b30b79178e2d985e28bdf17bc30745a38bde168a2c7c5ef0b1d16de31e85b6800718ec00144d58c5a135230bc62b09a915ce31284d488d3185c234404f8ae6013a2b8c571009d15ae2b5804e8ad315a4027441188061042209c4030825091e01e824695db00dc5764575807215d2320c5330c812bf605e808094d300f45344afb895629f217cc03d05f1297e0b68a5e94c305cc5304151807605420a9c03b02a5055601d815482b300ec0ac4273807a09ca13bc03d04ed09c601e827084df00f41374275807a09d22aec5330ab905060158140810b009c042424b8812092a06ec02901b9025e01b8096813700dc04d442d880e10b2073c03901cd03ae01c80ea81d300e40744099806e0262049c0370125025601b80948107009c0414087804e021a072c03901c910ae203842a8853101c2144427880e109a0a3c02b028d050e0158142828b00ac0a24257805a095a10ac5350429152e298854a8a8714c42a142eb806e0baa545c03b15152be6030845491cb063c0c588e48abf085c11f40038abe000a57bc09300e601d603a848495eb263408b891295e7045c4954af184e6102412484e6959311f40c3818509ce173e1a183450039155e4ce8a0507b6281a229c0f9004a2b22176c4ab05ce155c22985ce85d702e41768aec848f0bac123827095df135c2934aed80ea0252572cae5007a0e1a575c4a909fa155a574c2a5061e0b9a573c50d074614aa572c50d070e0e24124827095c70cf41ae4ae1820e04142954adf869a139a56ec983127a075c4cc4adb8762149a56cc20b03e12b5e51385fa95ab10142548505029a106a1b7c36f0a55169620185fb0b4a10440ed842f03fa14a22e6c6210b992b4e0e784e695832b040274ad1805200b41ae839107b92b3e28683a70a4d2b361d183848c0318843004acb875e0d722b6c62f0ada013a2ffc5ff0c6e19122efc62f0bbe0e720d2c1a502a5161e31d85868c4f190c31384d495932b1406a8ac78bba15fe31e857e958b0a141ce4ac3809e01e4560cab70ad52afe2ef862f157b16340914575820e0392065c0cb0ae916ae31b85aa957713cc314c6370c52135255cc62f0bbd2ade31e8574956b0a742934ab3876614aa558c39d0adf013c2b785e0955f02e40354aad822601aa555c3a30711175631b85d48c27128418884690c260b92554c5f90b9d182631086088b8f19342e3453d880a14f2553c25b08312a9614d806a95470aa4550c33907752a7e2b7804e8c27184c32185c88b6317bc2d84a9d86720daa54dc39f1535117e22f854e8c2b1854234464b81c225ea320c5110ab9179e12d8a108ac3158432045678622130a22fc64b0c9e159c2b0863f0bce117c22e853e94eb0a9c24a8a7495370cf41c445e58c9a17922fbc06300ce04a22b1c5630bed2a6624f8a48952f276c0fa897a952b0cfc1a0801c871b07342734387871a13641c34a93895a2922548c2b1055e0072547c4fd094a154220ec40508392a3620384b304da144c2164a8b880e102c0a946118ace184423445ed8bda114c5244a898ac617b2543c495150b2a1429c863f1483159c2f2864b14812a1615484ab098a13242a78a8386620eea540c6430bcd0cc619885e694ff181c3284a7d89fe153a2e2c6210b8929ee26086410c86187253cca270c35164e2478a710982164c326861a94ef13bc29c4a758c9e15842f3864b0ace18fc29c84c9077529ce24f855094db18fc2b3864b0a9d1676536864a8acb15942ce46078c6e181a538c181036a066a514ca2908d114f612d841c88bf0eec264853c832f117c23384c3032e0b9a537c5e514db193431f45998c4216620cfc19f0aae1664310865294d7081c02785af0adf18642b74a69848a09c2533c02b02da04c40a14a65807605bc0d28150819718f42c540c9819603242734a6389b613941c24a6188460a5452e4a5f8262050217cc2f9048e09ba52ec03b02aa006c1394a5b85220bbc1994a59807a0a540354a57937612f44d74a558466264a529c4070a66143c2734081804e0202528c16d007604c40aa4a4f834a055e01d816f02ad16fe31d85be949b0c9c0354a4b841a083c0354a498a02155a523c29f00d5291651d83dc86631584327432b8656018c1984a43861e0f8251bc40309e6124c51b41ef838a07ba520c4ab055228fe2a784cf077528f610581ea9477289c2f845478a62151a51cc4f1092e086429d45458a62151251bc13d082528d618783dc946718fc2b3864b0aa528c62f285e70ace158431f864f0a72116c2a74549893614c41e18548945f154c32785610bce0a9c24c8a2d09a20eea516c4ad03021544515c4690c9e28a63218612944f19343254a258a02154a229c5630ca91146228806908a5) (q (ReplayFast.packedGroup 6 0x305660a8652975b17545d64c1b8bfa18725ebcbd70ca1306621f84110c66146a60bc43f081d18ce2fe8632982b183c2604c138a021be2608c48b0a7129e653c854e981f122c606c4f10a71302e2458539181313bc3804c0794f212fa5a8c44f16a210b2602c32b066a02e4185451f8a3e139a09fc1d7027d148e08285231807033c0734c0180da02cc0404ba988d611dc16c42df88aa2ea422c42d785be11bc16b4bff85a60b0c24241858396061410a4bfd84f6090406a8bed049d2fee082817104210b1e163825697f3029c00f803117ef15ac55fc57f01a9011e026804b008e2afc1cc4309852a108c22a430386060c225fac3db143515ee12785b30af52fce03283b6943b017c1db46358c6a28725f8c2cd06690b06160833497df11ac23b82da97db16cc2c24beb82220eda5f4c4bd14452f9e034806106652f96292845694f7122c53d42cf81c22f344ba42c185820b3c2424be382ca008c01880f1153d2f860bf82a10a4a11625efc34909cd05b60b6815097bb0de40734bdb85de0dfc1374bd980da02cc04a4a7b94f614e2552c02d15492f5e2de851a97ab2a541ae4907815e0294483462d851e18b25e9c5bd0ca12f462808a96979f155451d83e0979b040c0744bcb846a27ca5e4c0b501312f1e0598086978b087c0e28bc38a8a11c410a45798af2160215ec2a705792efe54f85e107352d360e181f8945b06045cd43b989ea2a5a1c6cb8d071a0ee43a14847944a1cba1dcc3bf07a60f545df821d0a621cbc1e1854508da121c5a688470f322f0c26883b9044a1bbc516870497870eec1538752978312cc289826d084d2efe54486550e5e28943cc4b4d867a14345b483a315ce149c5a6829516652eee1508458974f04f42798410974712b42aa4af789ee18a2564c2210a89076e09e81da8c171424305438d871a1e5a234c56508d12a5e51985388a9b0e8c2a6438d871a1d0a2a6c33d0a1a2b9c1c484e7041e2bda1d4cac904290e3639783a9071a14043ca84e91746154a1c6c72f075215345d3838d152e2eec278871a9777140451883390ee12a5e397821b038a082c0f581e906a6036c5dd80e914a22a5c4ff4ba1874e2ee21d4cb8d0f310e3629a8ba1067a143457383a307520e241078407071a0392572c46507750ea657383a307522b925dec06d00392ede24b8538974f2e9c3cb4ba98a1610b25d3cb8d176e2ea41f1872f174e1e623efc4ad0fbd2e9e5d387429777142c5d74ba78ee20ce45dd871b174e2dbc3ca4bbb8672070c278846116120ef43a94ba7975e082c285852f0f1a10bc11284a50e0a2e9c5244bb98a1a2eba5dbc79717520f1c3b18ba9171a1e641de8a870ea52ed619e838a908f140427d8846976712ac5244bb18a122ebe105852a975b038412d836c975704040724ba98f2e2e341ea8ba107a5118628085e9151218a432a846114912bae5758ba794fe2b525d2c51308512e863978ba10f2a13a43cc8a251747193c2b08539092e1bba5d0cba10a6a1d0a5d0cae7074614345b4852716660ea602e83a88c6f12bc31b4b9f885e10a25cec5bd0a392e6e04684af03392e662b9863e95d302342578ae8972f13a458f4b9583861f8a5c9c0e10a0e2a725c8c2a9011a12bc1734b8f820e03a25c6c2270e852e2e0f881c7171305e40a04b8780c201940944b85867a0d6a5c1c05f06692e060e281ea96ff040c0724b7d8afe15aa5bdc1c509cd2dbe27a8b6e94ef124453b4b79830e2a52037c06f01012dde289826d067a0e7c1c24b75951219542a94b738a1e12c42ae4b71867213fc5b7c4e9146328c41dd845d08c629b6536853896db289c1dd84630a9d2dae217852696d3142c203826d067a2b9c1d18b4c96cf10bc12c842696cb167429d4b63896a109a5b0c13302852d7e122826e96172c7c1878b0b0c912c8e08a836a89ab176426a43c187822c8a5aec4b10a1e10b4213817308b12d6e2488a8496b30cf41ac4b57877e151a5aac13716a705cc0a84b51826e05425a7c0c903be03725a6c4e70716033459d4b4b849e2d262d9804e968f18841824b3d8bf218c22e9c5610ba50ea628683a900d2019c031833d15b6296414d8b3c968b2a045844b4383fa07a25a0ca8909a92cfe1d8852a967b0d741c580c701c928461798a10967704140724ae58a1a2b9408280e51673295400c8270966f049c5254b358a4e2cce0bf8454966313ac219851a965f05fc22b460b875e149a174c2a90672182c55485d905d2046c1b64b2d877e0d6a595c10b01b9169609e85a49653032406e4b27960a26e22d1c5710b4606e2317c62f1445033e06680cf09cd2c9607185870ad10eae28683ab0a552c8e24d8542964312e40dec5090ab906ee0de81bb00d5179e13a85e6963f125429c4b1d89d22c6e24a8b09163329bc29c4b1781720262320c4b70c812c5624d83c30a852c4e06081289623045c1f04b0f86e20eda586c3bf043a151a585c56307b92c2619c8b07854e0eea582c11512f52c0e1878a14960305f422a4aff85520eea57bc0cd01c92a9e1388a718032039252ac387070a0d140724a0f82ea050a4ebc17d08ad193608c89b88c87142431ec4b70ab90da62e585d506d118ee05b80988c6f060430a430388ee0c0a31ac9d7082e283a317c9ff0a2e286a316c24504e518ae21985188c4b0a9c30a45a589e61692309c2a50c25) (ReplayFast.packedGroup 6 0x5bc0d2456d89361bea059c0b30ad900fe017803e96bf0a3c5af42478522091a534c28f14d1297e0158a5e993b143c4ef4c5b83923272556c0f918b505ee0bd8aac994705f422c45bb81e609041b382530b760e6a650c0bf010d15b60368bd90976024a000c0250b7215b4000824e8197032c0914c9f96ba11420a9c17d02a5107e061817d037d0bc620f82f104e132760e3801c9937006c0a0416d826205b264cc2f701720cb2612c49518492dee29a8b7a992f071c0e48a90992b02dc31042b7854a0ada649c4d90a550dbe1c3850d06de0e12648c29104e1323e29984b90aba135c2424a1d80c62872646c4a30339152e238854a8e0b13c43824c8b838a086c51e4c89862a02344904c8789b2149a642c0ed01a9039e1bf80e697ab2f5406b4c83813e01ea640c02505062a7a41cc8390f1931fe14882f304dd31f617e8bd8958f0354563839a958302ac5608c7297ab160c2d88208801f00440078007002e2f5263dc41502a9178600880808097013402585e098f3108c0aa4c77852a09ca63ac0bb010131ce05582b500f531c60bf806a98df162c0914c6d853a0fd41db4c6b8a1a142c1394c6981ea03525fbc02117ed319e01080f905122fda622c27b0482097412785b70b81190618182ab06022fbc25d8c4483570f3432041a3834606ac2424c6583ae035a631c06500ce108c22b4c618536116262fc3e702513176083837501cd316e06a8ac70731316617d8aec98af0bf41374c55867a0e8c1ae4a47851e0bf45af41538186291a04bc1a702a6004c04b4871804a0a1454f460586ce21c22fec4110bfa1812629c1d501ee035a628c431105931262c080d4988f02cc622c06d01252fee54f85170b5e08225f8c0a700f12de605880a310b5020e05c806d059a020a1a0c3410ad5213605380af1099079e0f3856e94a30a4c528486390c6233a533c48916f1218e203886314ce040621b843f0f05010e08080428adf102c2b74839886610dc41c4bdd89ae1384203840907160e241778270956b233c46385171149299e203878d08661e1252ec2f717b117be2f7857094a3101c204837104e5248e46388bf07b6221a48ec29704ad24060fa886890c7101c430c7870f2a10c43c74699817e2fc232bc4d7053e2ad22b7c1770285148e43d887503ae218a212c06700ca11521c1c0c306650df624f826589ea154201fc031007e241209bc56f073100fe430885f006a00cc48e8913026e108c212803f0a4e14a41bc8522807f00fc019891317f6246442f8861006a247409b8425019e108c4958a67121e099449185170d3231140eb80dd12010996019891310be218401a891d026e10940678382826f00cc4898035123a218442f826502aa005c09b837d14ba039a1c1c10717b90996019891314a2243c01a891d00d20194132892306f209cc00c80e684cb00cc4898171123205cc4958065007e0e4428b852f0d32075c4808043818e037201fc035123a31440198913006a247401f8265020a041c52e89191246108c28b892a807f074401f826501b6010c48085dd068315fc06b426584ca00cc4898035123a218442f8656808700fc0218103020e24344918c47073909961328035123a0a4c147806706ba0cf41a080e684cb019c01a891d10c2217c06382651232077c1c14265806a2474149806900ce018c13245e18732094c2ddc5bb0bc1195e0738019019e109413942658066244c01a891d10c2217c1328155002e04dc1c1c37d01cd09964918033122600d448e803910c2217c2118425189224ac067851701ce195c132806a86fb0df41c184e698a30dfc4944a5d80ce019452e4c4f82e20552626c0c7189704040734c49884610942934c47806a24741ec83db124224a41488bdb06fe0064073805f14b5311608081051202075c48c4c17821203724efc42d16a6109a4e1c4eb182d23be47789c3031a277a5cecb9d0ca1310e1d18bb8987b101c2898b65867a139a518c4ff067228c2382cb650a9d126e24d87048c3f101430f4a6f8a7229bc57f45738386141c2b94c13862a0aa4250848b0a72191c32485cd0ac62c4658882e6981709b45e086ff071e10b42ba8173002e054224dc49b1885302612c830d06012af608280e894db17e431f470b8c8e183c25f47038656285a37fc26d0a260e1237cc56d1579126e24d86ff187a1c24245849f187a1c2460486f90e03140453646fd887e146224dcc13093e153c329864f0caa183c2b0856318161c243858707043a1514243849b0e021bf418b83dd097e0e4421784310a4e142c381470b893e153c327856118161c2410e8545044e1c2c61e86ff090e126c37e8701062e2de2621c2270e1531063198410987f02a40db8079156e167a61ecb57043a1bea61dc3cb16e530e61e58642986f05e40a34c35838615ca619c35906c213641a08b2b0a55309e1df8c26867f136419f852718630a6c12b4c2f84b62bec32985cd05c930b612682b698572bfc54486490a7d3026604870b044e1bea614c4cb098a13242d585d503f20dac0fe83910a55309e11085469813302426284c9160e2a2432a8a730e09309615382b69847127c2468317097d30266118c090e11308e58a86fc9843126c5644b79893e13d421f8c070aa12d0e272818516f2085209dc6530ca218042de84110a3604ec5a14c1f89b607a260ec48b0a7d))) (q (q (ReplayFast.packedGroup 6 0x1e5244ac31b14d51c2e26b84070e1614a20d2c4070816069243dc87b120221da442c87d10ee105c442488b9116233a446c4070816313a206c8ad081a2232445c89b082e22da425c8cf11621034449445388a6219a421c40708a121064258879031a21d241fc27d17ed20f626b852a9077222c206889485bf0a8416f4831912622840c68850905f224c45281d710cd206e20387f980c62be23f2c4bd11411f7620589068f77224420688ae8e1714ac1508b008d970a8422a46c9853a0cca363c33d073e2cb2362c7930f3a10dc3cc46b9853a2aba35bc48b150918ae4da8a1907b62852314c3a30a4d17be24a84e9086e1c2c58f45d59502158458384c9163d17461528c2e8acf13dc315453d89560992265caf31375112e149829d060110ae00c826e882705c40a843a98d721adc00e436d97560e221b5c4db14c50afe26885d085730a4413942a38a0614f2007c00f10350a1e0da8566833f0afc22e82b8811318045d3400f9a521fe411287dd001e20f40a684ad0f76210c32985990c3220fa007c8410ff2140411287dd095a1eec0c081850d961b1c41d84030926210c32986510c0218542d585d5054602243f281c5075208544188479033e0a1c4ef842b09b2003a143c16d02a205c40f4400f90821fe407081c5042a061c3dd883b0926061436586c7085e2e240f481fd03f2134c265836b081e0e44126824b001e00720cfc8410ff202243f281c50d8e1b2c1d4883101c208943ee84ad108619442ea850104b20ce41b64089844a1f7425688430ca6166430086510f7620ec20187f90a02070c2798ba70c5210bc044819f0a260ce4418419f844a1f743dd8429107e12cc516882e811320ec27987bb0926210411287dd095a210c3298601027a104c5d382870ff2070c32885ab0b32105428081850d921b140a48151033e18640fd81f702b6022422580f10bdd067e3fc8501044a1f7425687bb030205240cf484394921fe2420c21b0fca087442087bb147218fc5138227044a347c4214d2b92da046448d4d29844e210a29ec4a70a79349e48c896b0232266a65ac4a1196934962b08b1e9a47120c16a4cb5887e32d25b6c5e516d93486112849a97a713d41be8bd30df9347e3ee8a930ff12e8e3298ba299fb127c2aa4c0b886233f2536c4b31815099e133838e8837122c20d8a6d0a712f5e27a8bd69a3b0ebc2954d1b896e0c0268cc3011a2f0a4c1394b19892a133c2628b19160d34561d78bb098e30a7c6384d13854e2a0a54bc4ef09222a5a688c2a909562a0a687c35117512aae19e8aaa9a1b0f4c1804d0b81d2039428680ce9a13160406b4d07810a061c10a4b4196120ce45a04b77878e2dda5d3c493174d2f961508be4827713ac09d4d0581ea2fda681c46b0a8933162878cc49a03019c6804319815a0c62680c05f065d33fe2508315097d33f624e84be99f7033c0724567891a159a65bc4a1062a32da66fc51319bd33e6122825699ef13445834cf5862e12342614cf3893e12fa678c4e90e0133be14086f899db0d6c1af83ad04ad33ae23b82dc958f13b456346fd89d61bf2674c29906bd0cc61988cd099cf09341af4ce5873e0f1c1fb4ce387260f72670ca6906b9299e18b8a6699bf09b41c74a6594ca08fa516c1b514592d360ff8b4c8b2710dc0a6859299bb167453b4bef88d62fbc16e82970665336e02f81be9733100c5cc8a76998f08646634b67854a12fc5b382e4865b0a7c1964701893e1c02572c6450c7e18a42f28ae499b3053420d4cd7886e106266ac49f14f9334e2038451119d30560da8c148ba30aa42e84cd18956153a667c43f106d025e0b78096999b02d404a4ccb940e283428b89f299931444273497584da144c25989de8753144c1d4441d829a10721c3c9b3022a25d2198c33115fd0d0e1c48387068609c2663c08d123530d627d8c34998b12c42134cc38c1e17d2660c51107092bde2028af6997f142c21345d1895e1852233c03b007a10b2231c14d0c31067608b83bb08ce067220dc49d086e13dc20d43198632029c2618463057509462e885b904a1146e21b84f70a3532f60a4859295a7006400d8ad2856f0c4415b4cbb894232d265cc06700ca116265bc489087e12fa65ac311097d306e60d84be83371664307819b098205245cf45678942159a59ec14d167916a62d481f89833122460c4cb3817a021a2a5c54b042932c625184c0995f142c21445f98bf2186a5a3c47908fa120c5a34a6394c615d41c74c9d802a025259ec4f7093a10dc20d8b3d0a350ba6253825b05d21072541ca7d06722a0a5cdc01d007a3272526c329149911a6154846917352f5e5eb837c982b127c244837d087e3052656c43315a932ae279843f158d18ce24984f3087e2b1c3198ba6995310fc65445fd891210c42fe8ca699532b1c5e9837c994f10c456a4ac783fe13ec28d42c1817e0b02184c17306110ea629a83a88e03122c380434981f22b1a19fc349067d2d4626d8b5095e300f45784613891a184a2ddc27f0b752fe60778bf89757031c5d54c2f895630ba2c9c4a30b2532762588c9c98cb03dc6324097816e025a09fc165027d2f960bf8be4966313dc5984ca585ee2c5a163c29f058d0bc614a82f098db0444636400f81b2003a63cc17318f1270e24489c28c3f129c30f4bdb85222f6a483c17502811bee0588906834b) (ReplayFast.packedGroup 6 0xbee17f82fb090919c61ba8b8e820b041407280e90702033a16dc2dd05b60a5c199c0b9066519b60c788ae8cd700145254665800a31c232fc5f7076d094e120827b04a519661418025015e03ec2b542f385e60252314c0a7015e23d22ffc33d0a1a2b322f8c535038a30f20f7c06300c2115a0edc4a10c1e17341888b6682f70a9425082e481971434314405b862e2c242f285f119c5001e0e181ff000d01660658bf0805b10bc21885270a161d02015c00500d605ec0be852880530014061815302f614a2013c495181900264f088eb032226fa003c4f303b5001600282270cc9001633f8659005a00240028029000e19c409e80270cd500a634b81b50d050016004865f00b2001402d81bf005200ac4df894503ae07644ee822d13c100260f78009005a1ab43428c150d55002600381ef00121aba003c0070bfe001402c802b00b606fc4df4007800e1b7401681b50d1d17fe003868f0bfe1a6c09e86d68cd700ac4e2821d0cc9009e013802b11c9197658384cf145d17fe00381ef0d6100b6002865c800f00b4335863f144e001c2ff8a72805b19ac31f8a27000e3354549869f0cd618fc5138007005200b462a837d0d4519ae53b86708c0b0c5c50a45ff800a00a401684f509fe1a5462a8690800f1a3400381ef0d59001e24b80050d4214043498697095a001a0f7c0290056086c0f745f3838614b22d1ca730b3b1674608440d893e130215cca390bfe28da004c0290056168a002c0050011002e0188aae800f08643824005800e002c206802d000a00a462a869f14ee1a9458a869d054e2a0c24f86a08017002c3278a8114ee19ec0028b15005a00a462a866b161219b20dbc4ef163d01765b6863e801728942064007800e10342808a32800f0014016802918aa18fc513840d0d3e3354350400580ba0ae400385f3000a002c2064007836e18142f98007081a2dc435e843f0d7d001e02e80070be51816014802d0c0901760db805b00ba116420685f3000a00a41df86c7054e19d424f867715061af233bc43f144117ce00281b7081a00a401685f30d82181619e839f06b917ce3ca85e1893e344a0dbc1b7000b001411286a68b3f00c459242b9844a1ac20dbc009036e103415c859f07222f4c361459f881a00a401682a709ea0d7419b8b7507750ea651a8a3b0a790ae6112840d001206dc53386ac836f0014359840d001e0a9c3ca849f062e2a0c360833d15a217cc2f88a81144e2c1c0b1c4cf14e501f631f8a2706f9002e27a8029005a13a45cb86450c7e16f42f2851907220d7419b8b06801308943554005881a2c5403e8163000a001e36b843f0db90016206807d02c606dc2068007000a002400582b9087e124454283a88573103435a82b9150906de0b1842f16e206dc35e86cf178210dc36641b7885e10fc21986bf17821e320b1c42f162a1b4c36f84ef02c622b436c8bc114621b020b1cb150dbe1b4c5ad86ba80fb19dc02d805d08b219d401589c9004e23ec58a867b081a127c159819309d229ec0c680a902c606dc2cf8ab700f90d2e1a582dc8b47088456c452d88062aea26ac33909aa2e4a206c2290cfd0e664bf81d913290e3e26c835e86970aac19942b98922125c345428f84e20e3a145c28f19f109de25e828b0b4508ee31e8b7304e906960528c8082130d2c27340498a021c82022c049008a300465082cd021208dc13b4109913e028c42e4049808a0124458824d08f611b416a8bc71176029442e4049809209dc04e88b1049a13841ae811107e204a2024c277008a02740d285e10212138c205804901ba0ae4483823b03d1069613b8045034a012411e82b996f2215c052889c834b011404e85e08093009c205840912010116428804507320124054883b10f2027442488b1049a13841ae404980920e6442682b91076101c467840d034a08f44348881110a21f41b3876e881b01241cc883b109e069426b88cf0a5a213415c87dd156a101c3fd87fd0fea1034302484f834a08dc43d484d89ae1384426838a809301244284399808a027453182779076221a022c8511076011402483f507de220a024c0ab117d011642880ab09ae1384022838b07120f1c61788be808b214441d8277109e0124022886907e621ba024c88107e6230a022c3d90152027c41d8045009222c442d885510f221f446781a704820d9c442825f0b7e176c1cc485b87e6232a427c851015620ec43f88bb07ce22f213bc851013e02ac2038409057209dc42d82fd117921361488bdc90930424094483b9076029c54580a1109221340d48ca5109d20ee0508bbd10bd1036458824d081a105c41d4c2f880e10246484bbd80da2a2a467c29f119d0976120825c951702b445048b191622a2c1a888ca965b029c6348b018af201ea57ec281153d2a9606b857f18dd23162bf8c68916b05fc552486d81fa03bc4364897806a00cc44b4605918a181445a4af387ea29aa545c8b115e60a6c26b840715152be60c68c3e95172a2c4214af395de218a557c0ed17ed2a2e599852a919f101c58047e5919e1f9445f4a6b8182298e088812894332eac1c54901806e2ef240bc10d053a0eda2c8c741102e096c408420788da150a0a7c0f103ea053c10385910b5d0ae62038409057122de05a8128834f05bc0d38a8a915f02a403c406d80da2bf20a7c16103ea053a456c4330862)) (q (ReplayFast.packedGroup 6 0x1a1c243849b054e12b40c086250bd6194c51f402d80361a1c37682250b2a126c253872a80371cfc00d802d0dca1a1c2a284870a6204f427984030e921d0c114856d0e4206d425181810bfa070c2d284690e821cec5b48738805b1b9400d868716ae1cfc39e8743062e33f41e7802d0ca51976375865d0ddd1a265b58cf28cbb0c5c1e7401b80361b8400d870f0d0e006c2ca82250db22a2432e86f68d0f006c2a48b570293052438843cf948a33f2099c1330289098e286826d04c62cd20d2c325064601aa0a7cbf5142d04ae485893d1306268c4cc8add014a069200dc20b0a8e151423686d309b607ac1a9852f0a16307c0bc8455184e17dc00d40d9862e0c3c3b1401b8416151c2a2846d0da6136c0f583530a5e142c60f817908aa0a7c5c48ae7003631dc09580d91896297c2848c2708de11ac28a823f09aa064c68683cf160a053a30cc77d0e9e0c443ae414f92aa262c0a789988b4b141c5a044d580c601a40df44198a1a2aaa207c8ef11ca27ba121c9d513ee271c3d1897083ef0094011801f11c5052626a86530292070c3d387e70c02087411285450fe21f2423587ed0f5210643f7414989aa194c30486510b4a1ec43da87ab0b2a1e9c376850109e614b40a4850b081d05262ca87a70a0208742a2848708d61ed4376849f0ca216ac329860f0c12180430c81fd03f207dc0a482430852103e3d98ca7044a1e82121c6ed0d0e1ed4344842f17c2103c26084bf0486057c058831b0f8203cc5a547c1846a04544d94619843a151424387b50b2a127c32a85630ca6183c2958529072210bc26081b3047e04741ef45a58c3213542d287530ca216ac32985990c021f043a087ef0b2a14044138225174e1f5c21781b5030214a4646860303fa04640fc47c189aa1d4c32985990c0210643e087ed08c61f0e11287d48f83135432986010ea61064402461989aa193c540850d0c32200419c87b68c33136c30bc21d1785169626a86510b56194c300850b0b4a201c4148595043a2e9c2a287f1085e11ac294842903fa05240fb45a5891e142c26a86530b4a20142ca821d093e151423582250faa06d40c0819a8b4b142c26a86510b56194c2cc8601144e16945d38217085e1514294846b03fa10a40a486190c2e07dc3f382250f9107de28081f68c2f165440682290f9513560e887c30f821f142ca880d100e20140d5840309e6200419c87b90fce141c26a8617005b0e44300802d174d169624985a48f8b154c2808cfd0fe11f063e088210f8a2ecc3f547c58b2a200a3e0c7c30f821f142ca880d04521f2c40383150b3728b42cd8aa917211f162558cfd0aa214043f847c190461f043ff47c38f6a1eac3e0ccfd0b2916be1168ae6834b0a0c0b280f7041216bc64081a517c600d448147bf8032006c0e747bd8bd62c223dcc7e703861f823dbc3bb054e1cda3d1c12d029d0bae0d682eb090918e6126833706b1087e0e2821f0a9518c632a8563148518460e381408a3325cc5e689ae8953026c04c801300c2054220cc431174d0d9627c86070b7a2bdc20c83650a311076254841c8b2b2f1411385950e3d17ee0ff84fb0a3916561138735044e1bd4318821d0c7213cc2018545090e11ac2a48227027a08943cc875909360a9c0c084a30bfa184451487930bf61652346c7a302a116565d385950a161a323d4c50b0c0216645d3868d8d1a2e7a3d1c17102e614a2346c1490c3118c63188639844e1e2a318c6390c62089c3ce84fb03fe04f434687988c73089c39a4631844e1f143188b0d0f7918c611387a9044e1efc113821d044a06143e187a303fe13cc201843f195618c459e863906721f0430787b912ea32dc3db47df80ce2e0a3eec973056a235a3b7c17902fe07b2382c59d19a91b7e674835a8dbb129424f87de8c27007c0548a9e880b101412d86128d9b128418a86cc8af731cc15a857a84ef05a413b46d98caa1b5e67e88468da714c41058baf0a520d1c1a98b8b09cd1b3e14f83348d9b0f7466184be8d8f06d465846ab80361aac125419f803e00940cf46c3894a29f2360c3af0d7f142429546bd91ae23dc1b388f28d470a5c197461f8d46187a2afc1b30abd1abe107820d0d5e1af420046b98a4a08fa0cfc317033d129e2808a2e857b007c012849505790da6281825b094e0aa419c836905c9001600286b88d7b001452646bb800a2e6a35ac005192d1ace0028c5a82a700140a946b1800a2d0a2e7c0050b9d06ee00281ba8d5f001459b46ad800a2a42355c00515291a9e0028a58803b001400e406b800a01aa0c6c8f1031a2712347c4e119ce22c2318cac70d1e18c2352c53319911a8e53f8afa8c4f100c27981c30c4d0c6624683188cbf044432f4059814e01620a7c161029d0dae272836a8d43122465a469389de2e62240c4810d2505ee188817a834b00bc0d2469f820604a234ec10318bd106e274841a85e702e4179425d84f6097234dc03112f51a5e23b8bee8d2b13fc591469388e22d1a167c363059d1a462898a6c8d1f13b461a468d89d6306215bc4ed195101ee24682b680030ad4000857700f51a2e10c871e81130224329468592ee1a0e4928119136919fe4bb811b124919ee08a89768cef0df456b89c2801b014400680808ceb0cf41d1835a8c9b11ac2378304862703f407d851c81170a94189808b05cd0bfe494864d12f5) (ReplayFast.packedGroup 6 0x14cc1398621012611bc00a844b1a2e1b82156c2ad00ed11ee0e28d0688db2d7c5ae42d588da11ec16a47c988da11ec16e47c783d6184630881f086970d2c16b4113822608423e2c06917e51ad635a87a883c304240f087a88c5b18b41c747c182fa16ba370c4b7180a346a0a7ca51029d197621f8437104d186632e86e081b3186406c83150e951efe08088608f6b0a4c13a47b397be0b5a3d4c10d16511bf624486fc80eb101c0308173012a026425a80748dfb13ac62086fc87330e6449a893703a624e23d3c021004a007c46a414382862d843d346ab8d561ea2370c6e1125a03c449b47b18542116464f8065088115c62b889268d5702b435547a98d5602c405488dc80470084011801f11a5111e08a897886970a741a5427386060a4c139444185262c3a21cc441088e10e442247a388e2348a157c16702be261a124c1ef0a1e12c4124842c81af321406b4273896e0c1c18182af04e5076601887a281af076406b465d81ea19720a2c133028a1e9e20584e68317062c37647a582ca075c0c147a3806a00cc4b041d98f4625640ec896687330e640ea81d713011e8e0ea81d712b51e8648a811b12c91dbe4c989150232259237dc993022a25921a0c0210681147e0b5851e8def02ac05788e08cb31964007457b850615ea370c0f701ea03b44a7444391462284273443b8892110c21d88448b5f00dc2d746d38da6045c08a88fc8da724b408d88fe8d571aac05380af11d11aae46c80ab13211a4e486811b12ad1a0e490811912e5197607d80ef125d196621b8cce8c9b03d4552463185420eda1a5c34b066916b63b78a5308ad0d7e0b3818284df26bc08a897281f303d407c418381ee2f5203ac18300ea06c2124cb5f04de09241af458f92fa04644954571823225e207cc0f901da254a2a1c0ef01fa24c2291c03515f9147e1468bfa817f02fc19a451d8afe19621bcc29306f2041c1db448785062b0219fc283048215ea18ec46d08f60b620f1c1e309cd0be64e6815f13b90b8e5f6825284070e4c5c941f9840607e4079851c84a3057c0b3895e8487245417189e4831b05940b389be80030a0c0004009801223940c64189838a1d0c0e282f90e7a09443a282430e8e308456486e50e6e1cfc2438a670e9208a42b684a3036a06040c442f9838a090c613874684a3071412180dd0e8d090e0e2873f038a1c8412187490a022a5a121c1c504861ce4114856d04761b92121c1c503561cec0e287210a0e0ce40e086930e7d08ee24b8181055212bc11d86150bd6191c57f84c9176d08ee26884c714dd08e6355801c840f18c429e41f787f60fdc0e7c10f018219920ccc33d07420d720c4c317054e130c30e8a8119ee28a2002c0370009053e23d84730609052664d8c30827f02d462b82fd193904e612b82b3165904b61418251063904ae0328cda81bf004c0e740dd8036088458a80dd077e0ebc32e851f067e14bc1ad82391656100400c891c81bb006c0a7850901ba08b429440dd8036087439e8b1501be1fe404380dc81bf0624095814f0ab61424369852b167e08a400d8221043a14c420380df0a820d1c2738b5102720be424240df803606240958231162a053c28486d3167e081c10e81490dc20c5c3418c990259037600d8221162a053c28486d3186e147c0fb8189025608c4117855b15662cfc1038229043a14c43fc84550d9e056c0b9823b0332024c00880dd01be18842a08149025a0c5c370412d822a26aa06fc03101be22c4022813f01de04b443286f7116504b6096889a827f148c43d88410f4904b6458828301be011401880ef112615c40968867114a20c42c7813e833314c400d821d044206240a785090da62cfc11d8b150ff21b3c09583d10a5619340cc83530a8508ee57887bf04e506660a785090da62cfc00d8221162a11540b9815b0ff21b3c61b851f03ee08c411782070452087428a823b04862bd437d8031033203c40fa88950e5d06664ee81991231090e3e38af503ea045446d898f15f225fa11dc23b0f8e090c0fa89891282274c47389d104f62fe2121c9970232245a11dc1150b5904ae00d8221162a053c28486d3186e2acc59f851f040e037c11481890a2a14c45b981bd0c8608ec11782310ff21154239832b013205cc594812b123e279c4ea8199048504ae582812a8b5b24244c481991321081e0a785090312006c1108531045a08c42948ab30a5603a42d68353040e2ca22d6c96b186e25743d0851512ae24cc0b281d7041223142d647a181ee03ec49646f784f62fda370c72f01c220520a7c18907a6006c10e8b1504621cf44dc8b0501d22e3c3ef814e8da708b400d46878a021b8a32ec3bf075e30ca28fcb150036088410e853118620cfc00c865d0a3e0efc1d78d1d06b6142c21280dc8cbb1484253451f8cba06241e9801b162a30c410e8019044214c419f84a70a16109406e829b08aa018419a824d11621efc28f8c3704621c3c56e814f0e79052600d82210291197658a833f0036088410e85310a12129a2fec289073916be05b806a8b4b24fc08a893289e7266c4fd83db13f1129e1268c3111622b4a0c4c5af003504e609c8189039f00440e7402d807605cc035401b80361654016854508e2085426d86870a8a121c37786e3093e2d5c524865d0dd6194c1c883170c1e1a22016c02d0806151400d82250b2a)))) (q (q (q (ReplayFast.packedGroup 6 0x3474094401b971e006c011802b001208a45b984510a660ef450e865f01ae0264049863d096e0aac00a84d70c42345c165830080570024114802302ae060c01583fd063e2c5a015c1570306008c00d800916e611441148a1d00560264049855d055600541c7844b00ad060e0ab801b00122dcc22880d682af002400d8b7308a231b411b882081af1efc0e8402b896e1a5a011cb8f001208a400d8b730a66071c31e84b709b6135c0ef802b046608bc0ab81eb047202dc64a809308de0054009844b1a2e275c37083d9030606fc507815b0046035c05388f881af0e6403f870c8047008c30c85a501ae16042bf85230b16048c4d3402b8012006c11481c70c7a00ac099814f064a08e4049801509b233b211cc00916e6006c11481c703be0bfa015c00916e6006c11481c703be089c31e84d709b2136c10483fd16e60efc1d6824917ca16b40154209943a1f2a0efc4b718da09cc05a8093002a0ac468c41c7838e077c0f0c00910760bfa0efc237038f00245b982290036071c0ef81ef01321fe20efc1c7001208a41248b1705fd07462b889b6838f00245b9801b037b31b432f83f108a220820d8c2eb0c41060e22389b6829f0a743ef4139815202ac4f44133853a0fbc3ef410d891612343ab406f87de0caa030c0f501f6251a014c61904a200a200dc009037a2dcc32187b50a1214cc1d983af003601bc086806109ca11dc23c846b02720d4416c824b0d920014099413988ee11e423582dd0d2e0b6c12a813380a20ab4359410d8012190c0de801b0a66142403783b308e62c84113810d046a300c06f809b05fd043600483af003614240de864300c20ec45b984550a5101860308be70fdd01be2398bdf00dd006e00d83af01ba0f1200dc009075e190c195801a821334ac4ce40c58b1e26ea040c7b30b1e1dbc25e868280df139c1a387c08037036450a4009803600241e583eb07d20f8c037835505ae2f6462687f880ff266c4ab81f5131901be00483cb07d601bc5ec8b8f0ff101be00d800907d20f8c1e583eb05ae2d7c14c83af04aa11b464f80578f7e23ec4dd8139129900f63fd89ca805326944708993055e121a004c01b07a212dc29985590012015c014810d102e0d541a98441029e300416b40298012287400d83d1096e14cc014829d0306002400d83d100520bdc14e83b7020e197c15986d30d26045459688d68057088c11f40298012197c3e28a1d0c6100262ac801b07a20aac25b853300120d4c01482ef05ee0c8401588cb076201bc160402b86a60d541d983b106961f242388b2903be032408482ad0a52071c11c802d00aa0b7a014c35306aa0ecc1d882ab096e14cc16b82d50f46300459481df019204241828529038e00f45308081005606c403f40098766156400d83d100120bdc190812900522e3c114820b0a520314099418380de0b3434782c08267082c20f823e818b0ecc105812903a2145411786d30ede0d7c69340298766006c1e88009064204a41d88559044e031401486690cd500a611f86690051031658a82228013156400d83d100122e3c062820b0a5204cc5c58a3c826700245c78229095204ca040c061089e0bec040407f8d4e115403f82690d7504ce00d83d100122e3c062822f0416156429481d10452145425b8533063a071c34687f905fa0b7c0ad81d90d5618642d28341030609bc13e89f4818b089c1148559162a088c254822704520ec4299831d01be04cc0628093016e08fc2928248818b0aac25b8515060a00f406282330a520c2430c87a50b4a035c2c185b11a4e07840b081d50411031611f80c50cd500261d98559003614cc0948b87046e08d4113823101760c743088b6100121b923f8c8fb129a2cb44dd47ef9a1e1a5a3f5c0ef01f625aa3e0c46b19d51e964de89430f4a27323d8c20b03d11a0e34187ea8953311c3fc41e19236046c4b6401b89520f8c00d8823143a1f140f08631971e1ec41248229037d078625483e30cbe006e25483e303c2006c1e244a983c218c441187c107960fac1d684a9171e08a431d86848ab71d5c1888766895308fc2ac855b04522af412487f9165e026c254801518ae10b23e0c7ef0c630ebc1d883b30a121fc43188233171e1a143e085288c63078411f8525171e18c441047f182522f3405a867e8c63326434241df9652077c084402b817a00aa17dc0151a2d09263d9811504de1bec25e897c83c308bc12487f1104614cc17d83e31042210c2ac81e085f71fc44118249021a18c41a98820849308bc124405780ae014c1db424984921fc41f187c5143a208c2998801108215041e884b710520bec0d6862090532e3c3fc82490fe20f8c2fb8828908309241f183c4907706a431d4249845e0922414c3eb17d5208e14e83e90fbf1f7c1db42498fe2208c1ec83cb07d60fa41d68229045a2e3c30c824917b21fe2124cb8f0d561fe404c84a904921ecc08a81230b1615fc634893290471fc43f7c65f0fdd208650a89ed097a28823fcc7f90d250cd614e833484a31e9c08a825111ae121c4b74801880e1b2c3f247fb80661e9c47589e313ba058424347f9822e045448247f1875e037411883c50fdf2e3c33dc67b13691fae4a8811b12111f5e227806a8f67295c4c9431d8f660d1c1a8831d09cd1ece34787b28d6b01bc5ff414f829e0c1435a81088fab2dec3d447cb896e) (ReplayFast.packedGroup 6 0x11653a8b1914e500ce27d81f8805f00bc4318843005f00cc017804507ea02f40298051025102f6022802f15e620f40178045018202f414e866a817b00bc0878045018219945774045919600cc01783f1008a044426b8529103604a2022c02f047a02f2019c4d70a5608d4017c02f0e1608cc017c02f047e082c01780330a4a01142b78142808b00bc11f80bf008a0b34019852502b902f629287e5017a22c4126884b0f09050e458824d1152227c46488910f76062a05fc8cb028600cc26b8529008a0a741f780bf02bb02f40ae404580660e8c20384090066345c0a184d7008a14a20a1c02f0d7200ca017c8cb00660d4c26b8143005e0d1c0a184d70a5205dc019402f8286135c294803302f200ba0bbc17702f3101c0bc86ca805f050c01981a7080e10241d18d17005e22c444388bf1126219c45281650a3a31920d3c14302ef145426b84e109c6110c43388a5105e0d7a0aec8b1049a0d020a1c407081200cc1d18d170a4a050c458824d111a222c4258782808b00cc29284070fca1e34446888a806700cc41e402f805e069c44b4033808a00cc491847d09c608b4182414389ae138426e817703ca050a0a0c37f01d102f62058177028100ce41e8033008b135c20385270cae2cca019c4d70a560d2c14183d90416079c28a88b1004a101c2058043008a02f4627803302ba220443a82eb10ed057628a88b1004a048c37c858d15722b14447815d11310d2e28a83d9069502f643680bc805f00d40178858850722c4141828511710d2e4588453118d0d1e4678528860b085439e40bd910203cc4344033806600c44354087817a0c140434341909620c4376433585ee0caa17cc26f05120e1a0c3c18705f10cc60608a5a8423019c0348210860f0b3419542b180460c5c158425f98aa0a2c2ff417f82fe097c22c412d934e04b44d24199852e0662156c33d060d099e1c5828b06b107be1b987a881f313d428081ee81eb03d407c412d848204b200ec01d0b9e099a0f7c4fd0ff903e607c82ad01e624b2016c02d084607ba190c32113520a144cf432185120a0c4d0431d85122ac2185c44d0fad0c2619e8ce119810c1e021835307110c1605e86b486030f1430242fb86722b92160c4ed0bf50226044837c80bb0b0419c805c85e713a438242c18582117a059c48901650b7627f82dc8553060415482f3099e13445158cd085e70aa457f83310bd6133431b42eb82ba2ac2174c4b5197d0b7e21f86fc85bb13d428087f484af2c5412b835c83e7146c0f9836485b717e425f42d9896632ba16bc4db0a550b5628582d3896a076e24681da859313a42ce837c858714d43ea42c188b614fa158c00f0cb220e2157c41314c90ab607a80f912750a660108b7d18a5061e0b08167139500b614a8c63005901de0c380768427059c61f40d1830a084c0c380d100390a3e4f788f91296282c4ff8c530af219b213ec1a9045509de179801518fd030e06186ce84e714842734089887e0222077c0fb01de25a2134cadb09b20d6212fc0670421095627f85010e4d094607f851e84931b742aa4239975e136c51e4147892e051a104c2190e1d07fe27483b880e330040428ca100e20c1a0d1c7f905ee0f520c1c4f509da28940ff8b9c828f1244376407595da068a01ec429051d00a611780290746101c3df8cd2805308c41d2814700520e8c228824904aa1fe2014c14717c2094411c818306a20e940a382a107460d4c014825f0a62150422c820900ea1fe2014c6190f4e0a840f7802d04de00f4593837103b200a212fc25f078a060a12fc3a3028e11440c1835104722ea412881470746097c0b98bba84bf144c2168371164d08e61d18239028d09461bd83a306f20dd419e88cd04d10786120827b04bd051e11883a303c2051c19a832b01722f041284269819e0dac27342518f7e132a0a3c3a5028e09261ba837b119a33ea0a3c1e1053a060c1d1869906a60acc0a3825105fe0dc41ea8b5d049109465e082498f7e1fc20a3c249028d078611881e08307060c1d18251170e2eea12acc4717b206bc5464251943e0dd433d418384a20dd41d281831626035a0c1c821074609441ba8183028f051c5e087bf144509464108251074a2c4a128c821164e1a14124c2f7028d08265dd820908a108e62288bbb17ce08260b98a8c83c309241ba80d6800302ac00041df891e1b1a0e8c48b19fd071e28182e881c703b407140f581ea150a0a4c1790291066e251819a837b12bc23441ad816209da0d0c49d0bdd060e4928117136904664c689630232244a0abc47508fe0c2a0a7c5010e19051e05c86c8826702ac58040d7942e2fa44f740b398361042011c65d0045026653c84c28103122424786ec80af1f1c0a3402b960a26d2011cc5110550026004835301ad006e105823e80132e3c00d80090046015c015809905a60b0c0408c4705fd026600d8cb300ad00ae00d8057017a00245b9802b0166026431e40b380ae008c41d8684805700ac00d8057004600240f080b319420ff2059c63d09ae2dcc0a78229041102060d08c8e80af008c00d802b01ae015c004853301022f640598c470c7a06b426b8bff178d02060048b7308a2020206bc009143d026604c82c9071d0266316864080af0b34099402b8012190c00d8bd90ff2008e11b802300122dcc0de4023803608d428480bb0222)) (q (ReplayFast.packedGroup 6 0x158c2ec83df022a2a72077c4e5069e07aa06dc39f01b60024586874281b70efc2a38b15075e0e7c1c88b0d0e92088406d87450e8603d42f080ee81eb1ba438a876d027a0b7a077cbd30ea1036e16e877709f21e72045c08b0e8d026e1f18002810f0ebc001406594aa0a446488a710685006e27d8b4c80070efc077801b00060f94593808707ca08a45938065162e2dcc1de80da80cb2dcc19181ab157a03a403284570c5e1d12043c3e516e6142461c808701360ca4193866b01ea0dba04dcd01013503d6138810d00322cea077c2270035036e68082ff17560c24074409b975603a407281991671021e55e80e9084a14ba025c2a50b8a30b2019c79b09ea1d1c176808d1a41006e1de801b0f3e000c1f283d90066036c3cd84f50f2e1d5c4dc837d164e0454329865117561ccc2e2860f0b56252c18c8b4d0c9900ce0c5879680370ef400d800307ca012c3a480db0065012e3a480f504aa012c106820f034a03ba025c52f085e026c3a1401b80060f9400d89b9044a045c58b892880370c3400d810516ee052c3ac87990f3a06843c9401b864a0c8c00d804b0cd614bc2958255085e142c04d878d0ea61dc439784a50bda2c2200dc28300360ab2017c02f010d078e01781ee838700bc16141b1805e078a0d3c02f180505ee01781b082f300bc3524177805e2dea0a9c02f165105260178b64819f00bc06740c9805e0322097c02f090904b601784e6821b0eac5534105805e14d42a640db88322eac12f401b841614bc0fc821b0036036c0a940df8dea28e438f4003877a000a04dc48b093e29cc329864f0c1e1584260855f1839019e572853a8007019c11c800300ce043404d83ff0e8e0f2c5af834d0412037c3a681f30ee5037e1e580df163a1cda06fc12d0ec9026e01780670d8214cc00183ff020a142456f810d18722ec411480df013504b6097878f0e620ce42f48503175904361138066806700cc39b4067821a019c0bc8746821b019c001812d07fe0f1c0fd8749021a1d5c3b3879706222302086c1490ea604340d3412d80ce04b43a44149808a0e32096c12d0e85019e033814907fd052e01987530e4633c43aa4033808a00ca0a4c14902ee052c1e3876702f61d5a0a5c14902ee0f1c112814b093612b40ff86f105521d920bbc79f04e61e620a4c28301eb03d43ab87750f360ce45838a890caa0df43cb40f58506012e16e829d0096193c53940ef81de03d422e848b15061dc207aca85034e1d8a033c3ff00060d3429a81ed06ae052415680670eae1dd4399871d067203840e18b070bd22a24230865518522924547850b093e1e32033c003069a14d40f6835702920ab40fd83d9071a00bc28a853502ee03d410b8d0b020a03ac112806700be2b8416b801918d6120410a42ad8eee1d6439a871f0a0e0ce458481c30bd214b43c5418b893e062a14ec7950f2e2dc43b8404b8ac22a040978b9700950a0e3bb879f0eb22c743ce423987920ffa104c50f0962294c2168cc504522d520fdc34d03da0f5a04dc09b0ff107b6017850d15ce0414145838a8293082c2978baf0416136c0a481ec83f3086c11c41f3963a1cea0e3c14d038d05ee379849900b2089438441798e92052c0ff87448297125c24a86e6825f1d54584877281170824372405989560aa2025c75916e21d32019c7950f322dc45438b6f14ea1dc43b18337151e0f1c37f878c800705e402c814b00060ffc1e583c90ece156c3ba8aa30bd617341148b910e11000e3cd879f093e062c1be8653093e04343ab82a70c9e2a041dd84d10c4a0cec26984c90ca216f42d5860f0b9a171454184f50cf219f41ec87330066012c14e8319022a048c0fd8589025e000a025c6790cfa1d5c08683d9078e1d9c2ad86a100f605ec0458cbb135e284c0258cee8297052c1ff83cb079207cc2748c110c7e17940fc874b15461d320fcc4e91822191c2e682a7163a07e43ad41f38eaa1d943b98311161217ac2e68b9104521c1a0a5c3d904e607cc2748c110c7e289c0a5837d0eb1052e0f984e9182218fc51385e516120a0c0a580450e69052e0f984e9182218fc2f28b090c8e171415e82a70c8a16f42d5860f0e02052c14ec321077626c44d189ad06762ab42bd893d11be2eac5e382fe82971d2434084fb054e0c6418981150776048c5a684d30676162438f81fb000617c40a5879285070df43bb427383e613a460886470c7e1734513837d0eb20a9c58e8777078e1da40fcc4a1062226bc08b82e683e71d54022879c83cf13a460886450b7a127421b81f30835079626d82ad15c5016602c8179871a0ffa02cc179069e067402c41a7950a01143a5419d8a661424305810b0d8101660bc834f07b20ffc02c8acf0a1a2b9c0858889022a2eac439405980b21d24096c49f034d01661eb82e1189a079424f818b02ee1fe41c3826f178e0bf411285550936193c2b08c11099229dc54086530b321bdc24f80450e9a04b435e80fd033a063c02c41e58f3e1d643bb873516360384278896f0e3e1f7410d847a821700bc0858b4f04e5069e39b8d130e75062e3ab8d130ee905e601783ff1596136426f8d1d020a14541ec80f581ea09bc1c385fd0bba15fc06a85a480eb00bc05b807482ef307431f8a2714e6335428080450fd1057624e8cd6828720ec3fc40ef893e12ac3b140bf805e041205ec0fd01dd) (ReplayFast.packedGroup 6 0x70e4ef82af085205fc14a8ca3047d001628983cd04da00140e18a5483930f341b6417b878e0e1205cc0b902f50016136800482170fc4043409b8a1a032c19e8ae7021619d2006c00d013503de00680f68233003408c40c5801a0312033c00d00cd052e006814a800700340014087801a021a0e3c00d039d06ee006830a803b003400e40d1801a03420aec00d03ed04a600686ae820f0034358406b801a06ea029c00d0d590146006806a8073127421b815d181212fa01bc3530a8d00360298051001a04a4083400d820e00341f38037007219fa0b9c3eb07e2287a04cc49f013103c6522854e80bf03c402f4157836a005a006c0370072003408d897a820f00dc0e340918a0a1072002cbc105422a340b985130966119c19e8cdf020e01ac002830301221a42002c33d19be041c5e08a8d02e600140ab807e838732e45e041b38a0e0bea0d1c59908c5066625082a506220b9a0b1c4ab011a066204dc3e70135036e2f5865302c60eea014c029161a00a41e0802901b6068c3a140db877e036c5ac833d0a6207b20d1c74500520f241df80db16b209343a486770e7d00a60c180290786037400d81390e8a1d0c3a4837d0ca6183c39b8c23087e1cfa014c547003600a45c28bab027208c40d1862a8053151c0c180290e85060e1138617039607140c183c307aa03742ca822512ea04e41c68cfd0f7e194c3078c230eaa1c8c38882b70ea1060e0c1821d0a95060e10f853109b6072c10e854903062eac0f1833d04cd060e10f83d5067a19d41ad83910b2a08944ba8249027215b4329860f03661cbc38d81830f2906ce3df81df18461b9a09dc1c3143104e639e80dd162a1d3c375849900361e04007821d0e521df43bc813902761c5a067cb7f179a1444067407f80fe0dec5c7418d874600220c3c21b038a1ec209cc0dd0c66003a07bc3b10dbe0d8464388b5192503ae0818bab01ca07240f5403b85c60352006c00d00762464116803b1232234448d8233002e063c32d403b807600e40d9866080bf05840fa859e802f017c4c9801712ca03ac3d0823513ba03c44f780b5006217dc118884914c6300404e89e1128a27ac47589e9027207540108251051227c414c8187031a06bc0988b52818f031c59d409d85ee0cca00bc0eb002e27a4060869e802f08c45d589450206047407589e10c06277407b8c530afa16fc0728bcd002e0d8c4f7837f06ea27944f5803504fe2e1c09485f7013a02d40eb829904c231ec0c341d785c2090c4f780e706fe10aa0aac58d040a177a075c0eb00be264a075c9ef07ce27b204ac2ef16bd017e08e86fb13de07e404a837f13ca0e041b1805f022e245459d80eb03ae27ac13f803502aa0484682415593d609fc55640eb93ba056c0c3816b031a04c40aa81af13e210844ef409581d6017e0fc89eb0022031c08b891503de025417b82fd13d227941ed803504122af4074894513d6017c04981af030e319a104c9eb0512031c0fd8944812b045c48a80c7128a00440fc89eb012a017c05c89e907b60a2407481fb86c62ab20fcc67113dd07be04e80af012a0bdc4f441d7975625120cdcbe303ae34220c0c181036a066a0ecc4a3086e0b6c66c41c780721fe20dec4bb096a29a20d9c91303ea24120a1c3c5142905061d383c907f504661e4839f018901fe067857480cf06ac1e5806680ab089c02a872080cf00240624055846608bc114822700fe046402a80670c76050c573814082871f3c3d687e3198e203a033c1ab02821eb440a87e3172a086424b850709e20ce403341418a12050202ac07f01ba14241198227103e01540d5814080ab01fc06e8227046e08a402a812b103e1ebc24787d30302050c40e84d50c760e0c644881282871f4c0d98c390c76204c0a180c5029b0e9c0044143811a0f240748819037a03844294141801214aa08cc07f0466089c5d88ae700121d0a05ecbab0ff101fe0fc8229044e06cc0a08a4f0e8201fc05e40c580060fea05ec9db029a1f443e784e9086e127453d407f844e05043a08a4f046e08a411984d513ae01fc0d5863b028619c41bf820880ff089c0fc8237045208cc0a08a4f0ab21354062812b0e8203a41db807f017a071c08c8c47194a0bf42d7826f070e0be431481d902b60f6c35486f8823304643a041c78c760462062c9d70e820f241e581fb0c7609d40f781c7001203120e3c1c70e8108261048634823304640a687d10f9e079c3e6420995ea132c20b814d13ea145c3e841fb8a660f2406780ea838f1f3c40781c7102907be3a087d10b2220440a6808d1221031669380c50a2e18d20a0c237045208bc119850f09622dcc0f7812b03f6143c2588b73085a05043fc41fb94ca005c07287f883f3006c0f9c2270e8d07be31d80b701260bf400989de80ab08a40288055037d069e57081a6834b0cf40bc419985ce17345d1418b80122ec20a5c00307f104ee21f84f5038a04ec1be41498a1a052200dc18b0296143c114856d0962089c06e87450e861c8439d86e5091e06d40c0801b0e7230ec39e83930336175c5c9401b844e1b940a5818b0e761c84070874301ba1d14114856d16e60b8451685970b56006c3878c2707a1062e0a582290ada2dcc11381ab07921d0c39c873d062a166c372414b844e1d041138721044e1d0c37280dd0e8a164c086c2290ad90416187836881eb))) (q (q (ReplayFast.packedGroup 6 0x49c0374023801a008c00783af05660f5c19e8b5903da14d43a44023801e0ebc01382b30046007433a8b590a1a0ebc573828b018e2ed2011c00f075e00940358027091a01943ba8afb0ba2194c3c8860f0a161a22007c00d00d60a9425080270046003c1c883a30086012c3b58afb0ba2058c329877b05aa15b2025c0f1098a2c2a021c2a5094212343c08777020a01f458583dd0d9a1e4c12c84c70bea10bc2858b630c2a17343078070801f008c006802500d6009c03b807d04b201ec3bb850d176a2ee424682b30e3e010c607800f0096191a03ec2a50942123417285c90b8e170c2b0861b057614fc261818f0de901ee12d879300f6191c0db878a80f7142c250848d0c1e2dac25f407780460196543806a80470094006806b004e1e7c01e86790cfa145415284a1091a008c0b18c23098615b421781690e66140454c80f10ca62f3c14685cd0242047c1728bbf04b217441748790801f0f141b0400d801a00940f9400d801e063401382b3001a1c0c360860b02ba08d4001400d801e06340358027091a0194305842f1976187454085c300190196012802705660cac0a1400d854a003461286390775003e03b80250f360194035802700fa15b4007877300f62d142e4407b89720a9425082e504b61e3c287807a801f0acc1e4832b001e0f14581407d80fa1dcc1e4800f15d217542e4407d854a1284246807d0f1e101412d82e50b96171c303861b05460654261407d8a1e12c403dc1db0f7901de086807709d201ac04681991a4a172203bc06b011a06642e3861b004a01ac14386f280cb0acc032832b00ed0196035802700ca0024114856d011a03145e4892880cb08a42b68b730a220e7c08c8125179202340328920804b006c06e8025002a1d12012c02516ae01ea00ec01d001a285a03dc02700d614dc01e807b00d614dc01e8cb70c360a9401386230ac6171c2508b1080f70a94250848d0f1619bc33984f50a7a0ea4103865301320e541cb80ad0b8a1734307807b05ca308c1298449169101de0138a16804b037403584a1004e087411087450dca1c3c012873e80e3065c2b6406f865e1a8c14f8268803b0cac037801c80d71ce403580150ecd01ae03587650a6e009c159807106561d745cb86490ac60f841ee811d07220f14315407180e201ac3b284e900ee0f2458d875a80e301c403bc0450ed101c60358765004e12341148b730ada1d840ec872480d701ac3b4807100ee2e8438984f10e021c9203bc06b0ed2127c689875a80d70acc035832b0eba181429b83c480d701dc035814d16e60cf40ce830880ef01ac01382b3001201c403b83f707f60304197829f0c1501de04383f3142d01c6035802705661c0a035c537056601143b4818d00d61d6c1e4832b06021d72035cb1b09e22ec438940278622009c3b482270e71009e0358311004e1d942748b1f0622009c03e8764804f0c440358071004e18fc5138a990e49009e013871280e30c442f0875b05662e8406c406b8622017e3b380150e71014e3b38bc10f2100f609c877e805f00bc17a8306805313a401484f9072614e401bc0f50c9100a6248878a804b13b421f813d0165008e520861a803b0fcc0014015803a03742ca8b0d093e005401e821d0a92009400780290912008c18b87548047127c01b8825004620b460386c2806f127c1538a8301b620d43078c0a805320cc689882a804b165424f803d06fa194c30780250102040425f4025843a03745868015044e0f4c01e84510a920ac45114015807a03742ca80f906c608742a48b0d003a127c00a800f0a9e194c32a85c50c1e158c0148025001e308c3f9882d15d608943ec4025801e10ec01182b1087210c40cf83e107ba1b6c012402981f2127c2a786550ac6194c30786d10daa20ac67a831718460f3c0b483e10872009608f8121177d005606e8595161a007424f803d01f200542a786530c12009441b87f719b208943ed402581ba165407c849f0a9e194c307821d0a92009461187ed104e2bac3e14025886e1e0a00ac01d091210fc27580dd0b2a2c3424f8015007a03e4228821d17a6153c33b8bd70ca6093401282850c1e2b8c25f840d175602c40c2822502b20d8c0c1897900be276200ec03d01ba165407c87850f1a089406e87950b2a129439785510ca61824656856c802b14c403f8015043a136c1bb833d006e08742a5821506a2120c12580d0802b14c419e812d039a0054014836a802b14c41b8807f002a08dc5934015843a152419e8531025a0dc40e681cb02ee01fc06e803d08a22c3400a801d0656051404280d7081e1bba00ac21d0a920cf4298812d06e207340e5807f07422c3400a827100a6340c0388077011e298c593403d843a041c01e806b02fa05bc089406b820e00f4298833d0a2604b40e685f1043a152458680dd044e01ac0b8835915c6079409d826d07a905c6289828b03860e2c09580e480d714c4083833d0a2604b40e5803d043a03741d083a5177601ac0a881139a062e9201ec531020e0cf4289812d039a072c2f8821d161a03742a2846b022608fc1128b7f170e17dc4ef89750306054422c826b0079044e289833d042205fc5958ba5084e05c4135811304ad041e5e2810683870a2c6308b62820f08740c2854508d611c410e8549161a03740838225042a136c0e689df0516070c32f8c1706b9) (ReplayFast.packedGroup 6 0xb2019c2270e1d00c63ab800d0f2d00be1118020804b0f94012402d80c603da013c4eb0acd008e29980ce8043022c000401981ca03a41a280cd02f1004e1e48032801708d429540018002002c01f899c80170004455800b1236029404f80a3140a23c44f08a0b07da00bc504400b9802000447880ab140a282c17b83ed0bee0cca000c00112da011c4a480ed01aa0064503800112da002c5028289008e252407680210062160454f801313e6066c0b0816b138a273c50681311711004e000896d0062011c4a4802101da0064503800b140a0a242c08a9f00260d9c5018363004e155c11e801702d2057c03740138032281c013800b140a0a242ab800112da011c4a480ed00622fdc009857d0b0a161c2f180e3073608045e54013800225b40238c851291002e505800b0002042401383d900260cc450140138046002c01383d90032281c000896d008e2524076803104fe2fdc03b80c10026280400c8a07000225b41b3827f008e2524076834917fa00ec1598445065a2832011c00b00020064503896d0046280c1b382e1008e25240168109018203b40188bf70026280412e8abf0b8100b600c8a0704fe280c011c2ef1415002e0058a0a80270a5c026400b804e0f6400c8a07001609e4144809d1409002e01380190082280c0218a050aae02d400c8a07000225b41b38047129203b4010803100460b8460088f1005a002c034829b009628340498013009e15a42df8151006a0982027c07b00e1002e02389490002002c4b64023816a00044b6804712922f245ec88f10046012c005c00b009b056c038810f00a1012e0c9800112da011c4a480ed004200c414d8a0d035a06a44f040438032281c000896d07b20bdc5ec809d11e20a5c14f804e808300044b68065004e0bf41ec80b518fa333462c88f1179201cc0208291013901064558a05141200b40de812f05a20a2a016c00112da011c4a480ed14020ad40254027805a0064503800112da011c4a480ed11562ab406a8289050a0a3413f806b0afa28145008a0d14060b1c2c382f101c6009c4e781f513e602e40e38108805b0064503800112da011c4a480ed00620d8c5058367140603542c0802d18ce21c40208a04805b00044b68047129203b406a85850bc6006450383671406282c1b1804d073a145403a899d008627cc6658161005a273a021c043141a01ee0b4823d13c1010e000896d052a04fc08d891a8033010c00c8a0b000225b4032807d00f62814000896d008e252407680310236246c6238bc9046e08d447882fd002e27cc0558a0302ce20fa03ec00112da01f4088811b116e246a03ec07b140a0004084800112da011c4a4899d015e064c076803101aa16042bf85a10b16048c0d481af002e273c0af8d05063606e203dc07514d6267203ac001022a25b2037ca0d14c2273a023ca0b0086011c021800112da046c42480b51235011e1f38a0880870004032896c80830254500403f814e01d44784035882e273a000c001141500661f88a08800319c40008019006a23c4054823713c1006600c88f1006b000401f8a08803302044f98a0701fe0004081803514060dfc03d80e7189a00644a48bdb140a012c15a8a0100de01c45fb4035810227cc50380ff04fe007c01a8041153e160406a8bab129101060408070807f02ec34e4023867e2802000c043157a267400083d90ce2155c50488ab022e246c012823e8003010c55e80831406010c4ce807d13e603ec0118a0700f600fc17e8a4704ee2f646268a01140a23c40238041000100fe0418a030046281c03d899d008601f401f8c4d008d008e0418a030526010c4ce811718ba008c48d40838ce2010c6268a0704fe267401a804300fa2af4023c949008e281a038c9f302ca01c2023c99d004203f437c89f3133a03f409181550c99010e4ce807d06c60dd41bf8a07140603f401a827f175625240108081010623c40218047026d01c603889c48087281c13f8035133a03f445583d90aae28240468025010a246c15982c5190628042bb85b9008502364ce8a0713e6252407e801702ce184c624408593e625240108a0701862834665816b177d020e5d5837506fe280c4ce80830aae297408b891a81072524503827f03f5020645580be80fb02bc05380a1140a23c452e891a80f70a240358bdb140901de48d81171339013e079836714022834140801f006201dc4f0807d04a616ec2da85b30b7e078412e8415082e10f417089cf00f6013a03ec031141a28041b380f300ee27841c88281003e01f42df85db0736332c2228569014e08f44ce407d80ee2784140801f03c2097420a8417086610d417089cf177e01ee04b809f123501de140801f015205a42b58569177e16dc2df82530866078203ac0af014228245028083123501c64f9816114be273a037c035007e291c501406b84fe0a1450182451401019608a899c809704cc06a4043848209ec127403d81be1e7a019c5111535009e12282f1058e31e42118135048e04ba012c335194a0bdc16580748047006462b400f8e7a003c394877d007a1c042778778803b10bc65e400f844e1e02006c02700d60094006800f003a2a1c013806b004a0034007801d0f3a13a458f8b1b0342191c3bb87930c1e144c37a828705a615b200ec79f054a00ca007c0270566003c00e800f0566008c1d783fb07ee)) (q (ReplayFast.packedGroup 6 0x162c55b80790322270402a8bab002a2e040c28a0e802b09f4009c1171231003e0308bab0fd5002e00586e8801b00ec02e400b8dde17840134009988600ba002c005001e00540048087001600f43a485330a12069c33d400b80a2001400780150012021c00d873902821d0c35b87488013002400a8051000a003c085801b0e721d0c35b8749046a1afa004c015000a003c3a1800d0e92142401080090015003600d8015000a003c3a1800d0026049c0928739046a00d43a0802d07d6008c297850d085e187c39d402d802a0014007802d076a0c9c1fb40358a1606ec294402d80361ce400a8741004614342f3873a804700540028d1d001d006e002800f002a0ebc002800f002a008c39d801b0a2a199c331802d023a049411b82350e4203a4070896b0a32005c16780ff02ce02c418e4023803600140078015074e14341e3800b0295006e002800f002a30e43a48051063e1d0c0228736802b01443a1801b0e8600543a480230e7600140078051008a00d400940238e8600543a4874505e6014200ac743000a003c1e581ab00ce1c8439d80230c9500163a1804700921d1400a803d0e920144245803f1822191c00280370e7500163078609096e0f34002874109ee00e2024c745002a00f43a4805105561cdc02d83170e7606840028740808f1cfc0288a770c7e100c01f803d0e92005402383cd0e76002419c8bb1006615cc3904047802a00f43218748807f00f43a4805109d213c43a280330312069401f4015807a1d24028873900921d14027804709921d0c0c68014809f01442458742808f1ce40238050802b005461540498e720144274804798261d0a01ec7430e7e014427780490b45006e39c86b70e92006c114856d036a1b9201dc04f086e014c01d80508037015400b4019800e287a009c7e700262034512880519ba011a009c7e7100e004c4048047007a200c27480190e9a30440f3863f0e82179461d801a807b004c40480190e9a011c27487e70f56080c2e98bb680372a8c3ff40198032004c4044019900e00641e480210036031200cc047091613a428a8803182614e43ff8647045218242b680050e8233643f34013900e004c40182290ada019402387e109e2303c01e87ff03561d343f387b90365004e023814d00262ec400c4065831a2ec200cc18d0a1214cc26483370032032c21784a716b20d740648c17010e200c60886470c1e07440e487fe80330ce43a640138fce01944068d150d821f843dc81fd041e0064009874d100a141c07086270b5101963f383af00ca1d3419e8ba115ce14343f080690ffe098c0bd40698a02334432885f31009019666a864f15021eda031c97b023624a2020c18f0425005600a8040805f00540174031802a00c202ec0150f35016600a86f280a700543994051802a1d1a027c0150f21013600a8796809700543cf4047802a202a021c0a91585008600a8013044e08c411a80eb004100de27484f9072600dc608403d9822191c30785cd09160c545378197057d009e01386e6803b2a3400e8bc0806b0ef418f8ce480370e7c0044007800e005658a80150e6e00543a18035003600f4007849f008610fc611861b144e0992021c0150e7d00f600d8035161a309c01987430e7e0224372401b803616543a44035802a03743a24007800e0f12016c003080100a65d7802c804f009c37a82270dc9009e3768b150de613bc37786870b45001e0238027006a001c29a80430dea00a439a82250416086c6458187007a15b407781b10c1a142c2b2879908c61e4a01ec027008e1cd401a80070a6a010c37a8029044a082c10d8c8b030e15b407781b10a161e643c98ca70f1500a61de800f0f3a13a45db86470c1208942b6873500521ddc2f887930d8a2b52003c043006613c401383c3008e00f431f85e5000e1ddc19c8aa108ca15cc39a4007804e011c01a804300661bd434583c3007a001c3ce86450b4e13c429a814903821e2c15c813d049a07740698c54800f19142d3878b000e1cd2023c2270069010e1e18035004e089c3cf40419762022a01fc18b0e8500d63728027007e15b401a80550e9100fe1148748806b055c3a14027804e00fc01a86e5092e010439f4035807e009c01a814700821bb201dcaeb1a4100d6013803f092e0104542850100761d7c021876d146200d427882170066061c0c2822502da2e242b682d915261e0c3c281a30ca5010e19e850d02ee00cc27885a30f0901062778bd0807f00ec013803f0ada1c8429a86e304761c9439584ef14ee28c431f8727144e052454781cb12ea1cb201fc2250e4100ee013803b0e620b24397403b804e00ec37882c90ddd00ee013849717a207fc2778786804f0f0c3a3822507861bcc36b86530ada12b4013879b00761dd46888a830ece11743998599007e1e4428584b303021e5a01fc4630f2d00ee1e186f3004e1e6c3a386d70ca6182430082b306c60cf4286873302ee00cc3c48493146e2e9c02c842f188a0244029402787861d1c1de800f00761dd439983c30dae19442de86530c12009c01f8ad5158e1e442f88032807f0f0c36b86510b7a10bc28b878909262cc402c8052804f0b0401985f10f22009c3c4403b8db217642b1833907261a541ef403589fe0172019c0330e3e053c38d80330e3e1c3c00a871d0b4613bc38c402d877a3474107812902a6) (ReplayFast.packedGroup 4 0x2600040028227044a15b40078017036a002c37a40018002001c02280090ada000c0134009844a0012003c005044e1bd4112856d000706d400140018002089c0024001801a002429a800d0002001c04d400d801a012a000c04b00020036028805d001a13d402c80111a4100061d3850d000200140188535005100061e380008023154c329801d0b3228b402f4003801e005a000c00300022eac11b823504622dfc0088c75051d000600182310002018c001823513fe000c11b8017002a03fc001869b02ce006400f818f0082010c0c9828904fe2f245088a168033300447c4015800600640b98a1a8007233400c80c5000601fc0154003964e006403f800280272e343cc872f009a2894327856114ee1e12007c00f002605d411782331756015a009c00f02ea005400980b7037d00560d48013846e1fe2007c015001e08dc0098985045e00040e980328027003c11780010026074c0198015845e08cc0f481c500aa08ac0d4822f046608dc05e81f08027004c0d48117121d004e0958117121e02dc0498011022a03944ae400f8466003c4768237133601b4009400f8466229c11b899b001e00544ff867109e627f40128012801f08cc11b800f002b25ac08a899a801f08cc1178001046e266c053800f0246)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17427 : (runProg 6 (evenMask 217) (s17427,get4 s17427 0) p17427).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z352 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z353 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h13 h15 h45 h46 h47 h64 h78 h79 h86 h91 h95 h96 h106 h109 h114 h120 h122 h128
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u14 := (R u45 (R u15 (R u13 Z603 13) 15) 45)
  have u9 := (R u45 (R u15 (R u13 Z612 13) 15) 45)
  have u5 := (R u45 (R u15 (R u13 Z614 13) 15) 45)
  have u29 := (R u45 (R u15 (R u13 Z615 13) 15) 45)
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s17427 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z5523 u29 29),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1403,(R (R Z7747 u64 64) u128 128),Z1403,Z1403⟩,(R Z2506 u128 128),Z3780⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z6330,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,(R u4 Z1828 4),(R u117 Z2750 117),(R (R Z4047 u14 14) u78 78)⟩,⟨⟨(R u68 Z574 68),(R (R Z6900 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,Z2024,(R u57 Z3012 57),(R (R (R Z4778 u14 14) u78 78) u114 114)⟩,⟨⟨(R u53 Z1027 53),Z7401,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2234,Z3417,(R (R Z4888 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z5656,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u96 Z1539 96),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u96 Z1539 96),(R u96 Z1539 96)⟩,Z2646,Z3830⟩,⟨⟨(R u4 Z339 4),(R (R Z6490 u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,(R u68 Z1864 68),(R u53 Z2809 53),(R (R Z4354 u91 91) u120 120)⟩,⟨⟨(R u15 Z767 15),(R (R Z7026 u64 64) u128 128),(R u15 Z767 15),(R u15 Z767 15)⟩,Z2060,Z3087,(R (R (R (R Z4799 u14 14) u29 29) u78 78) u91 91)⟩,⟨⟨(R u95 Z1157 95),Z7463,(R u95 Z1157 95),(R u95 Z1157 95)⟩,(R u106 Z2270 106),Z3548,(R Z5061 u86 86)⟩⟩,⟨⟨⟨(R u4 Z146 4),Z5850,(R u4 Z146 4),(R u4 Z146 4)⟩,(R u1 Z1663 1),Z2678,Z3874⟩,⟨⟨(R u68 Z378 68),(R (R Z6672 u64 64) u128 128),(R u68 Z378 68),(R u68 Z378 68)⟩,Z1954,(R Z2881 u64 64),Z4610⟩,⟨⟨(R (R Z913 u86 86) u114 114),Z7101,(R (R Z913 u86 86) u114 114),(R (R Z913 u86 86) u114 114)⟩,(R u121 (R u106 Z2119 106) 121),Z3204,(R (R (R Z4821 u14 14) u29 29) u78 78)⟩,⟨⟨Z1235,(R (R Z7521 u64 64) u128 128),Z1235,Z1235⟩,Z2388,Z3644,(R Z5186 u86 86)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z6100 u64 64) u128 128),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1790,(R u53 Z2726 53),(R (R (R Z3992 u14 14) u78 78) u91 91)⟩,⟨⟨(R u15 Z512 15),(R (R Z6792 u64 64) u128 128),(R u15 Z512 15),(R u15 Z512 15)⟩,Z1977,(R u121 Z2942 121),(R (R (R Z4752 u14 14) u78 78) u86 86)⟩,⟨⟨(R u4 Z978 4),Z7220,(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R u106 Z2188 106) u122 122),Z3331,(R (R Z4854 u14 14) u78 78)⟩,⟨⟨Z1320,(R (R Z7651 u64 64) u128 128),Z1320,Z1320⟩,(R (R (R Z2478 u46 46) u47 47) u64 64),Z3729,(R Z5328 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5529 u29 29),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1420 u32 32),(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u121 (R u117 Z2550 117) 121),Z3789⟩,⟨⟨(R u15 Z289 15),(R (R Z6348 u64 64) u128 128),(R u15 Z289 15),(R u15 Z289 15)⟩,(R u4 Z1836 4),(R u53 Z2754 53),(R Z4143 u86 86)⟩,⟨⟨(R u68 Z583 68),Z6940,(R u68 Z583 68),(R u68 Z583 68)⟩,Z2028,(R u121 Z3026 121),(R (R Z4782 u14 14) u78 78)⟩,⟨⟨(R Z1070 u86 86),Z7417,(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2238,Z3469,(R (R (R Z4892 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z5694 u114 114) u120 120),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u96 (R u95 Z1588 95) 96),Z2661,Z3837⟩,⟨⟨(R u4 Z346 4),(R Z6554 u46 46),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u53 (R u45 Z1885 45) 53),(R u53 Z2819 53),(R Z4393 u29 29)⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z7035 u47 47) u64 64) u128 128),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,Z2071,(R (R Z3100 u122 122) u128 128),(R (R (R Z4806 u14 14) u78 78) u91 91)⟩,⟨⟨(R u95 Z1163 95),Z7474,(R u95 Z1163 95),(R u95 Z1163 95)⟩,Z2276,Z3574,(R (R Z5101 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z5954,(R u4 Z154 4),(R u4 Z154 4)⟩,(R u65 Z1700 65),Z2684,Z3878⟩,⟨⟨(R u65 Z421 65),(R Z6694 u46 46),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1963,(R u57 Z2917 57),Z4663⟩,⟨⟨Z917,(R (R Z7136 u64 64) u128 128),Z917,Z917⟩,(R u106 Z2164 106),(R Z3208 u128 128),(R (R (R Z4825 u14 14) u29 29) u78 78)⟩,⟨⟨(R u121 Z1271 121),(R (R Z7566 u64 64) u128 128),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2433,Z3682,(R Z5210 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z6174,(R u68 Z173 68),(R u68 Z173 68)⟩,Z1803,(R (R u53 Z2736 53) u61 61),(R (R (R Z3996 u14 14) u29 29) u78 78)⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z6823,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,(R Z2003 u47 47),(R u57 Z2947 57),(R (R (R Z4759 u14 14) u78 78) u86 86)⟩,⟨⟨(R u4 Z989 4),Z7243,(R u4 Z989 4),(R u4 Z989 4)⟩,(R Z2210 u47 47),Z3351,(R (R Z4858 u14 14) u78 78)⟩,⟨⟨(R Z1336 u122 122),(R (R Z7677 u64 64) u128 128),(R Z1336 u122 122),(R Z1336 u122 122)⟩,Z2485,Z3737,(R Z5445 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5539 u29 29),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1444 u91 91),(R (R (R Z7831 u47 47) u64 64) u128 128),(R Z1444 u91 91),(R Z1444 u91 91)⟩,Z2582,Z3801⟩,⟨⟨Z317,(R Z6386 u46 46),Z317,Z317⟩,(R u68 Z1851 68),(R u53 Z2758 53),Z4218⟩,⟨⟨(R u68 Z590 68),Z6964,(R u68 Z590 68),(R u68 Z590 68)⟩,Z2033,(R u121 Z3037 121),(R (R Z4787 u14 14) u78 78)⟩,⟨⟨Z1093,Z7428,Z1093,Z1093⟩,Z2242,Z3503,(R (R Z4896 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z5799,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R u96 (R u95 Z1635 95) 96),Z2667,Z3858⟩,⟨⟨(R u4 Z353 4),(R (R Z6626 u64 64) u128 128),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u117 Z1913 117),(R u117 Z2843 117),(R Z4414 u29 29)⟩,⟨⟨(R u65 Z840 65),Z7048,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2080 u120 120),(R u121 (R u117 Z3136 117) 121),(R (R (R Z4810 u14 14) u78 78) u91 91)⟩,⟨⟨Z1178,(R Z7480 u47 47),Z1178,Z1178⟩,(R u106 Z2282 106),Z3586,(R Z5131 u86 86)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z6026 u64 64) u128 128),(R u68 Z160 68),(R u68 Z160 68)⟩,Z1735,(R (R Z2713 u114 114) u120 120),Z3883⟩,⟨⟨(R Z436 u77 77),(R (R Z6730 u64 64) u128 128),(R Z436 u77 77),(R Z436 u77 77)⟩,Z1967,(R u57 Z2926 57),(R Z4681 u114 114)⟩,⟨⟨(R Z964 u91 91),Z7196,(R Z964 u91 91),(R Z964 u91 91)⟩,(R u106 Z2173 106),(R (R (R Z3233 u31 31) u61 61) u64 64),(R (R (R Z4843 u14 14) u78 78) u114 114)⟩,⟨⟨Z1288,Z7606,Z1288,Z1288⟩,(R (R Z2449 u79 79) u109 109),Z3691,(R Z5232 u29 29)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6226,(R u65 Z208 65),(R u65 Z208 65)⟩,Z1814,(R u117 Z2741 117),(R (R (R Z4026 u14 14) u78 78) u114 114)⟩,⟨⟨(R u4 Z554 4),(R (R Z6847 u64 64) u128 128),(R u4 Z554 4),(R u4 Z554 4)⟩,Z2009,(R u57 Z2953 57),(R (R (R Z4765 u14 14) u78 78) u86 86)⟩,⟨⟨(R u68 Z1004 68),(R Z7280 u47 47),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2220,Z3357,(R (R (R Z4872 u14 14) u78 78) u120 120)⟩,⟨⟨(R Z1340 u122 122),(R (R Z7687 u64 64) u128 128),(R Z1340 u122 122),(R Z1340 u122 122)⟩,Z2493,Z3758,(R (R Z5450 u91 91) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5557 u29 29),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1518,(R (R (R Z7845 u46 46) u64 64) u128 128),Z1518,Z1518⟩,Z2634,Z3823⟩,⟨⟨(R Z332 u79 79),Z6430,(R Z332 u79 79),(R Z332 u79 79)⟩,(R u68 Z1859 68),(R u53 Z2763 53),Z4303⟩,⟨⟨(R u15 Z710 15),(R (R Z6991 u64 64) u128 128),(R u15 Z710 15),(R u15 Z710 15)⟩,Z2046,(R Z3073 u64 64),(R (R (R Z4793 u14 14) u78 78) u114 114)⟩,⟨⟨Z1135,(R Z7441 u47 47),Z1135,Z1135⟩,(R Z2264 u42 42),Z3540,(R (R (R Z4900 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5839 u114 114) u120 120),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R u96 Z1644 96),Z2672,Z3862⟩,⟨⟨(R u68 Z367 68),Z6654,(R u68 Z367 68),(R u68 Z367 68)⟩,(R Z1946 u46 46),(R u117 Z2847 117),(R Z4540 u120 120)⟩,⟨⟨(R u65 Z854 65),Z7072,(R u65 Z854 65),(R u65 Z854 65)⟩,(R u57 (R u45 Z2095 45) 57),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z4815 u14 14) u29 29) u78 78)⟩,⟨⟨(R Z1207 u32 32),(R (R (R Z7487 u47 47) u64 64) u128 128),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R u45 (R u13 Z2313 13) 45),Z3635,(R Z5164 u86 86)⟩⟩,⟨⟨⟨(R u68 Z164 68),Z6074,(R u68 Z164 68),(R u68 Z164 68)⟩,Z1765,(R (R Z2718 u114 114) u120 120),(R (R (R Z3978 u14 14) u78 78) u86 86)⟩,⟨⟨(R u106 Z476 106),Z6781,(R u106 Z476 106),(R u106 Z476 106)⟩,Z1973,(R u121 Z2937 121),Z4698⟩,⟨⟨(R Z969 u91 91),Z7204,(R Z969 u91 91),(R Z969 u91 91)⟩,(R (R u106 Z2183 106) u122 122),(R u95 Z3256 95),(R (R Z4848 u14 14) u78 78)⟩,⟨⟨Z1305,(R Z7630 u47 47),Z1305,Z1305⟩,Z2454,Z3722,Z5255⟩⟩,⟨⟨⟨(R (R Z249 u5 5) u14 14),Z6302,(R (R Z249 u5 5) u14 14),(R (R Z249 u5 5) u14 14)⟩,Z1818,(R u117 Z2745 117),(R (R Z4041 u14 14) u78 78)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,Z2014,(R u57 Z3002 57),(R (R (R Z4769 u14 14) u78 78) u91 91)⟩,⟨⟨(R u68 Z1012 68),(R Z7290 u47 47),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2224,Z3376,(R (R (R Z4883 u14 14) u78 78) u114 114)⟩,⟨⟨(R Z1364 u31 31),(R (R Z7722 u64 64) u128 128),(R Z1364 u31 31),(R Z1364 u31 31)⟩,Z2502,Z3763,(R Z5491 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),(R Z5525 u29 29),(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,⟨Z1404,(R (R Z7753 u64 64) u128 128),Z1404,Z1404⟩,(R u57 (R u53 Z2512 53) 57),Z3784⟩,⟨⟨(R Z277 u86 86),(R Z6334 u46 46),(R Z277 u86 86),(R Z277 u86 86)⟩,(R u4 Z1831 4),(R u117 Z2751 117),(R Z4126 u86 86)⟩,⟨⟨(R u68 Z577 68),Z6910,(R u68 Z577 68),(R u68 Z577 68)⟩,Z2025,(R u57 Z3013 57),(R (R Z4779 u14 14) u78 78)⟩,⟨⟨(R u117 Z1065 117),(R Z7408 u47 47),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2235,Z3418,(R (R (R Z4889 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5659 u120 120),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R (R Z1551 u78 78) u86 86),(R (R (R Z7852 u47 47) u64 64) u128 128),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,Z2649,Z3831⟩,⟨⟨(R u4 Z340 4),(R (R Z6492 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,Z1871,(R u53 Z2810 53),(R Z4358 u91 91)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z7030 u64 64) u128 128),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,Z2061,Z3088,(R (R (R Z4801 u14 14) u78 78) u91 91)⟩,⟨⟨Z1158,(R Z7465 u47 47),Z1158,Z1158⟩,(R u106 Z2271 106),Z3550,(R Z5072 u86 86)⟩⟩,⟨⟨⟨(R u4 Z147 4),Z5851,(R u4 Z147 4),(R u4 Z147 4)⟩,(R u1 Z1668 1),Z2679,Z3875⟩,⟨⟨(R u68 Z379 68),(R Z6674 u46 46),(R u68 Z379 68),(R u68 Z379 68)⟩,Z1959,(R Z2883 u64 64),(R Z4658 u120 120)⟩,⟨⟨(R Z914 u114 114),(R (R Z7106 u64 64) u128 128),(R Z914 u114 114),(R Z914 u114 114)⟩,(R u121 Z2123 121),(R (R Z3205 u122 122) u128 128),(R (R (R (R Z4822 u14 14) u29 29) u78 78) u120 120)⟩,⟨⟨(R u57 Z1239 57),(R Z7528 u47 47),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u106 Z2391 106),Z3672,(R (R Z5189 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z6110,(R u68 Z170 68),(R u68 Z170 68)⟩,Z1796,(R u53 Z2728 53),(R (R (R Z3993 u14 14) u29 29) u78 78)⟩,⟨⟨(R Z517 u9 9),Z6798,(R Z517 u9 9),(R Z517 u9 9)⟩,Z1984,(R u121 Z2943 121),(R (R (R (R Z4753 u14 14) u78 78) u86 86) u91 91)⟩,⟨⟨(R u4 Z982 4),(R (R Z7226 u64 64) u128 128),(R u4 Z982 4),(R u4 Z982 4)⟩,Z2189,Z3337,(R (R (R Z4855 u14 14) u78 78) u120 120)⟩,⟨⟨Z1322,(R (R Z7666 u64 64) u128 128),Z1322,Z1322⟩,Z2481,Z3732,(R (R Z5336 u29 29) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5530 u29 29),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u96 Z1433 96),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R u121 (R u117 Z2551 117) 121),Z3791⟩,⟨⟨(R u15 Z290 15),Z6350,(R u15 Z290 15),(R u15 Z290 15)⟩,(R u4 Z1837 4),(R u53 Z2755 53),(R (R Z4166 u86 86) u114 114)⟩,⟨⟨(R u68 Z586 68),(R Z6943 u47 47),(R u68 Z586 68),(R u68 Z586 68)⟩,Z2029,(R u121 Z3027 121),(R (R Z4783 u14 14) u78 78)⟩,⟨⟨Z1087,(R Z7420 u47 47),Z1087,Z1087⟩,Z2239,Z3470,(R (R (R Z4893 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z5695 u114 114),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R u95 (R (R Z1605 u79 79) u91 91) 95),Z2662,Z3839⟩,⟨⟨(R u4 Z347 4),(R (R Z6568 u64 64) u128 128),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u117 Z1900 117),(R u53 Z2820 53),(R (R Z4398 u29 29) u114 114)⟩,⟨⟨Z811,(R (R Z7036 u64 64) u128 128),Z811,Z811⟩,(R Z2077 u120 120),(R (R Z3101 u122 122) u128 128),(R (R (R (R Z4807 u14 14) u78 78) u91 91) u114 114)⟩,⟨⟨Z1165,(R Z7475 u46 46),Z1165,Z1165⟩,Z2278,Z3575,(R (R Z5103 u29 29) u86 86)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z5970,(R u4 Z155 4),(R u4 Z155 4)⟩,Z1706,Z2691,Z3880⟩,⟨⟨(R u65 Z422 65),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1964,(R u57 Z2918 57),Z4664⟩,⟨⟨Z932,(R (R (R Z7171 u47 47) u64 64) u128 128),Z932,Z932⟩,(R u106 Z2166 106),(R Z3209 u122 122),(R (R Z4838 u14 14) u78 78)⟩,⟨⟨(R u121 Z1279 121),(R (R Z7577 u64 64) u128 128),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2435,Z3683,(R Z5223 u29 29)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z6182,(R u68 Z174 68),(R u68 Z174 68)⟩,Z1805,(R u117 Z2737 117),(R (R Z4002 u14 14) u78 78)⟩,⟨⟨(R (R Z545 u79 79) u91 91),(R (R Z6828 u64 64) u128 128),(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,Z2004,(R u57 Z2948 57),(R (R (R Z4761 u14 14) u78 78) u86 86)⟩,⟨⟨(R u4 Z990 4),(R (R Z7247 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,(R Z2212 u47 47),Z3352,(R (R Z4869 u14 14) u78 78)⟩,⟨⟨(R Z1337 u122 122),(R (R Z7681 u64 64) u128 128),(R Z1337 u122 122),(R Z1337 u122 122)⟩,Z2487,Z3738,(R Z5447 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5540 u29 29),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u95 Z1484 95),(R (R Z7836 u64 64) u128 128),(R u95 Z1484 95),(R u95 Z1484 95)⟩,Z2585,Z3803⟩,⟨⟨(R Z328 u79 79),(R (R Z6398 u64 64) u128 128),(R Z328 u79 79),(R Z328 u79 79)⟩,(R u68 Z1853 68),(R u53 Z2760 53),(R Z4238 u120 120)⟩,⟨⟨(R u68 Z592 68),(R (R Z6970 u64 64) u128 128),(R u68 Z592 68),(R u68 Z592 68)⟩,Z2034,(R u121 Z3039 121),(R (R Z4788 u14 14) u78 78)⟩,⟨⟨Z1129,(R (R Z7433 u64 64) u128 128),Z1129,Z1129⟩,Z2248,Z3536,(R (R Z4897 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z5804 u114 114),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R u96 (R u95 Z1637 95) 96),Z2668,Z3859⟩,⟨⟨(R u68 Z361 68),Z6630,(R u68 Z361 68),(R u68 Z361 68)⟩,Z1924,(R u117 Z2844 117),Z4502⟩,⟨⟨(R u65 Z845 65),(R (R Z7052 u64 64) u128 128),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z2081 u120 120),(R u121 (R u117 Z3142 117) 121),(R (R (R Z4811 u14 14) u78 78) u91 91)⟩,⟨⟨Z1182,(R (R Z7482 u64 64) u128 128),Z1182,Z1182⟩,(R u106 Z2284 106),Z3613,(R Z5133 u86 86)⟩⟩,⟨⟨⟨(R u68 Z161 68),Z6033,(R u68 Z161 68),(R u68 Z161 68)⟩,(R Z1736 u42 42),(R (R Z2714 u114 114) u120 120),Z3884⟩,⟨⟨Z440,Z6734,Z440,Z440⟩,Z1970,(R u57 Z2928 57),(R Z4682 u114 114)⟩,⟨⟨Z966,Z7197,Z966,Z966⟩,(R u106 Z2175 106),(R (R (R (R Z3234 u31 31) u47 47) u61 61) u64 64),(R (R (R Z4845 u14 14) u78 78) u120 120)⟩,⟨⟨Z1299,Z7612,Z1299,Z1299⟩,(R (R Z2450 u79 79) u109 109),Z3718,(R Z5233 u29 29)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z6232 u64 64) u128 128),(R u65 Z213 65),(R u65 Z213 65)⟩,Z1815,(R u117 Z2742 117),(R (R (R Z4027 u14 14) u78 78) u114 114)⟩,⟨⟨(R u4 Z555 4),(R (R Z6868 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,Z2010,(R u57 Z2955 57),(R (R (R Z4766 u14 14) u78 78) u86 86)⟩,⟨⟨(R u68 Z1006 68),(R (R Z7282 u64 64) u128 128),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2221,Z3359,(R (R Z4873 u14 14) u78 78)⟩,⟨⟨Z1343,(R (R Z7696 u64 64) u128 128),Z1343,Z1343⟩,Z2495,Z3759,(R Z5451 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5569 u29 29),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z1527 96),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u96 Z1527 96),(R u96 Z1527 96)⟩,Z2635,Z3826⟩,⟨⟨(R Z333 u79 79),(R (R Z6446 u64 64) u128 128),(R Z333 u79 79),(R Z333 u79 79)⟩,(R u68 Z1860 68),(R u117 Z2787 117),Z4306⟩,⟨⟨(R u15 (R u13 Z716 13) 15),(R (R Z7000 u64 64) u128 128),(R u15 (R u13 Z716 13) 15),(R u15 (R u13 Z716 13) 15)⟩,Z2047,(R Z3074 u64 64),(R (R (R Z4795 u14 14) u78 78) u120 120)⟩,⟨⟨(R Z1151 u31 31),(R (R Z7443 u64 64) u128 128),(R Z1151 u31 31),(R Z1151 u31 31)⟩,(R Z2266 u42 42),Z3542,(R (R Z4901 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z5840 u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R u96 Z1646 96),Z2673,Z3866⟩,⟨⟨(R u68 Z371 68),(R Z6658 u46 46),(R u68 Z371 68),(R u68 Z371 68)⟩,(R Z1948 u46 46),(R u117 Z2848 117),Z4542⟩,⟨⟨Z864,Z7077,Z864,Z864⟩,(R u57 (R u45 Z2100 45) 57),(R (R Z3180 u61 61) u64 64),(R (R (R Z4817 u14 14) u29 29) u78 78)⟩,⟨⟨(R u96 Z1213 96),(R (R Z7488 u64 64) u128 128),(R u96 Z1213 96),(R u96 Z1213 96)⟩,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z3637,(R Z5175 u86 86)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z6078,(R u68 Z166 68),(R u68 Z166 68)⟩,Z1782,(R u53 Z2721 53),(R (R (R Z3980 u14 14) u78 78) u86 86)⟩,⟨⟨(R u106 Z482 106),Z6782,(R u106 Z482 106),(R u106 Z482 106)⟩,Z1974,(R u121 Z2938 121),Z4699⟩,⟨⟨Z970,Z7205,Z970,Z970⟩,(R (R u106 Z2185 106) u122 122),(R u95 Z3257 95),(R (R Z4850 u14 14) u78 78)⟩,⟨⟨Z1310,(R (R (R Z7631 u47 47) u64 64) u128 128),Z1310,Z1310⟩,Z2472,Z3725,(R Z5292 u114 114)⟩⟩,⟨⟨⟨(R (R Z250 u5 5) u14 14),Z6306,(R (R Z250 u5 5) u14 14),(R (R Z250 u5 5) u14 14)⟩,(R u4 Z1822 4),(R u117 Z2747 117),(R (R Z4042 u14 14) u78 78)⟩,⟨⟨(R u4 Z563 4),(R (R Z6883 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,Z2018,(R u57 Z3003 57),(R (R (R Z4770 u14 14) u29 29) u78 78)⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2225,Z3380,(R (R Z4884 u14 14) u78 78)⟩,⟨⟨(R Z1367 u31 31),(R (R Z7726 u64 64) u128 128),(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R Z2503 u128 128),Z3775,(R (R Z5496 u91 91) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5526 u29 29) u114 114),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1409,(R (R Z7758 u64 64) u128 128),Z1409,Z1409⟩,(R u57 (R u53 Z2518 53) 57),Z3786⟩,⟨⟨(R (R Z279 u78 78) u86 86),Z6342,(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,(R u4 Z1833 4),(R u117 Z2752 117),(R (R Z4134 u29 29) u86 86)⟩,⟨⟨(R u68 Z580 68),(R (R Z6916 u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,Z2026,(R u57 Z3014 57),(R (R (R Z4780 u14 14) u78 78) u120 120)⟩,⟨⟨(R u117 Z1067 117),(R (R Z7410 u64 64) u128 128),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2236,Z3420,(R (R (R (R Z4890 u14 14) u78 78) u114 114) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z5677,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u96 (R u95 Z1581 95) 96),Z2659,Z3833⟩,⟨⟨(R u4 Z341 4),(R (R Z6530 u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u53 Z1874 53),(R u53 Z2817 53),(R Z4362 u91 91)⟩,⟨⟨(R u96 Z803 96),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u96 Z803 96),(R u96 Z803 96)⟩,Z2065,Z3098,(R (R (R Z4802 u14 14) u78 78) u91 91)⟩,⟨⟨(R u95 Z1160 95),(R (R Z7467 u64 64) u128 128),(R u95 Z1160 95),(R u95 Z1160 95)⟩,(R u106 Z2272 106),Z3563,(R (R Z5073 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5854 u114 114),(R u4 Z152 4),(R u4 Z152 4)⟩,(R u65 Z1689 65),Z2681,Z3876⟩,⟨⟨Z384,Z6682,Z384,Z384⟩,Z1961,(R u57 Z2914 57),Z4661⟩,⟨⟨(R (R Z915 u86 86) u114 114),(R (R Z7117 u64 64) u128 128),(R (R Z915 u86 86) u114 114),(R (R Z915 u86 86) u114 114)⟩,(R u121 Z2125 121),(R (R Z3206 u122 122) u128 128),(R (R (R Z4823 u14 14) u29 29) u78 78)⟩,⟨⟨(R u121 Z1268 121),(R (R Z7530 u64 64) u128 128),(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R (R Z2398 u78 78) u109 109),Z3675,(R Z5191 u86 86)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z6146,(R u68 Z171 68),(R u68 Z171 68)⟩,Z1799,(R u53 Z2731 53),(R (R (R Z3994 u14 14) u29 29) u78 78)⟩,⟨⟨(R (R Z540 u79 79) u91 91),(R (R Z6805 u64 64) u128 128),(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,(R Z1998 u47 47),(R u121 Z2944 121),(R (R (R (R Z4754 u14 14) u29 29) u78 78) u86 86)⟩,⟨⟨(R u4 Z984 4),(R (R Z7237 u64 64) u128 128),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2191,Z3339,(R (R Z4856 u14 14) u78 78)⟩,⟨⟨Z1325,(R (R Z7672 u64 64) u128 128),Z1325,Z1325⟩,Z2482,Z3733,Z5400⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5531 u29 29),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u96 Z1438 96),(R (R Z7768 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2576,Z3792⟩,⟨⟨(R u15 Z301 15),Z6374,(R u15 Z301 15),(R u15 Z301 15)⟩,(R u4 Z1838 4),(R u53 Z2756 53),(R (R Z4174 u86 86) u120 120)⟩,⟨⟨(R u68 Z587 68),(R (R Z6945 u64 64) u128 128),(R u68 Z587 68),(R u68 Z587 68)⟩,Z2030,(R u121 Z3028 121),(R (R (R Z4784 u14 14) u78 78) u91 91)⟩,⟨⟨Z1088,(R (R Z7422 u64 64) u128 128),Z1088,Z1088⟩,Z2240,Z3471,(R (R (R Z4894 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z5699,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R u96 (R u95 Z1633 95) 96),Z2665,Z3840⟩,⟨⟨(R u4 Z351 4),Z6602,(R u4 Z351 4),(R u4 Z351 4)⟩,(R u117 Z1907 117),(R u53 Z2821 53),(R (R Z4406 u29 29) u120 120)⟩,⟨⟨(R u1 Z814 1),Z7038,(R u1 Z814 1),(R u1 Z814 1)⟩,Z2078,(R Z3102 u122 122),(R (R (R Z4808 u14 14) u78 78) u91 91)⟩,⟨⟨(R u95 Z1169 95),(R Z7476 u47 47),(R u95 Z1169 95),(R u95 Z1169 95)⟩,(R u106 Z2279 106),Z3582,(R (R (R Z5111 u29 29) u86 86) u120 120)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z6006,(R u4 Z157 4),(R u4 Z157 4)⟩,Z1712,Z2700,Z3881⟩,⟨⟨(R u65 Z427 65),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1965,(R u57 Z2920 57),(R Z4674 u114 114)⟩,⟨⟨Z935,(R (R Z7172 u64 64) u128 128),Z935,Z935⟩,(R u106 Z2167 106),Z3211,(R (R Z4840 u14 14) u78 78)⟩,⟨⟨(R u121 Z1280 121),(R (R Z7587 u64 64) u128 128),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2444,Z3684,(R Z5226 u29 29)⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6214,(R u65 Z202 65),(R u65 Z202 65)⟩,Z1808,(R u117 Z2738 117),(R (R Z4014 u14 14) u78 78)⟩,⟨⟨(R u4 Z548 4),(R (R Z6838 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,Z2007,(R u57 Z2950 57),(R (R (R (R Z4762 u14 14) u78 78) u86 86) u114 114)⟩,⟨⟨(R u68 Z999 68),(R (R Z7256 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,(R Z2215 u47 47),Z3353,(R (R (R Z4870 u14 14) u78 78) u114 114)⟩,⟨⟨(R Z1338 u122 122),(R (R (R Z7684 u46 46) u64 64) u128 128),(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2489,Z3739,(R (R Z5448 u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5555 u29 29) u120 120),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1498 u77 77),(R (R (R Z7839 u46 46) u64 64) u128 128),(R Z1498 u77 77),(R Z1498 u77 77)⟩,Z2613,Z3806⟩,⟨⟨(R Z329 u79 79),Z6418,(R Z329 u79 79),(R Z329 u79 79)⟩,(R u68 Z1854 68),(R u53 Z2761 53),Z4242⟩,⟨⟨(R u15 (R u13 Z706 13) 15),(R (R Z6981 u64 64) u128 128),(R u15 (R u13 Z706 13) 15),(R u15 (R u13 Z706 13) 15)⟩,Z2038,Z3052,(R (R Z4790 u14 14) u78 78)⟩,⟨⟨Z1130,Z7434,Z1130,Z1130⟩,Z2259,Z3538,(R (R (R Z4898 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z5808,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R u96 (R u95 Z1638 95) 96),Z2670,Z3860⟩,⟨⟨(R u68 Z365 68),Z6646,(R u68 Z365 68),(R u68 Z365 68)⟩,Z1937,(R u117 Z2845 117),(R Z4530 u114 114)⟩,⟨⟨(R u65 Z849 65),Z7068,(R u65 Z849 65),(R u65 Z849 65)⟩,(R Z2082 u120 120),(R u121 (R u117 Z3149 117) 121),(R (R (R Z4812 u14 14) u78 78) u91 91)⟩,⟨⟨Z1186,(R (R (R Z7485 u46 46) u64 64) u128 128),Z1186,Z1186⟩,Z2285,Z3632,(R (R Z5134 u86 86) u120 120)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z6042,(R u68 Z162 68),(R u68 Z162 68)⟩,(R u106 Z1743 106),(R (R Z2715 u114 114) u120 120),Z3885⟩,⟨⟨(R (R (R Z462 u9 9) u14 14) u42 42),Z6740,(R (R (R Z462 u9 9) u14 14) u42 42),(R (R (R Z462 u9 9) u14 14) u42 42)⟩,Z1971,(R (R u57 Z2929 57) u61 61),(R Z4683 u114 114)⟩,⟨⟨(R Z967 u91 91),(R Z7199 u47 47),(R Z967 u91 91),(R Z967 u91 91)⟩,(R u106 Z2177 106),(R (R (R (R Z3235 u31 31) u47 47) u61 61) u64 64),(R (R Z4846 u14 14) u78 78)⟩,⟨⟨Z1300,(R Z7620 u47 47),Z1300,Z1300⟩,(R (R Z2451 u79 79) u109 109),Z3719,(R Z5252 u114 114)⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6294,(R u65 Z214 65),(R u65 Z214 65)⟩,Z1816,(R u117 Z2743 117),(R (R (R Z4034 u14 14) u78 78) u120 120)⟩,⟨⟨(R u4 Z557 4),(R (R Z6873 u64 64) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,Z2011,(R u57 Z3000 57),(R (R (R Z4767 u14 14) u78 78) u86 86)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7286 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2222,Z3373,(R (R Z4874 u14 14) u78 78)⟩,⟨⟨Z1349,(R (R Z7717 u64 64) u128 128),Z1349,Z1349⟩,Z2498,Z3761,(R Z5478 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z5570 u29 29),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u96 Z1530 96),(R (R Z7848 u64 64) u128 128),(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2639,Z3827⟩,⟨⟨Z334,Z6470,Z334,Z334⟩,(R u68 Z1862 68),(R u53 Z2807 53),(R Z4322 u91 91)⟩,⟨⟨Z758,(R (R Z7021 u64 64) u128 128),Z758,Z758⟩,Z2052,(R Z3075 u64 64),(R (R Z4797 u14 14) u78 78)⟩,⟨⟨(R Z1153 u31 31),(R (R Z7452 u64 64) u128 128),(R Z1153 u31 31),(R Z1153 u31 31)⟩,(R Z2268 u42 42),Z3543,(R (R Z4902 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z5844,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R u96 Z1649 96),Z2675,Z3868⟩,⟨⟨(R u68 Z372 68),(R Z6662 u47 47),(R u68 Z372 68),(R u68 Z372 68)⟩,(R Z1949 u46 46),Z2878,(R Z4598 u114 114)⟩,⟨⟨Z882,(R Z7079 u47 47),Z882,Z882⟩,(R u121 (R u106 Z2112 106) 121),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z4819 u14 14) u29 29) u78 78)⟩,⟨⟨(R u96 Z1216 96),(R (R Z7500 u64 64) u128 128),(R u96 Z1216 96),(R u96 Z1216 96)⟩,(R u106 Z2385 106),Z3641,(R Z5177 u86 86)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z6086 u46 46),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1787,(R u53 Z2724 53),(R (R Z3982 u14 14) u78 78)⟩,⟨⟨(R Z487 u78 78),Z6787,(R Z487 u78 78),(R Z487 u78 78)⟩,Z1975,(R u121 Z2939 121),(R Z4714 u120 120)⟩,⟨⟨(R u4 Z973 4),(R (R Z7214 u64 64) u128 128),(R u4 Z973 4),(R u4 Z973 4)⟩,(R (R u106 Z2186 106) u122 122),(R Z3258 u128 128),(R (R Z4852 u14 14) u78 78)⟩,⟨⟨Z1313,(R (R Z7642 u64 64) u128 128),Z1313,Z1313⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3726,Z5295⟩⟩,⟨⟨⟨(R Z251 u5 5),Z6322,(R Z251 u5 5),(R Z251 u5 5)⟩,(R u4 Z1825 4),(R u117 Z2748 117),(R (R Z4043 u14 14) u78 78)⟩,⟨⟨(R u4 Z564 4),Z6884,(R u4 Z564 4),(R u4 Z564 4)⟩,Z2021,(R u57 Z3010 57),(R (R Z4772 u14 14) u78 78)⟩,⟨⟨(R u68 Z1015 68),(R (R Z7292 u64 64) u128 128),(R u68 Z1015 68),(R u68 Z1015 68)⟩,Z2230,Z3412,(R (R (R Z4885 u14 14) u78 78) u120 120)⟩,⟨⟨Z1394,(R (R (R Z7729 u46 46) u64 64) u128 128),Z1394,Z1394⟩,(R Z2504 u128 128),Z3776,(R Z5500 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5528 u29 29) u120 120),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1419 u32 32),(R (R Z7762 u64 64) u128 128),(R Z1419 u32 32),(R Z1419 u32 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3787⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z6346 u64 64) u128 128),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,(R u4 Z1834 4),Z2753,(R Z4141 u86 86)⟩,⟨⟨(R u68 Z581 68),Z6934,(R u68 Z581 68),(R u68 Z581 68)⟩,Z2027,(R u57 Z3015 57),(R (R Z4781 u14 14) u78 78)⟩,⟨⟨(R u117 Z1069 117),Z7412,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2237,Z3422,(R (R (R Z4891 u14 14) u78 78) u114 114)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z5693 u114 114),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u96 (R u95 Z1583 95) 96),Z2660,Z3835⟩,⟨⟨(R u4 Z345 4),(R (R Z6532 u64 64) u128 128),(R u4 Z345 4),(R u4 Z345 4)⟩,(R u53 (R u45 Z1879 45) 53),(R u53 Z2818 53),(R Z4374 u29 29)⟩,⟨⟨(R u96 Z804 96),(R Z7034 u47 47),(R u96 Z804 96),(R u96 Z804 96)⟩,Z2067,(R (R Z3099 u122 122) u128 128),(R (R (R Z4804 u14 14) u78 78) u91 91)⟩,⟨⟨Z1161,(R (R Z7473 u64 64) u128 128),Z1161,Z1161⟩,Z2274,Z3566,(R (R Z5090 u86 86) u91 91)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z5870 u120 120),(R u4 Z153 4),(R u4 Z153 4)⟩,(R u65 Z1698 65),Z2683,Z3877⟩,⟨⟨(R u65 Z415 65),(R (R Z6686 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,Z1962,(R u57 Z2916 57),Z4662⟩,⟨⟨(R (R Z916 u86 86) u114 114),(R (R Z7127 u64 64) u128 128),(R (R Z916 u86 86) u114 114),(R (R Z916 u86 86) u114 114)⟩,(R u106 Z2163 106),(R (R Z3207 u122 122) u128 128),(R (R (R Z4824 u14 14) u29 29) u78 78)⟩,⟨⟨(R u121 Z1270 121),(R Z7554 u47 47),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2432,Z3680,(R (R Z5208 u29 29) u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z6166 u64 64) u128 128),(R u68 Z172 68),(R u68 Z172 68)⟩,Z1802,(R u53 Z2735 53),(R (R (R Z3995 u14 14) u29 29) u78 78)⟩,⟨⟨(R Z543 u91 91),Z6812,(R Z543 u91 91),(R Z543 u91 91)⟩,(R Z2001 u47 47),(R (R u121 Z2945 121) u122 122),(R (R (R Z4756 u14 14) u78 78) u86 86)⟩,⟨⟨(R u4 Z987 4),Z7238,(R u4 Z987 4),(R u4 Z987 4)⟩,Z2198,Z3341,(R (R Z4857 u14 14) u78 78)⟩,⟨⟨Z1328,(R Z7675 u47 47),Z1328,Z1328⟩,Z2484,Z3735,(R (R Z5419 u29 29) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5538 u29 29) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u96 Z1439 96),(R (R Z7826 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2581,Z3799⟩,⟨⟨Z311,Z6382,Z311,Z311⟩,(R u68 Z1848 68),(R u53 Z2757 53),(R Z4182 u86 86)⟩,⟨⟨(R u68 Z589 68),(R (R Z6958 u64 64) u128 128),(R u68 Z589 68),(R u68 Z589 68)⟩,Z2032,(R u121 Z3036 121),(R (R (R Z4785 u14 14) u29 29) u78 78)⟩,⟨⟨Z1090,Z7423,Z1090,Z1090⟩,Z2241,Z3495,(R (R Z4895 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z5735,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R u96 (R u95 Z1634 95) 96),Z2666,Z3854⟩,⟨⟨(R u4 Z352 4),(R Z6614 u46 46),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u117 Z1909 117),(R u53 Z2822 53),(R Z4410 u29 29)⟩,⟨⟨(R u1 Z823 1),Z7042,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z2079 u120 120),(R (R Z3104 u122 122) u128 128),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120)⟩,⟨⟨(R u95 Z1172 95),(R (R Z7478 u64 64) u128 128),(R u95 Z1172 95),(R u95 Z1172 95)⟩,(R u106 Z2280 106),Z3585,(R (R Z5113 u29 29) u86 86)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z6018 u47 47),(R u4 Z158 4),(R u4 Z158 4)⟩,(R Z1734 u42 42),Z2701,Z3882⟩,⟨⟨(R u65 Z428 65),(R (R Z6710 u64 64) u128 128),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1966,(R u57 Z2921 57),(R (R Z4678 u114 114) u120 120)⟩,⟨⟨Z938,Z7191,Z938,Z938⟩,(R u106 Z2169 106),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R Z4842 u14 14) u78 78)⟩,⟨⟨(R Z1282 u91 91),(R (R Z7596 u64 64) u128 128),(R Z1282 u91 91),(R Z1282 u91 91)⟩,(R Z2448 u109 109),Z3686,(R (R Z5231 u29 29) u120 120)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z6218 u46 46),(R u65 Z207 65),(R u65 Z207 65)⟩,Z1813,(R u117 Z2740 117),(R (R (R Z4025 u14 14) u78 78) u114 114)⟩,⟨⟨(R u4 Z551 4),(R Z6845 u47 47),(R u4 Z551 4),(R u4 Z551 4)⟩,Z2008,(R u57 Z2951 57),(R (R (R (R Z4764 u14 14) u78 78) u86 86) u120 120)⟩,⟨⟨(R u68 Z1002 68),(R (R Z7271 u64 64) u128 128),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2219,Z3355,(R (R Z4871 u14 14) u78 78)⟩,⟨⟨(R Z1339 u122 122),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z1339 u122 122),(R Z1339 u122 122)⟩,Z2491,Z3756,(R Z5449 u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5556 u29 29),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1500,(R (R (R Z7841 u47 47) u64 64) u128 128),Z1500,Z1500⟩,Z2623,Z3809⟩,⟨⟨Z330,Z6422,Z330,Z330⟩,(R u68 Z1857 68),(R u53 Z2762 53),(R Z4298 u120 120)⟩,⟨⟨(R u15 (R u13 Z707 13) 15),Z6986,(R u15 (R u13 Z707 13) 15),(R u15 (R u13 Z707 13) 15)⟩,Z2044,Z3072,(R (R Z4792 u14 14) u78 78)⟩,⟨⟨Z1132,Z7438,Z1132,Z1132⟩,Z2261,Z3539,(R (R (R Z4899 u14 14) u78 78) u120 120)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z5838 u114 114),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R u96 (R u95 Z1640 95) 96),Z2671,Z3861⟩,⟨⟨(R u68 Z366 68),(R (R Z6650 u64 64) u128 128),(R u68 Z366 68),(R u68 Z366 68)⟩,(R Z1945 u46 46),(R u117 Z2846 117),(R Z4538 u120 120)⟩,⟨⟨(R u65 Z851 65),Z7071,(R u65 Z851 65),(R u65 Z851 65)⟩,Z2083,Z3158,(R (R (R Z4814 u14 14) u29 29) u78 78)⟩,⟨⟨(R Z1203 u32 32),(R Z7486 u47 47),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2293,Z3633,(R Z5147 u86 86)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z6054,(R u68 Z163 68),(R u68 Z163 68)⟩,(R Z1761 u114 114),(R Z2717 u120 120),Z3963⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z6763 u64 64) u128 128),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,Z1972,(R u121 Z2936 121),(R Z4686 u114 114)⟩,⟨⟨(R Z968 u91 91),(R (R Z7201 u64 64) u128 128),(R Z968 u91 91),(R Z968 u91 91)⟩,(R u106 Z2180 106),(R (R (R Z3237 u31 31) u47 47) u61 61),(R (R Z4847 u14 14) u78 78)⟩,⟨⟨Z1302,(R (R Z7626 u64 64) u128 128),Z1302,Z1302⟩,(R (R Z2453 u79 79) u109 109),Z3721,Z5253⟩⟩,⟨⟨⟨(R Z225 u77 77),Z6298,(R Z225 u77 77),(R Z225 u77 77)⟩,Z1817,(R u117 Z2744 117),(R (R Z4038 u14 14) u78 78)⟩,⟨⟨(R u4 Z560 4),(R (R Z6877 u64 64) u128 128),(R u4 Z560 4),(R u4 Z560 4)⟩,Z2012,(R u57 Z3001 57),(R (R Z4768 u14 14) u78 78)⟩,⟨⟨(R u68 Z1010 68),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2223,Z3375,(R (R Z4875 u14 14) u78 78)⟩,⟨⟨(R Z1363 u31 31),(R Z7720 u47 47),(R Z1363 u31 31),(R Z1363 u31 31)⟩,(R Z2501 u128 128),Z3762,(R (R Z5488 u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5582 u29 29) u120 120),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1533,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z1533,Z1533⟩,Z2645,Z3829⟩,⟨⟨(R u4 Z335 4),(R Z6478 u46 46),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u68 Z1863 68),(R u53 Z2808 53),(R Z4334 u91 91)⟩,⟨⟨(R u15 Z765 15),(R Z7024 u47 47),(R u15 Z765 15),(R u15 Z765 15)⟩,Z2058,Z3086,(R (R Z4798 u14 14) u78 78)⟩,⟨⟨(R Z1155 u31 31),Z7462,(R Z1155 u31 31),(R Z1155 u31 31)⟩,(R u106 Z2269 106),Z3546,(R (R Z4903 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z5847 u120 120),(R u4 Z145 4),(R u4 Z145 4)⟩,(R (R u96 Z1658 96) u128 128),Z2677,Z3873⟩,⟨⟨(R u68 Z373 68),(R (R Z6670 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R Z1950 u46 46),(R Z2880 u64 64),(R Z4606 u120 120)⟩,⟨⟨Z885,(R (R Z7081 u64 64) u128 128),Z885,Z885⟩,(R u121 (R u106 Z2117 106) 121),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R (R Z4820 u14 14) u29 29) u78 78) u114 114)⟩,⟨⟨(R (R Z1231 u86 86) u120 120),(R (R Z7511 u64 64) u128 128),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,(R u106 Z2386 106),Z3642,(R (R Z5182 u86 86) u114 114)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z6098 u64 64) u128 128),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1789,(R u53 Z2725 53),(R (R Z3986 u14 14) u78 78)⟩,⟨⟨Z493,(R Z6790 u47 47),Z493,Z493⟩,Z1976,(R u121 Z2940 121),Z4722⟩,⟨⟨(R u4 Z976 4),Z7216,(R u4 Z976 4),(R u4 Z976 4)⟩,(R (R u106 Z2187 106) u122 122),Z3317,(R (R (R Z4853 u14 14) u78 78) u114 114)⟩,⟨⟨Z1317,(R Z7649 u47 47),Z1317,Z1317⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3727,(R Z5303 u120 120)⟩⟩,⟨⟨⟨Z258,Z6326,Z258,Z258⟩,(R u4 Z1827 4),(R u117 Z2749 117),(R (R Z4046 u14 14) u78 78)⟩,⟨⟨(R u4 Z566 4),Z6886,(R u4 Z566 4),(R u4 Z566 4)⟩,Z2023,(R u57 Z3011 57),(R (R Z4777 u14 14) u78 78)⟩,⟨⟨(R u68 Z1016 68),Z7400,(R u68 Z1016 68),(R u68 Z1016 68)⟩,Z2233,Z3413,(R (R Z4887 u14 14) u78 78)⟩,⟨⟨Z1398,(R (R (R Z7731 u47 47) u64 64) u128 128),Z1398,Z1398⟩,(R Z2505 u128 128),Z3778,(R Z5521 u29 29)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17427 ok17427)
