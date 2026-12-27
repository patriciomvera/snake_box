import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s31544 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 90117) (lf 90117)) (node (lf 1026919682362613892) (lf 9371954891426951331886) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 44535388872717) (lf 2056254) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941613) (lf 846766894060372004) (lf 1941613) (lf 1941613))) (node (node (lf 1646737) (lf 918833288956182580) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 9298077849736501100602) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8265082710607389065360) (lf 101164465455116) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 14765457464) (lf 1859763) (lf 1859763))) (node (node (lf 11879587985) (lf 15436128358) (lf 11879587985) (lf 11879587985)) (node (lf 11511025036863824265240) (lf 1022399588180606988) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272279) (lf 990876590349172756) (lf 15101272279) (lf 15101272279)) (lf 3260681)) (node (node (lf 18143888236565) (lf 95661135872044) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940559313576148996) (lf 124809469181978) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 130307766132901) (lf 103364159832086) (lf 130307766132901) (lf 130307766132901)) (lf 3350935))) (node (node (node (lf 1335429) (lf 3441023) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 7600977391653600460852) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 124809335472216) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 909415) (lf 8560081975002093977638) (lf 909415) (lf 909415))) (node (node (lf 13624270987) (lf 918836587491065914) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 139650460008506) (lf 3288719405) (lf 3288719405)) (node (lf 14832787605) (lf 127552744914956) (lf 14832787605) (lf 14832787605)) (node (lf 8523800631) (lf 14899707964) (lf 8523800631) (lf 8523800631))) (node (node (lf 7748434236364146507923) (lf 123151745122332) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648939) (lf 1022399588314824718) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025162959) (lf 91269397528596) (lf 123710025162959) (lf 123710025162959)) (lf 3326229)) (node (node (lf 14966595739) (lf 138546787041324) (lf 14966595739) (lf 14966595739)) (node (lf 127007083520195) (lf 15235022880) (lf 127007083520195) (lf 127007083520195)) (node (lf 128108608413863) (lf 90170288537626) (lf 128108608413863) (lf 128108608413863)) (lf 3490125))) (node (node (node (lf 565253) (lf 1105948) (lf 565253) (lf 565253)) (node (lf 12416589993) (lf 138550545711156) (lf 12416589993) (lf 12416589993)) (node (lf 114912858267791) (lf 78074720927756) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144045712428351662) (lf 14765309990) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 1171471) (lf 1135019265209892940) (lf 1171471) (lf 1171471)) (node (lf 1482805) (lf 9298122896727891165262) (lf 1482805) (lf 1482805)) (node (lf 1098999269854576788) (lf 8560036925811680657422) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1711436585663037500) (lf 114362363281476) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 14429642899) (lf 117653515976732) (lf 14429642899) (lf 14429642899)) (node (lf 68723570810925) (lf 1022407285298987028) (lf 68723570810925) (lf 68723570810925)) (node (lf 1585320401054597152) (lf 107762072190996) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195173)) (node (node (lf 53328528777233) (lf 15301640236) (lf 53328528777233) (lf 53328528777233)) (node (lf 5973286983) (lf 1022424878693253158) (lf 5973286983) (lf 5973286983)) (node (lf 128108608659657) (lf 747685503234785312) (lf 128108608659657) (lf 128108608659657)) (lf 3440987))) (node (node (node (lf 139269) (lf 95666571755566) (lf 139269) (lf 139269)) (node (lf 24741897609229) (lf 14362001462) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750412365) (lf 6936669403027247153164) (lf 53331750412365) (lf 53331750412365)) (node (lf 811091) (lf 14765391920) (lf 811091) (lf 811091))) (node (node (lf 2214731791) (lf 1135024762902249558) (lf 2214731791) (lf 2214731791)) (node (lf 134702591025317) (lf 9372081014206750490710) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804653068487) (lf 114358739402766) (lf 135804653068487) (lf 135804653068487)) (node (lf 140204511772910) (lf 118761215164496) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 14563877015) (lf 1008919572671741980) (lf 14563877015) (lf 14563877015)) (node (lf 12416589985) (lf 1022418280549646358) (lf 12416589985) (lf 12416589985)) (node (lf 1013430876934635680) (lf 7969714098252183502870) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3211569)) (node (node (lf 12013854883) (lf 102266258800686) (lf 12013854883) (lf 12013854883)) (node (lf 15638077641) (lf 1022425979412856888) (lf 15638077641) (lf 15638077641)) (node (lf 13355938164704931299370) (lf 114359947362336) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3424615)))) (node (node (node (node (lf 155655) (lf 3187075) (lf 155655) (lf 155655)) (node (lf 88859811084653856798556166) (lf 138550143057966) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121510062301387) (lf 1022431477910601798) (lf 121510062301387) (lf 121510062301387)) (node (lf 892973) (lf 122056797044772) (lf 892973) (lf 892973))) (node (node (lf 7379454317793767374980) (lf 12080685108) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524510351) (lf 113262180548666) (lf 97318524510351) (lf 97318524510351)) (node (lf 1008921229187940496) (lf 120955674804236) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389566565) (lf 122058407657532) (lf 8389566565) (lf 8389566565))) (node (node (lf 1543675923) (lf 16912523388) (lf 1543675923) (lf 1543675923)) (node (lf 12416622761) (lf 1022408384273760268) (lf 12416622761) (lf 12416622761)) (node (lf 15101272217) (lf 6936696429023057936404) (lf 15101272217) (lf 15101272217)) (lf 3244301)) (node (node (lf 33537051025429) (lf 1135002771930857516) (lf 33537051025429) (lf 33537051025429)) (node (lf 15369543875) (lf 1022408385615937568) (lf 15369543875) (lf 15369543875)) (node (lf 8707908163813707907236) (lf 999907978994302998) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3227973))) (node (node (node (lf 1335431) (lf 1089543) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 7896134304032744914996) (lf 3825541157) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 16846094424) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8523735143) (lf 990893084231794726) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 12482723845) (lf 1155085) (lf 1155085)) (node (lf 97318457376912) (lf 9371873843126332932172) (lf 97318457376912) (lf 97318457376912)) (node (lf 14832836757) (lf 6124994650483552600078) (lf 14832836757) (lf 14832836757)) (node (lf 17114783975) (lf 120960238354494) (lf 17114783975) (lf 17114783975))) (node (node (lf 10182836929063844724740) (lf 95661135872028) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1126003273486450842) (lf 1022408384407977998) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 15101321423) (lf 96766955749396) (lf 15101321423) (lf 15101321423)) (lf 3277079)) (node (node (lf 10403111055) (lf 12482723884) (lf 10403111055) (lf 10403111055)) (node (lf 118211393151171) (lf 1022418281489170468) (lf 118211393151171) (lf 118211393151171)) (node (lf 9076870068535266394278) (lf 101165404979226) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3457359))) (node (node (node (lf 1613957) (lf 95666571690028) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 1008908577555300406) (lf 1400875) (lf 1400875)) (node (lf 122609439695047) (lf 6493920523659648335884) (lf 122609439695047) (lf 122609439695047)) (node (lf 1657385143260479536) (lf 999900284157624368) (lf 1657385143260479536) (lf 1657385143260479536))) (node (node (lf 9961593105863934074886) (lf 1026933973798649934) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 33538661720085) (lf 125358150811726) (lf 33538661720085) (lf 33538661720085)) (node (lf 12618104419007622332438) (lf 8560081961807954444302) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1139548161054703804) (lf 127556503011396) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2214797335) (lf 138546787041308) (lf 2214797335) (lf 2214797335)) (node (lf 16980091067) (lf 1022431474555158548) (lf 16980091067) (lf 16980091067)) (node (lf 123710025179345) (lf 8560226080294565445652) (lf 123710025179345) (lf 123710025179345)) (lf 3227943)) (node (node (lf 10625756950164750401552) (lf 1144052852273938476) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7047028805) (lf 15235072038) (lf 7047028805) (lf 7047028805)) (node (lf 1049465172316979368) (lf 7969822190140798730272) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3318163))) (node (node (node (lf 598057) (lf 1008901982968873006) (lf 598057) (lf 598057)) (node (lf 33538124849165) (lf 1135030259721961526) (lf 33538124849165) (lf 33538124849165)) (node (lf 6510223439) (lf 84671790792716) (lf 6510223439) (lf 6510223439)) (node (lf 2023669) (lf 846777889176649784) (lf 2023669) (lf 2023669))) (node (node (lf 3288473613) (lf 15033475168) (lf 3288473613) (lf 3288473613)) (node (lf 9002857885867424759956) (lf 138553498501216) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798002144061571270) (lf 14899331086) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3195139) (lf 127557308317776) (lf 3195139) (lf 3195139))) (node (node (lf 12416458905) (lf 1135020364117164060) (lf 12416458905) (lf 12416458905)) (node (lf 12617908384) (lf 124809334931478) (lf 12617908384) (lf 12617908384)) (node (lf 811075) (lf 7305658333195195957270) (lf 811075) (lf 811075)) (lf 3522871)) (node (node (lf 29140078370853) (lf 8265060175009817395246) (lf 29140078370853) (lf 29140078370853)) (node (lf 5302231115) (lf 15235219512) (lf 5302231115) (lf 5302231115)) (node (lf 1941707) (lf 14899478560) (lf 1941707) (lf 1941707)) (lf 3359083)))) (node (node (node (node (lf 286731) (lf 3416479) (lf 286731) (lf 286731)) (node (lf 127005338427555) (lf 927840484519755828) (lf 127005338427555) (lf 127005338427555)) (node (lf 130306155323589) (lf 15235334214) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389501005) (lf 114360215797796) (lf 8389501005) (lf 8389501005))) (node (node (lf 1812062219) (lf 123154362794038) (lf 1812062219) (lf 1812062219)) (node (lf 131403384938639) (lf 9298122885732774887482) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761491) (lf 108861046964236) (lf 1761491) (lf 1761491)) (node (lf 2072821) (lf 108864268189756) (lf 2072821) (lf 2072821))) (node (node (lf 10403094675) (lf 17046683655) (lf 10403094675) (lf 10403094675)) (node (lf 34638710399019) (lf 1022425976460066828) (lf 34638710399019) (lf 34638710399019)) (node (lf 23220273178) (lf 87970862596116) (lf 23220273178) (lf 23220273178)) (lf 3211535)) (node (node (lf 33537319477261) (lf 963869282075574316) (lf 33537319477261) (lf 33537319477261)) (node (lf 8412634141899923931268) (lf 1130506871300915232) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 57731273252903) (lf 114359276273686) (lf 57731273252903) (lf 57731273252903)) (lf 3162439))) (node (node (node (lf 1335443) (lf 9060139036) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 9371873829932193398836) (lf 7046897705) (lf 7046897705)) (node (lf 44535523106831) (lf 1818723) (lf 44535523106831) (lf 44535523106831)) (node (lf 8523735087) (lf 8560136018197622521894) (lf 8523735087) (lf 8523735087))) (node (node (lf 81000833945388945089052676) (lf 1135009369739460666) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 3959873587) (lf 9371954907919625748556) (lf 3959873587) (lf 3959873587)) (node (lf 14832672917) (lf 6493974567954688507918) (lf 14832672917) (lf 14832672917)) (node (lf 2072827) (lf 14899970110) (lf 2072827) (lf 2072827))) (node (node (lf 12147957909) (lf 98959670804508) (lf 12147957909) (lf 12147957909)) (node (lf 1548349) (lf 1022425976594284558) (lf 1548349) (lf 1548349)) (node (lf 17114587351) (lf 101165002326036) (lf 17114587351) (lf 17114587351)) (lf 3277083)) (node (node (lf 87971266216078) (lf 1135019264605519916) (lf 87971266216078) (lf 87971266216078)) (node (lf 7896134315035445444742) (lf 1022435873675477028) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1908841) (lf 990906277566218266) (lf 1908841) (lf 1908841)) (lf 3473751))) (node (node (node (lf 581639) (lf 102263641554988) (lf 581639) (lf 581639)) (node (lf 3959775243) (lf 963882476215304246) (lf 3959775243) (lf 3959775243)) (node (lf 131405532684431) (lf 990873291277369356) (lf 131405532684431) (lf 131405532684431)) (node (lf 1657384043480219696) (lf 103365904662576) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 13892722831) (lf 13825531982) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740197) (lf 9372081009808703979598) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804653084887) (lf 101164599672846) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089087) (lf 990910678565584966) (lf 2089087) (lf 2089087))) (node (node (lf 3825410069) (lf 12482723868) (lf 3825410069) (lf 3825410069)) (node (lf 34638576148527) (lf 15234924564) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709890961569) (lf 14899380244) (lf 123709890961569) (lf 123709890961569)) (lf 3440941)) (node (node (lf 1843361) (lf 9371756733043346669614) (lf 1843361) (lf 1843361)) (node (lf 13490512069) (lf 124809469362224) (lf 13490512069) (lf 13490512069)) (node (lf 893027) (lf 10737926176) (lf 893027) (lf 893027)) (lf 3490145))) (node (node (node (lf 1384583) (lf 11678048302) (lf 1384583) (lf 1384583)) (node (lf 1433647) (lf 15435874358) (lf 1433647) (lf 1433647)) (node (lf 101553310987325458780586000) (lf 990879888347234316) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2056439) (lf 936849882932035640) (lf 2056439) (lf 2056439))) (node (node (lf 5436219409) (lf 1035953267681312868) (lf 5436219409) (lf 5436219409)) (node (lf 34638441930791) (lf 139653278580836) (lf 34638441930791) (lf 34638441930791)) (node (lf 9076798002144061472918) (lf 6936651393026784149524) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3449251) (lf 1818844) (lf 3449251) (lf 3449251))) (node (node (lf 1269787) (lf 15301640220) (lf 1269787) (lf 1269787)) (node (lf 4765294659) (lf 16845553686) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 6789194535126662774806) (lf 1859779) (lf 1859779)) (lf 3309881)) (node (node (lf 88255274378863047984037892) (lf 8265069182209072152622) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13893214411) (lf 1022425979681292348) (lf 13893214411) (lf 13893214411)) (node (lf 1958091) (lf 6789194542823244169252) (lf 1958091) (lf 1958091)) (lf 3285391)))) (node (node (node (node (lf 548899) (lf 3539325) (lf 548899) (lf 548899)) (node (lf 1035923583082487942) (lf 8264979113515059462196) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130306155323533) (lf 1044959922079203408) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 127554355527716) (lf 15906676941) (lf 15906676941))) (node (node (lf 11476770955) (lf 1105974) (lf 11476770955) (lf 11476770955)) (node (lf 1071953480082866318) (lf 9371954898024021098554) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 14430134419) (lf 118756651761676) (lf 14430134419) (lf 14430134419)) (node (lf 2007221) (lf 118759872987196) (lf 2007221) (lf 2007221))) (node (node (lf 12013723795) (lf 3624239132) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455804051482) (lf 1044959917515800588) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 16980386013) (lf 990882087907393556) (lf 16980386013) (lf 16980386013)) (lf 3178773)) (node (node (lf 10478020865789331144716) (lf 1144013269854748716) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 98531217785703672605851654) (lf 1022435873407041568) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 131407277777095) (lf 127553416003606) (lf 131407277777095) (lf 131407277777095)) (lf 3342663))) (node (node (node (lf 1089541) (lf 125353251864604) (lf 1089541) (lf 1089541)) (node (lf 15637749927) (lf 123157382692916) (lf 15637749927) (lf 15637749927)) (node (lf 114912858300615) (lf 16846225512) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040911023) (lf 108862791794726) (lf 16040911023) (lf 16040911023))) (node (node (lf 79174300680324) (lf 1026932874152804428) (lf 79174300680324) (lf 79174300680324)) (node (lf 12148170899) (lf 138552156323916) (lf 12148170899) (lf 12148170899)) (node (lf 990910679371776148) (lf 8560027918612425900046) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 208915598835820) (lf 7969885260326791331908) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10256777027746147745798) (lf 1144013269854748700) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 33539064438813) (lf 16845488142) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332287299617) (lf 103364025614356) (lf 53332287299617) (lf 53332287299617)) (lf 3178785)) (node (node (lf 122056529330318) (lf 14362001452) (lf 122056529330318) (lf 122056529330318)) (node (lf 8486466157489704943750) (lf 16845668388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274537) (lf 14765211674) (lf 7047274537) (lf 7047274537)) (lf 3277145))) (node (node (node (lf 1630343) (lf 360453) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 13825065014) (lf 12550758563) (lf 12550758563)) (node (lf 8781650092566125297806) (lf 675616914080448524) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 958515) (lf 108863462883376) (lf 958515) (lf 958515))) (node (node (lf 13892968591) (lf 1035945571099918422) (lf 13892968591) (lf 13892968591)) (node (lf 99517816152213) (lf 126458199326806) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 9529966606) (lf 135804250415255) (lf 135804250415255)) (node (lf 210015244632126) (lf 14899789894) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 5973155865) (lf 13690830876) (lf 5973155865) (lf 5973155865)) (node (lf 1432179320012849198) (lf 1022407285433204758) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 8302034753247350751392) (lf 84672461881366) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3440943)) (node (node (lf 11208532131) (lf 11677384750) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 1022420481854636088) (lf 14027399365) (lf 14027399365)) (node (lf 909355) (lf 108862389141536) (lf 909355) (lf 909355)) (lf 3457381))) (node (node (node (lf 1384581) (lf 1144009971924451374) (lf 1384581) (lf 1384581)) (node (lf 26941189316623) (lf 1144052852273938486) (lf 26941189316623) (lf 26941189316623)) (node (lf 123709085573321) (lf 90169349013516) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056419) (lf 990906279579484216) (lf 2056419) (lf 2056419))) (node (node (lf 14026940559) (lf 1135032459349426276) (lf 14026940559) (lf 14026940559)) (node (lf 34638307581975) (lf 9372081023002843512934) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348761) (lf 5903651739295679725588) (lf 53332287348761) (lf 53332287348761)) (lf 3383707)) (node (node (lf 10404224881745549475850) (lf 1135033558256893980) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 8338874188302428700867) (lf 1130506870898262042) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076773038304280644) (lf 7674674279463350894614) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473723)) (node (node (lf 810740302977712260) (lf 117659421818926) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 13893197963) (lf 15235252284) (lf 13893197963) (lf 13893197963)) (node (lf 2056395) (lf 96768029491236) (lf 2056395) (lf 2056395)) (lf 3457393))))) (node (node (node (node (node (lf 155653) (lf 3473779) (lf 155653) (lf 155653)) (node (lf 1368103) (lf 125356003328046) (lf 1368103) (lf 1368103)) (node (lf 12249124497688531386436) (lf 1022425980218163268) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 893029) (lf 7674692301558441803812) (lf 893029) (lf 893029))) (node (node (lf 1384601) (lf 1026919680013271092) (lf 1384601) (lf 1384601)) (node (lf 91277957880799342247591950) (lf 9371864826031473524794) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 941365585509941392) (lf 990895281510252556) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1728691) (lf 1044957171689521208) (lf 1728691) (lf 1728691))) (node (node (lf 14027071633) (lf 15435874311) (lf 14027071633) (lf 14027071633)) (node (lf 11511025036863824265240) (lf 1022401787203895308) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14564384969) (lf 8559982885914686996500) (lf 14564384969) (lf 14564384969)) (lf 3293449)) (node (node (lf 18143888236557) (lf 837765192095219756) (lf 18143888236557) (lf 18143888236557)) (node (lf 11953940561512800755716) (lf 1044959918455324698) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 128108474179749) (lf 936831191234363414) (lf 128108474179749) (lf 128108474179749)) (lf 3547567))) (node (node (node (lf 1597573) (lf 3473791) (lf 1597573) (lf 1597573)) (node (lf 3825541159) (lf 8265060178308352278580) (lf 3825541159) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 124809469689944) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1040495) (lf 96768163708966) (lf 1040495) (lf 1040495))) (node (node (lf 11476885643) (lf 927843786745823290) (lf 11476885643) (lf 11476885643)) (node (lf 11215841098488869093392) (lf 9372080998813587701818) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14161584277) (lf 999880490666328078) (lf 14161584277) (lf 14161584277)) (node (lf 7986798679) (lf 127555966140476) (lf 7986798679) (lf 7986798679))) (node (node (lf 1220629) (lf 360476) (lf 1220629) (lf 1220629)) (node (lf 103916399648923) (lf 1022401787338113038) (lf 103916399648923) (lf 103916399648923)) (node (lf 140202833862871) (lf 7674638249566820237332) (lf 140202833862871) (lf 140202833862871)) (lf 3162391)) (node (node (lf 10805764239) (lf 139646432886828) (lf 10805764239) (lf 10805764239)) (node (lf 118211393167559) (lf 16845635616) (lf 118211393167559) (lf 118211393167559)) (node (lf 135805726941351) (lf 747682204699901978) (lf 135805726941351) (lf 135805726941351)) (lf 3359055))) (node (node (node (lf 1155205) (lf 138547391594524) (lf 1155205) (lf 1155205)) (node (lf 15637815465) (lf 139650057355316) (lf 15637815465) (lf 15637815465)) (node (lf 131406606508239) (lf 5682263784414951669772) (lf 131406606508239) (lf 131406606508239)) (node (lf 7315726417) (lf 14899527718) (lf 7315726417) (lf 7315726417))) (node (node (lf 9961448974183116652550) (lf 1144026464464650316) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538930286629) (lf 9371909873022863589454) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761367) (lf 91268994875406) (lf 1761367) (lf 1761367)) (node (lf 139104664395965) (lf 8560262135479863541828) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 963853893275631750) (lf 123151745204252) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570810909) (lf 1022418280415428628) (lf 68723570810909) (lf 68723570810909)) (node (lf 123710025212121) (lf 8560181044298291658772) (lf 123710025212121) (lf 123710025212121)) (lf 3309861)) (node (node (lf 1297054836503805968) (lf 15435874348) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 7047028807) (lf 1022425978204897318) (lf 7047028807) (lf 7047028807)) (node (lf 128108541542600) (lf 91270202834976) (lf 128108541542600) (lf 128108541542600)) (lf 3473755))) (node (node (node (lf 204817) (lf 837765197128482862) (lf 204817) (lf 204817)) (node (lf 33538393350181) (lf 1135024762163740726) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436465229) (lf 7674539165976971395084) (lf 5436465229) (lf 5436465229)) (node (lf 811059) (lf 1044957171152650288) (lf 811059) (lf 811059))) (node (node (lf 3288473615) (lf 1144031962157006934) (lf 3288473615) (lf 3288473615)) (node (lf 103915996881045) (lf 125359358771296) (lf 103915996881045) (lf 103915996881045)) (node (lf 122609976533143) (lf 999917874062229518) (lf 122609976533143) (lf 122609976533143)) (node (lf 140204511772894) (lf 122060556337232) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 10805780629) (lf 1026933971449659420) (lf 10805780629) (lf 10805780629)) (node (lf 103366442483872) (lf 1022425977131155478) (lf 103366442483872) (lf 103366442483872)) (node (lf 1859683) (lf 87970996813846) (lf 1859683) (lf 1859683)) (lf 3424565)) (node (node (lf 12013887651) (lf 9297996778346138517550) (lf 12013887651) (lf 12013887651)) (node (lf 15638143177) (lf 1022431476971077688) (lf 15638143177) (lf 15638143177)) (node (lf 1958125) (lf 118757993938976) (lf 1958125) (lf 1958125)) (lf 3457383)))) (node (node (node (node (lf 286727) (lf 3219847) (lf 286727) (lf 286727)) (node (lf 88859811120682653817520134) (lf 139649654702126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082829) (lf 1022435875957178438) (lf 114912724082829) (lf 114912724082829)) (node (lf 8389501029) (lf 11006361636) (lf 8389501029) (lf 8389501029))) (node (node (lf 1138699) (lf 12080021511) (lf 1138699) (lf 1138699)) (node (lf 97318524477583) (lf 9298086856935755857978) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 122055186432012) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 12616974396) (lf 8389566517) (lf 8389566517))) (node (node (lf 1812111379) (lf 16912539772) (lf 1812111379) (lf 1812111379)) (node (lf 12416622745) (lf 1022418279878557708) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905540248) (lf 7674566191972782178324) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3260685)) (node (node (lf 33537051025421) (lf 1144009971319816236) (lf 33537051025421) (lf 33537051025421)) (node (lf 13758963909) (lf 1022413883174158368) (lf 13758963909) (lf 13758963909)) (node (lf 9003056068993060733092) (lf 108861718052886) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3260741))) (node (node (node (lf 1204363) (lf 95666571690012) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 8265069185507607035956) (lf 7046766629) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 127558584336488) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449927759) (lf 8560118003799113007142) (lf 7449927759) (lf 7449927759))) (node (node (lf 24740957921293) (lf 12483338298) (lf 24740957921293) (lf 24740957921293)) (node (lf 1466419) (lf 117661435084876) (lf 1466419) (lf 1466419)) (node (lf 16443449541) (lf 7305586271203111387150) (lf 16443449541) (lf 16443449541)) (node (lf 17114783959) (lf 1044949469739221054) (lf 17114783959) (lf 17114783959))) (node (node (lf 10182836931262867980292) (lf 927837185984806940) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1126003273486385306) (lf 1022413881966198798) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 17114603743) (lf 7674674278363839266836) (lf 17114603743) (lf 17114603743)) (lf 3293463)) (node (node (lf 14966546583) (lf 1135009369000722476) (lf 14966546583) (lf 14966546583)) (node (lf 127007486173379) (lf 1022420480512458788) (lf 127007486173379) (lf 127007486173379)) (node (lf 8781695141208057757862) (lf 103364428267546) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3178833))) (node (node (node (lf 122887) (lf 98964972404780) (lf 122887) (lf 122887)) (node (lf 3154485291) (lf 12482723894) (lf 3154485291) (lf 3154485291)) (node (lf 113813078204559) (lf 6936642381429482881036) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577299093589848621104) (lf 8560118009296671146032) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 9961593105863866925062) (lf 1035941173053407310) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 93091568025198314593337380) (lf 126457662455886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 122610110882003) (lf 96766553096206) (lf 122610110882003) (lf 122610110882003)) (node (lf 1139548161054572732) (lf 999913479773749318) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3825410071) (lf 139646432886812) (lf 3825410071) (lf 3825410071)) (node (lf 139100906021045) (lf 1022435872601735188) (lf 139100906021045) (lf 139100906021045)) (node (lf 123710025179297) (lf 114359142055956) (lf 123710025179297) (lf 123710025179297)) (lf 3260711)) (node (node (lf 1319065) (lf 6862999539014284247086) (lf 1319065) (lf 1319065)) (node (lf 5973352521) (lf 124806381420592) (lf 5973352521) (lf 5973352521)) (node (lf 128108541313192) (lf 101165807632416) (lf 128108541313192) (lf 128108541313192)) (lf 3375457))) (node (node (node (lf 79791760605869320014184452) (lf 1026916381478387758) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421238059478307651620) (lf 1144037459110920246) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5436465169) (lf 6493974566855176880140) (lf 5436465169) (lf 5436465169)) (node (lf 2007267) (lf 7674692312553558081592) (lf 2007267) (lf 2007267))) (node (node (lf 5435957261) (lf 15033491552) (lf 5435957261) (lf 5435957261)) (node (lf 9002839869819446395028) (lf 139653010145376) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8191327264458147414166) (lf 127552879132686) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3227907) (lf 14765719640) (lf 3227907) (lf 3227907))) (node (node (lf 14563942553) (lf 14362001436) (lf 14563942553) (lf 14563942553)) (node (lf 12349472928) (lf 124809469149206) (lf 12349472928) (lf 12349472928)) (node (lf 811043) (lf 7674593214670058078230) (lf 811043) (lf 811043)) (lf 3178809)) (node (node (lf 55528357437477) (lf 112161863598126) (lf 55528357437477) (lf 55528357437477)) (node (lf 630859) (lf 16845832248) (lf 630859) (lf 630859)) (node (lf 1941675) (lf 127554087092256) (lf 1941675) (lf 1941675)) (lf 3391851)))) (node (node (node (node (lf 548875) (lf 3441021) (lf 548875) (lf 548875)) (node (lf 783718705347707014) (lf 1008905279020384308) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 114912724033677) (lf 1022435876628267088) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389500973) (lf 14765293604) (lf 8389500973) (lf 8389500973))) (node (node (lf 2885804043) (lf 126452763508790) (lf 2885804043) (lf 2885804043)) (node (lf 792729753094504590) (lf 9371909862027747311674) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 1728707) (lf 990906276626694156) (lf 1728707) (lf 1728707)) (node (lf 16980549813) (lf 990906279847919676) (lf 16980549813) (lf 16980549813))) (node (node (lf 12013707411) (lf 1144052852743716988) (lf 12013707411) (lf 12013707411)) (node (lf 34638710399003) (lf 1022431474018287628) (lf 34638710399003) (lf 34638710399003)) (node (lf 190221015138330) (lf 6789140490831622602772) (lf 190221015138330) (lf 190221015138330)) (lf 3244303)) (node (node (lf 33537050976269) (lf 1008905279020367916) (lf 33537050976269) (lf 33537050976269)) (node (lf 1630279) (lf 124805307678752) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 118757322850326) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211591))) (node (node (node (lf 1597587) (lf 112159112134684) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 117659824472116) (lf 11342766245) (lf 11342766245)) (node (lf 12322920481182758551622) (lf 1859806) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7449731119) (lf 103365233573926) (lf 7449731119) (lf 7449731119))) (node (node (lf 81000834017446539126980612) (lf 1144016568994218042) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691405347) (lf 125358016593996) (lf 3691405347) (lf 3691405347)) (node (lf 16443482261) (lf 7674566188674247294990) (lf 16443482261) (lf 16443482261)) (node (lf 2089211) (lf 1802302) (lf 2089211) (lf 2089211))) (node (node (lf 810731505810817156) (lf 837768490630152220) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 33539064504365) (lf 1022431474152505358) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114587343) (lf 7674692292762348781588) (lf 17114587343) (lf 17114587343)) (lf 3375389)) (node (node (lf 999887088542466190) (lf 963883575726948396) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 8486430125394151096454) (lf 124809469263908) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274597) (lf 8560226083593100328986) (lf 7047274597) (lf 7047274597)) (lf 3178841))) (node (node (node (lf 1171591) (lf 112159112134700) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 13690830902) (lf 11745452195) (lf 11745452195)) (node (lf 8781650092566125297862) (lf 8559955859918876213260) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 974965) (lf 122057602351152) (lf 974965) (lf 974965))) (node (node (lf 11745222795) (lf 1135020364855738446) (lf 11745222795) (lf 11745222795)) (node (lf 101716973740181) (lf 123159664394326) (lf 101716973740181) (lf 101716973740181)) (node (lf 122610110881943) (lf 8560136005003482988558) (lf 122610110881943) (lf 122610110881943)) (node (lf 210015244697710) (lf 999917877820325958) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 5972893717) (lf 1144016568389681180) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 16845537300) (lf 69823216705591) (lf 69823216705591)) (node (lf 123709890896033) (lf 127553281785876) (lf 123709890896033) (lf 123709890896033)) (lf 3457325)) (node (node (lf 15100813457) (lf 927837185984872494) (lf 15100813457) (lf 15100813457)) (node (lf 14027399367) (lf 1044959919931719728) (lf 14027399367) (lf 14027399367)) (node (lf 893003) (lf 7674728328156437577760) (lf 893003) (lf 893003)) (lf 3514795))) (node (node (node (lf 1646727) (lf 1135002772535476270) (lf 1646727) (lf 1646727)) (node (lf 26941189349415) (lf 1135033558256894006) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912858317001) (lf 87970325725196) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023651) (lf 12348538936) (lf 2023651) (lf 2023651))) (node (node (lf 9731956877) (lf 15301640197) (lf 9731956877) (lf 9731956877)) (node (lf 34638441930775) (lf 9372081021903331885156) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798001593970114710) (lf 7969669061156398088212) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3482023) (lf 15571058792) (lf 3482023) (lf 3482023))) (node (node (lf 1946378259) (lf 1135032458745249820) (lf 1946378259) (lf 1946378259)) (node (lf 13356277955) (lf 1022405086678351898) (lf 13356277955) (lf 13356277955)) (node (lf 1859747) (lf 7674638250666331865110) (lf 1859747) (lf 1859747)) (lf 3359035)) (node (node (lf 88255274414891845003001860) (lf 8486430111093989425198) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13758980291) (lf 1022431477239513148) (lf 13758980291) (lf 13758980291)) (node (lf 1958059) (lf 7674638258362913259556) (lf 1958059) (lf 1958059)) (lf 3375473)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 102266661453876) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130306960629957) (lf 13959454800) (lf 130306960629957) (lf 130306960629957)) (node (lf 16980484301) (lf 6789194543922755797030) (lf 16980484301) (lf 16980484301))) (node (node (lf 13624254603) (lf 138547391594550) (lf 13624254603) (lf 13624254603)) (node (lf 1071953480082833550) (lf 125356808634426) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14832836819) (lf 1044956069225103372) (lf 14832836819) (lf 14832836819)) (node (lf 2023543) (lf 1044956072446328892) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 102258474057756) (lf 14161207443) (lf 14161207443)) (node (lf 11584834534455803985946) (lf 15234859020) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 139103322218701) (lf 8560027921910960783380) (lf 139103322218701) (lf 139103322218701)) (lf 3195157)) (node (node (lf 10478020867438799912972) (lf 102258474139692) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 98531217821732469624815622) (lf 124809335013408) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407277777063) (lf 6936696432321592819738) (lf 131407277777063) (lf 131407277777063)) (lf 3375437))) (node (node (node (lf 106501) (lf 229381) (lf 106501) (lf 106501)) (node (lf 11879653541) (lf 9298167918430513791028) (lf 11879653541) (lf 11879653541)) (node (lf 114912858300559) (lf 5903597691702104670220) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718415) (lf 990906278371524646) (lf 17114718415) (lf 17114718415))) (node (node (lf 918813498284261508) (lf 13690830853) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824099) (lf 139651667968076) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269854691476) (lf 90169483231246) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1711436585663037500) (lf 108864805060676) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 84023517546404981246148614) (lf 102258474139676) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 68723570860077) (lf 1022399588717477908) (lf 68723570860077) (lf 68723570860077)) (node (lf 193520556769360) (lf 122055723302932) (lf 193520556769360) (lf 193520556769360)) (lf 3211553)) (node (node (lf 122056126677134) (lf 1144031961552699436) (lf 122056126677134) (lf 122056126677134)) (node (lf 1646665) (lf 1022413883576811558) (lf 1646665) (lf 1646665)) (node (lf 7047258185) (lf 14899429402) (lf 7047258185) (lf 7047258185)) (lf 3342681))) (node (node (node (lf 204807) (lf 1089580) (lf 204807) (lf 204807)) (node (lf 12550758539) (lf 1135020364117164086) (lf 12550758539) (lf 12550758539)) (node (lf 8781650092566125265038) (lf 82472767504396) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974947) (lf 990906279042613296) (lf 974947) (lf 974947))) (node (node (lf 7600842263877932630150) (lf 14362001413) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 103916265447589) (lf 9298194958719975735382) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631495) (lf 107761669537806) (lf 122609976631495) (lf 122609976631495)) (node (lf 1720444884563640382) (lf 127556637229126) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10268893333) (lf 1135019264605519900) (lf 10268893333) (lf 10268893333)) (node (lf 12685090993) (lf 1022408384944848918) (lf 12685090993) (lf 12685090993)) (node (lf 1013431976714764448) (lf 6125039690877872898070) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3457327)) (node (node (lf 11476967587) (lf 1135002771930923054) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 1130506872911527992) (lf 14564270277) (lf 14564270277)) (node (lf 811083) (lf 7969930276531855818784) (lf 811083) (lf 811083)) (lf 3539301))) (node (node (node (lf 1646725) (lf 98964972421172) (lf 1646725) (lf 1646725)) (node (lf 34637904994319) (lf 7600977394952135344186) (lf 34637904994319) (lf 34637904994319)) (node (lf 123709085573265) (lf 747674508118507532) (lf 123709085573265) (lf 123709085573265)) (node (lf 2056403) (lf 8560226100085774745656) (lf 2056403) (lf 2056403))) (node (node (lf 10805715085) (lf 1144039658604183652) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 139654889193596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 12691792317210438467608) (lf 6493947549655459119124) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3178761)) (node (node (lf 12550627475) (lf 16912449564) (lf 12550627475) (lf 12550627475)) (node (lf 1613893) (lf 1022425977399590938) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280612) (lf 990893083158052886) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3506491)) (node (node (lf 1026913085091496068) (lf 9298122879135705120814) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1679437) (lf 16845865020) (lf 1679437) (lf 1679437)) (node (lf 2056363) (lf 7674674287159932289060) (lf 2056363) (lf 2056363)) (lf 3482023))))) (node (node (node (node (node (lf 548869) (lf 3252619) (lf 548869) (lf 548869)) (node (lf 56628540203047) (lf 9371972905825460846638) (lf 56628540203047) (lf 56628540203047)) (node (lf 12249124497688531386380) (lf 15235317828) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1024109) (lf 999902482375606308) (lf 1024109) (lf 1024109))) (node (node (lf 1646745) (lf 1035926879268028468) (lf 1646745) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 7896134307331279798330) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1008921229322190992) (lf 999902480764993548) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 9224480056518695862450) (lf 14899675192) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14027202705) (lf 1135033558861054054) (lf 14027202705) (lf 14027202705)) (node (lf 1405154423445192728) (lf 1022405085738827788) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 14564384921) (lf 84672327663636) (lf 14564384921) (lf 14564384921)) (lf 3326217)) (node (node (lf 33537319477275) (lf 1008901980485435436) (lf 33537319477275) (lf 33537319477275)) (node (lf 13758931139) (lf 15234973722) (lf 13758931139) (lf 13758931139)) (node (lf 9003074085041039229124) (lf 10066837526) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178821))) (node (node (node (lf 1138823) (lf 3506559) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 112162266251316) (lf 7046766631) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 1044959922616074328) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909391) (lf 6936804525309719674918) (lf 909391) (lf 909391))) (node (node (lf 13624369291) (lf 927843786880041018) (lf 13624369291) (lf 13624369291)) (node (lf 11879702697) (lf 7896134317226884448332) (lf 11879702697) (lf 11879702697)) (node (lf 14832836805) (lf 8559955861018387841038) (lf 14832836805) (lf 14832836805)) (node (lf 7986798647) (lf 13153894462) (lf 7986798647) (lf 7986798647))) (node (node (lf 83417800140907063963435012) (lf 138546786959388) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103916399583387) (lf 1022405085873045518) (lf 103916399583387) (lf 103916399583387)) (node (lf 15101321431) (lf 999895884231999508) (lf 15101321431) (lf 15101321431)) (lf 3211543)) (node (node (lf 14966595735) (lf 927843783054671916) (lf 14966595735) (lf 14966595735)) (node (lf 127007486189767) (lf 1022408385884373028) (lf 127007486189767) (lf 127007486189767)) (node (lf 135805189808295) (lf 91269800181786) (lf 135805189808295) (lf 135805189808295)) (lf 3408207))) (node (node (node (lf 1220741) (lf 139646903238684) (lf 1220741) (lf 1220741)) (node (lf 15637881001) (lf 9372080995515052818484) (lf 15637881001) (lf 15637881001)) (node (lf 122609573945487) (lf 5903624713299868942348) (lf 122609573945487) (lf 122609573945487)) (node (lf 7047094321) (lf 127554489745446) (lf 7047094321) (lf 7047094321))) (node (node (lf 9961593089371192508422) (lf 963883579015348302) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 33538930286613) (lf 123159127523406) (lf 33538930286613) (lf 33538930286613)) (node (lf 48934106488855) (lf 7674638246268285353998) (lf 48934106488855) (lf 48934106488855)) (node (lf 139104127525053) (lf 14765555780) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1253401) (lf 126450682740764) (lf 1253401) (lf 1253401)) (node (lf 68723570745373) (lf 1022420479438716948) (lf 68723570745373) (lf 68723570745373)) (node (lf 123710025212113) (lf 108861583835156) (lf 123710025212113) (lf 123710025212113)) (lf 3326245)) (node (node (lf 10625756950164750401552) (lf 16912449580) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436416069) (lf 1022431475763118118) (lf 5436416069) (lf 5436416069)) (node (lf 128108541542568) (lf 7674638256163890004000) (lf 128108541542568) (lf 128108541542568)) (lf 3490139))) (node (node (node (lf 335889) (lf 927837189676056622) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 1144031961552699446) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412361) (lf 990876589812301836) (lf 53331750412361) (lf 53331750412361)) (node (lf 679987) (lf 14899609648) (lf 679987) (lf 679987))) (node (node (lf 5435957263) (lf 1026943869403299936) (lf 5435957263) (lf 5435957263)) (node (lf 6936804533563976614036) (lf 9371972933313251541088) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 135804653068439) (lf 118756785979406) (lf 135804653068439) (lf 135804653068439)) (node (lf 140204511707358) (lf 14765654096) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 12416393365) (lf 1035941170838618140) (lf 12416393365) (lf 12416393365)) (node (lf 12617973936) (lf 1022431474689376278) (lf 12617973936) (lf 12617973936)) (node (lf 827491) (lf 90170020102166) (lf 827491) (lf 827491)) (lf 3473717)) (node (node (lf 8338730055520019054755) (lf 9371783754641110941742) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8560262142083443769540) (lf 1022435875017654328) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1941731) (lf 1044956070567280672) (lf 1941731) (lf 1941731)) (lf 3260777)))) (node (node (node (node (lf 548871) (lf 3375485) (lf 548871) (lf 548871)) (node (lf 88859811120685952419553286) (lf 9372080992216517935150) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 121509793849485) (lf 124809469542470) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 990906278237306916) (lf 7315693645) (lf 7315693645))) (node (node (lf 1006739467) (lf 12080701492) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221927) (lf 9371873833230728282170) (lf 131403519221927) (lf 131403519221927)) (node (lf 712787) (lf 9395748876) (lf 712787) (lf 712787)) (node (lf 7852564533) (lf 7969876248729490063420) (lf 7852564533) (lf 7852564533))) (node (node (lf 1812127763) (lf 17046683653) (lf 1812127763) (lf 1812127763)) (node (lf 101716906541208) (lf 1022420478901846028) (lf 101716906541208) (lf 101716906541208)) (node (lf 23220338762) (lf 7969714097152671875092) (lf 23220338762) (lf 23220338762)) (lf 3293453)) (node (node (lf 18143888187405) (lf 837768490630152236) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840344261) (lf 1022418281220735008) (lf 125907840344261) (lf 125907840344261)) (node (lf 9003074083391570215076) (lf 999913476552523798) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3293509))) (node (node (node (lf 1335435) (lf 98964972404764) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 113261777895476) (lf 3825606697) (lf 3825606697)) (node (lf 1695823) (lf 1859804) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 101166210285606) (lf 7449927727) (lf 7449927727))) (node (node (lf 42334217805837) (lf 12483354682) (lf 42334217805837) (lf 42334217805837)) (node (lf 3691421747) (lf 9371909871923351961676) (lf 3691421747) (lf 3691421747)) (node (lf 14564237461) (lf 999881590177972238) (lf 14564237461) (lf 14564237461)) (node (lf 16577781975) (lf 13959299134) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182836931263069331460) (lf 11677319196) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 9224218816401005428890) (lf 1022418280012775438) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 140202699579599) (lf 7969822183543728963604) (lf 140202699579599) (lf 140202699579599)) (lf 3326231)) (node (node (lf 14966546575) (lf 1144016568389681196) (lf 14966546575) (lf 14966546575)) (node (lf 127008023044291) (lf 124805576114212) (lf 127008023044291) (lf 127008023044291)) (node (lf 9076843046387410583718) (lf 122056125956122) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3244369))) (node (node (node (lf 188423) (lf 8925921324) (lf 188423) (lf 188423)) (node (lf 3959791659) (lf 1135009369000722486) (lf 3959791659) (lf 3959791659)) (node (lf 131406606491847) (lf 7231790286609372577804) (lf 131406606491847) (lf 131406606491847)) (node (lf 1657385143260282928) (lf 101166881374256) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 96216999387275) (lf 13825064965) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593222676) (lf 138552290541646) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 119311441748119) (lf 999900281875922958) (lf 119311441748119) (lf 119311441748119)) (node (lf 1139548160517701820) (lf 8560226107782356140102) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 5972893719) (lf 918836583665713180) (lf 5972893719) (lf 5972893719)) (node (lf 16980091061) (lf 124809469132820) (lf 16980091061) (lf 16980091061)) (node (lf 123710025113761) (lf 118757188632596) (lf 123710025113761) (lf 123710025113761)) (lf 3309863)) (node (node (lf 1319057) (lf 7896017207143898185774) (lf 1319057) (lf 1319057)) (node (lf 7047094345) (lf 1022425978875985968) (lf 7047094345) (lf 7047094345)) (node (lf 128108407095464) (lf 990895282852429856) (lf 128108407095464) (lf 128108407095464)) (lf 3408225))) (node (node (node (lf 1187975) (lf 11677319173) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 1035953265466703926) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 6510223437) (lf 6936696424625011425292) (lf 6510223437) (lf 6510223437)) (node (lf 2007251) (lf 8560136028093227171896) (lf 2007251) (lf 2007251))) (node (node (lf 3288604689) (lf 1144037459580928096) (lf 3288604689) (lf 3288604689)) (node (lf 9002857884217955877012) (lf 126459138850916) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9076798002144061571222) (lf 5903633724897170210836) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3260675) (lf 14899937368) (lf 3260675) (lf 3260675))) (node (node (lf 14564139161) (lf 15033171996) (lf 14564139161) (lf 14564139161)) (node (lf 103366442483872) (lf 1044959918186889238) (lf 103366442483872) (lf 103366442483872)) (node (lf 1876195) (lf 990883187553255446) (lf 1876195) (lf 1876195)) (lf 3211577)) (node (node (lf 55528894341157) (lf 9371864819434403758126) (lf 55528894341157) (lf 55528894341157)) (node (lf 647243) (lf 1022424880169648188) (lf 647243) (lf 647243)) (node (lf 1958115) (lf 8560036937906308562980) (lf 1958115) (lf 1958115)) (lf 3457387)))) (node (node (node (node (lf 286739) (lf 3473789) (lf 286739) (lf 286739)) (node (lf 8486285992611741450374) (lf 12080037940) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 130306960662733) (lf 124809335406672) (lf 130306960662733) (lf 130306960662733)) (node (lf 7315497005) (lf 1044957170347343908) (lf 7315497005) (lf 7315497005))) (node (node (lf 9597722763) (lf 126452897726518) (lf 9597722763) (lf 9597722763)) (node (lf 1071953480082866342) (lf 123157785346106) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 1728659) (lf 8560226075896518934540) (lf 1728659) (lf 1728659)) (node (lf 2007269) (lf 8560226102284798001212) (lf 2007269) (lf 2007269))) (node (node (lf 14161191059) (lf 1144052852877934716) (lf 14161191059) (lf 14161191059)) (node (lf 33539064422427) (lf 1022435872064864268) (lf 33539064422427) (lf 33539064422427)) (node (lf 190221015138330) (lf 7231862348601457147924) (lf 190221015138330) (lf 190221015138330)) (lf 3260687)) (node (node (lf 10478020867438799962132) (lf 12080021548) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 56630687948871) (lf 1022425977802244128) (lf 56630687948871) (lf 56630687948871)) (node (lf 108203214782563847118798886) (lf 14765178902) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3260743))) (node (node (node (lf 1597603) (lf 113258757996572) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 9298122882434240004148) (lf 11879653543) (lf 11879653543)) (node (lf 12322920481182758551566) (lf 2056414) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 17114718439) (lf 936839987327385638) (lf 17114718439) (lf 17114718439))) (node (node (lf 81000834017453136196747268) (lf 927853682484691020) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12550840499) (lf 9371972922318135263308) (lf 12550840499) (lf 12550840499)) (node (lf 16443285653) (lf 87970459942926) (lf 16443285653) (lf 16443285653)) (node (lf 2056379) (lf 1818686) (lf 2056379) (lf 2056379))) (node (node (lf 1237015) (lf 1008905279020367900) (lf 1237015) (lf 1237015)) (node (lf 33539064504349) (lf 1044959917650018318) (lf 33539064504349) (lf 33539064504349)) (node (lf 1144037465621446862) (lf 990895282047123476) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3391773)) (node (node (lf 122056529363094) (lf 13825065004) (lf 122056529363094) (lf 122056529363094)) (node (lf 8486466154191170060422) (lf 1044959919126413348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 57731273498665) (lf 114359544709146) (lf 57731273498665) (lf 57731273498665)) (lf 3211609))) (node (node (node (lf 1237127) (lf 113258757996588) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 1144026463994478646) (lf 12550791339) (lf 12550791339)) (node (lf 8191291231262545068174) (lf 81373255860236) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 958563) (lf 11811668016) (lf 958563) (lf 958563))) (node (node (lf 13892706443) (lf 1144027564110495822) (lf 13892706443) (lf 13892706443)) (node (lf 103915996995749) (lf 125358687682646) (lf 103915996995749) (lf 103915996995749)) (node (lf 135804250415303) (lf 103363622961166) (lf 135804250415303) (lf 135804250415303)) (node (lf 1720444884563640382) (lf 8560262136579375169606) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 3825475609) (lf 927853678659469340) (lf 3825475609) (lf 3825475609)) (node (lf 69823216705583) (lf 1022401787874983958) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 6125012669280108625942) (lf 123709622460577) (lf 123709622460577)) (lf 3522861)) (node (node (lf 1335331) (lf 963865983540707374) (lf 1335331) (lf 1335331)) (node (lf 14564270279) (lf 15235153968) (lf 14564270279) (lf 14564270279)) (node (lf 892971) (lf 7969876233336327274528) (lf 892971) (lf 892971)) (lf 3539297))) (node (node (node (lf 1187973) (lf 1135002772669693998) (lf 1187973) (lf 1187973)) (node (lf 26941189349391) (lf 16912449590) (lf 26941189349391) (lf 26941189349391)) (node (lf 123709085573325) (lf 6936714439023520940044) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 107764488110136) (lf 2023635) (lf 2023635))) (node (node (lf 10805715087) (lf 15301910628) (lf 10805715087) (lf 10805715087)) (node (lf 31339772698647) (lf 138553901154406) (lf 31339772698647) (lf 31339772698647)) (node (lf 1777753) (lf 8559964871516177481748) (lf 1777753) (lf 1777753)) (node (lf 3514795) (lf 15571075176) (lf 3514795) (lf 3514795))) (node (node (lf 1946378251) (lf 1144039658134208540) (lf 1946378251) (lf 1946378251)) (node (lf 13624713411) (lf 1022418280818081818) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 96767089967126) (lf 1876069) (lf 1876069)) (lf 3391803)) (node (node (lf 99517145063587) (lf 113261375242286) (lf 99517145063587) (lf 99517145063587)) (node (lf 13758980235) (lf 1130522266342981692) (lf 13758980235) (lf 13758980235)) (node (lf 1859787) (lf 999895885305741348) (lf 1859787) (lf 1859787)) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3383707) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 9297996781644673400884) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 15235416144) (lf 121509793800333) (lf 121509793800333)) (node (lf 138554371768524) (lf 7674638259462424887334) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 10403045515) (lf 138547525812278) (lf 10403045515) (lf 10403045515)) (node (lf 1071952929991475342) (lf 126456320278586) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 14564352197) (lf 14765096972) (lf 14564352197) (lf 14564352197)) (node (lf 8523800679) (lf 14765490236) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013756563) (lf 112155286667292) (lf 12013756563) (lf 12013756563)) (node (lf 11584825526706189451290) (lf 16845471756) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 16980353229) (lf 90169885884436) (lf 16980353229) (lf 16980353229)) (lf 3227925)) (node (node (lf 10805797015) (lf 117653515976748) (lf 10805797015) (lf 10805797015)) (node (lf 98531217821735768226848774) (lf 124809469231136) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805324288199) (lf 7674566195271317061658) (lf 135805324288199) (lf 135805324288199)) (lf 3440973))) (node (node (node (lf 172037) (lf 1089564) (lf 172037) (lf 172037)) (node (lf 12416524453) (lf 125356405981236) (lf 12416524453) (lf 12416524453)) (node (lf 122609573945543) (lf 6493893502061884063756) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114718383) (lf 8560226090190170095654) (lf 17114718383) (lf 17114718383))) (node (node (lf 112159649513604) (lf 13691297868) (lf 112159649513604) (lf 112159649513604)) (node (lf 12550824083) (lf 9372081008709192351820) (lf 12550824083) (lf 12550824083)) (node (lf 1098997070428668052) (lf 7305658328797149446158) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 208915598835772) (lf 7969930296323065118788) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 10256777044238889312262) (lf 112155286749212) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 68723570860061) (lf 1022401787740766228) (lf 68723570860061) (lf 68723570860061)) (node (lf 193520556769312) (lf 9932619796) (lf 193520556769312) (lf 193520556769312)) (lf 3244321)) (node (node (lf 1318945) (lf 15033172012) (lf 1318945) (lf 1318945)) (node (lf 4899528773) (lf 1022418281623388198) (lf 4899528773) (lf 4899528773)) (node (lf 7047258153) (lf 127553684439066) (lf 7047258153) (lf 7047258153)) (lf 3359067))) (node (node (node (lf 335879) (lf 138547391594540) (lf 335879) (lf 335879)) (node (lf 837765199679471754) (lf 1144027563506122806) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8781650092016033906830) (lf 5903651734897633214476) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 974931) (lf 114361021104176) (lf 974931) (lf 974931))) (node (node (lf 1187857) (lf 14362386518) (lf 1187857) (lf 1187857)) (node (lf 103916265447573) (lf 138552827412566) (lf 103916265447573) (lf 103916265447573)) (node (lf 122609976631447) (lf 108861181181966) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204310388959) (lf 999917878491414608) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 10805780631) (lf 1144026463994478620) (lf 10805780631) (lf 10805780631)) (node (lf 12685090977) (lf 1130494776001740822) (lf 12685090977) (lf 12685090977)) (node (lf 1013431976714698912) (lf 6789122477532624715798) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522863)) (node (node (lf 12013838499) (lf 1144009971319881774) (lf 12013838499) (lf 12013838499)) (node (lf 15638012101) (lf 124806918291512) (lf 15638012101) (lf 15638012101)) (node (lf 811051) (lf 990906277968871456) (lf 811051) (lf 811051)) (lf 3359079))) (node (node (node (lf 1253521) (lf 837768490630152197) (lf 1253521) (lf 1253521)) (node (lf 34637770743823) (lf 8265060181606887161914) (lf 34637770743823) (lf 34637770743823)) (node (lf 123709085556881) (lf 7674638245168773726220) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056371) (lf 114361557975096) (lf 2056371) (lf 2056371))) (node (node (lf 11879456909) (lf 1144039658738401380) (lf 11879456909) (lf 11879456909)) (node (lf 93696104730989123407855638) (lf 1022395190134030348) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549287205854838808) (lf 6936669407425293664276) (lf 1549287205854838808) (lf 1549287205854838808)) (lf 3211529)) (node (node (lf 12550627467) (lf 17046683676) (lf 12550627467) (lf 12550627467)) (node (lf 11953832472922519257092) (lf 1022431474957811738) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 107598678076771388835266596) (lf 101165136543766) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3522875)) (node (node (lf 8412526037914533249156) (lf 9371909855430677545006) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535388921869) (lf 811070) (lf 44535388921869) (lf 44535388921869)) (node (lf 1663147) (lf 8560118002699601379364) (lf 1663147) (lf 1663147)) (lf 3539313))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 90119) (lf 90119)) (node (lf 88858040197222780681601030) (lf 126455514972206) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12249124496039062568972) (lf 16845930564) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 893005) (lf 103365099356196) (lf 893005) (lf 893005))) (node (node (lf 1646761) (lf 12080021509) (lf 1646761) (lf 1646761)) (node (lf 97318524510375) (lf 8265069188806141919290) (lf 97318524510375) (lf 97318524510375)) (node (lf 1008921229322158224) (lf 103363488743436) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007157) (lf 127555697705016) (lf 2007157) (lf 2007157))) (node (node (lf 1204243) (lf 16912449541) (lf 1204243) (lf 1204243)) (node (lf 1405154423310975000) (lf 1022407284762116108) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101272265) (lf 6789122476433113088020) (lf 15101272265) (lf 15101272265)) (lf 3195149)) (node (node (lf 15944730714125) (lf 11677319212) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311491) (lf 16845586458) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 107762206408726) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195205))) (node (node (node (lf 1204359) (lf 3539327) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 9371864822732938641460) (lf 3288670245) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 15235481688) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 909359) (lf 7674674288259443916838) (lf 909359) (lf 909359))) (node (node (lf 7453250302387237781643) (lf 1026922978548154426) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11879702673) (lf 113263388508236) (lf 11879702673) (lf 11879702673)) (node (lf 16443482329) (lf 81373390077966) (lf 16443482329) (lf 16443482329)) (node (lf 7986667575) (lf 13288128574) (lf 7986667575) (lf 7986667575))) (node (node (lf 10182728842672787832836) (lf 139646432804892) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1126003273486450858) (lf 1022407284896333838) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202833862863) (lf 8560081965106489327636) (lf 140202833862863) (lf 140202833862863)) (lf 3227927)) (node (node (lf 14966595727) (lf 1008908577555300396) (lf 14966595727) (lf 14966595727)) (node (lf 127008023060679) (lf 1022413883442593828) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266394310) (lf 96767358402586) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3440975))) (node (node (node (lf 1351813) (lf 95666437472300) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034123428) (lf 927843783054671926) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 131405666967695) (lf 6051198665889813790732) (lf 131405666967695) (lf 131405666967695)) (node (lf 1657385143260479568) (lf 7674674293757002055728) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 81605370723237347941498886) (lf 1026933973664432206) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 31339638464533) (lf 9371954909019137376334) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104419557713788998) (lf 999895883829346318) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1139548161054703836) (lf 14899773508) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1677910037) (lf 442396) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 1022425976996937748) (lf 12685107381) (lf 12685107381)) (node (lf 123710025212065) (lf 990906277163565076) (lf 123710025212065) (lf 123710025212065)) (lf 3162407)) (node (node (lf 1297089471455625232) (lf 17046683692) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973286981) (lf 1044959919260631078) (lf 5973286981) (lf 5973286981)) (node (lf 1049465172316979368) (lf 96767761055776) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3539291))) (node (node (node (lf 598033) (lf 927837189810274350) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 15033172022) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436465225) (lf 8559982881516640485388) (lf 5436465225) (lf 5436465225)) (node (lf 13651122103079349665842) (lf 127555160834096) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 2214731789) (lf 1035951068658057312) (lf 2214731789) (lf 2214731789)) (node (lf 9002857885867424759972) (lf 126458870415456) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804116066455) (lf 14765113358) (lf 135804116066455) (lf 135804116066455)) (node (lf 1148555360443678942) (lf 14899871824) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 14563877013) (lf 13825064988) (lf 14563877013) (lf 14563877013)) (node (lf 12617973920) (lf 1022435872735952918) (lf 12617973920) (lf 12617973920)) (node (lf 843875) (lf 6936723451720333836310) (lf 843875) (lf 843875)) (lf 3424567)) (node (node (lf 1351717) (lf 7600977388355065577518) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 1044959920468590648) (lf 1663051) (lf 1663051)) (node (lf 2056429) (lf 14765260832) (lf 2056429) (lf 2056429)) (lf 3342697)))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 127005338443943) (lf 837768490630168628) (lf 127005338443943) (lf 127005338443943)) (node (lf 121510062301381) (lf 1044959921408114758) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315693613) (lf 999913477492047908) (lf 7315693613) (lf 7315693613))) (node (node (lf 1812045835) (lf 102263641554998) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221903) (lf 117660227125306) (lf 131403519221903) (lf 131403519221903)) (node (lf 5839151171) (lf 107761535320076) (lf 5839151171) (lf 5839151171)) (node (lf 16980549861) (lf 107764756545596) (lf 16980549861) (lf 16980549861))) (node (node (lf 10134659219) (lf 17046741118) (lf 10134659219) (lf 10134659219)) (node (lf 1531963) (lf 1130506869958737932) (lf 1531963) (lf 1531963)) (node (lf 23220338714) (lf 990879888884105236) (lf 23220338714) (lf 23220338714)) (lf 3162383)) (node (node (lf 33537319477269) (lf 927840484519739436) (lf 33537319477269) (lf 33537319477269)) (node (lf 15369609413) (lf 1022420480244023328) (lf 15369609413) (lf 15369609413)) (node (lf 1892455) (lf 8560226081394077073430) (lf 1892455) (lf 1892455)) (lf 3342661))) (node (node (node (lf 1597579) (lf 98965106622492) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 9298086853637220974644) (lf 7046832169) (lf 7046832169)) (node (lf 44535523139599) (lf 2056412) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735119) (lf 846767993571999782) (lf 8523735119) (lf 8523735119))) (node (node (lf 80999653353768227677749252) (lf 1135009369605242938) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959857203) (lf 123158993305676) (lf 3959857203) (lf 3959857203)) (node (lf 16443449493) (lf 82472901722126) (lf 16443449493) (lf 16443449493)) (node (lf 139654554501334) (lf 14496235582) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 12147925139) (lf 1144009971319816220) (lf 12147925139) (lf 12147925139)) (node (lf 1126002723126591642) (lf 1022420479036063758) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14967038159) (lf 8560117993903508357140) (lf 14967038159) (lf 14967038159)) (lf 3162395)) (node (node (lf 14966513807) (lf 13690830892) (lf 14966513807) (lf 14966513807)) (node (lf 127008023109831) (lf 1022425978070679588) (lf 127008023109831) (lf 127008023109831)) (node (lf 9076870067985174806694) (lf 10335272986) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3424599))) (node (node (node (lf 319495) (lf 102263507337260) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 1144016568389681206) (lf 3959808043) (lf 3959808043)) (node (lf 122609439662223) (lf 7674512144379207122956) (lf 122609439662223) (lf 122609439662223)) (node (lf 1657385142991847472) (lf 999902483180912688) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 11745239183) (lf 13825515598) (lf 11745239183) (lf 11745239183)) (node (lf 103916265447603) (lf 139651802185806) (lf 103916265447603) (lf 103916265447603)) (node (lf 122610110881991) (lf 8560117990604973473806) (lf 122610110881991) (lf 122610110881991)) (node (lf 9335178535360133824700) (lf 114362497499206) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 2214797333) (lf 1008908577555300380) (lf 2214797333) (lf 2214797333)) (node (lf 138551150198964) (lf 1044959918052671508) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709890961617) (lf 14765162516) (lf 123709890961617) (lf 123709890961617)) (lf 3375405)) (node (node (lf 15100813457) (lf 98967723868206) (lf 15100813457) (lf 15100813457)) (node (lf 7047159881) (lf 1022431476434206768) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 103364830920736) (lf 909421) (lf 909421)) (lf 3473761))) (node (node (node (lf 1253511) (lf 11678031918) (lf 1253511) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 15301640246) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6510223433) (lf 7674566187574735667212) (lf 6510223433) (lf 6510223433)) (node (lf 2007219) (lf 103366441533496) (lf 2007219) (lf 2007219))) (node (node (lf 5436088337) (lf 1035953267547095140) (lf 5436088337) (lf 5436088337)) (node (lf 9002857885867424645268) (lf 138553766936676) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9076770979996205891734) (lf 6789077440436839301140) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3416479) (lf 127557845188696) (lf 3416479) (lf 3416479))) (node (node (lf 7969822190145161576596) (lf 1135030259721961500) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1597507) (lf 15234940950) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 91269531746326) (lf 1892579) (lf 1892579)) (lf 3277113)) (node (node (lf 88253503491431971867082756) (lf 7896134300734210031662) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 614467) (lf 1130511271226540092) (lf 614467) (lf 614467)) (node (lf 2056431) (lf 91270471270436) (lf 2056431) (lf 2056431)) (lf 3539307)))) (node (node (node (node (lf 548883) (lf 3506557) (lf 548883) (lf 548883)) (node (lf 1035920284480454790) (lf 7600896326860307644468) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 121510062301325) (lf 124809469624400) (lf 121510062301325) (lf 121510062301325)) (node (lf 16980484325) (lf 14899511332) (lf 16980484325) (lf 16980484325))) (node (node (lf 10403029131) (lf 1089590) (lf 10403029131) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 9298167921729048674362) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14430134467) (lf 114358605185036) (lf 14430134467) (lf 14430134467)) (node (lf 16443547829) (lf 114361826410556) (lf 16443547829) (lf 16443547829))) (node (node (lf 10403111059) (lf 98959536521244) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455804051498) (lf 124809469067276) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 15101305037) (lf 7674584206371291693076) (lf 15101305037) (lf 15101305037)) (lf 3326223)) (node (node (lf 10478020867438799962124) (lf 1135006070465789996) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 98530627489893313900199942) (lf 1022431475360464928) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108203214782563297027211302) (lf 14899396630) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3293511))) (node (node (node (lf 7158066364012550996100) (lf 123151744991239) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 9371909858729212428340) (lf 12416524455) (lf 12416524455)) (node (lf 12322920480632667160590) (lf 15571116136) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16040911055) (lf 11140579366) (lf 16040911055) (lf 16040911055))) (node (node (lf 81000834017453136398098436) (lf 963882479369502796) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 12148170915) (lf 126457528238156) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269854691524) (lf 999889286759481358) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 2072701) (lf 15570108478) (lf 2072701) (lf 2072701))) (node (node (lf 10256632912558071889926) (lf 12080021532) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 68723570860085) (lf 15234875406) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843297) (lf 8560136008302017871892) (lf 1843297) (lf 1843297)) (lf 3522845)) (node (node (lf 122056529363086) (lf 1135020364117164076) (lf 122056529363086) (lf 122056529363086)) (node (lf 8486466157489772093574) (lf 15235055652) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7047274569) (lf 118757591285786) (lf 7047274569) (lf 7047274569)) (lf 3227993))) (node (node (node (lf 1368199) (lf 125353251864620) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 963883575726948406) (lf 11745452171) (lf 11745452171)) (node (lf 8781587041621250719886) (lf 6124994649384040972300) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958547) (lf 107763951239216) (lf 958547) (lf 958547))) (node (node (lf 113811198697611) (lf 1008923973335646294) (lf 113811198697611) (lf 113811198697611)) (node (lf 103915996995733) (lf 9371972927815693402198) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311441649815) (lf 1044913185855356942) (lf 119311441649815) (lf 119311441649815)) (node (lf 210015244697662) (lf 14765572166) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 5972959257) (lf 1008918473160097820) (lf 5972959257) (lf 5972959257)) (node (lf 69823216672815) (lf 1022405086409916438) (lf 69823216672815) (lf 69823216672815)) (node (lf 1013431976714764496) (lf 693636810148102166) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3359023)) (node (node (lf 2617548835) (lf 1008901980485500974) (lf 2617548835) (lf 2617548835)) (node (lf 15638012103) (lf 16845766704) (lf 15638012103) (lf 15638012103)) (node (lf 909387) (lf 107762877497376) (lf 909387) (lf 909387)) (lf 3424613))) (node (node (node (lf 1253509) (lf 1144009971790233646) (lf 1253509) (lf 1253509)) (node (lf 34637904994343) (lf 17046683702) (lf 34637904994343) (lf 34637904994343)) (node (lf 114912858316945) (lf 7231862344203410636812) (lf 114912858316945) (lf 114912858316945)) (node (lf 2023603) (lf 108863999754296) (lf 2023603) (lf 2023603))) (node (node (lf 11879456911) (lf 15301640199) (lf 11879456911) (lf 11879456911)) (node (lf 65424767508503) (lf 139653412798566) (lf 65424767508503) (lf 65424767508503)) (node (lf 53332287348809) (lf 82473304375316) (lf 53332287348809) (lf 53332287348809)) (lf 3547567)) (node (node (lf 3959660571) (lf 15435874332) (lf 3959660571) (lf 3959660571)) (node (lf 13624729795) (lf 1022420479841370138) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 6936804516513626652694) (lf 57731139018789) (lf 57731139018789)) (lf 3440955)) (node (node (lf 125906229436579) (lf 9371873826633658515502) (lf 125906229436579) (lf 125906229436579)) (node (lf 13893198019) (lf 1044959920737026108) (lf 13893198019) (lf 13893198019)) (node (lf 1859755) (lf 8560081973902582349860) (lf 1859755) (lf 1859755)) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3408255) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 9371783757939645825076) (lf 2751782949) (lf 2751782949)) (node (lf 130306960629901) (lf 16846028880) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 999895885439959078) (lf 1957999) (lf 1957999))) (node (node (lf 11476787339) (lf 139647037456438) (lf 11476787339) (lf 11476787339)) (node (lf 1450033) (lf 138550948364346) (lf 1450033) (lf 1450033)) (node (lf 14564352149) (lf 14899314700) (lf 14564352149) (lf 14564352149)) (node (lf 8523800663) (lf 1044957171957956668) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161240211) (lf 113254932512796) (lf 14161240211) (lf 14161240211)) (node (lf 11584834533905444192282) (lf 1022398488803180558) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 138553499295948) (lf 8560036929110215540756) (lf 138553499295948) (lf 138553499295948)) (lf 3277077)) (node (node (lf 10805797007) (lf 442412) (lf 10805797007) (lf 10805797007)) (node (lf 118210990497987) (lf 1044959918857977888) (lf 118210990497987) (lf 118210990497987)) (node (lf 135805324288167) (lf 87971265249306) (lf 135805324288167) (lf 135805324288167)) (lf 3457357))) (node (node (node (lf 303109) (lf 229383) (lf 303109) (lf 303109)) (node (lf 15637749925) (lf 126455917625396) (lf 15637749925) (lf 15637749925)) (node (lf 131405666967751) (lf 7674485122781442850828) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040714415) (lf 114360350015526) (lf 16040714415) (lf 16040714415))) (node (node (lf 112159850864772) (lf 13690830855) (lf 112159850864772) (lf 112159850864772)) (node (lf 837768498751226002) (lf 117661569302606) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1098999269451923604) (lf 999890386271125518) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 208915598770236) (lf 8560226106682844512324) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 14429659287) (lf 113254932594716) (lf 14429659287) (lf 14429659287)) (node (lf 33538661785629) (lf 1022405086275698708) (lf 33538661785629) (lf 33538661785629)) (node (lf 193520556703776) (lf 8560172037099036901396) (lf 193520556703776) (lf 193520556703776)) (lf 3277089)) (node (node (lf 53328528777241) (lf 1135030259721961516) (lf 53328528777241) (lf 53328528777241)) (node (lf 5436416071) (lf 1130506871703568422) (lf 5436416071) (lf 5436416071)) (node (lf 13282128667113555558440) (lf 90170691190816) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3391835))) (node (node (node (lf 598023) (lf 139646903238700) (lf 598023) (lf 598023)) (node (lf 26941055131661) (lf 1035945568885194806) (lf 26941055131661) (lf 26941055131661)) (node (lf 1712209) (lf 6493947545257412608012) (lf 1712209) (lf 1712209)) (node (lf 974899) (lf 118759067680816) (lf 974899) (lf 974899))) (node (node (lf 1140973581) (lf 14362402902) (lf 1140973581) (lf 1140973581)) (node (lf 101716973625493) (lf 139652339056726) (lf 101716973625493) (lf 101716973625493)) (node (lf 118211661586583) (lf 990906276760911886) (lf 118211661586583) (lf 118211661586583)) (node (lf 1148555360443678942) (lf 8560262142076933308496) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416393367) (lf 963883575726948380) (lf 12416393367) (lf 12416393367)) (node (lf 12685025441) (lf 1022413882503069718) (lf 12685025441) (lf 12685025441)) (node (lf 1013431976446263456) (lf 720658407912374294) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3178801)) (node (node (lf 11476983971) (lf 8264979110216524578862) (lf 11476983971) (lf 11476983971)) (node (lf 14564335817) (lf 1022424879901212728) (lf 14564335817) (lf 14564335817)) (node (lf 614443) (lf 8560226086891635212320) (lf 614443) (lf 614443)) (lf 3408231))) (node (node (node (lf 1384593) (lf 837768495663366196) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 112162668904506) (lf 34637770711055) (lf 34637770711055)) (node (lf 1008921229322191048) (lf 96766418878476) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859795) (lf 118759604551736) (lf 1859795) (lf 1859795))) (node (node (lf 14026940557) (lf 15435874309) (lf 14026940557) (lf 14026940557)) (node (lf 1515577) (lf 1022398488668962828) (lf 1515577) (lf 1515577)) (node (lf 1549291054346862616) (lf 7674539170375017906196) (lf 1549291054346862616) (lf 1549291054346862616)) (lf 3227913)) (node (node (lf 102264984453258) (lf 1144052852273938460) (lf 102264984453258) (lf 102264984453258)) (node (lf 97926681079912863791333380) (lf 1022435873004388378) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307766132933) (lf 846759197478977558) (lf 130307766132933) (lf 130307766132933)) (lf 3309887)) (node (node (lf 1026919682161262724) (lf 123156980039726) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 42336231399437) (lf 1859646) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224444023323630321834) (lf 101166076067876) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3359091))))))
set_option maxRecDepth 524288 in
private def p31544 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa640608435142a1ea435086f310461b4a3abc51b0d9b186c3664283945a3bec51f856f085e3efc12485fd04aa096412d899505061d5c7d0869b0d3e169c1d78a329f430af44ca86090c461ad40bd832906623ed23abc88d0472084a141c9cf054218242b78623085e080c4468889006e0eac7d085a70b6219243f986f90eae206c14180c108ba14bc369869f14653e864e782030d363e8450a4fbf8d6a10bc44688891f860c9c1958fc10cee1a0c0f082bd046a3efc2b783f707560de42ff85a707ba15fc2e64fc3885e1ad42b78fc30c460cc41a48a410d7e20347e5c6f910363f2650a8fc78d421b4a7e0c6b5064e0cac15e81e10cee15bc217888d1f82169c11c87df04253f1634486ba9f87180430385ff07e228927e0c88d11120eac7dfc17d006d3ef63248fbb901e20443fa4fb99df21fca7dbc81d0fe53e3634486b89e1f188c36a4efb9f1a163c4468f0f1df61ad412a8327132a1824198869d0c463ed61a48fad14813ece2b6868f0c2e161a7d6c6bf1f57203437c881b0da53ea66e88d3d031a32327c6c58f111a0864787c69d0c4610bc10182351e1e1f7c4e786d510461bcc3ad8faa9e1f08d421787dd139e1f7e06c875d84aa0a62217c75d14861f7c21789cf0fbb0d5c50a442f9e1e1d745218fa5085e290411982390c3e080c1078a3f1f1a1b4c3778821101e1bc43f087dc9f230d4c50a47df885e29043ef8f838c26265274fcf8710351f7e2f185ed1e1e08e4119842f14821f7c3ae8a431f4a187c36a881b0df2203435d8e63932a38561a289368fbf1a1c344858714791f76302861f0bda178c2b385950b6628f42c386870d711d762178a411e1e08d430f85f30bde223431d863d0c6a28b44e78a3f0c0a159c50a821b03c21b0431e89cf1f0639523acc33b13291b061a88a1b064e0cbc1988171132a092c1f685e10fd21fb437c86f3101a1f0c36086570a251bde37b875c885f265421787591f4a290a3acc42f0d3618d451f86a3146617bc29886e2885f3c3c11982391f2228f430785650c3e080c70a8a430c7618f431a8a2d139e28fc12582a11f5216543ee87df0fc21be437786f10fe61fac3ac864b0bc210bc1414e15942a3c3c1198239046e08d42f985ef1f5a0d5c1a989cf1436083c1a4832b147e0d8c7d481a11d3e398c1318e149f5b3c3c11982391f2228f42b2861f04061b6c41088230de21bcc3f0875b1f5a273c1078a3f1f5216527d8c7591f5f201c3f04fad8c3e080c7d5cf9513293e8e12782809f2b092c15082809e1f080c7ca81d91f46273c108863d1e1e290a7c5cf8b0b293ea62d885b31f2228f2787ca3f0d3a159c30f86d310421bc43f085950b6628f434a8f0e9f4722341388fa3148618d410c4f019e0217827d3c3950b2d1ec63f187fb0f613e8e7d18fa58d4228527d1c61f040626541258a151f063e861ab8f9f8db63e041404f9d8a223e6e2f087c30ff61fb2796cf2d0db53e6628686570d793e5e158831684eb17542ef864d04ea10d2787c5ed0bc63c3a7c8c5ed0bc63e42787c5871e1e16327cac88d1efd3e4e28c86910d8d3e3634e861f1f193e4634785869f1f143420287bd103a1e6a7c6c81f0da53e2e3f086f110421b4a7c4c7bd1f0f20744064f858ff61d6a7c1c2a113293e063ad87fb10453dfe1098639042d3df602b82130c723d227bdc30500d63de63b787018fe21c027bbc3730765166e02b859b051a0852177c047046607640fe42e585ca19bc1774f758e363dce405873a9ee3039c0e14115822a044c3424f6f856a0c9a7b6c4cb09a21a127b5c04502ca02227b4c5a107ae3d5a7b3c1d903f53d9602c837707e20ec277bc6190b8d11262248ef69ec705b41f18f5c9ec318dc7afc3f10bfd3d5e02b8f569ebb015c11b80889eb704440994f59845a0c023b0c11102ca04ca000c2270022000413181ef0ec20a8a7abc217006a0ed226dc4e109b61a127aac3d3087a121a7a9c05907ae02227a8cdeb0c8a37827a7c56f0d661aa43424f4d808602e27a5c3611ca91d863b0874190161d027a4c23300ae076410b4f478026001c000806b072e1bec3c8c8090f213d1637c880d0d813d0e3b9877b0df21bd440687c50a1e144432b85d30d813d0631e86e09e7f0c7433285129e7b1ac430b868f0d911e761f080888ba31744360880d0df21dcc3ff83170bba199a2e8c5d10baa199c18b8801100e1dda3a8c7510f3a3c5c2ef84069e7718fc22e4f39903a1dca79bc2b10d423cd618f8f339e361b52798c81d0f951216377881e88ff11fc04084849e5f19bc36447758eea1dec37786f5103e1f1436985d70a213c5e30a8f169e5b3c6c18d4f118aca1a343078f109e271ad41a48f130d913cae15a82ec8b0b15b42c24f2986520cac33785eb0d9d3c9e39388050e253c9631783ed0da6197428646cb8d621b2a791c56d1e430e3c2c64f1f8d16184c1a086ba9e3b1b5c36c86530b9e1aea78dc81f1e3320443ba4f17815a09ba78ac6b10d913c4e2f583269e2307b42be4f0f87ba172a786c7bd0f7e1be4377880d103e1ae42e786d29e17186c358851d0d991eae38788090f553c2636b881f0dde1efc1f586151e0a3c1e330850c9e0b18c412586d51e07178440f8f0190221faa77fc6b30dc93bf6158831c9df70aec10b4ef9903a206a77bc377077117161f483950865170e2e180870b89) (ReplayFast.packedGroup 6 0x40163728a410c2e28f43f685b3147e16c430d85e50bc6222435685a90b4e0bbc1d683a70722400e76385771c2d1fb63728a410c3628941f58995049a185c51e85650c02179c2f1900314663f8452186230bc21fb43fd88231f91400e3728a410c3628941f58995049a185c51e85650c023f548018a429fab188c34f8fd4a0071b9452086170bce178c36f86a92003170c77a4fff820a022279fc1771e7d3ff63c1877c8dcb1b944ca47e38ff61f8a3acc52b1dfd1b96372881d101a1d627c8c3531f2d1b963de85e70bc63e4452186e51ff714c42998ffa9f233e44126833b0ee60c5c1588a149037206c3b9865f8daa197c18b4fd39e7220323acc6010eb21afa7d3c283148602e42918a33091a149c51683ed0c02186c512899508c63e6649b80ad1f1d398e1418a430172180430d8a25132a0fac23680ad1f1e12342988a328f7f20443e647a3901a1bd640e87a28ddf159c7d3428385061efc377881f1fa50a0e731828314821bd44e78fad06623e647e9c2fd14293e0e34e86290da53cbe1ca85929cc705c41418a410fa313c43e847eb8cde0aec25b8385006d0a0e37a89cf04aa02e435a834906560a0c3f585e3035a0a723f5c6b506921bd44e782551e5e0c9a3eec3f108411d6e1ee80888df31efc3f58fd28deb1f743188a150d421b6c40d86f9101a3e0c32b86f51482398c35e46f58fba18c450a86a10db6207c37787bf01723e0c2468a330a5e28b41f6851102e20d243ad89950a3a1bd27c1c7dd0c62285435086db103e1bbc3df881b0df22034287850d07d628947c18a4106923ff27c1ce631f053ff60b8851d0eb53fee5168a331ff30fb47fbc48d0a191cbe404872e9fe71cfc70ac70100d51dc63f588110f491b063e487708173285475a80b9148238544ca861306621ad436089cf1fe61b9452186230d423fd67cc86d29fe718f431f8a431f6a28b2360c62706ae290c77f86e30be618d431d8677147e28b42b386c09c2b02e45208e1513293fc633b83269c2b38547504fef8c461b4a05cc0b90a323bc27f2c7ed0bc13f8635586de9f9f1bbc4074fc7868a26527ccc81b103e1be4377880d0f7e3e647e0c5d30d7d3eb635a825506553e9612a85fe9ef3036422c4f29871e10826d6c4f11b5a1f42784c49109d93ac63378683097536b63de86d30df2194c7e7488d903a1ef23e8c5110a1e175c7e0475b8d6a3ca237acf0914491bc635086d689e3206c40f86f90dde20343df84f08d931bd43e8430780d63de418344f18a22143c2e9832f8cae1ae217ec6231f8d02e605c85fd0be21ad444688890dca290c17e832f06560aec15e8331069226541fb8a15148228b4350862f1f590bf605c817107ce14443de86f9101a05ec44688891de20bf419883491fc90bf62fe85e90d6a0c9c33782bb0d92158c28f40b98172096c0be84f0817302e417e84f189e2290c35a832b0c463e92278c6b5065e19dc37142fd817228e435a817105fa290c37286b50c3e18ec31a8a2d147e0fb423485110f7e1bbc3d28433072a13c451942fd926e05c417e8a410c461bc44ca46f38a3e3bc217ec62306920bf2366c69109750bf617e89cf02e21ad44468327142a1a84369881f0dde1efc2878511091a0fb45198a2d01b23f8217ec1710d6a0d2450a86a106ae1b6c40f86ef0f7e14441f58a250a3a1b3205cc5f304aa265405c8171064a0bf450a46f18c260d1435f8fad101a197437c87bd0a1d0bf64e786b505fa1b9452142fd8c621a841ab86db1d123ac440f8e150dde29043df851107d6147451240b984aa273c7f78a430c623fc450a86a106ae1b6c41088230de21bcc3b3875b04aa273c7f78a43142a0d5c350863104921ad419482ab1d1236b444482fd039a02e449b818b19150bf60da81b7026a030417e828505fe0a7c1b14ff184aa273c7f78a430c623e964ca8fa506620d247d68a409fdf17cc7f6c6b50dc93eb63098fac9fd7124c24a80369fd31ad43734fe78d6a0cba7f2cf83148113c635586e289d713c433a84ea9fc718c435083570da93f8615d863f0fbe117414e8235075e085a1fbc3f907ee00da7efc6b91d3e3f7634e86290da9165e2b385969fb715bc31b83af0d5a16ba7c1cf830d7d3f6611c82330b0d3f5e2b7857304293f5678186d29fa7143433085e09fa31be43f485e08f8b1bd43e24fcf901a1ae27e6c6b506920caa7e5c6111f6b3c8435c8f81901a1be43de881b1e493c861f6862f0ca6195c3698f07885e143277dc8110f7d0a0e14181d9111208cc0fc456387ea0fcc01b442f890a1efa141c203050609544ca89cf0c461f7436c8f811f290a0e4ca86231f920a0c2b18fa5085d158e40f86ef0f7e0fb4783442f85063bec5128fb50d6a10bc10185630bfe0fcc1fa83ed1f9628f434a8f209f97188c40f86ef0fd618242f0824b139e208437887e10f7e1ad4101888d11123e2c51f8211006e0af41978fc582e214427c5c5b30b29158e31185630ada15bc51e8a3f0d3a16cc7c54fc39f5e20827daca250c12188c7e18fc90d6a206c37c880d1f6a0cc41954fc3944a186c52083ed0c12188c0b88fc30df2203470a8fb49f871ef440d85151f8319743694fbf8ae215cc01b4fb58c3618645208fc514793bee2178efa9f431a7c369479f8ff61e7a77dc4630c12188c77d864d1f961fca77dc3e908c6188c14f82a1139e)) (q (ReplayFast.packedGroup 6 0x18ec37348078f4e1214263480584961f5a22ac5f108a9200e1b983b48fff0fac3eb47eb857a1faa3b8c3e90ee109d631982748f63159c3d847fb87d63cfa3fcc6a31e5d1fc61a98f368b8b18ac2e247ef831e31823f3c04d1ee51f961208f408fa7189c7ca45798aca15e2092c03d0249164e2b3859283e300fc0f841f3807e07ca0f7c03f03dd0dfe020837e86fb01041be438180820e02059c03b016502d601d80b4815f00ec05740b1807602c205bc03b016d04ee026813a8273013409c413d809a04f209bc04d026d04a601e81288187012c06140c78096031a062c04b0189032e02580ca8193012c0644209809e0822105c04f0415081e0278206825b00f4096438380820e0a106c04f041904ae01e812a824f00f4093439980a20e621cdc05107350e5e0288396873b01441ce45958ace165239ac8110e691c0e40e870280371fc400d478b8fe21e2a3a5c7f10e951c2e3f8870a8f2b1fc43f247158fe21c523c4c7f10f291bae40286ea8f0720143c44749900a1d22393c8050e4d1c76402871c8ed31e0c3b447558f061d5239bc7830e6d1e863e987a08faf1fec7f247c98ff61fe23b1c8070ec51e3e40387d68f031e043c747bb8f021f9a3ccc7810f751e1e3c087988eff1f243bf474d8f921d323a1c7c90e851ba640586e88e8f202c3c3470590121d1a333c8030ccd1c0e3ff86668bc31fbc2f0406b8e0a01aa37ec70300d51bee37e806a8ddb1bec035401b8dda006a375c6eb00351ba6374801a9e5b0d543188177049e3cb27c5c6210ace3e2a2bdc5650af515f62b2857c86ef01641bb502f8ae240ba7f6c63d1fd93f863598fe08b3708d42cd4f7d84663df27bfc0571efd414607e8f4c9fb315b47ec4f7780b23dda3efc63f0fbd1d5e3588756a09f18bc7d04f6f8d6a3dba224c05908913d9e1198f668ec301143b04f6984723da27adc0451eb5413604b8f4c8427015c109421580ae085210bc057042d086e02b821a876b01641da43b980b20ee21d9c05907650ec602c83b0876f01641db46e38d661b8a370c6b30dc11b9e35986e68433015c10c41fb808e07ea05ec043017907962b981e486f315c41bc4133808a04ca06dc05301b516be2b785ae828701540a140bb808602ea05fc043017d161e2b685868b1715b42c545ad8ade16b22d5c56f0b5516a62b785a88b4f15bc2d341f9808e07e2100c047040107f602381fc83ff011c0ff439180920e42193c6b5064d0ca635a832886571ad4195432d8d6a0cb22c4c56d0b1116362b6858c8d9f1ac436746c78d621b1a7ebc0571fad412e133826318f1028605085fe901f204440786b8a09339143228e3ea08f1a140908438a08b17dc12d82590d0a410e24b8499006d41066e78e970a723a6221cc5f70bea029c7df437788720ddc1d9503f8c1e07b4135503d80b213aa81dc69d0d3e2b6a81cccd904f238da81bcda7030631fa81acd31030236a2819c491097940c61fc80d5014d40be1ea83db06f131960c0818d18c940b61f88458a05715840d08556909b21344238351109d409e2b3862d0d4a409a2a0c5410f7f1efc407502983a20daa813c2050b293ec67d88280a04b1a2430586ba8ea71fec3a950239c0e34e41638e6ea043061c5b9501f9a22407663981871b3d3e1e0f68df89b371234287481b8d763e1c40d47a98ff61ea2636cc6118da061c6cd4c61830206346304f45862e1dce7a287729e673e441a98f32a0370afc3425019849e0d4418b50179f0a1de280ac21f178d404e0228049097a13d429d47e18fc2201c3d347d98ff61f62808c73f038d1bfe40286ff00d5403e3eb8807102540360af8088a017133c26b81b8a0131ecc391c8090e453d060b48f40a00f13144624fa79f4e1c9a802c7b50e37202c38d4ffb866e269a7f8c73d03913dce08481388e0f3dcc3834767900e1d9a7eac68d1003201c40086668f6f20143db4fc98e721c3e404870e9f6f1edc7d3c8050e791ec635184c70f62164a7ccc80b0e0d3e4e0b58f4182020222798c1030111398e27f870180d61c043dc48fd8f6e20143d647ed91f623f404447e981f2022236dc16d011114562ec86da89830c6c3be8514897312e433684c08f7b0af415d85628f5f1acc7a0477d8efa1e0c3e346f98d661aa431a86e08dcb0d4c37843a58a7e3cc43de42838d623e4a05cc3a5143602e45208fa71472398c49b40b98dca0cc41d28a1b0506290c05c86010d7e203440e87bd1ff51b961d28a1b0506290c36fc5eb0bce178c7f886e0890b201c3d743a58dca29044ca824d0c36289430083eb0dbe0e9451987e9145a14b452186231f92121437c47e9874a28cc3728a410c3628941f58995049a185c51e85650c0217942f1862508c61dc42f083930fd220743f986470b6216cc51f86ad0b4d0e963728a410c3628941f58995049a185c51e85650c023f5452183a50fda28b431284630bc2191c7db87e88fdb18043728a410c2e28f42b28995049a186c51283eb1faa290c24686df0a4e28e42368f98874b1b7c3728a410c3628941f58995049a185c51e85650c0217942f188890b6216cc51f86a90b52169c17783930ee228b4293843d074a0eac51c839108da3b042bb8e108ee3189423185e10ee210ca36fc6e51482186c51283eb132a093430b8a3d0aca18042f385e30fda16cc51f900514663f5452186a90dbd) (ReplayFast.packedGroup 6 0x47fe0b18132a3fb16bc84b85a6a3f7163411f8584a3f311b423489e69c9f059c7ad4e05820604141b44c85990a38141328e4ea3ef03f40828424a1b3040c86c51f580aa014c0dd51f3891a144a8f8c6a10da947be2b786ad221947b625e841d097543561a590d4a21b12448864f0d8d3e123478651eba14e1b4a3fcc5670ff13e2635c8f8918c147a631d85331fd1149e2938efea3cf0ab43538702a3cb00c410951e3902a1f2432351e188fe3b9a8efc3af0d5a13a27f8c6ff1fe1477622f85b10c8d476e3488f14a3b3025c1954f618ade3d82791c6951e45475e15c811505d90c5e36a85d9062d40a617f9028a3ab3f443a746678fae199a8e9c23f040147463d48432a39f31848e6c7c5102e1afa8e5c34d0d954726311860708da191a8e3c61b220d47162d8881ca3871a4436551c183a214a42ae51bf870a0de28dec67705cd46ee30286bea373181449686bf068a261a8dbc4910a151ff63aa87fca36b0cf435f51b38c0a1ae27dccfb90da546c61c784bea20b1ad488251af88fe122407c845ca35b09fc103512581c2070a7b2c3b507623d9489251ab8286046e08d81190d0946a604a80f31e99469e00b800f086203141cb87178f0e1c5a8d2c109025110ae2f185f10849108e21585e90845468e20f840d0bfd468615d82590659467e1de8371024e45dc1be519d8b2208228cdc15f046e0c328ccc03b01d61bb22bfc57f08220e428cbc0e70076013408486fb0e3646428cac5eb0bfa109a8c9c031005a05fa8c8c18d024d463e0858181024d3d7e34b858c9def0f5c2d08ef71ebe0eca8c6c7870e59116e1b8837c88ab115422d518b8a723bb28c4c5cb230f020c2855185820a12228c1c07d0a15460620b8488a2ff04dc00a8206a2fb0f5c1db502d8c7640b28bdc6690cea12ea8bcc5e30be2109a8bbc7810e4145d60b5850aa2e7191477a5171810e01fc243516f8b660dfa7dec6051f7945b61e186fea2d70c241b151698d261b3a8b3c40b083217fa8b2c229007e01340a58e14a2c709148845161893a12ac342515f853a0aa28aec44101b5456e08e8097064605fa8acc71d0e25455e08e8684a2ab0424093515383ba07f28a8c2330425453e2c185cc8e87135c0a1470d8e861c328a6c43d09c60ec28a5c0970175452604680c501621c467cc8710a28f04948938138818f02340635145814605fa32fcef91e72197a8a1c6d51e373c6c18b5141847607f27decfbd0d7144fe1fb91248eb701243ad4b5d809e01345ae500f8d323fac25e4579a01e15e26e2c0e301c2371289ec091018944ee07780e5196144e61e58c18a26f410c276480387a2200a89ac1d703dd44ce5a782c9176944c61a2912f8c261afa896ce9f0d7d44ae07d80bea2530494893c71b0e49449631b85fea24703cc05f51218c621b5288fc22b1c29447612a87af0cee3f9a88dc329065619dc2f986e0a2331c2c38f511784aa3f9a88ac3eb080d444e70a87b909f941168228326a223184435f510f8be63f9a886c6990d093e7e3188f9ea21718dc35683af0b4d44261f185cc8af707b4346857aa1ab1a4c78a46df8692435436f8f14a20f1a4c1a68f14a1db43b418e42cb83da0b2a882c2b5208a3dba881c3230d09434e3718eff0cee434a880c6970b0943fe2ed850ca1fb025401b50fb8c261ae287cc3471dfe17cc7b750f78d561b8a87ac34706cd42463459090a1e71a84278c17706a613c27e1cfc3204d43c635685a8a1df159c35288008daf0ad419444f189e21b5a876c5df0a2120163198804a1d7096c19550e98b6216a2873c255216943961a190e38d161af2870c7031019437e44685109fe73fcc0e150dd8dfe1c4a86dc3730979436607d8424a1af08dc10c50d58cd219bc37090d38be60c9a868c2051c5d433e0408390a19b124425d50cb9f121442864c385096d431e03e8488a18b0ad417450c38e361bea860c2af063942fe15a8684a17b093418e480f901e207a7c6c60b1f1942ee12c825b1fd542e604c8f4ca16f1ab41d784910a0213a285ac3471edd42ce3548fab8c6a1b9a786cf0d0a1a174c2eb8fab0d7142c677c850d0bae1b4a857c02d057d42b62d883930b4d42ae3e2850ea15339dc2628d7ca14f3a7c35d50a58c72169a851c1dd03f142861b983b0a13f2234286506d8a3641b284ec6350d520f541f185a6a137182c7da40cd84ae033414c50999bc237642188cb4a12f08e4109509585a604ca849c783070542461a186baa11f3e6c7f2508d86fa1e04035508b8c2e1a3c363438d8c320e342c250899df63f92839c61720e5421e01983b2a10b09142e55083902e1aea840c2990536094c10b507f82ca04ca83ec255064d41ee08a8132a0f31ba43885077827641d639186eca0e71a3c2c250718a2e0e3c24885010d2a12da794c47507e2186428b8f28a0df1864794506d8c361b1a835c2a7054a0222834c63d1dfd419e30886b8903b186440e50658d561eba82ac61b0d2241522e2c4610b894176127905ca0c70d2479e50618c2e0a0a82fc6111fca3e2435c505d867a1aec7e9831aa0b71ea43e150598c363c5282bc63b1fc1415628e86c6a0a7133c2854fe5891a3e561f5850c9ef718ec29386e69ee711847724f41837a0daa79fc22d1ef53cde11d82009e5f178c3704c6187da143240ec695071e1612408c23b03f1202e12185ca9013))) (q (q (ReplayFast.packedGroup 6 0x4bee07f841722954be607c80da8f3b090c3ce52f7814a028c2ff52f5820a090c15452f382061222978c599087e0eca977c2b7006d45460ec9150a5db1114975c0f9090142fe35a90be9f773eec32650e1a1220ab487052e987a60eca963d13d021a4b1a973c70f0e4603148c1c00f026d0a6e040918285270a6c2f98292850b189c142494f8676253a972c4c51d213b7607d904c9da7093c3f84ce399c63b742188ed2a4af3d3421151578212495a8aac14722a90c0e181926d026d047e08f9156a5c3023497052e38b863c8e30c8f22a5c3037c05852df8c32161a96ec3c91c294b6e0eb8206a5b301041e28e14a44f489c05841c78a72071a96bc3d501114b560489282a5a7060c01d80ef252b052494a52d187a611041d85005824e401427e524581fe4912962c3e325894b3e1608300a01f00ac013801f0062403a966c13b259746341cd52c9858204a2963cf27026d4b160b58446a587163c10b52c180563d3295fc16d06194af62d08216a5770f5c1da52b9883a02ea912d22503853cc6013801f07b23cc295bc0fb0175049609292b59eea070a959c0fb1e994ac604780b0a55f091404452ad829608c409b92ab860a49b6360872aa4af051c9369256a55317a422e52a7811a037c06252a58e760722951c11702854a8611f8f52a53f043c3a1529d8c763bfa94dc3df0aaa142a8b6c05122d94a6600f8027011107760ee82bea52f0074012808885c30b841688684a36f01f404091b6a52b01347f9437586ea0e42949c00f01614a4602883712119463e0a7918ea51f047c0bf528d85ba1d82945c099013617fa944c27f01854a1e1199206a50b1cf40e1528388620312940c2790185493e01e924ea26b00f40a983cb249d415e1b8859107311e4e28c91c28a5b12442794447808603ec044443b8876111c2ff4451877a0dc41cb837d0e8e1e4a225c52d20ad0a3e22584510bfd0a26144828f0bfd1c362628138816b02d43869134a4ff0994059527d810602142d085caa4ab088c92a514f87ba453a7dbc1c51f6e13ea93dc6fd24f31b04180420b8e9a082a93bc03f029a01341e7911ea4eb049c80284faa4e708a41798300a4e300bc06d526f843e075c0f9526da24e049a002c7891c2a00141cb409f813e0a2406d526b838a3dd4093526987a2113c850479d820a1e72933c28b042a00b406d526580820f1c70a4c438122030a3f7c7ef18860614625524da49a06440c28b02a4c713145b65261813a3efa92fcb7f0a722df25eccb4117522f641648b42a4bb0384599525b858a05440925259828e495e0848136a4ab0bc418052538b662ada921c56d147940569219015176907be00a81eea4a3055c0a78b4aa49f385438f8126a49b2ddc0c18b0ca497023c05751418ada15cc8a0524981e2038c5994bab8a3a0e425a2c1a7053928fe2d98a3e96832eac5a282c316812eae16282c71755491e07c8095248b105c05d5243845608945d2523fa47e1bea920c0e701de2c4a91fc71b0259488e16f9222a47b306429c8c24a477013c0258b28a473025406d52378f5a11c25ddcbbb17a608845e34bbb845e08945dd5235982e14e46115233969614e45a45231972e06045be4b3b968e131459d522f8f3e1012916d181186d402609c900909f548ae06f8e1480b7056c02d52298e1e030a913c7070389489639c8723026d488e2b6857303f948860a48138a43f00ac099521d8ce619fc2b7857109de13b421e83b2a4370c7490cc5df0a254856416882f011148466138c1d0a722e82907c40f07b20e423cac0450f2948265da8b4f058e2f9a8c0c56d0ade45364b885b312ed2f7e299853107be460c243438380d61e041c14b6b87b203fc209848886333c6418c4b39975215dc5ef488b81fe46020fec23d03f920a66068c23098a2daa3cac111012e3efa380cb1b031a2d422bac3ed0a21139e1f084df820a121a004c04d001232ba08dc70109f5017e37e86c11eb101762f185eb053100260048575009e330c59b8b3900a2337426f85a509ce046c2d08ceb0b1e017c02e85bf0f2a1ee490c914d02850026004804f1986466c6688b371672014466e84df0b4a139c08d82ef1976222c90487b5858e04cc65344e780a233740278cc309be168467580090d2a466c1778cd10f6a32ea26fc04f1986014466e8b39166e139c10b803103c220a426f920f028520a60288cdd009e330c2738f491976002434a919b19a21ed467583d70b911ed634a921519b6222c25a82c7194d1d0e0b0874289cf013c6618f491976013c661823719a2020c004888b058e329c02dc10f026500260288cdd24220b04004805b09ce04c48a68ca70f6a1c6c09444e789ce1a640278cc300a2337459c8b371051453602d805f02ba058465a8ce5229a13fa90cc05119ba016c02f84c309ae13f46725217892a050a273c087010a020434c84e6a42b15dc47b52138f161ee2414c1430066046c2d283b489cf013c661805119ba2ce459b84e7042e00c40f084df0285139e0278cc300a2337402a8b39166e169408d814310520e9c04444df89be139c342521189c633a2907c08501063d5a906c237042d482e087815b028545360288cdd0a6e14e46708ce907a645342718033028601f47aa520982b6057c65382c719a1481e0ec81f8a40b08d412185aca40707f4177823f0b51480615d8259064d) (ReplayFast.packedGroup 6 0x441aa0fc7c30f8e3ff49bd89c8a83b0dec2d89072a75b1aac9d65019856240628a3c109228d4ffe35693fea8370dcc1c852199e323bec90c541988d21932a0bc46d0c0e19324d8c607136140260a6900888d711ac219540f8d3212dc25d838b281d50562f88428a8271a4c365532b8a5e477a3bac2b102ee1dd49954a2188da2882a08c3db097d4cae18f85d90bbe4caaa07c131011150361bd84bea8173ddc2775409879e1bfaa03c1d126b150167fe88270ef61f1424686d50bae144a861d0c30251500e3308512a80305dc9b953ff875e13ca9fdc24d27f54e0e0bb9382a7fb18bc36a53fb8c463cca9fcc6ad0c7216a29fbc07f00fa0c329fac5f323f94e8e35683a709d13b4e0c58c728e0718c4769456b87264e8c32642b38ad60acc38153f3867e4fc612582a11a694fbe9b385aea7db178c8bc842907b2121a9f5c2411ed54fa603e82a8a7cf0ea41bc53e584ca32729f1c05500a606c23bbc24d1e651d9e10287770ece0bea9f0c52f01b24f82856c3e90c8e42b421953e18c7e442c1d78f3b260211541f8829907c246129efc15f0285203e311880ea7bb05dc90cd219063d43fe409880d1002223487f50d586963dbc2f590d4a6f309341f49378a7b718ec2998efea7b3366c9ebc42f1f414f563118fa0a7a74bdc0bf537b86720934304937aa7a315bc2e18c36a79f0a7c17f836aa79b06046a6514386aa18c41279142a7270fb49c953cb81b206e29e4cfa702794f1e91c81b6a78b18bc36953c38c52165a890c35522414f0640b90e480bf08b402f53bf8c061f5a933c23524cd28ae11a82a8944728ac51153bd815a31fa515c46314554eee16a8684a773011c02282ec9e0718a478153b781b20a4a9dac45f1ef14ece0dc81b5013a036a9d8c3ed10093e96359863d1f494ebe6f38d4f031a32729d6c5310dc513060bb84c0a7570c942ff4fe98d5614c47f453a987e21092894c109028e44a2404c53310114e9e97b938898bb064c62e53a58c6a169a9d1c45f08a94e8630b858ca73f14cc859539d8092011c2c6539b8ace18ac1f687d6a7334a2c05e537ba6f60c729b8c52926e14e5e30c8424a6e311d49b85395856a445a9c9c6330fad4e4602b80590b5d1d2e103874b0e514e3e1f584048fa708143e95227811e039c0c19226a25344a409b538d8c3216229c0c5672701406e019803520354e2e04b817ea437223479c921a8ffb1ff43265389823e05fa3bfc77f0e554e1e11b8292a70b223428953838a26176c40053818d462002874cf850f920a04324820321d14dfe31a86a90b510ff61fe864ca6fb0fc4213537b8cc61f5a6e6d1a9036d34d6056861504d9101e1f48406990734d4641818d1b994de630a87d6a6ef064c6e6537587da144a9b9c3eb0a254dc61f88f78a6df03f405f536d8bc617c4210536b87ba17329b4c6270c914d9e02c83ad006d4d967cd8512a6c703fc82653618b662be29afc05500a606e28eac0ad23a916168fd85cb0b094d767ec8214a6b7182413653598a5203640db53578b1a47ec0fc4f798c7e3de29aac3eb0bc21f5c7fe87c30ff53c1e7d0848d1e0d4d4e04b80bca6a33f443f9534f9c1609a464651bd8cd246f29a6c5b10c914d2e12a8f6e9f6308147d8933ea693092c81f4f178c1a15940f6824b067e3f443a78f16a68f178c33486e0a68b0fac99851d58542092c8ea826ca3b302b419f8c74813302f404c91d8a6870d0412582a11e3e4d0681f87551031429e85386d4a67f16cc813533d85fe0d9298cc3c126313bde11c8ef6a27f15bc89f50458d6a41123f5c6830fd5203e302880ea5ff090c97f526b829e49aa802c15320094a461de92908607052c18140b5843e02d2002c05100091dc630387709f1f0fac7c74f338d423cca909c3c124254cee0ac8304a6170f3c9855273829249ca940c0912501469e07291a6a32f05248cb533982aa44928c4c3e323111a5e0238696a60f0f3c98352fd82a24bf296ac0e525a949fe074927ea507039494150578792415a386c14d0e19499e07b9266a323053c8c8514981be452222dc3c108b54cde0a691a4a33b08948ce4fab8d523eaa990c161264115fe1f0857ea5e30f5c978533587c2202a94dc16b2535403e097900ea29f08fc8a75333848a4afa95ec23925791fe631587f8818f037c0635229847607ea6e2c0e51b8944ee078913a8fcf051c3f3475fa4521d7a04fc0f7013d00260258008a47303cc91c50a187a242821bbc3d306ed3df60ec8f7c9eef0f447bb4f67808e3d9a8f8c63f01b20a72781c5671e063f72407c80f23e14bbe15c92eea4eb054c93a533182ee1442997c7c50a214cb63be831ca6571444994c42f0da94c9e2e785d522853eae2988faa8db7090436d532587c24c8e12185cca42705341b884c50702484c27e532189b2050a98fc0ff017d4c7634a858aa6370f4c21e83b6896b128c25a8684a6330104028814d2626499438987290186003c38653178d5a16b298ac087010a084c0188142a62701340a686fea20307e488081fa83e308942bb81d703e14c4629784ea8523095c14880a0a61f17a422c530d8c7e115a985c2312613056437f46979ece4a1c34b838ca60f056427f530580821e0c37f800d06f94c0e07e904c8f571eac238459b805a166c94553018be617f422e47078e0e3dc297fd1851e46173297ec2c70259)) (q (ReplayFast.packedGroup 6 0xad4a384ae9869a1e4a573cf7709d50a063168280955f18c43294a9586921e4a51cc241055126f630983450d7525b61f68ff920b610da28ac48d280a486418f881f0a290bee1a882b11f46406417d829f06624cf2413c48d26e91ff6303862705421ff469a476787a60ed22b5c6a30ad5165e35287668557165c57582ab152a25b419889bd049a209a4b6ca3915d23c2c557896d07d60aac54a817715cd32261fc80d508b92b4e0bb90c08ddf15949df45979912165c9d68ad28b2f1bbc3e282ab152a12342cb8512991328e457483eb20aa2aba533c80d0d7d28e64de8a3912d91dce3b9831c9473299c1558a9502ee184c19d824d14723bf22e8c6610caa196c33185d095cf4cbc3774a399ffa206435f49ff8ade15b42e448278c463ccc533481b9036184c4de481b85562a54a438aeb05562a54a3e8aeb05562a5440d85d914ce3e447fe8819104e3c7240dcaeb13fe203477c949f0da9194e40d86530cb23c6a329c6d50ca6206a4ffc96d055646d454a46ef92da0aac54a89bd067227fc3bd82ab0dde2a524ffc2ab152a0ac453343178d420c5a475c33b0c2609343bd881702ee23a635d865906391bbe4de817721790a061a89019040a405c140459782ee25b2155c6ef0b2e1b5c4748a390dde165c7d689ff14ce2b9c10291a104360aac4de88eb1c5d31d6122830c975b1a648a88213046e0b9a571c23f03f523a64748ae30dde165c8d082ab137a0ca41958677056a17cc9018a3903da3804475c33f12d923a637785971f5a23ac4748329056a4684194832b0cde19dc15e85eb0be6096c9ab91fd06e600da562c2bb04b23f9a2cbc34714720d2457489bd1e3e203477c88150b2e27fc7c282ab137a521457586f914ce1f4c5734597868e28e41a48ae9137a3c7c4068ef90dde0aac88e859715d51bbe3778aeb02e226f435a86df15d2184c6448aaf12da31d4191834714722eb478f8815101a223456286690cea3fa2562c6df15d226f430993b123d2144c1f68ac49fd31a147a7869b0d562b9c5698a670ace12348704c758dbe2ba44de896d068a0aac47588e924023fa463a82b521ce42d453389ff21763d3c573821b21a131d67f4920118ea18641c793569fd31a6434a8c7499131bbc57586df07f60aac4de896d26a6147c6444f9d871212fa63acae324020aac4de8a3903fe0d040f68e00975b28e415589bd0ae615b40ff8ae303da2eb2377c2ab0b2e207c77d81710fa2144457483eb155e185e1a48f0a8b2f1bc4533456b8c561bba155c2ab1472439c4ff8627137a42d42f9861715d2184c4b68a67068a0d5c5758fe915a615ac562853321f115ae15a83ed1ff23e743e2865521050aae30b8ae90d1615ac155867714ce165c57591e9158a31d478f89bc98eb26f45748613102a204c40693b121de22345738fab1ff22b4a2cbca670c2e2ba434589bd0682184c350862323d515ae533861715d226f478f880d111a20543e487e30c2631d432e848d15a64ec4575835713fe095488b81710aea2b1429793e101b247c43ef8ae704060a7c314856b0b2d4ec62468ad30cc2419422589ff27622b1263ac2ad0c2e2ba44de8f1f10261a2c8778ae718ea1a843538aeb1f562b4a63ac9bd1e3e1a2c15690fe8c2f1b7c575861713fe0d5c5334617869248044de88eb11d24d2c83e8fad147219bc15e817d12da00dc19f8f0b155e02640568c750c2e0e249ab4c75947226f457181ff03da31d2848c6112121528604b8036a93f1a84533549d836a02740dc549b8d32011c02282eaa93319942875001a1664002a4bc3d7076515e630585791f1952562fe8420a927395c2bb8df894a3295c9b88a50a9230d5c853548f84de03a4135548da91614fc07680e704d9522e07880eb04d94f1677385551bd142c644690b0885f10bc9e249a186722682a44c69f12d53e7685a9471049205c47ce5487867a25b2a42cfe314cd520e4ec835313c152064968fe3128d51fe1279392a8fb0d4c533547b9fc6298236cc6230db151e60828482a8ef182c7c44125829e0492a3ac2a906d551ce1d484f2a8e30d1c194476f8ede0c02994d3291b3551be29586e293ef189431389f6a8db16cc577546b88623642957c3e1255d51a61f58f06a8cf0a0c2f18758a8cb18ec3ac54638c2a02b47c7546188d2181429d87bf0d71517e1f6862f1e0d161e34a8586a8bb05ac04483d507be1152a2dc3a308a951668bc9457894a10aaa2ac0d908ad514e11a81df050e084a8bfc7270e9245faa28c08d0185513e0b18f5aa187054c08590c2a89b1c7c0944751815a18543a8544b805601f4099544980361cc40bc544781fa108a9a2c77b0f8a4d12a22c7c90ef1510e7ba812ca883042492753d18ada4f429bbc18d26ed4cee118933aa503038c94051a7877e469a99cc185267142de29090b6a7871a749e1457b8c1e15ea870c68b21c150d61849434a87f01fc2e6543da76603dc0dc543b866a0ce44cc476785621d9c80c5439828600ac06d54378bc63c529d2c6a9274917763e087c710023ff42ee831ca86b08fc1725429810a50a2a19c1df043550c631e8758a85f06348a4522f84760db28e5c45f245d45a630d91688d271a4c8e5542d8c2e4e72a15c0d91e7545a61a69168a85301f42414c89815a3222a13c7cd0a753f4e7e99018a84b18942348646a8470d444e854218c2e) (ReplayFast.packedGroup 6 0x2d925d5c1eb180a15bc40184e3232e2d925c0c1eb031a3014616920f246a039c054856f24be2eac6048f77089e2e025d5c10b00a2493a5cfc8ff0b6623ca583cb0724462c2a47ec3cb08e223f427d4b9d80a2013c5e14b6d82ae2d7e0aa8be496ab03bc92e4b3f984a498c6074acb977a53145ee4a3f821a40220f5c1eb17422cdc0d38c3292bf151c619471da8e230da2e4c5730ae2014c04a80370cfe1a040d1819f024110e62b78a3f24850f761e8936083d730145aa81eb07ba301421c856f085a3ddc2b685c3230230642188c0e8873301421c867f241e19ac2e484ba8cf3051c8a345c987b2040c2168555090d10e66029497018201242e48055021e067421c45c9980a15b42b883d907220feca4b8103085a172438492e10cf22c5a2e4cc05095a15bc2168f7707b2525c024871d0b9124aea5988d88b93303458b85c918451c761ec81030cf3153424345c981be00ec0b18103009603042f685f707821724989857916c2488c7ae8b5916b6075c33c8bed048a0a5c5af808904ca09e4424467996b61d245b6919d04f209fc4af45c982c6040c2b68573043a022402b85c903f640522e4c21d13fd0f762b7842d1eee01242b68571172a10c45cb8b9d07b2483ca4b8391160a0fec97087090e3a1edc1ee84ad17320f042e48b57098a053427e45c98182015408781ab08710f7633985ed0cfe19ac59f84bb22aa15245ab84d329cd07ae5aa81eb180a19e40608c050bda17d42b783dd1eee200c297845887bb17d42f680c108ae15b4602922d07ba15bc2e480c10bda17dc1218239179a2f0c14b8279125507ae5aa8c0503d619e460e4963959616cc56446798ada15c41ec839107f6452433c495f86c22f2a48fc147288119e6a4b8b1a8af30f0498441eb87262d5406085ed0bea117c22b81eb180a2e6c2b6857112c619e42d883dd175615e44b446798ade25942b689630b662e7a0f5cc0529ca30145aa85f5072617b4060845f08ae07ac33c84a5034219cc33f84e9033a20a44af46798ade25942b689630bea17942b8842707220f742d98c2a83d717d41c985ed0182117c22b8c05106a01242f2843929d607ac21394e083d730141c985f50bda030422f8457106a012421c94eb0ce619fc33586810cf2411c08380e5009612940f581a5184507ae0d2891f0ada258c2b98b4d226a08740f581fb176553ae1c986730cfe12b408784ef12be12c461084c516d1538633f856d0ae219ac810c39107b612ea5aacc0529c22d548108b9b0ada15c420e8391010202fa810cb05204212c45cd4b55a9c23014a758c2d09622d52a77cc3728e230725aacc05018230b45c08b5529de17d490785ed08ae19cca78854729cd53c65a68187162d53be5c084a50ce619fc27481a509dd53b633990078bda1b825c0d20f009217b42fa867f0d0215bc02c8f77100610e422c84b109c604825aacc05185a483c5be84a516fe030402486730bda17d433f86810cf219ac22b8b7b086212c45c084ef208e401c5aa4b81834a2e02a75cc0529cb03eca728c2ca9d33c9c3f354e78dc214d2a72c41d017d525e2b6857107b2525aa70d4e11865538e60b8431181915e63448578a19f15b42b88097083a433c95c54a180aa045ca5054e183422e82a6fcc05096230b2388c711015d2f061ea8bc0a9bb19cc33f805500b213baa6dc2f910c143f602990fca9b3059ca6bc3df0a1553562f2866b0d8d534e07f8417017d530602994c08ecf15bc2b88766a94315cc2b8804329413f5e11a828b1fad534604780e9015d533e1348916a99b1cec38d92fca9970254828420784460bd410354c9853a530c14c54c780a6015c14e54c585f22d82a61c56f0ae608d410b54c1808a15cc2b8809d022200daa5fc239042d52f639c81c2a97715b42b9866b24520b9aa5cd4b906860cd455154b992fe0cdc4a94b6396b62db42c88b62a95b52b4493547da95e51f461b54b7978a3022a5ad4b5172944e689c83cf079a304a89cd1391849483e2b68571241d2f1660c8591178952d65c48591173d52cea598c36980715bc2b9920c975f300c2bb8baea9672f242c88c10a96330dc6028577176d3efe0bd817d1f7d508ea118a1ea95f15bc2b685c2a95b52b4551834512a552b619d833912fd52ae3aa826ea9534a5c7a654a787c62fb2810d021294b06340c18b3c97db090c4ff4b0d961a2fb42008bf2a94708e410a5021a0422cfaa4fcbbd0b222f82a4bc41307212f062b7857109ae0ed25d2cba50aee2f029b0c51707212bce9b08af2a90f2edc5ea8265163552162b78571292d51f62b7947d0b662bdaa3ec56d15e151c63228bd4a84f15b42b99228a80b003c8c85261822e49822e3c3e30b8d4f9e1ef8486a20b1a649dc9104a7cb148c37153bf81ce053c0c681c28fd30f7c3f453b19c2e39941328c9ea72318147da53759b7e31cc1328dc6a67b0684778532f9bce3bac29c8ee4a61f178c9875075879241d296bc043008e384c9f28e608d9b124436652a981b606c2950c5e3255148667738ed9086233a2901d4271df63f3c7ca865720cd47ae039806f0a1547a677d8ff8a1df325c6da81871a95434631a86a9272143061ea83df08a542f67bc87672855420e02392a0a02f08dc1094fe980aa01642794fa3898a365a7c8c2d323dd3c7602c92d69e3703f408291949c030fc41c293e695d7)))) (q (q (q (ReplayFast.packedGroup 6 0x1a042b6856f29860d8444a8a6d008e0114477949b11262214904800506f615dc5d28b3905ea2d62536c05307be19cc33f8f9322ea13cc2229170912b00142b6856f16422cd45948b2d05ea225453688930aee3e4c11d8b2696131cf45d04afd96361cf457e8b010aaa153c5cd4b0181d6307257ecb1b01d619cc33f8afd09de13b4290883718392bf658d873d15fa2c045888b0916ae154c5b44b119732154c6104b098a6e03a406f873d00c6019c0028b07164a2e2c5ca87b71fae0dc426294b507361e443d984fa960f154c6164b01963603ac39e8b97182a151c60b4afd9636037c075856f0ae21d9c1dc8b33089e305a401c3d324391cf603380dd000a039c070873d1006490457e87b71fae2c6458488f716220dc42c88b0716022c7c581810d162a0e6c8c69220962b23dc58884c5162e2c54222854927cd2c7e0d68b1696274b2c3f34b079006039c0708afd035e2c5a481c3131275200e0708803166d23de2208836907f00141bd8baf0b222e9241bc56f0ae24ba2401d4cb0e791ede1f08bec8f5b0dc41cb474b8e9604da39ec0ed17a9072610e822f04560722002cc05000a129461644719f321c6c3db43dd81ce463c88c8b0a873b0efc70a41eb87863852096c12d0e364a92002d4af000907262b6857303f62e9a0e2cf2724b10016002821d07ba15b42b981fb18064052002cc05185a12c40028b4b03d649441ee839d11ee3014616920f182603bc89c88fd16fe07148678b14838b00140f58c05185a483c9288b4b182603bc1ce803d184a302c8b6873d038a07221cec1c503d63014616920f000a304c07783dd05fe44e42b6856f0ae23ddc1e8842d072212c428b83fb083a49445a58471162a2c1c0c687ad106e1bfa0e2cc05185a483c0f581bd242100166028c2d241e07ac1ce81eb000a14e41ee8c05185a483c89c880311ee055c2b68571038a00f437d806b1f321c6c3c3883f0722020448188fd24be2c7c8a58b12963f30240c69191232e04b400b8b6505820e6c8cd94b6907f3014616920f03d614e41fd841d162606343dbd405016107160f58005180a30b490784b12465046e37d8f99161500161ee8c05185a483c89c880311ee20fc0f5815705fe00141fd84b116861edc58386ff02361cf458f8aff16762d340d594a503892c7e47b815705fe2c1c08d88fd170a46040c68b11098a2c040d58b168f6f30b4602920f22720f7440185710ada00141fd84b116862d241c8808111ee07ac0ab90cf224602ec04587b7007a23f437f8b7b16461c4c94147b782ae2d1c59e8b1f25aa1edc3894b4991ee07ac0ab8c05241e240c5a4803d02352d0e602920f03d62d548919240800b3014616920f03d60e746168c05241e44e41ee8803000a23dc0f5815705fe2d0c5a78b0716361bec7cc8b0b16c212c45a34b61a41e12c45a48b3d08622c7c0d68b4c969f301490784b1083a2d245a3843122462c7a5a1cc2d180a483c89c83dd100623dc0f58157007a398a0e4c18d03912c2e0c192b0960f00f401f803b160e2bfa47bcc03173900160f58157180a483c00288f7120611c43d687b78f6e13fa481c1eb02ae30149078c0900a2131460b8b6503562df447e84b1169123f60c08ba891ef301490781eb073b03745aa9241012a4ae2002c15709f61ecc3c8800501de03b45aa8c09179e0e747eb8bc4800b13ec3dc88fd000a3022401cc05185a483c0f5856d0ade15c47bb83d1100610b41c884c309620fec20e85171206490447b4903985a30142b6857107a20e4420e84b1241e07ac91a853924662eac58948f782ae13ec47e879916262d2401d818d106e01aa41fc1eb02ae3014616920f0ada15bc2b88c19247a03bc41f8f7707a2200c216839109860fec47e483f83d6055c6028c2d241e48f447b8b19107e30640779139181e014401d8ff091ef303c02881eb180a30b49078c1901de48f40ab913909622d3c01e890287bb3014616920f227207ac2b6857116da2d9c1ee88f7184a306458c923d01de12c420e8b4f072200f41e88c0f00a2240e08d86fb167e1c6ca50918f170523de6028c2d16ce0f740f58b6d241e44e42b68571096223dc5f28be316162d0c29c80ef083a00f41c883d117c2014408d86fb098a1c6c5b0918f29422dd247bcc05185a483c4818b6707ba07ac5b6913911ee30b460284b1241e07ac5cf8c1316962c5407790cf17021bec92f871b231d2e7e6168c050962483c0f581bd173e14e49198b13083a433c891923124be2d545d4c10b249d2e7e6168c050962483c0f58b81055603bc5aa851722462c4a481c56d0ade2e7a47bc56d0ade23dc2d98902970330b40f58c050df601ac38d8799260e2d2c58a918f219e2dfa5b3c56d0ae608745b38231045607ec5d44b67843a15bc2b98be70446085c5e3483f83d630140c684b1169d0f765b381eb16da3014616920f227220fc1ee84b116950f760f580e7007630142b6857105560f742588e6300a22d1a41fcb6703d6039c01d8b6d180a30b49079139031a20fc7f84b6783d62db46028c2d241e44e42b79235247a537c9198b8117ca08c45d88c0b1006138c8cb8b66976308c40f5818d01ce00ec2b6857300a21bec38d812d25fa0b040ff8bb0970307ac6028c2d241e48f4a6f9233031a48d4073803b16da44e429c8be304622e045d58c0900a21bec38d91550356) (ReplayFast.packedGroup 6 0xd2432f88810a3a4b5a426c07504c201e41548023008a011c5578df91a520b247288349109a3952557cb4b00461ddc441807504c201e415480471f0d220e03a826100f20aa434780450086011c42b8883054237e46948c7f155e0b1c7288e4d06ba20e40c68dc6955f01140218269059231223bbcb49169618c442d889711562c7c3bb4a6d96962426150885c91bb061c6d340238046242245bc04700924e742c58601269920ce34c8f2a905b011c703883d0692010c0238c79008a347400f801d030e05fc6d0481b8086011c82547d180ee01e43a7c7d1061a1d3a3e8c045008e0b0c1628d1c8e9f01140238dff059234c2368c2af2285197e5a5824b0c6220b443f8d3506aa197c3a7420b8586082a343c04700924e3201cc355155d008e5a58023101a3be47f188968047008c7c68047117a3c8c47a40238046181403a8043008e01ec1fd8489007211b47088c970d0e205435f826910b51a1e03a807b00460fec244803908da012476080471c22188c30287c90c8e16c42bb8b2c8073008c368881a8047011402180390046011c024807900f61a1c46e87d1106612e445b8f230846173422f84750a924f141d88ef51c2e327c6a88ec7029e3b6411580e7252122de34388bc906723743e886870c0a188c28b8833116e36b434f8ff502ee0d0c4508b491101237634388dd0a2e22f246ec69914da23744448f1f10b523764068ef90c463e8446e4687969a2d3c34391b2969f188ca3487d111b92d3644b880d1df209847f1886e969709844374aaf849e2aba329c33b0ca52d2602280470d320d1c7954b29855a2ca25a3cfef1d3e46ca5a1c5eb08492d062a48422967b011c02486190b192cee311864896730a7c3ef491f809a247a59ac18303023152599d0b110192cc612a91f0963f0ce441e48cf85323dfc14947d1808a01242488501097909863e88261163e01140248b310a3224241f58fcb0c22233c59588dd0922140485b8521097a240433486870ace18a42749067072620543f187d72786092410191f09663098453688dd0fa22c7c595c62328d11f4613080450086011c024807900f622f4791851711ea12e421185490b9a400c77a448b809a41da130c26116562c7c15588bd166224243448f8d102a20343ec888d1df2216c2458461119e417c3e88f8311ba05c4480910b112e16c4372857b11564e54444448b963e2cac13082ab1662242445e8f8d101a3be444686891f96417c9018f951f06233c46e84f509164cac4804b31965622f458f82ab0d220fac311846d1e0e237424890130f9a1f2c77d8ef91f2a0ffe32e8fee84c32cc45958b1f00ea010c023804900f60aac47a88bd0d2a1634300848910b6188c2368c971c223b0460d864707fe09849a84b31808e01242d88b2da63a23d2595cb1f165616c482a80471e4623d44848689165a16cc480910b1e1a2372596d0551212011c79188f52136233a595c07900f6011c79185cd163e01140218ca11aa623d4301862320aa242441e81871b592c7e58f890e965315947ea4b2183da476258fcb1f16422c9e4048b1980ee0114024807b0cd22c6258fcb2100ee0114023804900f62c7c4848b270922142c25c88dd119e3fe43e288171f1a23d4791851e964f2c9c03b8045009201ec25e90650a152c9e58f89090d0e1a5483288dd119e23d42469476874b0e947f24b25891a473a591c48d0c0a473a590c04500921ebc83486690cea2c542a184bc963f01dc022804900f61a443d78b198cea1aac28584bc962f1a0c25f4b15808a0124588c6690cea12fa584c68309792c1e056817718d12c066258d09030633f257ec1551a59229e453868f115d1c4604680df0e225142565c5651fa21d3c81f4a6d808a012428084b8945718147ef468f8d1e50b247bc05700a617f42f8829c91df03dc515489587a2506a449c17b057a445a442c0f907a6110493883b290f700ec025922a907f01fc041921f1e99200e07292d88f2f052491247679f4e070a2e4c49f095e1a12105c2c71a6d018e584820b160e018c105931f082e037482691a9161200141bd867f0cd612dc1ef8487037614bc94d4439882e147a105cb0900c6082c21c88030086172221cc20b1612018c02186810ada15cc33585c90f2e48a41af82eb17b215b42b785c308722cd40728c1884172c2403180dd0ece4b040b186810ada15cc335820b02661e5c914835f05cd1d9e58480630ece082c401c3610f2f492459580e5179d1d9e03180dd2581082e02185730ae243f2031cb1b00c603a406f8b2b0e7a2e2c0d38bd080cf00141bd867f0cd612f2031c73d107e018ca61836116ae2e2417c8b9280c720fc58d80df0e7a018c7eb83611649018e41f88850f6e21ec40187670e7a018c0338065000a224c1b08b99171252d45ca8371098a0e6c9668797002a082a449c83f0e7a0d845ab483f910a21ec44994c30f6e200c3b394270ada15bc5378a7114c220fc59f4893a986224c5b782f51791224ea618aca900719cc33f880309dd22165808b1a90f72c6c0758c1d15fa03741ef848710f62c6c07480df165611145e8487b96122bf458d80df10f623dc59b487b86c222143db94c316c621ec5368b3516621644594487ba9861a042b68047008a526c43d883f293e220c1af8b4090f71a04a4d8045008e2f1c9048be705ea21ea442c7b707be)) (q (ReplayFast.packedGroup 6 0x1f6c12694aa83334184479860d0f262a5457483311076216401f80410ea21e3c5a6857d033221f25a6c03f00821a342be4b4b8cca0c720ccc6590cae00ec01e81770332486c3994b49a13e1e6a203c03b0082101a59ec03f00821a242be4003801e000c07290dd01892cb60a582f3118249b47ac4b27821a05e258fc2f52251201e10c821b010e00d41d947e98d460e5431583ed091a201c219401d803a1fa258cc01d24c12c5600e8fbe9617007478e4b07803a5172565c01d281d2abe00e93ee950f00749b34a6d803a4bba36dc01d0db51e7600e879c93ef007485d4913803a44fa487c01d226d242600e9044920b00748214901803a41aa3f2c01d0fc91ef600e87bc8fd700743f543f7803a0fda2b1c01d0ac523ee00e8fea91f300747ae48f5803a3d8a477c01d1ea500de00e80368113007404448578c62215a476cc8704ca381a474d48306ae0d5452548c78cfe503400248c3803a0f7c7ff48c1829604da1cec0510739216e309885a90a70be4429447181ce11c23cbc10d0f2d15e60288578917b0ad488245158d3e145242bc69f26510ebe29783ae9007012c401459786a2165a3d6c10b10ad0fe61de87ac81af0fe406b407b8d3201ea022c3d5008922e614588ee916f087c96d48af81c2310a455c6ab27c9229e24b8e009147188c4fb48a181be514244dc6992189225e34c90be85cf1a6417342ed8d320bb2174c69905d122260268d96910717c49f6446b8c4a11aa440c3e125fd21fe0209290803f1a648eb401385c64a1a003c401260a1c2405880070026007a1cec0ef073921de200882c90e70ca4195866f0bd63c52437c345068224e2435c8f7261921a603680251e9921962f185e908ad218e334866d09dd217e2628ce290bb36242188d8c8b8b3f9482d85c490b7093419d88e890af062492d485384ee08848bf42eb8d320baa427c26703165342426c095256d212e00e92ae823700ec08d484782a20634a668f70872f1c543c480c500260e5a422c151058e0c02421c165212920f601d80eb0df920e601d80df0dd91dfe07380ef192d0d6609b877f06b11f8635a82b523dd164e040807f0b9513ce2c987e108650ebe00e863f0d5a0ebc2d7942b191208441fb9043028213ca416c0e71615202601e803b18891fb631287c90f52118c85647d184460bd43bbc3050e9f49b409e426b8c12092c150826a8e8734e40c68c86806700bc019817e8d0f03e48ae4649878e0df231dc09d02fd0d2e01f911e8043060c0104261829a04e206bc25701ae029a064c46d08c62a1a03dc34b1e5501e63bd8ffd0f8a20647e0851280eb095414a4049803a0154806404781ca10c4064404589ae1d0c01983b480870bcc92c402399be09fc71d40218076039c94a401f808210041e2908c803b00740108897056222aa00ec023003e0074344860b04c221bc44b824f06a23d1419d885a80470084455401d804222ac42d801f0676008c02187f5003a1a6431382a1116e23d2021cf192032225a011c01d0d320984023804910d63d7c2c585e30c02211c13085b1004621dc03c807b008620543e4875910d2172ca12939f10c9010e00f833b0d7d00865a4801c803f00745a4801f004223041308873115e093c44d804320321de43a9885d0c7634d44214043803e22bc42e83391085008600e8699167a007c13088731212007c47c807900f6173400f826110e6189c0118913003a008403c8b49115e084c44d824f06a24dfc7d88904803b20b41308075008a010c00e886e808b011c024858b268e162200ec075004201e4130882d0df20854022801c80eb20b437c807900f6172a022ceb704fe3912021c82d0df224042d988f4803b007403a82610086036c66b802100f2098441686f9042a007403a804301b622240228047198232e4652827705920b1c6648cd306b6333a293c5fd084901de15093488087008c293888900ee010c476885f003e008c489860504c221dc3138f1f2686205447d87c90c9a192423685b10d0e230a03bc02304c221dc150885e8087007c01185271226098443b888900ee01d4021804900f201ec3a788c308ea0fc4212885f0c320d041258f1f26821fb23a7c5270046098403a804300f20aa442f93bd108918ee00f8a6c8a4f18ec2938b26803f007c416874f0d324ee488386771e5d1d3e444801f00ee011c03c82c10e9e1ddc70382c7061a39ba3bbc2c10fa11d3e160801f00ee011403c874f1a711ade7288c7f04d237e200fc34d003d1a3e0c6818118bd0a06127828085971a34165401f866220b436f807700ea010c00f801d00f201ec82a817f0d1e485443f884b160e2202347c01f105a1b7c00e817f0eee2c6482a883d0d1e20b435b826110c6229c450884f07d63c5c319880911451a3e34782af109a214c41c88b890a72134157804702ee20e442981ed1b412136130824f049a211a41cc177268a0c72105c20b1cda0b24697482d8046243a40dc2050ad51dde347877710720984435802300f201dc03a807b0fda010c82a88b90a322c547bd82a910ae231c24182a1015a118c63e477784c221bc2b286030c4e20f482a8793117a0cc41f591d510b5197e3078aca89830d5412784c08047216c5a587770cbe2134011888303da206c416484d8542212a32fc0230eee01d413080790552010c023884d109637e463f82691ca2) (ReplayFast.packedGroup 6 0x22aa181c2f3060529f653e8982999f17942fa8424999310c496a84618e2e0fe2058c0eb0dda1bfc3878709254e118405842d98d320b643424cc19982332411782211c5533266608e1b044a392a660c223046208b47104cb99c5a08847264ca583863f240614c8b82224f4a644cb0b07c64292642c1ab09d10a2e145876d846a084a0f7c22905e649cc3b5876d0e461d040f7813698fb051c179804324da0c0263ccab5034231de87580368fdf2c040c887ee98db11b42348aa698bf1ab42774c458312062c6224b0198da2c02008c27900211f460a587d0989709ec17c801098573b9464e84011d89309666584311cb1308e62084311921308665384311a8923b6114822d1bf1001e1e280068d6f1adc82588ec91bb237463f47fd849e1ff260cc2b512a1250e1c280368c67184c12583ed0c66250c3eb87c3102a318432b90fa9287198432a8f8892830ad44a8867718321ebc4a047a388d218941f684330f4646ca4a0c92d06a2251a3f4c93f128625043f489449837050c0d846298c5200da60cc94706a625f260bc2d30ec1305607e8a388807181c3e4879f080650743234653849a194a18bcf391df20ac41a98316981f188c6054c0d8d324eea605c24d06763cca604cfc31fc53016248850309790076029801c98070f648c24be783b607e25f2c3cb147d2f8e0a9815702b2341a5f0c5f50bda115a1ccc43125aa1c5c1cc4bdd813a028c14c4bd988264c7a5e8c1571f6d212e07c805302da212a2c1c5831ecd2f3e04193e8979b118ca314bcb8c7e515228ac1770a292f1e3118b60970318fc5c04a01849a0abc3bec177063a1df46cd49839402260a5e2c1e1042d2f0e49e895d06a625324a5c35112952ef60c08d509767365c1798e849763021c2444baf810a04cc25d4bab806204ca52fc6a10d3a1a7c52f4ba98a7236d25d3c46d28c5260e4c189ac974b0a84140416f839605ba5cfc0f701112e7607480ed01c631bc0d38c3e8c1f34c46888d0518aa348467b81830c1d2e6e6e58e7f0a7239f23d8c24d0f612e5e277852f29092e5607a80f706d52e4e1f8863708ad2e2e8fa81bb036a03d40444b8980ae08e40444b839aa206046f44b8181b242025bfcb4b103e3e0a1c0c79f1df61b241c04b7d823e1a14857817e93e7189c312862113e521f669d8e891916064c43e4b7b833e0da25abc47b08f2022243ecd3b1d12382443e8b5696eb462c77349f188c627c25b6c535034e21925b4cdbb1d422d9e0c58c9e92c3255c231896096cb15945354b6386ae24b25abc2c9122d2d3e13485771381283e10b829c85470a8c5074b4d8102021c1544a7d990a412c73240c9819229f42348a7a9533369c6da86451b7929ae19c8b56914333844508c96949317ac2f194c69307260c1ab899a94032d345a749df808200fc01d8c7693af275c54c8a6b06a228024ebc9d713be0d5c52449d786aa0d4c4eb4b6182ee4f6247fc17711fd2d6694b929902fd111e223802525652d5e126861526a92d563e18fe4969f268c1a8898a969b0d541a9898096973c6477d81772662143c2ef8b4a87030fac303846d07021442572c2b703f51fa623487e88f7f14fc3df86be944f47443e14a05867e26b24bac1fb061248ba04cca95144e0fec36f809921ce2bac0b889c7140a25d4505409981321b7c5214a27a1aa0d2404c86df1e16289a55ac2bd02f60ca204cc3491e7a0262502c2ab08da2aea4bac3eb16991ff63138fd081332d3c04c86df12ea0cfc30486df06921e4c7858ae5156a11b41f580ad0ffa4e3c502879b1f5a22347e24099969e0b0436f834903da3c2c55d897d240202640ff91d8969f1b7c4e34b4d8c12092c31382a10c9a1fd477d94031e011ff612587fc969302148634b3d8c2247347f244bba82212ea4e5c43d0a69214e28082aa8ebf0b6c0fc400184c60002151d42306a60d5c4e5400181c6089c13d82a300021d7a3cbc0e703061e5a3c0c2e7056e084a3b8c85325090ff630387c907fa1f5a1c0c53f03064e3a00cc567072a1dc2005c00b003201ac3c0838091ff42ac36c48bd868e22f23a5c7c30f8e3ff49bd4011844245fc38980c3001e00443a548f38db64e1a466c2f3027922ae1b2823b05cd22a61e9844125d5221e2678534863f0ac40bb831e90fb322c1348e088db3209436c486d8506178c373483b9e4e4a9a3edc69109791ec67f2817726591e3e0e681cb01111d5e15093688eab0e2409780368ea304cc01881f88c5300d447d83788c1f0bd43cb460d807600fc020803d1a32311c20e8d148c1700ec0208c871d3a1074747457d8c0a44b49ea451b87b2120a203c0fd055106662be88ff11e6101c46d88ab121a236c0cc89070ace18a483888bb0c22182c3cd879f1df220547ee888d0c220fac8338fd10d7e195c34583110a26221c454817115d5101e47f857d11e606644838407119a3ca445d861107d612345a4860a880f1a8c3158395080e22ec28b881d0b6212341f684f30f62117c27a81d10ac1101e3158199120e159c30883e9080e1e6c3cf8fd1102a20ec84888870a362162203c611080d182e01d8041222915f60cc89070c162cf43c788130fb61d5442c8199120e00ec01f8f1f110e146c13783451075146e126824b1152439c4364199807600fc020906111e6066445d851b22d21d5c44383310692216478888a90c1e))) (q (q (ReplayFast.packedGroup 6 0x3efe6a986451a9520e66b18d111b96370c41c8dbe9f6f3edc2a585490a0e1be41b590851f4d3ede14d8f9d0df246247d34fb1845a3fca7d3cee51cc219147794fa1a926399a7cec3df0911171e2b7856d0b8e53ba7cac9611dc93e4e69486451aa53e266f08d4b030236d27c3cf651b8d2c065808de69ef7353c6f381811b71348e54c8f510302352a662cd2319893d9669481811b4d3d467a88dc69cf746ac0d84e4b9c96129c24d84a5199e1a12725c8c71ec938f616a90a29be342e48d14d9d912e3d4a693c3f120dd29be6938a6e9a0f052c62e45278bd6149a681c29900ba149a1fac3f5014d33fe1558dfb12c61a2429e89c115361b244754cfba2a23c8a66fc15110fd2596310862512c92c0e7a48bc505d51a3e34780c70c8a2c0a637ce9f19bd319e62992be98933aac71e82f11cf52c0e5818c671a051a3e67d868f03063122633c18d18cd318e179927a989f0a8448c40c7818e318c627818319fd318e0c0818d18c5031e6ce8c6f030e031a680c5e50bea108267cc5e50bea10a2572cae505d131de25291789287158c4a186289687480455a8c768f7b0ca43de8b4306552b9657282e499bf37747498191192532ae2fb94c898cb29b41744c5d85ea0042628c18d12c12c7e0268caa8e132c7c3848df10456392a388cc930e22337a622cc0d1a0d2c066328d01030631423f7c7ef1602311462e8cf899f71a3c67d4e9b855611a40bb8a8898a7021c8c345419bf60aac30285410d7d2c0e0c0818318a52bfea528aff03022c0a2e4ce9b0b913d3e359856f0d523d3c74dc2d71ea539c61218b9e866f25ec4a88337126d0c1e0aa83069bfb08d45e24de59bf639c44b1cdfb055651844b14d0f92c235ac3f44c9b9bca326c0c88e9a9907495c05d4c71990631c46874c83990606440c78c5098e34ddc6384a239bfa288a7bbc6b3274d25864b0846d08d225527bac3d5076d3d968b084229ea7059c83d4f3382c2142c90b84ba9ce31a243458a3c9cd74a8c0dc4e6985260a6402b85fd04a6095c3144e478d2a3e72509c469142538d62348a589c4b0af401b4a6994d211a452d4d779aee39a417c8e24893b12747a983909c0700c410d4d2b9a3e3dd48c74d179a2e34ac69982c71c0537ce0b092a29a2f34ac16282c31a2d348e6918e47058e37ca4d8c6050c1226c2713c60523c6438a6fdd46d15e934ae6fd8d2b059239aa65ec051009e012c65e4d5da28208ec8518684989b00f4020803b1899341e0fc91531e6532ae0288caa94473574676814b1a0d288651184691441360e10e821919812c7e3848b1e9af3013c0268d5a988f00f401f803b188d349e2d98a7088e311c439d4cf599ea349a2ddc3d520a516de2dd85b715d9231e33588c69ad735ac7388d8305ea38d26b5ce271af20bc46b54e2785e60be47134e2985e60be47144f638a6648e258bc66f162d3d762f594949ea715c480d4f45969a2f3c2854ca9809a32a2797c5cb0b8608fc9d04d2f809a34ba6e2c0ed1b8938ee31e9080909f213c6e24dfd829e38ea685c1492792070a427c0f1109d02de1e485771e5e02da384c22f044e08b46fb8dfc818f342c2548ddc815f023401d86ff018e1c2415080ae963f37dc58f4f338ae61a126fbc21d240e330258fc229046237da1c1c03f0aee0f241c14839858e2c7a063c8390e1e031a6b4c89506e63d92697c051009e35a2654c04f009632a268dc057046a0222689cd1b1a5e08ac6894d1b845208c468d4f2fa1261c2245ac46d08d222d2795cca11aa6239c6f54c85990a13ba78ecd4305393c5e2f5825322013c0607580df19c13b5601e923e9a6b08c469a4afd97c62bf2762c0eb01de31ca74fcc6d05550b86359900705c138860778e209abb05440a781471ab933166628d229c3b16f42dc8aec973f014c5cf48779b4e31fc43b8e569ae7015c0444303821a0c0a662ce471ae62c7c70e4cb399663ba41e18ece99670f341df8eda9963037c0758cc498d708ec12082e4987f0fdc79d489d913a32c406f8c6a987730fc65980eb01ca30ea659cc6f01be32ca61fc0e701de038461f41f583ea0baa744c8fb097e04844a14e6d84660baa71dc155029233ba715c05301e60222710c0e119c137166e2913b198904b60a7812c987b08ec12082ea90b7181432687f51e323f3c81289c110b62a6a44ec0e701c230f243ac875113a1c0c48a4e1b87c6142a328c7c90c9f19442e7864e884f179c2fc84269b1b31b477349f1829e3632050c25701420a5a4f4d1f913e227a2427c0e319651c2e2e590d1011104ae1608ca11aa603a4085812b0e3e1c2c925884f04ca386416d8ea29c130efc76a4e0180b20f440444dff8056050a6a1cbc51e920bb268fc14f038502d66818c531a36347c0478265016934fe2d989c2816f099405b477182921dc267ac0ed19ea346c69f8d430292089c43f4cab809632aa6d6c0e301d230ea09dc109027536360a981471ac13626062870f297933ce0a4815719e534ee6a98d091b3134de0d0930091cf053ca2193be83d701440f548e591ca16cc4734d35879e0c1a696c27b1949346607f848891fb04345964207802a081a006c14f231e23f438f800d0f160df268ac14f03024ad48c74d098a16130c67ec7e7224e4552671c3d509ae05842854cd78082423246cc4c511b1334e1b082e7245200b495948ab8612) (ReplayFast.packedGroup 6 0x4ae71d852b17be00040d5853303421be482a9189103a0a6c7188201094a149c62983fb02560b0474d88e706b63c747a248e79ea23f247df8f9311cd3a6e6298b03053a3d141b542019eea46247798e1d1d5504ae7ba918918a613d495f8201025538ee295800103423cac37c8e3b1d363f0c29980331e9e12948398fd51ec63a7c6d64e3b8002068428f8fc31c753e4e7e4818d1f7d3d8e74f8de09e9f1a4484586c70bc61b8433a902116213a6e2958e9a9e571be41f1880b1f813b364768e869d5732746f38d951a9e32cc8cb4e9b800206842998fc30dbe147c6284e9581c2039c6204e7b8d0a126c63b4e3b8a6631426f2c18d18fd37160be82bb006d232e981836a9193239423488c90b66232a6decde11b5b325c0c68d4a98a3379c64e8ee518a2353a000c52b000135f61f185cb047e4b8a691c6f91c7533fe3228ec099a7077c1094c498302063c6d54ae5828e05446be496387e24c323f4cdc51ccd183e7a88a991a4606047c945c7a9b212b4211449f81da36b21eec38f0c3247da170c60f19ea407205ac1870312321a008d36d16221b82000c00100222f7c29987e920aa0fec37c9189103a02d425684a926da108c90586e10cee0b848d481b085c312b40b38f752312314c27a81a706c2334c099803103f204ae6f28e191dd23b6c7438ec919d63664114814b01ca21fa05ac7e90df2462440e85331eea00440008bdf23d60a6c82a83fb09ea02d41b386db07b604ac6a98dbd1bd63b6c764814f021606048cf412ba29a258c6fd82ab1f121a242348ac8816b1fa437c9189103a14cc7ba80110002314c82a83fb09ea3f140d2836107b62b946f28d531b7a3a8c76d8d991d92051c0858189233d00063f49055016a059c285909d1c3612bc1c6801118a614cc27a911b06d20d940de81a7061a0b0416f8000816b004462986f9016a18f484081a706d102d65ef86f923122a643f4881d0022446c62985c7053614cc82a86b309ea02d433486750dba0da41b281bd02d63f1418684bb1be23f2467f8ea31cce062c09540b58fd21be48c4881d0022314c5ef829b0a66415427a86e11c623d8c1b48365037a05ac7e283db26da126c88d86f9061a0b04170800199fe3a8c7338eb719d6000470c401197be314c3f48011095a12bc254849f1eba4db42118f4f016a41440168095141e3d1205ac01117be3122008cbdf18a61fa482a80110cee1aa48c4881d016a3d1488e835f06b60d3c16082eb160607ec016803120a24c841ee901f018e03bc67ac60f03021a3e0c68c6887bb453479540d39942354c6f583dd1b7902d63f480110d52462440e85331eea1b7433a867717be47ac629829b07f62a6405a9081034e06bc0698f510242250c12982951e920dac0b688f907b646a47e4868f07ba453467a40b580221aa48c48bdf15321fa440e86dd0ce619d43348c53053641541fd86b3043239ec1b5816d061a0b6c28582c1097637c47a88a991f921a3c1ee914d016a34a273dcc53043214cc7ba918906622f7c27a81bd1f8a06941ae83db1982377c8a68de50a820d1c74d4ddf9d0e399c7748edb1d9236640a580f110fd00463f480110f5e2f7c629829b0a661b847188f63036205846ef8c6728e938c6a2b88829bbf1a642f686b30a160f6c2158f631cf500463d78bdf18a614cc82a86b309ea06f40b58fc50dc206940d3835d1c3642741ed85ed06be207410c936d1982129c24d8c4500220b041a38ddf19ff33fc8a64ddf9d0e354c75b8c7d1b3100466608de51ade354c75b8e671dd236646758e87028e0bc407880109bbb36646ba86451b21371671185911cb136ce3228eb698ef178ca0a484f9b8a213a2f8c5f10bc6040c07d8c769a93397471f8e7d1b2235246704d6f9bde348471b8e2d1ade36c61638c7c9b1f038c0084d4981c6052c0084d3385f20bd47394d179b0a35bc1788d7c98ef31dc86c4c95844638c23f7d14919391fa63f78d171b62150c14d8fc309521fa429989610a3e1be479e9189229a02fc6ef8db3192a35240738d2a8fdf345c6d88543053612a43f487ee9a2f36c42a191eb18a63f0c252849b094e12a43f4816b1f8a069470d85bb213a14cc0d38b1f0a3e3cf478a85e30bd217ac89586e1014e313433b81210c52075468b8961229a363c6d98e951d56325475f8ecd021a023c18983712891345e699836115ca080474f8d17017134ce74f8a991f92062c0c38d329b6314ac7e187e90a66446c7598e9d1b723b9418980c89a1f0b9c0994c939bce3a740c28db88fdf02fc3f747e99f6e3f0c3f485330a560d6c1af81670a16427425484f526de3f5c0d792671a1e3a7c6ee8db10306324a7ebd20b03613ede7e18fb70a96150c7d383e31f813f4625785c89f9331fc6508645192d3ede7e187e91893059c70d84a91f4d1fa67e88fb70a863f249b7835f094a3f0c27a85331fae41cc3f481af0df2499c1ad8e9f018e343a3f4d36f18a613d41ad86f903623d143d793210062085c74f80c7229a31243f44fd78a861be48c4468f8d1e3d427e8cfb70a86314c7e48fd1069a4afc1b54fd19f6e150c7e484a505363f0c0b58fc51c3642742999073017e3f447eac961229a3ba27e8ce9f21dd3efe7df8d289f933edc2a1851e9f6f14ac7db835f1f8614cc9b78b011f293f162a591749f870f7c2a48b490a153f0637c908506d5)) (q (ReplayFast.packedGroup 6 0x33ce0a78cf28ebf08f43af4b1980a62c62695c62721d12b1e01e90c289e718ac279411b81ce046a557c6ad155d2ac65638463156131762698ef098a3327c1328e1687eb36cc75641dd83ba0fd41ae82dd095e12b402d928d204a06d429784d11bee340489188c79d363e521fac1dd06ba0fd2425cdd908a2375a1fac1dd0a0612441fa805302da212c4639163048a3f04715808901a23142463c1dd07ea3e9c425c491109637dc07c8f9d22160fec7e091a908e34ebc8a68ca11bd6354c23893be87eb07741ae8c5d07ea409480688c7092207748ad8fa722c61a5461786849a334fdc8264c5d98ba0fd69d783f49a2710b4885914d1ffe328262ed363204912ae0dc935f022e00da1fac49f1d6632746a78de71cc2339c0a78d2c83bb0fd40ee84af185e30b42e444118d6253542e441dd8a0614140ee90210956104407d8d4f1d023e9c0a88b8918ba02547a64c5d9d6639041788e6104ee3b94078904719ce0a4c62e8d95034a135c90c89d298ef415405f4411895640846f384111a5519c682a91228957140c24881dd204203fc5b58d19097e2c5c82a86991f6e0d3a213c9611dcd104607680ef1cb507760ee84af185e30b42e483f589a23bc2190c5e70bf210a20eed0210a0a140c1b581cd082207748298d4f0c3a411c68481a31b2907761b581dd034e3bc20eed02106d607342088423070a109c8ca84911f82415446385030a0a0fd4255805509b2135c0a080890642392c689867114da077412344aba0420dac0e68411232a0fd421183850956415421384911f82231c28181bb1eda3e9c338c5cd00e23892208c8c70a0614142489045091214bc82a8fc123ea022463b84410346035429693ff0cd219c433b8b110b863a24208843b03be076c1234c778a5e47d445383f10376136426b930108ba0fd42f78c771c4a45821bac69121161b1c25f83750bc622542294d3ba29a34ea829cee50c3a2582823c52f08aa135c0dd504587be410e0818486a05b0de471250258362134c0db4db19a96384473e8ead1b6236427efcd511fbe3a12810cef103420daa41dcc9d1a9e339c6ca883b0fcd407672a8d7505e6393280dcd750cf234a2662c5a1100d313e4b08d6b198a313c4944df781f24f9a5bed0070d620d345be47099bee1c22809c52f08a9403626884d90371401e35a9102a0071ad41918b150d0940063f387230e72347a696c08d1a5933fe7648cff1cad35b617982f11ad93ffe8a48cea9fd732d48a48c729a57353c6f38f7b1a5636e27eace851aa23f547efc2c71c2d2cb66a78e811cc236547598db91c26042c1638b2c9fab3a147328dbb1d6a23f46cb4fc59dce45cc7324d8f9b2e35447428ce91d6a3994721814705e6363a7e1cce92292327a3f7c7ef19cd3f0634a91b099f304442568cf902fe172405285e7085123a64748fc115420d4453b4fc191d2282a14ac5e30bd60a527dcc14f024d0c861c2916105760af419083f5006d340668085c90bce17e42104fb7a1723f9a7c9c29d166245127bac3f110ca10827b1c05b0361344e02b81e11285303610e8d13181a454a712ca6d069e2b147124f4f9f7219327a2c6030c122702799cab515d604ca795c02d1e993b3685c832a9d37379c64e81831b7138c69298ab2800300042548e309cf7025c088817e9bbf3b346ef45f187c616142e1412d87be3a6a000c001253a000409685f11cf617c4096816101f64b040a14e7ba0d237cc9e34e3b87c6202a718c0011de117c609680010be241a494e9239037135f625393888be3000409685f11dba06ea6a4c0e501e2332a637cd6b1a9117c6834929d247104b671d8001216604b46be881d0be231bc28b8e7a98df00040968e3b02c2142c1ef83db08563bfa2f8d29b034640b477f8c6f0be238c271dc12d000241a471d929d03724ecc14d80f91d57145c2ae4e7ba1664ebc8a690009c7704b4000929b03a2073477f929d1c6134fe69f89c0996303a40758e5c8dc738ec371474381d232c225dc7431b9d04b6000929d000241a437186690cea3d1479584bb168239ec6f993b3037250f403f80dd05362e547df8f1d1ea214dc95f82c1025939ee0009069036a06dc0b081430056041c06d80dd053603dc29b8fbf1e3a49ac7a844bb89763aac6f993b31cf606e2755c1b5036e3aac7994f4580024a6c0e88e9f1dcd3c767c98f50966b407c347cb350d1e3412755c55d1d3703e42414e7b81f2157414d4e3b9dfe19dc8874def9d9210046504c8398b6063467b489d8452088c6f7449f893e2272637c5510aaa45e25efc191031e31525a0c54f08fd239e1e483c31d7518766dc8d4f030e32722c5c07f22e238c2008c5ed22c239ea000c0010022162c29584ad012e12a414d94d91905162e2c58011095212b45a085c68b1700042c5914b0a560a6a2c5c53329da239c354858b07c6202c7e28fc08b17239c36e858b000200442548fc3034214ac6378f948b17004425784ad000204440b3813305c6162c29580010022059c088813309521a4c0088167000204440998fc309521acc30e8fa727a6439c7a248e780221acc25785c90a56000414d8c5303421ebc154836882572f9c2ff4011800204ac008854305364132008c001034214ac5ef88e70022000409583db0a1605b446548e78a56000414d914b025700040d6812a840332846f5818d1aa5) (q (ReplayFast.packedGroup 6 0x409429780d927c633d44428c3509b205040f18684801f003c0e4801729de0f7c0ee888b0ada15bc2b9834d03fe30dca438d3e83930774007801729de0f7c254888b0e3a00142b6856f066213d42f785f1186e2c6c0e483c90a822dbc8cb8b508be353bc1ef888b094a17b42fa84c309a62f0458c91af08ba0fec8228bd5186e2e845a88c11029e20222f7c00f002e53bc1ef81dd11161c742b6856f066213d4254858d15fe15049e8458d8ada15bc8a693d0802f077400784a50cd617942b785f0801f1a3c1ae801703ba12a40b5800f07c6067c0d0819d039a2e246c74239858e37e200bc1dd094a129c00783e3002e1ab46228c8e802f003c1f1868f02d607345c4835d03ba12a42528491094e08e40d2852f034e411414980170a3e31dc1a6858d23a6313c4f48c6e802f08e4297800f07c61a3c0b581cd1712069c1499045099e06941ae81dd0952129424884a707f631142d78c6f0bde1a1400b8f230b9a087466f8d1310a6379623489f48473003c1f1868f02d607341ae81dd095212447f48089047e3f5400783e30d1e05ac0e684911fd2022411f821d17120d740ee84a919c6068c11c92f3208e486428f829318ee259c87789e98e86344c4f44d9988da2ac211cc3e302d62e240d1829319c612a425283fb1e46391c11c921919be27d4689d03904ee09ec6614d099d8211447674cdf9c9a39746948e591cae352466f48a19a962284a748d9099b739346ba8d2918fa39521ccc3bf0731237669e8c8d030e36ba3a1c8dd1a511a3e347800f07c6077425284a70e86323e797851e8e871a3c0ee84910e861ab428f84a716f917e62f385f908491a3e0ee84a5094e003c3478c458b862ef630c85f091cf1ab42c6468f8d5a1a3a3a3ca870a59163635886c5069a1a148fd90a30b191d0e0ee84a50e86003c0da84d10d1d1d0e00784d903ba1294347c36b22c64ccc16d82cf1ebe179c886443b977a36ea1bec371077a0e6a177c3bf1fe5078e204840f1bee10ec1bc80d503c600da00ac015038502de0c68c80815f37946944017847e38f200ac7390e761c8c7cc801525c2416c657401598aa1f9c62d400f83ba0cc427a84c306fa117c1ef8491094a003c0de904525e610b4885852f07f6105440e851d0a8230e476484511db6135c26a843f088206ec97b8786801f07741be800f0e86147c358847f221610b47ce80f901ba01fc2528491094e0f7c254888b0986005426c8ce3188a02bc47393751a7d00561be800f08fe14bc7ce80f9037100462a08dea801f077425285050922129c1be83df0952222c19884c307f6207428e8015090e45c406e82ef0d5a004400b800f18b636646ba8d8716e2320c05b8c451ac9003e1ef888b001d00463568ce30b4e4c5c2f78fc100210bbe1be833103ba1414252881d0a3a00546fb9171082a0fec24884a707be12a4445845f09ea130c177868f09b2134c0a0900702fe4eb401682170526190461a92f68d1f0f7c254888b0e8e005a177c0d30d1e150200ac3fb07be12a4445845f09ea130c216910b05de127c689860f0a8202bc26b801485df0fec1ef84a911161104177868f03521d1e69d80159906003e00780148d1f034c347914c8e871294839851e8e1306346474017802e358a307cd531bd50df671281dd09521414281837d1f7e3774684870922564d4c307470983ba12a47df81470212130c3f387250e3604a416087230e5214142818d09009a00f42528fc91e3a061c54c819f0e861c2466d8cfe86fb38941fd81dd098637747e284cf1e8e10742548fbf0fce32cc67f87250e8e0df41b88ecf1db6191472c4f479f8a37740ee8fc90a0614142548fbf1e8e34240d0901b830e2a627a3c4c31bba3efc3f387230e723f249df8f509afb46a482681ba9a8b352470a470986ba1c2266dd0530dd91e1e25390071af91c5e3f383970e510bbe7a88df7085a212a035c0510df601ac3a3878705dd02be47380af18fe396472b87171995239e6508edb1d921c5c67540af989a239c11780af1922053c62a8d41194e1c5e1fc808d0e2e0312648c0090dfe3d1c37687130f2203141fc8cda815f00246a28c91016633740a780ae9aa732846a9942f19d5247e64880b322923372404c8e7045e03b40288c4d0dda1bec3c8874705de3b1a37ecc8f031a3502177c37122de0e6a059cd45031a324200bc809009a31cc6888deb1b8e375c0a387e7045e03a483a4015829201346948c7f1cce395c3f380e7031a0f24394901b0696247c1608df9044a0bbc711400f81da05241fd888b001e32846a9818d20bd003e0768149009a222c2078c4d07f608bc833906b18aa35041e486fd0df61bb43a68f990e8e1c8c09c800f002a005c059927f06fe0a8468e85b31ece0824690506b829201343f3818d0e524b74647506781da052444583fb081e419c82f8c54a0cf08bc07681490fce247c39183c90e723dc4647505f8386416e39c873b0e463e649498138a0a74b641e48ee8a04304343b381389fff402c22a4fc183c23dfa7cac4cf18213a266178fd08473442411c85c29cb717c45c48fda9c8f170c8849171047308e47ed4e2589a63f12003c0eb000d37160bd8dc495fb053c57e4b9d81e22e72052c0a502fd23360a488cc8eaf18243ab48438226210a422c229108936ce0a391a4995717b4655413b828e04ea696c4931c8d) (ReplayFast.packedGroup 6 0x2ea46cf497f98e614e464b496f96ea37a20edc1db2451253e0478091188124d68d0832b04b6250a490c14d02a6056467747979b261e5c64c48e785e623023f5c7eb1242239a492c33d1d390e5e1cb82aa92431fac1a18345132523c64788921068a0cf44d34921937e0ce454b491f86ae215a48dc1571b2523c64b7894f12411fc631187f091cf24d41a089208fd726fc4b7833f14750cce3f5833306823fea3f5ca3b14320cec4c94333937e0ccc54b40ff81fe1faa1cbd32f06d20e5c08283670482482c02483d90971231e4a082e88fdf090c477896305510e5e7788397036214d4222932e8fd74c7c85c91668e7f3bac6ca84c51dad17e60a58382872f0e5c0d58ef0872f3bc499785f90e7e14d40d689cb085a0d9c702836927d60eec42983968e7f044404b935302fe480439f87eb12860e1419389cb1eb917e67788535035a10b42fc83fb107631c43f7483ba6c64cba2fcd32f0bf214d421681ad13963bac6ca8ed7098a20ea2fcc5f9265d1cfe9008ab5006d0e5e6f38eeb19ce365476b815701c2070c26283970e7d221633a84b690b7021418648539d3a379c0c88c9c908f379c0c78d4e8b47168c320483992a6249c19989389013246c1a989188f0f181430489248eff25fc43789268e3b0cd45454709a972287c19e8a448e030204a1f46f394be1b4a361c23b01111af60708d888d1f056469a45f981fe452a2e4cb4927ee2ec4186458d969a46122c4c4f915bd13561ec83d306f10a5e1088296893b0d144c644718676248a21dc62327ae144a213c62327b110467908f0c83eb0c240fa43758bee1a0458a8fe6856f46a405e931f013611620fac2b703e90c866dd8c9f030e354213cc22f044e08846f641c9994e09e469040d3845e08b474140c7877a10c4648406b80a6016422a40179e423e0435e40159df23c92008d4b311e1003e0078015284e15b42b7833106b60d7c9e885b7002e00446164017800a01042618bb717d22e849e88c1d0456055439e82ab08da01ac7ca8c32802315bc71d84f508be0f7c4459185095241542b6856f0b1a1c040084015818e14bc00a80c7002e034c82a86910922140c36383750bc617a420884d508a5034e00a800f002e031c1af905526de12a42fc84a520e6072445c85050a062e7c885835b0d22124421684c301a62df40d484d506421624155847108da212a069c43b229a034c6f78588818f031c26884cb002a1ac421386911fa212fc348850309a21ac41a683492116415424e4427818e005428e800f0d62132c3618e9f26de13442e4835f002e0d6c1a68d5d0bdd02de05b8d30818f031c00a86910a0a12442818017001e0d7c1a6834920aa422c9b784271eb6136602d81b4884f12fc213839100662c02063c00f06be141428180c709b21a3c9af89008d1f0d7ca1e40c7802e005428e84a9001e109c9b7835f0d2212445be8e9f018d17e625286910922140c71d88e7264517c631c93a68bdf325c6f08d4b1cfa211c708458b88e237a22c4cee9192e37846a5818d2299150628f8e9a89af0ea401b44cd855611b471844519b322ac42348aa883bb0bcc6984015802a14bc3798015001e140c282801706be0724738910b01aa4144297849107e2516422984d709aa06d40ee84a50bf21e1a0e4c52f1ffd0056007835f06b6005c00a936f03922e5402985030a0a240406d809d0a3e231a0e4c00f002a4dbc1af80170986402c806845109a6147c74481c888a3005437942e18a06141494b41c999ce3b5c772843110750056281800f002e0d6c1af8015172a014c26181c909a6134426781ad0a0a240468d8e71247220742d682e1095212bc2568d0085c334ec2288ec505c10726007835b06be00545ca805307f614144808d1b1ce22e7c91c80db287a20742c5809d09b216a426684a903911336069914d087710ec80f44719aa2063464f44519bc236446b5877f1b5a342a190ca231a5e0874121823b1b6232cc62388391d8a3fca00ac50308e21344269800f06be06c49818015095a12a41908fd0802b003c1af8017260630ec26784d109a6132c1fd835b0986288c2668015275e129c2529007189a10ac2fc884b1a124e9c725891f0c320efc648845126461c246064015802a3faa266cc3b213200546d68c21031a308a238c00f06be06e400784d709b20fec1af8017036e4c0c90c8fc308e21ad41918fd11c9511c6007930309b20d7c1a7869908e233e49d7447189ae0fec007835f098612a4252884b0166114476341e38c0a3eec8dd4017801e0f7c8c290550a0a003c1ef84df002e14bc77841dd903a0fec0dc847102223d6c1a3863a802f003c1ef84df0a5e005c254800f07be461420784df020a346c7ed81dd26060d7c1ad845f066213d42618e3b103a004471d83df230a20740828d1b09be10b41fd8d3b190606e45cf8441043a08ec0598d6f08a234cc5378ec883bb003c1ef918520aa134c778800f02c20154461823b09b2135c902879d07be005c26984cd260605c426f835f230a0fc421683fb08be0a7c19884f5082a103c25485890022129c80381a908ba354c30f885b1bf5005e00783df09be0d7c00b852f0369072626c8e88802f317400783df230a147400783df230a103c20a888b09be0d7c1ad83fb020a117c19884f5094e124428284a91a36396c0698fdb103a1504155914d0382)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e20e7c4b7039e156a096c48d1799045e15783350ef902e61558079017241548308acf0c4a045a05cc2ab00f202e4311851903a22ba482a812d07ee09f432d8aab14d626e21fbc51903a241540968ae907ed094612889c287ef1a7c13ed0611e8a0a0c82a86230a321b4c41187c904fa3a6c7bd86711ec509f60d6935300ba4ebc14f8e4f0c9a117c815412d8ab61574284812d1761093e3508a6081732ba43c9905520c20a0c19888a30172045a0ccc655086d045e55d89c716ca2bc205cc8a3022e2afc55589f901720fa432e84c0822f228ca348a4f04f902e605c86d1130e27ac5b28a0280f30aac0cc946500f2093c0cc82ab080a4dc45408a910a520744a0389ab2796045c4589193091a0fdc9da9462880b01e412782ab03322a8c4f1852903a210142428a80880b354c548424f83320aaca32824e852f373c64381831b55094e1298296863f327474e81931a9d093e155819900f2093a18dc3350672265a18cd20b23560c5e33a84bc849f093c31f937101b214a40e8940727960adc9af91930066045c25583f717ba3de41528b5702b6162a127c24f0a520744242424f862e0ac418c824f06a205dc18f877b0f8a0c6c3818ae08637145469a8abc86330ac45068a5d13f50c5e5318a7913b60d540bb885680f30aac0cc9465062e0aac0cc807911662a4c15581d10c0a14a4246831913ca03649b8940703722a0c4d681712326045c1f580ad26e60fdc3e191cb1ef10c6618c82ab03a214a42428a83237620543a993f1135901e60e886050a5201e453288e3063627f406c9371280e06e455689bb022e464c1f580ad11d60fdc3d08404863705dc19e8605049e189c1a8905d0ba21a249aa846a80f30744294831b01b24dc431f940703724d7c0b88117232605fc1fb8bdd1ef20a7c22f851b067a123403c81e30bb23bf228dca551346123462e94008637146c2ab831a8b2f4bd41b5455786a212340bb833d00f23bf4126898a863707442948557090a0c6a2abc2b1067a44444068a8b111a3ce432b93dc863727b4127831a8a370744294848d02ee0cf48dd880d111a4dcc2428a548a27045c0bf43178556066418b8513151d10169da84048a273c34311868915363ca4264d46914fd131e22f81e2862f188c5b08605067a00e42168d01101a223479c831713aa29443fd824d1339121623a8eaa88d72b5c7948aac86370cf4246817700f20c6a233c3950ace1234630896d1b121f0c06082490fc634bc14e44378cc2196c331851286330d144d6427d8d3e3cb44f3419985560c640cc8a9f0a5642cc56e8acd120e094457a419985560c640cc8a8f0a5642cca18833d03a227e456c843714c106661558319033250c429590b313e642cc54e8a89072a18142b389e11b1225b413e8eb483330aac18c852b03a21d6430f86350c7a066221bc281279e165a0ccc0010ab6181419e8199086e203435d865508ce0944503824f1b11119e4fa8517049e4d545534437867a223479c843720323fe44fa44379ff22962128c3950c561a8c2b3848d07da209c3e187c10f521f8c2428437086611ac3fc84c70992190c23385b9262651fc9cd871304a2030a0e7c557039e146a278c24f1e050c66278831915262b8419e8cf9158619661f6817721bd0c6656e860506323ed45424319867a005c19e8a5706a61a840bb86050c463c3c853881f0cb20c62545c2b10d4e2f1a52dd0e31485291e19e86051e1e00e440f8fcf237113c652384f114b62a8c568862502ee0fb4a0f882694b71a9c5918a8b0c5e37bc36944f189e22a842788a5a978f20344468813091a4e0a278c6a709e2517c5444a67862e4c9c5334b23856229761a9851494b70cf45918ace948f291c53c8a4d14b6293e827881f1df6209a523ca4714ba293a523cbc728be291a6f7d1e9103d297619e8a5c9b6301f428d4d9d869e0d9a50bc343067a285a52ec60523762c944068a5d1df24f526a5d05507221f6a4fbc48d1b3a3182400c6191a951de685a89f7112d1dce91c81ad034e2cd22b4c6bb101a22340bb85110a1e177c3328772891f15a424788008bbb1de431a8d2a8a2717742894dad8d4e43826cec7c52781366634583430d76438440685db270936261f68f9b1ff1357624990c89aa718c4a344d4b871e1a549ab47ab81ca1eac89e4d438d163c3269dc68b29211fb630387ec89e70e54279477d82ee1df42ec93d8904f05dc4134d35891a5002697c2030ad534268c292f306d5341e7e78d01867a46ea67cc80d237533d60d88445036933be0b385ba8fd72bac3f54cdf8c6e1aba667c6b51b39324669c8dcf030236aa647d0371b8d31c633b91aa98bb1f1447545cf8b9e1afa5c1cb831b75313e0578dc6908f211c74e4c459b9e312469c8c2389523a72610d1511c0d30362548ef097832a647a881831f912ec673581b697532bac1864b95991a39540748b4896fb038c6834b7584f609fc70f40cd9efe03325a4ce551b0a33647398d071c6d0fd61fa8e54963337c405f4b019f7e406c7e44aff9d6636547408e6111fa36e2558c63f21720a62554c2371a860c3254bd01706cd1e5e6c98de31b6e3abc73f82f30f2d29be67989f11a19297e111822d1c4528ee74a80df1969287e1eb927d17112866002837b199d27a612d80a6939708f40fc49bf810a01f424349939a8e39e41628e92931b) (ReplayFast.packedGroup 6 0x3fdc2ed8dad14b10fbe1f78077082228a451b9391146910461f7841100ee28bca2f8a4488230fbc03b842f082201dc1f7842f133211f43098b24885f28c42be8345131d0fbe1f78add00ee0fbc872880d1df22b7c260862f08b110161a7836487df01dc20283ef085d101657d83ef8d163c3403b89f7159d0b3615081e284df2a7c4e28a0914ea2e9457a426d8b62144a127c48d21fd01de9ed8077049e28cc56f826d13720cfc30b8a8f27f62982136cadf137209b45478aab02ee188c0cc426d9372418c1a48405240207fc5558b2115a9093e03b8a3300ee2b7c56e868b049e2d1a03bc26d00ee09bc1bc82cd067e0cc47858b2b135d09be137837904da01dc166c48d132a2e9c3118a250c2e15d2137c37904da01dc137869f0c464f5441188210f920b342468f0716c2174c28e855715362ca452542cd8c461322137d0630692188c9ea8f45104620943a986c91e160b3429e842728d23c1c0c189af1566177c0f6826e859b13e427b93d5104a1b2441187530fb23d1431194691e0e22ec4d788bf1566177c1f7857b1e2216f4a46908c80ef01dc16684859f8e2902166c07704da1a7c5208529091a2cca03bc26d059a0cfc03b93d50afa207c5a58a9e80ef0b3419f8076859b350c4e240778c464f54411881f0ea63f3c87189c5084e51a478381711572177c562880115de01dc81f8b3914110a0e19e849c84db131c82a8a4304da11f4242868b0c0a15a4550426d86f2131c136803b08fa244457d8283138e123452d86050a121f143648d9b1fee05c40c381830bbe176c56287bf0a7a36b4400846f0b120b34578426d88fa2bec4e38f1f0a1220543e287531fee09b42ef8a0b16724d6a263c5ab01322aec5218aa1138e165426345ab88fa2aec59e8afa8b2b50ec502457596c2286a264cb61099115767248df5058e34922abc81d23ba349a294c5cf1fe910169a9912b08090c6e28a831b1439146e64f8191032637a48ff8d508a2b0cfc19a83431355143e7218e8519d22df46cb43819046207c1c08824898f0abc3d8448f8d162d1a242caa31402272223ec48510de0d0c4cc423984723932142c1a5050910ee246843a88b3093c369445388621eaa0bac175069202e21f3c0bd289602fa1dac02d10010de61558175056f2a5405c4285834611620bac2ab04fa519406841739df64dca068c2ab017209f40b9852903a24d7c1a38ab5216a096c12c80370bfa17dc2f982b521ce2eb406886af0ef103469af83ab0b5e16ac22e84530cea034497a837922d60d8c185875a82e709f405c82ab02e62bec0e88529050a03643ef8b3126e2501c0ba82a5056e2ec414f82031e92085c0b8855f010a00d422f8f57217a4a841f393350b0e37ec81d86231362192c3fb87f51f5e3bec2ca91f315b50a1657d852903a22824318824f14ea27141ab824b05421b547298823179e3e145d880c105090ace01a83b482e709f40b9847d14660acc15580b92366203477c862303a214a41a1848f0fbe0adc14f84c70abd11f6155827d02e6188c23e42b783a214a4a038df3279505ce56f82b704fa02e4155817502e5093e34f824e891f51ec4fc42b794862b7c24690e510261a2c15b938115ed0ade1568a7685671a2c51941758a5207449af889301b22cc49ac821102fa12ac1d58c3e82e70aac13e8605085a123415b862708fa290c4868911050629dc4e3834321ca1a9c156824b0542078c40a8813101a0acc6cc848f1f7a1d4c0ba8173079a4fcca4586eb246d11f678694690d161a245128f2914790ade5058d43139d09f613e82ab28620aac05c827d056e14ac87c42b78a561b8ca37817d0cd219d415b852b0dc605f40e88eab03a214ac23e92f927662ec45e7815f06d50ade29581d1056e143c6f9943d27664fdc1b5450f8abe4be425e8db1176109f613e850f15f5144e40e8dfa8a1f09f456e827d085f517c566427d817209f4873842f159e2b7c7fc87c52782290a284c817278244bc4cc442f885e517c00b8343068a2642217c42f145226cc78f880d1df2130617e8a56885f350c516427d817209f42178aeb02e2142456189fd13760fb486584c08a13123428787c5102e2b3c50589c709830fb430989bd0982195c3e18c60885f42d4575824902e214241278abf085e15d2284c48d0d3e366c3e187c5102e209428983ed0c5e4ff428489870c2626f432a93648a130d5c284899e8a2727d448f8a5884fb09f42898a3706861a2c30286bb102a1d4c4fe8a3713764fcc1358077155a079c7918ad68a272b3c1f68ff90f861f1440b93c113a21814260899884fb144c28a827d139a18cc4c84515945227bc872880d1df23f8c52b45138d3e1234858880d086e46ea284c613098326f432a8804859b204c3b188150ea607b481f948f1e7e0b32233c62b08cd1216522833f139111ae517833f136d10de1a283430c0a26647da898e880b02f405f91a9005601f460d43f78c720a6215bc05b1eb601f49d9428394861a2c57d427d8686005a0e7c5292796144c9ac40b9817201e40e782aa83330fac53583390331073e294851920aa0a0c2f182b715d214a40e8855b275e393c74d40b980f20aac05c80010a561a4428c886d20aa19d40e740b9817209f403c426d8c120a84125826c84fb415413e812d951e29fc09689a884fb2a345428b2b14f502e603c82ab28ce)) (q (ReplayFast.packedGroup 6 0x10a63bd8e5c87df15bc35681be84eb04e41b581d100ee14bc3ec81a7039604cc82a81070062016c74f8ead18de39f46c8864f212e3ba209cc07706d6072c09981130056009c018944f00b607340e8864302721ad455a8375222e3f9c2f585fd04ea1a7c0dd86ad01b60e8c3fb83ef085234243b184591f4d10a69be8429067e12b427543ef80b612a4258851f09d60cfc293427586d6072c0998139156a0cc4a2781131fce445c013837500ee1ad4187864303a24eb4083803100b614bc0d3800f114609d43fd847f0e661c0a13ac5eb00b612cc25882750a3e149c9ab86ad08be1fdc5ca862b1a260fbc4e7462b9cbe18ac3ac47fb8bfa17ac8ca84290716410a09cc64300ee0dac0e58133020e016c261834f0506321c7288d811cde03a4026822d02963a7409c84a909621ca474c92651d1d1cce84b8fa68c870dac0e5813300564aca17ec1d1275a06f429783650662066c39987371df2206432182ab237629a423482fd15a11fe629c93cd1b6d1fde10c821b01062eaa330c6b1095e12a4a6a86608fb3415423f47d79f7e1f9c6ee45b78b6e33aa0c0cb53170e06045d146e38dc62e8a38ec07709a212a4616871c8f8f12442818c850cd245ec602838b0a3d1f0669e8c8d03263a2a3d8ceb71c160e0c75247ab9a263954711827f19950e7632a850316b1031e5cd889d018e23a46e843059d6636544668e80818f2e6c65480c70f561cac39486c11c2a0c141ce8d6a818f362c6c38caf018e36423d5c8cd027a34cc71b44a7894e4eba1d1c1330a0600ac27583a301b51e8e6e88d851b5e3ab429c8a3e8f430a0c14b477d91d23a2a3bdce591996395c6648da68eef344c3a147639d6639047408e61193a384c178827704ca26023adc8dd1ade08e40c3827705e2274c4ed801713b91d666ba8ccb203a388c13f83588e9723a45ca423999b608e469447478e6e1f5429f88e91a922d2238ecc2f1fa23dea381cd951c823a047308b7d19cd1bae6ac818318b51b8e5c3818316391b561e083c71d751b466db818319311aee1188c9487cf12441f346a79aee0bcc1788d668d3f3f4478446718b42528a336c22b0705198e24884be8cc313447a9465b9c5235b46bd46558a0a05ba26bc3290cee0cac12d8fad23ea06ec26b80da8c9f0bcc95645d38d42174a325c05b095247fc84384ea8c871f5429f82aa8c63129457345d982a21762315c159029a35c230bc16518e90ece35683b28be31ad49d5452999e614a22ecc14b19e117460a585d08687285c38e83428933445c12a829307ee2f12090c499057a048226bd201156a00dc482947280d701ac26b84548bab19a433684ec8ba71a7453845d185e61dda2dcc0f9035216e22e7c3cb077e3b422dec2f3091516e619f84ea8b5f03e419f452993e229bc0a68cec8a2b14542948edf07923af21ced2d9073a0f2c75c45aba0fa0aa22caca1f0b42164a2baca870435155e2ab8ddb078e374a2abc3cb078a375228ac3cb0aad0c6e57e8be30ae90a0e18d85150505162635687468af710ac6814335866a2882151c2a313050cfe220827c85470ce419f82a2851f036c12e828e8aeb37240a881551a19155e1e283cd1d8514a61e383cf1d7d05068c9890f028205fa289c56f0be114261e583c51d1913e623f8a21232628546b594c31efe4f4a228c0f91ea9032622880c9066a1b4c157881f1df63c6487644f7a41a0a4a264d24d171d131e038806f061912762188716866b0cd419f849c898305dc4d689a5002e26aa24ec9a708d22692242ca131421116611f81f8885f08dc7bf44118a722f921f7ca09140e280c2d98e2687cf016c25484ec874b48048c94343942e28ba13ec3d3090d09d625981be83db03f46f841879a6236a40c38c8082eb05d46d541bf82c641ea095d1d3047e18640954175816a34e2096c3d325e5045e29a8ea0812711b41d2401588d214fc3e687cb1df6005203bc1750126415403b8117037e01dc08b812d0a6e11fc773825107ce07b464b8e970322062c6f081a11b6909461288f89225643ba128c1a126a636f20f6c53700ee11fc0498117025a3b9436283311dce307436f86b107ce325c0f68db5030614fc3e68b4b151d07b60d081111eb61d841b593d30c7a2f3a0dfc12d0a6e14d429b91e0825b11a42368aa4822f024c08b81bf0df2189436f9055025a0fb47fc81770e96216412841bf812605d429b80770a6a415423f8d8c822f01dc5168093022e415436f807715122a9c4da82af066a1ec208bc077145a01dc0ba85370a6a024c56781bf022e2a220dfc53720c60d2456492011e1607fc4da81ed08fe31b47074175812605d43c982aa8127024c51980931482024c0df8ff90f8a205c24291ba837f01dc516809387de2b7403b83ef157e09f41f683430d16189430290e508d21e8c8e787bf102a389c0f18661038206fc3d487c9045e1f5c21a82750126030c38988db22d90fbe1f78077082210bc22c447d8a6e147c23f932e88b309f422c8ff90f861ea423e8ff90f8e3ff43e187c90f520fb4312846908662a7c1c98335274a2b4c2d885d52849116613e8ff90f861ea422c847d87da18942348433072a2bd222cc6a90c6a1f243d483ed0c4a11a43f68433086a2ae41c980c1274a16bc2d894250c9e180c14f8aef0eba33ea217c9f7082301dc566807721ca20344468605091a) (ReplayFast.packedGroup 6 0x6ee7378cd51b02321c69c80df011a0bcc3f3872b0e521b0438a88452512381c9438e3282a304e408980c906be073400181511d9a0c820a8c0c90226000c09c81bb034647d41af81cb00ee4eb40a8817511ba0a0c15190550d22476c4808c05180643bc987833482a303240898003027206ec0d1835f26de414482a802d050620447378cd51b56408c7038d3904ea042c1148151025210e420e871f1d2e200c74741bba3ea0d7c0e68077037646a40ba88dd09ae06fe03b81cb06be4eb414182a320aa1a4479e91c31202301425282468273044c064835f039a072c03b8003275a016ca2781331e6606ec018828b037e41548e184a90272094406c82be86673a5c64b818b1b690afe75083351dcd09463be82a31d6906fe02d807709860a0c7378d810fa238ca064c0770006044c06481bf1196162a0dfcb35299606da064c05b037206d472785b912de0aaa001c0770a5e1494001905508fe0f9c03b852f0a4a000c82a847f022606fc9b7869109220d241af86b1275a016c330825102e206b47ad80330222464c61d8085010601bc5e78037057e20441388cab04ae136c3428c5f0d36085c405829d1f66178c30f839109f203247088ee119c236447608ee91d9e08ac98c425180ee000c330805b0a5e149482a847f022606fc9b7835f098606c474d8797117212c412882ab064b25fc0c1898c84a3372c6b18d9f1ba2155c6f08dd718e6370c086804101d6088c2de41e9830a34120dfc113000641549b791db0bd601dc297852508fe0d9c0d0832b037e05d419a8250837f044c00190550d22476c2f5836703420cac0e585e500ee14bc292847f23863cf435893ad0cc212c40df91ff07de138401385c307ca240474f877d05463ab2001c0030342044c1af81cd00ee14bc29293ad066607a47d68ecd055205d48b887eb086e43bc234846a83d30ccc03b80030342044c1af81bd0a5e14949d681e9064a05d20f4c0770a4a044c001835f03420ccc9d682750a3e06940d3852f098610e420e828320a239bc66a8d811b563a2c74b860b1d1e00b42ec80e5021a0bcc26083c51022121424581e91c0d0cce03b8491000606940d381a102260d7c0e681cb0a5e14942618f33026600c408383330686411426f84e71eaa45c479883bb03f2317c4ef8217050639bc66a8d811d16321c35d80df0b790d0e03b83330006072c09981070062044c1af81a11e6606940d384c30506204474e8e6f19aa36047458c871d2e381c25880df02960bcc01d8229091612a428443338006072c099802b20a2044a192c3330e1200541a1400380ee14bc29281131b3a1ad41b3800309a2140c28284df064a393c4658323275e392c28f432580ee14bc81293e30e3a24043b940039b3a01dc292811308a205ec192800305550c962978525020a137c7aa89bf02661f1a001c0770a5e11f41fd8d9d08a206b40d58113092211641b384c31736000c32a8a231f5236f40098f370c1a11a4237832504861c042e188ef18bd0c9661d80090c1e08c470a8729064a358c3f38d10864b23346414013871e1a5425e40039736286499781ad18760fec0048325064606ac35a849109863d6c25984b1010a01bc0a28bcf2006136c215829d0d5a004c4058f2313be1454276857508d2212c29c8eef1b26339470e80030b7915d67088ec10cda3ba2276ce0b0f6208ac75b4451822601dc24884590d6a14bc29284c327c62cd474d8ac506ea016c25984b10a3e20444008797036222e404f8fe70cee13bc83d8451010a4c8c28a87a3055626345cd897f113a060c2e88d6288b3232c07e936f23523d8c1d1433f896204440528424827313ac19f81ba82270dac0e8807706ca003c1b58139039a044c03b83650d9a1b1422c8c77039613b40ce832089db415424887db0d2213ac1238e011fb20c840cf8d8e88b304e482a836b03a2044c202c0770a5e11fc1f3ce9f04a1091e24884eb112a1f6a09cc3e706d6074403b8365001e01dc1b581d1048e1014248817d2566147c0cf8009033a04e408981cd0396130c2ea84eb09da12f4356838f081e380431885c3043a10b46ee8fbf0fae3f240a3803d0e523c0438a8e15254e16da123c24707cf04e47784247880a01dc1b581d10272147c248836502260734123832087473edc33791ec84eb353c6dc81891d3904e61b581a1080a01dc1b281a5034e14bc08981d104ea445c3ae8499052619bc33b8f7d22e22cb431c84910a3e04e42bd9459281504e6248813884eb0dac0d0811304ea187413a836b0342101456281a5022644ac40081ff165909d61b581d100ee4eb40d081a5022610140908ac506ca0cc40d3852f0a3e20040ff82750e86061c116875b00ae158c4f48575128509d6089807706d6074428f81a1080a12441b281cd048f3edc3378139801e47b2089c27500ee0dac09c8691039604cc0898f13039a513c02d81d106ca06ec12380d91de21f64358869107de016c254864b09d60a3e1eb8fc4848f513c02d81bb0d621a441f78133005600c43fb83a317160a3c84581ff0b86091a147c6b100b61b141f384a90ce60a3c275427580ee0dac09c86b10d220fbc0e5813302264154a2781070062016c0e884c30a5e069c3ec82750526017465594bf0d8e136c25884588b7b052c2de44599532377467f84591d3e39f43278ee888b333647538cc91d59))) (q (q (ReplayFast.packedGroup 6 0x5941ad80c3166a0b5c250868500ee027e272920a80ef17ac0d8809f0a3e33d403b41518382054208ec231044608a46f640c3853e17cc2fd85eb0006147c97b811d232605fc12e82eb004e076c1c780c3103a149c27a85b108be0aac29d86510f9d059600184af02c909762f985fb0bd6322a0b2c003069a0d1c2658b350be617ec2f580030d32147c97b81ad274e04748c984d904ba0a4c27685350d5a05947a482ea89db0dac185920d0b4a2e4c239847711f113863688de289b317cc2fd85eb0d324bdc0d68f7723261aa412e84f706d5135e272910c8997132c74d44d19eda5362265c003275e17cc2fd85eb068e322a263c03b0d1d130685c807d00da02042f985eb0bf64a2c2fe80030d32142c8db85bb205a3db219acf89066a1fe46888557158e378a257c2dd06d50fbe0aa83ee894f1d3c7ac448b85364cba242cc8d1d5e37447398e0b1d6e3a94073815707ce0e0a23ec1050886220c23f41ef83de3a02237cb53163a06345d1411d8cfa04749e941ef9c2636546f38eb3029207ba235ca5f1971116674c8d4d031236da202cb1b1742060c5c243a987520bcc1788c571aaa060c6ad43a987520bd463d8dc10306368a1f7c14b02b235821d4cd5f18b2060c6ab43a382020aa21bac1031ea90cd64c68db683d338dc6998d84837732440dd81e91a210c8e042808706190a8e1bd800505460a6a18bc41708fd0b862cf85c2854713448b04297879a0f2c70442958aae37846bc8c731ac6052c41e4227801e00020bac335052d044e3348316818723ec009407789624ea2035c44301fd000e03b8003022601ac1ae822701862ad483f831e8187000c089828300d60d7474e406b80d601de001811302d20c3411e8237048a089c04384c706ba3cf41b081d1018601dc26190550d22476c2f5829525e605d455a8f13065641fc33b8dc5033a2dec35b852d07520dcc4e08fa11a2626148fc88a082eb044c0e8800302d20c3404392f3046e0d8414a823d048a089c1ae8077275a1adc4c183f480d7000c0898169061a021c26381d106ba01dc0ba8ab52402147c0359043114e00de5a1817d006d01ae03b811303a2000c0b4830d02ea030c28f822706ba48044008ab5098e0d84170819d16f605f403585890c620a8a170cb43070a1ef2151c003047a0914089836106ba030c35b851b1d1e270470385771d4505d6001811302d20c3411e8237048a089c043836106ba01dc9d680c305061adc7458983276e4fe4149864b033e05d2113c22701863bc2113c113044e41548954227822607440018169061a09141b080c30a3e105c7e241218952162a089c0030186044c09087610b1504860898b3501861362089d1a9000634640db80c3844e030c09080770342000c3b084c70922044c26892bf04820da425390028227030c001822703421d849d782270186000c03b876103560484151811306b6124426393f70a4a0b843348c851eaa01dc00180c30ec2048411381ab0546044c1ad84910a4a147c00981a1086e3c72170c5250a3e06841918491162a1ad480384db097a1ab43e3840f210a3c72151c49120c61a4482a87db1e26225433b84ee844f030c68c800283d708940f54165a3260a4c1f7920c8243044c1a7800300ee030c3b0852520aa1012089c0030186068468c87610271030e06180770006044c11384c702420d24439412189a6132c268837502ca0484292852f0a62221c151835d16690a8e49a851f04e905962578cce822701dc0018113034a0d740b2822723420ca42638c790cde19dc34190db09dd089e0b28003022601dc1ae8361034e05a40618531061a08dc1498175054623720b2c11300060d740b480c31e66000c83f8031139601dc292835d06c2069c0b4852f0a620c3411b829302ca41542e486b71d3e260c756416585063a2c35b89828227030c59a80770a5e000c02d907f0056044c44993f72551044e03b800302ca044c113835b018614bc29287d90c2e2f02113c30d04820da2089c0c3069e1e82061c0c30006044c1ae81539e1644aa061c0770a4a14bc29880c3110e044c07d800306ba3b3422c828304ea03ec1ae92b3004a44ac0b491a9083e140c17088f9048a23cc98b864117f22fec94540c3822644ac82a800302264acc01689cb01f60d7476683612256022c22c828304ea0fec8d494d3083a33547458d391ca23a647038e971d1e09ec07280c302a60f2c11393050e25044e001811320aa4fdc05f411388b246a403b800302264fdc05f81b1204a13741d1411388b20d3c08944598006059441f830c88a3047c9c544419b7e37ac11383828873038c6254437848a216c2e643ef8d5a144a1f3c229046238621d9c6fd1bad0e4601e80411a810d0e17c8e2c866b0cd47698d9e866b06140c88c68857f372c6d48183190109461289303016f02dc6e5428b91ce3c9c6214251a06a372a123d2fb027106fe3538d771afe0bd4717414180664d7ca4e81b909d6050422083d3076506ee62481891b3d04e606484ba82270a0c64840c997be31cc0c98d108007000c089807701920744280855b0a2e04e49b7858a82a328ec63941398192074400180770a02156c28b81130abe016c27583d328f211040dc40c9822603241af80770006130c09c8151033a067c98187c1037606fc0bd851a837f0d7c03b93ad050606fc1518a4923b5) (ReplayFast.packedGroup 6 0x35240cb8ac70335017e0d28003058202cc490851f0a6a00240e681cb030e23743a181c121de2c045ce83cb03b6311c791805f0b860bcc5c985a11a2d076e29a914f21062db49d441c186ea103c221900f030339a447441518a6a0fc400482ab034a06f400182c109ea45d494d8c531c3616ec252853d07762f2c5b68b9327520e443e680a925661cd40cb819b005a042c5728129042a1c7c6608d4518dd047603581a506ba0d7c07fc003016f0b0457f40b39b6e364c7578e7f11fa397a055c1a100d502968ac8db281374cdc8bb845a80f336bc6e88183191901de8938db280d701e404d806b00060b8c61784b109520b7403b81af0dc6534c6148ba317d62ee46038c1f00120564710822924ca14e48084077836246a4371406b814a026c001807905c60b5c16e80770d320b041b5806b094212a434293e301661b74155809f234604bc25881b1117207942b185ff082a2e6c44e83ef075202aa059c0030d32128434284a9016646a420e81b102b6139418c40b3a7c60dac00182c1057e027c0d883ef117207941d4889d06021dac39180b30a6a130c09e86eb1ac502ce818844f025e250a035c079013601ac9d680b31d3501ae052809b000601e416b8e9b235206c405b84d7055614d4035932e818f102420a85ff0886168a05bc0030d3212b42688f6d19de3dd429a40b3a3523f5a052c09b00060d34052936f0a8102ae18087970d820c9414a40a5800612bc03c409b800601e417182d705ba01dc1a381ad013602941fd811102fe009429882ab232600cc0d58003030214cc359869905820dac37c83b9163e02ac25084a90d0a04c42588f230dba277c2e193d3082a30ec5cd83e50a2a0fbc480876d023a49ec061848481571be42e3932f020a11f48b8821722bd029603c8003068e026c2989193006606ac03b81810a6606b417182dd069a0b0428f82ab0df211fc1dc8c3b265e2c7c256816718a6142c4ef8e1b042e0eec05b865b1d65026e03c8003068e06b417182d705ba01dc1a683310156000c16088cb06d6026c2f38c2f095212c419f888113be002458e8beb185230e451d868e81370dac46583fb0356044400186990136128425480a50d0a04c4258919302fe277c012800902a230ec19f842b01fe130c26d8c5f016612141f2890113ae1db45cd83ef018d03fe61d800913be000c16082ab0a6a2e6c43283ef0d5e16942ce811d090a145407f415186d60a7c1fd845f082a04147aa88810bfe121430f84430a6a45c462f8f7f02a2057e68b82f3068505460f18a7914e62dfc526409b86d6232c08880031d6605fc012809b084612b499789d7054a0a9c2518aca8137044400186990582134423e93d30c324c940048de71d2a026a055c1ab00f2000c0d682e305ba0d3416093530a3e3acc64e8e811b2a379c6738e1303de02ac0a482f324e61dac39192e7060a10b42618534816f3a041f3927b029605546b140b38486164ca5f915e813732747408eeb098e3bca03cc07700060d1c1a680b3235205443598531030206c405b815f06b64144016809b1ef6468c31e8bcf02ca01e205bc51f017e4c7c05b41818a621acc001869926a641349b184510dba468c05b4151816646a4001869905820544a69815f06b64c0c9b790510362107c20e81db0556002412881811f120e440e087f91bc632d407283350d1e088c6f5859b1b8507066298ce3080e258c29a415f816605448d48003069a1a6410081810a3e10740ed836b235206c40af814300563d3414d81c0840302cc0018347069a025c28f904d02fe1074807800f0535076e812903282a302cc8d480030d323dec61781ab209a4d8c46580dd059e02dc26184db1eda3b9476b8ce71a9e36542e7849c816f122c15540b380060d1c1a693af016e054416d835b06120c2c59a86f90a3e3c8c2988533035a06ac0199193093e0ee410b85c3163e313c1008279016619146de40b387f6103ca6b85290766110443f80b282a3000c1a693af016e01dc1a3836b166a1be429882ab0a6606b40d5919302a218f41528a0e82a31be401983b9163e288c00191930a3e0b043b68bcf169a137c285880b18762e6c40e9229188e04747d485ef052e03fe93d80c385e6345a05bc07700060d1c59a81ad232602dc1ad80c3053210bc14940b780060d3459a81ab275e147c1a3869906d602dc32a849101fe0a94153839d16b20e2c25e40ff80060d1c061c8e91f5102de00193af069a2cd428f81ab06d6288c05b83fb068e464c019846f035a00247d4807705820aac29a83f1018618fc14e85ff082a106c30c88651b7a30ec62683b324523bdc1e2820107ce49ec1c182f31ac9030e51180b708de00247d4869905822f3c5a6850b0eda054403c868305aa12f40098c47113a35bc20d840f1ad24c8c1788cb324f501e61758c3d24520f74154407780060d1c34c85fb00ee46a403c82d70186128412e8685013e06c2061c00300f20b5c16e8077217201f42f985fb0bd64e6407f91a90bfa108425a88cb0362043c272814280f301dc85c85f30bf617ac9cc91a900060d3434c8079083a030c0d884c12066070603e86990631059634c8c708187000c1a386992716456c8078f6d053501e67bd85eb0be617ec03b80ff0bfa4e6421090b900060d1c1a6869911960b3c151932f219a01e203bc5fb00060d1c1a686990996)) (q (ReplayFast.packedGroup 6 0x7fa033c087191100463098652800f0b043474005985a19cc33f86810ada15cc002807300e2001c0358551095245d47f481fb1082002c1768002800f0014003801100cd01ae00294dd00d6016402b80550ade309c5b794b311b23042033c05900aa19cc33f8fe923d620a446f4011816600140128011248a019a059c8410009019e003800500de01b403880730bee1a04005811d064e2d62008c007000a01ac916800b002212a40338368802301ac02c80550ada15bca6e921111ae239459f40078a320014035805900ae0154339867f0ade001c7f480110a9e20a449540118bda001402985f500b2001c22e867f0ce63fa429b86e7166e538c0688834800f1514002806b29de016402b94270021001661980c3000a530c0c085ed0bee1a041938b4529da02ca002c0ff01860604340800329760544911800703020014a6981ec800f001491681810bca19ac78a81510302070400341518186060403380ff800a48b2033c6810ada15cc0f78002800b030c00294a70f6e019ca76819680cf030c2f2866b01fe3c545f683d70f6e529c0cd80050bee1a04908806703820cb44788bf317e22ddc0a8811d03c505469b791a907f6114c59740ff818600141af94a70f6e484415540c3a95e06040a880c306ca488c07f41c1800a1e540f940ffa9a603fa0a8c1810ada15bc2e181c10d0215b42b9815103fd070634082ed000646045e98bf7176a44cc1318916830352bc002800b245900160028545186500160f2800482a3076c17440b391d22ffa002c95f016600140619427295e07b2059c00500ce1e54a57922d000f2e845fc81851709001629b855f0166019c061835b0302001ca608c3b0356509ca61815103360014020856d0ade170c80a8e63184d001e05980c306b6530ca138181080a001460e8b1b0382001a059c5170ada15bc9b780b2832f15bc2b881a5034e065c95d8be10a6907ce50c851e802300141bd856d0ade52c400841efa4520bb20f6c0050ada2fe461b8b1b169e2eda07fc00506f615b407f41e58a8630ca0f1c00506f617d42f2842512ae23c458641db800a0dec2f28573047a44020e0cbb7043e2f220c0c18116be2e620cdc005078a0f1c60941978ce619fc5cb4187898a33220c0c15902ae2e320a8c04f009a2d6a08ed24d09922c140c58b72818f14dc29280b880c701cc036848880bf03f40f680be8017002c0d2800b00be00142f685f70ada15bc2b9800300c6170c06382dd05c604740d3835f053244ac6c1821b07f648ec5b793d117d217e45db411d80be002c00180c705c615b42b785c3000a0dec1af80ffa962521c4e040c780be15b42b785c300161a0400182c106ba0baca138f6717762dbc5f48b5118fa2ffa035c07300e227fa005c05f000a01041bd86730bda15b42b7833100060b041a685c300d60d6ca1386e128fa2e849e88be9176e52c439e8dfb07920f9c0aa800b0c0a1afc0f9880d0e8a3be43dd8f830b7d01ae035805f018630b4a6981ab080901ae02f856d0ade170c001800500820b04031806b06b6509ca61901516de2e849e88be917fe01340a483c918c501ae02f806b018715b42b780b38b8653ba035c05f0ada15bc2b9806b22e220dc0fd82170ada15bc2e1800506f652c4a598aec80d7017c21e8445085a018c002804116de2e849e88bd518222cdc6168149045e45b4a698713254e2c6a02fc003058201ac02f835f06ba06845c38c0117ae2fac47e81a516e1017e03581a700be14c4001806b06ba017c1af8347069a06f41988699058206840d2852f0396073457f800f0166030c09182d705c612c409782fd09b647bc88680a9018e0a4c3a540c78d36000c1608aff0a3e3c8c063857b1cd2117c30f82ab0a7e1f3c3e687cb0f923f3c77c86d31e8a46ec5798646818f147c00182c10c820aac08e9433018d030e248851f0d3240cc8f680130716103c0c38743160208b42e1914f17121d6c14980570d321ab41fb821104ae241462f868505722a1a02fc06b034e01ac02f86f906ba0d7c0018347069a06f419882c1034206941558533044e030c16b82e301fe18f46918087076e2bfc258812f1cd103fe00182c101fe1be434c800901662bfc250851f09621a1479186dd0b86360c08e8c6f1a922d246ee8cff1532053408692d90e5204dc4738342823b170c1fd80092866201c8d18ddf13be37ec30287bf1a921a3c6d48cd11cea42a46648e7681ff1be422f91711a4614fc3e68fcf237609ba061c2ab0df20b0406180ff023a086c0fa8218823b11ac6378cdb1a26379207fc7af1a460a4c33b8e6c81871be416091711a462c0c57f94d3030e23743bb80c313b102ae17c904880bf01ac0d38535066201ac001834d06be017c171835d01560b5c07f869909421a140d2851f07f6048c0e681bd025e12c4791811d0152534c20f90b91632066c7b0844d0e6e170c40c8ddf237637ea08ecf23000601ac1af834d0d360aac1a381bd023a05440c0857b11d106061ba84430301047619889a91382065c3e6881f0a7e117c9d4857b0c0204743448568832f0cc45a54151991a382c1328e54823b26a44c49121139103fe0d280fe80bf01ac0e681cb05560694055835d06be000c1a3834d037a0cc434c82c1023a002429a851f02a202cc02f80a929a610745588b1923da113434186d505d64544637846b0e8e) (ReplayFast.packedGroup 6 0x8f410e81f11a5202bc1d981c283e337e401f804f095a395c1e48e150df61ca43a0833f03e2369c94686b6808b039c711804f1cce023413f92890e261d248d6820905f2163c3f48d75008a397c0ab9408820f10146ba823d1bf201fc043808311f2388c1ae8f4b0612394417c800312620b2469487611b4e3ccc4814007800e107c63f4007820e10146ba814b043a020c0438103000e399c11f8b891bf2388c17a82391b4e043409b872b0d82211469484b11cc108e617f84051aea067c6658e550472081c160944e800f00ec17f821d080a35d42158da7033e332c80e80df000e34a466d841b22ad001e2028d75009a12b4a2780071cbd041e10e84051aea395c1808e670792041c00182c1084a369c1818e54884b00ec2028d7502960bfc026819f1996407406f927a820f0f2401d84051aea052c17f821d009a10ac6d3819f1996407421280df22ae49ec0838d29058247fa215c4051aea0434212cd750c9e3952210ce5f095234a2180c083010e040c5c48e23080a35d4180810d0212369c694819f289e332c72a82c1040d0c062028d750106021c0818b891c460bd411f8df903ae00ec0a5821d009a04dc39587250e9a1b0445b8845060209c469482c1289e04cc6d3802b011e3954374827f06e2332c3438e58883f534c730441b8582000a202c1a51cc90fbe1f08b8887cf398420d83e71aea015427a83ef00bd0f9e73083e71cba151473243e7880a397c1e5841f19960f9c730853700be016472c84c5234e4022202c4051cc1107e1f38e6100a6101402f441b9cbe10162a18e64823f047c9c543ef8a8e39921f3ce650a8e39821eed12319950ede21e90a087671cec38d915487530f24733439da35231fa1cdc3cb077e0f1472f8e591cae113c26790a0872346a4665438b82124594163944c87132174656438384460894743437b84960a84695436382ee23fc36c865d0cca1f1499885df0bae3cd21aac3530d421dd21a1c313164d0cfe08682f9026d02c6046804b01ce00ec0588ff0866f09ec05941c585f20714944433587c650d4044432599860bd4657428385060cda18ec05f0ab50b6611a82d88633015481e430595d6000a17ec05f0ab1066e0e8800103350bee19e8f43049a23ac18e87c52931081637c8977128e248c352856705fa0934182892d0c5a081482a89590c2a0bec1f585e085f71bdc3b48ffd05f50c1616d82fd0c2a09341f590650ace25ac310908e85fb1b7c4a842dba0aa2562103c2f30296495413f876b0e461c1410388c083cb1a0c25082e8838307040f242d9a2a21e02166c2cd0a020ade29b82b6859b140400085190d221b1c30086cb20aa41842808a9512fa0d3410f896b124625644b88951126e188c2b2848d07d60934157868d0ccd091e1f6843a843f52244be41ef940616cc50341ed8a86017a0edc1db125e252c4a941db96c624ec1aa8928839f189c166419ba75a14ac2af943127b650a45d8818125f237fc0da405f8a32017a0ccc2470375017e0cd805f286215149d69465039e03e497c93b3005606640a141cf8a8a2ec40ccc5172851060604e92f8827f1a8c27940758c7e01d202fc05f12f6145c02f819b0a8a06040cc897d03de3ed44b3847908f642dc4a881db280e036431f81cf279600ac5ee813f1a363e4a0edc959032e25dc49683eb09e1066602f81ec8303017c0cd854503da06044be81ef1f6a259c23c847b033224dc345821e83332cc43ef93cb027e346a0a0c34706d1017e28b81db0282017c55c8623153e06644e2405f83b6050455e8aa305b22b44312805e85b314dc06890b715f2188402fc19913910016002805e82cb00140b2412b800a04aa16bc0050be10b560028318859f00143bc42b9800a0b62151c005274d028600280a0852f00149e94295800a4bda148c0051f490a26002829084f3001444b4265800a4a2a12ec0050511047e002811e84a70014886401f800a007a128c00522cd04560028114844f001426d421b800a17fa0f1c0050d09076e0cd81810005050628b819b0a6e000c06881410302076c10d8605103e341c0f141db800606045508abb159e18941284181856a0d1c87383691c0a05ce45582a88283151424891df0006089c12985d3028205cc302940702ee23a44f08a7f153a0fac2b38f05135105be09f8131061605ba0b9c5450922477c001822704a6174c0a0940711d2291c53f8173153905060018491044e15148ef81410302207c7e781da828311e44748141039e18fc09f890117b9094e24891df15422aec57b862104a306644e34227800a11ec23c8897044e0c241858b56844f0d1c0f9836d237a04c4361421f928e2d8c407421b8c0a3ed40f186e514b107fe1b8839a8337145c0cd81ff0abe14940f6c97d291207b440f8fee84231a844a341ed9df607b20ffc19b03fd06660bb819884030e240fd41ff8abe07d629b852501a107ce1a3889a83df184c308891c83db25647f2896a806f480401b41e5953e0ce44e241e395423ed454441dba37607061a2833d135105ce34e8a2b1e1e195c0b9881e833714ac2af419792a20d4c4a340bd817e4dbc03f80bc83033f743788a70819b42144058362817b448c05e80bf052600b4066415183064522054c0a91475019e0428066823b03b43b840ff8c72094a058c04b0161030e25581b681670384652406b92ea)))) (q (q (q (ReplayFast.packedGroup 6 0x1c02b800d009e00d40ea80ff03b22e046fc83b9007e39642628e5f008a1e3a027c057000e1e3c0068271003610146ba8e650342369c0d38ccb009a001c1dd804f1cbe131472c83d307ae0f4472e8e671cae35240208c430e264c2c9898e4d045610bc6fc8f170531013e73281a7000e06846d38ccb07be0f6c1ea8e5d1cae39641b892c30731011604883df07b6397472b92d506e241e2006c00d1cbe05ac02b8e65034e332c0d08da7000e08642c781cd0f1e2c2c1ef83db1cb2397472b83710731003673281a11b4e069c6658091080a35d40868e55000e0114394873111ce3934109802d039a0d747288f4d001a0d0a022c01b098610146ba84c51cb201147338e65034e001c04183d31cba3524027408380ae1e3a022c3d70ce21684159401b9cca06846d381a7199602442028d75021a39540228e5f04c21ca438a801b1cba352496a92891886031472c8e2304e210b46628e650342369c2028d75021a011472f82610e521c540d38ccb003639746a48e5501224a247118c4304e2399c027d27722a237e200dc4051aea39940d08da7021a011472f82610e521e240d38ccb01220134003804f07760f841ec83d31cae3964020837103fe006c2c787e903aa085a027ce65020610146ba81a11b4e04340228e5f029a39540d38ccb000e072c3c78d731c460a4c13f82f9105605dc1ac4045880a35d473281a11caa069c665800702d6013c04181030089020e73281a1034e013c003808300b21e3a041ce65034e39746a484051aea06846658e590852075c1df8717095a34a2027c3df07b60f5421440459ae60224711829304fe536a006c18b18fd001e02282ff06d6001c1e48da6800f001c6e384051aea0434022821d1aea052c17f8e55203a4aac4734007809e001c00684171cc100360418ccb01c2013c00383e7055639741fd821d0a72398472f841d1cae0f14254800d1a51020e8d4804f800e0fec0b8804518fe013c6e38c8f02aa1c1c416404f829e31fc003804f008a087466580af1b8e10146ba814b021a020c43d872907b9020e2028d750296037c041807f010e02c472e83cd078a0f2c7338e571cbe2e2471182f5258e10b485084cf1cc902c60588e57081e3982058c301075102be665800918fe001c1fd804f008a087403f83e702aa0544913811b085a119413e8e5c800f013c022807f010e0f9c0578ccb000e02c4240843d1cc902c66e3815502e2087403f8e5d020e02fc6e38c7f191e02c2003c0af199600242028d75021a001c8958c7e800f011417780071cb90bbe06f803b008a10146ba814b043a041c376872307b9041e1e28106815f013c022821d07ce448c4548c7f1cba00ec65880af1b8e10146ba8e55009a052c08688e70e524b6470a81079cae0f2c73084a51cbd02be02783e7115239748918c7f043a39940d78d7507364b4a027ce59009e02bc6d381071b8e01142028d75021a0bbc3948715060631fc730884d29a6332c96a8e5c860739840578da70076011472c81071b8e10146ba810d05de1ca40a5804f00fe021c1f383031962037c2408ccb088a3992181c051043a38541e0830285df10141ee8d74820f02bc72c8051008a08740aa810718fe40dc01d80e7077a0bbc72e43bd810e01fc10e80451cb2013c0578da7020e31fc81b8e61077a332c1f392ed1cc90ef6073803b02aa107c1de8e5c883f0efc05843bd80a20f9c240842d227a1c4c37f857906070ef472f84a51cad041e027807f017d02be7308107009e396403f914b015e0f246e340af98fe35d402282ff01ce407418184c51cbe12a469480af22ad0c0e0228d7502960bfc10e8e55203a2334685872b00061b049674107880a011417f8f411b8d013e7308e5900a2011410e810718fe00ec1818dc7080a35d40a5804f1cba32c41df8e1507921ca46d3810d07bb239c72a404f808a0c0c6e384051aea052c0838c7f07f639642078e57009e037c0a78cca879306847324303820e31fc1fd8e59008a08740aa80e706063974207887f1cad0c0e72c8051077e046c8cc8da70e1e0c0c953837f8412332a181c2091849041e1fd8e59008a105c20e8e5d1cae0c0c0838dc68607396402284051aea052c027814f1a91075e612814f834e3992083c15501de013e10e887e808b020c03f80871c9a23e411e82451c4637e473381d7020e371c02283030792397420f8e59009e0fec730841d1cae3e841b8837f0f1a1e143a68791233a415c138842d24723092027ce5d048a0c0c11e8df900fe021c04188f91c46398410e807f2296369c0278157029e1082027c0ef007e013c376870f25aa0f7220fc04500fe02fc726823d048a01147308e67083e1074a49441f9c9a09140228303047a37e401f807f010e020c47c8e23009e041c6e383c91cba03bc10e841f0df61d0493782c100063fca20fc14902ae053c6ba8e5f253e34a21e4c045010e0f9c4458e608607399c1f383cd079239745b58e56808b011472641f198fe371c0578c8f03224a347284045820e371c63f823d1bf200fc03f8087010623e471181d7048a087472a8045199607c46ba823f835e39920f8c21d00fe021c04188f9048a08f46fc8e2303ae00fc0838dc718fe39540228ccb01ce399c0a481f11cbe49dc394833f0473369c104c1ad1cc907c60a48e5518fe039c1228e6700fe021c04188f91c46) (ReplayFast.packedGroup 6 0x47d45ac83471ede0954154806300b2015c02980072432344c4334063838607fc0368073090e14bc0fc81c300c6186c0ff86910632003c28e86ce838707fc0fc8209041a070c2a78318841b07fc0fc806d00b2015403985490a42218c8368482841307fc2a68555063107fe0fc884100060adc8e38062836301bc036805300aa01c40398b59036107e60fc884103ea07449af41f58a5607d20fcc06d00e6121c0fc93db03fe245431188b100c60fc402c805304123cec8fa817110e90826420852f16c223820ffc84103f208240ff834510a10826420833d03ff07e43028027004a05fc22f93e3037a1efc15541f983f221041a3800283f301b4039848703fe21040fc819883ff210402c8053000642d469b8aea83f301bc0368059004e014c0388133216a439c57582a9260206841b441998332211a0bbc17705f507c62a585511de106fe02a805700a606fc43080431d1609fc71941ef80b2014c90c41d78c463d3a0e7c1491235071e7768fa31db1070e166855a83670164029886a831f0be48c19288831b23dc5248290830b014c021805900aa51ac6c541679d5a10c4753415580a6010c02c80571c7210c471f415190be3b2a0a7c613007224b209ec625283104de1408976826b07bc64d41258d3229b40f1411d8a3e12da087c33d1fa646d2083c6190b0903ce1a281ce81af366c4b540c18e2a310a05fc54703d902c63e1882307fe1432057c003126d027e6da8e97066606148958de0812b099406b404f801641a2025c6691109010e434804b196a31040378027005201c404a8133194e0634417804319aa0b2402740438086334402b8cc300aa32bc1ad8cd9023a001a04acc41009602a465a804319a2015465782c1012a0b746538109031a049204ac055195e012c65a8c4100ae330c66a819110620be466c404b9882010c6688057004e012c653907f05be0b7465d8cd504d20d8400382931a262122025c04319a2015c1ae836119aa001c14981931a2620aa021c04b00ae01541928caf0296010c395813c8087010c02b8055064a330c1118caf029649e2021c02900e20b0402782c10085013e0fc8cba80970154657805919ba33a42628ce5098601bc039850b0a86339a021c06f004e1ed200ec2df250d006e1d98d1e801b1664226917c800f012c66582390096332c00e8e5d001a371c0218c7f01ce006c7cc80071cbe013c6ba814907ce04340c1882d07f622a472c80778ece1c3200ec04300363e640038e5f009e35d40258ccb001a371c00e8da710ee104426184c51cca49a472c401d80960dfa00dc04b1996006c04a873b000e397c0068dc7009e35d40a48e61248a397407781c680371cec0068dc70096332c63f80e700360824647401b801a371c0278d750292070a003c00d1b8e013c6ba81490096332c73281ad00ee1cec0038c7f191e3dc2003c04b199600346e3801d1cba39940278d75035a369c086814900ee1c9409b901d02da395419f8e230e760e6c077804d000e03cc71588f507b6399c72b80410df608ac6fc801b038501de73084a90e36012c665800d1b8e39940d68da7231e34a2021c04b072100760068dc7009e35d40258ccb000e00740b3816d1a52393472a80430e461ce49df839c809f012c11f8cca8097013c6d38077001a371c73084a91a52012c070809f098639940d590011ae9027e03b804f1b4e027c6f98d74813f01dc0068dc71cc212a46948109009603840418fb880ef00341b480770986013c6d38e65035635d40068dc71cbe055c02580e10386342c39c901d0e464a343f38d2880ef013c6d3800d1b8e398403b8e5d25f631fc0468e5f02ae012c35e8e651caa012c060800707ce10b429a8d23125a1be413f82191c4501de0068dc700ee397a025c04f1b4e012c6ba81ab1cc9012e0068dc71cc20f9c0258e5f095234a40c78e5100163992025c04f1b4e00346e38e61009639340f892fb1cba01de1f380ae809700346e3814900060b04730804f1b4e038402583e7013e01dc2548e5f015e397497d8c7f0322394417188ed0ede49942588e56815f14e41554077813e000c1608d2900ee496204fc2ff026a4072032c4c32041013e032804f04e205c4060800d000e2f5c72a81b104fe388c04f810f27be08647c8919a813f00341b5406582e200346e380e11a523e1c03280838e361cec68f40659a5200348c78dc6809f05c40068dc701c222bc3878739009e00346e388af00ca05c406081b30e1e1ce41f380831c9a4ce4728800b001a371c457870f0e7201946ba81492249020e0068dc7115e01946ba81490e1e1ce407081c3001a371c001818505ba3942032c065001a371c457870f0e7205c407080c107ce06dc0418e4d02aa4ce40e1800b1ca1020e04f810f17ae210c9ef84dd03c612cc7304065801a371c457870f0e7205c4070804f9a523e1c68f401b82e200346e380031eca06141718e50801b10146ba8e650342069c6d38ccb1caa04340068e23052609fc17c801b0e261c9c3a488e724b222dc7268d291bf20b7c022c0031259006e2028d751cca069c0d08da71caa006c0068e23008a397c665827f01220f9c62180cb01ba352421693e71cb9011617c8ccb04fe130c0a684c5067e396439587290e9a1c5462180651a92083472e858f2635003600d84c3080a35d473281a11b4e04340d38ccb009a)) (q (ReplayFast.packedGroup 6 0x1d7c16880fd01020f8c1eb90b9209a1fbc22a930d00da0cb4003811b034a344c4f0892d14120cf422c8d391d1e3a4404d8d808237001c0dd812a80e30f8423b802880273c8c0fb804304ca186434a838f23f63ca440e83f1275246a408d844721b201c41eb90b90fde004c22a930d00da0794003800b0257344c496411b871e18649d491a91e4607dc160804304ca1a548fd8f29103a0fc407e808107760f8c1eb90b90fde0c6c0098455261a01b442781e5197a002c496800708d63b540e440fd871e1a54083404384ca12a428e86190d2a0e3c8fd881d1e460fec07e83e108ee105c0218029028a04c40ad816310024a1c09586b516ba0d3c8c9828317ea2e445ed8bbf17de2de45878223078e046a095cf23103a0f8430c8695071e47ec23b80290262058c02183f1025618fc2cb40fd871e3c8c30c869523f64ea41348751103a0b8c16f827301fa03ec16f82e306d909ce8d487ef06c909a603e8131076a3d32132c6190d2a0e3c8fd881d0fba0f842e54201806a080212fc413225508e6386918d098a0df20efc37325e215fc95e85a103be0ddc10d419b8d520632036d35d23ca01b2092d3ad024900664b381ff12f63f2c4be81ff0336259c11c8019125a097c4b5826521121e92132c63d07d21894219839512ee1aa412a425f87f6148c23f82ab0a3e3dca00cc0190a6225aa00cc3e90c4a181c12f897700320e5421987a70dea3ebc3f9856b04e6193212fc6a90c6a09563f68b5483370fec0cd847f04a9066e1fd93ad033507fe1028967047225f41f4862504be07fc4b8425f924615941f4862500ea02c49bc895084ab08e4773425392a2248c0578971049a0abc377865f0eca0a7c81482ca832711fc5a08192847f16cc279423988c6259a104c00508860c5a092c0010a560744092855a840f2ad401b41938aa6017a04ccea11aa2064c64f4075840e02642e9906306923c2c54a82ab0c4601d455986d3070225c203ad0631e8a02643118a950556081c2e983491e16159436988230f3e1f8c3e480751c62133469f87ff282e097c9c740758c060aac31185d32392191c59d8a53156e3a7c14f8c091f1627ac1018074840f0d243488207041208fc1218235047108fe10486b10d22081c24886ad03c60af415d834920c600dc1d6823f190a140c282910900ae084c2d6423f9f5a4fd41954239a86e43c2104c6b10d22081c24886ad03c60af43f0834920c6476c2f183650d5a1244191843720fe43c42d38237075a4afc6a54207a1aa0d2454a8f0b23b617ac2f1869120c63f34103907d0cee1a0c104836506ce0a94153944f041a12f40339174841b22549b590a484131a0c33b8c67086e305c3ed88950b4d081e1a4869120c648048ed85e30412081c33b8f128413418c1a49201152a3c2c8ed85e30bd63f34348944f1e2619dc34191fd112a12f41ea9174840f47f454b85a9086e0f5c991836c83ff100c05841f98a4a070a0fad445027904960e893ad0002017a00ac015024902fe00a80be83df005419a41ed802a07b20e1c015063906fe00a88bc8367005417e405f802a017a01bc015006d06c600a878e831b00541674185802a4faa0b3c015072d055600a8c6482a3005431440c7802a250a05dc0150ea902ae00a88c2813f00541d74089802a2c1a03dc01514d901ce00a86da80e30054962406f802a1e72036c0151225018e00a890880b300544824057802a240202ac0150fc9014e00a8562808700547b54029802a0222013c6b30d56094a00ac01500a60164031802708aa00a41558ee720aa22d200ac015055600a6029802700aa07440dc40158052005446f80150002014c02c8063004e1154468802700c60164029805508d205441c4402980a60164031802708aa00544208029118a2354469857d068a2152014c02700c607ba013c0bb0342210401380030556018c02c80530052471c1a69107013e219445a40298176018c02b805500e600a4868804306c2421444c80071bba02ac1fa4043805214cc868806f00da009c031805700aa01c403980430a3e1c2c44c881d1a2e35ac4648d331c8900a605d805700a6242c01483610526001c6898870805302ec0de8841004e0aac30280c70052234419e84690f7d00a603d80270556018c02b8055111e00a445240c7808601ec013806300b2014c0d9851f07e22e4c22b861f115a02ec420801500ae014c19e91b5037e20341af8ef9000e1bcc68988788087014c420804300060b0402b80551d6639046ca82071d0102ee0d8807b9082000c036807101760aa40a0884100f6000a05dc027002a015c0c68b310a6901ee0d08aea805311a46b540279082009600181f521aa031a00ac01503a20054292935e802b210400a800b001e0c6200ac015004e2104037806d00e201cc155802516b206ea012c025121621040138029115a12a4492402980c60054013884120820cf44564027804a009c01482b510820054031886910a6147c2588527064d00a600a884100de01b40388073295204e2013c00310810096420802900e23cf40fd8025004e01ec001402780de009c86a8132804b0094420806d0d22416405d801502ea01bc036807100e62d6200ac1c30a62018c0298059202606f4029804300c601644688155030a059c17c8891002a227a0e1c84100de01b4001806300a60164809807100e6) (ReplayFast.packedGroup 6 0x335401a84bb012e000c160934b1b6600cc38c81550e1e05b402385bb1d2101fe0248d81004234e46e780ef0212051c01a8021235212ea03bc03d249e3854001871f2591019607580e5190e46a466a40559b56008469c812b04e901061ef8021008206640b581030052000c635830906c9010602084c3004234e40248cfd1b010106010805500c20104750406187be45d202ac3df22ea0662020c0491b02008469c8109028e373c0328034803701246c08021003634e201ac083024d0086010803501ce36aa01ac0491b02043401080351d2e0234020929b004200d474b80491b023a643868ea11d2215341ba404181c200840c280491b02043401080351d2e0244020806101be038c6438e5100aa097c7474055806a3a5c010816300de3a8c39586c10e4a01246c080771c6601fc74883d300aa39bc17a933a80ff164411c4077804200d474b810302c601246c0804d17f6346c11a83d31d220dc411c86e90b1e075410a828d050e094498f4041812201246c0814d0e521c54392810d004200d474b810302c60134621827100ee39440378ea324ee381c11d802907b20f4c7478e9100820dc411c81eb0dd2163c71981d5042901de0248d81029a1c5401080351d2e040c0b1804d250238cc1f78ea3079e08bc932887b1d1e2f646434035811a045c6d5807701ba0084080800701ea335407d8c870076308c74c83cb028a10b404084311d220ec401a807f030e310c94082710377084c7194187804201dc07d8c87011a045c6d580dd0202001c07a8cd50076308c74c83cb028a10b42188e9121423a3c200808107620dbc38987830c9105160248d81021a44f4389872726261c3411782211d2203167518f691c6501de611802100ee0612047c1a71d4101de74c83cb009236040268077029a051464391990e1e03ac08b8dab011e031474e414580ee3a7474c83cb009236040a681171b5601342588e8f008246a466a809101ca1bb438780c5818a3a84234814480ef3a7474c81171b5600840b180491b0208742588e8f00ee3a8c4778e91030e06167508149834e335203bc23100ee39ba0a2c0bf0555045e0738020811b008404680e783423a82046cdab011a3a3c0248d81021a308c74c83c7029a130c130872d0f3213f2010c02101c3308c74c408d89623a7203bc22b044a381c00e8e3280cb03bc0708e9719aa11140a2402189ea00840f181bb0555008675080491b02373c0a48c8701ce3a7425484b11d323a3c1e381e5208202346d58175021a019408b802100ee3a42010c0072636008411782211d4616847194021809200846c0411780ca3a7425481e520823a642588e8f078e373c64380e703c63a840248d81029201340828117098a3a4421e83d309ce0ec40c284811d460dbc73783fb0462335a08bc065011a05d44b54065990e02346d58dcf009236040ba80e702920192046ce9d0952079482084b11d1e3a6464381e31d4201246c08dcf029206b466a808d03ee045c1138e8b066e394408284e703923d547484117809236040a4811683ef01246c0843d25ca07da08bc0491b02045c74583a50df24c6c74881c909ce52fc00384391c65089e6e781e500923a8474e81ad19aa0444254904109623a3c74c84b30942321c073803b03c636040268bfb098607dc1328e91044e305c737800305820ad423f868f006605fc20a8ea325e20a52132ce99009236041c981c918be0f842e1810708fd07de216843d254e118474841e58556078e75081ed1d3906be1db8e8e82b703bc0ad8e9682f7039c0bd8c8682b7039c0708145190e335423a9122828b2fec07680e701c239446438cd5224648e4205841904b901260248ea08257534c05a40518aa23a72024c1a51b9e04ac028815b028a3a648208367035636ac74581af02ae335404883371ca209040828049016609c413f93151c6505160d58dab1b9e051474e8d15095234e20adc1ab1b56056c69c810b1b9e0514095926a82b7014490540fd9cde08a407e8e0680a3014469c84d31d32138c74883c1098604ac0d58dab02164012028c1e509ba13945fd8dcf028a04ac26184d31d32138c74883c102b601440ab81ab035e2f446d58e8b19aa41044a78e9d066e12cc72881e3020a0614169832283cb373c0a2812b0986134c74c84e31d220f045e881bba082534c74e415b97f600fc70382b900b5051607081af19a901460ad8e6f09a63a642718e91078201446e78157098604ac5e88fb1208239440378ff304623a8a095cdcf17f606ec02d81ab035e311434c81750012335474c80e102ae3a74258812b09423a3c02081e5028a13943dc82b903c6385470382d3045239ba0f2d20b037706ac0dd41c99d1e484c0268ea31d1e13140a683c303921e443d984fc8393072472883c300760df41fc858f0b2216d42168e332226499c06f8cd483930f0c01d80e9045e444a0bdc0ef01c23a7474b924719a9051674e84c31d3204ac27d94d3208104ae1e594d31d2d046e029939681fb39bc11182311c66160c75140858b022b8a038c17b006d010e35a86b1069e0a0c5fd402d82da142a009c81d00861a541c780130cf62ef425e40138026021407e40138c321a541c791fb103a01c49d48013100200b42c98f4c80db1eac4964013871e186440e869523f601c49d491a90086099428e8f2307e20fec16081f70026))) (q (q (ReplayFast.packedGroup 6 0x744001836105b201440429107238e054c2f185e90b1a00f419982851d3d0216021835f0106070400d408380860404001835f00ff439c15a817280a306840ce8361009b2ecc75a4043806e0d7c1b0801b008601440ce944f007a514c85a804c80a3010c1af801b006e058c799804d806a2542021c03700860d7c1b08075009a3cf4358801b02c6040414f805b026600f434891db238600c408a82351a36180425484b1042e1a6c17085a507ca117c0eb8838809b0d841af8037008604040b1805100ea3cf4358801b2826441c8e384b10942178c2f485eb225604bc032803d03460a741d1804d0476090c7058c8d1d4a2d3c75b4065846a346c7b388b905ce46f405381e1178a00541d0815080a33cf40ce944f034200f47b382e712823ad2021c6f9006e058c1af8361275a482c01e8235042e37f47a480311a1d00f60af81e8806f01441af8361003600f401b815f033a010c0c48da505e236a2021c361007a00dc0af819d06be006c463804300aa3eb45b180750efd015686981a12235010e1b0835f007a231c01b801b00860814141404386be013414186911e2a41642f58bc323e207fa01bc03d06be006ca298055006e0c9c0428043009b24b45b1806480870d7c00d805528a600dc193808506c200f4463928703a20aac0de828d00860a0c79e86910d9641645e1800500fe01348a68e190416533c650407f83fe4f84049896a806f0d841af803d00a2015446381010396346c1dd9453046a006c33b81e1178a1db42c7806700fe2ad401b832b06de0e840ce81a11db2071c5898d9680ff2f1434186770cde0a0c79e9059041a1f6a02ac35f00360d8400182e511363d9c79e81c0807b00f40d08eb4807b01fc02a805106be006c1b08e73058a074401e8daf02161eb438c870f0e5e01a46c282f70cf2130c0428eb50036069c66c809102f20c540414085846a0d8437c820516060a0a041c203053e14d421680cb04e23e7c16c893880ff0d8403bc1e900d3069475a405580a20d7c00d83611ce60b1408081f32402000c02a81e9033a3b34408934f122d01561b081f306be514c943832b03423b7443e405180a234f41b082f11a610146690805106be0d8403480551a7901a6080815d1a3608d40d2800305b20ba4581867d0cee1a0c0b283a700ce13a202ac35f06c2231c943805480cb0d444a9405586be006c028819d1a0a0c4c1b08d3128a60cac1728d1d058624ca028cd3d19ee0d840ee404d9e7a170a023c66f16110106141800c807b36bc0c48d3c806b11c44bd402187c62e22006c00d003605ec6e7401b801a2fec0478cd501ca037c0718e97190e3944750854d04123a72006c0491b02008469c8109028e01fc00d8e990092360402384c51d22130c01a8e971d420f2c0108d39028e00f40268bfb0e3e38540208e6f0716088c11682311c0e38cc7288ea303b21684338800d010a1124143821a808301246c0804d004234e401e814700363a6401a8e9707961c7c70a8047098a3a44261804120820d84003822f04420312023c01b1d3201246c080211a72042402880470e3101460248d81004234e40a3810900fd011e3918260806b3a840248d81004234e40848147008e373c0cc8034808f010429b804706ea3a42023c047008214dc00d8e99009236040108d390212051c02683c1098a01dc02a810300a23a3c032847f07f6106c04d406580363a640248d81098a0f040108d3902124012023c0470092006c74c8d8100ca3a44262842d19aa008469c80690e2d01fe093841b025101a600d8e9907823a44032c43d1d41011e0238ea080a30f6403440478082006c0238e9100ca0142034c21d01fa05a4014406580363a640248d81098a069c02ac0211a7201246c0819919f9011e02080211a7201246c0804719fa011c227853700363a640248d81004234e40848147098649a474781270e3e1e2c02880f907a64b44240836f07f61922023c01b008e01460d39040808f06b402a4041804201047508047055602fc13a8edd063d011e010884703da0aaa020c04100363a640248d81004234e4084814717f649d409383cb078e0f3c1e087191d2e3a3c7518e910e4604ec0ef8e3305f23a2a020c01b1d3201246c080211a7204240a3804d09863a842628e91024e1c7c020913524ca06bc74b4041809236040108d390212051c09387210f32006c74c806909fd006e0248d81004234e4084801b0a6e01046e7815b24d6006c0208021108e02fc750404180a2006e75080650342010474b8dcf01de01940238021003612ec42391a9094a335474780491b02008469c8147009a000c74583a5058236cc38c871f0e1e1c8c96c818f043a06ea00dc0411d2e373c077801a80cb010474b80211a7236ac0328dcf01de3452032cdab008e010474b80491b02008469c8147009a05ac03f8275016a03ec25280651d1e069c00183c519aa3a2c16081ef012207146d98ea31c661c7c1a58c2080ff36ac0248d81004234e40848147024e455c38c870f0e5e069c66a8e8b0122020c1a88b26808f011c0d080491b02008469c8109028e01fc09387190e1e011c13880411d2e36ac0a4808381ca310a03fc04704e2010474b80211a7201246c0807f1b5601940d3800319aa0b040528c4280ff0684023c27100823a5c0248d81004234e408481471b9e03bc68a8dab00fe) (ReplayFast.packedGroup 6 0x23e01489aa811700a44b940878052147a03bc3e1019901d6014851f0a02017a010c16b004101a687c8002803300644aa40658a6a162a030c6af00290176059801a80b70dc466b4059a1ea05040df8309173e4032028c3ed072a289c8f9403da1ce00a401e404d82da386a024c02900d100fe1c3811a8053415403a804d1246254412689590c2a08144be8049009a08144be8959007e14bc4b580291fc9013603a800300b20aac02d9421220e178c300805100c20ce4026856507d601744e383630c4602c418887fe80bb016c02880590556441c2f1860100c20ce4236805d137212347c781910125018623689a9015a0fac9c7879b0f3e22340588fe515422a3c02ec5311fc1016e53f89af06720144001405995d2000c3c9833120c22ba454a820512b225f431183eb04a501461a6800c809b25c419c89c080930fac31180b118621ffa01fc01905b500a63e281970db1007601f801b005200fc0068031000a072c0e6801d00060c24059804d0092017406281c080930034024805b0f55013601f803115d606fc1038f6f034219d41cf85fd205e13aa024c9e10672261a00ec029007e00340028007098600c40e581cd00da248c47c82630092068402692b32256022c00e8e0b1aca32ec6d0834304f6038c0608730803b3d9c00e86970b822aa2026c2672096316c943801d058219e462a4049800e099c0368d7d1882412c646827b03b224b4028920c805300fc0068005000e00c40e581cd16f6069c0148087175235f45b4892304ce3234634831312a100a60d381cd0166000c0e58029047a00c40028d7d0d6e248a01fc049034e06840e8803f06ba00c4002805903620134003806104e20194034c0130a3d01967598db91d023654673810d01c60a2a030c00500da016e03b821880b3021c02481a70a5e074401f82ab000a072c0e6904300da2e240368233000e00641fa805900ba083c2c3914d1dd211a44b34059925a0a8413d891d0026339a026c03f009214bc1988349275a415400c808e80930d74018803f009a251a01fc03103a2002c6cb8005000e000c0e8800b05820d7474284c31d6a0bcc0a584a6806306740d1800500620a4c0d28069014e24b40018aeb007e4eb4474403f83460014018829300d206740d281cb039a029c49681430056482c7a683208063068c0d281d1000a072c024835d00b21a6401f920b0286019401882eb046645447be8f4903f606c41fb85c1071a17f40308fc4807f012402c819d058206941ae80690346074400280070012016c6748dbb1d0a385c13d80e3188608b401f8713001e3bb434785791dea165476c405b83460694002823322a23d2402881b080b30694024835d015e016c02c8f491fbd016600281a3034a0674034804906ba072c05f805b012a001c00181cd041e0fdc24c8be72172314402c4095815e000c8a88095125902fe83490b321ee02fa04ac09504f6157204acccd19460b1c65b4049834a012404a804900d206740d28005039a032c10982370035032e8a88f2b158a29f204ad0b321ae006a024c049003501461fb85fb00a10166404892680a3017431c80ff0d5a0e9c04a805100b213a2024c1a3000a06940ce81cd0092032c1fb800d217200da065d20d1e562da2024c01b0346067400281cb1f5a0a4c02e8237018a248c00b8048818b441c18640bf9c06050a046c63f011902d60c88de881670c2c1848028814f2dd465f8277198d02862fe825b04b20542036c29300d9025612b80a105120a62048c95d048e2552030c12d08ba11fa01ac0951622000c34c8663006a14dca3780d0806b000c34c84bf092a198c25c8061000a000c160816b006a108c76e827506ba050c57f4035a2564cf430e402780be158200bc951067625ea009c013002e25f2009c0a7061e024460c8035004e439c0cd892d15d605c406b87c30f8a1f8c40b8f8d12d6251c4bb89711036004c4b34091802e25f401a80af0d16145c15589231e3e205440688170f5222343648091016a259c225896a81230fb4234863328c2189428884350a7e02440ab80b2816b00d40578f1f101a2234345848d1fee176c8f38946814f14744bd801712fa254405389230c260cec05a896b164a259a05ad065125a18cc4b340a7802e4f6c4be4017928e248c01a8017125a3f8c411881f0f923f3c7c68971103a16c43ab4017802e00d4350895121ce029624780ae806b14744bd40178a3a25ec28e8017006a027e1a982b10d42299a00bc017061e147449f8919007a053c897857d101a25ac77c809f1f06251200bc51d014a0c3c01e8016814b18bc6058922813700644ad40958d26000a047c93d123a25749fd894c80830d3c0204043913a0e0c716403d807a010a046c29501290216282816e810702fc28f406787e646fa032c67d02c90146040806680370d941b3800580a2000c032835f003600145258339133d01961af90e7056a22ac1d14051800a251a021c93b12920cec48c403d807a0cf44d0403d93360d14526403796ce36ea00fc5030922516c1ec8473023900161af801b010a020c028804306c2001401e81c128a601440218101006e058c001835f06c21ac479e9413220e054c7b384b1094217a48de801f00c901de2488503074e317a01ec03d034a3a141788e42800b006c6008daf03163acc6468005051a01da042c35f0086)) (q (ReplayFast.packedGroup 6 0x26004803b001600ac4be403b8012002c01583310c4600ec028821f068e02bc369881f1f9e438c070403b8a5e00d607086051f6a259a015c009275a4f6c002800b005600b415587af009201c2015d3ad012a0026002800921ee41a494e943d006a2f3c07b94388013001400481b5260606e4778804900060d1c2c581110c750026004800500563bc402493032416162a015c2ab000a06dc015816112de00ec4df402b8012050c905802b023200140db8009009e2d3488b90510085013e5cf8c3d009d010e59a8050807703645e740098556013c7788005068e01d40048049036e46a403c8b35095225bc64f8dbb081210540c18ba304ba23a2004d303000a0024254858b009100261ad800500ea1244155930312de3ad464f840f0076012400182c10d320d1c042900f097a464c31d806f05c6002405488e9054a015c1dd93a3042e010c74283071bd100d69d68bcf176100860f8800f004200d402881f102d60a6c8ba94d71c360f6c02d801308462c5c76e8fb680b700140438fa6806b01b40f8917507aa0064010800307b600d424d8067077605ac70d94d718a60fec0e68031000a02dc003805b07e20184005836480c3022461a90c101aa18dc030405b8a6a35445728ee71d8e3b6444480d301e2016a05bc01b00163bfc6be94588163188c379406d83e245d41ed8021016d00660e8801907be00748ba4019803a05ac629829b16160004058835d017201b400c8ba9156a48040be80c6817302e41ae917507b605ac629829b16160004058800301822ad4062c0a11edd03068ba80030d32003415584f5037a03041c680c501960ce404740c5867a14f43e68fcf1f1a2a6a060ca7f067a037205cc00122ea0f6c629829b004202c41fd8019016f021c01a401982d62c2c0368ba9033e06840448018816309141f181b0813f3bec7e7832f18c102560058050811702e4028c96b00a225f4491895101c20cec2be40518116049415586f927b62544302896512ce25dc234856700a22c9418a8d8881174f6c060812505561be4062809b08d20fb404a813f238a022a04ac6a3047d024e28081f8809f000c02a4039853e005c06f89870c0a248c02789c70072000c1a38aeb056a42d403488ab19a5013e00b89230192005c49180df0c0a261c4d4810f133d00e607a80391351005e0278017054224b200bc0930036025402780170c12001c5a68bcf1472090460a8b9f27ee42d44be892d128e027c124862306ae208c5fe8c8d19b20ff49c991488127013c00b80930662013c00b8609068e25f4496894701c2084405786231a75027ea40897c812b013c00b809392fa251c0708c0f12a1013e0498095009e029a049c01700060d1c47480931d69025600b800d00060d1407a80b1012a2bac1ab8fe3216a05c441185f31f0a027c3e980bf0d5a109c0404093816e000c006834501ea029c57582b5054242d445581a1000e17ac2fe8092816f0094005401781fe0c3c05b82a1024a0aac30481090d52005c19c80e7021e03cc9ed8e34802f0c3c4a38017026d042607f830f016e092c1508125055618249ed8109128e005c4b3835103ea3e5a084c0ff016e04941558609067204240878e3501e5042607f830f016e092c15086090162039c1a885dd1f2d03fe05b812527b60aac9d6808101fe259c0648a8881ff0a84304813d23d21fd205bc0b713c2033649680c9805a063400140b7814e18249ed89f5125a46d432c880c813f18247c2837b0fa602fa040c96b06f2000c04f8537016e4d2c0058fed010102de4fc8081019a4f6c4dc8633157d027e54789b902ee0332040c0cd15be0204547833d013e2982040c003019a02dc40f8fcf010102de56f947b21ce27e2040d131137100b6092802d0555013e1a2800c805b00b44cf804f128e02c41a291bb101a22347fc93db14b101a61b4819f0f5500b6016806900ab0124778402d810200b4005805480e32d345e7850b09be4cba02ac347015e1a2c156804f0d36093c78f8922805b19dc02786a90d5619d483e8327065206ac00d807100aa0da42f585fd005a09040498049265e4c6c39f4093a606032400640818cee02040498329010219dc04983270bfa17ac006801b034202dc1b4824126060384064c85301920aa404184b123ed02de33b907d0127002c070402da05e00b2040c06901c1013e02781250555013e35589b90102024c89888150fc61d4c1a285370d521aac33b866914c22b6405b89f9009e41f205bd3f1204e09ac99f8aab0b62079c96f8ad481271aac4b540818d560332010c0210102058c0e9850a80db00144be819707e900860498c0d09524a6c0d3800500da00847d34093800a02da047c99f011e0d5404940b7895202dc07f85370006006c059804d07be3e9a07fc2ab01a202e42a590d2816f12a499e80ff0062000c00280b68203002c77840ff85ba000a07ec5170a6e03440e880748033486400c404185ba381405940298052010200bc029002d03ee01494ac803f00a400f409b8052026a07ac029038103be014828281a300a406840eb805209b2073c02904dd03960148786810700a404140e380522b02070c02912f5037e01489c481bb00a455c40d780522b32066c02915b9032e0148a9e818b00a44bc40c1805225a205fc02915e902c60148a74814f00a4504409580522bea049c0291391) (q (ReplayFast.packedGroup 6 0x342003c003012600160e88003808a002400180050016068400686d701e90016002801d0011001600a80f5000a048c0048007001e0aac0b8845f037a065439b87d50a7d00160048003000e003c0ce819f25363bc4043840f002a001420a8699097a044c023867b0546004c1ae82eb1efa363a009c007001e004c04c4015800e002494d80031de2021c207900f082a00bc0078015014242d200ac10307a609f421f82d70029004e97d8ef0801f001c00780391de1003e18282ab000e117c0018009037a14fc19080370f9a00347e7800505c646ec9d8808e800f000c1608009001e001401881cd000e35f475a8d971b7600dc47e800d06ba3a12007c00f00260022007c009033e06741558017001e001400e8ee708d20a3c00c4017802e0022007c009033e067400d800f243213ac00cc1c70031006e0048003002b073402e400f80120d74004819f033a00140038fc50b2a143a004c003004e002400580f50019002600480270005002600782ab001200845c14009801e00a4016808707f6103c20b8175166a0b8c01182dd193e138415f8dbb02b2060c6eb8dbf045206dc2d78dd910fe00f40048006801f00a4155802d003e06a4007801512de3ad497d85af01f2060401a8c9f2622071c01d80b308e62aac0568982802b003c00f809d005200b42548033010e4a3c021803b186a0c24185801500364eb4000401b805a006c91c840d1c56140c66f90c0801f007c04e80290d3200b483480d9019e00ac2548c350066464c04384a5251e01ec00a803f0a06003c356810700d60bb201fd1a900c900ae0d482ab005a25bc61a92fb005e16bc23f802b090e0fec207825d07c2001c01e8de91dea3b1c76c81cf045e21fa00fc0332326007c024802c803f007c01682ab010e00fc8c9802912de30d480792fb082a05fc64f80a3011a45c401d88cf06b602d4006401f805a0aac043803f232600cc00f8041009312a40218049003704e4007801a808700b497d804a808300b41558087007e00a434c896f186a403c20a82970c6e06e401d89bf05aa3e44819403f894a00fa00fc02d010e00a434c804325f610540258c35201e0a5c2c5813100762ec49d68041003e1902025c1210059010e8c98033055625bc0108c350086003c09c8049812e030a021c0290d32000400d86af023d00d69ed8180805b3bc401a802d008620ec1554043805a002c01a8003108e04442568cef018a39ea01ac10110a500b674d8c930016373200cc455003100ae20a81928047003ca6c4021981a25ba00dc011027200240218f1c80332a140718a5721e62b0a00bc0210031004e002801b002e0ad457590b5068e09645d680690025006e873801780060046008808101c2006c9ea881f1f9e004402880e5005a439c00b401b80220144011897c8023006c011897d0036008c0088211014a038200dc01b005614bc02a401ba75a00d44be4017802e248a00cc019003501169d686f927b6011430280230102022c02683ed0c4a012404f84690f4a10cc1ca804b15390136544805102ee26d2025c33d08e101265928080808b1be409280450c12037a022c2ab27b6035c05f80450046032c02480a70c7a4194233808080930fb405f85670ffa1fcc0759424808b03749ed80d7008a02fc09282ab0b8a4eb40404045a7b6035c06e86a90c6a3eac12a8080805b00b435c403f881e25ba01ec0e901da31ca01cc417010d00b634580ae80270114496802d003a0d1c9008aeb216a028c0138025040e125c34c82b500c617cc55a8bad155e008c042850101fa06cc6ae917b00264c7c03b80bb0269009e57590b501460d1c55a82072402050401f905110a6009c043402d804624b4068853715d642d40518347040e00b40de81a1039a4acc01c8385007a149c13e845f075614fc3e58ef90162282a01cc537010e3bc2016caeb216a028c1a38ab5040e48040a08bcf007e414407b8bb1004e020c42940278bfa17ac1a38f1b004e47dc2588832804700b43d78023019900be2048086804700bc09280030072001c0048022807309c401c403f868e01fa01ec49300cd004600e834700220502017c02d031900ae0e8809300a1009e082803f2451008e00881250092009c55a8207240200449ed81250046014c017810522e200ac34185aa805f009c0118207005e0e14a2392568047009c55a8207002204949ed809b08fe25847498ee3004609c47d6934b017a06b405783410e21008e092847f12c224b4754802f005a48040c680af007a04cc03e876d01b6008a01ece931a8e34b44c982c903fa3832013c011275a0142009c04b097209e409940118026006c0138241000a013400882a9169a05b4285805927ed004e00d802702da0904055804d040e004c0088005012647042038ba9001a05c401e84ad070a080404d8833015e0d04491403d9856108c0488aaa804f013410380130022006c002804f055600f4013404f8926001429b932f1de2059c082852f1eaa019c23f404d802600440ed8eb280270044009801a807b041451c4013800a28e403e80f70026012403a81ed1761004600d8005054e0044026804900be141c039401192a2003407d803d0c46248c00880e0809b081c55a907d2696124c83f866f1d622ebc039403d801a254407780fb06260c443f8803c8087013401dc01b00120daa015c4d509bd) (ReplayFast.packedGroup 0 0x22000c01280030a6e00140e180070002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31544 : (runProg 6 (evenMask 217) (s31544,get4 s31544 0) p31544).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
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
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4503 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h45 h46 h47 h56 h60 h64 h78 h79 h86 h91 h95 h96 h106 h109 h120 h124 h128
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s31544 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z916 u86 86),Z5297,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1937,(R (R (R Z6600 u64 64) u95 95) u128 128),Z1937,Z1937⟩,⟨Z2753,(R Z7522 u95 95),Z2753,Z2753⟩⟩,⟨⟨(R u68 Z170 68),Z4266,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,Z5530,Z1151,Z1151⟩,⟨Z2078,(R (R Z6838 u64 64) u128 128),Z2078,Z2078⟩,⟨(R u121 Z2943 121),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4698 u60 60) u124 124),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1415 u32 32),Z5962,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u106 Z2269 106),(R Z7064 u46 46),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3355⟩,⟨⟨Z653,(R (R Z5058 u86 86) u91 91),Z653,Z653⟩,⟨(R Z1736 u42 42),(R Z6282 u47 47),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2599,(R (R Z7256 u64 64) u128 128),Z2599,Z2599⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3883,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z5352,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1971,(R Z6674 u46 46),Z1971,Z1971⟩,⟨(R u56 (R u53 Z2807 53) 56),Z7576,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩⟩,⟨⟨(R u65 Z214 65),Z4374,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u56 Z1186 56),(R (R Z5585 u60 60) u124 124),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨(R u106 Z2169 106),(R (R Z6883 u64 64) u128 128),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u57 Z3012 57),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z436,(R (R Z4761 u78 78) u86 86),Z436,Z436⟩,⟨Z1478,Z6034,Z1478,Z1478⟩,⟨Z2432,(R (R Z7106 u64 64) u128 128),Z2432,Z2432⟩,Z3420⟩,⟨⟨(R u79 Z735 79),(R (R Z5100 u86 86) u91 91),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨Z1794,(R (R Z6346 u64 64) u128 128),Z1794,Z1794⟩,⟨Z2649,(R (R Z7319 u64 64) u128 128),Z2649,Z2649⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z4040 u60 60) u78 78) u124 124),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5415 u60 60) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2010,(R (R Z6730 u64 64) u128 128),Z2010,Z2010⟩,⟨(R Z2857 u120 120),(R (R (R Z7629 u46 46) u64 64) u128 128),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z281,Z4506,Z281,Z281⟩,⟨Z1288,Z5723,Z1288,Z1288⟩,⟨(R u106 Z2188 106),Z6969,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R Z7807 u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4804 u78 78) u91 91),(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1518,Z6114,Z1518,Z1518⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7151 u64 64) u128 128),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3489⟩,⟨⟨Z773,(R (R (R Z5180 u60 60) u86 86) u124 124),Z773,Z773⟩,⟨(R u4 Z1827 4),Z6418,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2695,(R Z7414 u95 95),Z2695,Z2695⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4196 u91 91),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1082,(R (R (R Z5478 u60 60) u91 91) u124 124),Z1082,Z1082⟩,⟨Z2032,Z6769,Z2032,Z2032⟩,⟨(R u57 Z2926 57),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z339 4),Z4616,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1329,Z5816,Z1329,Z1329⟩,⟨Z2232,(R (R Z7026 u64 64) u128 128),Z2232,Z2232⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R Z7836 u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4852 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 Z1649 96),Z6190,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2506 u128 128),Z7197,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3546⟩,⟨⟨(R u65 Z851 65),(R (R Z5232 u60 60) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1863 68),Z6506,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z7478 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3866,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z940,(R (R Z5310 u60 60) u124 124),Z940,Z940⟩,⟨Z1952,Z6630,Z1952,Z1952⟩,⟨(R u56 (R u53 Z2757 53) 56),(R (R Z7536 u47 47) u95 95),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩⟩,⟨⟨(R u68 Z174 68),(R (R Z4302 u60 60) u124 124),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1158,(R (R Z5539 u60 60) u124 124),Z1158,Z1158⟩,⟨(R Z2082 u120 120),(R (R Z6852 u46 46) u95 95),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z2951 57),(R (R Z7738 u47 47) u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4722 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u96 Z1431 96),Z5978,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2281 106),Z7072,(R u106 Z2281 106),(R u106 Z2281 106)⟩,Z3375⟩,⟨⟨Z658,(R Z5071 u86 86),Z658,Z658⟩,⟨(R u106 Z1746 106),Z6298,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2609,(R Z7275 u47 47),Z2609,Z2609⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z3963 u60 60) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z5364,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1975,(R (R Z6688 u64 64) u128 128),Z1975,Z1975⟩,⟨(R u53 Z2817 53),(R Z7584 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,(R (R Z4409 u60 60) u124 124),Z228,Z228⟩,⟨(R (R Z1231 u86 86) u120 120),Z5662,(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨(R u106 Z2175 106),Z6904,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z3036 121),(R (R Z7783 u46 46) u95 95),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4769 u78 78) u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R Z1496 u95 95),Z6050,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u79 Z2436 79),(R (R Z7117 u64 64) u128 128),(R u79 Z2436 79),(R u79 Z2436 79)⟩,Z3427⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5112 u60 60) u86 86) u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1802,Z6358,Z1802,Z1802⟩,⟨Z2661,(R (R Z7352 u64 64) u128 128),Z2661,Z2661⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4124 u86 86),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z5424 u91 91),Z1023,Z1023⟩,⟨Z2014,Z6736,Z2014,Z2014⟩,⟨(R (R u56 Z2881 56) u64 64),(R Z7640 u47 47),(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨(R Z306 u15 15),Z4532,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1305,(R (R Z5740 u60 60) u124 124),Z1305,Z1305⟩,⟨(R Z2215 u47 47),Z6980,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R Z3206 u128 128),(R (R Z7817 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4811 u78 78) u91 91),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u96 Z1530 96),Z6146,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2485,Z7161,Z2485,Z2485⟩,Z3501⟩,⟨⟨(R Z784 u32 32),(R Z5192 u86 86),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u4 Z1834 4),(R (R Z6446 u64 64) u128 128),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2716 u124 124),Z7439,(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3756⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4226,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1093,(R Z5492 u91 91),Z1093,Z1093⟩,⟨(R u56 Z2038 56),(R (R Z6778 u64 64) u128 128),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u121 Z2930 121),(R Z7688 u95 95),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4662 u60 60) u124 124),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1337,(R (R Z5850 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2236,(R (R (R Z7035 u47 47) u64 64) u128 128),Z2236,Z2236⟩,⟨Z3319,(R (R Z7842 u64 64) u128 128),Z3319,Z3319⟩⟩,⟨⟨(R u68 Z589 68),(R Z4857 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z6218 u46 46),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7220,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3579⟩,⟨⟨Z875,Z5251,Z875,Z875⟩,⟨(R u53 Z1874 53),(R (R Z6530 u64 64) u128 128),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2740 117),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3875,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z956,(R Z5316 u91 91),Z956,Z956⟩,⟨Z1962,(R (R Z6650 u64 64) u128 128),Z1962,Z1962⟩,⟨(R u53 Z2761 53),(R (R Z7556 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4344 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1174,Z5557,Z1174,Z1174⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6868 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u106 Z2978 106) 121),(R (R Z7753 u64 64) u128 128),(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4727 u60 60) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1449,Z6002,Z1449,Z1449⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z7081 u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,Z3384⟩,⟨⟨Z666,(R Z5079 u86 86),Z666,Z666⟩,⟨Z1761,Z6312,Z1761,Z1761⟩,⟨Z2623,(R (R Z7282 u64 64) u128 128),Z2623,Z2623⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3992 u78 78) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z5372,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1984,(R (R (R Z6705 u47 47) u64 64) u128 128),Z1984,Z1984⟩,⟨(R u53 Z2821 53),Z7595,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z250,Z4416,Z250,Z250⟩,⟨(R u57 Z1248 57),Z5692,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u106 Z2180 106),Z6934,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u106 Z482 106),(R (R Z4784 u78 78) u91 91),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1500,Z6074,Z1500,Z1500⟩,⟨(R u79 Z2446 79),(R (R Z7127 u64 64) u128 128),(R u79 Z2446 79),(R u79 Z2446 79)⟩,Z3446⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z5136 u86 86),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,⟨Z1813,Z6382,Z1813,Z1813⟩,⟨Z2666,(R Z7384 u46 46),Z2666,Z2666⟩,Z3721⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4136 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),(R Z5445 u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2022,(R Z6744 u46 46),Z2022,Z2022⟩,⟨(R (R u56 Z2885 56) u64 64),(R (R Z7651 u64 64) u128 128),(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4544 u60 60) u124 124),(R u79 Z316 79),(R u79 Z316 79)⟩,⟨Z1316,Z5752,Z1316,Z1316⟩,⟨Z2221,(R (R Z6991 u64 64) u128 128),Z2221,Z2221⟩,⟨Z3211,(R Z7823 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4823 u60 60) u78 78) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1564,(R (R Z6166 u64 64) u128 128),Z1564,Z1564⟩,⟨Z2493,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2493,Z2493⟩,Z3530⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z5207,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨(R u68 Z1848 68),(R Z6482 u47 47),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2722 53),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4244 u60 60) u124 124),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1129,(R (R (R Z5500 u60 60) u91 91) u124 124),Z1129,Z1129⟩,⟨Z2052,(R Z6789 u46 46),Z2052,Z2052⟩,⟨(R u121 Z2935 121),(R Z7699 u95 95),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4676,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1346,(R (R Z5861 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2240,Z7043,Z2240,Z2240⟩,⟨Z3333,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3333,Z3333⟩⟩,⟨⟨Z599,(R (R (R Z4891 u60 60) u78 78) u124 124),Z599,Z599⟩,⟨(R u1 Z1663 1),(R (R Z6232 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7227,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3586⟩,⟨⟨Z887,Z5261,Z887,Z887⟩,⟨(R u117 Z1900 117),Z6542,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2744 117),Z7501,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3879,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z968 u91 91),Z5333,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z1966,Z6666,Z1966,Z1966⟩,⟨(R u117 Z2785 117),(R (R Z7566 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4360 u60 60) u91 91) u124 124),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1179 u95 95),Z5571,(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R u121 Z2125 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7762 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4753 u78 78) u86 86) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1470 u61 61),Z6022,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u106 Z2386 106),(R Z7091 u46 46),(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3412⟩,⟨⟨(R Z677 u46 46),(R Z5087 u86 86),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1788,Z6330,Z1788,Z1788⟩,⟨Z2645,(R (R Z7292 u64 64) u128 128),Z2645,Z2645⟩,Z3651⟩⟩,⟨⟨⟨Z35,(R Z4026 u78 78),Z35,Z35⟩,⟨(R u68 Z1006 68),(R (R Z5400 u60 60) u124 124),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2004,(R (R Z6712 u64 64) u128 128),Z2004,Z2004⟩,⟨(R u117 Z2845 117),(R (R Z7617 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),Z4490,(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u121 Z1271 121),(R (R Z5705 u60 60) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2184 106),Z6957,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),Z7798,(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4798 u78 78),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1508,(R (R Z6100 u64 64) u128 128),Z1508,Z1508⟩,⟨Z2472,(R (R Z7136 u64 64) u128 128),Z2472,Z2472⟩,Z3469⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R (R (R Z5162 u60 60) u86 86) u124 124),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨Z1817,(R (R Z6400 u64 64) u128 128),Z1817,Z1817⟩,⟨(R u56 Z2673 56),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u56 Z2673 56),(R u56 Z2673 56)⟩,Z3729⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4177 u60 60) u86 86) u124 124),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z5461 u60 60) u91 91) u124 124),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2027,(R Z6755 u95 95),Z2027,Z2027⟩,⟨(R u57 Z2918 57),(R (R Z7672 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u79 Z327 79),Z4604,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1322,(R (R Z5808 u60 60) u124 124),Z1322,Z1322⟩,⟨Z2225,(R (R (R Z7008 u64 64) u95 95) u128 128),Z2225,Z2225⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4846 u60 60) u78 78) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1574 u15 15) u32 32),Z6178,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨Z2502,(R (R Z7187 u64 64) u128 128),Z2502,Z2502⟩,Z3539⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5219 u60 60) u91 91) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),Z6494,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2729 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4252,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1135,(R Z5508 u91 91),Z1135,Z1135⟩,⟨Z2061,(R (R Z6805 u64 64) u128 128),Z2061,Z2061⟩,⟨(R u121 Z2939 121),(R Z7719 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4686,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1358,Z5868,Z1358,Z1358⟩,⟨Z2249,Z7053,Z2249,Z2249⟩,Z3341⟩,⟨⟨(R Z620 u15 15),(R Z4896 u78 78),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1706,Z6256,Z1706,Z1706⟩,⟨Z2581,Z7242,Z2581,Z2581⟩,Z3594⟩,⟨⟨(R Z911 u86 86),(R (R Z5282 u60 60) u124 124),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u117 Z1913 117),(R (R Z6566 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2749 117),(R (R Z7511 u64 64) u128 128),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z917,(R (R Z5300 u60 60) u124 124),Z917,Z917⟩,⟨(R Z1945 u46 46),Z6602,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u56 (R u53 Z2754 53) 56),Z7525,(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩⟩,⟨⟨(R u68 Z171 68),Z4290,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1152,Z5531,Z1152,Z1152⟩,⟨(R Z2079 u120 120),(R Z6844 u46 46),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2944 121),(R Z7730 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4699 u60 60) u124 124),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1418 u60 60),Z5966,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u106 Z2270 106),Z7066,(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3357⟩,⟨⟨Z654,(R Z5059 u86 86),Z654,Z654⟩,⟨(R Z1738 u42 42),Z6286,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2602,(R Z7259 u95 95),Z2602,Z2602⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3884,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z5356,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1972,(R Z6678 u47 47),Z1972,Z1972⟩,⟨(R u56 (R u53 Z2808 53) 56),(R (R Z7577 u64 64) u128 128),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩⟩,⟨⟨(R u65 Z218 65),Z4378,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1203 u32 32),Z5586,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u106 Z2171 106),(R Z6898 u47 47),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u57 Z3013 57),(R (R Z7768 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z440,(R (R (R (R Z4765 u60 60) u78 78) u86 86) u124 124),Z440,Z440⟩,⟨Z1479,Z6038,Z1479,Z1479⟩,⟨Z2433,Z7112,Z2433,Z2433⟩,Z3422⟩,⟨⟨(R u79 Z736 79),(R (R Z5101 u86 86) u91 91),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1796,(R (R Z6348 u64 64) u128 128),Z1796,Z1796⟩,⟨Z2657,(R Z7323 u95 95),Z2657,Z2657⟩,Z3680⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4042 u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5416 u60 60) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2011,Z6732,Z2011,Z2011⟩,⟨(R u56 Z2871 56),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u56 Z2871 56),(R u56 Z2871 56)⟩⟩,⟨⟨(R Z302 u15 15),Z4510,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1299,Z5724,Z1299,Z1299⟩,⟨Z2189,(R (R Z6970 u64 64) u128 128),Z2189,Z2189⟩,⟨Z3203,Z7810,Z3203,Z3203⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4806 u78 78) u91 91),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1519,Z6126,Z1519,Z1519⟩,⟨Z2481,Z7156,Z2481,Z2481⟩,Z3495⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z5184 u60 60) u86 86) u124 124),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨(R u4 Z1828 4),Z6422,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2713 u120 120) u124 124),(R (R Z7422 u64 64) u128 128),(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4198,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1087,(R Z5479 u91 91),Z1087,Z1087⟩,⟨(R u56 Z2033 56),Z6773,(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨(R u57 Z2927 57),(R Z7685 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4620,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1331,(R (R Z5840 u60 60) u124 124),Z1331,Z1331⟩,⟨Z2233,(R Z7028 u47 47),Z2233,Z2233⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R Z7837 u46 46) u47 47),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4853 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R Z1653 u95 95) 96),Z6206,(R u96 (R Z1653 u95 95) 96),(R u96 (R Z1653 u95 95) 96)⟩,⟨Z2507,(R (R Z7201 u64 64) u128 128),Z2507,Z2507⟩,Z3566⟩,⟨⟨(R u65 Z854 65),Z5233,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u68 Z1864 68),Z6510,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2737 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3868,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z941,(R (R Z5311 u60 60) u124 124),Z941,Z941⟩,⟨Z1954,Z6634,Z1954,Z1954⟩,⟨(R u53 Z2758 53),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z175,(R (R Z4303 u60 60) u124 124),Z175,Z175⟩,⟨Z1161,Z5540,Z1161,Z1161⟩,⟨Z2083,(R (R Z6853 u47 47) u95 95),Z2083,Z2083⟩,⟨(R u57 Z2953 57),(R (R (R Z7740 u64 64) u95 95) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4724 u60 60) u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u96 Z1432 96),Z5986,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R Z2293 u124 124),Z7076,(R Z2293 u124 124),(R Z2293 u124 124)⟩,Z3376⟩,⟨⟨Z660,(R Z5072 u86 86),Z660,Z660⟩,⟨(R u106 Z1749 106),Z6302,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2610,(R (R Z7277 u64 64) u128 128),Z2610,Z2610⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3984 u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),Z5366,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1976,(R Z6694 u46 46),Z1976,Z1976⟩,⟨(R u53 Z2818 53),Z7586,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z242,(R (R Z4410 u60 60) u124 124),Z242,Z242⟩,⟨Z1235,(R (R Z5677 u60 60) u124 124),Z1235,Z1235⟩,⟨(R u106 Z2176 106),Z6910,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R u121 Z3037 121),(R Z7785 u95 95),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z465 u42 42),(R Z4773 u78 78),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1497 u95 95),Z6054,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u79 Z2437 79),Z7122,(R u79 Z2437 79),(R u79 Z2437 79)⟩,Z3428⟩,⟨⟨(R u79 Z744 79),(R Z5113 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1803,Z6362,Z1803,Z1803⟩,⟨Z2662,(R (R Z7361 u64 64) u128 128),Z2662,Z2662⟩,Z3689⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4126 u86 86),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5428 u60 60) u91 91) u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2016,Z6738,Z2016,Z2016⟩,⟨(R u56 Z2882 56),Z7641,(R u56 Z2882 56),(R u56 Z2882 56)⟩⟩,⟨⟨(R Z307 u15 15),Z4536,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨Z1310,(R (R Z5744 u60 60) u124 124),Z1310,Z1310⟩,⟨Z2216,(R (R Z6981 u64 64) u128 128),Z2216,Z2216⟩,⟨(R Z3207 u128 128),(R Z7820 u47 47),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4812 u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1533,Z6150,Z1533,Z1533⟩,⟨Z2487,(R (R Z7162 u64 64) u128 128),Z2487,Z2487⟩,Z3503⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z5194,(R u96 (R u79 Z790 79) 96),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u4 Z1836 4),(R Z6458 u95 95),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R Z2717 u120 120) u124 124),(R (R Z7443 u64 64) u128 128),(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3758⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4230,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1098,(R Z5493 u91 91),Z1098,Z1098⟩,⟨(R u56 Z2040 56),Z6781,(R u56 Z2040 56),(R u56 Z2040 56)⟩,⟨(R u121 Z2932 121),Z7691,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4664 u60 60) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1338,(R (R Z5851 u60 60) u124 124),Z1338,Z1338⟩,⟨Z2237,(R (R Z7036 u64 64) u128 128),Z2237,Z2237⟩,⟨Z3321,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4873 u60 60) u78 78) u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z6222 u47 47),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7221,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3581⟩,⟨⟨Z877,(R (R Z5255 u60 60) u124 124),Z877,Z877⟩,⟨(R u53 (R u45 Z1879 45) 53),(R (R Z6532 u64 64) u128 128),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨(R u117 Z2741 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3876,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z964 u91 91),(R Z5320 u91 91),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z1963,Z6654,Z1963,Z1963⟩,⟨(R u53 Z2762 53),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4350 u91 91),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R Z1176 u95 95),Z5558,(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z6870 u46 46),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2979 121),(R Z7755 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4730,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1450,Z6006,Z1450,Z1450⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z7084,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,Z3385⟩,⟨⟨Z669,(R Z5081 u86 86),Z669,Z669⟩,⟨Z1765,(R Z6314 u95 95),Z1765,Z1765⟩,⟨Z2634,(R (R Z7286 u64 64) u128 128),Z2634,Z2634⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4002 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R Z5387 u60 60) u124 124),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z1998 u47 47),(R (R (R Z6706 u47 47) u64 64) u128 128),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2822 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z251,Z4420,Z251,Z251⟩,⟨(R u57 Z1250 57),(R (R Z5695 u60 60) u124 124),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u106 Z2181 106),Z6940,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4785 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1505,Z6078,Z1505,Z1505⟩,⟨(R u79 Z2447 79),Z7131,(R u79 Z2447 79),(R u79 Z2447 79)⟩,Z3451⟩,⟨⟨(R u79 Z753 79),(R Z5139 u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1814,(R Z6390 u47 47),Z1814,Z1814⟩,⟨(R u56 Z2667 56),Z7386,(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4142 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),(R (R (R Z5451 u60 60) u91 91) u124 124),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2024,Z6746,Z2024,Z2024⟩,⟨(R u57 Z2914 57),(R (R Z7657 u47 47) u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u79 Z321 79),Z4548,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1317,(R (R Z5799 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2222,Z6999,Z2222,Z2222⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z7824 u47 47),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4825 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1566,(R (R Z6168 u64 64) u128 128),Z1566,Z1566⟩,⟨Z2495,(R (R Z7172 u64 64) u128 128),Z2495,Z2495⟩,Z3531⟩,⟨⟨(R u96 Z804 96),(R Z5211 u91 91),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u68 Z1851 68),Z6486,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2724 53),Z7462,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4246,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1130,(R Z5501 u91 91),Z1130,Z1130⟩,⟨Z2057,(R (R Z6792 u64 64) u128 128),Z2057,Z2057⟩,⟨(R u121 Z2936 121),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4681 u60 60) u124 124),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1347,Z5862,Z1347,Z1347⟩,⟨Z2241,Z7048,Z2241,Z2241⟩,⟨Z3335,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u45 Z606 45),(R Z4892 u78 78),(R u45 Z606 45),(R u45 Z606 45)⟩,⟨(R u65 Z1689 65),Z6234,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7232,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3589⟩,⟨⟨Z888,Z5263,Z888,Z888⟩,⟨(R u117 Z1903 117),Z6546,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2745 117),Z7506,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R (R Z5337 u60 60) u124 124),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z1967,(R (R Z6669 u64 64) u128 128),Z1967,Z1967⟩,⟨(R u117 Z2787 117),Z7567,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4362 u91 91),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R Z1180 u95 95),(R (R Z5574 u60 60) u124 124),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R u106 Z2163 106),(R Z6879 u46 46),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z2999,(R Z7764 u46 46),Z2999,Z2999⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4754 u78 78) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1471 u61 61),(R (R Z6026 u64 64) u128 128),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2388,Z7093,Z2388,Z2388⟩,Z3413⟩,⟨⟨(R Z678 u46 46),(R (R Z5088 u86 86) u91 91),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1789,(R Z6334 u46 46),Z1789,Z1789⟩,⟨Z2646,Z7297,Z2646,Z2646⟩,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R (R Z4037 u60 60) u78 78) u124 124),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1008 68),Z5401,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2007,Z6716,Z2007,Z2007⟩,⟨(R u117 Z2846 117),(R Z7619 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4501 u60 60) u124 124),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1279 121),(R (R Z5706 u60 60) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2185 106),(R (R Z6958 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7802 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨Z517,(R (R Z4799 u78 78) u91 91),Z517,Z517⟩,⟨Z1509,Z6102,Z1509,Z1509⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7142 u47 47) u95 95),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3470⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5164 u86 86),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1818,Z6402,Z1818,Z1818⟩,⟨(R u56 Z2678 56),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u56 Z2678 56),(R u56 Z2678 56)⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R (R Z4178 u60 60) u86 86) u124 124),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u117 Z1069 117),(R Z5462 u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2028,(R (R Z6763 u64 64) u128 128),Z2028,Z2028⟩,⟨(R u57 Z2920 57),(R Z7674 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z330,(R (R Z4609 u60 60) u124 124),Z330,Z330⟩,⟨Z1325,Z5809,Z1325,Z1325⟩,⟨Z2226,(R (R Z7015 u64 64) u128 128),Z2226,Z2226⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7832 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4847 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u96 Z1643 96),Z6182,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2503 u128 128),Z7189,(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3540⟩,⟨⟨(R u65 Z843 65),(R Z5220 u91 91),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),Z6496,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2731 53),Z7474,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4254 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1137,Z5521,Z1137,Z1137⟩,⟨Z2065,(R Z6809 u95 95),Z2065,Z2065⟩,⟨(R u121 Z2940 121),Z7721,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4690,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1363,(R (R Z5872 u60 60) u124 124),Z1363,Z1363⟩,⟨(R Z2264 u42 42),Z7056,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3351⟩,⟨⟨(R u79 Z637 79),(R (R (R Z4901 u60 60) u78 78) u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1712,Z6266,Z1712,Z1712⟩,⟨Z2582,(R Z7244 u46 46),Z2582,Z2582⟩,Z3595⟩,⟨⟨(R Z913 u86 86),Z5283,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1924,(R (R Z6568 u64 64) u128 128),Z1924,Z1924⟩,⟨(R u117 Z2750 117),Z7516,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3854,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z935,Z5302,Z935,Z935⟩,⟨(R Z1948 u46 46),(R (R Z6626 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R Z7528 u47 47),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩⟩,⟨⟨(R u68 Z172 68),Z4294,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1153,Z5533,Z1153,Z1153⟩,⟨(R Z2080 u120 120),(R Z6845 u47 47),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u121 Z2945 121),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4702,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5970,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R u106 Z2272 106),(R (R Z7067 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,Z3359⟩,⟨⟨Z655,(R Z5066 u86 86),Z655,Z655⟩,⟨(R u106 Z1743 106),(R (R Z6290 u64 64) u128 128),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2607,(R (R (R Z7264 u64 64) u95 95) u128 128),Z2607,Z2607⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3885,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R (R Z5360 u60 60) u124 124),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1973,Z6682,Z1973,Z1973⟩,⟨(R u56 (R u53 Z2809 53) 56),Z7578,(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩⟩,⟨⟨(R u65 Z219 65),Z4380,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1213 96),Z5654,(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R u106 Z2173 106),Z6899,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u57 Z3014 57),(R (R (R Z7775 u64 64) u95 95) u128 128),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z461,(R (R Z4766 u78 78) u86 86),Z461,Z461⟩,⟨Z1481,Z6042,Z1481,Z1481⟩,⟨(R u79 Z2434 79),(R Z7115 u47 47),(R u79 Z2434 79),(R u79 Z2434 79)⟩,Z3424⟩,⟨⟨(R u79 Z738 79),(R Z5104 u86 86),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨Z1797,Z6350,Z1797,Z1797⟩,⟨Z2659,(R (R Z7331 u64 64) u128 128),Z2659,Z2659⟩,Z3682⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4046 u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1016 68),Z5417,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2012,Z6733,Z2012,Z2012⟩,⟨(R u56 Z2878 56),(R (R Z7632 u64 64) u128 128),(R u56 Z2878 56),(R u56 Z2878 56)⟩⟩,⟨⟨(R Z303 u15 15),Z4520,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1300,(R (R Z5735 u60 60) u124 124),Z1300,Z1300⟩,⟨Z2198,Z6976,Z2198,Z2198⟩,⟨Z3204,(R (R (R Z7814 u46 46) u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨Z546,(R (R Z4808 u78 78) u91 91),Z546,Z546⟩,⟨Z1520,Z6130,Z1520,Z1520⟩,⟨Z2482,(R (R Z7157 u64 64) u128 128),Z2482,Z2482⟩,Z3496⟩,⟨⟨(R Z780 u15 15),(R (R (R Z5190 u60 60) u86 86) u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨(R u4 Z1831 4),Z6426,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2714 u120 120) u124 124),Z7428,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4210,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R Z5480 u91 91),Z1088,Z1088⟩,⟨Z2035,(R Z6775 u46 46),Z2035,Z2035⟩,⟨(R u57 Z2928 57),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z341 4),Z4652,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1335,Z5842,Z1335,Z1335⟩,⟨Z2234,(R (R Z7030 u64 64) u128 128),Z2234,Z2234⟩,⟨(R (R Z3261 u95 95) u128 128),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4854 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z6210,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7214 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3568⟩,⟨⟨Z859,Z5234,Z859,Z859⟩,⟨Z1865,Z6514,Z1865,Z1865⟩,⟨(R u117 Z2738 117),(R Z7484 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3797⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3873,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z942,Z5312,Z942,Z942⟩,⟨Z1959,(R Z6642 u47 47),Z1959,Z1959⟩,⟨(R u53 Z2759 53),(R Z7553 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4304 u60 60) u124 124),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1162,Z5541,Z1162,Z1162⟩,⟨(R u57 (R u45 Z2095 45) 57),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R u57 Z2955 57),Z7743,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4725 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1444 u91 91) u124 124),Z5990,(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),Z7077,(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,Z3378⟩,⟨⟨Z663,(R Z5074 u86 86),Z663,Z663⟩,⟨Z1750,Z6306,Z1750,Z1750⟩,⟨Z2611,(R Z7280 u47 47),Z2611,Z2611⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3986 u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R (R Z5370 u60 60) u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1977,(R (R (R Z6698 u46 46) u64 64) u128 128),Z1977,Z1977⟩,⟨(R u53 Z2819 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z248,(R (R Z4412 u60 60) u124 124),Z248,Z248⟩,⟨(R u57 Z1239 57),Z5679,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u106 Z2177 106),(R Z6914 u47 47),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u121 Z3039 121),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R Z466 u42 42),(R (R (R Z4781 u60 60) u78 78) u124 124),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨Z1498,Z6058,Z1498,Z1498⟩,⟨Z2444,Z7123,Z2444,Z2444⟩,Z3430⟩,⟨⟨(R u79 Z746 79),(R Z5114 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1805,(R Z6366 u95 95),Z1805,Z1805⟩,⟨Z2663,(R (R Z7367 u47 47) u95 95),Z2663,Z2663⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4130 u86 86) u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5429 u91 91),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2020,Z6740,Z2020,Z2020⟩,⟨(R (R u56 Z2883 56) u64 64),(R (R Z7642 u64 64) u128 128),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨Z310,(R (R Z4541 u60 60) u124 124),Z310,Z310⟩,⟨Z1314,(R (R Z5750 u60 60) u124 124),Z1314,Z1314⟩,⟨Z2219,(R Z6989 u47 47),Z2219,Z2219⟩,⟨(R Z3208 u128 128),Z7821,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4814 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u96 Z1539 96),(R Z6158 u47 47),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2489,(R (R Z7166 u64 64) u128 128),Z2489,Z2489⟩,Z3505⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z5199,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨(R u4 Z1837 4),Z6466,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z7449 u46 46),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4241 u60 60) u124 124),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1100,(R Z5494 u91 91),Z1100,Z1100⟩,⟨(R u56 Z2044 56),Z6783,(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u121 Z2933 121),Z7695,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4670,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1339,(R (R Z5854 u60 60) u124 124),Z1339,Z1339⟩,⟨Z2238,Z7038,Z2238,Z2238⟩,⟨Z3323,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4886 u60 60) u78 78) u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u96 Z1658 96) u128 128),Z6226,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7223 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3582⟩,⟨⟨Z882,Z5257,Z882,Z882⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6538,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u117 Z2742 117),Z7499,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3877,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z966,(R (R (R Z5324 u60 60) u91 91) u124 124),Z966,Z966⟩,⟨Z1964,(R Z6658 u46 46),Z1964,Z1964⟩,⟨(R u53 Z2763 53),(R Z7564 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4352 u91 91),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1177 u95 95),(R (R Z5569 u60 60) u124 124),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6872,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7757,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4732,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1455,Z6010,Z1455,Z1455⟩,⟨(R (R (R u45 Z2321 45) u47 47) u61 61),Z7087,(R (R (R u45 Z2321 45) u47 47) u61 61),(R (R (R u45 Z2321 45) u47 47) u61 61)⟩,Z3386⟩,⟨⟨(R Z675 u46 46),(R (R (R Z5085 u60 60) u86 86) u124 124),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1782,Z6322,Z1782,Z1782⟩,⟨Z2635,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2635,Z2635⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4008 u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z5388,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R Z2001 u47 47),(R (R (R Z6708 u47 47) u64 64) u128 128),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u117 Z2843 117),(R Z7599 u95 95),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z253,Z4472,Z253,Z253⟩,⟨(R u121 Z1268 121),Z5697,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2182 106),(R (R Z6945 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z493,(R Z4792 u78 78),Z493,Z493⟩,⟨Z1506,Z6094,Z1506,Z1506⟩,⟨(R Z2448 u109 109),(R Z7133 u46 46),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3452⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R (R (R Z5145 u60 60) u86 86) u124 124),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1815,Z6394,Z1815,Z1815⟩,⟨Z2670,(R (R Z7387 u64 64) u128 128),Z2670,Z2670⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4148 u86 86),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5453 u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2025,(R (R Z6747 u64 64) u128 128),Z2025,Z2025⟩,⟨(R u57 Z2916 57),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u79 Z322 79),Z4552,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1319,(R (R Z5804 u60 60) u124 124),Z1319,Z1319⟩,⟨Z2223,(R (R Z7000 u64 64) u128 128),Z2223,Z2223⟩,⟨(R (R Z3233 u61 61) u64 64),Z7825,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4838 u78 78),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1568,Z6170,Z1568,Z1568⟩,⟨Z2498,Z7175,Z2498,Z2498⟩,Z3534⟩,⟨⟨Z811,(R Z5213 u91 91),Z811,Z811⟩,⟨(R u68 Z1853 68),(R (R Z6490 u64 64) u128 128),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2725 53),Z7463,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3764⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4248,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1132,(R (R (R Z5506 u60 60) u91 91) u124 124),Z1132,Z1132⟩,⟨Z2058,Z6796,Z2058,Z2058⟩,⟨(R u121 Z2937 121),(R (R Z7711 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4682 u60 60) u124 124),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1349,(R (R Z5866 u60 60) u124 124),Z1349,Z1349⟩,⟨Z2242,Z7051,Z2242,Z2242⟩,⟨Z3337,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨(R u45 Z608 45),(R Z4893 u78 78),(R u45 Z608 45),(R u45 Z608 45)⟩,⟨(R u65 Z1692 65),Z6250,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R (R Z7237 u64 64) u128 128),Z2560,Z2560⟩,Z3591⟩,⟨⟨Z892,(R (R Z5265 u60 60) u124 124),Z892,Z892⟩,⟨(R u117 Z1907 117),Z6552,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2747 117),(R Z7509 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3881,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,Z5338,Z970,Z970⟩,⟨Z1968,(R (R Z6670 u64 64) u128 128),Z1968,Z1968⟩,⟨(R (R Z2805 u86 86) u120 120),Z7572,(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4364 u91 91),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R Z1181 u95 95),(R (R Z5578 u60 60) u124 124),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u106 Z2164 106),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u57 Z3010 57),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4756 u78 78) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1472 u61 61),(R (R Z6028 u64 64) u128 128),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u106 Z2391 106),(R (R Z7094 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3415⟩,⟨⟨(R u79 Z732 79),(R (R Z5093 u86 86) u91 91),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨Z1790,(R Z6338 u47 47),Z1790,Z1790⟩,⟨Z2647,Z7301,Z2647,Z2647⟩,Z3674⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4038 u60 60) u78 78) u124 124),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5405 u60 60) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2008,Z6719,Z2008,Z2008⟩,⟨(R u117 Z2847 117),Z7621,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R (R Z4502 u60 60) u124 124),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 Z1280 121),Z5707,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2186 106),Z6964,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),Z7803,(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4801 u78 78) u91 91),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1510,Z6106,Z1510,Z1510⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z7144 u64 64) u95 95) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3471⟩,⟨⟨Z758,(R (R (R Z5175 u60 60) u86 86) u124 124),Z758,Z758⟩,⟨(R u4 Z1822 4),Z6406,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u56 Z2679 56),(R (R Z7397 u64 64) u128 128),(R u56 Z2679 56),(R u56 Z2679 56)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4182 u86 86),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R Z1070 u86 86),(R Z5463 u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2029,Z6764,Z2029,Z2029⟩,⟨(R u57 Z2921 57),(R (R Z7677 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z334,(R (R Z4610 u60 60) u124 124),Z334,Z334⟩,⟨Z1326,(R (R Z5814 u60 60) u124 124),Z1326,Z1326⟩,⟨Z2228,(R (R Z7021 u64 64) u128 128),Z2228,Z2228⟩,⟨Z3254,(R Z7834 u47 47),Z3254,Z3254⟩⟩,⟨⟨(R u68 Z577 68),(R Z4848 u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u96 Z1644 96),Z6184,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2504 u128 128),Z7191,(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3543⟩,⟨⟨(R u65 Z845 65),(R Z5221 u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1860 68),(R Z6498 u95 95),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2732 53),(R Z7475 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4257,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1143,Z5525,Z1143,Z1143⟩,⟨Z2071,Z6823,Z2071,Z2071⟩,⟨(R u121 Z2941 121),(R (R Z7722 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4692,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1364,Z5954,Z1364,Z1364⟩,⟨(R (R Z2266 u42 42) u60 60),Z7058,(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,Z3352⟩,⟨⟨(R u79 Z639 79),(R (R (R Z4902 u60 60) u78 78) u124 124),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R Z1734 u42 42),Z6270,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2585,(R (R Z7247 u64 64) u128 128),Z2585,Z2585⟩,Z3596⟩,⟨⟨Z914,Z5284,Z914,Z914⟩,⟨Z1928,(R (R (R Z6597 u64 64) u95 95) u128 128),Z1928,Z1928⟩,⟨(R u117 Z2751 117),Z7520,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z938,(R (R Z5304 u60 60) u124 124),Z938,Z938⟩,⟨(R Z1949 u46 46),(R (R Z6628 u64 64) u128 128),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R (R Z7530 u64 64) u128 128),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩⟩,⟨⟨(R u68 Z173 68),(R (R Z4301 u60 60) u124 124),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1156,Z5535,Z1156,Z1156⟩,⟨(R Z2081 u120 120),(R (R Z6847 u64 64) u128 128),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2946,(R (R Z7732 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z387,(R (R Z4721 u60 60) u124 124),Z387,Z387⟩,⟨(R (R Z1420 u32 32) u60 60),Z5974,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u106 Z2279 106),Z7071,(R u106 Z2279 106),(R u106 Z2279 106)⟩,Z3373⟩,⟨⟨Z657,(R (R (R Z5070 u60 60) u86 86) u124 124),Z657,Z657⟩,⟨Z1744,(R (R Z6292 u64 64) u128 128),Z1744,Z1744⟩,⟨Z2608,(R (R Z7271 u64 64) u128 128),Z2608,Z2608⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3886,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z5362,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1974,(R (R Z6686 u64 64) u128 128),Z1974,Z1974⟩,⟨(R u56 (R u53 Z2810 53) 56),Z7582,(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩⟩,⟨⟨Z225,Z4398,Z225,Z225⟩,⟨(R u96 Z1216 96),(R (R Z5660 u60 60) u124 124),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R u106 Z2174 106),(R (R Z6900 u64 64) u128 128),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u57 Z3015 57),(R (R (R Z7781 u64 64) u95 95) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4767 u78 78) u86 86),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1495 u95 95),Z6046,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2435,Z7116,Z2435,Z2435⟩,Z3425⟩,⟨⟨(R u79 Z740 79),(R Z5108 u86 86),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨Z1799,Z6354,Z1799,Z1799⟩,⟨Z2660,(R (R Z7342 u64 64) u128 128),Z2660,Z2660⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4122 u86 86),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1018,(R Z5420 u91 91),Z1018,Z1018⟩,⟨Z2013,Z6734,Z2013,Z2013⟩,⟨(R (R u56 Z2880 56) u64 64),Z7637,(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨Z304,Z4530,Z304,Z304⟩,⟨Z1302,Z5737,Z1302,Z1302⟩,⟨(R Z2210 u47 47),(R Z6979 u47 47),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3205 u128 128),(R (R (R Z7816 u47 47) u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R (R Z4810 u60 60) u78 78) u91 91) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 Z1527 96),Z6142,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨Z2484,(R Z7159 u46 46),Z2484,Z2484⟩,Z3498⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z5191 u60 60) u86 86) u124 124),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R u4 Z1833 4),Z6442,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2715 u120 120),(R (R Z7433 u64 64) u128 128),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4212,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,(R (R (R Z5491 u60 60) u91 91) u124 124),Z1090,Z1090⟩,⟨(R u56 Z2036 56),Z6777,(R u56 Z2036 56),(R u56 Z2036 56)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7687 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u4 Z345 4),Z4656,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1336,(R (R Z5844 u60 60) u124 124),Z1336,Z1336⟩,⟨Z2235,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2235,Z2235⟩,⟨(R Z3263 u95 95),(R (R (R Z7841 u47 47) u64 64) u128 128),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4856 u60 60) u78 78) u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6214,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7217,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3575⟩,⟨⟨Z864,Z5247,Z864,Z864⟩,⟨Z1871,Z6526,Z1871,Z1871⟩,⟨(R u117 Z2739 117),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z950,(R Z5313 u91 91),Z950,Z950⟩,⟨Z1961,Z6646,Z1961,Z1961⟩,⟨(R u53 Z2760 53),(R Z7554 u47 47),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4316 u91 91),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1165,(R (R Z5556 u60 60) u124 124),Z1165,Z1165⟩,⟨(R u57 Z2097 57),(R (R Z6862 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z2977 121),(R (R Z7747 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4726 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1447,Z5992,Z1447,Z1447⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R Z7078 u46 46),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,Z3382⟩,⟨⟨Z664,(R Z5077 u86 86),Z664,Z664⟩,⟨(R u106 Z1755 106),Z6310,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2613,Z7281,Z2613,Z2613⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3988 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),Z5371,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1981,(R (R (R Z6700 u46 46) u64 64) u128 128),Z1981,Z1981⟩,⟨(R u53 Z2820 53),(R Z7588 u95 95),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z249,Z4414,Z249,Z249⟩,⟨(R u57 Z1242 57),(R (R Z5690 u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2178 106),(R (R Z6916 u64 64) u128 128),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R (R Z3050 u91 91) u124 124),(R (R (R Z7790 u64 64) u95 95) u128 128),(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4783 u78 78),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R Z1499 u95 95),Z6062,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u79 Z2445 79),Z7126,(R u79 Z2445 79),(R u79 Z2445 79)⟩,Z3441⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5135 u60 60) u86 86) u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1808,Z6374,Z1808,Z1808⟩,⟨Z2665,(R (R (R Z7369 u64 64) u95 95) u128 128),Z2665,Z2665⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4134 u86 86),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5430 u91 91),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2021,Z6742,Z2021,Z2021⟩,⟨(R (R u56 Z2884 56) u64 64),(R Z7649 u47 47),(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨(R u79 Z315 79),(R (R Z4542 u60 60) u124 124),(R u79 Z315 79),(R u79 Z315 79)⟩,⟨Z1315,(R (R Z5751 u60 60) u124 124),Z1315,Z1315⟩,⟨Z2220,Z6990,Z2220,Z2220⟩,⟨Z3209,(R (R Z7822 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u4 Z557 4),(R Z4819 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1551 u78 78) u86 86),Z6162,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2491,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2491,Z2491⟩,Z3527⟩,⟨⟨(R u79 Z793 79),(R (R Z5205 u60 60) u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u4 Z1838 4),Z6470,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),(R (R Z7452 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4242 u60 60) u124 124),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1101,(R (R (R Z5496 u60 60) u91 91) u124 124),Z1101,Z1101⟩,⟨(R u56 Z2047 56),Z6787,(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u121 Z2934 121),(R (R Z7696 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4674,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1340,(R (R Z5860 u60 60) u124 124),Z1340,Z1340⟩,⟨Z2239,Z7042,Z2239,Z2239⟩,⟨Z3331,(R (R Z7848 u64 64) u128 128),Z3331,Z3331⟩⟩,⟨⟨Z595,(R Z4887 u78 78),Z595,Z595⟩,⟨Z1659,(R (R Z6230 u64 64) u128 128),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7226 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3585⟩,⟨⟨Z885,Z5259,Z885,Z885⟩,⟨(R u53 (R u45 Z1888 45) 53),Z6540,(R u53 (R u45 Z1888 45) 53),(R u53 (R u45 Z1888 45) 53)⟩,⟨(R u117 Z2743 117),(R (R Z7500 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3878,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z967 u91 91),Z5329,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1965,(R Z6662 u47 47),Z1965,Z1965⟩,⟨(R u117 Z2784 117),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4358 u60 60) u91 91) u124 124),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1178,Z5570,Z1178,Z1178⟩,⟨(R u121 Z2123 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2981 121),(R (R Z7758 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4752 u78 78) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1469 u61 61),(R Z6018 u47 47),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u106 Z2385 106),Z7089,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3390⟩,⟨⟨(R Z676 u46 46),(R Z5086 u86 86),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1787,Z6326,Z1787,Z1787⟩,⟨Z2639,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2639,Z2639⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4023 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z5389,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R Z2003 u47 47),(R (R Z6710 u64 64) u128 128),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u117 Z2844 117),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z254,Z4478,Z254,Z254⟩,⟨(R u121 Z1270 121),(R (R Z5699 u60 60) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2183 106),(R Z6956 u47 47),(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z3158,(R (R (R Z7796 u64 64) u95 95) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R Z514 u15 15),(R (R (R Z4796 u60 60) u78 78) u124 124),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1507,(R (R Z6098 u64 64) u128 128),Z1507,Z1507⟩,⟨Z2454,Z7135,Z2454,Z2454⟩,Z3458⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z5146 u86 86),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨Z1816,(R (R Z6398 u64 64) u128 128),Z1816,Z1816⟩,⟨(R u56 Z2672 56),(R (R Z7391 u64 64) u128 128),(R u56 Z2672 56),(R u56 Z2672 56)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4166 u86 86),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),(R Z5455 u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2026,Z6751,Z2026,Z2026⟩,⟨(R u57 Z2917 57),(R (R Z7666 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z323,Z4596,Z323,Z323⟩,⟨Z1320,Z5806,Z1320,Z1320⟩,⟨Z2224,(R Z7007 u95 95),Z2224,Z2224⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z7829 u46 46) u64 64) u128 128),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4842 u78 78),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1571,Z6174,Z1571,Z1571⟩,⟨(R Z2501 u128 128),(R Z7179 u95 95),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3536⟩,⟨⟨(R u1 Z814 1),(R Z5215 u91 91),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1854 68),(R (R Z6492 u64 64) u128 128),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2728 53),(R (R Z7467 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4250,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1134,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1134,Z1134⟩,⟨Z2060,Z6798,Z2060,Z2060⟩,⟨(R u121 Z2938 121),(R (R Z7717 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4683 u60 60) u124 124),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1351,(R (R Z5867 u60 60) u124 124),Z1351,Z1351⟩,⟨Z2247,(R (R Z7052 u64 64) u128 128),Z2247,Z2247⟩,Z3339⟩,⟨⟨(R u45 Z609 45),(R (R (R Z4895 u60 60) u78 78) u124 124),(R u45 Z609 45),(R u45 Z609 45)⟩,⟨(R u65 Z1698 65),Z6254,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z7238,Z2576,Z2576⟩,Z3593⟩,⟨⟨Z899,Z5267,Z899,Z899⟩,⟨(R u117 Z1909 117),Z6562,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2748 117),Z7510,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3882,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z5339,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1970,(R (R Z6672 u64 64) u128 128),Z1970,Z1970⟩,⟨Z2806,(R Z7575 u47 47),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z213 65),(R Z4368 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1182,(R (R Z5584 u60 60) u124 124),Z1182,Z1182⟩,⟨(R u106 Z2166 106),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u57 Z3011 57),(R Z7766 u47 47),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4757 u78 78) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1473 u61 61),Z6030,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R (R Z2398 u78 78) u109 109),Z7105,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3417⟩,⟨⟨(R u79 Z733 79),(R (R (R (R Z5099 u60 60) u86 86) u91 91) u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1793,Z6342,Z1793,Z1793⟩,⟨Z2648,(R (R Z7306 u64 64) u128 128),Z2648,Z2648⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R (R Z4039 u60 60) u78 78) u124 124),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5409 u60 60) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2009,Z6725,Z2009,Z2009⟩,⟨(R u117 Z2848 117),(R (R Z7622 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R (R Z4503 u60 60) u124 124),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R Z1282 u91 91),(R (R Z5722 u60 60) u124 124),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u106 Z2187 106),(R Z6968 u47 47),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),Z7806,(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u79 Z526 79),(R (R Z4802 u78 78) u91 91),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1517,Z6110,Z1517,Z1517⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7150,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3472⟩,⟨⟨Z771,(R Z5176 u86 86),Z771,Z771⟩,⟨(R u4 Z1825 4),Z6412,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R Z2690 u60 60),(R (R Z7410 u64 64) u128 128),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4186 u86 86),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1079,(R Z5476 u91 91),Z1079,Z1079⟩,⟨Z2030,Z6767,Z2030,Z2030⟩,⟨(R u57 Z2922 57),(R (R Z7681 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4612 u60 60) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1328,(R (R Z5815 u60 60) u124 124),Z1328,Z1328⟩,⟨Z2230,(R Z7023 u46 46),Z2230,Z2230⟩,⟨(R Z3258 u128 128),Z7835,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4850 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u96 Z1646 96),Z6186,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2505 u128 128),(R Z7193 u95 95),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3545⟩,⟨⟨(R u65 Z849 65),Z5228,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1862 68),Z6502,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2735 53),Z7477,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3786⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4258,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,(R (R Z5529 u60 60) u124 124),Z1146,Z1146⟩,⟨(R Z2077 u120 120),(R (R Z6828 u64 64) u128 128),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2942 121),(R (R Z7726 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4697 u60 60) u124 124),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1394,Z5958,Z1394,Z1394⟩,⟨(R (R Z2268 u42 42) u60 60),Z7062,(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,Z3353⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R Z4903 u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1735,Z6274,Z1735,Z1735⟩,⟨Z2598,(R Z7248 u95 95),Z2598,Z2598⟩,Z3611⟩,⟨⟨(R Z915 u86 86),(R (R Z5295 u60 60) u124 124),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1931,(R (R (R Z6598 u64 64) u95 95) u128 128),Z1931,Z1931⟩,⟨(R u117 Z2752 117),(R (R Z7521 u64 64) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3833⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31544 ok31544)
