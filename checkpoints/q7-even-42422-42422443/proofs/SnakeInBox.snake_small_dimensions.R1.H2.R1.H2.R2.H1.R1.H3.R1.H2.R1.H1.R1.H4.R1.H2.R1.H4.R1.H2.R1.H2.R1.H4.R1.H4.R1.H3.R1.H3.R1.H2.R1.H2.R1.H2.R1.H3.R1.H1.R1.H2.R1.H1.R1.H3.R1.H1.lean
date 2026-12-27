import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s41053 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3539285) (lf 990910676015448096) (lf 155659)) (node (lf 8486322021408760414342) (lf 138546787336197) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15638012101) (lf 1144016568389943354) (lf 15638012101) (lf 15638012101)) (node (lf 16175145161) (lf 16845946950) (lf 16175145161) (lf 16175145161))) (node (node (lf 10403029131) (lf 3383707) (lf 114361557975096) (lf 10403029131)) (node (lf 3288703017) (lf 1008906378532012076) (lf 3288703017) (lf 3288703017)) (node (lf 122609439662223) (lf 9371954909019137376334) (lf 122609439662223) (lf 122609439662223)) (node (lf 2089199) (lf 999881590177972238) (lf 2089199) (lf 2089199))) (node (node (lf 10182836929063844724740) (lf 1080962875541815348) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107859607) (lf 9297978767246163886132) (lf 101717107859607) (lf 101717107859607)) (node (lf 103367511405016791359471638) (lf 1022424876948422668) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 1007675) (lf 101165002326036) (lf 1007675) (lf 1007675))) (node (node (lf 14832607381) (lf 1144016568994218042) (lf 14832607381) (lf 14832607381)) (node (lf 4094107681) (lf 9371864823832450269238) (lf 4094107681) (lf 4094107681)) (node (lf 123709890961617) (lf 15235022880) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178789) (lf 127553416003606) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3375457) (lf 936853187104210980) (lf 1335443)) (node (lf 11879653541) (lf 1144037459580928096) (lf 11879653541) (lf 11879653541)) (node (lf 13893198019) (lf 7896134317226884448332) (lf 13893198019) (lf 13893198019)) (node (lf 1958125) (lf 2056414) (lf 1958125) (lf 1958125))) (node (node (lf 918813498284261508) (lf 102263641554988) (lf 14765490236) (lf 918813498284261508)) (node (lf 12282405043) (lf 927853678659469356) (lf 12282405043) (lf 12282405043)) (node (lf 62128917192777) (lf 8486529212276024311894) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507057660081) (lf 90169483231246) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 963870385950048390) (lf 963870384741597238) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974297) (lf 8855355988668131672116) (lf 101717107974297) (lf 101717107974297)) (node (lf 999917328870719638) (lf 1022425976594284558) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1139548160517701820) (lf 6936669408524805292054) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 1318945) (lf 1080976069681348684) (lf 1318945) (lf 1318945)) (node (lf 14161633475) (lf 1026920777310224438) (lf 14161633475) (lf 14161633475)) (node (lf 1859747) (lf 1130506871703568422) (lf 1859747) (lf 1859747)) (node (lf 3391797) (lf 7674674281662374150170) (lf 3391797) (lf 3391797)))) (node (node (node (lf 581639) (lf 3260777) (lf 108862791794726) (lf 581639)) (node (lf 12550758539) (lf 1080990363466727526) (lf 12550758539) (lf 12550758539)) (node (lf 121510062301381) (lf 1026932871938129996) (lf 121510062301381) (lf 121510062301381)) (node (lf 7584194661) (lf 6493974566855176880140) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957261) (lf 126450682658821) (lf 999907982081310788) (lf 5435957261)) (node (lf 31339638464533) (lf 117653784674348) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353741) (lf 1080990361923141722) (lf 132506252353741) (lf 132506252353741)) (node (lf 811059) (lf 108861181181966) (lf 811059) (lf 811059))) (node (node (lf 12416393365) (lf 1135007170581987382) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 1144013269855060020) (lf 105016045559963) (lf 105016045559963)) (node (lf 1558312547387064346) (lf 15234924564) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3514795) (lf 8560009908611962896406) (lf 3514795) (lf 3514795))) (node (node (lf 11476967587) (lf 1035941173053407310) (lf 11476967587) (lf 11476967587)) (node (lf 56630687948871) (lf 9298239977124063477814) (lf 56630687948871) (lf 56630687948871)) (node (lf 65427989127207) (lf 11812167728) (lf 65427989127207) (lf 65427989127207)) (node (lf 3375425) (lf 14899429402) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1384581) (lf 3424627) (lf 990910677089189936) (lf 1384581)) (node (lf 12819243175) (lf 1144052852273938439) (lf 12819243175) (lf 12819243175)) (node (lf 1695823) (lf 9371981929517390020684) (lf 1695823) (lf 1695823)) (node (lf 1135039063399366860) (lf 107761535320076) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 1543675923) (lf 918833285130780679) (lf 999917878491414608) (lf 1543675923)) (node (lf 846777897163571348) (lf 1144037459110920236) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6107586579) (lf 9298194966416557129828) (lf 6107586579) (lf 6107586579)) (node (lf 8523800679) (lf 82473304375316) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684894363) (lf 1008908580038639674) (lf 12684894363) (lf 12684894363)) (node (lf 68723570860077) (lf 7600896327959819272246) (lf 68723570860077) (lf 68723570860077)) (node (lf 139653010940110) (lf 124809334964250) (lf 139653010940110) (lf 139653010940110)) (node (lf 3244303) (lf 12751912982) (lf 3244303) (lf 3244303))) (node (node (lf 1026913085091496068) (lf 1135024762768031830) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 4899528773) (lf 8486430117691059191866) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243913) (lf 1130531062436134972) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440973) (lf 855787294031314976) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473751) (lf 14765260832) (lf 77978150488493595035746308)) (node (lf 3825541159) (lf 139646433181701) (lf 3825541159) (lf 3825541159)) (node (lf 8560262142083443769540) (lf 9298167921729048674362) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 893027) (lf 13959454800) (lf 893027) (lf 893027))) (node (node (lf 11476787339) (lf 3506559) (lf 120959031279676) (lf 11476787339)) (node (lf 7583703057) (lf 1135007169977434156) (lf 7583703057) (lf 7583703057)) (node (lf 8781587041621250719886) (lf 9298239990318203011150) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 62129856716849) (lf 7231817309306648477710) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1237015) (lf 1135006070465789959) (lf 1237015) (lf 1237015)) (node (lf 105015642742935) (lf 8264979113515059462196) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311441748119) (lf 124809469067276) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 120959030951956) (lf 2072701) (lf 2072701))) (node (node (lf 990895282853200020) (lf 112156226453511) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 175925887434800) (lf 8412643139197063512118) (lf 175925887434800) (lf 175925887434800)) (node (lf 1013431976714764496) (lf 1022418281489170468) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309861) (lf 7231844337501482516506) (lf 3309861) (lf 3309861)))) (node (node (node (lf 106501) (lf 3490145) (lf 108862657576996) (lf 106501)) (node (lf 15637815465) (lf 1035953267547095140) (lf 15637815465) (lf 15637815465)) (node (lf 44535388921869) (lf 8486430127586663841868) (lf 44535388921869) (lf 44535388921869)) (node (lf 1941675) (lf 7674485122781442850828) (lf 1941675) (lf 1941675))) (node (node (lf 9731956875) (lf 113254932512773) (lf 13154893892) (lf 9731956875)) (node (lf 12550856883) (lf 1026932871938015276) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298454544) (lf 9298239994716249522262) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8892402629997261095088) (lf 855785093800067086) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5972893719) (lf 1008906381015384118) (lf 5972893719) (lf 5972893719)) (node (lf 12416622761) (lf 8855364995867386429492) (lf 12416622761) (lf 12416622761)) (node (lf 5973401625) (lf 1044959917650018318) (lf 5973401625) (lf 5973401625)) (node (lf 210015244730486) (lf 999883789738131478) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 794657) (lf 1135019264605519879) (lf 794657) (lf 794657)) (node (lf 6778593349) (lf 1144014369366687798) (lf 6778593349) (lf 6778593349)) (node (lf 107598678076773038304280612) (lf 15235072038) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3522869) (lf 999902481704517658) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1630343) (lf 3441003) (lf 999900284157624368) (lf 1630343)) (node (lf 33538393350181) (lf 1135033558995271782) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301325) (lf 1144026463994593356) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389501029) (lf 87970325725196) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731956877) (lf 138546786959365) (lf 118760409858116) (lf 9731956877)) (node (lf 93091568025196665124454420) (lf 1135024762163740716) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 132506252353681) (lf 1144046255204073562) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056403) (lf 999917874062229518) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 1144014369366392839) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 9371954894725486215220) (lf 105015911276699) (lf 105015911276699)) (node (lf 139103322218701) (lf 1022408384944848918) (lf 139103322218701) (lf 139103322218701)) (node (lf 3211529) (lf 990888685111476246) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 1135020364721520718) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 7896125300132025040954) (lf 118211393167559) (lf 118211393167559)) (node (lf 108203214782563847118798886) (lf 124809335210040) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3506497) (lf 90170691190816) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1646737) (lf 3252619) (lf 14899609648) (lf 1646737)) (node (lf 16040468623) (lf 927840484519739436) (lf 16040468623) (lf 16040468623)) (node (lf 12322920481182758551566) (lf 963883575995449422) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 7584211023) (lf 122060555780108) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 963869285364187188) (lf 14899871824) (lf 10403094675)) (node (lf 1499191) (lf 1144039658134208556) (lf 1499191) (lf 1499191)) (node (lf 5973368901) (lf 9372081021903331885156) (lf 5973368901) (lf 5973368901)) (node (lf 7986798647) (lf 7305631310497920057364) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832328853) (lf 1035930177802911802) (lf 14832328853) (lf 14832328853)) (node (lf 68723570810925) (lf 8412553067204515938358) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332287299617) (lf 1022407286104293408) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277077) (lf 990900779739562006) (lf 3277077) (lf 3277077))) (node (node (lf 1368103) (lf 123154228576346) (lf 1368103) (lf 1368103)) (node (lf 5436416069) (lf 963872580879171642) (lf 5436416069) (lf 5436416069)) (node (lf 13282128667113555558440) (lf 124808529952848) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3408207) (lf 120959031050272) (lf 3408207) (lf 3408207))))) (node (node (node (node (lf 1597573) (lf 3277145) (lf 6936768495413189017636) (lf 1597573)) (node (lf 7046766629) (lf 1026943869269082208) (lf 7046766629) (lf 7046766629)) (node (lf 5302214723) (lf 9298185936127558189114) (lf 5302214723) (lf 5302214723)) (node (lf 1007727) (lf 124809469689944) (lf 1007727) (lf 1007727))) (node (node (lf 7453250302387237781643) (lf 138547525812229) (lf 107764756545596) (lf 7453250302387237781643)) (node (lf 131953274978448) (lf 963872580610506796) (lf 131953274978448) (lf 131953274978448)) (node (lf 1712209) (lf 1026938369496268886) (lf 1712209) (lf 1712209)) (node (lf 111225344864161882050265136) (lf 6493974567954688507918) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5838921751) (lf 1144013269854748679) (lf 5838921751) (lf 5838921751)) (node (lf 855785096552431766) (lf 9297996781644673400884) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 122609976631495) (lf 1022399588314824718) (lf 122609976631495) (lf 122609976631495)) (node (lf 1711436586065690684) (lf 108861583835156) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 2214813719) (lf 1026932871938015237) (lf 2214813719) (lf 2214813719)) (node (lf 1441184869865881632) (lf 9371873831031705026614) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 1013431976446263456) (lf 1022424878559035428) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3375405) (lf 999887088541499418) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1155205) (lf 3424613) (lf 14765293604) (lf 1155205)) (node (lf 3020251171) (lf 1135032458745249797) (lf 3020251171) (lf 3020251171)) (node (lf 12249124496039062568972) (lf 963882476483821644) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1958059) (lf 7231790286609372577804) (lf 1958059) (lf 1958059))) (node (node (lf 927820697673220230) (lf 6040158213) (lf 120960776126552) (lf 927820697673220230)) (node (lf 12550824083) (lf 1144026463994478636) (lf 12550824083) (lf 12550824083)) (node (lf 114912858316945) (lf 1035951066443415642) (lf 114912858316945) (lf 114912858316945)) (node (lf 974965) (lf 999902480899211278) (lf 974965) (lf 974965))) (node (node (lf 3825475609) (lf 1026920777309929479) (lf 3825475609) (lf 3825475609)) (node (lf 32439015923739) (lf 8265105214304626065460) (lf 32439015923739) (lf 32439015923739)) (node (lf 12691792317210438467608) (lf 1022407285298987028) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 140204511707358) (lf 6789122477532624715798) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 15100813457) (lf 1144026463994478599) (lf 15100813457) (lf 15100813457)) (node (lf 918844288368394372) (lf 9371954895824997842998) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130307766132933) (lf 1022424879364341808) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309881) (lf 12751945754) (lf 3309881) (lf 3309881)))) (node (node (node (lf 79791760605869320014184452) (lf 3375473) (lf 103365904662576) (lf 79791760605869320014184452)) (node (lf 90671650296583557193433100) (lf 1135039056419192944) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 130305886822541) (lf 9298167931624653324364) (lf 130305886822541) (lf 130305886822541)) (node (lf 8389500973) (lf 96766418878476) (lf 8389500973) (lf 8389500973))) (node (node (lf 10805715085) (lf 139646432804869) (lf 114362497499206) (lf 10805715085)) (node (lf 101716973740181) (lf 126450683035692) (lf 101716973740181) (lf 101716973740181)) (node (lf 8855446076609906966672) (lf 9298185957018279116896) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1728691) (lf 1044957168870948878) (lf 1728691) (lf 1728691))) (node (node (lf 6107389979) (lf 927843786745823290) (lf 6107389979) (lf 6107389979)) (node (lf 9224218816401005428890) (lf 9371972909123995729972) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 138553499295948) (lf 124809334931478) (lf 138553499295948) (lf 138553499295948)) (node (lf 3326217) (lf 999900282412793878) (lf 3326217) (lf 3326217))) (node (node (lf 88253503491431971867082756) (lf 1144027563506122759) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127008023044291) (lf 8486421110491804434490) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407143297191) (lf 124807321976892) (lf 131407143297191) (lf 131407143297191)) (node (lf 3227973) (lf 7674638256163890004000) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7379454317793767374980) (lf 3375485) (lf 936853188446388280) (lf 7379454317793767374980)) (node (lf 16040583311) (lf 1080962874132037676) (lf 16040583311) (lf 16040583311)) (node (lf 114912858300559) (lf 1026933971449757774) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175194343) (lf 5903624714399380570126) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013723795) (lf 1008905279020367879) (lf 14899937368) (lf 12013723795)) (node (lf 11437512781245968695318) (lf 1135039055815114796) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1531287650886631492) (lf 9372081028500401651824) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 1900728) (lf 999887088138846228) (lf 1900728) (lf 1900728))) (node (node (lf 10805747853) (lf 1080966174210916410) (lf 10805747853) (lf 10805747853)) (node (lf 16980091061) (lf 9371783759039157452854) (lf 16980091061) (lf 16980091061)) (node (lf 193520556703776) (lf 124807321747488) (lf 193520556703776) (lf 193520556703776)) (node (lf 3227927) (lf 999913476552523798) (lf 3227927) (lf 3227927))) (node (node (lf 10847144912192706764806) (lf 125353386082394) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7047094345) (lf 8855401027962940342330) (lf 7047094345) (lf 7047094345)) (node (lf 15638257893) (lf 1859774) (lf 15638257893) (lf 15638257893)) (node (lf 3211601) (lf 999906880153747488) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1597575) (lf 3473755) (lf 7231952429390097743908) (lf 1597575)) (node (lf 11342766245) (lf 1080987064931844192) (lf 11342766245) (lf 11342766245)) (node (lf 6107521035) (lf 9371981919621785370682) (lf 6107521035) (lf 6107521035)) (node (lf 811051) (lf 1802339) (lf 811051) (lf 811051))) (node (node (lf 9887797121270128132100) (lf 100064618266668) (lf 990910677894496316) (lf 9887797121270128132100)) (node (lf 3557187619) (lf 1035930175722176556) (lf 3557187619) (lf 3557187619)) (node (lf 62128917192783) (lf 8412724221582542372950) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074417) (lf 990879888481452046) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 819738705199775878) (lf 918834388467810358) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 3825655849) (lf 918833286070501428) (lf 3825655849) (lf 3825655849)) (node (lf 999917878962176198) (lf 1022408384407977998) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139105000063196) (lf 14765162516) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 157232310468630) (lf 1035940071326973957) (lf 157232310468630) (lf 157232310468630)) (node (lf 13624713411) (lf 8486466144289054965814) (lf 13624713411) (lf 13624713411)) (node (lf 811043) (lf 1044959919126413348) (lf 811043) (lf 811043)) (node (lf 3506477) (lf 990888685379911706) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1105927) (lf 3408231) (lf 101166210285606) (lf 1105927)) (node (lf 1400995) (lf 1144039658604183652) (lf 1400995) (lf 1400995)) (node (lf 114912724082829) (lf 8855401037858544992332) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056363) (lf 82472767504396) (lf 2056363) (lf 2056363))) (node (node (lf 3288473615) (lf 123151745122309) (lf 1802430) (lf 3288473615)) (node (lf 31339638579221) (lf 1026933971449659436) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085573265) (lf 1035953265466703962) (lf 123709085573265) (lf 123709085573265)) (node (lf 974947) (lf 12751847438) (lf 974947) (lf 974947))) (node (node (lf 10805780631) (lf 1080963975053443126) (lf 10805780631) (lf 10805780631)) (node (lf 94905178115550791936065562) (lf 1026919677798596660) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101272265) (lf 1130511268542185492) (lf 15101272265) (lf 15101272265)) (node (lf 3162371) (lf 7674566193072293806102) (lf 3162371) (lf 3162371))) (node (node (lf 2885984291) (lf 113258758094926) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878649892996) (lf 9371972910223507357750) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1062977070778040484) (lf 124809469362224) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3473723) (lf 990906277566218266) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1384583) (lf 3482023) (lf 12752126000) (lf 1384583)) (node (lf 90673421238059478307602444) (lf 1144046255204073479) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 8707800064226900869260) (lf 9298185946023162839116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175177933) (lf 103363488743436) (lf 16175177933) (lf 16175177933))) (node (node (lf 14027071633) (lf 819754097153851444) (lf 122060556255302) (lf 14027071633)) (node (lf 103916265447589) (lf 1026943867054456876) (lf 103916265447589) (lf 103916265447589)) (node (lf 712787) (lf 9371981940512506298464) (lf 712787) (lf 712787)) (node (lf 8389566517) (lf 5903633724897170210836) (lf 8389566517) (lf 8389566517))) (node (node (lf 12550627467) (lf 102260621656069) (lf 12550627467) (lf 12550627467)) (node (lf 4094124077) (lf 9298239976024551850036) (lf 4094124077) (lf 4094124077)) (node (lf 140202699579599) (lf 1022405086678351898) (lf 140202699579599) (lf 140202699579599)) (node (lf 3260685) (lf 999902481436082198) (lf 3260685) (lf 3260685))) (node (node (lf 99517145063587) (lf 1026938371845161046) (lf 99517145063587) (lf 99517145063587)) (node (lf 8486466154191170060422) (lf 7896134307331279798330) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1044962122311188646) (lf 1022431477239513148) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3293511) (lf 855785095008026656) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2885787659) (lf 3473789) (lf 990899682509619256) (lf 2885787659)) (node (lf 1071961176731369614) (lf 918834384642424876) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 122609573945487) (lf 8412724217184495861838) (lf 122609573945487) (lf 122609573945487)) (node (lf 17114718439) (lf 6493929531958414721038) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 1035926877187244037) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 819754094268170292) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 1022407284762116108) (lf 1761367) (lf 1761367)) (node (lf 2056315) (lf 7231862348601457147924) (lf 2056315) (lf 2056315))) (node (node (lf 14832377997) (lf 1135009369739460666) (lf 14832377997) (lf 14832377997)) (node (lf 17114325179) (lf 8265060179407863906358) (lf 17114325179) (lf 17114325179)) (node (lf 123710025212065) (lf 1022435873407041568) (lf 123710025212065) (lf 123710025212065)) (node (lf 3440927) (lf 122060555862038) (lf 3440927) (lf 3440927))) (node (node (lf 12282290339) (lf 131948912263173) (lf 12282290339) (lf 12282290339)) (node (lf 14564270279) (lf 1026922976333479994) (lf 14564270279) (lf 14564270279)) (node (lf 15638257833) (lf 1022435875957178438) (lf 15638257833) (lf 15638257833)) (node (lf 3375445) (lf 108862389141536) (lf 3375445) (lf 3375445)))))) (node (node (node (node (node (lf 286731) (lf 3359063) (lf 999917875270189088) (lf 286731)) (node (lf 1384489) (lf 138547391594586) (lf 1384489) (lf 1384489)) (node (lf 14564335817) (lf 8412724206189379584058) (lf 14564335817) (lf 14564335817)) (node (lf 16175145129) (lf 1022435876628267088) (lf 16175145129) (lf 16175145129))) (node (node (lf 11476770955) (lf 3408255) (lf 118759604551736) (lf 11476770955)) (node (lf 3288702993) (lf 1026920777309929516) (lf 3288702993) (lf 3288702993)) (node (lf 131406606491791) (lf 9298185947122674466894) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958095) (lf 82472901722126) (lf 1958095) (lf 1958095))) (node (node (lf 12147925139) (lf 1080962875676033076) (lf 12147925139) (lf 12147925139)) (node (lf 105015642841255) (lf 7527109350565335220276) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104419007622332438) (lf 1130511268005314572) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2072827) (lf 7969840197942238478356) (lf 2072827) (lf 2072827))) (node (node (lf 14832607373) (lf 927853682484691020) (lf 14832607373) (lf 14832607373)) (node (lf 4094042145) (lf 7896134305132256542774) (lf 4094042145) (lf 4094042145)) (node (lf 123709890961569) (lf 16845635616) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195173) (lf 6051252716781923729434) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3408225) (lf 120959031083044) (lf 1597587)) (node (lf 12416524453) (lf 1144037459110920199) (lf 12416524453) (lf 12416524453)) (node (lf 13893197963) (lf 927853679464792140) (lf 13893197963) (lf 13893197963)) (node (lf 1941731) (lf 15571116136) (lf 1941731) (lf 1941731))) (node (node (lf 1171471) (lf 112155286667269) (lf 14899707964) (lf 1171471)) (node (lf 12550840499) (lf 963882476215304236) (lf 12550840499) (lf 12550840499)) (node (lf 62128917192721) (lf 9298185951520720978006) (lf 62128917192721) (lf 62128917192721)) (node (lf 132506789224625) (lf 91268994875406) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1677910037) (lf 963870384875814966) (lf 1677910037) (lf 1677910037)) (node (lf 12416639157) (lf 9298077846437966217268) (lf 12416639157) (lf 12416639157)) (node (lf 1777753) (lf 1022431474152505358) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 855768601662275606) (lf 2089087) (lf 2089087))) (node (node (lf 270361) (lf 1080976069815566412) (lf 270361) (lf 270361)) (node (lf 8338874188302428700867) (lf 1035927976699183158) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1876069) (lf 1022425978204897318) (lf 1876069) (lf 1876069)) (node (lf 3424565) (lf 999900282681229338) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1171591) (lf 3309929) (lf 114360350015526) (lf 1171591)) (node (lf 33538393350187) (lf 1135033558256893957) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306155323589) (lf 1035940071327088716) (lf 130306155323589) (lf 130306155323589)) (node (lf 8389533805) (lf 855771899526119436) (lf 8389533805) (lf 8389533805))) (node (node (lf 3288604689) (lf 126452763508780) (lf 108864805060676) (lf 3288604689)) (node (lf 33538661720085) (lf 1008923970718318636) (lf 33538661720085) (lf 33538661720085)) (node (lf 123709085556881) (lf 1135033558256894042) (lf 123709085556881) (lf 123709085556881)) (node (lf 679987) (lf 999913476015652878) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 1135007170716205110) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648939) (lf 8412724202890844700724) (lf 103916399648939) (lf 103916399648939)) (node (lf 1558312547386998810) (lf 16845537300) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3547567) (lf 87970996813846) (lf 3547567) (lf 3547567))) (node (node (lf 12013838499) (lf 1080977169192976462) (lf 12013838499) (lf 12013838499)) (node (lf 98530627489893313900199942) (lf 9372026953419035902006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 57731273252903) (lf 16845766704) (lf 57731273252903) (lf 57731273252903)) (node (lf 3408193) (lf 127553684439066) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1646725) (lf 3473779) (lf 118759067680816) (lf 1646725)) (node (lf 11879637135) (lf 1144052852877934716) (lf 11879637135) (lf 11879637135)) (node (lf 44535523106831) (lf 9298239989218691383372) (lf 44535523106831) (lf 44535523106831)) (node (lf 1957999) (lf 108861046964236) (lf 1957999) (lf 1957999))) (node (node (lf 1812111379) (lf 918833289090400308) (lf 118761215164496) (lf 1812111379)) (node (lf 828761849185206420) (lf 1035953265466703916) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14430134467) (lf 9371981942711529554020) (lf 14430134467) (lf 14430134467)) (node (lf 8523800663) (lf 5903651739295679725588) (lf 8523800663) (lf 8523800663))) (node (node (lf 14832378011) (lf 1008908580172857402) (lf 14832378011) (lf 14832378011)) (node (lf 4094074925) (lf 7896044233139708969014) (lf 4094074925) (lf 4094074925)) (node (lf 1144037465621446862) (lf 138003608715290) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3178773) (lf 990899680227917846) (lf 3178773) (lf 3178773))) (node (node (lf 8412526037914533249156) (lf 1135024762902249558) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416071) (lf 8855364999165921312826) (lf 5436416071) (lf 5436416071)) (node (lf 62129454243881) (lf 12617277500) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457357) (lf 999902482107170848) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1138821) (lf 3490135) (lf 14899478560) (lf 1138821)) (node (lf 7046766631) (lf 139646903238746) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 9371954898024021098554) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 15235416144) (lf 893003) (lf 893003))) (node (node (lf 13624270987) (lf 3539327) (lf 12752224316) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 1144014369366392876) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8781650092566125297806) (lf 9372026966613175435342) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129454063665) (lf 990876589946519566) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 3691192343) (lf 1135006071204577332) (lf 3691192343) (lf 3691192343)) (node (lf 855785096552530086) (lf 8412553066105004310580) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 122610110881991) (lf 1044959917515800588) (lf 122610110881991) (lf 122610110881991)) (node (lf 1711436586065756268) (lf 12751896596) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 990895282853200012) (lf 112159246467148) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 175925887434784) (lf 8486430115492035936310) (lf 175925887434784) (lf 175925887434784)) (node (lf 8302034753247350751392) (lf 1022420480512458788) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3162407) (lf 7674566195271317061658) (lf 3162407) (lf 3162407)))) (node (node (node (lf 172037) (lf 3514795) (lf 114360215797796) (lf 172037)) (node (lf 15637881001) (lf 1035953267681312868) (lf 15637881001) (lf 15637881001)) (node (lf 44535388872717) (lf 8855365009061525962828) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958115) (lf 78074720927756) (lf 1958115) (lf 1958115))) (node (node (lf 113809185431691) (lf 113258623778860) (lf 13289111622) (lf 113809185431691)) (node (lf 12282388643) (lf 1035940071326973996) (lf 12282388643) (lf 12282388643)) (node (lf 101553901350691461164236816) (lf 9372026971011221946454) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1085498367919390896) (lf 7674674275065304383502) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 2214797333) (lf 1008906381149601846) (lf 2214797333) (lf 2214797333)) (node (lf 12416622745) (lf 9298086853637220974644) (lf 12416622745) (lf 12416622745)) (node (lf 53332287348761) (lf 15234875406) (lf 53332287348761) (lf 53332287348761)) (node (lf 210015244730478) (lf 84672461881366) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 6509830169) (lf 1135019265344110668) (lf 6509830169) (lf 6509830169)) (node (lf 6778626117) (lf 8412724203990356328502) (lf 6778626117) (lf 6778626117)) (node (lf 107598382910851810972958756) (lf 16845684774) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3408183) (lf 103364428267546) (lf 3408183) (lf 3408183)))) (node (node (node (lf 204817) (lf 3457387) (lf 101166881374256) (lf 204817)) (node (lf 26941055082509) (lf 1144040758115811430) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 8412724216084984234060) (lf 130306155323533) (lf 130306155323533)) (node (lf 7315693645) (lf 90169349013516) (lf 7315693645) (lf 7315693645))) (node (node (lf 10805715087) (lf 138547391594540) (lf 122060556238916) (lf 10805715087)) (node (lf 93091568025198314593222676) (lf 1144031961552699436) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 8855446076609906966728) (lf 1144052852273938522) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056371) (lf 118756785979406) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 1144014369970962486) (lf 1269787) (lf 1269787)) (node (lf 105015911211163) (lf 8486529193584326639668) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305037) (lf 1022420479572934678) (lf 15101305037) (lf 15101305037)) (node (lf 3227913) (lf 96767089967126) (lf 3227913) (lf 3227913))) (node (node (lf 29140078338083) (lf 1135020364855738446) (lf 29140078338083) (lf 29140078338083)) (node (lf 127007486189767) (lf 918836584605384762) (lf 127007486189767) (lf 127007486189767)) (node (lf 108202919607636519910162470) (lf 122058139525176) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (node (lf 3522881) (lf 6789149504627947126816) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1384601) (lf 3449251) (lf 127555160834096) (lf 1384601)) (node (lf 12819194023) (lf 963869282075574316) (lf 12819194023) (lf 12819194023)) (node (lf 12322920480632667160590) (lf 8486466157483194499150) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 8523735143) (lf 14765096972) (lf 8523735143) (lf 8523735143))) (node (node (lf 12013707411) (lf 98964972716084) (lf 127557308317776) (lf 12013707411)) (node (lf 31339772698647) (lf 1080990361923141676) (lf 31339772698647) (lf 31339772698647)) (node (lf 5570600981) (lf 9298240003512342544486) (lf 5570600981) (lf 5570600981)) (node (lf 7986667575) (lf 7674566191972782178324) (lf 7986667575) (lf 7986667575))) (node (node (lf 12684845197) (lf 1035930177937129530) (lf 12684845197) (lf 12684845197)) (node (lf 12685107381) (lf 8486340043499488362550) (lf 12685107381) (lf 12685107381)) (node (lf 193520556769360) (lf 1022408385615937568) (lf 193520556769360) (lf 193520556769360)) (node (lf 3293461) (lf 999907978994302998) (lf 3293461) (lf 3293461))) (node (node (lf 56628540137507) (lf 123154362794074) (lf 56628540137507) (lf 56628540137507)) (node (lf 5973286981) (lf 8265105217603160948794) (lf 5973286981) (lf 5973286981)) (node (lf 13282160193960348811304) (lf 15235530942) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3440975) (lf 122058542678048) (lf 3440975) (lf 3440975))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 990888686051000356) (lf 1138823)) (node (lf 3825606697) (lf 1026943869403299936) (lf 3825606697) (lf 3825606697)) (node (lf 6107553867) (lf 9371972912422530613306) (lf 6107553867) (lf 6107553867)) (node (lf 909387) (lf 15235481688) (lf 909387) (lf 909387))) (node (node (lf 1155085) (lf 98964972404780) (lf 108864268189756) (lf 1155085)) (node (lf 1466419) (lf 102260621656108) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 1080981565830021206) (lf 53331750412365) (lf 53331750412365)) (node (lf 13577312605488510795824) (lf 855771899660337166) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 84023517546404981246148614) (lf 1144013270459334708) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 855784546461073558) (lf 9371783757939645825076) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 122609976631447) (lf 1022401787338113038) (lf 122609976631447) (lf 122609976631447)) (node (lf 14020088513050675347516) (lf 999913476418306068) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 2214813711) (lf 1026932874152804428) (lf 2214813711) (lf 2214813711)) (node (lf 1597507) (lf 963870381855916086) (lf 1597507) (lf 1597507)) (node (lf 1013430876934635680) (lf 1130511269615927332) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3391789) (lf 8560009910810986151962) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1220741) (lf 3457381) (lf 14899511332) (lf 1220741)) (node (lf 3959791659) (lf 1135032459349426276) (lf 3959791659) (lf 3959791659)) (node (lf 12249124497688531337228) (lf 8265105227498765598796) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1859787) (lf 81373255860236) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 8926216236) (lf 122060287754328) (lf 1187857)) (node (lf 6863008549520194945170) (lf 963883575726948396) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085573321) (lf 1080987063388209242) (lf 123709085573321) (lf 123709085573321)) (node (lf 958563) (lf 103363622961166) (lf 958563) (lf 958563))) (node (node (lf 5972959257) (lf 1035927978779656246) (lf 5972959257) (lf 5972959257)) (node (lf 11585104750433446281258) (lf 8855401024664405458996) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 15101272279) (lf 1022413882368851988) (lf 15101272279) (lf 15101272279)) (node (lf 140204511707326) (lf 6936696430122569564182) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 123156108083344) (lf 1144026464598868044) (lf 123156108083344) (lf 123156108083344)) (node (lf 8412634141899923931268) (lf 8486529194683838267446) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132901) (lf 1022431476434206768) (lf 130307766132901) (lf 130307766132901)) (node (lf 3359035) (lf 990899680496353306) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1106053) (lf 3408241) (lf 936853187909517360) (lf 1106053)) (node (lf 90673421238059478307651620) (lf 1135039056553410672) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 130306960629901) (lf 9371954907919625748556) (lf 130306960629901) (lf 130306960629901)) (node (lf 7315497005) (lf 990893082486964236) (lf 7315497005) (lf 7315497005))) (node (node (lf 11879456909) (lf 139646903238700) (lf 990910678565584966) (lf 11879456909)) (node (lf 103915996995749) (lf 131948912263212) (lf 103915996995749) (lf 103915996995749)) (node (lf 8855446076609906933904) (lf 9371972933313251541088) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 137454121795762) (lf 14899331086) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 50031738707987) (lf 927843786880041018) (lf 50031738707987) (lf 50031738707987)) (node (lf 9224227823600260169882) (lf 8855473082258443518004) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123710025162959) (lf 124809469149206) (lf 123710025162959) (lf 123710025162959)) (node (lf 3178765) (lf 101165136543766) (lf 3178765) (lf 3178765))) (node (node (lf 88255274414891845003001860) (lf 1144027564110495822) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 8855355991966666555450) (lf 127008023109831) (lf 127008023109831)) (node (lf 1071984270166999238) (lf 1022424880169648188) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3162439) (lf 990888685782564896) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1138699) (lf 3391869) (lf 122058542874680) (lf 1138699)) (node (lf 855780697633505422) (lf 1135006070465789996) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 122609573945543) (lf 1080977167783510094) (lf 122609573945543) (lf 122609573945543)) (node (lf 17114734831) (lf 999880490666328078) (lf 17114734831) (lf 17114734831))) (node (node (lf 14161207443) (lf 1008905281637974068) (lf 1818844) (lf 14161207443)) (node (lf 11437512781245968597014) (lf 1144046255204073516) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1531287650886631444) (lf 1022395190134030348) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 1769656) (lf 87970862596116) (lf 1769656) (lf 1769656))) (node (node (lf 12684894357) (lf 1135009369000722437) (lf 12684894357) (lf 12684894357)) (node (lf 138551150198964) (lf 7600977392753112088630) (lf 138551150198964) (lf 138551150198964)) (node (lf 1585320401054597152) (lf 1022424878290599968) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3277079) (lf 114359276273686) (lf 3277079) (lf 3277079))) (node (node (lf 12282306727) (lf 126450683035653) (lf 12282306727) (lf 12282306727)) (node (lf 7047159881) (lf 9298122885732774887482) (lf 7047159881) (lf 7047159881)) (node (lf 16175145191) (lf 2056382) (lf 16175145191) (lf 16175145191)) (node (lf 3244369) (lf 107762877497376) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1204363) (lf 3490139) (lf 101166076067876) (lf 1204363)) (node (lf 11879653543) (lf 1135030260326170720) (lf 11879653543) (lf 11879653543)) (node (lf 13893214411) (lf 9298239979323086733370) (lf 13893214411) (lf 13893214411)) (node (lf 1007659) (lf 1859804) (lf 1007659) (lf 1007659))) (node (node (lf 9887797121270329483268) (lf 102258474057733) (lf 999917877149237308) (lf 9887797121270329483268)) (node (lf 3959873587) (lf 1080966172666970156) (lf 3959873587) (lf 3959873587)) (node (lf 53331750412305) (lf 8855446079352376918102) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507191877809) (lf 999887087736193038) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963853893275631750) (lf 918834388602028086) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3825655833) (lf 8265060178308352278580) (lf 3825655833) (lf 3825655833)) (node (lf 999917878962176150) (lf 1022413881966198798) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 139105000063164) (lf 14899380244) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 157232310468622) (lf 1035940073407561804) (lf 157232310468622) (lf 157232310468622)) (node (lf 14161584323) (lf 8855401025763917086774) (lf 14161584323) (lf 14161584323)) (node (lf 1876195) (lf 15235055652) (lf 1876195) (lf 1876195)) (node (lf 3522861) (lf 999895884634652698) (lf 3522861) (lf 3522861)))) (node (node (node (lf 122887) (lf 3424615) (lf 103365233573926) (lf 122887)) (node (lf 1532075) (lf 1144039658738401380) (lf 1532075) (lf 1532075)) (node (lf 121509793849541) (lf 9298122895628379537484) (lf 121509793849541) (lf 121509793849541)) (node (lf 1663147) (lf 5903651734897633214476) (lf 1663147) (lf 1663147))) (node (node (lf 5435957263) (lf 123154228576300) (lf 1818814) (lf 5435957263)) (node (lf 29140480991253) (lf 1080977167783411756) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595473) (lf 1080989262411497562) (lf 132505178595473) (lf 132505178595473)) (node (lf 974931) (lf 990899679691046926) (lf 974931) (lf 974931))) (node (node (lf 12416393367) (lf 1080963973643681799) (lf 12416393367) (lf 12416393367)) (node (lf 11585104749883086422042) (lf 1035926877187555380) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101272217) (lf 1022431474555158548) (lf 15101272217) (lf 15101272217)) (node (lf 3195139) (lf 7969714098252183502870) (lf 3195139) (lf 3195139))) (node (node (lf 3422871587) (lf 1008919575289135182) (lf 3422871587) (lf 3422871587)) (node (lf 1630279) (lf 8855473083357955145782) (lf 1630279) (lf 1630279)) (node (lf 1044961022799544484) (lf 1044959919931719728) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3506491) (lf 114359544709146) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1646727) (lf 3539313) (lf 107763951239216) (lf 1646727)) (node (lf 11879669927) (lf 1144046255808168048) (lf 11879669927) (lf 11879669927)) (node (lf 8707854109071898132620) (lf 9371972922318135263308) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16980484325) (lf 936853185493598220) (lf 16980484325) (lf 16980484325))) (node (node (lf 14027202705) (lf 819754097288069172) (lf 14765572166) (lf 14027202705)) (node (lf 103916265447573) (lf 1035951066443415596) (lf 103916265447573) (lf 103916265447573)) (node (lf 745555) (lf 9298240000213807661152) (lf 745555) (lf 745555)) (node (lf 958565) (lf 6789077440436839301140) (lf 958565) (lf 958565))) (node (node (lf 102264984453258) (lf 102263507599418) (lf 102264984453258) (lf 102264984453258)) (node (lf 8389107771) (lf 9372026952319524274228) (lf 8389107771) (lf 8389107771)) (node (lf 1144037465621446862) (lf 1022420479841370138) (lf 1144037465621446862) (lf 1144037465621446862)) (node (lf 3293453) (lf 103364159832086) (lf 3293453) (lf 3293453))) (node (node (lf 125906229436579) (lf 1035945571099918422) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093574) (lf 927843783860142138) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1071983720075411622) (lf 1022435875286089788) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342663) (lf 990893083829141536) (lf 3342663) (lf 3342663)))) (node (node (node (lf 5033271307) (lf 3506557) (lf 107764488110136) (lf 5033271307)) (node (lf 1071961176731336846) (lf 927841584031383596) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 131405666967695) (lf 8486511193479468286030) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040911055) (lf 855766402102116366) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 1035926879268028468) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 8264961099116549947444) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106488855) (lf 1022413881831981068) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 990882087907393556) (lf 1024123) (lf 1024123))) (node (node (lf 14832607393) (lf 1144016568389681157) (lf 14832607393) (lf 14832607393)) (node (lf 17114325175) (lf 8412634131997808754742) (lf 17114325175) (lf 17114325175)) (node (lf 123710025179345) (lf 124809335013408) (lf 123710025179345) (lf 123710025179345)) (node (lf 3490079) (lf 1044956069896192022) (lf 3490079) (lf 3490079))) (node (node (lf 15503515811) (lf 131950321729626) (lf 15503515811) (lf 15503515811)) (node (lf 15638012103) (lf 1035930175722438714) (lf 15638012103) (lf 15638012103)) (node (lf 16175145189) (lf 124809335324742) (lf 16175145189) (lf 16175145189)) (node (lf 3424597) (lf 990906277968871456) (lf 3424597) (lf 3424597)))))) (node (node (node (node (node (lf 548875) (lf 3408215) (lf 118757993938976) (lf 548875)) (node (lf 2751782949) (lf 138546787336199) (lf 2751782949) (lf 2751782949)) (node (lf 15638077641) (lf 8486511182484352008250) (lf 15638077641) (lf 15638077641)) (node (lf 8855486620552901755048) (lf 124809335406672) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 13624254603) (lf 3441023) (lf 14765457464) (lf 13624254603)) (node (lf 7583703085) (lf 1035927976698888236) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 9371972923417646891086) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1974385) (lf 6493947546356924235790) (lf 1974385) (lf 1974385))) (node (node (lf 12147957909) (lf 1135006070465789957) (lf 12147957909) (lf 12147957909)) (node (lf 105015642841239) (lf 7600896326860307644468) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610110882003) (lf 1022435872064864268) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089211) (lf 990895282047123476) (lf 2089211) (lf 2089211))) (node (node (lf 846764701211852940) (lf 963882479503720524) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 3825606689) (lf 927841584836886582) (lf 3825606689) (lf 3825606689)) (node (lf 123709890896033) (lf 1022408385884373028) (lf 123709890896033) (lf 123709890896033)) (node (lf 3227941) (lf 6493974574551758274586) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597603) (lf 3440993) (lf 12752027684) (lf 1597603)) (node (lf 15637749925) (lf 1144037459715145824) (lf 15637749925) (lf 15637749925)) (node (lf 927853687049044106) (lf 8265069198701746569292) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056429) (lf 16846225512) (lf 2056429) (lf 2056429))) (node (node (lf 5301739535) (lf 112159112134700) (lf 127555966140476) (lf 5301739535)) (node (lf 12148170915) (lf 112156226453548) (lf 12148170915) (lf 12148170915)) (node (lf 101553310987325458780586000) (lf 9371972927815693402198) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1085498367919587536) (lf 990888684574605326) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214797335) (lf 100064484343862) (lf 2214797335) (lf 2214797335)) (node (lf 12416639145) (lf 9371864822732938641460) (lf 12416639145) (lf 12416639145)) (node (lf 6510288983) (lf 124809334865934) (lf 6510288983) (lf 6510288983)) (node (lf 1720444884832141422) (lf 7231817313704694988822) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6509830169) (lf 1135019264605519877) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 1080963973643976758) (lf 1613893) (lf 1613893)) (node (lf 57731139018789) (lf 124809335062566) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473717) (lf 101165404979226) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1237127) (lf 3359083) (lf 14765309990) (lf 1237127)) (node (lf 24741897609229) (lf 1135033558861054054) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 1080976068271882316) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194637) (lf 7674566187574735667212) (lf 7584194637) (lf 7584194637))) (node (node (lf 5436088337) (lf 131950321729580) (lf 999913479639531588) (lf 5436088337)) (node (lf 93091568025198314593337380) (lf 1026938369496236076) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 132505178579089) (lf 1144040757645852762) (lf 132505178579089) (lf 132505178579089)) (node (lf 111830139851395718072385586) (lf 114358739402766) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 1144014369366392837) (lf 12416458905) (lf 12416458905)) (node (lf 103916399648923) (lf 8855446060660679245876) (lf 103916399648923) (lf 103916399648923)) (node (lf 12765696388194831515674) (lf 1022401787874983958) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3383707) (lf 90170020102166) (lf 3383707) (lf 3383707))) (node (node (lf 12013854883) (lf 1080977169327194190) (lf 12013854883) (lf 12013854883)) (node (lf 98531217821732469624815622) (lf 9372080996614564446262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 65427854647335) (lf 1022420481854636088) (lf 65427854647335) (lf 65427854647335)) (node (lf 3440961) (lf 855774099891585056) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1253521) (lf 3506547) (lf 122060556075056) (lf 1253521)) (node (lf 12819243151) (lf 837768490630152236) (lf 12819243151) (lf 12819243151)) (node (lf 61028331806735) (lf 9372026965513663807564) (lf 61028331806735) (lf 61028331806735)) (node (lf 7584211047) (lf 114358605185036) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127763) (lf 927840488210939956) (lf 122060556337232) (lf 1812127763)) (node (lf 846776247694688404) (lf 1080989262411497516) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430134419) (lf 9298240002412830916708) (lf 14430134419) (lf 14430134419)) (node (lf 8523800631) (lf 84672327663636) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403094669) (lf 1026922978548154426) (lf 10403094669) (lf 10403094669)) (node (lf 8389107765) (lf 837769592289312822) (lf 8389107765) (lf 8389107765)) (node (lf 139652943757518) (lf 15234973722) (lf 139652943757518) (lf 139652943757518)) (node (lf 3195157) (lf 999906879482658838) (lf 3195157) (lf 3195157))) (node (node (lf 1026919682161262724) (lf 1144031962022789206) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 5973286983) (lf 9298086856935755857978) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227497) (lf 15235252284) (lf 62129454227497) (lf 62129454227497)) (node (lf 3490125) (lf 103364830920736) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204357) (lf 3211609) (lf 127554087092256) (lf 1204357)) (node (lf 3288670245) (lf 139646433181703) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 8486529196882861523002) (lf 5302231115) (lf 5302231115)) (node (lf 892971) (lf 16846028880) (lf 892971) (lf 892971))) (node (node (lf 11476885643) (lf 98965106622469) (lf 990899682778054716) (lf 11476885643)) (node (lf 16174686377) (lf 918836583665713196) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125265038) (lf 9372081009808703979598) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510992464) (lf 84671925010446) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5838675991) (lf 1144013269854748677) (lf 5838675991) (lf 5838675991)) (node (lf 855785096552530070) (lf 8486340042399976734772) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 122610110881943) (lf 15234859020) (lf 122610110881943) (lf 122610110881943)) (node (lf 14020088513050675347516) (lf 990899680093700116) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 990895282450497676) (lf 1008918473160097799) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 175925887369248) (lf 8855364996966898057270) (lf 175925887369248) (lf 175925887369248)) (node (lf 1013431976714764448) (lf 1130506871569350692) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227943) (lf 7969714100451206758426) (lf 3227943) (lf 3227943)))) (node (node (node (lf 303109) (lf 3375461) (lf 990910676283883556) (lf 303109)) (node (lf 8560118009301034123428) (lf 1080989263820882020) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249124497688531386436) (lf 9298086866831360507980) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056431) (lf 5903624713299868942348) (lf 2056431) (lf 2056431))) (node (node (lf 13892722831) (lf 113258757996588) (lf 120960239255632) (lf 13892722831)) (node (lf 12282388627) (lf 1080976068271767596) (lf 12282388627) (lf 12282388627)) (node (lf 123709085573325) (lf 9372081014206750490710) (lf 123709085573325) (lf 123709085573325)) (node (lf 1085498367650955440) (lf 999900281875922958) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825410069) (lf 1026920777309929477) (lf 3825410069) (lf 3825410069)) (node (lf 833265998702641304) (lf 9371873829932193398836) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 6510288969) (lf 16845488142) (lf 6510288969) (lf 6510288969)) (node (lf 1720444884832141422) (lf 6051252714582900473878) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6509830161) (lf 1144026463994478597) (lf 6509830161) (lf 6509830161)) (node (lf 97926681079912863791333380) (lf 8855446061760190873654) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 107598678058756990325784612) (lf 1022420481317765168) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3424567) (lf 120959031001114) (lf 3424567) (lf 3424567)))) (node (node (node (lf 335889) (lf 3506539) (lf 999902483180912688) (lf 335889)) (node (lf 33538393350157) (lf 1144040758250029158) (lf 33538393350157) (lf 33538393350157)) (node (lf 130306960629957) (lf 8486511192379956658252) (lf 130306960629957) (lf 130306960629957)) (node (lf 7315693613) (lf 7674638245168773726220) (lf 7315693613) (lf 7315693613))) (node (node (lf 11879456911) (lf 138546786959367) (lf 14765555780) (lf 11879456911)) (node (lf 103916265447603) (lf 123151745499180) (lf 103916265447603) (lf 103916265447603)) (node (lf 8265082710607389065360) (lf 8486529217773582450784) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859795) (lf 122060555796494) (lf 1859795) (lf 1859795))) (node (node (lf 6107127827) (lf 918836587491065914) (lf 6107127827) (lf 6107127827)) (node (lf 9224227824150620029098) (lf 8855464075059188760628) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980386013) (lf 1022425977131155478) (lf 16980386013) (lf 16980386013)) (node (lf 3260681) (lf 855785094336938006) (lf 3260681) (lf 3260681))) (node (node (lf 55528894308389) (lf 1144027563506122757) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 8265060181606887161914) (lf 127008023060679) (lf 127008023060679)) (node (lf 108203214782563297027211302) (lf 15235219512) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3547567) (lf 990883188224344096) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1646745) (lf 3187075) (lf 999902483717783608) (lf 1646745)) (node (lf 12819193999) (lf 98962086723628) (lf 12819193999) (lf 12819193999)) (node (lf 114912858300615) (lf 9298122896727891165262) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449927759) (lf 14899314700) (lf 7449927759) (lf 7449927759))) (node (node (lf 14161191059) (lf 1008905279020367877) (lf 122060556402776) (lf 14161191059)) (node (lf 30239992635415) (lf 1135033558256893996) (lf 30239992635415) (lf 30239992635415)) (node (lf 5973254165) (lf 9372026979807314968678) (lf 5973254165) (lf 5973254165)) (node (lf 15638143161) (lf 7969714097152671875092) (lf 15638143161) (lf 15638143161))) (node (node (lf 14832328845) (lf 1080966172666970117) (lf 14832328845) (lf 14832328845)) (node (lf 139100906021045) (lf 8855274924974350483510) (lf 139100906021045) (lf 139100906021045)) (node (lf 1585320401054597152) (lf 1022413883174158368) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3162391) (lf 108861718052886) (lf 3162391) (lf 3162391))) (node (node (lf 10846928731713944436742) (lf 125351037190149) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 7047028805) (lf 8412679170193105797178) (lf 7047028805) (lf 7047028805)) (node (lf 13282160193960214593576) (lf 16846143678) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3457359) (lf 12751994912) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 96768029491236) (lf 1204359)) (node (lf 7046832169) (lf 1035951066443415557) (lf 7046832169) (lf 7046832169)) (node (lf 5302214667) (lf 8855473085556978401338) (lf 5302214667) (lf 5302214667)) (node (lf 909355) (lf 16846094424) (lf 909355) (lf 909355))) (node (node (lf 9887652990688889487364) (lf 98965106622508) (lf 999913479102660668) (lf 9887652990688889487364)) (node (lf 3691421747) (lf 1008908577555300396) (lf 3691421747) (lf 3691421747)) (node (lf 62127843434573) (lf 1135024762163773526) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577312604388730732592) (lf 7231844330904412749838) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 118209782161559) (lf 837769595174993974) (lf 118209782161559) (lf 118209782161559)) (node (lf 1515577) (lf 7600977391653600460852) (lf 1515577) (lf 1515577)) (node (lf 118211661586583) (lf 1022405085873045518) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436585663037500) (lf 114359142055956) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 2214780943) (lf 1026932871938015239) (lf 2214780943) (lf 2214780943)) (node (lf 4765294659) (lf 8265105215404137693238) (lf 4765294659) (lf 4765294659)) (node (lf 827491) (lf 1022431475628900388) (lf 827491) (lf 827491)) (node (lf 3440941) (lf 87971265249306) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1351813) (lf 3506533) (lf 990888686185218086) (lf 1351813)) (node (lf 3020251147) (lf 1135032458745249799) (lf 3020251147) (lf 3020251147)) (node (lf 114912724082885) (lf 8412679180088710447180) (lf 114912724082885) (lf 114912724082885)) (node (lf 1859755) (lf 5903633720499123699724) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 6040158215) (lf 14497071192) (lf 1140973581)) (node (lf 1482805) (lf 113255738097708) (lf 1482805) (lf 1482805)) (node (lf 132505178595529) (lf 1135030259721961562) (lf 132505178595529) (lf 132505178595529)) (node (lf 958547) (lf 120959030902798) (lf 958547) (lf 958547))) (node (node (lf 5973155865) (lf 1035927978913873974) (lf 5973155865) (lf 5973155865)) (node (lf 11585104750433446281242) (lf 9298122882434240004148) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14564384969) (lf 1022418280415428628) (lf 14564384969) (lf 14564384969)) (node (lf 140204511576254) (lf 855771900197208086) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 1335331) (lf 963883579015348302) (lf 1335331) (lf 1335331)) (node (lf 1026930679425286276) (lf 8855464076158700388406) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108474179749) (lf 1022435874480783408) (lf 128108474179749) (lf 128108474179749)) (node (lf 3391803) (lf 107762474844186) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1187975) (lf 3441009) (lf 120959031181360) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 1144046255204073477) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 8486529206778466173004) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177957) (lf 101164465455116) (lf 16175177957) (lf 16175177957))) (node (node (lf 14026940557) (lf 139646432804871) (lf 999917877820325958) (lf 14026940557)) (node (lf 103915996995733) (lf 138546787336236) (lf 103915996995733) (lf 103915996995733)) (node (lf 8855446076609772716176) (lf 8855473106447699329120) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 8389566565) (lf 127552879132686) (lf 8389566565) (lf 8389566565))) (node (node (lf 50031738707979) (lf 963872583764852794) (lf 50031738707979) (lf 50031738707979)) (node (lf 1548349) (lf 9298194940028278063156) (lf 1548349) (lf 1548349)) (node (lf 140202833862871) (lf 15234940950) (lf 140202833862871) (lf 140202833862871)) (node (lf 3195149) (lf 855787293360226326) (lf 3195149) (lf 3195149))) (node (node (lf 88255274414894044026257412) (lf 117656670388310) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7896134315035445444742) (lf 9298077849736501100602) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1071984270166999206) (lf 1022425979681292348) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3211591) (lf 999895885037305888) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1006739467) (lf 3416479) (lf 1044939579503476792) (lf 1006739467)) (node (lf 1071961176731369638) (lf 1144013269854748716) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 114912858267791) (lf 1135020364117262414) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194319) (lf 81373390077966) (lf 16175194319) (lf 16175194319))) (node (node (lf 12013756563) (lf 1026919680013271092) (lf 15571058792) (lf 12013756563)) (node (lf 11437512780695877238806) (lf 1144052852273938476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12544308436063285182484) (lf 1022398488668962828) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 15571026104) (lf 6789140490831622602772) (lf 15571026104) (lf 15571026104))) (node (node (lf 14832378005) (lf 1135009369605242938) (lf 14832378005) (lf 14832378005)) (node (lf 12819325111) (lf 7896125297933001785398) (lf 12819325111) (lf 12819325111)) (node (lf 123710025212121) (lf 1022425977802244128) (lf 123710025212121) (lf 123710025212121)) (node (lf 3326231) (lf 999917874599100438) (lf 3326231) (lf 3326231))) (node (node (lf 15503532199) (lf 126452763508826) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 9371909862027747311674) (lf 13490512069) (lf 13490512069)) (node (lf 132506789404841) (lf 15235317828) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260753) (lf 990900780410650656) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1335435) (lf 3539291) (lf 855787294299750436) (lf 1335435)) (node (lf 12416524455) (lf 1135030260460388448) (lf 12416524455) (lf 12416524455)) (node (lf 13758980291) (lf 9372026955618059157562) (lf 13758980291) (lf 13758980291)) (node (lf 614443) (lf 2056412) (lf 614443) (lf 614443))) (node (node (lf 13758472331) (lf 102263507337260) (lf 118759872987196) (lf 13758472331)) (node (lf 3959840803) (lf 1135009369000722476) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192781) (lf 9298167937122211463254) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507057856721) (lf 8560009904213916385294) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7896026202252887867526) (lf 927841587722567734) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3825639449) (lf 8412634130898297126964) (lf 3825639449) (lf 3825639449)) (node (lf 972895731106496662) (lf 1022418280012775438) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 139104999932092) (lf 127553281785876) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 157232310435854) (lf 1035940073541779532) (lf 157232310435854) (lf 157232310435854)) (node (lf 13624729795) (lf 9298122883533751631926) (lf 13624729795) (lf 13624729795)) (node (lf 1892579) (lf 16845668388) (lf 1892579) (lf 1892579)) (node (lf 3309873) (lf 96767358402586) (lf 3309873) (lf 3309873)))) (node (node (node (lf 188423) (lf 3457383) (lf 12752044070) (lf 188423)) (node (lf 1400971) (lf 1080990361923141637) (lf 1400971) (lf 1400971)) (node (lf 112713566560397) (lf 9371909871923351961676) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023323630321834) (lf 990876589812301836) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214731789) (lf 125351036813317) (lf 15570813032) (lf 2214731789)) (node (lf 33538930286629) (lf 1135020364117164076) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556937) (lf 1135032458745249882) (lf 123709085556937) (lf 123709085556937)) (node (lf 974899) (lf 999906878945787918) (lf 974899) (lf 974899))) (node (node (lf 14563877015) (lf 1080963975187660854) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559987) (lf 1080962874132348980) (lf 105016045559987) (lf 105016045559987)) (node (lf 1008925627905540248) (lf 1022435872601735188) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3227907) (lf 990879889018322966) (lf 3227907) (lf 3227907))) (node (node (lf 87650737709102135901454371) (lf 1026933973664432206) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 56630151012419) (lf 9298194941127789690934) (lf 56630151012419) (lf 56630151012419)) (node (lf 1062975421309026468) (lf 11811971120) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3522875) (lf 122060555894810) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1187973) (lf 3359091) (lf 108863462883376) (lf 1187973)) (node (lf 12819243179) (lf 1144052852273938437) (lf 12819243179) (lf 12819243179)) (node (lf 8707854107422429315212) (lf 8855473095452583051340) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 120959030886412) (lf 15906676941) (lf 15906676941))) (node (node (lf 7674638256168252850316) (lf 837768495663366196) (lf 14899789894) (lf 7674638256168252850316)) (node (lf 101716973625493) (lf 1080987063388209196) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107619411) (lf 9372026976508780085344) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 7969669061156398088212) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805797013) (lf 102263641817146) (lf 10805797013) (lf 10805797013)) (node (lf 33539064504365) (lf 9372080995515052818484) (lf 33539064504365) (lf 33539064504365)) (node (lf 123160269340878) (lf 1022431474957811738) (lf 123160269340878) (lf 123160269340878)) (node (lf 3162383) (lf 120959030968342) (lf 3162383) (lf 3162383))) (node (node (lf 125906229469349) (lf 1080981567373705302) (lf 125906229469349) (lf 125906229469349)) (node (lf 8486466157489704943750) (lf 8265069188806141919290) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1908841) (lf 124809335242812) (lf 1908841) (lf 1908841)) (node (lf 3375437) (lf 999900283083882528) (lf 3375437) (lf 3375437)))) (node (node (node (lf 2885804043) (lf 3539325) (lf 108863999754296) (lf 2885804043)) (node (lf 1071961176328683662) (lf 963870381587218476) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 122609439695047) (lf 8855446074954330406990) (lf 122609439695047) (lf 122609439695047)) (node (lf 1958119) (lf 7231799294908138962958) (lf 1958119) (lf 1958119))) (node (node (lf 3556941843) (lf 1035926879402246196) (lf 3556941843) (lf 3556941843)) (node (lf 105015777091751) (lf 8412535051706494795828) (lf 105015777091751) (lf 105015777091751)) (node (lf 12618104419557713788998) (lf 1022420478901846028) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1040507) (lf 90169885884436) (lf 1040507) (lf 1040507))) (node (node (lf 12684796045) (lf 1144016568860000314) (lf 12684796045) (lf 12684796045)) (node (lf 139650796044470) (lf 8855355989767643299894) (lf 139650796044470) (lf 139650796044470)) (node (lf 123710025179297) (lf 124809469231136) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522847) (lf 14765178902) (lf 3522847) (lf 3522847))) (node (node (lf 127005875298467) (lf 131948912263175) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399365) (lf 1080966172667232314) (lf 14027399365) (lf 14027399365)) (node (lf 15638241481) (lf 124809469542470) (lf 15638241481) (lf 15638241481)) (node (lf 3473749) (lf 999913477223612448) (lf 3473749) (lf 3473749)))))) (node (node (node (node (node (lf 286739) (lf 3424599) (lf 122060555943968) (lf 286739)) (node (lf 3288670247) (lf 138547525812314) (lf 3288670247) (lf 3288670247)) (node (lf 15638143177) (lf 8855446063959214129210) (lf 15638143177) (lf 15638143177)) (node (lf 909421) (lf 124809469624400) (lf 909421) (lf 909421))) (node (node (lf 10403045515) (lf 3473791) (lf 14899675192) (lf 10403045515)) (node (lf 7583703081) (lf 1080963973643681836) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 9298194954321929224270) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 62129856913489) (lf 855768601125404686) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 810731505810817156) (lf 1135006071070359604) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 100617327796375) (lf 837768492777685044) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311441748167) (lf 124809334849548) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056379) (lf 103364025614356) (lf 2056379) (lf 2056379))) (node (node (lf 990879889287708812) (lf 112156226453509) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 1441184869865881632) (lf 8265069186607118663734) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 123709622460577) (lf 1022413883442593828) (lf 123709622460577) (lf 123709622460577)) (node (lf 3260709) (lf 855771900465643546) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7158066364012550996100) (lf 3473761) (lf 107763145932836) (lf 7158066364012550996100)) (node (lf 12416589993) (lf 1035953265466703877) (lf 12416589993) (lf 12416589993)) (node (lf 1679437) (lf 8412643151291691417676) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 5903597691702104670220) (lf 1941707) (lf 1941707))) (node (node (lf 9961593089371192508422) (lf 112159246352428) (lf 120959433949252) (lf 9961593089371192508422)) (node (lf 12148170899) (lf 1008918473160097836) (lf 12148170899) (lf 12148170899)) (node (lf 101553901283135817486237712) (lf 9298194958719975735382) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1085498367919587504) (lf 96766553096206) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 3825410071) (lf 100064618561590) (lf 3825410071) (lf 3825410071)) (node (lf 12416639129) (lf 927840485325258804) (lf 12416639129) (lf 12416639129)) (node (lf 5973401673) (lf 124809469083662) (lf 5973401673) (lf 5973401673)) (node (lf 1720444884832141422) (lf 990876590483390486) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 270353) (lf 1135019265209892940) (lf 270353) (lf 270353)) (node (lf 6778560579) (lf 1135007169977729078) (lf 6778560579) (lf 6778560579)) (node (lf 107598678076773038304280644) (lf 1044959919260631078) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3506485) (lf 855787293628661786) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1368199) (lf 3391851) (lf 14899527718) (lf 1368199)) (node (lf 33538124898317) (lf 1135033558256893959) (lf 33538124898317) (lf 33538124898317)) (node (lf 130306960662733) (lf 1135019264605634636) (lf 130306960662733) (lf 130306960662733)) (node (lf 7584194605) (lf 990879888347234316) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436219409) (lf 131950455947308) (lf 114362363281476) (lf 5436219409)) (node (lf 93091568025198314593337364) (lf 1080981565829988396) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132506252353737) (lf 1135039055815114842) (lf 132506252353737) (lf 132506252353737)) (node (lf 2056419) (lf 990910674807488526) (lf 2056419) (lf 2056419))) (node (node (lf 14563942553) (lf 1144014369836744758) (lf 14563942553) (lf 14563942553)) (node (lf 103916399583387) (lf 9298167918430513791028) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765696388194831515674) (lf 1022405086409916438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3178761) (lf 7305658333195195957270) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 1135020364117164037) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007083520195) (lf 7600977394952135344186) (lf 127007083520195) (lf 127007083520195)) (node (lf 108203214782563847118798918) (lf 124807321944120) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473729) (lf 7231862355198526914592) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1384593) (lf 3539315) (lf 14765391920) (lf 1384593)) (node (lf 16040583345) (lf 918833285130780716) (lf 16040583345) (lf 16040583345)) (node (lf 12322920481182758551622) (lf 9372081008709192351820) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 8523751535) (lf 118756651761676) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 927840488345157684) (lf 14765654096) (lf 10134659219)) (node (lf 846777897163456660) (lf 1135032458745249836) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 117661905731730) (lf 9372026978707803340900) (lf 117661905731730) (lf 117661905731730)) (node (lf 7986798679) (lf 6789122476433113088020) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684845205) (lf 1026922978682372154) (lf 12684845205) (lf 12684845205)) (node (lf 8389107757) (lf 8264979114614571089974) (lf 8389107757) (lf 8389107757)) (node (lf 1843297) (lf 16845586458) (lf 1843297) (lf 1843297)) (node (lf 3227925) (lf 107762206408726) (lf 3227925) (lf 3227925))) (node (node (lf 1026919682362613892) (lf 1144031962157006934) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 7047028807) (lf 9371873833230728282170) (lf 7047028807) (lf 7047028807)) (node (lf 108807456308923179341512744) (lf 16845865020) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3539277) (lf 936853186835775520) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1335429) (lf 3227993) (lf 8560036937906308562980) (lf 1335429)) (node (lf 3825541157) (lf 139647037456474) (lf 3825541157) (lf 3825541157)) (node (lf 6107537483) (lf 8855464078357723643962) (lf 6107537483) (lf 6107537483)) (node (lf 909411) (lf 124809335472216) (lf 909411) (lf 909411))) (node (node (lf 13624369291) (lf 100064618266629) (lf 999906882032795708) (lf 13624369291)) (node (lf 16174686353) (lf 927843783054671916) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092016033906830) (lf 1008923970718351446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488510992432) (lf 6051252710184853962766) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 5838659603) (lf 1144013270325116980) (lf 5838659603) (lf 5838659603)) (node (lf 828762948696850582) (lf 8855274923874838855732) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 119311441649815) (lf 16845471756) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756220) (lf 999907978860085268) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 990895282853150860) (lf 1008918475777507404) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 175925618933792) (lf 9298086854736732602422) (lf 175925618933792) (lf 175925618933792)) (node (lf 1013431976714698912) (lf 124807321780260) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3309863) (lf 990879889286758426) (lf 3309863) (lf 3309863)))) (node (node (node (lf 565253) (lf 3391845) (lf 118758262374436) (lf 565253)) (node (lf 1400875) (lf 1080989263955099748) (lf 1400875) (lf 1400875)) (node (lf 12248998395249496195084) (lf 9371873843126332932172) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1958091) (lf 6051198665889813790732) (lf 1958091) (lf 1958091))) (node (node (lf 13892706443) (lf 117656670355500) (lf 13960200272) (lf 13892706443)) (node (lf 12550824099) (lf 1135019264605519916) (lf 12550824099) (lf 12550824099)) (node (lf 132505178595533) (lf 1026943867054456922) (lf 132505178595533) (lf 132505178595533)) (node (lf 1085497268139327664) (lf 101164599672846) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972893717) (lf 1026920779524898870) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 963869282344288308) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 1022405086275698708) (lf 6510288921) (lf 6510288921)) (node (lf 140203773386943) (lf 6493974572352735019030) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 15100813465) (lf 1144026464464650316) (lf 15100813465) (lf 15100813465)) (node (lf 125907840311491) (lf 9298167919530025418806) (lf 125907840311491) (lf 125907840311491)) (node (lf 107598678076771388835266596) (lf 124807321878576) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3277113) (lf 122058542628890) (lf 3277113) (lf 3277113)))) (node (node (node (lf 598033) (lf 3285391) (lf 8560136023695180660784) (lf 598033)) (node (lf 33538124849165) (lf 1135039055815114757) (lf 33538124849165) (lf 33538124849165)) (node (lf 121509793800333) (lf 8855446073854818779212) (lf 121509793800333) (lf 121509793800333)) (node (lf 8389501005) (lf 999895883695128588) (lf 8389501005) (lf 8389501005))) (node (node (lf 14026940559) (lf 138547525812268) (lf 14899773508) (lf 14026940559)) (node (lf 101716973740197) (lf 125351037190188) (lf 101716973740197) (lf 101716973740197)) (node (lf 8855378520966094717072) (lf 8855464099248444571744) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1859763) (lf 14765113358) (lf 1859763) (lf 1859763))) (node (node (lf 6107127819) (lf 918836587625283642) (lf 6107127819) (lf 6107127819)) (node (lf 9224227824150620029082) (lf 9298185932829023305780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353229) (lf 1022435872735952918) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 7674674279463350894614) (lf 3293449) (lf 3293449))) (node (node (lf 55528894341157) (lf 1144027563976278094) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 8412634134196832010298) (lf 118211393151171) (lf 118211393151171)) (node (lf 128108608413863) (lf 16845832248) (lf 128108608413863) (lf 128108608413863)) (node (lf 3195205) (lf 91270202834976) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1646761) (lf 3219847) (lf 103366441533496) (lf 1646761)) (node (lf 12819161231) (lf 1008905279020367916) (lf 12819161231) (lf 12819161231)) (node (lf 122609573945547) (lf 1008919572671840334) (lf 122609573945547) (lf 122609573945547)) (node (lf 8523735119) (lf 127552744914956) (lf 8523735119) (lf 8523735119))) (node (node (lf 10403111059) (lf 1008905281503756340) (lf 14765719640) (lf 10403111059)) (node (lf 11437512781245968695334) (lf 1144040757645852716) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 7852302357) (lf 9372081023002843512934) (lf 7852302357) (lf 7852302357)) (node (lf 1900760) (lf 990879888884105236) (lf 1900760) (lf 1900760))) (node (node (lf 14832607387) (lf 1080966174076698682) (lf 14832607387) (lf 14832607387)) (node (lf 16980091067) (lf 9297996782744185028662) (lf 16980091067) (lf 16980091067)) (node (lf 193520556769312) (lf 1022420480244023328) (lf 193520556769312) (lf 193520556769312)) (node (lf 3211543) (lf 990906277297782806) (lf 3211543) (lf 3211543))) (node (node (lf 88859811120682653817520134) (lf 125353251864666) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 8486466146488078221370) (lf 5973352521) (lf 5973352521)) (node (lf 132506789404901) (lf 127558584090728) (lf 132506789404901) (lf 132506789404901)) (node (lf 3490127) (lf 990899680899006496) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 855785095276462116) (lf 1335431)) (node (lf 7046897705) (lf 1035951068658057312) (lf 7046897705) (lf 7046897705)) (node (lf 6107521091) (lf 9298194943326812946490) (lf 6107521091) (lf 6107521091)) (node (lf 811083) (lf 15235530972) (lf 811083) (lf 811083))) (node (node (lf 9887797105876965343236) (lf 100064484048940) (lf 114361826410556) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 1026922976333217836) (lf 3959857203) (lf 3959857203)) (node (lf 44535523155985) (lf 1144031961552732246) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192074449) (lf 7674566188674247294990) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 118209782145171) (lf 837769595309211702) (lf 118209782145171) (lf 118209782145171)) (node (lf 3825655861) (lf 7896125296833490157620) (lf 3825655861) (lf 3825655861)) (node (lf 122609976533143) (lf 1022407284896333838) (lf 122609976533143) (lf 122609976533143)) (node (lf 139104127525053) (lf 118757188632596) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1812127759) (lf 1026932874287022156) (lf 1812127759) (lf 1812127759)) (node (lf 13356277955) (lf 8412679167994082541622) (lf 13356277955) (lf 13356277955)) (node (lf 843875) (lf 124809335046180) (lf 843875) (lf 843875)) (node (lf 3457325) (lf 90170288537626) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1613957) (lf 3539301) (lf 96768163708966) (lf 1613957)) (node (lf 3959775267) (lf 1135032459483644004) (lf 3959775267) (lf 3959775267)) (node (lf 121510062301387) (lf 8486466156383682871372) (lf 121510062301387) (lf 121510062301387)) (node (lf 2056395) (lf 990874390789013516) (lf 2056395) (lf 2056395))) (node (node (lf 2214731791) (lf 9060433964) (lf 14899970238) (lf 2214731791)) (node (lf 31339638579237) (lf 1008919572671741996) (lf 31339638579237) (lf 31339638579237)) (node (lf 132506252353743) (lf 1144037459110920282) (lf 132506252353743) (lf 132506252353743)) (node (lf 958515) (lf 122058542530574) (lf 958515) (lf 958515))) (node (node (lf 10268893333) (lf 1080963973643681797) (lf 10268893333) (lf 10268893333)) (node (lf 11585104750433446215706) (lf 1008905279020679220) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 14564384921) (lf 1022420479438716948) (lf 14564384921) (lf 14564384921)) (node (lf 1148555359906676926) (lf 7231844335302459260950) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 2617548835) (lf 113258623877198) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 9298185933928534933558) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1062977070778040516) (lf 124809335144496) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3440955) (lf 108861986488346) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1253511) (lf 3457393) (lf 122058542809136) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 1144046255673950320) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8117504253868195217548) (lf 8855464088253328293964) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16980517101) (lf 999902480764993548) (lf 16980517101) (lf 16980517101))) (node (node (lf 11879587985) (lf 139647037456428) (lf 118760544075846) (lf 11879587985)) (node (lf 99517816152213) (lf 139646433181740) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 9298194964217533874272) (lf 1728595) (lf 1728595)) (node (lf 1024117) (lf 5682272796012252938260) (lf 1024117) (lf 1024117))) (node (node (lf 12550627475) (lf 963872583899070522) (lf 12550627475) (lf 12550627475)) (node (lf 4094124085) (lf 9371981916323250487348) (lf 4094124085) (lf 4094124085)) (node (lf 140202833862863) (lf 16845553686) (lf 140202833862863) (lf 140202833862863)) (node (lf 3244301) (lf 7674692293861860409366) (lf 3244301) (lf 3244301))) (node (node (lf 88255274414894044227608580) (lf 1026938371710943318) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 8486430125394151096454) (lf 9371864826031473524794) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8781695141208057757862) (lf 1130512370738184252) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3227975) (lf 96767761055776) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1812045835) (lf 3441021) (lf 12752191544) (lf 1812045835)) (node (lf 1071953479747289230) (lf 837769590141796396) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131406606508239) (lf 1144027563506221134) (lf 131406606508239) (lf 131406606508239)) (node (lf 1974511) (lf 5903633721598635327502) (lf 1974511) (lf 1974511))) (node (node (lf 14161240211) (lf 1026919680147488820) (lf 15571075176) (lf 14161240211)) (node (lf 105015777091763) (lf 7527091336166825705524) (lf 105015777091763) (lf 105015777091763)) (node (lf 1531287650483863572) (lf 1022405085738827788) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 15571026104) (lf 855774099086278676) (lf 15571026104) (lf 15571026104))) (node (node (lf 12684894349) (lf 1135009369000722439) (lf 12684894349) (lf 12684894349)) (node (lf 140200551866551) (lf 918834385582129206) (lf 140200551866551) (lf 140200551866551)) (node (lf 123710025212113) (lf 1022431475360464928) (lf 123710025212113) (lf 123710025212113)) (node (lf 3408159) (lf 118757322850326) (lf 3408159) (lf 3408159))) (node (node (lf 127005875314855) (lf 126452897726554) (lf 127005875314855) (lf 127005875314855)) (node (lf 14027399367) (lf 1008908577555562554) (lf 14027399367) (lf 14027399367)) (node (lf 15638257865) (lf 16845930564) (lf 15638257865) (lf 15638257865)) (node (lf 3342673) (lf 999907979665391648) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1597579) (lf 3318163) (lf 103365099356196) (lf 1597579)) (node (lf 15637749927) (lf 1144037459110920197) (lf 15637749927) (lf 15637749927)) (node (lf 13758980235) (lf 9372080998813587701818) (lf 13758980235) (lf 13758980235)) (node (lf 109412288176133264657432618) (lf 1859806) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13758505101) (lf 102258474057735) (lf 122060556173372) (lf 13758505101)) (node (lf 3959840787) (lf 1144016568389681196) (lf 3959840787) (lf 3959840787)) (node (lf 53331750395921) (lf 9371954913417183887446) (lf 53331750395921) (lf 53331750395921)) (node (lf 132507057856689) (lf 87970459942926) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 963870386017198214) (lf 927841587856785462) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 11511025036863824265240) (lf 8486421107193269551156) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 999917878962077846) (lf 1022420479036063758) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 1139548160517701820) (lf 6493947550754970746902) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 157231907782670) (lf 1080976068271767557) (lf 157231907782670) (lf 157231907782670)) (node (lf 14161600707) (lf 1008906378532306998) (lf 14161600707) (lf 14161600707)) (node (lf 1859779) (lf 1022420480646676518) (lf 1859779) (lf 1859779)) (node (lf 3375413) (lf 855785094605373466) (lf 3375413) (lf 3375413)))) (node (node (node (lf 319495) (lf 3506535) (lf 107763280150566) (lf 319495)) (node (lf 12550758563) (lf 1080990363332509798) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849485) (lf 1008918473160212556) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941613) (lf 6051252709085342334988) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 125353251864620) (lf 990900782826569796) (lf 3288473613)) (node (lf 33538930286613) (lf 1144027563506122796) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579145) (lf 1144039658134208602) (lf 132505178579145) (lf 132505178579145)) (node (lf 811091) (lf 107761669537806) (lf 811091) (lf 811091))) (node (node (lf 10805780629) (lf 1135007169977434117) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559979) (lf 1135006070466101300) (lf 105016045559979) (lf 105016045559979)) (node (lf 1558312547387064394) (lf 124809334915092) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3416479) (lf 999887088273063958) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 1026933973798649934) (lf 11208532131) (lf 11208532131)) (node (lf 56630687883331) (lf 9371981917422762115126) (lf 56630687883331) (lf 56630687883331)) (node (lf 1892455) (lf 15235153968) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 14765211674) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1253509) (lf 3391859) (lf 114361021104176) (lf 1253509)) (node (lf 11879669903) (lf 1144052852743716988) (lf 11879669903) (lf 11879669903)) (node (lf 8707854109071898083468) (lf 9298194953222417596492) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980484301) (lf 12751831052) (lf 16980484301) (lf 16980484301))) (node (node (lf 1204243) (lf 918833288956182580) (lf 127556637229126) (lf 1204243)) (node (lf 846777897163571364) (lf 1135030259721961516) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6107586627) (lf 9372081019704308629600) (lf 6107586627) (lf 6107586627)) (node (lf 958517) (lf 999881590580625428) (lf 958517) (lf 958517))) (node (node (lf 10805797005) (lf 1008908577555300357) (lf 10805797005) (lf 10805797005)) (node (lf 68723570860085) (lf 7527109351664846848054) (lf 68723570860085) (lf 68723570860085)) (node (lf 139653010940118) (lf 1022435873004388378) (lf 139653010940118) (lf 139653010940118)) (node (lf 3211535) (lf 122058542596118) (lf 3211535) (lf 3211535))) (node (node (lf 810740302977712260) (lf 1135024762163740677) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 1646665) (lf 8412643141396086767674) (lf 1646665) (lf 1646665)) (node (lf 62129454243941) (lf 1044959920737026108) (lf 62129454243941) (lf 62129454243941)) (node (lf 3391821) (lf 101165807632416) (lf 3391821) (lf 3391821)))) (node (node (node (lf 9597722763) (lf 3359103) (lf 990906279579484216) (lf 9597722763)) (node (lf 1450033) (lf 100061598367788) (lf 1450033) (lf 1450033)) (node (lf 122609439694991) (lf 9298167932724164952142) (lf 122609439694991) (lf 122609439694991)) (node (lf 17114718415) (lf 990874390923231246) (lf 17114718415) (lf 17114718415))) (node (node (lf 3556974613) (lf 1080962874132037637) (lf 3556974613) (lf 3556974613)) (node (lf 105015777091735) (lf 8855256909476329340980) (lf 105015777091735) (lf 105015777091735)) (node (lf 12618104419557713788950) (lf 124807321583628) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1007707) (lf 96766955749396) (lf 1007707) (lf 1007707))) (node (node (lf 14832279693) (lf 1144016568389681159) (lf 14832279693) (lf 14832279693)) (node (lf 4094107697) (lf 9298077847537477845046) (lf 4094107697) (lf 4094107697)) (node (lf 123710025113761) (lf 1044959918857977888) (lf 123710025113761) (lf 123710025113761)) (node (lf 3359011) (lf 14899396630) (lf 3359011) (lf 3359011))) (node (node (lf 15503646887) (lf 131950455947354) (lf 15503646887) (lf 15503646887)) (node (lf 14564270277) (lf 1135009369000984634) (lf 14564270277) (lf 14564270277)) (node (lf 15638241449) (lf 15235334214) (lf 15638241449) (lf 15638241449)) (node (lf 3490133) (lf 114359947362336) (lf 3490133) (lf 3490133)))))))
set_option maxRecDepth 524288 in
private def p41053 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xf046ff4745902606a43a288210ae148ae43a88228e7f21cc39f882323ed46862cb91a0a45319ac3925227819a02c2912c27f0719488e08882f4a4430f042e3521f905246f290ec4af0911486e20d8454908f100403846bf902a211c35f474d8e9a01423d8c81f0f61486626e84fea42f1d143c852158cb21a928fec66723f9484e425861ea42319cc398520f82223dfa906c3c121b9482e37d86e30e51482639f8872a40f125434951ad8dfe103c32791aca40b08ec31e51fd8dfe20a48fe91bca3cb479440352038e0e0de43408736a40307fc2ea51ff8f820e328fec8130e4a1d1435888710e1547ee4408812a37b1bfc2a185410c2646f28fcc6fd0e5547de0d48570a3eb0f4c87e51f38cde1caa8f8c38d23df21cc43a87c290531bec43f88830e8a1cfc438881523dd1d063a08828a3df150c2a0860b0d6a1c2a8f6c0ef024147ae3339148a3d3149427f47118ca21c4439251e78c9e47828f2c86b1109478e2118421004d478637e870b23bf468c8eec6fd0dc2476e33587268b9b165c2e651d98b3a19ec1e985daa3af193c38ac6d70e291c468d18710a3ab0de439951d386f61cca35fc53f0d7e187a422c745108a187a8e8c4c10849473e40d90ff229147363a0881aa3971bf48e4870b16a721c43a2881310fe2d4a8e4c4130cde1bf435886b50e4a134429f51c790ea20528e2c41f083a009a8e1c72509a3134440a51c18c8e21fc3a28851237f0a14347483b907622128dec6bb0e4946ee2cf85a1004d46e637187248fc721643f151b78a92197c38f51b58d1e46ce439887510a5405e10b8211202d46c68868850a35f044428151ad91061cfc40a887f0e8a21c438586b50a7d46ae3338724a3530a1434951a78b36196c2dc51a5847609e28d1d19110fd20ee435883aa22b445430f51a1878217328cfc1511f21202641e88591011467614d8332a33704f408c519989b213f2392c6fd0e49465e40988810fb9465626e84130a8d464e4099191910221c28c7c67d0401463607381068e9b213c3a6518b855a1b4c079830c81db0e5c1eb40eb81da03ac369518985460d328c3c2a1061946163688518a30715fc35551818a0a1b4a8bfc0f709cd45f6019814100e145be2e783fb22dd17462ce85d10c7945ee0df81e0a2f301241ce841b07a945de33d9175883618f28b7c04722dd45ce023821d00e145c6340837ca2df080401283d8a2db1444369516b80920fec0385169a01a1a2c7ff51678e0e0df28b2c59d0e0a1b4a8b1c2e5065945860ae816105c9457e16c832ca2bb05c40bb82e48f0721bc3c15157808e455a8acc21922b1456e0a281b2a2b3011c0df8200a2af080400780708fa721b43e95155897a01c28a9c6fb229e150c19a88130d6e45463a288710e25453e37d87b30f761d143a08871103615042a186b50c161c4a8a6c6c30a89452e381865b0e35452637e86e50e59451e2028070a28b451438988710e8a1ecc42e83330c321b128a2c6090c1a1b14199914390c221ac3db514180ca14f2426c7e50c3e1d04426513f89b2149427e513d8d06123a89dc8810f6544e6896856aa26f220441044d18e7e220a265c4cb00d21342895c4930ae1448e2ca86dd0c9a448a894c3170715446e15182e4a213204c26d83ab0e8a1fe427851038b3616da5a9c6fd0cde104c39286bb0a7d1c8688d8ced16a633ac390881b0e821eec881472199da446c6608b5319d61c0c37e912922121c82894c4db22514426676911b19822d4c67587030dfa18a432f8c5d081e150c0a58151182a44241a847cb91160e343a1c7430f95440e4448ced22063302892c3ff0ddd440e38186fd0e521cac35e8615226a3054881912b224944d60a8833aa25b4434410512b8dfa44aa894c54f19823174207853e8e3b1c0c38e5127822206625a9c6fd16a63054893874510e21b5c1ad870ea24f1bf43d9887f0e521cac35e861522520cea5a9c6fd16a6449c438874510fe44ae39486e506ea2eea893c6fd22162baa88cc6d90ca244625a9c23b16a544661b4870c96a71c1c37e834d05520a8c8818bbb16a6220c37286d90e7e205488c8cc0a2370d54676911b0e061c1c6758cc1182a0544896511b99da1bf48938c1522561d14438836f19d60d5488d8710a25721fc4098ced224e305437e87290e56440c35d86e50c262eec11d837506a6052c895512786aa1bf48938ceb226a21c43a287b310fe1ca439586bd0c2a0cca89ac3550dfa44cc441873f0f6a1c3c35b833304662baa899c6fd226544b637e912d0e8a21c488f87b50e7e220c899c7290e561ac4303870ca23f0cd435b911ea263220c897c8750f6944b637e87b310fe0cd435e8728a24f1bf489387b50f761cfc3a0888310361bf4394872b0d76184c894912b8a8e3302894c1511981449e1aa837115d62d4c11982970665449611d834ca247073c2d75121892615aa88fc3370c1a1c3288ec6fd102620543a2873f10e2220c38586070e49446637e911910fe1d14438870b2237194457551198e0e1bf439291030c26150c0a5823b06a5445e30f8883222b21d442351138dfe4412888c6ff02a20cda887c7c1221b220443f510b8ca20d9c38851098dfe33b42079103220f220c39f8815220b136c29f510385522eec880c6e50e5143fe3a08888a1fb167433e81ff0bb543ee20683c108cd43e6032806b0521) (ReplayFast.packedGroup 6 0x1b54324859505c60b840e483550b521c34407c83110d621da3f8c70706e60e046f347559c1a4a1c6c180c50de638541f781330ad212a43f987f110d221bc40787550a6213e46ab83d9072e37dc01783ab09da350c70e917d02fe03346878d2d00ea025a6abc4f90e0a18dc3168e0109f6355c710813b00e2033424485649bdb4a4c6f086030c5a36343558da10f6a249c94385f30d0a11847068d83018a4aa43798e15026615a495583db2546033403883271bd94aae7068e1507de118436484f90a62203c43487f309564aac951851d019a4ab609d8070a557109c1eb80ed003e37dc2158d0f01a60282954d2a90a6e01c406692a30a163882954c4610e0a0f6c95180cd00e2388429d855aa54f0c9c0385287a4c63894379476d90da1db26f6c7050e0e15941be8deca20f14ec0384e25828a441a493c62d0c9218dc02180490912249c3768e2525464a1a42fc87510be1b12951ce0d1c02118c69652878d920114024851d136a385427d8e009c4b01146ab49278c6e010c31680490912011c02287050d960c3c4938d571c4a0bac6e74e25808e36aa493c927123e472c4a54d8d9b42378494992a3250e1bcc35185f30c06168c70a8e2500e245f41938d431b1a080401283b509da37da3b2c86f0ec94a8e26492a2a54b014404a929ba5161d22943c6a30dda4a1c06c92659b9e49946e152878dda1a8c3018dcf1b863894038814724cb0e146c14e258c5a010c31c929a8f6b378430192930e0a18e431687b50d563894379929d25424a8c038853724ca4a1a951c4c5250d4a8629d929f899201c294ec0432537011c13b52998dc21ba45e2528985e2221493ac86b0f5938966f087b50c064a4c93a8e2525114a562a8818ea4eb18b43da86ab019e18e46f9927505fa09da944c6390c5a01c48b9804304ed49be36e926990d6218436247a190ea1e82712c32724e91d76436875c9b1b1c1431c862d0e0e2d561be82748f6b37842f986030bba368494986a31c4a1bcc9379269065604ec19385a303ce2d546f982650f692d56383837315da305c6c68b548f6b165437c86c90c6e18b4383929525321ed494452958dc219ac94a851ca5331b843358489252b0eec396883b0b8d4a26383837317e62cd45648d8d86ae36323dac6e10cd61cb4443888310b221d441e87b524422f9455e8b8f24e708cc1ac919ca4d3180c2f986f324de1a8c2ee85950df21b2431b862d051e49cc038916b04ca0114524851d091219ac370926913c549be3828a630e0e307c2d1828f00e22bd4195835906e6079c5ae8d8d839e3632712cde10c063894949870514c64a24710926f00e214dc94a52978dce13f440485c6a52b1c142af526f9c4a1c1494492931bc2180c531806524de14f2712d2891c4949a6396926913954a363f8928b90de1d52712ce25140e4a2a712cde10be618b431b86f90d463894945d2931bc2388430187050abe49be29b828f00e1498e0a3910781ae01c2712c04300922924244866b0dc2441c4e54de19b424a4c363862d0d4e1a94378926f044e036c9318e2500e245cc02485d51bc22922931d2631c4b00d401b8e251b3a16946fb526381b61bc4113827f24de01c48b9862d0d8e175402486d50c921bc418a86f90e0e37844b5835b071247bc3864de19c4a36ac2e18e009b434a4c363862d24c64a2c94685fb0d4e1a942db86f1044e036c01b807122e636843838de71baf0d9c1ad88a09b4318b436385d500921c1c52489791b420d644674da19bc236842e18dd6a52718b430086a52523100c377528f81b201c2946d2630e0e4a346f3836706b62a5a946d2630e0e304457383591bcd4a2e931870724de379c94586f31b9e051c1c08d82a51717ec195928b18220d5c5a7528b865617ec942c36506b62c2a937c6ef02921bc2931d2631b0605ec70e5265a4ca3882931d26f0de218043799263251614cc942528b8a7a4a2670e85751c414a1670e8e210a7a05bc28692839ace06446ab5263a4de1bc430086f324c61a1402f853b0a6e050c6a1802b25064a1425792878aa23872942c70525094a0e3828e0d018a38749418461250b156c71052839c1a18dc2a8816f084e060c6b38d0f08b201dc1da8097072e1d54700886f07c61fc42535281874a13c293fc9f113de01c293eca11142601c293dc7830e9149e689787aaa4ef1d2c43487f2a4eb459c6f952738c7218b48b98071008609f28b3c70522cd1e164348784a4e328e451d8070a4c71c1c9318372a4df37cc382870706fa0c8c1b9526d819e01c2883c413220e1cb2935d10f071149a644392412441499e0a4807090371b8c26e8541103620ac3dd8889066e18543965265895e156a931c6c70bf61bc416c85b8a4c3049c09a84fea4bf444c36b860b0e15497619b92550a8d496e189830b01de04ec08d525985620abc8e251d58e0a1a048ea52578dfe0a6c0a891350a8249563de87cd1039494e38286790e6549463809100a49f15c489bd1371025488e3759222a49b035c0d9524b8222205c281924990d6201a923c82b0fdd49160a4822701b601c2921c7cd0f79490642c883ca47f0f4c2e9523d90fe1ecc91dc6fd0e4e1af4199523990e2220443f8724a46f208c2b75235a27621c28cec70123394536380815122220cd430e914ca467137429f52318e0205442a1522f81b613540378290a45b)) (q (ReplayFast.packedGroup 6 0x1fb642c87eca2a31f0c1c6501d83520e2a781c00b0022155c2a584249b1f00cc018800d0016056c0c24861a2a21eca425c87d0e860e2241ec6fb23be1c32388c5070da515ce237800b00224742176c2ed0d9e1c442f98a450bba00dc3898a33006600d4465857312821ba430d890705ca0b8c37684e906d625d2274c6db0c9a1654380927305361ecc3db888110d620b443085a70d8a13ac2748d3c8c37073c4254573919600d493b8907039e0d8c6c5837306ea363a176c0370e2628cc465867705da1c442f98a45006a1afc41e8f03120e15cc30d897506b240740bd90229e07232c32685dd0b2a1b7442585a9128220b48e9888114be21fc8ee483d919619dc17687110be6291401b871314661afc0e7890724ee25042b9861b12ea49cc3de87cd111648a230dc23b0546186c8c445738e2217cc5229277128200dc3898a331196193433b82ed0342165435f91db12ea49cc3d987bd11021f34410888b1e061bcc41e85730d553c0e46592771282476c4ba92730f6e21ac43087b3110220b41ac829b0e021c442f98a450dd200dc3898a330c9a177401986bf0dda3c0a6c6c2b30da5186e0b0835285db00d41769025006e1c4c51987110bba232c176861b12820174030805f0be6018c8ab864d0cee165435f92a30d5636344ba92730f66220441686db0b514a8e01b871314661c442ee88cb05da186c4a0884b120e19342f98a450b2a1afc41e91db806600d46d0c2a306d60b92425c64d0b2a1b741b18295062e16a41628833906621643d2461b85da19dc38880370e2628cc02e800b00a61afc30d827f0d56368411d83750c7a212c13c4da1919600d44ba835924ee0dcc80f461b919619342ee859524ee241c36e83630b5220b4418888110d6204c3ca8253045e186c30e823312ea0aa41ba83530da6052c26b854714050bb646586770e2217cc52280370e2628cc02f805d006600d403080630d7e073c48392771282455c17686ab23b60b8c15186f312ea49cc3d987bd11021f34410888b1b4215ca914c733245115ce291849123ba297c908857b0ae6286a6d0cda12453477452f4da1a42215ec6d051db9196073c48392771282177437686e91196073c483864d006636344ba870106b20a6c93987b30f6e2204435882d10c23c0e2ca86db0b4e1b1426b84eb09d21b4c1668f029b1b01740058053047609dc31e884b88e202c2176c7110be6291401b87131466232c0e7890724ee2504374864d0cee165401980350d7e1a8c17682e3054625d438092730f7a1f34445883d0e66476c52f483d919625044ba92730f7a1f3440e87b910b2212c11987010cee097431e837d0816484430f866d13921564501923313c10bb60e7890724ee29142ee83150dda1b6c4a081cf120e19342ca92291b1a3fb413f894100be0034029825d0c7a046420582ed12ea08cc1ac919d1a720e1a176c6e9006600c401a82a323aa0b943698a5f06aa135c37e866b070e1f1c3e2885910d620f442588610b92187c362824505da38d2914c6e90c9a16542d3882d11021ecc43f927312ea47549148a5ea5370a5418b82eea52718c43554d8d8352286c2c9854b1b19450e8a186c4a4f7154c2c85277806600d4882c2a106460b8a388c711006a366c38880370e2628cc6fa85a51c45369e1028da69c2b4a6c0284e0d84be09941a94df780a24a6c04d4ded8cea12dc3524de18756409a6d0c1a91435364e33987329b1b0eac4d3499b8ce21752388c0370e2628cc02f805d001a014c03086bf0e22297c90886730dde1bc435287330af6286c0d981a906f625041968119133604444f0918114060a8c26d897524ae08cc4654d39a2761f024cdc035006e3d0479b85a51e591c4601b871314661c444e486750d4a1244257899a9a1f204c44088210ad5266e4d3864b0dfa0eac501840f220a249e8cb842c8eab14cc37747118e22286c33786fd124e19c452286e10e5a221443588070dde14cc3aa899a924f1c4450d866f0d4a124426089a7081a249c23387eb10d6201c377899b8a4614cc4f086e32331249e1dd86ef0ba614cc522875587822782388c4610ace19dc352805d00c61c4426647138b361c4a388c4af0e461c42389c5fb0b6d1c4650d805f00ba06cc37cc5610d9706a480546bf8e0e1be43828da11bc217cc3aa87110e261b2c25786be8e2700c401b863708b2249c4d347118eaa00c401b8de10be617746d087050df218dc38386490daa1c4422c8713124e47844cd47138daa19242ca897d135e0d6c1d58713101e169a388cda10c921d5401880351bc21a8c36584af1a1e25343884d0f806200d4382894d11a51c4645591cb11651afe5018a5f12ea291446589c904661b84335864d08261afc43a88830e591b2e2f985950e0a1be438387110c961b2c5018a5f12ea2914465840f046619ac30f884b10b2206420791048d9717743654d0390b220ca4a6cdc31b3a092c6874711935e266c4a689a7114a1b8433583610e211b2e36a8649006600c401a80370b2a1be436583ab0b4e340c69c8d93106221ac43b871306aa093c16182e51125249e7068df70856343a3f8c66b0b8d1d2e434874b00a112a625487b5a4ee01423aacded25263784301862d1b1a1aac6d087b5124e4a1c2f985dd0df21b2c3428d830eaa1bb414780710286355c3f88dce9c03014493d81d09aaf) (q (ReplayFast.packedGroup 6 0x4b52967c6fb259d4ae637d92b89e2700d478947138caa1c4a97bc36125eb05448a791109c9709341248e4aa5e7165c379852309b24a5a39cc73900114bc6442880790d6201c8cc52ef8dee1c1439892ed8afa14f2975c3e309514ba60c98ea68117022c31e52e780a204043b28748a5cb3b540c98fc2a5c70f642cf839f0da54b8636980f925b5090631a8241047e1b4c96fc4e309ca009a96ecfe5212e15a484e52db8c6a18cc04891baa5b33f94837838520a14b5e1d084250036139a87fc18f0312020405047ef8cd61722396c6fd0cde11a439690ff0fdd4b56067847125a511b6236839d873a0f5a969c08b01614b4611d837504f14abe2ce81ff255d4b3e37f870117fd4b362cd85b90de2088c8c152c98bf61bba963c34b0c794afe32681cf04a54ae637f86fd199548fe33a859d0be648fa915d22b2567012428f52a98b2a165c670527da10e0e148054ca78dc21b8c6534f8f864e3e3a2dbd1250b6d49e608a901aa457147c28d839f07ad46561ce91950ac9485e2c991078a72441a900c13d02761bca8cac5370a39460e37786f102920cb28abc6752153106c245501b8a6e147a7c7c32500e13ba630183250de139c67758e7108c63ba2789c059002e078a787cf131ce6118c7874f03808a011c1894e959d2a3cdc0cb8f889b433e3c79e81971d31255633a84af0d5521fe33a84bb0d5521ce33a8601096a1a92430d22b10e5204e37d91568f67485c3d947278a121bca386c595105a1e7c2d482c50bba174618a86f08ae71b5432485478df61c32176c59d255d096e80d867705da1bec01b87130d7e151c39585731026259447a88bf046649dc49786e5233a1ef43e6888b23ba1c9c514866f0b3a17cc2ea91df137a1a942e9825b08da1742409c2ed0ae6151c39586fb006e1c4c32486d50e1a21c4440881324ee21fc39586fb0c921b54386887111021ecc01a8037107a409443085f3215121fe39586fb0e1a21c444087b3006e1c4c41e902310c31cac95c88c324e625a2409c87f05da15cc2a3872b20360dcc900908a8ae70bb42a3872b20361bec01b871300be0174018803500c2018c35f886124ee204c908857312ca24bc45f92730f661ef444087cd0f8220748ca927d036625522b9c2ed0a8e1afc01b87132036218493b872b0df6017c02e8031006a192436a85730ace06cc386887110e6220443a87b30f8636844aa889d05360cd40a888b29b4300c401a889712ab06a4963838d04963922395c36706b622722b9c2ed0a8e1afc01b87132036218493b88131b26484433b86fb0e5615cc12e86ab001a002c0ad89551b4222ea4aac0330062460c3d6c577030d15ce17685470d7e00dc389901b10c249dc40992110cee1eb4367863d0df649dc39589550ae6368695489e892ab15cc45d47ad8df649dc395800d00be014c08c8033006a0b8c18a8da10f5a4aa42aa85570ae618f493c859d00a6004403183d512d225544a883c1022235322b9c5570062002c00880370ae61094781845ea553258493cd27302a2453a3d6c9e912b6155414d927313aa1edc375811110d61eb41784da1913a22ec14d8555115e22cc375811102a20bc493c83348e57245444b8929046615542ab8921123a1cac49248138df600dc389897d1472234c4a3835b0c921b5440948618cee1bec47a88dd1126243c32486d506b6474c46c881390c249ca395c41302a2137492e4547a3b60bb435f901b23aa368411d92bf0df600dc38988f50daa19243868871110221fc40992012552151c309872aa553017c03082a9065a1bc48ee85f311f5151e1a9814b11d61ca435d8546a403477447d90238b3a4aca80dc2b505da0d9480d902306e63792811d01b0b3a0bb41b286d9056a00dc389805f00c247548118375065a4b3a811d01b23aa18cc31a86cf0b3a0bb41b286d9006e1c4c01886bf069a0d4c0b7845d2046264c51c8a290c9e20f280dc2ed06ca0ad402f80610d7e406c1b99201065a4b32900c3650cee474c900908aa5471e943cbc8590f2d48061b286d9006e1c4c95992a906ca1b6401a8649240220f480f81cf1185480601a92a311a5406e17682b500be0184900832d25a2017c15a8061065a00dc389901b125e0c5c83b501ba3aa017c15a8061065a0bb401b871325921bc42f9901aa593017c15a8061065a4b22968c37906ca1b6401b871325664b3e96792a994724aa445f52cfa0364b22959c6770be6175413091dea0371b643248365107a00d4461901b25654b3601980352597407c78382c120dd4b2601a894711a6406e18b81cf2035480611d82ed06ca1b6433b80370e261afc8e982a906ea0d341a9816f204628e445f8651107a28a42f99200a58b00c401b92c4a58f06a47e450238c920d9436c8035006e408c41e90252152073c2f988c2a04700d446981cf20454b16260845ea58706a46c052c18826444a95fc35506ce4aec44952bd806600d469b8d8b0582371295dc033006a446a95cc92f0daa4aca6d0c033006a368448752b78cea12dc24652b5a21e0e2a959c92f12664ac6324883c8e1f1bec38752af8be6266a955c65110794aa6328883d1451465602f805d00c2018c2aa855724fe275c4de815123294a8e0e7901ea47b19d425b86aaa4530d9441e51df8be619c435351d186ee364a8c8c4dd0a81455e3869191247942a685e85a52151) (ReplayFast.packedGroup 6 0x2eb48db8bbb171a0f6c1e081a90a4a3fe40a390d6877f0eac29284d90db613c211bc3a507562ed4087c65b220501f62308bbb0dce01ac49b893b23aa1bc43798ba516da181429184dd02a206a48a5854106aa205c40e91fb24921df4921882109fa48640cd91110ada0efc08780bb00fa029c11b873b0ebd483690691b6a5df044c3b6873ca41b14dc37951b797764bbc8db933f17864bcc5cd920d0d062e948ee8883238e13749a183bb22fe4d228dbd2ef17762e949a28bc325e646dc5cd51918cb6464438c51b7a3ba220c8e386e10b2e46dc9abcbc126ab21740a88b6d26a70dbc9a8c54d0e39497632f8718a36f220c90491c724ba22128cac41309b645fc2a28b7d02a246548db5345a5de2eec2ab855526894d3e0439226a69b021c058534b8466447a9a4cb7d268f12b420d8484a4bb137437d86d724d20a4c889885d0c16052c0a8854716da0d5492e8350a6871b9c4438885248249249a187f0a68b2e6c5c683c10cda1b9c5d2856509ba104c8ea8b6d02a2151440c8817248249242e3934389fa177429186f6a5e74bfc977d2ef25e62eb29a0c883110348248e38880a5e72eec979933f8d021cc2906cb8d17762e6c1ed920ca5df4bbc29e86f2a67b44dc2b7533b90ae2a1a92ec23b24ba2a1a99cd1d5174a2db426e815106b615048a7919310e94bbe9778bad17761564979cbc323ba22243a092f2a66f054432f8b6d06de1c6a99ac5a7266713c4998c7ff10694bbe9778560a65f193c38552f38de6148c98552efa6562eec5c68b9b07820f6c340866d175a06a47fc92ef0bba4bca995cbad03524caa996d1930e1d4cae97591fb10424ca62b793278a461bca435c49310d54c9632793132647464c3855321832615c298fc54f0cbe1c7a98ec7410ad54c6e26593198cbe4c5e2a78718a62b17fc378531389ba4c46207853ea61f19fc2ab8730a61b3f040c88f7ea5d71564975530b835215ba984c22103cd4c1e1148604a60b104c29f530389e24c063fd8816a5ff14cc37952fd8046046297bc0ef02314bae5c692c117494a8628f851909ca046294bc6db24bf0eac2d3525d86c22db292dc22103bd48ce33f8730a4431fac92484fca42748248e388811749121e3178486a3a70e5c1ec51d18bba1bc28cac36f16d946462a48b7d174a45fe20791128e1b1b74386515f8842465289ac04125d537de0148df69aaf1bec6ab511f8e024972885c6fb2289440611992f6a1f7165c94b4e25898e4a82706cf0324b5206e380881a91031bec92f48758df6447a2dbc59b0b6d21be373922090db1c0489a486b8cda43ea3f7c5970fdd21a638291d090cf1c148e948658e0e38323f8c5970fe1218e1138e2490bb1bf48c848598dfe48ca42bc6fb2215213e37e9100909314148bf48418446457a417c0d30521172e2cb85ca866f1c0419b45a78b2a169a080c02b0201171e2cb85c683ab00b40ea41d3805a074a0e8c02d03a10eb601783ac813300a404c40958052025204bc029012d026e014809a822700f408940a78076029a0f7c03f03dd07b601f81ec83af00b40eb41f1807e07c21e2c04107890f0e02083c28e531bf439445c98b2e17223c9c8750f251f7e43a87de905721d4417474f91021d3a0dec8810379200e44088028f0f213c3c34759909e1d623fac84f10811f5e42787f4801321a400447d190d21f423c6c8690f191dc643487708ecf21a43b347cd90d21f5a3d4c7cd0f511e6e3e6879a8efb1f343be480b9056202a3ffc82b0ffd1f9641587e48ef720ac3bd484390b2484a418c85910ad1e8e43587a28ff721ac3fd47f790d620c23dfc7bf0fed1f6e3df87da903f207c421479d903e1e723c7c81f0f1d1e2640f87888e7721bc39d47cf90de1f3a39cc86d0e711e2e436878a8d8b219c362477f90ca1b123a8c8630d891d3e42e86c48c3f212430f41bd8efe06f2028c75100a11d263a780508e8f1d24028473d8e8e0142004c73d00111cee39d80088f7b1ef43e6888b0e494bee0a883350d861bf419b861d0d7a18543928815910621d440a8544a3e71bf48f943338e020cca19dc70106750cd6380833486731c0419c470b8df61c2a2a1c6ff0a8514fe37f853e8a831bfc2a045458dfe15122d4c5950b5116b62ca85ac8b5716542d545af8b2a16ba1cec049073911b6024846ca5a7010c969519b808a466a6c9c7051b25489e0219226933716744cd5157895e455a4aac65912a94b1632c92c48d7f1c0c35f52118e0a48428c7c047231d4636019918c81db012407651ed808a47b28dbc703236d4be633791b8a3131c1c8c4517b843245ea8b7c21f22dd0806023820087b301241ec43dd80920f721ebc04907ad0f5602483d487b701241ed47358e0a1cd2399c7050e651cc638287308e6f1c1439b41e1806a07821a9c70706a5071e2d081c68747167c1d145db8b3a176a08dc04502350476022811c82430114090411f808a047a058c0430161028601880a0820f00cc0834119808a04622dcc59b0b7116ee2cd85ba8bb316742ec45d78b3a175a2eac59d0ba9174e2ce85d283bf00d40ef41e7806a079a0f1c03503c5079601a81e4876700dc1d943b1806e0ec21dbc037076d0ed601b83b4877300dc1dc434d8e0e0d321a7c707069d0d463838350a2331bec88c45bd8b3616f238fc7030e3d1c6e381871a8e331c0c38c52d58086)))) (q (q (ReplayFast.packedGroup 6 0x1c929e5c3d309094d165d2916521e601f49a2867b277a2f0c9d68bc10a9e2df48bf88191a064a5c37886ef0ba605241fc83d30a794a5e2f892970c962ed29d6c4db275e4eb43718bb517364f262f893c787a64e7a9a2cbad277a2f0c5c693450826136c29f91fb10424c645e093ad26162ed429193c58be21bba9e1c3ab08594f0636993bf87360ec29dec6790e614d564419209269719441b38546a47348e43855165a69645942ab8bc3174a154c5cd84dd0dc64ebc5e09355277747349dcc8890e514ede36f9268a75f1b5c88ec881223a14fc44193aea76b44c439451e5a3ca13fa9d9c70b0c0e1c929d8d10d0a7e4ebe3098724a69701f48b2867b175a2e949a5855f07a6174c2ee8bc30be22ed436d93ad17824c645be917f0756192c40c8d030b4d4eb636d84db11021924441870b10e247ec29f93578c2647e29a5c559173614949a593ad17814d2e26d935706aa4c641b78b7d16da2a1c207815126954eb62ac937917354a5e2ee85f1252e2ed29d5c5dd0ddd4ea62ee83bb0ba54e9e2f8939ea74b47342a053a3a346151a9d0c871221a47e29cfc67d0ba54e760e181dea7371ffc43d5399819e09e29cbc39707a94e569978493263b4c7443d5393832213fa9c8d23506694e1e9c3887aa71b124c20693598c96149436d84d9075613c421687e30ff94bae2fb92eb0ddd4ce6405877e8a93152492e52eb8cf20fe420385d2a2cb01f49c68565174a2e6c26e92eb171a4d648b2933917694e3e0d88592a673104c36d9339178219249919112a6b314e42fb86eea6731b6c8ca88191a064d6437785dd26721c642a4925f16f94d6636d85230aea1c6432f933916fa17749ac51658cf217c437885d30baa08741ea839f072e45942dd82cf23054e369758b8d0aaa2f0c9798ba4a70b47349bac88923f14bce33792f323f14d0e0c88f60a657153438c4ff99ffe3fe42318e9ea5d72e342b0855d00fa2eb45d2841326564d0c5e086ef0de617742f88315176a06a49758819103a340c3a1933926bf0e2c1aa871aa68701f49a1851126bd4dc643d870aa6bf1c1437f859d0dde1b4c2f8937105262ed42ca86490daa1c2c43b84db24d14d0e03e86790ba617c45da86490daa1c2c43891fb25d54cae03e86790a16174c376932aa6731b6c99c4bbb89da3c6a49bd1c70a7d06ee36b932e80fb2e9449b81bb00fa2eec919934317862e6c9af91dca68701b429a919187924a8249bcba5171a06ec5dd933f26862f0a0ddcbbb03762f0449b8b9b23224dd42ab8bc3174a477444191c726a94dd65dd9191126e4e345cd535b8cb61c628c8c93703762f048c8807ca66f0dbc1be5191975a2e6c5d29375242524de0dd8bc1177646442a98555171a2f0c5d291dd126e220a8c8c1bb17822eec8c8855917862e948ee8883238e136c8bf8541266e2df28c8c1bb178201f429a86ef0bfa2ed436d85dd0ac24bac40c8d0323224ce631f865f0b4e0eac5be5191974a484c5d6806f00da01a438d81b325864d6a0ddd38517364ce45dd81bb23222f0a9c6c1bb0ac94e2e8028ff909f63d0a99ccbbb175a4e145cd852526722f0c9c4d1dd11124e1e3a0930aa70b01f45dd86d7270a1c2c43891fb221a4bac8ee8bc2a70b18fc3248bb50b6f17f42db53838dfa0a5c392938190be220a9bac4dd00de01b4292935706aa0cb41b68b6d150e0544119854124aa44429abd14b0e362ed432f86db16fa4cee1d59302a4271bc420386f280fb4d5c5dd807d17364dd45e191dd1106471c9098bc126aa2e92909cbbb2323484c8ee407da6ae4cec03e8bbb0a664cfc5e191dd1106471c9098bc123224df4377537f827604629bad33b267d4d7e44191c726824c4c9ba8bc0a6af2eb499d807d267e4d7c5e1534596fa2eb45c684cb092643a299dd33b17764d145cd81bb178647745d28883238e2f0c5cd93572427484c44141bb8aae2e940dd8b8ca68b2eec2a98555268a2e329bec22b0c094cee03e933b17862eb49afcba5177647744458743110619ac37e83150b2e06a41c7838b06aa4d045e0871b0c7e197c5be8a87081e090c88a533b974a4cec5cd8bad00fa4d7c0a2814903524dee2929004a6bf2eb499d8b9b26f22f0429e935ea6f306a49bbc525246f220491b533b975a15645c6933b178206a497591fb104215c42499375a6322df29b9c36b06a14cee97591cd10f64cea9b8c6bb0d6214fc8e6887b0e1619445435247a1f224ee113832c837719b42cb86e7078220fc43785dd09ba06ec5e086ef0a4613f44028937a38e46520ddc937127606ea41fc41309ba20e441f91c7248e202c2a2846b032e140a0ddc3c10cda104c26e86ff0dce165c36b91131032205c3f69241249249a4235846710de173427e80a507e2082c0dd852926df1d243c781eca6db471c889536b89fa4da69248816a6cf08ec1a65365a36e150a9b1c7bd25f54d860a88f8ca6bf01f4377822b0c0a452c1b8832ca6bb073c386535b86aa1c0c5c68413065a0db41668b6d0da62a1c0a8823309ae447a93ed27d20d1497e325925ea6b308dc981d30322fd4d2644191c722fd4d165e18ba526874774979c883241b471c96051b7a326151a86bc6510a8d1d7e2a5859280fb01f48db853b0de501f68db8bad241a2e6c03e852521e2051c365407da41a157c3af920d17362eb48db933900fa2f023afd20d1736) (q (ReplayFast.packedGroup 6 0x4c0c215856ca787207492188190fc6340c8a593ed27ae4f0c38d5425852e0d5c19a53c395ba2ab457284db081e1b6c99d93c30a4a156456353c38c7e2b745568abb15ca124c9e153ed97a6303c26d93eca843301c26594851f15268e1a7854d1345504e1ba9498a81f103c21849a3a3aa0d3c381855f0a9e0dbca099479287e052ca07807d05520d4431a86d309ae14fc20789a3134250d2a07d43f029645fc4d189a1281e5082a09d1cd11122064681836f0a9e452ca3a884f2855503e151943489fb1ca435d84fca80304443759490a7db192ca39434f869e5004a0794251836205c40e815124ea490c9f6946d19e14fb62aa855719523224209941302a20a6c08886eb066a4fb41c082f0a81f50048ea8cf1281e50ae03e942385520dd4a46540fa8020d3ca1186e5277550061a79401284a20748e6924310f6503ca448c1d28561adc9f8c15127e150ae1ad945d2221503e1a79401284a205c92492750aea15542ab940f2827219c03e540fa86e2fc45f184dd02221bac28183bb0782305433c85db03d251041795401869e50042a5944f29124734a0791cb22fe30ac11b85530dc630e2a00c723285651229fac0ef02350d3ea0093f5069e306c0a892310a82187430984130d761b0c26e833b191232a4921855911161c94678434fa7ea336c0d4940128260aa426d854102960d3aa09d3f528aa15842af807d19e2336c3838a5314a21bfc2a8841b09b6504c27e8b5902960a8c1b59434a8ab50ac9fa8cdb0352500403e92c119121564654852502221bac90c88038ade200c41053f5a80252549fa855f0ac25154a34807ca8ab50dca498c1ca7eb5254a00943f02a2301c0d4945526ee4fd2a4ad401292a525ca1f814b293606a466e8add10ae21c4a4fd10d0e5247e4a4ec6bb0c2614faa4dc2a9069f0dd47f6817b069d525ea4a8377292e0aa40a5949984760d4aa4bd401287d525603e944929271b9411b5491862e0a54178548d847650a2a1bc151286d50068e6948d2801523e1919466a91b2224391855f0ac252248ee884f19d6522e8fa807ca913222443d91f90e52181c358870aa90f044417853f186b64fc2a42cbe309262f4aa41c3770e6552063188352a80347ec41091cd10f650046788cdd0dae06a4387856f06b60d942918c1d16b6517ca245401a3aa500243ac35b10e95006433807d103a490ca008c1b24e62bc2a00c6d7280150de1ad9436a803473443d870b2696500454d547f85521b4aa3ec523275551ee1d285bca8db20748e69243111251b2a29c4db22fe514c2a0547598ca339c3259474a8431bfca105479a2fe153c6325477839e1b742d4547598ca339c26d94738db64cec1d585232756169aa12c4db0a8214fc0a8840f284951a6a39921f02a222044419468a8e73074a38c151287d508ea118ca90aa64b04644546f82a251b68fc946b8e52185435e833aa8d330748ee91f50e41519e15082e0a8cb47cc5f154638dae1c3a433c68110cd51863068338a8bf0c8c379545d8c1a151aa2dc2a106460b7aa2cc0bd0135515e0a88338a8ab50fc0a892c117c5514e0a88bd2a8a3073c162542b86ee0aa4a158732a7db4fb42a15449a3aa51242a5944fa7b23192a26c3ab0b5d512e1b582a3232951268ea807d0ac233740d4855f14b6295c38385511102106c3bb87c3104644a42b88b5b09220dac151824106a2052c0b1868303363604051916d0911511e36b870aa81f193ca07544586d64622a04c36b2811510e1518241231144a61b29128a8830c54379543f89b61502a1ec3450da550ee7f683411f29505614d9414a7db4fb40cc54398e16468c394543785364fc2a1ac24106a150ce256943188364f2e33d93caa85f1974881542d8c2e14faa15c63128530d4c0b7834ca84f01fc01354258a962f4aa11c4dd0a7e103c2a58c62a843504c590541f852a1b64a05541d8cde4522a0dc64f236d506608883c10a05505e09b8118a82b20748e69243111221b430a9148a39f054492b85410c2a473aa09c4db0dca0a5436f94110a7e184c30b9381229150463728817239a49a4444860f2291503e3288aaca81b0fc43da540b8b2e1ba4934540985460d3aa03c8290e515016226863ca807054419d861d24615006305860d0536054419d925524614ffe119836123394ff63a78870a4470a6c9115339a67213fa9fdc1110dd647a626c91e8a7f30444375852524314fde08886eb24314fd62ac8bf0a7e70a6c19a53f1a29e0cd29f7c13d023d4fb63be881ca7d71ea436253e9883615729f3c6810e654f9630e8544a7c7019426a53e185460b829efc4910ae13dd67ba81951d914f7609c8118a7b719741da53d98dae4cbc8c9917ea7af0d641198336a7ab1a0c31e53d38dc614949e8c729279f44b42b753cd86820df29d7c2a30da54eb636b8525268b1c3c94bc8610add465611d83508f6b1ed42535165910648243854b9b8c921b5438544fd8352150440e91cd23f61df44448821033647748fc857101461c84331849107a6122211bc4db275d01f65d28237178201f48b293bd178613f49d68b8c89fb4ef49798bc2846f4d1403e9165174a465433d854916fa136c8bf8819102e340c92492970dde08dc2e985230a660eec9818b9b0d6213f28cad3bd17862e34337854916fa465426d8819239a340c44492970dde08dc29193030d62) (ReplayFast.packedGroup 6 0x56ae366859d0b3e147428d847307ad56a66bd8e050ad2383aad3c3ab1be94cd632583ab266956966fa84ed1c25568e23c94beab4313742a0559f8b36167c1da559d8b3616749be93071bf9207e40f8748ab3716742cf850b07b156667098e0b0ad23602acbc5df1c4556561fe83b4ab27166c2ce805b00b21812a79c0d529e5564630086a4ab1f088c0f14e118dba16941624dfd9b0237341c28dbe9aa737f470884fb1aa55636115832cab17166c2ce958980da01ac3025587903a490c19a546190f221c4418913b28c21a32ac2c4050d46560e06d84d2ab0349ccabecd3907190c1e01e83071d0555ee310862904f134b61cb83b4860f00fc75180411d8234b4695957b027a143c1fc950d008a0c1c18086f10b9e4b8aabdd57b1d3e04e46968d2b2afa55fea858118aafb55ec74f8139007e3a8c0208ec11a5a34ac18483070602462c28a811aaaf700fc751957b06123ae2abdc0411d8234acabd8d2d2a16048428ac5150da555ee01f8ea32af601047608307038a55dc100557b8436087475383851d5d55e610e8200aaef173c37754c9a99204628c6c137231955d60df81de847f0abc11f834caae716f41129102aae3034c06d84588d371a8434d863caadf13742a24835875620d2ab6c22303cd55ae01081e2aad319c42f986a4aacf177430d55658cae558e1b6871aa837506c9895561a7461c92aafc1cf27d51abe26e955a8d5b1abc31086acaabb196426086a490df165c43751af877646baaadc70b23264c12aaccd0f2609555e9a591b3237d55561428dbea643126420986690c861c2c43c887110f61fb48fd874108d24c842a155538276047a8bbc3d30a31433e2ce91769777433c5dd90f0aaa30544795554fa21a4772aa6c5df0cca46faaa5c7250c2a0ccaaa4c28504a5551e154834ca37f191c8df5545885a124435255438bde19c4352475190861d429f5d4ad052a4faaaa0d3bf07620e5c28c553f9a06206241ac5a7085a1f963f28834a24b0ee42009124aa7b08940f3553b88020ee2a9cc667297154de0a881111e5554d635b86b10d6a49d492482f109fe4c9e18a9326aa6734e41c455318e0a54be15086d2aa5b0a141c4552b84660ccaa94c82b10a5549e0a3952581b206caa91c2a702060b82a90c5df0b4d547e084830ca30f0c8c8c3551d8db20d7c2a3551ba3621c92a21c70728855466a85813d0236466ca8bc5092a2b0c1436955138c06096c038551189961354067848eaa1f0b040e8550d823a542e07980f10da5542633e8274a99b04f4a6655078bb6181222fc45f0c4e115a21fc453087e18f2a82c2af047e0d428bac3b5076219748ba55038052030439e55018c5218ec22d54ff880a1354a7ec69d0d2e18f23cec2dd020d12363ed8774890f121c246428b8e921e7414554fb8ad243c2948c405252153e60d49004a9ef06a47ff54f581b61352a79c44909a953c606a84d2a9df01bc035853ca9db051c0d954eba12e0dfc84054e38ace538aa74c757012d539e1fd83daa15319fc85454e58c4218bc22d54e380da06caa70c68b21ed537e037806709a553762ef83aca9b70f9c3a554d98c861b641b28546a9af0a8418554d58cfa07fc2ea54d38872112c31e54a38192528aa68c0f50da5533e2c0853c800304040008094a99b143c08d54cb85f61b4aa64c3070da51e263c4875aa98f16d41da54c588e6145c1ea476b8f121daaa61c39723a617c41da54c180ea029aa5fc07f019202c291dd10d227648eaa5ec7c30f8244bc886923aa9771b3c18754b98e0252dc42187b9110e48eaa5bc6b90d8252d639294b3a2620ccaa58c22103c552be11181e0a95b0a5418b82c4a957035c8ad4847806e211aa54c5b50771529e588835914e552961b183571539528e03f80a0a943139c369547f86b651faa4dc3671521525e40785a6a92b1af4199548d85fa266aa45c2ff023d17b63a4881f0bd9474e1fa91d2a90306dc0e8547f86b22b22a3cc36706b60d945325475806e00c422c5473835247e4896d12d0ae10a66383947e83970a640e582c8a8270aa4a095469840209daa2ed44105e1515626c84f2a8a704e408f53c38cf6268e0fe85da869f0d3c8ea93c3198e15342a7836f229632cc4d18c45197606a444388890db6192c1d58d030e82169ca3e856ea7870d3c8ea8cc92786152c62286d70c9e1c2ca1c88710dc64434a2953c3869e47544d1888324124f0a3b7c1010eca1dbaa29d1f31926154c6394e93832e3a4a163c7a3058d513e1b682a30e3618a41a851e9852a502a401c525100647a29f6c31507154f0e42b8ad29dd708eca2249a39992157c2b091dd109e522c66044fd8dae435a23ec2a906ee5204a41434f869e268c2a79453069e15344d191cd111211f40a884fd0abe158460e91dd109e522c60a44fd869e15344d1847d02a2301c0d491fb104220643f18d030a9e2f4c207854d180e4fb48a5817b03022a6c32984fd0ab22fc471dc5250add13f65e98c07099652142b6842d09da3baa23ed1cd11122074921834f0a9a268c71d847d27ae51b4579447d8ac2157c6038c1d09fa213c8ee847d00fa43f460a4e3b869e153c2a689a31c764f0aa24c64b289950863ac87689c7747ec410881d24860d3c2a7854d134605bc1b8817b030638ec9eb942514e138ee6038bd3161e06a426d86df1c7650842ac8bf10a4a))) (q (ReplayFast.packedGroup 6 0xec23dfc0510f7e1292b6cc1911fa55b5e2f893a70b7216ec1fa83970cba0ec23d0c7a10f8517a61f885e8adab153438f56d38286041a1e8c04907a2009a808c36320215b4611096bead9f177c67756cd8c82177caa6952928ed54260ff9508ad97036c14843a18742139ab64c275244e09f28c2d18523361482b63c01f01615b16ab9806f0802077c2dc42558c8e0952b61c01f09cd5b0637f84db10bd5afe0668290aae716f4ab981de926f46e426e893711055af68df884510a15aee812824f1cbd5ae609d811aad6f08ec8c456b58aaa4cfab59c6e5221a44ec392861523395ac611c81f9038d5abe30a8724ad5b192436a85a8a2ab130c8aa56ab82060622b53d6a70a8d5a961ab86412d4a5aa63d9952aabbb199c1b182852bb95a9e91a919cad4b073c1199548ad470d6c2a3887122761b948ce86152ac15a3643886152d195a860a891f90e52185430986bb223d5a7e1fd83d4ad3b151cb4dd1a3109d5a663cd887cad2f1bdc2c386aca53f131c94f552b852e0d74a95477182461dc2a89c6012a2550d63839434a2bf0e848af51178dfa445ab48c6372d2145963219164a747190c9d1563b87ea58ea04cc205013157be0a095eea8231bf4a0842418e0e0902971c04925c51ef637287bcabc30d64af055fb8e0e57eaa5bc60f296d4c0e26d9302a6771b6c99d5681853654aaaebc1292d0111161fe8444a51f011494755b9825a575aa87c2052b71530e107950e8b331004a6141bd8b3206f2b42c0d32d09078e11281e2acb70dc4b2d5601826e5802af4c57b2bd1520610294808f3b05043ce54d78646535a437c66d10dd550e32a9542a98b0fdca6254c1816a5302b4ac22103c1522e09d948a8fdf1b843f747f18dc21fc2424c39b10910c1e01d83069a5b0fd4696569387fe567a9cbc3f5272d11b61fb846c8d7f189435f40ed87ea03b28bdc03522f51ef63de919ca22f165c88b91dcad235344047815aa2cb45948a45667854e599a92cd1c524b2055c1a853a3a7464522b47c7bb239a1512b46d13b06655a2e2a7935aad13495419c54b58c0e1834a5a568782ba059406e5267844e499ab42c22105210bbe42f87ab05dd58c61d8963107695a0e1f780c70e795a0627d80e5022559fe037806903c20074050567d807a04a43a5567ba20607823e6c06f00d219dc148400588c602ec3ab87530f9a1d741e18005014d59e60678479269959de33a86a92ceb189c24556738a66147ab38c683091152a620094a883c716d40f1566f8c6218ec247566d84da18f2222c03701aa11140388019076558de06a9636a28f08a48a3566b811e023431e566981b21352b33c2a5004d599623c80cf0999598e33a841b2cc3196431e565f8c9e103c216528f82724a3a9d7c707275d597615282a723c5596e2a7871eacb305640ab91baacaf196420d878922ad5956206842ca36746cc34956538a3e1c9c28c56518b3e1674366851904f70fdc1eb427384f618c4139564f8be25352b26cb8f0aae2ebab25c65b0e3d5926441912f27e5591e4459148a7b74f6c22d445788ae116c32e8d2cac8b46ec1cb86d3055e009ab21cd030b5d59061549366aa431904a9050e181964d3286ac84f224e1dec4444ec99d92438423190d4a023073c808563f8a2e046ab1ec13b05fe0462b1dd397072e45d2b1cd28b2c2158de22280a08bd3207c2f454d181ee5342b19c0752c6558d60358067036558ce05a8096ac6319742dc562f872a5832b16c1b703d958ae1fc8070ac5315fc0d956278e9a204429856258fb60142b11c68509954bb61fc81470a164bb2b10c757012e587e21383b0ac3b01dc0608e152c251236089848d0789463e8c785d2ac3710041da561987f60f62b0bc39707ea0ec2b0ac3ff0a79584e060842b012d584603b8096ac1f1564af2560d87c60f0ab05c22b00e158260a380cb0365581e2fd86550d4d5816a85811aac070fe41ea560181ce046aaffc2f70da557f6112916aa9b70104a6d55fb85464602afcc00d002a01c2afbc00b002601c2167c2cf0da557d6032806705ee0b3419655f3aa165752af8c399076557be08382d10da557b633d85d48107020c042863cabd71434af3477181c21d9c3b8810102260ad417482b2abd3100c09e850d0a79531e20094c6aaeb0864aba55e7827a4fd2238c47108f618f2af2c67f0e6d578e2ac9202abc308cc91d55df8ab248caaeec6e5062e49ac39255db8caa37b2aecc55102de452a3c4c25f04d218f204cc0990f125202aebc0e30582040212cc06500da134c32c84cc84a309443068258abab04f4286811a83df1e3c0f755d3804a078aae8c51301e6046aae7c47f25a5573624083d4a28301a48a055cb840a06dc0e955c98456088c2dc55c789024d32ae2c4d3099a196422e55c387ea12049cb514781b6451aaacc3232b1d36260228047297534d626d9558857b0af46c48dc5058634d2ae0c0b71a4556fe697812f1af156f621580c1013556ee15f812d020156d641888189b4f56d46d38d98ab730b0ca404d3d826604ac69e55b7817a52c603b80949a63166c2d094b0857b56dc69b82bd1a6156de15f82c11b1556d6108820b1b0938060db8e0080031d2c3a387570eca0002ad9c2dd2b1d56c601f803b1a31566e1fc959aab5f1a8c9be558f8b361684ac755ada2761e7a6b9c5a51ae53536020803d1a99) (q (ReplayFast.packedGroup 6 0x611600a9844b0730a6c37f9838b09703c40905235a46a0cca9d9c36127fe48d691a8546a4734ecc304860f24714e8e33393a2ab8b196401b80312f7e5712c24c3d10bb5611e321870ab08b015c0835843844e45f29fec59527fa2e6aa08d4110a8158961e783a2858f0b1c43b560dac4a5832c20c2330f7960fe26d84d9191d4ea6206868d2752119aa16c87710e249a48fd942cb07b542c09051658cce45929f2d3e50675494692897f1110a183c934581984660d84c0c923506655bee3808233081a5beac1dc29b0e02136cc1cc151306a1514c1bc61d0c2e450c43653b38df6217c934888310ee4ecac1ac29b02a25c4ac19c85d09a246e2c18c66723715fc637f8725110a5fc4441582fa2f60c3ac16c1cf28ee20cc16455ad852e08cc0e783392b5a0b22c15c3710e3d60a63238645154d609e9349825902e14fa980d3010a7d1d4637e85970cd61d42c11d13b105960861b8871aafa75f4c39941f983f20c2ac0fc3af074560760fc96c8b03719bc392572d8b2e5cb22e6c66b0b9960661b084fcb02f464ca1f58158312063cc09c08102b5604606580b0b01f314463f849519b55c9e1559726afa31364be8580dabc21e42c05c6570e31602633797e0b007194cc01580785a61b4a360d12f0d824452c02c03500660b92c01c66f081a52e2c00c66b222d4d269a48728afff470c8bf57fd89b65fee0a8946d0a81551632583ab081e19cc32b917f1032340c3f1954524bd5fe6a9d83b907fa1a92aa2c5dd2a895fde8e6917eafeb2b74b838c4eafe73c6487784ed21995fc693497efa38e50b2362c6fd0d895a8ea5a96a2afdb191c8d457eb877643f2bf4d3bb10b9552e26893048d8b52dc362926924862214aa554b78c3252dabf3c36b2c815f96bf28b4706c62b7abf2c36506ce29ba902c67724095f8e84e909109da3c1abf0c65106ce5582befc4012b3d5f768049085070a419abedc59708265cb2becd65712a95f5e1ac8adeafab1c143409204af9f197cbe757d38cfe157439a57d18b2a5cd2be7c54f2f9b0dbc38f57cb84665c3abe4d35b07690d1e1a3863caf8f17bc35457c589b24512ae2c063006e00c402e95c528e95f0e92a943eaf830a8c1b593669d6b3ad47ae81951fd15efe25797bd88361162b87c4132e1d5eee1fe83b8af730eac60156ef893219a4b77533da67a4b02bdbc36d2f395ed699e943eaf6706a41c657b1a9a259ac0ad57af90324b02bd6c36f2c814d9e1bc936686430a84082832105c15ea6bd4930aaf57208c8e3943eaf53208c8e39470af4f0ffc1dc484d909a5952413c831104d5e9632d85bcae0f08cc1ac9706af470544b764d0f8926343c8bf57a1806e00d42de579f83520e3ab81c59b2e055e761bc96b6ae074ebc15184e3286a5c0c0ac81db25bd5e6e9859799a26e45fabcbc5dd278d4cee26d933aaf2b1034b9757938bba2dc4a6a8c18af2344eca95578f8b2e19b42098842af1b045c27280f8af17464c5cd5789a69648d4a95514586b61bec14d86eb2289442e14d86d722155e1e1f99626af0b0a8c1209372af0707fc662578189b25c62360c6190d820cca3adc31f0eb6025a885c4d922155dfe39c8752aef30fc4bbc577d86461bd2bbdc3150de95de6060974d012d4dce1519372aeef0fc43a5577587565952bb9c6830915521e3759486aee30fc4252475b8f621d6abb7c3eb2c4d5db618b91eeaed70d9c54f576995d2177c5775767a3f645fabb2c36715ad5d8e1ad97618dae5d7ebae870ea2171bac885575da29a21c2badc5dd29a9453689d91fb06b64532bacc0470092176ababc5472e5621c2baac8770e1d5d4e0a58540aea31554901574f8296504aa4cc2a329315d3694684a4aa5b06fc18751efa69647bca96574b81c604023e8c02b005e13da1d6c7f30fa20eb2a96c3672a595d263dd91cd2e8f0544b79574582a25092ba1c5970dce1d3a888c23322215c662cb9718ae8344eca2b56b185565ac2b9fc1512dda5cf692a9424ae77008c0128d8c8f4f1ffc3d35739892a5952b9bd3310b5d5bae36d86452dd6497a827c5df209d5cd6380829b24e61bac8a1468787561b6c2ca840f0c8a340c3f1884324be1a1c216573389da4002b98c7e5281d1dfe27887ff0efd5cbe2cb866d10855cb63368844ae5747ec89d914cae5306441c55727855a009ab8ec6692e395c961da845eae4707fc187565b8cbe596ab90d4d515dd5c7e3418484ae3b1254346553386b254cca95571ba946061ab8cc6e724d15c5e33c85d4ae2b03a408357138e02205c40e92692486186419d571187fe0ec2b87c151223d20fe1e0883f10dd56061429580ade3106cb3696f0ae1b0a141c6570b847207ec0e3445788be0fd422b56c3ad86056ab84c15b01d2063ab83c4db2e0b0544207911e885310a434957038b7a16e420083b0ae03008c0ad56ffa9a2056a83fc35915a9394e83f842b1ca55bf606980a0adf7194c42156f981de58f21ccc39908495bde7ac81951d615bd60c88f4cade7136c2098544a40f19a490356f1895a122a228c43d08a218f2a4cc37929315bbe4188692adcf1b6c1d596e72ddb136c2078544add754a434756e98e9e20b2b73d53f0b5d5b96b1e8119020a0b82b71c6210c5e11523d0d4ad0f420e22b70c3ff07695b7e2f885d4adbb063c06990feac830dd4b2056c5aae65b141d856db8732) (ReplayFast.packedGroup 6 0x1d6e05e81ab0eb5643e26d83ab09ed1dbe07081230edd643629284f0b217124c42645eb881e136c32583ab0dfa16549d6917f2676206440b8d030fc6210c3fd925f086210b433584f704220fc4060812f0bd55cc61d597312891450e37e829b22864672c84c66731ad249e32083ab081e45fc24e8926a4a31b9492859078dc608dac82c6e1046d640ea23990190c238eac7fc4d90a4a4ce6380829b02221bac99c483f8dce20fac7ec14b0a8963eec0b9446b1f3497c4078546b1ef177cc43555b89b6556ac7ac6e52d4563ce0a598d0b1c7190ca23534583520d6c9a258df90c21c3ac6dc1a9246d6346b76919303751736020803f0b990eb626d887710e21fec8fd84f1260a444c1f484a7082e0eb2a8fc65924094f461ad8725270b468ca31535f8cb22aa28e1c35b22a306a460cd29728c521768e1885c926f104c49b4c1782965bca60ad51f033130361ac96a0980b451403e4bfb89ba05442a24bef98224cec5ea4bd180da01ac30286f6961b17ec3564a99839e4eb2122c2450861207e33992448bd7207c2f54825a2a2305c54c8657104a4cac6024a99904a30148a88c1717de306460a866723f2221c6818bfb181a15245e8989728922a640e78b0c97f720946029151312a305a5f0d067261240c25b5d38522fd20968a88c17263220924b5c1a927a120960d4882490e7127489c482597a2159c5f78c1922a2305c4b4896b104a148c5fd884f16d647cc5f091f90d06199c60a865731be49143798873224a0c9c7c78ff3249a21fa5fdc883238e63ca412c56f104a20843fd910d17de306439491f90d761ac433384f131be30525f7cbef17f54d562658ffe97df454460b8bef26322f425f7d35f17de6344602852526aa2f8433f896912d645fc99d91fb181a2084922856b093a3052c68d151182e2fecc4b9895161a303454c81cf275a15245e853ada2fe54fca24535fa6be219cc4f535f980a2fecaef8be122a2305c960881d23f61d0c41093550a461bcc18a81a922562f4432f935ea6ab4b048fd882126154546c7b98e309224d5460298f517a2636c60c93ad17c2126460a86590ce61aac13f8bfb110263448a853adb1ee4eb2c6dd8db10e247ec88691f90c26444c5fd53ada6aa3014aef93ad17dd638ec7198f7a6aa06a460258e3a6aa30142b888232412636a9d6d3ad31a30d9c54c5355a6aa2fbcc688c190dc608dc5fd58d197f64d545f784d931ea2f4436b930f17c2556c31f86430c92305460684c10ce65bc62fd86a4a6ab63d45e886d717f6136c9aa8c192bbe62045f08c1531a2556a9aad8f517a22fec440888323e64d548fc98e321762f843318e211c3e5bc2c7ac1bb10e247ecc79d17f17f563c61fc83d8a25706a489553238c9e1aec3589323262163be4118821238e443498898ed8d761ca2990c6d92641491632a85fb2c0e4b242db86a5248a1bc29b8c0d70521487e414921f280e47e48e686b10c0e4dc2c75c24d1cd563a600d811ab1cf021c0ad58e588c63dcac71c5530aaa2f848f98c18ac171014b0558e19da606547bf53558cb2197460a8c0d1532199c36a935523f124de3378936b1bf0e941d58713181963761429206b1b71b5c9a58a98b1b30a5436f885eb1af4d048fc58d58cce47e2c69c40526f963463218549182d61fe299923330fd633e2af848496c72d8c5b058cd8cae19645ea4b63a78e2d8ac65c54d0b1d38061028e00b19303ac08358c78a121b4ac62d0631dfe13b482d58c39fe640142768ef2b1830d8caaf58bf883662f62578454b17712bc33a9214a7ab08ec9ea58b989ba4c12be3d7c710e162deb56880f1735628632c98a0b16b103c42158b3a25e49cac58c4dd22895f6e8d395750ba95f1e37f97daa40b1c1c902544d8db65132002c3e30009571632a97c6a58b4b14ae254498db651222e6c6e10b995efe32c97bea4bf1b6c92f54778c9a51dac57c03f26dd59160249644b15b196435358ab8c965952c54c6210e61629e2aa87308c3f502c30f58a5a7662b02a16c4db285a151c304860b304d628e260845b08be539420e961b2ab9628626086aab13f1554c4c589d895e1212c4dc49108b54ece32893b2b1331cc48b88734b11b01b4c46589786e24d42c4ac54d26b51406020803d0a01624e26d84d9192d5e8632d97a0acab0eacb2a58918f660ccac47c06509992136206884cacab124cb2a588d80ca133ac45c8230ad5622633484990d19621e332868cb10b0e942ee810eb10702c413b58818aaa4842903c645240d61fe2c8851f07ee48aa9c8c35b27221c3ac3ec357058961ee1cb83b2a7cb44bc8e393e4b0f319d4244587789221aa2c3ac4990d2561ce24e86450d2561c6333868caf8f19c4be342f5807e00f417a525185361c0426d9250b0df126424e8c26aa97552cc0d586d82223252c35d4a32dfa108c24558698aa61622b50d2fb22625a82c33d24311161eec8e684dd0e4a184c2a258658c7609dac31c7c120396186b7d87b8b0bf0f4c290585d84666172b51c29b2d45617633387bcb0b7189c31786a6b0b319f42ea585785ba063ac2ac0e92da5175e33885d68eff16541d5877ea867154ca1951c5813a107c22d42798c7209e209bc65d238a6154013411d826e0472c2ac3af08a9614ea5a9560a473136c91c5411852a5042c28cccd07563132c27c6710bde174ac26c29b0675))))) (q (q (q (ReplayFast.packedGroup 6 0x660e18a99830b36339c1918b5b0dba0a5c57981cf058a5e46bc8879eb3070d64579598182a23322c93c59b0b3a087c379982d880e18126d7c5dd0b36339c2d08af332a21934a2d8b5b0dba0af414b835d01f660b26b8cdc71b5e0e146b8588b8806134ac27c6290c621a9aa21d805288561262aa8734a4db100c93656758c86472a9cacfc91c92092c7eb532fa326518a95bc6e12a95436680490ef0ad2439a761c6212ce9375e36b98f8858f0b1c2a3496386b61c52439c6010c0601c242ed0e51d9a118c86c43ad9d860eb442e896310e6010c0248dd7095a121a761c85d12c60eb402480431d86254c243858121e544867678f7d032a4022761d12112e2253c02a805b08c2133c24a885d12c60eb402180451d863dc40ca9926a24321cc1d6885d12c6010c02492b71baf254c4aed0e921ba118c769487380860eb442e8963008a1244c70992690bb159c1d680550092010c02d852310ba2604908897112ba21cc6eb895309a61264874487392e2159c02a80490086016c4a784d5093a121c4a988730ad521762b3805700b614f442e89792242153c1d690f2a243253c1d680450a4625748908823104221cc8e3910d12a64c448ee84d730be2092890c049008615ac8908491090e254a42ec85d12b9375e33f841b091d217642e894f075a012402185231bae254c243841b0922123c2b5867f0cf62084cc089809baf0eb4024852310e615ac24c8971242226048e5864912ce613ccc14873882601240228823238e4c1442c84d70a42255a42ec3ad0092010c2918873090e254c249885c90e7148c248885da65e622a1d6c52310ba258c1d68953272a25e44ae9985129e4c8c6eb867f10e626026ebc52310ba258c1d68953272a25e44ae9985129e011c00a801300a6005c8d68dd710e247ec98989570ab26124c8d89809baf193c6eb8714a65f471c90493110d6a4cbacc2c0490086106ccc28489092215ac4408822b30b19fc33d8981330764144125981aa9e2092439c6630cea1c944398970b2f7016c02b853ca72b4e544b3885d12c6015c02a80150026010c022815b32f6253c2a7997d836606a46d0597b8a464cec4ae521d8cea0124021841b24394e561d689530032016c9ca89710bf61c4cc5d83b0a72b4d6c32d83ad12a6217402b801900b614f42ac895d1302199c2a7894f07625ffc88186e10be220921d6d39512f21b5c1d653958e0665ec2cd885d12c6015c02d85230a7a46049ca856b1046471c960895ca72b005c248849912e217ec8d386f10d5a452c166925a875b148c42e8963272a65ec2d1997d10f61d042b7856b018a12641d6895cb2fb375c387597bb2fa25e4230805b00aa2174cbd84cd09a665fe32c9316b2fb65f44b3597b92ce65ec4bc997d8daa64dc4ae597b92ce21744b1805900b665ec4c08ec7104a65f44b886050932177c875597d90ba258c32b980b0ce61a942ee87e50a9e253acbdc72308c221742b059798be21762763c6792eb121762be85750a463b1c4a9855312ae257426e885d104a65de33d97589d8f15ec2ba99770afa012400a80130086148ccbc8ec70322056c7455979832a3fd42318ffab2ef012402180451ed23dbc2318e7e90bb1b9c00a8013008601142ab815b12ba26046d0866b0e4a21744429249272565d633a862708de1a92cb9c3f908061212cb8c5f30ba557f601a95fcb2df008c1ea596d8dca4a6acb5c045009214824d0c6d71341270e4e289c3004d26864d091e7147d65a620b8544b2cf13ec7bf590b8706422aa0bc0e7282d58ae024962aa13308ccc85477f8db61dfa846c1a920053c168468f0509da4262cb2c883225e54aacb1c1a922510bbe14a86df062e0bbac33c6e330cd445e33582330ca6445a9ddd3bb110d5abe0c98eb686771374c3393e50676220cb57577388365dca3f7d1dd10761fbac92d925110d65861fb83d8b2bf1adc2a351a18dce4682b53c6d72d4d657626c86e30d89656eb9386d2b2b35804c1756bd86e21c729dbc4db276d10ce32396bc885f10cc305842ea96706ec4079448902708cc1b0881332b21adca5959598e4a1ac440959578c86151acaac6573041654e8e68889103a490ca4a5951844a0782ca7c6570e35653620e951eb2973d6c0ca8eb2a37b47ec88691bca34319b48d0511d89ba1b8c88e59498f4652b29ddcd032891150e9dd8542b28f08cc1ac8332b0a70724a24568da96a614cb468546b28b00d401982e2b287548c08194af2235200e0888802b2171654c85589d883662727a9ceaf1ea606547ef4e01807e380290ac673242964560a89914b27b64f42a2594186b249cc69c901cb27f031c145593d903a1df40cf47e58c961f9492f593b874a64d2c9cd7a9183d64d6c9a8454b26f1924aad593583061162c96d92d24bd64ce31d8454b26364c42b84ec79d3215f4763593190c22e6ac97c35b2ac164b640781bab2570eec33a8484b253095c05f8252b24f43a42c3900aa76347ec9d844d1a5821344c0d59259a06497ac91c14b289564860f48e0ca383199c8e0591fa9aa2e72c8ed10d29291f963f29654a8ab1494a2a42458c3a0912c8dd1dd10494f0ec2f83d327964f0c08b91e2b233444cc8bd1cd291152568fc87290c2a5252426c3ab109964562a086c327e1644e8db92c0b2170eac325990a8ebf13043af59118dd660eac86c4d93219) (q (ReplayFast.packedGroup 6 0x665c2158ab09b6b1b6cc7c4d339a6636d2a22c4e92b26664c115958b108e5112aaacce733022d6aa3ac6350d9e6652274c6ed09d251d4aaa862b0c661b342ce80450086012452684890a3a274c91689e6aaab5554376859b0b3e586c689555589d21804115828f22f913a62cd86011b2218ac11586230d56132431a929d22fa1bb42ee822d0b3a555494f832d2a2649c44a38a4b11a6559437484e912f955563008d910c56628411586230d56132431a929d22fa167411685a1040209d413b923d06560514aaa837d0c6a1b3c9a68350aaab18d43158277294618ac31a8275194a0dcc1a081870aee387a6c8c59d045a168411582010bba166c6c88a21144a334c5d895551ad221cc1958b490c362b826b4c62b0c6a188c1478d6904ed55566c899930456337457082912aa951d62cd859d28e93646376859d045a168411582010c5618d42cd8d9104ea09f4066915b2b3251d620295ae9b2318d4315859d045a168411582011b2251d43518277019e180437695592b56387c23c8562aab304ecafc963ca8eb36443769599295655626c8c6ed0b3a166c9be99932522456cacc4c85a8ee608ca95422d8b42166c6428ee903c25dac1168d892976484c37886f3027a567c3518d91051e21ca6c8c6330d9e166c3118031328a28e4469890f28ea073c6c889ae845b5dac11686230e3666841b78327190a08b4311862b0d4a4a442cd8ee901b649c4cc18323062a09fc38d835533465da44be9985121d668e489998513016686bb5998306460c5413f822d0c46321438d83550e32166c35186ed194a05ec1b795991816334ccc28b48b30732141168ee911a6235cbb486a30c021bb49439599194a2b82bb5c22d190a188c38c871b0c561a9c300959f030205eca228dfc9b77234c46b88729b23365467c842b1b21342e31586230d5236ec2cd85a100ce03540f08d0aab4b0d941ad8b12aab318ac31186aaa88b1bb46894dd399fa374c2158dd89b330d6cbb54d13ab4a3502116c22d1a2655641918d9906e6668457a4d9986e636641b38de49baf19346eb4d138d9e0dd4a098f031a261b3c1ba8f03282608b431a859b28465114b2c958f121e28e40e78d969bbf0c9ca894d69819e1aaa6a2ccf71ada092c6b44d1391a65962116cddf045a37f2425cd451a2606546ac422d9bbe08b46c08de507023732116c84b1b121b3c1168373328a0b8c0b3810302fa660c96d52c58aea387a116c3551b1208b464286330c6a166c1ba9413288a508cb2c92c514be243c51c89af0db263e632498f89bbf212c6ef998902c2504acc4c6cf06e605cc1714ddfb312377c130884b0c6a1b3c16f95471b326686a3c8de49b33166c57a8d9916b9377e42586cf190a6624185822d1b1252ec09c924d051a668c16f80d705d2660cb2099a100e24a7c6ef99a5a8f256c657a8359183d377e1ef95b11bbe362c6e28d9f1a3e3764203802d041e06dc0f680bb1bb61e2c09a873cb3471b3c0b982e306ea0dcacc4cd8933123212cd0ca5f121e1cac95e5989b312667e0a386f2b31318ac31186ab0d4e57f606c95129b33307cafe8d989097212c642862b0c466624a1286a890971bcc425999d8b0e549a425cc850de21a8c6fe422d8bba212c37841f383e608b2cccc59d0b3e143c1ec52c3a49a4b0a425c5dd0c463214315884b0d4d4a9e36a9998909709fc18a92a7190a188c191884b04b66672425c59b122628ec1b2884b0ae5667664285dd2ed1666e0d48390b3334d2c2b9836514e96656b2c8350aed318ac31186a52522036c7c752a78bba3214315862314c6297c35286a71dd21bc494880db254d52ee367830d04c252ea6b9cd731ad15b3eb678ce89b330d746c54d0b9b32092c68555fd99d2565e0e78af48b931b9c2e44db1844a57f46d7c4072a0d32166d799952b2e32142ee832333325da4c968e1b0a9636c2bb4cdaf332a565c642822b33260c8cccc9559194a2d74bb48af4b3333214cca859b0b3a4df420083230dda565c2cd8b51194a33a41b28e131bea37942768e1b03023502652c62326553216cca9597190a1bbcccc8e22990b0c9431586330d9e1b1c2cd859d147228ec67186ef0a7214cc88392e3194a37fc1e08c85097202b42444db19562166c2ce8c6118b65b345924d339a6613b46d85597b32a166c2ce95972b164df43769993080a666c0d99598b33766542ce859b064636bc6698cd916925b34570576985220a140e78d86ab2f36bc2cd859d2ed2334cacb8cd8aed366546d78e23064a5da41428dbf0522035c9615999aab2366c2d296931be96656378958b3316664c3798407332a06ccace59979b3636fc1258d0cb32b1bcc6fe857d1c3d664e2cd859d332301a40338604b31f1274570598d8cca555acc5c59d0b361bc4114930700d20a42bb4c59b0b3a5da2cc3c68b1b7d660e367826504c60c2aa12c59b0b425a526d7cdaf330e0ad46d7958f284966060e78af2a84b166c6738af3039e366a6d7cdaf183a1b3c378992706ea0c2a6d7c59b19ce16746768701330636bc36e82970de2562c37984070c0a567403381b3330214cca128cab31265c643db589184660a5c1c29891257d36becc186f116b636bccc186cf33120b8ccc5840702e65672cc5d9830de566262cd85a132a136becc18daf33061bc2cc3c32316b5661614b86dd0466073c95f92a30589) (ReplayFast.packedGroup 6 0x53b403f8d8099433284a128d7287bb252c03f83dd19ea161c2bd8d7c99eb030470543dd9296030436683dd0a3a146c2a98db91c150f764a5807f07ba33d46848d1119fe351c2c28d509a2335e42c28e0e9a1337d41d286330c4611742c28d8099ff02fc05a807f1bea166c2ce8cff1a2a35b46ba8db304c613ecb1e8c370756328267fc5851c3533d64a580c100fe35dc70285791c0d0f764a580b5018216742cf92c307ba348c2408e0699e70fdcad5494b929637d403f8cf7074a342467f8cf30afa33d267fcdf5074a051c67a4cf380fe33dc05981b2929701fc67b81751a0d01fe03f80bd129602dc679826519fd01fe062807f129657041328de880ff01fc4a58db30ddd01fe05b807f1bd634846fa894b1b6634a42d0859b2d2a345c2d28031016616742018d271a22660468c85c31456499ca5d8d1d05d62eca693c0b700fe57a46935981808e4af493394ba9bd702dc03f8db908e6349a67dc6e505360cea03fc07f129633ec9134db98b3a167c13d4cfb88f233ec4a54db3880a660267dc2651bd50f0e1ca83c29297030c4a58cfb018a36ccad18db89b0f080c10a82111b0d387e70f8d552bd63592cccc3e30e9966561f3874c9b0f166c2d081e11b0d6626b1c8746b30f368cac98d4ca7331a1414851738c5618d42ce85a1043a08048b982fd01b64e6267dc0c3017a33ea6a7c133024a353acb0d44b06f9368e020803f1b4537eecb08dfaab830314ae057df845645f26facdf52d2637d4bef86eeb30b04e40d959838b361674260858726fa1bcacc0c59b0b3a1a8c98355938602564acb0ce0f09f63542c93c4d909ed63e632486d5107962f671199871c15608e1fc9998adab311c0a88bd4abfb1b34ad3c04500921472a13c043284d5206201853ca6df18cc31198bca66f039caea52e780864cda961c59d0b3e65826f8c077017e02526f7c0750129375e2bd853c9b8f03043a34d718e3205ec38d4d698006025268dc0e125cd34061279480977f082417581ec96ab1f2c8ee4aeb8c465b524a5c0b70186346a4a4c6670cd62baa4a2d9270de1169e6b8819103263442274c043008e09f212dc6f10de6050c439422d89d2188c4a285a71bfa3794116817b0e3108b6116859b04b62ee45e289450b4e608c2ee86d509d237f42ce8bbf12961bcc0a38b55178666345454945845a096c4a3894b0c460d5438d8d011789169e12d822d0b4e2f14116825b0b362ee427486f32d2637d44a283ab1701251631193168b4f13a437895a70d461774116859b04b62ee436a8649284a4af413f8945129213a46e68d9b1b5215cc705820f036e21e443e8d030e86169c1c683e9026203149b74d0186b651d45b84b558c56188cafe86aa84b734046e3825b16aa509427486cf06e60b8c0b3817d020665142cd8df11bde099496d425b96aa34046e38dd704b6015c9618a2484b7569c311825b045a4af46b484e90de21bcc36686cf0d8e544c90081432cb2219497081831c35375e6e38b552b4e08b495e8d0106aa13a42cd859f0de21bcc35182290c0214ecb0d98f91bae35a493858f98c66188cc9a4dd789d21bcc29d86f104521774311825b045a4af46b491071b76298c6eb89b2ab4f13a4cc552bd8b3a168410d8200a54f051c9264def9476298c4c088d71a171b549d94b55845a66046f7837d1a02660427495a716aa18ac2cd86230b3a342c1b58a7516ae2d4436a998d16b61aac6fe85870de5342e68095a733022d5427498f9045a166c2ce836b14ea2d5c5a892a710f220c4aa68b5b1a164af43798dfd1ad253b2685cd7f0dea342ca7659818bba608ac7cc36b03522d226b8cd47032e34525aacdc72b4e2d7431a862b1a0208b42ce836b1ae245645aa4d719a02371cad38b5d06d613a4116998906fa35c2c11c4e90de1569e27483171b994cde01985a10b3e021c07480269bdf18ac31a8275257a37ba91ac2332469371e680837109d2569c6e38d01045a4cdaad3d5a72ed7188c38c55a789d2166c18b8b512426153cacf95a716494af62ce85a11ba3087c1004d01b04637442748dc51a0263e4bb592bd28e95dae11684e92ed63714680890f28e95dae3678dc50b3a5daac7cc22d06f9340602280471a01608e274859b304663e400a80571e26244c08382bcb1f3608cc7c890f14ea0d64a3a8b12b1f30d8c1ab88d328ea2a7ac11c4e90d9e0b7c2cd85a1304601640f058238d9e18d4c118351045a167427482df22b218aca128b54b04713a4367994505c203a48dd822d0b3a0b7c8ac8087045a18ac31a965906fa09f2bb5c2df05c24564a0b8d019a960bac6cf44e989d23404b4986eeaed301b4037832cac7b35d46b585c31afd52bea578e22ab5f0b64ac755938b3a1684abc4d9189f6589a680c4e90c46364431586a7284a1a9406d82272522166c37781492ab249c267acd011a0a13b467a54af9b52170c6ff4d918b42166ca578d90aab3388c6fa85a51b3536466c8955909d2166c7118df51b3616943778cd302924b0aaaccd910b3a08b42d08227040213a436786c70b361bbc29c853325c6388c6fa8d9b1b5237fc2e185a519c551166b98d7e9b2313a42cd8e231bea366c6df85a519ce0a1457444e9845a166c2ce822b0dda364427495932b164df4cc98847080a0cb4a2282dd2ab21b3c0bf915d0b255566319862308b20a447058df51a1a))) (q (ReplayFast.packedGroup 6 0x23aa46cc6c5120e195c38d83550e56018446c894911f619acc2088dc91cb4b0447249498be6460a362c00f0db61cac9a58871221a1b1448088f5109e236247ac72b255e477447d46c58db64d2c438910d10f220c439586672a9a555c8f588fb0bba535446c400f8e5600d401b800f11ea5e8438985bb120e24042ee88930dae199caab400f801e22fc36f872b006a00dcbd087130b7616f42f8863f1186232c4a486e11a21003e3958035006e282c7718851221a003cbd085bb0be237a452295dd0dc2383c4a0400f93de282c5198ee310a6471c1b184db0d8a4c4400789930cbe3cd2771ca0b06c61cac02f805d00c2018c5088a331bd61c0c771899324fe1b140078f35239a22248ee8a29219e47cc4de4f3580be018c030805d24fe136c3818031006a00dc960853f137a102c34197bf0c7a0a44ccb46c58e56136c36f829724a2654ccae86c5125e4b044eb86e1137a47d45144ee3941628445198deb06c61cac02f805d00c2018c38d836f12ca49fc26d9953262137ae31f86570cbe264c395805d006200dc0308291145a199c142869320b610ac7284a118e5600d401b97a10b7637a42ee8ed6941700d401b911910f220c45058a11134316f432e89a09423282c88c8871221a21e4418872b145a577476b892f0bba2842505d11910e2443439580370e2637ac49792af14152686384872b006a00dc33085bb0be217744d08ed78cce46fa749c46f09a5203e88c880f2245384611991428bd71b6c2f54e0f8e5647743928a450cce4abc5284e07a9aa43f40ff86ed299a0c3a6f5c3670e56194488c86d910ee20f493a8a2932da07a41764de9806e28cc3898a509b1f00dc45f87131189003e00780370c5208ecab989649b1b199c8df91b123d535fe2f986ee9afb231417688c29ae724e4a6a91dd147d35ae372914291bb0dbc46e42e786e20b9a697c2bb09ed3476130830e9a230d94ab04a5f807a4bba52bc1cf316d292ea0982a923ea07fc7064a399c22448a50dc6bb23552846a6a8a0ba3ba28a24f4c59524dd2756927931292c7190c38a4961832e3cfa494ce9f1e86065c7ca48d39f0e3a4c79a472b8e56234a477d9152326258a395d1d500be017439585670366363c1aa8033006e23bc36b870f10f61d040d4930b0a46630a477d1d5267e017c02e872b0ace06cc6c78355001a002c0ad886700c224a44778a032f420dc44f788b311d6460c2ee8c8491df1c14477492980c225d448a97a106e2259444e91832ace2372477c4db0ace017c019803700c606a40a88f891ab225446978293230214f2395d1d510ce017c02e88ef0e56282c0d989e9125225846c784db02a20a6c1aa8951ab0e1502395d1d510ce00dc36b872b13d227ec492895b2d6a1c4c4ea88b32fa227ba395d1d50e565d8c4b0472b8dae475401b930f2ec625bc4a887130e563474c894a0b801a002c8ea815b00be219c08c87050066004401b96b509ce28e44a0897513c2280c0a8991102223c942778ed691df47544338705001a004447789e9124a256cb5a84e713aa28e426c8a030dae4512477c00d001647540ad805f00ba00d45058a4b0366258450d8d8f02a25e841b88f97142222ec0e788ee9497003400591d502b6017c43381190e0a0044b5a84e7147225044ba953713c128e6006800f194a625c6c64a0b8dae190cc23955b10e247eca1f815112c24c3c4a849e58e8a4b0239fc73f31c526be36b86432ab525f6a9a8816928f3fbcb998eee921f0b3438d48d3928e25f446997a11472243c02e803500c2073c4d78a57139f0a441429014935f5e8451c8035006e195c38c854f1bc226ba4a3c97d121e297c5258a391416234c0e7865106d21bec36f8031006e136c2a3887910e2340c8fd9477289a17744d792c1139e5efc6888d6b278e251c4f282950dd64ff2525c90f11a61b7c01a80370e2616ec52b85dd0be266345254d6b8bba53546884a2186b256024bec05d00c2018c4be8a5f2d7a234cc4b98210a9e288432b89af14ae0a4426a8285093a417a4bed277128e1b5c46993b323b625f269dc36d257534ce36b98b09a5f3e342768ee29a530f048cc4d2792ca5e844ba4d25925e5e844a04d1d8c92194445f4d198ca248d268bc6db266934561eb85209a23295c2ef8a4a9a130eac8914cff808e010c31d862f04f933d6b1984632e99328610f83fb0b9e18121fac3f530f51daea61876b2b71252e0508186906b4f1c41247d98c9620d21eed0c508c64302003c07f000e0f746a381791aa10f7600383dd00fe05c40bf8d7a87bb001c03f83dd02be05b46bd43dd800e01fc36686cf01f207bc1ee86cd0d9e03e400381790fb2065c6b047d982f207bc69243dd8b4e3562027cd79009e34ba0f7c0310b42167ca13404f89da37d2025c3a51a65001e03f8df5074a252c05f8cf5000e35b46db81751a65001e67f8cf519e64b0c1ee807f016637d41d2859b0b3a36cc684800705d24af48ad8d471af235fcb1e8d7509f63282003cd0907ba252c05a807f0166001c131915b1a29001e6848cff1b6633d467992c307ba01fc025804f009a02cc6fa8d1122b635e46b5963d1aea0e5427d83c5091a1f6400381ee9a2334241ee807f0166456c6a34d0999fe36cc67a86f499e71b34679851c99ff33d41ee894b018201fc0598df51aee380c0d9813f09da34ea67ac0b307ba) (q (ReplayFast.packedGroup 6 0x1c493382290de123ee00580db228e499c37848f58cfa5b7caba96d68b7319542fd85b891d7347418648e58016011495648dda15a397421590a691b31b5c9b248cb803e107c8e2959508b90f562ab83d4918b188439948c382de419a386d52b039e44ec38648bfa0a2394412790149167054426e8950915f1b74a2848abb156465c96048a58cae4caa1eec3dd1d792276aff86d3112f0b348c148938cae19cc353472b86de653a177c883241206ea173c87101fb4434c6a40638dae4592030c67132e1017e36b991280bb0a544f440378dae193c8db917e806b0eac407403390e2004689d991c801f1b94708400d910e20c4c38400b801e002c93b872b001a1b6c36b8d25002200cc6938d3b054637a4ca28315006100ce00580110e5649dc692805f00c66104b5986670cde19ac4288de9142237ac4de8a2d145217cc91f8ded0a7a1bba008c35506b24aec693400d801e002c93b872b006e0a4c15180fd001a0d6448a801123ba47ac44b4011af42002c15189650b2a1cac93b89150dca0a4c44196c112b5003600780370526002c15180fd001a1cac449803300226104caa896e8023002c93b8011329e24e2019c035001e00dc149800b054603f4bd0800d24ee017403080630d0a0a1401982910c0a3494008904f126500d600780370526002c15180fd001a017403082ef05222274142803300224142019c0fd00161cac019803500620c54173489d80160bbc2df92770e56225cc20893891270a4c00582a301fa49dc39586670cde19ac44b995d1126248449c891d247e24ca44bc2a312de0bbc4b448938e562116939848da486222c42742ef8cae17cc48786f081fb003400592770e5625044ba835930826574333866f0cd6278452889c9247e291201bc00f001a002c395980506aa004437291db06e225d411994b72286136c5014031850a49ac8f54011801649dc1b88940801b00c41b38651001649dc395800d0022249437293b327465f8441e895b13f619bc4fa8707054626dc2ce86d3247e139a018d34b10f220c401b887123f60d9c328800b24ee1cacc8392c1006224bc4eb89bd274620f4516923f145100de01a80370e262682018d34b10e247ec39592c1320e21e441887e3001649dc07e8921123a00c449c954d1dae5e5c4994031801649dc8fd872b25822474c8389210b2a194437e8031006e5efc91f891912660eaca59840f0cd6091442240fda9261caa007c00b24ee1cac44b800f11961b5c029889d25760d549d18d8f118a63e433b88b3118664dcc83997111560f4c45740538dca0d6cb51400f801634ec44e9277112e22ccbd088bf0db64944395400b8e561bf400785950db603f4449800b112e1b9414a88b309b65b04177888303d247ac8ee8d7c801703f4449800f0db61cac02e800b00c2014c14888c5091a22741ab829731aa657444188af225e0ccc11788a5118619f40ff91f53105229607e8053118a1cac246889d31aa220c00786db0b2a1b8446c448d81fa2294bd688ca80a703f4029800f0db61654395848d255e220c46186e111b2508c44e48d991260a5cb6088b2917749ac8fc48a5801e03f45cd887724ea21c488688a50e56635446248a58e561a144498365091a225ccb698f903d235f2246c8a50e55014e07e800f0db61cac02f8033006e0184246864900a622ec44983ab296606ec78688710582443483c832d114b4abc8ee88c280a7003c07e848d114a014c3958893118a177ca6c88c310e2535488691eb112d229632486db0e5664b444983650a8e21e441888bb006200dc45288c508be1244c3848bb806200dc45297bf1156556c45940538c921c2436d872b00be01740298031006e1774c96889306ca151c43c8831114a117c2489871118a1964a8946c58cce1a3a246c0fd112603f446588d90bba1b1407e848d001e1b6c395805d00c20a44462864111ca237445d854931aa649445248e581fa017c030832d112e0c5c84248dd8e56237c44e8357052e6354cae8887115e20c48fa988911552366362806129aa460a362c0fd118603f4246872b0cd603f40078031006e47744438d031062231432085df24be1a34248845f11491236c0588ca81fb003c3958031006e19343628363039e236446e82e9255e03f42468a4523ba221c4418d03238e51244d397bf14064b044e4448da55e1cac88c887123f6443489d91dd2a562094a09814b287e27d207ec72b00be00cc01a803700c61c0c32b8719204e3bf46cd903307520e9c27680ff01fa40bc2ba853d09f2142c286918120523d14149848d2a9e1c3246ec00f0d8a0d8c46c81cf0db6165402f8031006e018419688dd11ca246432c97bf123a2494c9b93171281239601a80371bc1237639586fd006600d401b88e491b31b1400781cf11b20174030829111b92396372831727d63bd4275901891bb073c1b186db0e56237449c94ad109e44343cf48dd86c6237427e8a510e56239451f91dd32ca5eb44b748e5a9aa1774a3b882d227654ac4b788df84760dd4a8448dd839e0d8c36d872b10f221dc4388d030f464434a3b94ad0bba35ca46cc05d006a018434289ce8d8b003c02e80610d8a241c46c829112020a1446e88df0a92197c2a7805d006200dc031845f08ba3a4c83248dd806e0eac82d48d991b223d444191c711ba237c8bf88ea91bb00c401b97bf11ca) (ReplayFast.packedGroup 6 0xb22460ca1511f200a4017840f118210c43f087fb09b61b7c3e848c18ca6230250ad26f148600a4017965b06e2266494f8a272c96153450a92a3085e1274ca78a3ca54749bc521965b13321f76bb387dca53f49bc521965b133200a40168efca51f49bc521836f005200bc460928f11f2136c36f87d10ffa1f8c98f8999081e194c218528fa4de290c1b7926f1486596c4cc8029005a452c77e8a26a50f136c3e8527785924a8c12b526f93e649bc36b84db0fa21fecbaa526f86ce230248cc13b123137c605f82071c2a37c28b9d50f05861e1c3b48a3e8017002c8b9425b8016096a936c00b24d949ae0059658a4cf002ca3a4873801621ca931c00b2c554966005995aa4a3002c9e1481f8016207a922c00b248904de0058136a473002cb93523580165c0a90bc00b2f090f4600583d0a3cf002cb6e5155801645528f1c00b253d476e005928ea37b002c92c51bb801659728dbc00b2ccd46860059644a32f002ca1a518580164b7a120c00b048143fe00590fea2eb002c970516b80164b6a8b2c00b242d3e3e0058f8ea20f002c88348638016218a712c00b1c49455e00591e2a28f002c8dd5145801645aa013c00b004d01c60058070a28705748a14e37885638da8a1c1612286035c06c80cb291e19dc8a2837d0696446c13b917b2b8a45628a2d48f0cee450c06b80d90196015403380690d5a1aac2f9862902c645148b082a528d1451600586770d561964356881f32a2009415283b305c21bb4bf9514382c2450c8a292110de21bbc2be915aa28b002c0b0948f0cee450c1be911b27c2088c8ad86ef0b0e441c35280170caa07828a1c00b228621cc195999ea28717ec00b8013002a654488d815aa25b281c4f189cb107e2922867ce590496407a862c08f084920ee8d0883b25f143062998588a15b1b34364983ca09f4e84cab50338df650b2817c6db2a8928ce0208a32a04f1bfc9db50198546510a7fec35931210cee371833a9ff71b448c24e01805a38027fbc64b2ee93e5e36d9936848b18341224f8d8042650a7c4c55530fd3dc636b955a9ed71b5cc1d4921892a24827a2c70727a93cfe20299829e6b1b6cc87483f8cda20fa77ec64b2e6138461ae8e109deb192cb734a3f824628fa071c0e32b750f0e1f083c2815f108c0574a4b86ea292a777c2052c59137e26f99689dc7167cca64ebb89c65892749c65526bd0ab6156978c9cff1964c514e5d8dae48e2723c6e327251d4637087509c7b567c8ba4e2d852e61f2708c6dd2b59383e32395488d0f1bfc3434d3b8c665a42692c6452e71294600584070452498a51fc0e102010c06180937e94670314ccc4a19885624ca508d209225e0a5ca8e860d066503ce189830b01e65ae242ec36d2c811dd632f90ce8c33187430c86ff09b64edcc1244ef8086012442e84870abe349442e8a5109de262c0218049148a011c3ba97cd140e06ec438910d23ba47644fb4775802a004c0ad898b1422281c36b91e732ee27da277cd2510ba29440218049148a005400984ef02b634ec9ec801900b60ec43ba8a1180ae015400a982b0366041c51f81868eeb103c4bc815124623ecc8de91cd10e2222450844ef90ba349450c8a5100860124522805700aa5f343ba81b309dd1dd63ba823713551dd602386e123b22672277c01900b60ec451984f90086012423080451c1e06a47fd8da11fea3cf40a581652c5e3bbc3ea87db01c2048c3b287750202044c26d84ef2821383e51981a91ff610ac7234a11875606ec51b8713142246ac5294ded885638f26f5cf7d032e3b3a6f4c1931cfd37860c88f7c9b1f0544a3692309a775ff44a74a199a4a217452889eb131e34ec50c86752eb2285c6bec6e11ae719acbff4d3b93d6199c3419759142e1b84bff4d2786de592a692c85d1a3b01240218d11883659c2528c85d0d06010c024885d148a122420d89b3141e29449ec8a6294a31c7c512805700aa00540098043008a0dbc0ad997c948b18843138488947f015400980a09467010c0228fef1d7606547b14a2d9c8e3fec2158fee9423012402386e132f22922501c01700b2077c2dc449785224a72052c40d092e0294234485d808601142b0885d142227ac4dd8a29140647cc44191c7145a3a040c896f2945b012402281951ed6118c7b84a2980ae01540d94a1180ae01540d98a0b8352401a501c04900863ff474d84631fed21762b089d30092010c42e49fba2fe54fc92f49f5b1762554257841b0cea167c2ce8df52c320e94242848926de09946c9854b0abd27be32c8df5074a55c400582292b2221cc94385372b31278600598bb12aa08a425786750836455c24297d9019a45ac36685372402146a4ebc00b0cee49148bd476b836e1daa241c48308fe18f24e7c50d27dd2726065915a937b04ecae894cb2afd26de1268df089a74b5405884d3099a022433b9660934f002cb0549a1805266224c9c6410c862eda4bac22305ba55ac3ce496f87d200bc06281310e8d25a601480b50e792596192830a92b75f4c2af4949808214bc292960c9283002c8a386a321f124e60d4912d31a902661278098926702f4b08492f805600a471649258cd220c43f6849527512486206866908cd24767f6838520ed246617f957e922b0a9c17240af847a02bc048490f893a12545ee490786da446a13ac3750cee08ec13a49018016)))) (q (q (ReplayFast.packedGroup 6 0x3dae52286aa9df7191424e98869df3194c8d44e2da346215a6c7c29713d1305632b86730d492e3607095ba971700a405f874c96c704a41f284fb0a61293e32288310852210a521c0c12c21289e95a884e94230d7c508460f8c26183cc134a158b361b4a4f7d3a50be927b6bfb85f493bf17d439491f9239a52724e3c9fb28fa4cea4cdc2a105bd26460a1961492db052ca1f495984420b7a30bc6e50bea473437e84db0a7e184c30b88ff8e4a22f6c6c88828beb2224394888923f219bc30a86e50d7a2224c6a9489117a159c39185f50f7623fc5c6856110da42dc1ba8be291ff2224c6a9489117a1b9403e861311124774c6a8723291222f4390866f0dc61b945258d8f127d22f64ac88bd111223fa4acc959117a22248ee87c9104a1ca48fc884f0d76184c5de964128260dd41548355029606a42a2838b103a0c543be8c1491ff47cc394884f0dc623fa4acc8890f7651ba45ec5f5301522a62f991df2ad25d6437886ef1147100c0a488fa8beb22248ee887b0bea181c45e91f30e52213c37188a911fe228c0a8896c91ff17ccc8f923f255e2e3a454c8bd1152653a45ec889115217d443d8607117a63548ee87230e4247cc394884f0dc623fc0a88958917b4774c6a87230e4247cc394884f19121b8c5e091f51951181ec6b8607288d22a64c8846110f60d54a3185f5029622248ee87bb292a1ca48fc884f0dc6266c454866323ba159c4cf841b243a12bc45e94132a3e2e64c5d89ef12a9266e23098d523ba1c8c39088bd127d264643d835528c62224c6a87bb1322266ca4a946493374774c6a8723117a1c824c8c87b06aa518c2fa814b111247743dd949523e61ca442786e3115222f4a098b8a9153264441245f5911221ec2fa88a906aa518c4cd8567133e1c1cc6a91dd0e4608ec45e87210cb2271cb31841b095e64ec6fa49c7917a47741b784db190e508caa586e51779267e1b78550917b63542b391f3109e0dbc45e499b9112477441298d523e61ca442786e3127e26462f992af16c525b68ee882531aa213c4c848a98bea22244b688a89323306c9578b6e92db63548f9872923f2213c371860731f623fc4ac8bf317ca47d45b74959b29e24fe5f18b6d23ea2fc247fc567117a5904ca7807c917b16742a88707284608ec5c79663178122a644491dd0bea209438385670e4647e430386670cde1c84ca7855131f62924643823b24ce598a451d423177917d644487bb28d64dd228cc2330cce0a14c0682548847104c46c96f30c1a5a22041c083014107de0fb85f5133507f6114821b1335045e33d975923b20f4c9e381fd043e045c8c284232796123c20280cf24f201c208bd3c723b2087c0fe83d30cf65d64928851930be045c09e915724da123a448c6dd039e3ff4bc88e2c906f474c244482b8caa17ec35445ab8dfe62d227ac029005a00bc0158efb1c5e113c77c42cb859613d42d547a78a664b2227ac7a7320a20dc27a930f105520de20986d709b64c0494344f589ea22a2415c8d109eb0d9c27a480b805200b41428250900f38e473384fb1cc51f9e111832c8f3713249c745ab859616ac3d386d70f3625643f392ab11611f9e8ea8a088f371b5c4588029005a1944119934b2d32095a2d5c367116113d636b9287273613f2165c7a7059613d42a48029005a4cac32d88a3117a3bf445844f5914a152427a899f050a16ac2d6c35526a116ae2a48029005a00bc12887950fee28f4c4a899089eb00a4016802f0ca613d4a0787e10fce1fec3cd92870dbe4d441aa825104ae0a14119896d06da23fa27ad351005200b41aa84f5289220dc3cd8251050a27e227ad89513d90b2e3d388910596148c29989df0dce16ac52788c909ea28c43e8881f138e29741e0919910164ee227ac02d005e1b6c32685af266213d22d5c5330a4623244ef87a70dce16ac4e383c125e216b440387948b5b0a14014802d04a20d641b18973120a4774be08a5c8b570a1433286e7005200b49878a5d0b5628c450a88870f2e09440178df506b225cc50097ff134a197420d8f4485971e9c165882a8b5716aca94954c8b5719042d542cba61e2974335802f142a221c44288831a0620c43d185ad149e28f451882cb0bba289a165ca01238e00b4015917f134a290c49f977d0dea241418a82ca9487106c32e912f005e37d446492731e8a25ca51ec6db2a4116b6016802f0fa219d451886db289216b44d285dd2ab9285698791dd14b920ae41586ee85971b7c1658363119120ae3d389c7005e00b42ee8a151462290c4ef886f107220ac51e4a439ed624fc5218887283a5ad452e4a43805a00bc5214f6b8cda00bc016886714ba1b8439288871487340c51ec6db0b5928562ee89c70f4e17ec5278a15127e219c52e866d147a47ca50ac9c70f4e19b450a8a5d23d628f64438831144f46fc4644a15ad6a277c41f8a0093e704448f2914893336194b3848f98dd23daa460c0eb2da520062da8fc88fa317ecaed44f5805e00ac291853309ea13644ef45ab805a00bc2ef85aa8f4f1e9c4f947a984660a5c014802d005654ac3dc87b70f2e1e8c12b82c90d6252d23d3ca1511f21e9c51386dd24de290c46089990a9e197c9478825052e00b401584db0fa220043d482c906aa1c7a3d3d26f148623044cc854f251e209450a88f9052e00b4015964b06aa136c36f87d10f4e) (q (ReplayFast.packedGroup 6 0x65476f4f3b825e048c79d4edd824a04cc76e5465abee58daa2bd00d07064292a16c041332925be06a84d48ecb1d944b7408d811a09da96dc659317d484e7c38756a2cf051cb0a5163884e1542867c3e92c3941f6311863308b140e6a8b81189ff70c2408c4fd59fba3f541bf8fe29f6b459c48c4fa1a072081c8254f87842e5dda791c2a9048127ce37189f29d370ac47fd4e8789b627ba740c0252ae539ee7918f87032a3a1a469c8d30326064473d49619d3625840c88e809d373e444b08e9a9dcb456cccf81b29d573aac0cb8fa09dc31a7c1484e63b0160a42002c0050a9a398a6b8d0e71ae239aa731c0050e321884398857d0de61bbc1158145312e398a6b8c42b2199001600281451ae206ccb5e80671cc7219c1964e339d4e3e740cb8f4a9ae3398c00281451ae21c0c0d994ab0a9e05d40bc817b00d2019c02a80d901961c6c8a5994f0c42188c31386290e621ccc04889bd1dc21bbc9be8ee506ee0bdca2f82fd03ce176c45f916d20fa38cc8158f151ee6425c8b990429c67399c7da84ed1c653ed675f8fb5032e3d9a733ce670856432283ecaa7151a3c46552942d2f513b9638d86290c4e18848a5958d04ee45ecabb91630da20e8c8db4ee180aa019c8a091810a0a142c17b83a3236e0cb2725cea708c64172002cd71000a392c731c54f02f6452c8924e4b8de61c649ad865f2f4d35c60b192da800b001439986211ae1119671584631cc500163798147000a06cc06c90e7000a4d6c38c86f3028e06cc033871d06e2079c06580b306de05cc38186232a3205dc9268e6b08ca1c6431087310e3a0d5432f86233016484c37981a10e064f8caef9181121e0a4c119833322761f04818824b071911962328ee1210a392c10782132029392e183812d1efa392c75f81971f69392e1f483ab1bed001637981470de2484c38181b3249a05ec0ba817900ce015405980d901961c6c8a5994f27c6188431186270c5213e439880912302141428583a32a0e46dcaba8ee5117e392c78880051cb20dfc72a4f119d5e0dfc759400580ea02543ab80050ece424c83e8f1101c63eda725ce511d4e41747ce8005296122fe45f8e4b219d3b96a75905e9dc339d477281971dc1514624c924ea89b1b6cb6047b384660d6493987b31c1d510e30797f0a6d713749b598b8a86b0d84119865132be0cca93dc53324f550b62928aa28d1b191441887e3085a6214346526d8b3a54ba67dc15119f5464e0a280d9134d35a60a5981683af50fc8c984fc83ab010c936404d947e1da43ac878703ae07540268d68a84f07040ef54198c6618ac244400180560002a08c0cb2b9a1204b6353fd81b61a8c20284cea7f316d48bd53e3828e14f2918d23102a25cf2930c9c70ef13e1641385709e3f19f4b6f44ffa4c20e2c092813309fd25860c989608387166c2de95730042070ca504e859d0a3e140ca8f1ea273149489c9830a7ab1a0cc6753c389b21baca0c539b803a4e6a9dcc1c504013a2e0848da1032206547455053a5c62ae41ec502189262aea72dd0211cb6092c82953b78ca61c325ccc6e50dc21b8c5cc5375852e4dd2978c49d25e14ea60668070a74b16d4a9e53a1883619ec244539b80360aca9c9c011104215ba9c7c5df18994dd614a8b66a6df1b84813536582a25f0ca2b535f87764e9a9aec047043e01c2573cab92d8a0ec457351098db64424b76534183860792386c29706ba1c3299acad3197632145fe533384666132998c4b9096601c298bc6db0dbe2d4251cc35d14714c06a7d90e890db0a6c119886ca5f31b6c2d452f1892a2ada419c8af1066448a977c24f0b4a1de2487c90f290a301a487c90f179a12645e34fc39f3a3eec3458fc295d3127460e44e98c5218842744ae7838616f256cc64d26b92b3e2f897da94730a5c642952b0bba1ee43db86f71a061e8c18a8a389573008c01282b2955316941f685ec952f09b496a863c9507654416f477995722a5c3bc8ae715524d4c56c49f58c161ad429f477988ca2ba45678ab9152e1de4a498a8293c327844fa97d8955311945748acf13da2aa455c8a9709b617d48e6853f0c26635cbe78ae6a57b1b5cc97477988ca2ba49a08778957311945748ab915ce2b9636b835b00661c3a562c151243d2ae62328ae915720d541b78a972d422b3a55ccab9263e2aa255cd94f26a22b9456c849d15b22b94232893915d120e681388168b8f127449c4465a67e171caef8ab90aaa2b6456791d5152e05440d4920d0eee208c41c84650ae1171e5628acf267e171c56c8557257a2ae22e3c867150606a42e3815123aa2a5a970c5dd25bf0c8c37852db82c21c7295ec4dd082647544338a971506054414d81110dd615144be9712a5774824a31521585420c8ca2d9959291d3a4e14b8357066521862b888610e292b8e0b18fd68ef347748d48ae28b8f04440cc877924924fe2232c4910932124c5728aa91d264854ab485dd03362b8c23284630b8e219c3748a82a56b59248f552ad80ca0cb2951c2950dfe137494fc11110be1eaca48528f8bbe51da937caf3331e2ac234ac645093a1a52928c3ab26665122214c66704660a141ac95e10a3252e44288428a3cb1b7c14b995ca35319f411d837503fe504c52596c9010e09f28d1c06d27c538e67b9842b1c7138ce719842b1e294666112822b05c53ff625d828f015a) (ReplayFast.packedGroup 6 0x36be34291411b5e622c201853d27c611e4af4814929de0a447c54dafa9de45043428d2305224204340873310ce4fbc8ea94ed0aba3a5c240826f2a3a19746d78e6ea0675a448354fcb870a40227d2c6d720653a467e58e559d220a1c1c28e5520f6433c7d24e919d2240da7e5cff31c923f5c7ca8fcb219d11f6b0093ef08fa52aa425c6cf0d9a45d22d3c5a7109552ae1b98188a1bf4b64a5590de9f033e047a5868b1ee55a4681b85c320b95a2634590bc9f330bac83b4f9384523e62691cf930afa348c2ba81892c02155c755818a9f33034c29d853929f53e4e34294ef22820a447cc4e9d9d3a3e4c0cb8f40ab8b1bc407595ee9f331a148a0939529da53bc6918f990aba5a24203853d02860614a5195c4ad131a148a0939529da39bab36c5511cf95716a0c95c51d2d599e1c09084acc3016448055f98e5e18f2a37cec51f76065c7b94deb9bd63efa9a1c381329543aea5590eaa5cb034c4804e6fa2d23f0c0c894b11bd21a2c7c04e659ca239bc3458e64a4a74d0c7d84f1da4a609bc2ed4e959dfe3c743458f149cc7064c75c4d238e0a348c73195f91a461a140c092e51cc658042be946f1d2a56d46d0559d98762f545bf9911188d398e691818125ca050ca7791410a7a398c2038e9528dd4b96691814325ca100c6eb52e59a464b942be959cabf33294744559dac023782a37d1d506e54b9669181430a7a101c73e4e9585b61bc273ece7d21cd3a261b888c09cfb419c34590f49cf33a547448193032239f2691ce790a7614e42ba857d1a46061c6aec0d32dfa004c4804d239cf215d42bd857d0aae1c140c394bf28de5754972950b1a4635dc0c98d5ca5cb14e42bd857d0e0a1a14afc96610d1656749725661abf21a14974959dab3a542a974d2e91f8557e66c0950aa8df061c755d4bf1d2f24a47428e8d032a3caa73cc68529de4504148868522824e542ae97d329de4204a378551133e05ec38b8f992a3a39e4433982129de1a148a0939523061bb474b8eab20bd5476382847f10ce3f4273cd4ef22821a149ca946f1f3205ec73c546fa9de1a148a0939521025f4ca76818729461c14a8c8da0a72b100c26a4f2fa2d23cbc7e148978da6225c3784e799cf21a2c494946f1d0a1bb41c28fa4a1031a142ce859b305a62f27ccd5d5027a5714afc840731793e2e73c8929070a3d4a797c1931d893a4601f8e311ca2416c8258f9d0412433a742c19303223a0a73cce851d22064c0c88e789d233a440cb8f2e9e9303344804de19bc2402279ccf492db23e62793cfdf1f2a4e547e78fc90ed63bca74bcf391d2e065c7c54e8ba102417a6f4d51d1f3937866f08fbe9b433c9c7458de91b4159762fc8070a2d345a47eb56599f7a06447bc42d385a64e72824c3812091592e36b93b2ac930d0487f56459a76122ab1ec7572c2158de20d8550ac67106c32f845a811b09dc046863529a13d3e04080a09d573d3c1c28eaaa80b5a4ca02562fad2658729edc45f003e107c9ed562d81d60b5c0f086d3004a139ab15d61d02fe41f2b12d35d04de03727b4c03d1ed15876311863308a9451e36786cd228d0476073811cac2b0ffcb6d4f279d163c9ab06c3ff073658c2b05d14129d9571609e95c4abef08a49d45419ab365062aedd86f18f261bc24a8c4aab8b1c14b024ee78612080276dcedb1dcd0f6e1fc83daab830ffc1d95057a0ae0e147f555bb8b2a165c67155b584525afaad6d5f92bee056a808d47906ae30448088a9cab571a0413b4827904e1a4aac0c6d932ad3cc66988221273a1b4a722c01d2b0138c6015802f005238c217cc21d05f24ee2714ce291c893b9e7988ed9024e3b9a714c0c31c51391671480c7017e3912717c02b005a00a47175445803e5c02159c3490da507160e2830305653516a228d450ef1565620d8488ab0f142c2ed55818042056aab5c62932653f2e10982071f95451e07c91469e4b167cb9d4e899d120654792555b89160f66243842107b13d1e01e8f46aa9f06447d74edb82563b6aaa4d66b004d55169a081e50b421b4aa9fc5a504921de2188c37b062125a64b4875d29813d1e020803f1e8d4e3e9c78c4a9cef00f473b421b808e086c038553781966612a90cfd71d4e06547a5551d9fae06447a5408d811a056aa87ceb91fda06547b04e77807639daa84c0c1016a3b12a61c0c529853cc6096812b02463cc26f7ce651bde3b12a83d5bd012a01d475f53a980864ea2a7dd5f7014139ee34097b091a7234c73d54eba2ae59c2875cfd720a2437e1c0904a9fa345c4b364ef185d60c7a726ce4d21d60f9c8684e4d87e20f8c86f4e4186521bd2714ce29017a03147264e299c8203047e84e279c523bc406080bb1c4d3bc672280b51d2d38a605e80c5016e38a276fcec5032a3dca739cef11dbe39ca76dc131024a3b6aa66c043019201c2a61c0b71d8952ee110822705c551961fe9464a97306bc0d88070a96f08cc92b546581aa5192a5ac6250c6e116aa4bc5730daa525aa59c0ad01b952ae13f94aaa9633eec7ff81911ee552ae96c94a187060dfc7ef5081a1020e147ff549d8b62198279dcefb2b6a4c4a11ec12b1e75022e11e808b04ed3d3e7a783851e7106d60da81eca90b4ee48ac82e4a8d3011ca34547d89ba5c12a3ac0e1022500061268000a8df3e040ca8ed4a8d709346f75469a36e009c0df82e49dbf))) (q (ReplayFast.packedGroup 6 0x122a68ac7190c4e1884181976b0e0634542428fc50915345618187192ed61c0c282850b1c0e291216ac1c524ba1c6431386212ed61c0c37685370a6a1a14a9284d500ce033c16a86d3113a225c17d950e85ab14142839510838b07140b98dfd038a05cc0b382d51e5e1414a4e42d585aa0712181c7032ed63a22139c5611a2907160e281772fb90716a8d8e91038a50f470e966d0a6e1a1418181870a1206ccb0499932a165464a648272a87b0584bee4303ab8a061a0e2d51b0d0a1c0cbb587190c42189c0e28303287a1214b048fc58a0e381e70381868607071438c976b0e06546c282850b148a0c0c703d4d11f8a639a181c719038a546c2858a452c12061a0e2c6f10e3218a4310951b2ed61c0c29b8535038a0c0ca68836f02c2056c04380dd26ba09da181c7190c421cc49ad85370d0a0dbc0c381b32c126644abd86290c420df413b82ad0606381a0e2c7190c521884bb587030ac246040028733067a061ca68837131ce07128ddc48725d2122c02491baaa2f0df40579258a7b70df4156916b2a2d3a46a8d845f296a58bc29b925d27b6142474883732c5b0a64abf4e919d2255fa9edd3db02c25716b048deaab3715848f353dbaa3658bc29a93db296a061ca68815b06824e82a8dc5372a4a5f72a7fc5612175538692a93d6a95f14dc022957f0a124962a55c70306e5252e28291812bfe57d49cd894aa93b3874a4e4f6980823da2a50c62d0c6e123a16ad18d0a120b5470e86d2a93b1b4c16a88c083bb07741b9543d8e061bc49ad871924ba188431186270c52122c24794ff07a666429d0c91d20b14d0e067988aa5d3121c38892d98c6618ac2454fc58e0e50f2721ce4304963f12963d31906e5479e87494e120d141ce7bf8fc1032e3b4a752c0b701863a92734d0e51cd210ac8655057a0ae41ca8d8d1ab23621b1271fc249049a38fa41bd3a1106d46cea8d8692a1bf19043238778906f106ca72883708bd3e4eb2c90069e5f4c348054849a2d23f0c79792e90d162122699cd3313693d9e37690ea9eaf05bc8754e399c723d9a748c323220a601c1cd8e909e03136c4a84ed18c8646cccab4e91a98e1bc2713c16f1d2d34ae20788d895070fb41f390c29093064c768479d825604c4780408181024cfa23ecf471d2103d64b08fc0810311f4040816501ea11f4040816901d2050c083879d132214f4201845e8f3b15ec29c845f27b658bc42493af02b50b5e382872f128903d623e808102ca11f404080f501d24754c7340f5810211f407481430e0a1a1407a867f0aae53bc8a0853d272a498c203941909120e84ae240f585ae16842ce808108fa03a40a1810702ce166c3678a83065203d43ce86ed2b365a4c0b4855d0af634aa541ca830de10b5e23e808101d21c1416b95ef23aa5b0a16bc08108fa05743828f930aba15ec39780e90286041c0b38f5702d257ac34286f105ae0b7c36882a3128a5114a4e96030ace389a16bc0e905ae0894369962d07425b0c2d992c69f27020423e815d25b13d5e0b481670e393d4e0ca8f569d57652c7f24d2b9ae25564a578c549943219c49d49458da60d24bd8420187ea57c424440f590ce0802040c47d0e0a32842ab857d0af615d4695808123aa056c07b80f5128a58bc36949458e0a14e429d808102b6251400a86ed29552516382808102b603d407b94bf0d0a3aac3698f930c5625140464eab82d6479c7554ee1a6863d4a755d0df22d134ae65085390aea15ec23e870523aa34acb1793db2dfd34ae650855708fa475477086ed0a7615ec38293e70e5e387c6959897194a5474a6896c32bfd387e9a78eaa9a57328423e857d0aea3b8437691d5031e5114b8894a102961c1434286611cf634ac70f81951b0154768c1893b043a0232a50c5bb05b20dca96cd5eb2a1d3b863408ca10aea15f40c78ca10afa1a14770998b1bf93b86650847d0e660d04a2285390af615d438294d102b64f6cb8898e70aae580c2be85672bd6389e6b88e271b5e402477083e91cd6436c67a8ece9f97052429e4d3b816e02f47154ca18d0a3284201853d029245049f194ef08fa59e47e5829102de11f4af58d3a9f971a14650914108fa100c9f1967929de14f40a482912bd654847e58f52a0f749b41b94345868a4202770cebf032a3d9a650cca108fa41ec34284070a7a562c38294d1010247540ad41c5838a56aa650d07b08fa1c1434284070a7a562ca6893e30dda57ac2ae97d30cfe3284770816f23aa639c87c8d3a9dc3101c22f95012d22511471e4ca1a0f611f43828685080e14f4ac594d127c64504a7786ed2bd632840b785510e363b848ea98e71a774b64a50952099435f4c2ae867f20f611f43828685080e14f4ac594d127c65a4469d951d2f62639c2448629194243e413b56918682063aa8ec59b0be25344c73855d288a5ec4c788a44a957534497298bca1030b341b9507ba28253bcbe9872f08fa1c142ae91d520f5227644e86f0a0f71bc469d814924c612241328eabb1ce62f4a684daf9dbe3ffa691c067065911f66918daf0aae15f42bd857508fa1c14b17907b297e3aac460507bac023a5a7e7cfdf1e860bac7e74eab81d6117c0c582d50da60e6c273447d9b5e14ec29c8d230a9215d42bd857d0e0a3aacaea93ef2ba2008c0788a15076a5874a98847c9d5736bc2be85571d5636bc2ba857d030d) (q (ReplayFast.packedGroup 6 0x2449538f2f0c0a036c2878683090a106c3e7486581224a9c30280db10ca143428582651a2224be2a8912090cb036c3028091254e0994243850f2831086e0669227269e57dc10d801f30b20f5c1b98e9b10c918163028091125e14342b08551254e1a043998265224124be30287cf8aa243ca302c7cf01224a9c06d90f30a0a14342b091d50d021ccc1328e970c0a5114b70865d05ad1f3e0b7809102f61f3c99f86810a1a1ccc1328e968f9f02444978043019a1f3a497c17b0ac2506409e847a923b143474b4801862e2e1a3e7c5370ed714d4480473d883a5c9239ac26704c2176a302c16b02de117a2ffc643236a258a27ac64323f9036e3428091080653d498c80da88eb0974133863c81b70244a9380db08ea543c021847d8a6e23ea06dc685012243e406d4477a00e3de40ca8ecc81b711d4a9386850122100cac195df01b611f496c847709ea37ac0b383412b5a0df4110910506e513d620194f52b06106c223816f1ac64a0c12e863c88fb506406d84030086240223ac50d2176143c28686850122100ca7a95830836099489e41c5b26a1542048c1c5012205ec23a816f1aca36040c88d5488eb024423a98bd038a05ec34284031bea00bcb49862b0c6613e42869823030254442138dbf1c4636046a08dff0186361c541812b0e7911d60e2816f0d0a0714048958b080e664c9ae859b0c5636c43768181030637346d48d9b1aca3504ccb876a812307140bd809088e34a5c38a43459d723d840cb8fb0815711ec74b4091838a05bc1a280ab038a143404886ed0a6e1544381903920ad0c468ab971e815702ac0488685272a033c1a286ed1f1502ae05581c5030602441a286ed0a6e101c3428f2f1bd23a5c285891d008601c423887030e2e0dbc1b89181015a158439a962506222b9a238c1c501221542055c091068a07140c08183044a38bc2ff953b043e1bb476d8e8b1e5e142c23e40918a6e11ec0558091068a07140b786ed0a6e07547c54091838a02ac2208685068a101ca79818102de10dc22386ed044a087ca6f847509ea143c286947508e259bc04844f59b56359c6a18dcf1b3a25343b5447188e20224a3a4475868a1a1405581c50302153c0b784471d2e537c02c92d908ea148436486d108e246641208372815702ac1a28407038a1a142a784f50c0a1f3c2868e210a1214dcb16907b2afd1cd639a86048f9f07141a284f5030605bc05586851d2e101c29b804300e23cbc28586052966158439ac6791e3913d61a281c509ea1434284821f0a9e14dc71090392c5a55fca6b837289eb07140b78e97068a087c11281c5030605bc0c080ab0dda3a2c797850b1e4e3cbc11284f5043e019c9298735089a586c00f80b104da4a0c24147359e8e3b6c72a43af82a23c02055c53708f60d1429b86ed0bfe0714055865d088216f40ea9265283214148c09807273902ae0e2816f030606041a285ff0a6e101c05583af008a1424286850f00e23a4406e8e21015252ba397c50d0e690ebe21386ed0e5e0ebc74b472f9db624bc7ff8fd71de63f7c7248f951e86290c109803d0eae433c3b38ff32b7220021d7c6ed1db619742f88537080e0ebc7188459073a52c492996251e8e39521d7c43b24a63cbc13685610e0a1cbca0240ab838a060c32e83450bfe14dc203841b08b20ebc3e780450a1a143c0388485090e02ac31694ae8f9f07140b78e97068a07140c18537080e010ca5980708e6b46f439a447b8a1a388491a4345838a05ec23d850d068a402a39ec0410e8e01443e787db1e550d163428e6f08f6143c286873d272a132c06794a1068a1bc239ec6850a6a071473794f308f6143c286818109f2109c22090dd1cc243dc8348a830e793986095879d1a860d1239ec2150186010471894db0e7a1d1c3ab87d30f9e3cac730828528b13cae1ca94dd078939be0e2816f1cdd11ee0e2816f0d0a11ec8b48d639e5e4b64494447b838a14d43428e6f1e5606440ca8e8d2686033c96c847b09aa553c6b18447152d3cae3428f2b03264c3496c8e82a8eb142428783a3295d50f69a69419b1c2402a96cc479268548d681c90ba9cdf39bc28691e6a37b1c1409e9039aa1640e2827c667209d232e04e88ca81e71b440794cf587c633d27f1d6f71fc525860a58960a3431bfcbc750818c92525a74dc2a91d353ed617f8fb49153195c4544ffd8cee3ff2214c64508511ea61b187a893af011c4eb4f8d86d63e327e2d41925b13b7609194749d7704ac76e4e91883a607a70fc6753139387609c924c8843108475d4e0786d648d247dc40311f5345603698c8934302f44d04cf5818233d2163c6d9058d25be38391a0929718ec8de48499d9e40240c98fbe84e720942ef8c10838b071437682731cf90c0e82c9689215d09ce70e8e1b04e607143428535060653c44b785372a4a0d14424816b1e5d212623b918129a60d0c84043039c36071418182db11821c1ca5543039c3a0c0c87943458a6e631c17d957e860709cc0e285372a4a46041a2818685ab15848794273838a49749ad91250e32189c31083032ed61c0c376853505aa34540bb94a302d621244de85050a1646041d185d3148a0b34139836f12961cca68ac1c50dda0b5438c862106065dac38185371a2a566c1b8836f000a1cc439981870a0a57fc70f951c9a2b0b5438c86270c423454b048a450a16) (ReplayFast.packedGroup 6 0x19ccb0387050a6e189c31486592f4e0dcc1d1953123020b3415382a5253a1bc46e8802710e602a413b486590ca581c35386ab0bba1b4c14983af18ea281c65e88730fca13146234865ac0e148c1d6895f10c930661aa852322a22d4e048852318312b6614b83ae8ed7193c24988608d6b06a45a941dd8c4e18bc355405380a60dbc650805303ba1dac35a8cb50ffe21c488691f323ba31bc91f8cb08fff0d54a3146b58a4606a435a8b530a4631d491f938919851dae650805303ba1dac3ff8ad911032204c8c888326ad2b6663f923f12aa335c6be8c508fff328402981dd0ed6104cc8c84db1a1e552c5d786e111be335a3b5c5231ac507761aa836f0a4607746659151196d077629184db03ba337c36b82d3190225546dd42d38dae136c982805f102e19243fd8cd309e20e9438941dd8a4606a499e9237191a2554bcd8c6680a71dac65085370a6a0d5429180530cae477c0ee8ad913d60b4c3ff8c6e95b3477c26d856b2a962b640a892fb24aa150256cc3ad0ffe2f722b5c6bd0dc20ebc41241dd99421dac029865723be0d5429181a912d615bc370882100222092029c56b00a62fdc65a86d703ba31bc91f8dff0cd632c20eecbf7196a1b5c3378dfe80a71bf429b853506aa148c56c805303b92b66209991918125d2497d456b86aa148c2b581a915b22d4e2b7874129112b66291939317fd1ad60d493cf23e515ae1aa85230d6a15ac0d497a9246e27b45ea456b8a4625542b546b58d6a19645a9476b994214dc29a8d350cae2b6463c876b144a31ea63cca0f0ffe31da3b5c65715b2602c0b7982102f606a463c867510fe1dac3534c798ac2467c5f34ad98cae477c63c8c0b196e2b6466c4c798a4631e269ac3551a6a373e66f8c0b2ec232da69ac5231b9e34d46004dcf8a46454429199389a6b470c66549f58e2a27d43874d0f8dca552a56dcc4915ae2d0401a8cbe913b17ec96643318dfa1b849c091dc85a7602c1b8854f05a60cc444e8b37195e2b349db8c3e913b19bc26d92c12a96206440b86b90dc22274b7d8ada86632fdc5848bcd06621b7c9814c7b99021ffe33a87ff0d4d2b66209870130160d541b8854f16922b841698c53052e08cc66986532e5a2b6263cc65723be602c1b8854f05a631e469a8c7b1a1e4cf4558889118b534d63808cc515ae312465f866d213131ee59288ab16a131e66008bd71156304a35acdcf0be634d20eec35509b6077436b946310ee21c43fd910d09e20e9438991dd0d6a48fcc2846b5984a0eac63c4331af722f320eecc511812287463f8675247e335c2cb866b0dc20cc466885b90caa17ec0ee86a9097601c2198c4db0db60eac32591090efe13c419885ab0ff9014e32c895518fe2f7436b946300a621c45c3910d23ba1ad463d47ff90fe21ca35ac0610ce217cc0fb9263098a1aa22b5c65906aa15ac5f282370d6a1b8424888250ce217cc354456b89b60d54ca985f513be14fc3a087ff11061874205856b225e124419999350d6e4a026ffc053173e4f4437092af196111ee32c85fb10e6131404f847a96a74b046878b5332a62f5269acdcf1a6a19c4c3b4dcfa5821344ca986e1104936ee629864f0a8e21dc3fd84f1074a0eac3898cd29b630ca40384d9da65e4b026a1c8730d4d2d4e8e48b530e1d289e18b8a26994302441aa852319420dbc6b34ca19a8602442918ca106e202441aa85231b3a36ae6d58bfd196606a49c94dab9b565a844f68bd29b575fd46034d9d983a3324632973f16b535566aa8cf099430d546504d8799ba3074bd48cc89a8702441aa85232632350c6b3cd671b0e45446598add046e075c372814b28262eb26c3ccdd31b633226b3ccf119b6331c6b1c1a91abb15bc3a085f49aab1b5c66e93451839350e98c809106aa148c650cca10dae350c5fe93451965350e26d8d432ff622e660381a91171350e66e97a91839328666d8c1998365ea46634bef85360a5c57c4a8397962a4c5fc8035160d290e324805e8f532b7463e87a91965257e32c98ad0d561314439494da63a518a169c6bf0caa0b4cae4931491db19243bc48b99832301a386c64d0e19227658d8c4b187e313414b859526dd1d46119875090cb2fbc5ff42d38b721c4c16993c08e7b2f743d48a948d6b15ac39e88210d6a1ac49d847a98ca2017a3b5c5dd0c0617ec4398dbb24e2244c64283ac8e7b637c2b540dba1f23284cc540918122036ca12873d0c66188c6fa83a5326a382c6fa83a50b36167434285350a6e1f3c9838fc52ab2576a39ec6850122100cac195df0122036c248859b04fe08b433390df0d2603f442845bdadfa061a287c0cd25a61e2223dc73d08b50f3eb578fae84fb287c4af88b90f5223b206dc6850122143c381853521f20dc41b780db263235743b587cf08f61a0caef827d0a0a14342858f31148a1224bd896150b7a1cd4469427d8d0614d43e7848725d2591424580490a0e0f4c1e780af0c762404a8b923900ce4ee413e47cf80863d2223dc6850122143c29a876b26321c0c23d85050a1a142c8c0860526b61cd4a87447b8d0a024429a876b21f211eca0c476ba1f2035cb3093708e6b1c0c39a93070de2089c44e460586e20dbc38187170ac21a0443387331e4a11d49cd84248a1f024428780cd0086024434290f90ed5143e287850d10ca0244953950e8a1f143c0b790f28a1f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeac73c48b9865636c23ffc7ff200d224e43986ee90cb131425f8070908301b4c47481584222aa23ffd0e50ad243b23f2c0d501051ea6209881530351cf61b18af48e6b157c87646f98db61de223dc60108f518162af90f28b4b0df485d43438cea12bc1a189548adb0b041258a6689d7136ca2144d3819e134a23ed0dd21ee170c82343d79c8a51140779548867b3fa47ae81911f5908b61f183e9217d023620384030d59014e50887c3225100ce02980332ed600cc0468043008a05ec0b785a68437284c1d5898e811b014c019976b00a600cc31586cd0d9e1b1c311818102f605bc2a78183011a08b429b853504364842116c18102f6014c0b7854f0306023401986cd0d8e0dbc36785370a6a08b43e791750a1a4f6c85d422d8c56188c35386ed1bf902360198df50b36024404680db999e0eac627408d80661b34029859b0d8e0dc4aa2836f1bea00bc29a959f0c561b3c2ce859f01220d542918dab045a577c39880db011a0f5c2868e291a9a37f43768d45034b366c7118211034a2aa210dc50d22ea599410d95f70d55086eb3286a9051a4ea2054c7cf03aa1aaa029c0531c3600ca029c05304364844286803302f605bc054826b8086169a10dc0331c36014c29a80332b3e1b342a8818301525efc2b0996a838b4774a4a88248153014c29a80332b3e18ac31986230a6e15440e284c508fa350a029c0331c36014c019862b0a460d5404885350d9a1b1c6b3959f0c661b3c311818102de060c0e2808dabbe1cc4c4593430a1a01548ba405381220d5460c8cdb04d6301a019c03306de00cc054870700a6364c908833d2301014e04680a906aa148c10d8053196a2b3436b86510ffe20f44388cb1221a48fc169d1f318dd014e291808d0152086c02987ff10e247eca4f405380a6023401980a90a46086c38384eb06d60b4a275c675247e335c370866b2ffe314432c9657095e106c28583438f121222169cb4709b64ae429b856118fe0b4c5d784db255e1692169c2e90dca0c5ca0e893b1b9622f210dc355196e337c1698ae109b61b5c64084fd10ee1fec27883a50e26334c1d58c530cb212bc20d81c525b507f637282951cb902a60468091196607f40548cdc83fb220466d40338066143410d81fd301605bc02985370a6a1f3c1a141fd843600cc04680530a6e14d41aa81fd0ab213ac50e83ad13d626ec97a860d00bd07f604680330436142c03083551b9e07f4b508cb5159a32c436b92aa83fb30244128a950dae1b8433597e08067086c02985370a6a00ccc05817b03fa13ae14789008067014c953803303fb01140218013002a056c07a40338436014c37c85350a6e014c046821b24220d5401981fd09d50b360218049090d00ce166856d0c0a00cca3146f98cea1afc29b853506e61f3c23e91ba8c0b32d426d85a599ae4adc63f456d97ee1cf460442cd981632dc66f8cd919022b8411986512f8e13f210dc08d012232cc6038355059a15b4b508cdc811b086c1b7808c86874a9c74b421b8b4a023402992a70436364c908834104ca247210dc08d00a616943028343133e086c15492a70e0e460450543438e0e5f6428283428c0b014c95386f8843702342d2821b0c0a14141a1899f21721c1c19e86d286871c1cb3183430da518162d2821b011a0dac02987072cae267c302421b811a0dac02985a50436181629b8535051a0a3c03884ef0d46460a10dc053011a0dac29a85370ac2086c0b794ff0ac24a9c383951901e91696046836f011a4754046809106aa148c6b340ab8352289a046c08d0156364c02985372422493428682650a6a0a3414795ad1d2d02ae04680ab0adb577c38280530a6a4c64340933f0e66141428591810e6a18149ad40ab80a609fc1aa85a516a50236046856d301605bc029817b0a6e14d43e780aa8e5f19d4aca4717881e445a2b6c0530ada148c13f86b506aa0b5c6b18bfe8b4b518c43e87432f6515b6291835522a2307c6658af509b60544a7085408ad70a34275c28f00e10e8eabe9946811b014c04680910a4613e46c3827f06aa0dc416b8bfd161e06a430b896b267a24fc2b5408d86aa0244029827f0746148c04680910a4635521d1ccf118360b5e0d4801123fd0236a3180331171014e02991d5011902a60488cdb06aa577c3d4408d80a614dc04686731b264844282850d0152001432b889305ae1aac30183a28153014c04692110a1a14146c986730a6e02a435386ab0c06549c16b83a383aa3a5a046c08d00a6024460395df18fa32cc1aa81512e8e2074433924327e601f2166cc0706aa336c135d761196508762a88da0811b02348ea8052811b014c16687050a6e02343398d932422195c8de8505128a224c30186730cae1aac0ea8005035224a2046c053059a00143828e892bbe14dc29a80910a461cbc99f85050a16460414983a30e0215b463981a90d02219c399807d04d633042cb86e906e201f46398355167a4e6c79286df062e1c5c37891832bea2104a6f821d016258c48d38e71011a39e465d8e9d09d616949f54717967a17743768fdb0e2e4c64573933484d7174c9d385db0bba32ec13587e5188a197c92e863d087e10dcb12456d86aa0eba1d1cbfd17c64b040d491fb104215b498c890e859b014c382853706aa148c60c86732422577c28280a90d562194248894c8153484428580610a0a) (ReplayFast.packedGroup 6 0x166c02598bd1a8a06946fa859b01b5002e9628002800f34841318da280071bcc37780031a2605040039715064616742d0957925ce18ac31a8db304ed001e70d8d13000605fcad981810c6a1b3c1a881410c461bbc948871b1b66002c6df80071b5204a404c81031c0504a601f8df5005e0114024812915d60e0c6ac8cf71c7e37c204cc9a7019e45aa003cdf5005e376c6ad8d4f19fa362c6d68d9f07d6092c01f8df08007344cad98141000e37d41d2859b0b3a16842cf800302ce03a4b8a82b5064655e4135961d2b52059410d802700e638146cb8d071bba3694215809884d7344c0b480039a2609ac001818b05b646346a8400384d656646c286230e36344cad9800284d7344c0bf8e1a83df36fc1c18de483db5a54172407f9bea0e9431185a11a79012e03f8d77018e35b2003c6f30096001c31181651bea0e94319881102d211742ce81412e2a0c8c97b8cf325860ca42cd86ef25224df48f180f99bf6013a025c8110dde03e4025818f04564a442cd859d26fa1324652800703da0dcc19595ac83db212c67c40f990221bbc948859b0b3a4df42608aa9000d012e00388110b36188c2ce85770a9615340b786ef252236cc115937d247a13246dc965111ca354c025804f9bea166c4c283ab13b1012e37785a10b366544935804f1bc9001e3798811000e05042cd859d0dde4a44115937d0992478c472826a800f1bcc408862b0c6a166c2ce800706560ca437792911b664df494e91e2800f07b46fa88110ace00bc2cd86230b3a1684ac780f9030e15dc2a686ef252236cc115937d247a13246dc88e5330e001c6a985a70086377cabc804b2ede384a06ac0d5014103e640880d50d9a1b3c37792910456239407c81ef0b4d2bae6fc8df4943337d41d28dd31bb233f468f8cf51ba920463798d13102205a42c948119f9a36545758d132b66159c001c59d0b42000c1919579282e04a46a48d4b1abe001c3778d051bea00bc2ce859f0e9a286440884f92c322d8c1c185a724a609946df4b639af2351c5b18d7480071bbcad981411a0a463409480032b19352e6b78d5b0322352a001c6350d9e0d4400182fd1eaa380ea3c94a5294d000e1748d5f000e000c6d44d959a2637d41d2962b02ca3654191810303de505c2d34d95a31a528c2d34d5f9b3608146d44d4f9ade04cc6ed4d3d844659ea027c6cf05ca166ca3c94a720220e0c027420d9bea376c2768d36809737d4106804a943334146fa802f143104a66a781289a43010401d8d2094335dbc50c8d789a0b37d41f483eb1c0533e61b5926b00b2015c196484b8d9e49ac1a08f028d8f1b1c02382632b26212a0f6cd3d2b7d000e01f8df5005e1d1c3a4928b0f1e07b477780031b2a584c67c4a199bea00bc3a3976f2516380c6af8a191a093f362c98d858302344e6fa83a51a2535ee112982c9ac3089416f4d519af635840c88d50825335e40948d469a9300fc01e8d48841b08341038d8493331a0c4cc4fc180b6015426a4fafaab2665c3bc4fad83ba61e223fc47f0cea11e43c486aa9f4f11e42654fa1842e0824107900e9b7736ec7d0434b8e0e0d2cafc4f9985d63f32237c6750c7a11bc3554f95a07a3e647b04f8b8d321a7cb354f559fc23d540c88fa69bf30f841f58df89ef3469c08781df004a0ec27afc42b0ad93d7604880809e9319cc33a8560890709b42414f47841650b2798c68b21493b6638d80330de53aee25b85889b9718a4949443d8cea3b0c3554399887a0e621a3c707068d08f675d823d1b9604a476c4f2b81c2297a794cef30ba93c9e10a97869e4b14dc29a80709e3b17c48814f018dca4a248a44ef38bee5972776c06725593b6e622849318e53b360e7864d04ad275624e89d49d6f0a1432388269a531b9c6944827904e15c2454c671115120e641c92c09d3b215477d4e9b8caa5bc2748c5b9197d3a2e632910919cd0176375805c88b7130432c845a8663165c198484daa721a4c049840b313517e62ca884c879719ec1e585f70ba507d60fa85f90ba93a2645c86f29d0304eca864e71a20e1bba737d86124e539868e6887b23ad397644288832fde409a72acacd2bba2e7a724c6db0fb12496322892486770a5c19d4e318ae6151c32887789c5f18bc22a4e2d8dd60a6c9344e29a48621f44b14d4d9a9a3f5244bd2df0de20ca444b4969807625a26ffc2a9061918be313862f0d49373ecba98789a6b34d47f54d4d9a9a41b41c2904c9b973aec11e8eec9b77082410990369b6334ec05a8e9e9b5754bcc1e4d8f9bea0e9483e4d87a346549207bc0f72d85348ebb491a31a4613526bec22303bd070e74081c29acf4c0480549b783825a521fdc3fb1f811a8696a86a10f110fee8348e6d1e36428c84380e3284226da1ecc3d907f659da1ecc675091659dc2f983d89ac703648ad4d55a14263ac8334d4d8706412269acd352a9e3ca2182c0f1060a04826a1d90b20b134d60c88f5e99433adc7af81951fd50fee1fd848698f72a9c9788adc876f0ee41db806f2ba531e61f983e721a5003600698d498331b6cc7f4b5380f601e44214aa981aa3d3a0ecc1d905bd23b632888ec942709143434a0b8cce26ee37197fe933f1b6cb9a495f9e7a3fd427d9000929b1c046c749458cce60ca49fc2a1064660bca2d49298bba555a48ece2d2415204e3288812920344bc9049434917b)) (q (ReplayFast.packedGroup 6 0x2d62163d423058d146616d86f2879727ec67442c78a9a4ae42a5851918ce319436b8643308e21dc43891fb258230bc93a86d71702136ca1f814b28962c941b28317052a50048f482c7187a318407d8553079655045dd4921a4022f6228cc4db0a9a4ae48bf8819102e1f8c3f6927527b233c45e2851916ba1b7ca0091e9195a33bc4908c8d24f6154c9e391d907a60f2c25c935d2402147a490c4951fee24849af8ce88a3315349ec917f102e4924207836b28960a8c0a5816902ae0564170911b0392088c9d68ce903b62f1426d832b1a9632b437581110a3264f41dd80a3274e33bc9e18c8d266253aa6a5d1851309184626d866732122dfc3088b229a930d5c8f24d47839e02626a2c6df052a136c05497fe9a831c0c32d81c29a7f155c2c84d3d9a06342269bc5dd092a19a43484d3186b6442a182d0ad2aa6047c18286f7142a5622690c2872edd120e0a891528007000c241447f800611fa1a5c0030695347e00194fc9a33000c7c5446f800611ba1a3c003068d1c4600187109a2b000c74048978006225a689c0032a291a8600186a09a1b000c6d5434380060d0a3f2c0030fc9342e001952e87af000c1eb4475800611d2683c0032c0934160018e7a99fb000c7e84cf980063ed2045c00301152a5e0018a969233000c48c40838006020a460c00311811146001845099ef000c7a24cf58006547a269c00309a533ce00194ca994b000c92c4c6b800634525ecc0032afd2e0e00198c696c7000cbd84aeb80064812554c0032cd5286600197d493b3000cb3149bd8006595a4c2c003275d252600195fa8f13000c3c448f3800657ca474c00329a1236e001963a859f000c1674895800657fa437c0032bdd1a6e001869a8a2b000c28a484b8006542a40ac0032a6110fe001843e8533000c14c48118006534a075c00301d52026001918a8ecb000c8b646d38006460231ec0030c791b3e00186d28d9b2ab48f58a788d8f19443278ab08c6b4f0c404886e8c6731ac5c188f917b118ae8f58d0f19110f1632c9568872b0e541e242e785ce638a311c6670cd633aa308c6e5052a183e72e91488b4f187446c459d800619d4314863b0b39168631486310d49167e090811f00360194058459d88fe12222cdc1c922350ace0018705056515b64338b848a3332b45e284dd24965682287cc49092a31da22ed83318750f3e001850e875b3dd48014399a9aa2092188c3cf1fd50b6e00189bc80970fa402542bd9b9e121a135c2cd0621096e97f8ed88497024c6d8409d824e0272112c3590a31086e042839883eb19f40fa420da35a4c8c8d541ed87c625220d2c2612c4904a601590ce81f31bac95140db805a2052054c6110c1d02761048ef081331b6c928404f82725492025c42b0182584c94684aa8073039cb1f4007846617aa001c099000e00e4001857d1c2d001e0018039000e05d431a86cf0b36188c025871b02c60d441d6804f1b120b8478982bd11ee236c4858d0b112901fe1b08d18809f012c001817900fe00e604c80030dde001cafe8049008a013c2bf8f3f0071013e0278df5074a58740038045009257f407c404f809e02660038a290005013e00180072bfa012402285790a9600e66a9804e800f00e4001999d1c36001c93380030072051c2c1924d000605d40bc807f0b42188c2cd86cf05c2079404c871b1c0501fe376807f043500e601c86f281331b3c1708d8f1bea0e946d68d371b1633f46e9856d1b8900e670d86ef0456001c311871b00061b3c2cd85a102ea499c10681e105ca380a003c003000e051c00580390b0e520201cc0390de200e4001862b0c4656bc35281770132089c9b84039800e000c36786ed14a204a4025817302ee0b8c01c404b82f6000a01ccdf5074a58746db8dc91b2e38146838f5f1a7d001e00181731a25000e003804b0b3616840d286cf00065a5416f4003813a000c00a96d3009634c40d286f11b66000c04e80431f8a001c6fa83a5057a239c05488f303da238cb0e8df5074a18cc31184590072036a0f6c04b034a1bc46d984931c1502a604e804b034a1bc46d9800300863f14473859d11fa0124299922d11d1027670d804b034a1bc46d9998b000e188c38d80031bea0e9431980a92ae2116412d9513027a02740b69146815302a400386230e361542054c04b034a1bc41148db30006101ccc580070c461c6c31586cf0b3a167c2b385330a7663c4054942525ca0b7c50c92671c05069670d81a50006001c37695b302fe086a0d2c0070096166c2d086cf03da069210dcdf50b3637947118d0d25de366a0f7c0d329f506960258003029224ec69880070dda5904311871b1bea0e942cd8de51a82366caac928505862d3a094c62b0b36188c2ce86ab1af61bc206dc16d0251012e00381ef1b0100cea778290800f386c0c08006801714cc01940078096001c06d8db30de1001e02586f10006002c0b78006801718ac2cd86230b3a509411286ab3059001e025800301b616742cf800b006663c400381299bea36047058d9b1a8235946e6820f0eca56e206dcdfd009705bc02540999bea0e942cd8fae8097000c0258581080600cc7e5404b80061bb4ad78df5074a18cc311859d0b3e002c01998f1330e060cc9a804b0d8e369c6fa802f1b02382c6a08d651a1a04ac867404bb30e000c376862b0c461a946fa802f074a) (q (ReplayFast.packedGroup 6 0xd6c01b4925904a20fc5ef89c7178d201e36b91d5100e249448498a517d124965bb8b6517420d6c6da49098c6a34c4412486d896e34fa30fc36506ce29b22cdc365280234c43d58bcb2412475a236c3651485117614a83651f4901fe03f8ac085e7166c2a682f308ba152c6338ccb023211b4bd196ed3246307a236c54d19962f142a58c6708da307c1b5944b029605a49f0911b06520cac0e4867723c63bd474d8ce88b371534179845d16ba1534179845d0a96319c665811922fe15342a58c67178a206440b8d0324ea500465687a719d2342457a446d903a490c9398af488bb0bcc08c854b0a9a11745d38b7f22fe473444491dd1afe2ef222ec54d05e61b9408c86850a9611b426d954b0c3e35fc165886d096e1f4493d85eb0b36317ca25866b029611722f5d7ff0c2a19ac6708a470bd521b66168d73190d187e342861f096e1f4493d886d1646316461d89058dbe165407c486d8dca5ffc6a28615121224142f58b4e8c3f136c372954b185a3514595446d82320bcc2a5854d188e187c59f8d7f198621b41b5944b02d24f8488d8329065607248f1859108da47749dd8cbc90db330c3358bff05362b54ca392432c8d187e179854d02321b9495c86df052a187c25b87d124f632f464a859509b24a7a30fc54d02320bcc2a58c4718ea5074443888515aa340c93a8d09280232f43d38c948b37473c5ea426b89ca07ec135450f86ce2a4a17fc64f0c923102179c54b05e60bfc500850f0dae1c2c438913b28721af43728b65328e29fa236c7a70fa2159217fc2f30a9622044368d99006d0bce08c854b0b36164426382f3124a0bfa179c1190b36164426384c9096e153495c854b124a5eec17985f303ea1bdc8be8bba860b0d9c02f42f3924a08ec17983050c3d0bce35f922b05e604ec37b965308da347a30fd3d90c3d249632a87132db62baa2cdc1190a9615dc49286771d360bfe6bf8a010b361b5c17f459b98922b5c65f8367006a475c5a0887928960dac68181690b365122500c6510c9e2a9217fd43923c20bfa492c1191afe04642bb86771d36153495c854b27b2220430fc6d709b656ec5c08c6118b62ac4374836703ae557c0a5944b16490c165cc823685ff1b945d142c78b2e187a0ddd1eb16c9046616382ff0376219c2a68ba70a96311c6638705023261b49878c750d024cfc20684950e6615dc18289250dee5c5caa982611f0124962ee85f11c9232f2182ccc7092a2e9cc3683051ee506ee163886705fe0b1c0dd807d0a9604646498d3123aa2ff20ddc2c705fe152c08c8705261e4754340933f0e6615dc40381bb179630c46988b76837712544928b6506b606ec84b810902de52c2492c4950dae24945f4829b27223ffc0c881ba924b04440ddc49503763dcc43c89250609201e5c28c691a622f6a17fc2c705fe219c2a5854d100e318c03e8a01023232a2500c11122fe205c924930f19124f0c67593bd2a6a0d3cc888c1a900f152c08c854b0a9a4c3c4038b7f187630b408892c1102e54d48ea959c900f4c3c8ea880716de5c1c5444807900e2fccb838ac8900f45fc40b924910321f8c26d86eb0222140ca9a83bb30722f9424a93c31fee20949d38c1087ef0dac9f042ff858e152c1fb85552bbe4ef42c8988d05fe0bca1fbc3f70a96219c403496986b60d94587480780fa4c3c36b93d9185630e49609911102e2f4c924834f27864ef462e43f78a960fda17fc555277a61247c482ff0de512ce43891fb258245345e343f78c864c3c8ea86d727b23dc4c23975d178d0bce95083f704f64bf49154119a61e15549de85911f12623408c92a1004609ea163c54d058e12cc6658cc70a96311c1798bff08522b52179c54d058e12cc6638ccb31aa221c41887ed0a96311c33382f3100e16442488ef915a9201e27c8645140a28042b385770aa631d424a92072e3a02947ff90e303463c9a179ccc72846332c64a86e309b222243bd8885249249d444388310c8a199c5d3986d280227cc2818b3f0a52149c1dd836b2896052c0b691ed0332067c4038f5b07020e0c17991b1240e082c4b444b3858e152c2598a0d188a193c0dd86d710e2443490591f323c2324c6398cc1278e17742f8992d1975283617384b29413220c90498e289670b1c2598c010a9631240dd88712276143ca2f8b412a562b5a287cc010dae2ea49d98ad68967508c163854b189206ec43c88311992143c2598c7731ba2b5a259c59117521b5c25984b91d122d0418b91ef15ad143e2a58c49037621dc93a887910621fb43f18a0d1412159c2bb8b6b09f249ec2878c771ffe438c3348d25240e02940d18d2096d72ea464b940102222d041b5944b23da5d947ad49a39b6a32fa315c67b279645dc1e989a309ca455a163c54b0a9a0b1c3158d4f16d6136c30897fb1835353e6a784db2ff664245e94d4f881e64625b5d7fd17a918ae163854b0a9a18ac5b58c67183e5cfca2f8b5c96d74f646328bd70c8623ba1afc1510dae0a5c1af854711b221c430e97408c570b1c2a5854d0c56319c436cb81286e2f5a315c2c70a9a4f645e28c1f2f462074921886d15e90b1ea1182c68c23199c5b542c7858e152c2a6862b1a9e2dfc631884f09b61844441944b238e5d4a6a7c2370dca642403e462b858e153426d917f239a22249ec98d500fa0d3c31586e50b2212e42598d451d12) (ReplayFast.packedGroup 6 0x2724be09071062e299a4c6c28512da29e430b8ab1162e2a944c691d51519263626e86eb02220a6c0a893e50eee1eac893838505e125b6142861710ce2ac24b4c29706ae199c18b96b3256a3c043e097288c2f0a145528617151a5a840a8835506b63a1c6108aae8d9b054426d93e48c2f0a1411d868512d20dbcbd68aa514f21b3444191c70c2e299c4b693728c2f4d4430b8aa692d30a1455799091549238600294f88a0314041b7935111c225a42808945af5a2de2470c969162e2384280894509b226324a2c36f1a4e15346108c3f2bba2514c918b1a931b25a458b86e311c246ac4428887106214041b7898d181a3e346108ed70bba0dbc9a8938f130a139c1cf939e98434d44553498d852a2632606d3511635263637e89e92bba1de24b4cbc9162d2386280836f162e653c9a98bc9189d14064b4850111c20dc4ca78c45181a2ab2280c9691842238458b85010dc646ac4458743110644bc44388310f2e625c553898d0d25140658b84d90dc646ac4458743110644bc4429249110e20c43cb85250a021a4c7884c21962e1b8c8d58883238e22149248887106225a447083711dae4d44553913f07763b5c5538b170dc61c8c55284d110b22a8489c840b09224f52470cb170dc630846188b212356221c41888e11dae299a470cc21162e30c459086e32356222c3a18883225e221c418879711c2299c349c6670c8e0d641198225050a4f5c70783890d260e3410783f102622682618cc21329e0d54b508b189843352458b4969962e1b8c4b48bcd179306a49e949698a9a4d6cc0596bd179e2f4c54690df1606577414296cd16be25a48d84b7582963a1a58bcb75154630ec0298b17190e2f225bacaa318764d4c0294b17b12e2c5a551cc3317920d6c0298aa3187a4c3c6108c331792219c5ba8c3108470a6c0a8842298672a8c8ea8c3c954730cc61c8c351792349482786b1154530d66198c3906b630d4358904e986b30cc61c86670c864af2619cc3317920d6c6198bc92d4230c2619cc331a4230d469298f9235230da692c3552c8230ca690cc330e0e0aa41cdc713142a4b241cd971098672dd43728aa297771b641b2969b0e1d2a8e11b8c30942304642c54807824203c440340539866014c5088c3d1862136c74397fb15452e8e1ac8b989547648c5e44a1194222f240298c3303522a8c61d8371000a2eec7f24aa394222f24551964b17452846be080539866348461d8a11187a014c58b83651a4a2dd469fc317203a4aec3e14d25962e2a8c1b294130296075c6184053962e30ec5e481a900a62e8e4338b7494232c5c6908c3b0db20d946928bc9052e2e8cb468a110dc2220c61b92af31aa30e2692cd2118762c5c551911910e2443432886d906ca47cc41e969d184230dc5258b749a432c5c6198c8717920dbc6188aa3329e30e40d4836317321f043e4910d0e82277c2b78571187a148c248800525b9321e1ab8297075e30c25ded8d5221e2e625ddc35915452e8e5ba86e515462e8c61d93b527fd2e8e1ac984130ba19ac61c88a9186d2e660d4970c972708cc14b835d26c92dae371896a96570d6c996853e95b706a47c84a479db6127424c8c2281b7049406d4969aeb62092319cad301022b5a27ac36726960a148f84443910a213a21ac443086a18f20fbcdcb04ed0696203862f32e505fe2ba811880c7018ca1181ef023215d42c085330a7214ec031886702fe07dc17395a5034a428a0fbc1a512d2428a0d2c70906e505fe96f817f291e060c71081f682ff0c8c150817f2c0206948c341f786460a845238d070349018e0f781190a6618cc040857527de07dc2a58063241e325c61e98f31e5d07de2a581f717024f645d441f78dae611c79788710296443427a81f68c6707bc08c85330aea4fbc03e933f241e324ca498caa8c3f13649fb89f3100a184c9b641f7b0622e4a0f7c1c50be618cc59595690c522b6c15481ef0dee5234a1441ef8c662b6c43481c50be62cacab486ad0ce24b7c0fb955d00c2585c34285670aea14cc29c853b275207bc76196030046046c5b58b990c3e0d941b38a6b320e29d25ccceb11cae4254847804b80ea012a5b5c16f01e92b6e0e285f30c664b7c56d86f7291a51e4384837321152b6e0e285f30c662cac35695690ce2491496f81f72aba018438485750a6614e429d93a903de3b0c56d96030046041ca2281849657160426484c71f1e1bda319c1c50be618cc2c085390a7615ac3564adb8d7e06041b982a106464b7c68582e30d321a7c96b89b70c792a0e33a955a948f341c8c34a018dda49f20d2c1a5061d24969df8a14838b071429d85390ad607142c086ad0dda15d493e486d87824daa0e2c2f310ce0712259d47906bf23b425941c585e6517c96486d70a9a152c436942311da51e42a38871221a44ec0e2835e90db517c96486d70a96508c500861f1506151c438910d2276525456d435f8d8e669401b8bd706be2c92179c1191afe18cc08c82f310da62042a5854d103e1bbc2ee8a4723aa136c4928bf3173a52dc5644925924a0544a1f881d24864f5c5448abd0c6a2bb2523cba7192a31d431a8cc28c6704646bf8632948711d435544b38dae00dc2598546900f505caa982e08c670bcc08c886d3102152c2a6881f11da1bbc2ee880723aa290c319805f28fe526a521c6d7124a64448808a79141b)))) (q (q (ReplayFast.packedGroup 6 0x46c09d904b2c023bfc015806b02420ba4022812b061240dc6dd803f0e921d343c78769036a0bee75381931f3a06840f2cf5720cd06d677f812b036a00740438f9d2b725d2c80a82b503bd06d60da802681e3370c42540e78256370c09e82fb20d2416482595eb2baa14344e795d11f3a008407880e70612342c0c98eff1b763a9c0f288670ac615d483341e58056370c23c848120be417451987692b72405450a81e48a3702cc06280b108f2417a17dd05929161434834412b9b8604cc09881250256418c8258f4b1dfe505cb0082fb170512ce1159144873754246f795092a0d0c160d08ee085ff2dd48cb407f8ca20c1201ac07f006a086c1cd8d93261e0bfc1bc84b287374f64592435f8caa16e410d86bf113a0e6c774939c80ff00d403f93d905fe4c3c36b81c504362a8c1b2835f10d2146c02f8b730dd6117228dc6090c9203e45bd42ffa42219cc964857b1d3501fe01a807f038a086c17f8bd706ca146c3e88c2f0d8e017a28dc3651546136c36b8c5b0b2a15cc07c8871170247ecba7854085ff00d41b2803680ff0a5c9f840358dae071410d803505fe146c5978be9052e01fa28dc51b160e34c44338af88a370d94433851b1a62166c8eb8b768b3721c489d952b14fd146e2cd8b6487971bac94f42ff86f2364a01ac6d70df6071410d86bf192e624c6248b410c9e0d942a3887910ee340c3fd8035198a5c64149839b197e0eac6979448806b31245078b410ce2491465f803515ad07160e2875484f7332c5ae973f183d07be33b8276838b071410d827b03de229462341ef8c06187c30094b9038a086c13d87a718821b6cc408c490be6310c29982ff03de1e6c7449229163109ee452827a868f3e3c379427b84f607142f9821b09b60f2c1a392b718bd0d1e13d86030c3e1804a5c8346879709ec301861f0c0252e41e581c5043630b41a3c1ef068d0f2e25b927a868f180c30f8601297207142f987a70a66086c28d879b0b263a2424886a30d2e0d1c58a8c2d1852309c36f836525610d1e26d86ff0cde104cc8c92a918be316459186e123ba1b6c9c1872d110a2f5405191e925a22dfa13dc1c50c3e180430187a7310214cc10d8c5b114a319c32494b903de146c3cd8c2f1d12017c1b28b24838b2294301861f0c0252e4c4083470be6071413d82cb0bba1e9c34283cb0c761b842f5463b93f633821a3c6030c3e1804a5c98810a66086c28d863b0f36164c1a386a30c06180487f917d21d50d1e3008e8906e61a5c34e86a30c02180c03886bf01061b2468f8347067e061c8be93a08d933a2436482db231a04540c393cd27411b26379915f2fbe43140c3463b8a66146c30086030be643042c691db2455146e25b986884f7180430f8603297209ec2a9861f0be617743d398810a66146c2c981c50a9a332c63a8cbd1986497c370882d221a606a28dc27b0c3e18043d38533043613242bb86f307725f7cbf9427b8c02187c30185330d7e1bcc28d84e32972187c30185f30a66164464384b723c609ec93c451b8a661b3c28d813b05f62f6230fc21b0f4e17742998c3731020f0c02280490a3a135c2a985f30c3e260c4ce92b71315187e299821b31021e9c2ee83c3008a012428e84d70be616249888819239a340c44491dd24be28aa2c4c9f113ee64948ee4507946e281c4fd89aa878726cc50789fb1475086e36485070786180430185fb0c3e086c3af94b9035e011400b80490de61474ca8958d0da2457210dc54b0c3e086c1e186010c0613042c98589297248742b2461f8d920f0c301861f013e441a30fc21b0d920f0c30186010a76533429985230a0e130490e85650c76274c48f89b90c3e26d231dc04912b9086e36483c30c06130432c86bf0ce64c3cc5094bf01a6086c31d91d51a0a0f160228e968437364c33998a10d92484435f8659261e620428383c30c02180c2ee84c1078a15242bc857d297205c4896817723aa11d410d87d50fb623e4491883f126923e648489db11f2255a3edc8b706ce3c123eac91f137234cc4a945078a0e1b261e185fb0a9639fa283c3c30a921afc28386c9008a0054023854b0ebe1bb418782a9054223041b998148d93141c1e186030982027c31dc54b22c90f761ee8f0f09da3b22283c3c30c02180c2fd854902be52e42a5817102ee504ca478e030a0e0064b0d8f048a0f15f484f43c38982196433b86a4845b002c37a40518a12141c27184e50a0a1b2429a85370f9e002c29984f908c21214313863b08361c6c71e855121ce419c86d90cd1efa3da411680c7078600bc3ea87db2516352410180510246049c78c908506525b4a6a4c537001614d4a668d552b7a39aa0dfd159037e463a076c6830cfa03b2690c00b22961bc4114982d04c234826a2cea305d63a0a693c84b2335349629980808d23214c3484d21a77a19e4ac34c8785e616321ead4450aaa0f5261dd2011a0d30e632890d72d32094a61bc045256530d6425812098672b344c689c7154d1a4e21486929863188412d42e383020b8a307c955083611d2054c0a90c1d30862f893a70a161bba606c35b12c5108e1ad8422931b452c3bc496d850a2a94142896d151a263430b8ab10d0a0544aef96b51542132c553849903523ffc7dd816321cd25b61428617156226344b68a790d0209fc3428379234a578cba88aa109962a9c24c81a91fce) (q (ReplayFast.packedGroup 6 0x2763338693237d026e3278d2a809b1454189402d809a00b475980451d2e05bc767404d805a3acc0bd8ece805b02741ad809d06ce026c0168e9f009a057ca2588a0813b00b474f804d013605e4b5e815f013a512c4bc409d86b200b474f804d013605e4b5e88ce813700b474f804d02e239d40238ea3008a3a0c00b8059013645cc187409b805a3a7c02681711cea0d5404e8eaf00ae015400b805900b635f4a7d8ea1263e0b0c1b3890a809b00b474f804d02ea3b3a026ce2b06aa012476080471d46011474180171cea026c750804d02263c4c0f1914b1daa170c2ec88fd06ca2922089c01900b60ed473a80451d060ad451f87690fea011c751809b1d42048c0168e9f00923b0402c83070b4616d476a820b0b860f9c5c585e701c603963429370809b011474180471d4638ac04d8ea1005a3a7c02a801700b2013415a80e5049a07840718713052101360228e83008e3a8c04d8ea1009a3c4a072cebf008a3a0c7158a3f0ec61da43e98759073603942768eca81cb161c0248ec107c2027475780471d460beccbd8ed509f2170c1ca409b849e45ca026c0451d06005c02c85a3009a0c3a016c01700b2026c187809b008a3a0c09280491d82011c751805700b200b410280e51d7e044cc228e7503ca1da4a328a331d89044e0238ea3013601147418e2b049e45cc21940e5808e3a8c102802d008a3a0c09280491d820c1c1f080e51c5634ec127874722e64a2c73a8ecf2b6e05a474640e581ca39d404d984481cb011c7518205005a0114741812500923b0402b805500b2016c0f2876929f628cc0728ec48137015c02a805900b6026c69d94c329f603962248ece81370ad40228e83013639d451f87690056049404e8eaf00923b040238ea300323d1c76a80e51d42531c17d8ebe81cb0ad40228e83013639d451f87690f0e00ac09280491d82011c751805700b20c1c10281b71a02074c519874d1c56168c76283e1088a3afa04dc2b5008a3a0c092809d1d5e012476080471d46006402d82dd1d42044c0728e2b049e3404700878507c21d5c75f961f0135039602281a101c9044e0d080451a7603960b28e96813b011c0228e831a8a027421580e5076e39d2072c17d1c5600a404e80491d8200640898e9f049603941f383e11daa3afca63961b1d42168c1f440e5813a011c0228ea31d06049c18480e507023a340b38eb2822738ac04e8047008a351475182091d06049c02b830702e605747598e8d01ca3b4c089876d06fe038c926857f0afa3b1476583ef2a0505f60b8817d09363a7a252c37f01c5126e1c08eb2813b0274215c2b5002e0164c228e7505820c3e0ef8ea0813b10ac18780451d06011c751842b09361ebc04e449b80923b0476283e3008e01146a2888f1d063b4c27d8ecb1d460824093830714661d3474f857d1256126c251849f123e24f4397891a861f3b140248ec1008a011c18a8e831da613ec7658ea30412049c04e830f0f5e0a844468a331d3e15f45144433b08a39d2215c0491d82011474184fb1d96016c02b84f91bae3b4a1f4c0471d4606dc0228e831a8a0fa473a9845056a572c3c0878b177d0fa616083b78ede3b72184c20905d6297a17dc4ed0dda3b2a0f2c2c3147d013612782c3009906d61f781350e91039e005914081c70794073803f1fae06d40718e33048f032c09f81b2836b00fc7eb81b51dfe039c01f8fd701c607947198f4b1392412c8288b8d0ec61db41238edd09f200fc7eb80e31e9607947ce90691c66032c07396090366418c03695d728224172123c0e7007e3f5c07181e51c663d2c82c89c920960bac18441e5a0ce00fc571417f81a253b209cd601282e4634095c5091a1503c623c84d281c7038c0958f9c81c704e40739537330a01a4a92905f02fe3a9c0688e51298203c477f90590ec21d9c0719051036b05ec833417f88c2392c834963f0a2e65ba078c17520cd038e6e180e31232412a073c0e701e2419a095c16320cd03c62bc906881cf3f5c01fc1a1007e37a4073816920cd039e0f28e51034200fc6f4952101e23d2c834967920be039c043851b008600f40958eff048e1d2c3a687570ed228fc15a81b50d5a419c0b7905105860d8c80a8df72b7a109c82d83b702fe57620daceff007e3d2c0959069034254846f480870a3603c4b3c905f01ce00f4123874d0ed228fc0da88c305f5091e01f8f4b035207940da81a12a4241a46f4967920be039c043851b20b204ac833816f07d241ac8288eff01c239446e08dbd0ac604043b48247084e10ac2cd905b202a22fc20083b90b460132123c7590fae026c25284ab012e091c334807b0865166e213842b2952416a2b1c2fb20d60fa6105830984de40da17dd0511dfe0b0c80a82b50dda4e94c6241e5807e06846f4816d20cd06d601f81a103ca37a2078c02b00523bfc0b28e5081cf0fbc1f183e920c6417482d84810a164e5a01fd06901ce1bcc01f851301e2370c679937e807f03c40d08dc32c02046c036803f20be06d423c96792b461eb426941b581e2046c09d82fa807f03c408d813b0242039c01f801f004a0bec8318569018a04ecb008eff00560194035812b034202c4230848121fa06d477393a0836b417402090fd20c60fbc17490371b761d2489a878f0d0a07c47779033202a56242da85b328be55ca01fd05901ce418c1f780c501e2) (ReplayFast.packedGroup 6 0x21e415e8831285e0b342ee988714990bbe00b82bd00960bbc2a88441285d0bbe2fd82bc859b012402382cd0bde175a166c04b00aa016c26a8441088e3c7215eca0f002e298c0258491147619245cd887910e220c48fd916313664b044e9921d14b663dc2f54017941e2894025849100aa0124023801900b6005c2a784cd13663f041d8840f0cae60842688a3b262e0eac9ac87d9207e430c4f385c323b2293200bc01700b25af49ad88d703be244c51d81cf20610286021804b00ae0114a9291208097028402582bd059a010c02a8049008e016414880e3050a266423e88ac8143012c15e82cd00aa01641f080a10522125c071861705de6352050c2cd00aa004c00c805900b60a44050849701c60a1430b88cf0a9a4d6c1d98d7087c3012c15e82cd00aa006402c805b0a960f8414880e3050a118cbe488ce87c3012c15e82cd07c2125e02a80590522235c243c28501c5118e02a80592ad65b8c24b43e180960af41668043005a642436b8d1d1372121c0ca84f5116d0b361668a5300aa012402380170086016401683e10a9a625c9ad89030522231c0ef8a2f039e40a48158463133227121f0c3e10086012452282cd14a6015c02a80450e3606cc71384ee87c30054009801700320f82166c0150026005c00c8589059a0f8623e89c2859b162452d805700aa011c0218045059a476452081b313fe47741f08e96859b0b342af858994b616244e282cd0aa627fcc8389dc8b13296c97989fe857b015c02a82bd0a0f06cc1e180150026010c022815b1d2d11f65148588857b0af41e1847d10ce13a624989b512a600540098045123e04440ad95511371124e02480450aaa59ca23ec63707870de467f84e914310af62ab82cc8097012c6c9849308fa010c02489d3243a0af42ee86751d360f0a243c043005a012402284868927012c024804308ca00b2243d8e51ed9119685784632155012e23e8507090e17e402589cb0cae608460a84d111ce17744df872b12a63214456404b88fa141c24385f90ce63a6c763868500ae0154024801900b2016c232821b038a22941d994fb13c626ac52483c100964342232c47d0a0e121c2fc867300ae119432c85b50d55119623e8507090e17e43398e9b08ca26ac4cb88a70cae608439588e30e1a253a232c05700aa016c02c94fb00320ecc00b81e10c1211f428384870bf23b1c3428049002a012c868902b218e0eac7048a371456195cc1085c5020e23dc93f8f15057620e2025c043005a0124231849308ca012c86145f98092298c4e9865709a2018498c872b114a28ec52689b313022894325866d11ae1c0411984930bf1121e283847d0086015c02a80490032016402d861f13a625742c481b30af219dc10d8e9b090e26ca30fc5070c3e18ac1978637808600b402b80550092011402c805b2b5a51bc2318f6d032e3eda315c6731d36011c021837903ee259c450827f0b121b541b390d7034247c230fc61f23aa254a30fc6731d3626fc1ad857310e25cac4dc4609808600b402480472082118c82145b5a49a162602180491ff200b40228daf032a118c7b6450788fa010c02482bd0bba48742fd83c3243a010c02485070e1219d47b582cd00ae01142ab924d125d141e0218049057a177490e85fb0c12141a268d821002e00649ad854f2d89121e1d994fb1ae111f6024804700860184268848712ba437482386371382170c443847d1a0617ec4df85891396010c02484870b69162698c925f130513462688723043618aa268c04900c2010c26882bd0bba17ec30485070b122674c82898a8b134f642c4460980860114ca7980b02de05ec74b44d18092018439180450c6e220c8e3861f0c12134432b994f3042280c2ad800b0a3a1bbc26b85dd0ce2260c960898a8ce34c442c446098c3e22944e581c50c3e012403088a5194e26ac33786088c3f1c8c30f863b838a159230fc7230e12187a31bd1dd23e62702315d21d0ac1187e2a884ee8c1f1d148bf44d194c601240308a490dc2183c90e89cb09a2281a307c04900c2292433586e113561826bff8a068bd7012402389d3149a19ec2ed45e7abc2214476b45b5809201844e09905137116ce2b091d90abd0f1602183c48a1319a4c3a44b188261adc3618b2a843f1a1400286f30e6634940408f5d1a4243aa08bc18b30aa063a028c5330cf64f1c8ec821f00a2617c09e811709620754a508d268963121431b8bd880a34f1c20391d9043e19ecbac85b300e217cc284805109620754b3494188b67142480d405180a2121a2ced3c723b2087c61b8115266218aa2cdce93233a0c7a0ecd1b70d9d007600e91b7117207622b1c23306c238a419942e385c60b7a28dc6df2f010cb60a2832c88d319a4206849508d112ae44a86f287b70f6ca7386ee893719646c987050c1d111624c86691d6d10ce3a193ec88571c0c2a792db13b212bc4f08d2d0b390fa6730931287cf20644438a1b0a7d0f860a58828876f453cb95887110e90e6e3338647050a08ccaf08359044a214442643959fe23af40ca8f6486ff0544bd1925526650c3e10982170d1d0c26ad38ca485f744bcca3424ba73e2092102cfed1cc63ec20f2c189031a078e06881b28117022c058417d918a1c62054c6df09b61b9414a80a882e322546798d34824f44c404e4113b29e195c2fd92c90b6e1bc400583270a79))) (q (ReplayFast.packedGroup 6 0xa5417887ab238e4c422d8c1a9161112ce0d48b66880300fcaef88670d020f6c37786f30c020cac20043db8a460f6a200c56b07d21ab437884bb0afd0fa626684bb015a3ff48b781f687b7000c43383e90f4d0f562f5806d0b09000e3408731007e577c987873310ce1c1421384c1186a0f5425986ef0be210042d891d316c6000c74b8d872db659c21eac3d50bba0f6c4128705186a13043ea8bf117d606a424e8f851df51f5626084270faa2d945fb8bfd022206a424e8f431b0e3dca3eac4c10e163cec9898665103220c48df8a948e17301c5b69313022206a440b8f432a6a00149928c1a8967148c0408b6d17e22ff41f4d3f726d24c4a1eac4c107a90f6e26085f107ab1bbc087808117e2306c5fe8a9b06ce0fa201fc8670d021cc4399803f104a07d41ed96b50e0a12cc78f85f1274e4bac61a826f0dde0f542be8e9689671cc425983db25d6158c21391250e0a30d497587310fa61f546b8857b1afe133c067870b1d2d1f56a5f8e9711d2604a3e9c57505e51c2e3308b6289671cc41ed8705084e001445492eb186a15349ad871d224a12cc267857b0de6625c77644b3884e35c4a51816b1d2d0f6e38284270aba308438583db000a22a4259890f0996248476f94b111d2639a1edcbe517fe30244558c10807f00fc385803f07b65ad49ec8be88e171b5c385403f807e0f6c5f98be517fe5ad46049799225512ce4879354807f1a042df83db0fa6001439987310e0a109c01f980b329e195c3d6816f04b60b6c74b403fad6a00142df86810e621c1448784cb007e196c12d8b6305b652c201fc6810e6200143998fff0e0a12cc00588f3212e0e0c01f82651b5d12ce38286f30dde0b6ccc89589096614742728daf31ce52c23e9c0050e6215742a6980b26b62fc4040821f0dde634c2c9470b8c9e1c2c43d874127b22fdc8958bda87b7219c3e985970faa13e42df83db0e0a30d41e08f6d07821b9c0888b65107e1774377852326d51f565b08bdd17b61f5458280f90db21b745f2989517bd1f56c4b93d917c91f4e2b384f90d02157439847ad8cae099454b86aa8f4f2d9499d8b688f436404c71478f8db65cdc278478b8a02314a3c3c1a913a91e068d187fe8c8b19143208c408edf334c77a8c528edb5c240c5476786ae0c5c3d04763882648c23afc49d23ee44dcbd1475981d623a40c247458abe158428b98788e5f03ac083471b8a9e0e6a368c5330c110bee0d48ba309ea1f0c35b82fa8d931554398862126551b1e0028ffe8d470dbc177469380c217cc6bf86f10a1653bc8a0832b24c5179e33385e68d1f17d44ef91cd110644bcbfd86c3280519c6207849d0d1916761e985530cda167428f466d8aa601461e980508c6f072470745bbac1a16ea315c2850a11187e2bc806283b330c410f40138026076200ec01300390bfe00982fe868f004c1a346178026321a304c013142117e60098d4a8233004c08c42f380260bca031c01300c517be00988a28bd7004c74445d78026464a2e2c0131e51170e0098ef28b6b004c79245b3802639c22c4c0133085161600988928aff004c45c4577802621921ebc01307ad15ae009856a88f7004c23d456980264b922b1c0132971150e00992448a57004c998450780262942277c01311f513a6009894089ab004c4d344d180265f7a266c01310e51306009881e826f004c09b4497802648e2249c0131e45121e0098e0688fb004c90b4463802645521f0c01323c50f16009894a8787004c80c43b38026211a177c013232d0b3600991848483004c12042bd802645920d5c0131f1d0286009886280e3004c712405b8026455a013c013004d0166009807080af3ddc7a185691ee5015647484e6809714ac0d5856e80930a6c2b14047895a1592022c6730c79010e33391b280331904c7b40138032004c0258043008a011c02485851bd50126021804501e9011e00c801307c2012a016d80b02f6653a00cc04b00ae549400983c4802f602c0b7994e8027005c025805700aa58a400b814b00ae015402c805b2b5a028400987230096011c2bb85b3003227ac50b86e1280e150c50e840f0a9e263a00cc0130e46012c2bb8561008e16cc248893928e606a41a7866b0ae248744fb98ef1339005e166816321e5005637197e88027005c15e83c305de0064009835510ce015402c8291002a294c24388ce802b015402c82911d8e0054520893d12e2231c328823324e61ee498784e9234227fa00ac0470086190c07182852b56228444c822f2d4d004e00982ef0032219c7638a4914a6250c98784931a4a1bbc4e589e30bba18d2009c04b0032219c763849100920114b5a8013010200541ad8825122e255c0888f6d1eee659c1e085570fa90056021802d0092011c022903b21263d6c84e84fb13b6255c49186650b86065c14d94611819004e00a8013008a24f44b889dd06b604440ad89ff02a23c8200cc3b30096130425b801500260064212815b0096364c908834b0af61a7437743e18afe0f121d9c04b00860114908857f1d2d0bbe452804b00aa016c9879319099d0af6025801705de15dc15e80a085df0af4166c043008a506215ec0170096161c2bf8c3713ce012402282bd32ce437215ec017009615fc2c390f08143010c0229120802f015c02a850701420bbc00b8a630096124402a805b09aa296c2208643288e) (q (ReplayFast.packedGroup 6 0xb045798253157d0b060a5864906d2446446c88790c3a104c3cb92bf050a322a12bc1b90c9203e40a985a3262e504c1b2854710ee1e8c12b81cf058252b45c842c182a611b40dc42578c920d9402f8abe84a75bcc8e6887b29b107c6a09964102960d5446c41b981f2054c6788c8d03722bd4a09814b23525bcc67788191a064a3a0dccbc50cd2104c26d85a3262e01e42ca86ff037233bc33e81f515ea073c1b1861b27d652b42ee86eb0f4a174c65687ed07760f3423384910932337c299854b0ac6164a0dccbc5052a136c2d193170b2a1bfc94c85df0e9e20b4a3b8af481f3054c26d85a3262e165437f81b903e233c457a8bc5052a03e4677928f25325ba207ccaf52ace16549e380f9195907c60dc81530b464c5c03c81f1039e0da488c887910ee21c43cb91fb32922f0c889861d1c1d07c626d85a3262e1bfc5798a8b29b221dc43e805d23d21d0c5658aef2866658c57041b980f2133c31f85a3262e504cb20814b06aa06e4c0b85468373292c0a985a319e22bd4b6794770fee21546788a4b19de1994b6791bf15e9054e048807916b62c4c0a98b490372197c0d484cf165a075ea2892c08373054c5a48b5b16ba29d4c71887d0e860d9c5cc415381222c4c03c85a3262e15245ae8b5b0a9629d40a991a916ae177ccc6415396ba2d6c1b382852142038c27a90b9279a06841328848812301e40f8815301220a1453a8af50a9206e41ab972a83730a1414b83570e06197c57081b915160c5cc3141b9ae5621440dc85dd0bbe5c820dcc64131122afc20d86830c7a08bc9b2409180f207c40488b5d037215245a441b9812229d403c815302ab0d64b9587c11745024603c81530c8207c42d1931706ae075c57a87030cbe153c46580910392055418b82c11516152457084db2d625cac3fc885109ee51542798509074a2b2c2918abf08420b34184415586ae1524570972b0f82666a048c07903e2075c57a8357052e054c320832f0b464c5c0aa82c9012216bcb95882c82ab19043d28d030b5217742ef8aef29aa1d9c545409189da05542a781b90cbe1c7c073809083af01e4b52815282ab152c5f0409186e6153c0aa81b9012253ba0dcd061261240b20aac1e70522404a0a9c1f10b464c5c2138b5b15e655546788a5914aa0a5c1ab864d046622440a982530f2a1e643fb87a30e82152489182c919ba13b42b74153990a08cc1ab829709b6165437f828105060b1441988af07520e9c3d2879f04ae1e5c89d874f01fe3b34939833902aa075c0a987570f1a06e400442c585060a04326831d2a56095c3dc83a92c8507c619795a50b464c5c324975683a333d4771823b282619dc1ba841f02ae607401341bd882e106439c41b983e206f203cc5ab03721b7403c81d1136226b45588bd70c9a073c14b835d04660fb416292bf3252085412b80ff2f220b22162c35d052e073c2ee86dd0f2a1e8c2e882c484af08cc1ae81cf0c9a1d2c3ab84312d52095a0f8c5c103e110c60eb809682ab08cc1ae8297039e193436e8e1124ee055404b43ed89b60fcc1f6878e83af0d7403b84190e6507460dc8a9900f22a7cb9f81b880f301e40dc8ab1039e193426d85ab0bba1b742ca86ff06c60744633836f26a6314c3958c650bbe0a1463096411702557ca5686eb0f4a30f441893c70a1230ba0e8cab103720d8c0e786dd223221dc3d194ad1702504c0a581d680f316ac0dc866111a223543e98af50faa235446883ab0c96103c36e85a32dda3bd48848819102e07341f987e30ff610c421681d101821d1c945809500f21cac34395548fab19840dc85ab275a0eac325840f0faa1f7421847d591a223541d5864b081e1f543ee842c8fab01dc0e686dd07e2030404a87570e960744bb387f88fa70eac325840f0dba0d942a3809b10f221dc68187e30ff65124218965f03a2073403b83f101824a92330ca99037116ae4fd81b90b5620b4a3b8ab08b5727ec0dc85ab0fa62f5c3ea8413185e102c3308b810c362ac2330c6850b465eb43308cf68fab47ec88947d3990a2ac2336c5530cda45da2d5c9fb18ca06e42d5872b15621c345eb45ab8372319c52b8ab0837306e459241d189b60eac79a812f09e106e632583ab081e2434488859522fe27ec99d93ad1032205c8e685dd04220fcc3f187fb10f610b4a078f350922030409787470f0606e42d586870cc62d6c0e887a797362d720e8c6570d4906e60dc824503a11cce26d8233052e5a3c19c46718532135cba982ee86db0db438e9563069e62a21f3c667081e19c41f3470b86de452a2d8c6ef07b75da41ed44cf883633da259cc1b00062f5410d8c0917fe306c90884b317ca159c2ae84c1182216546c986730006219c5ea98cd16de408c41286e9099e62b435586010c0613142da85eb16220a5441c44cf96de0a341478a9d0b6a1bbc2ee86010c3617ac58844b39836000c24d8bd48803035cb65859287b73bb4ac684cf028a164a178c5790fa507de2f98dd103ed00fec0a88e90311000e001803f2bbe0bc45f489c717d90bc6001803f261e219c1788b6517ee04440d495df261e219c3408705084e30d47a18ee501a201a405680d9040238e2178c03f261e0bc40018787138e300a178c03f2bbe4c3c4338705186a1c2c20083db0e0a30d426e8d7f0dde1bcc41286012b1a0c543739053028a4e2c25981110b62) (ReplayFast.packedGroup 6 0x380cb6a881b17a90b0639185790aea18ec08c425786e6380c02042538bb65a7c2ea4247aa765eec35642198c9e103c2414217a02e3e8483a402583be4c2401283b10e2502260a28088841f1c0471642098dca6022101c629063906fe0e286d0831b08640df417f80a245da099d1d907a619ec137848e825b136c72e40f18dfe13aa076c6d325d1037e0ac8026816f33a40488cca816b196422a4089828e2f4203bc6f30a0e1bc2039c00b0de501060398041016e3f92020c07300823d6c03b8eb3016a065c10b8e5880ef01cc03b90e102be3964060909708f2428a03bd0a304a601cc0bf8de71cb2063406080bf0af2425c12b905080e701cc75980411eb63aac0cb820f1f5501ce85180df0ace082484e8de700e60f7c1f780f1212d01ce06f82090112424c076909725ba42840b180cb1f5601cc23081791cb204b412380df041242740bf8f0700823d6c099802b00ee0b041c981ec80e7032c104909d00823d6c0bf8f07302252fc00f80731cb25f8c09682c10267080c099814500b10b06015967d2c4104b606594e301bd03b6104856702fe379c07883fd2fc5022606f820900823d6c0448fe525ba59e409640898902032cc0895cf0112379c850824701da18f42269616848f08240bf97e281bf082484e80df212605fc78380411eb60bac755908b04ca038c12382c085d742841d380df2126082484e817f1e0e4284bf180411eb6428c2bc82c1032e04cc4e48eb281bf0bac0208f5b02fe3c1c104909d01be5f8c85096170882425c1f7844f1cb2109c091853102c62034b1c8faa81bf05fc10497e32142585c22780411bce061406f8eab21461d64043851112de056a175c209213a01047ad84fb212613e40bf80df2fc5082609482092145091e10383cc8253091c84b80411eb605fc7838123005604a47f28eab018a428c845826501c60da48a084f90a16424c1f182eb14663cac3b482e9147e0ad477690ea85d7085410982eb21490da60208f5b1fca422c75581911f560994071826f2076081c85195c721264d3423080c502fe3c1c091802b035243ac89a86ed1e610bae376906e825342840a38247212e01047ad817f1e0e048c015803d02c605e47d58e59032e03048518eb321164bb492689c92126038c83783e304261d34094877309f20bac76e42478806091c7d580411eb6379c0cb83c52145091ecce80411d5659e4851417fa14605fc0ae8fab00823d6c0cb8eb306d2091c0bf43698af2428210bc15f1f5508262ba90a082ff01047ad8fe5214205a4096c1911f5500762da85211182138c00e82cc816f031405b909681bf4e5c8e985992aee57b205bcde7018602f405b90511cb23acca51843908961e22020d0a301be107c83782171f5610c42be850d266e3c1c09692ed21260104af49097041204a40bf8e58841341bc104821320760da482841298252459c848425382f2428210bc0df041f058c85040df8856083c10b90930856094c06f95c32c025f8a06fc2172126094c84e83971fca10ac1f683072c02037a129c217212657ac7d583f908563f940c995d504a63aca10bcfe5042e57ac7d5841f20de064c759908b04ca0e1407142178856580484e83e51fca010421583ed01be083ea45908a81bf3f946f3906f070a4144bf190a10266037c226843b08ea422a099d06f041e085a06fd09d1e0e5f8c837802b1fca04cc3a687af0ed2037c96594a90ded037e080831f01be0ba40904431883e1bca10bc217203d10ae20f850d0de5107e6f382da87db031405e80b7212e3964ad18eb2872f0fbc1cb94c5212d0fae08c858c85d70bac1e6c26f2075085e8378209042e40ec9fc90a4878b03c475943a98cee1e2435343a782c63eaa1cbc3e507d6424c1cb909086d30984845412f825e00ac1f78dc686bb0704ca843398d0a468a18ec63101050c26201858727c50b2620194ce858b52ec14842c1824600ac01e83e51b21095e3508fa708f2111c1e74253804657320e6c9851a160df20e5c65d099d054e15182fe81ff08cc1ac980281f3304c9ad8c1e812301e4048821b0b4601e404880f9085601e404880f901fe12bc33a8461334a136c0a98151287e473443d87a7052e25420a9d9a50cb2136c2d19317084e307c6058b1312f625fc3248547035221e443892373262340c3cb91fb0a5e14b429f861d02a64afc54f41538d0a09fc06386a90f6a17740e696ac81ff106c67a40f989b6168c98b8079084e03e41298153165a27444e68c8d029e05343248abf06d244640e78a57101e21e443b887107520e9c3cb87a323f614fc30e8ecd257e64a404b82150eae1d2c00480ff0395054e129809100f2054c9604253812265fc03c40f9812201e407c8017287e054e40b87a3239a21ec2d193170f4e094c2b98c8d082648c460f8153295a07445e2425386ca1cf207cc09100f215847de854f01f20d54cd2950503730f1467a4153ab2e2d7207cc5611f7a50fc8e6887b1f5215cc0bd8adb19bd024607c80912f9e01e2048c07901f21c0c0a980910b464c5c60e8a9f04a608bcb6688250eea2f9c0dc97ae84a7073c1b18e0f0f2a1fdc3d1928f28ee52b4bc941b98c8220c42a4862b181503e60a9809101f2307c60e864109b61bfc54f99a52232295c43b85dd0bbe209433e94d50ba62dc402e8bf507a6017c5f340f9837203e40a982570296))))) (q (q (q (ReplayFast.packedGroup 6 0x17fa170c28f047a2ee415e8b890ab22e5c9878bab03520204002937a857b08f45dc80890cf20a3c3428461057a2eac15d8d2505c2152410f96bd0b610b865db89931ee10af6230823d17721a142b381a90932075c15e8bb683af4c6c363408981120b845d581a9047a2ee417295df1712075c5d042e5847a2ee45cb808126f50b865d98665051e08f45dc85550aae34941c98ba1172e2e2424884130782119c90687e8811308f45dc828f000a2edc4c980890aae2e847b88b8881131a14044924d01c60a143bc42bd863a4c845b497c115f90a3e11e933f177108f61118779047a2da42148b7b0cbe1c6a11ec667047a2eac0f78bb70ef203f4142885130e65f3c5bd423da6a6088e1118bb6846f071410d8b9716f62e8426e9311239a222411b8bb7115247745d94237838a2e5c10d8b7b17421374c8b9310844707bc5d58643174208345bd8f71171212b4c838237172e1b842a99431176507be5d081ef16d2277c44188292412052ca258afd22321de20f7cac5174103ae1a9816b069901be0378067233201642688d608193048c1f2402f803a00bc3568f6703de1bcc151801d005e372c1a881590bf21ab430085eb23120e4c33b86ab0cb2180c586956504460d2c06480ea84470b940e3826f2d0d07be00e802f0cee1aac32c82a3072655942a893670c0900be15191952f3a00bc0f7816905460fb400e828f057a18120f7c10503de14d42b5422184ca5ada017d79d005d015e0888056805f0a8c8ca82a305ca007401791890c623a6c4db402f805e07be14783d4805f0a8c170802f0e0e099436996f9283100be15182e12df209940f79419057600ba0f7c2a305c207bc0a4801d02b208840c796fd047a15aa110c2a305c2559400e86ed0c5e33d42a841ef85460b8400e83930abe5be4132941883c30104071838328ae3f24a9f8ff2817302e4a3541d5a5aa2baa0e0c55f096e1592067c15d22c2088c170401d803a01c6195810527c100760388329003a180c37b4071803a0a8c383807104820bbc36784e30aee1c1c0ac86ef1a3e133425d842480e3033c90883e10aee653c03840eba2f607840e081ee819f0f840678059096a1572067c4bb0ab90076151801d05c20b940a485ef04460754376984f13ae07ba00ec14308060a8c38386cf01d604e4277823b333a4dcc0ac816904422524388801d019e11da110c403074214f468f82210de10fb6113895887cb00f40158d1a85873c2c161902487c7156490843cd89b221ac1e0852524410f1606186f6815f02bc01341f9855607e21d4ccc90122339a1d3c92507710d2e4ba9294859705a430240718aa21812017c227051e00bc03882bc82830504b8a42b3a242099485c423d8cb20ffc2038e2e84173ccc71a8f371e824bbc796415b8cb21162022c7050089047629985830aea14e429d811d0f9e388461d9418823b160c2ba85811402479a08cc1190b2501e603c8c5a818700bc0a281b10b0900be1c984c9098e06ac179821b023a00bc34b869d0d7e030c3f2818681870e4c26484c70356086c01786970d3a185c25b86bf038a2aa4474815b0aca364c1a592d7056500be1c984c9098e06ac08e802f044e239417991210726086c17986172cf25c6a017c3930992131c0d5861705e604740e2820b2cf2554cc2d802f0d7e086c11e8f19018640042768fef048e19541d440c3a1de086c7df84ed018606447bd40c39e72085406183c52199082e08e83930992131c0d582f3005e0e9c105402f843600ac01782cb1e1a585c03043a78726132426381ab038a554a105c2f321ea0bcc1d382150422082c80989d720690e9e179823d0436159c1d38ea5078a0bccbf943c58d0a585c1238f690b4631e42f643a7847a400473b8fd31d320fcc05c962712be585c4a3411d843607140a083c50726132426384d507c215fc0d5858904460bcc08e85b9020e5c54123801b074e36821e2c14102ea1e6c2c243a78f3602c425b8ebb09021ab411385930812158a1cbc5950b2e3152110c5390d7e086c37686ad0992088487f430987020102160c6fd0dca23fa134c4651d7108862bf88c083bb0c2493e4025914a160c031857524221604291821b038a00946658c67195a136c988933b102e33a492487d12a8632346948cee804b160c03185810aea14e429d85230436071401287d1044213640ee856b0d5907762ee85f315060e5cafb866b21f60774c954221992a2c5c99d8ca2804b160c03181c5004a32549798c6c804b160c03185810aea14e429d85230436071426c80250442311c63a8cbd0cde1b6c1d584f10ff244348dc4221838a086c291853b0a7215d42c1858100c6009437182210d5a17742f98397058221b464142218a7214ec2b5402589b21c4c74d85fb0b722c341d8866304d2088401189f3004a046c96f896130662e9a1cbccc319c24cec62f43938b260aec2c84369883a125a18ec4b127e10bae14b851a85770bc443382ba858327ec58b8c5f107e30b215dc61f057615e42ba81190a9a0bc4a2f92c9016d0aee30f82c10dfa0bc42bc8575023215342a58c4705d6325426c86e30e52221c4428d030ff6517c9648b3f197a1b744f483ab28920aecc9342eb8af215d40e2811885830bc42bc857502321534160855300c60bac9578ca685d74d2416085530af215d4031854d0a960bc458b945f2846) (q (ReplayFast.packedGroup 6 0x3e498f8501179e312c15182ff188108f68f588871062577407c8223050a199c5a19873263e2c72111c66706aa10c421c822300965774c208b4f06de2c2a111c42508720dcc2188a351462088c1aa82850c8e199c8d48cbd177a10ac67091b10bc617845aa9801047a010c45d81a70262103c3df443988620d54212836b18225a8465e40c1850a191c33386fd1b1a00c48f586e50636221c44295610f2e20c493a86b30d6e202c12a97ed05ea03045278b5308673e1ca744431863e0c5433386f10dae24a218fc6d723dd088e212823306aa191c333822318221b5c41e93a32aae2094bad804a8447109411882350c3a0d541b582850cce10ac3928883111648243a18389063e088c18b84fd169d0c7e333842b0e4a221c4188647050a222c3a18389061e0e340d381a323625fb41f887971016220c90491c724820ba4a0991a9029610c42e687470e921ec418f9581197a151426f84e10e7510c667094d9169510ae35886e50dc2012c8d4904f19c110961aa836f06e21de407c8bbd084a300a210c4212f9e304a210c2970813651c69c8ba287470ad420480fd06c603e4210829704660e8c9ad914b02f610ac14280e3245e10c4219849d29ed10ce9b28c4888630a1421495330a020c54039442b856a10aca9592431116477447a872088572e4c66443a3884203f41b183a301c60a1467382b5084b5a8412843a388420a5c1b1827f03520e8a210c0fd06c61084142804101c610945de8c12884b43e4381935b02f605bc2128e97040a0f845ec4425ada256d48d34421983a2f4c4f68bfc81fb101498c80fd083e087c0018bd2843f0ad410f441f8982000c5e740fd86c603f2202c2b5065e1014204d2c7263d1016119840509823a4c3dd91cd065e0ad4a388250880b0ad4202821f850a038c340886721f224ec10f4405972631143298233052e1c0415a8cbb07a23304ca387b90f6e146c64995df2f2a31ca1e8c65b07a2585c78e43f39a065d6ca3b43dbb016153c15643d18be21764aba91a6855b03e4ca785fb0e264b2400594ef07fe3de20c1c2a90ce102be07c87030cae1cac016980b329e005c2a781810306157c2b08f49001601cc23f85430a3255b489288d308420df415696b1015d0bf624696808033177c92f95290031094e927931082fb1bfc1a640f981f21b240be808102fa03e42a687190c421cc42bd8549312a44949a9871d3016625c1e38409312e03e42a4854d0e0605f446086c9187600140c394a31b4105f62a687190c4203e40be980b0d924c3c0028549312a625c38183930de61bbc20283db26fa12ac17e8253073e176a1e3cb2117a6315c3868aac83eb04f428683f281fb0dbc02040f98a92625c0fa989501f201e41e880fd114a4d4c280877918ae0f1c5e743d18a9222949a9850114ce2c8458183c78eaa17742f340fda6a603f21e0c6190f6e3a4a07ec1f50a9203e4c4a989700f215249a888a50a020d543aa85dd01fa5a8454640fd990a51dc5e980fd105903e6c4b81f5312a1c241e0809116a215349a9973f01f10f060fa989522fe20748e69243111263548ee9353078216b497d43c1904a22a44e38c0e83f719dc52141f5b12a4d4c45298970a9209440fd9353312e625412883c10a9a07d49a88355114a06842a483d131aa4bfc219888a83eb15240fa83930a660f1c15d980b0e3a0d549a983d1ad7a625412883d103f72b4c0fd8b3c87a309441e0850107a263545838a931a7a221a1e3c1f531950f061e08b4083eb1534c0596bd312a4d4c12881f516822b5c60096a5199109461e38b3883eb153438c863f0a924d4cc0596bd312a07d45698b3d197607ee1288bfc83eb12440fa877914da2a4c4b48a7f31aa221c4189871003217740fd41f58cce124414297ed01c62144b65910d2bc207d4c8d441d9ca641e2204c16b1ae10ff6ab6953d0de10fe665d925f18890f461e884291976094459e43d194da47945604251a76e5a946224247aff20ee43e6824683ff6374360885283f7535456841d3b0b24e7c0fd83d081e7074c128404d854249b487e81ff009a03ca1f9d3f52c02061a1f2d0bb1e5e0df41f0c91918761c9c68943c78ef22fe414b8701056a08cca9587b90f6e490c89d888b0f820f1c6578ba31976653c45492c7197231048ee8653197e146c9088c910ab25e5463843c797f20f1c14283e0878f0f1c1f0c8a519750f1e2a48c410c8a1de4a9584290f7232fc418930f1a4a1bbc69b8c7087833004b528ad68677054419d43a1853613740a893e50eee449a1a9c40501b201621a8d1dd23e633042ce8c72869b0a6c26e983717f61374c1a434b9f3e5bd47ec41959d5206547a6431d9f463ab40c98fdc85cb0fbcb3e425f84be52fc4ec94a285c317dc03680690cfa4e7c2e283c703f6009a15ed53d26121a9a147c77901222b5a13cc0e910dd08f68d0888723b908de24e902083df18b413c404b80962ed40448bb70cae1de40f78bb91b2660845d08afd17260de45b441ef81122edc0258bb5046e2eac0f7854f16f627b45d041ef80962ed4044980b176d02265d080892ec62da2044c04b176a47545dc823703de2eaa025cba1047a2ee404485bf051e24b449882bd17124c3c2ac8bab172e06a41708bb713261de41b3828510ae218443c887110f621f4251883123f61d043a1885900960e44309830f0bd2) (ReplayFast.packedGroup 6 0x4504ca793950066157c6a686ed2296513c8f3814b1d150f36003852509f20f341f0440595d22f5a1f0c0f90abe42321e6c4f9000e14941e6837101f205d40b1948f28960df42af90b2879b03e439a424f86b2444202bd31900ad05c6662828531ba1a5463b85dd2f0657b204cc79710624afc30a987280af015c04c840509f205c4292824f079a32ea127c09900ae10140b88525224a13e412783e116322cf41d5808121910f861e6836d17f90f3600283bf810253e2127c09900ae10140b8824f16322a941b883590081093e2ca84f90a4a136436d8d170bba1bbc0408633167a5cd496f8ba482e30014381865711521cac00b8d93242265541238b3b16722c6458386e7079a0eac380852509b21dfc5938bef07c211fc73c40578132101402b868511521cac0b88bcb154a1c34620417189b214940b88701052e093c38680fc849f1364292877915a21b9c3bf40578e060ad404c800509f203e412786330de6219c61d8a7f1a46015a127c0fd043e47543868bfc81331014624809908222d0204cc405197e2b5c1b8995509b2332429283bf0756026424e87fd00821f8c127842e882332fc6248ad701f20ad40e784111992127414280e3245e4c24815441195ae32fc39593b7180110162d18411065e10e415a840515ae0f6c1d14405882210e4b458297056a1c042d184f9080a0f6c1e8863315a22b4c55286ef0a36177474e4439a63213e4208832f0871112e1ac8233050a46743d987b9039220c48d385dd0d2910e632d870330422d042db8d4110ce2b9c1d34411ad161c2c208442b8dd6200a208cc0100062f2a1f9c3db07a21c821cccbc9000d09f63e58728847b2b4c1b197ad015601f20cfc55b21e505c60b8872b15a6351c65d41719526351c5fc400789f203e40cf839902e210c411e86850e564c6413e878b000e0fcc5668caf276e2fda1f9c4f901f2067c1cc8171086208f4342872b04fa4c643c5800711521bf48bf89c7102e300c1758ccc800f03e44788a6f166e2d0c0038b08847b13e41f984110a02197c11e43f389f203e41f9878b08722b34659842908565eb45fb443981f245fc505881915ba34f466743f381f24c7cbe7835523ca300c54a8c0707625b34c18882507e6221a218c0f9196e0244669423d89f203e45a484110a02153cbe7823c885703e45058e54882303e45a28b3714162d221d8c0f918162a545848c072bba2d9a13ec0f904f905c69ad914b02f60dbc07c93192bb2067c32d839909f21c0c6a085b7074e4efcb6d83b1157203e4381855f217605c423a927c8733067c27c870326320e6432d914b0b6e35041b783b1074e219c55c439981f24c64215839924c22a9a1ccc42b01f24c640cf841106b25c1c1cc8b1a885703e40cf8acd166e32bc3868411a6320e6e8ea80f900062f320cfc0f906e2596c1cd914b09f2067c619841101f20dc48a5842b0862271cbe08c02886303e4b2d97c1179910ae07c97c117ed104627c80f9307e0d646f18411195e267c5cf441184665c1c92b8b78873710441cd84f901f22b84b2d878b196e10546698371229510568bf88190fc60eac50993ac882303e427c965b0f160e6c5058acd08522fdc14286e33052010c248849518de0dc407c982101c6188431382210abe122a1cdc0f909f2596c3c58371329e337437180f919ba4d24659439981f208cc3868caf28fa312a199c6dd31810bfea3b804a806703e401942f58abe402a018c0310ef107fe3808669046607fa019d141006508f65848a6f07362d1211bc7010cd210343608690846b31ec11b8aa109322ab2111c23306b21c043348499050a5fb4323885310b644bc3c986c10e864f5c1998255081a104420a838d053e0a74bbf8932841f136436d820e833f0dc490a4127a3ba635439040f38bba148cbbd40c1850a191c3338233044a179c21494bd2a721ef4b52807b0bca0e243ad838c812f04f46834031844604c40188429012e10c411e4097809647ac4419209012e0d9c4b140978062012c8f58883238e57740988429044630445a782a3232a052cb768cbc8063049c025819f0c8e0a1437291b10cce47ac44388312fda0fc44458743110a49d43cb95dd06ce4e8c060880b00620e3435b823504620c6c18c80c505ea1d1c9458783012e03ca0cfc667024e012c8f5888710625fb42488883225e49cc32382850dca46c42ee91c7110a4924aee8131044631646088b4f289632f40a58e872de6136c66882ff1905028e0888503033e0eec0518d1085ff038c3aa8221194646bc68841278262088c14286470cce049c2f3823d2aae1ac48d841278bba04c4111964129aa049c11e885710e2443433383990dc21c92093c1310cce204c11995e106b252f451a8ce123ba1e444288126847b5904608413184460a143238667047a08cc11285e72bc210a41ac94bd2a720e341c4885100f602f409897ed00524c7c04b8995242508f617f823d2cb610ac5e7423d85fe08f407c8703050a199c2158c0330e6214c8e38d0b17f2135c988442b847a217417fc23d01f210ac17f829909ae10e41b18b431672111e24e82538352094a21cc0f90c222ef465742ff81f22c2c17f8c02885703e4111931f163a312c17fc363177908f61118667009647ac44388831062471cbf6823d05fe03e4333849d180632bc4dd96ed193210960a5847c85ff))) (q (ReplayFast.packedGroup 6 0x3cc57f8b332bbe2ca445592c1169a20748a5924306de03f6939800281e740bc3959707083d03c61f083db16b502660198a990dbe136c37f809901fa1cac45483db0096304c671927323d21eda04cc033001e2a6436f836300f2136c37f80fd17860ea40c183f280f3003c0198057893a183a007c0330ca603e420784db0dfe01e402b809906c61b7c00784311762196c1ed83d1052a337466c85970cca47a437482c727d61f840e4947b0489003e019807900ae003c078836f0c2203e404c93750dbe194c20784db01e602a402540f381f20f6c1e883b10ea23352078c03300f2015c04c994f01f202a43088bac813303e457d8b490dca4d22007c0f90122003c3958a99082a2d12007c59509b61bfc07c800f06aa02645848b670dca0cca04cc6db0b2a4edc1198d6b15f501e607c8371329e00cc003805700f2003c151809908fa016c0a581592dda17e440c91cd1a06222409398d52e16614c66740998c22326a007c0f9329e001c0078beb0852326a007c0f9329e136c04c800f08520a14333813116ce5bac68785dd0bbe20d45ee400f999e301c5d685950db60d64007409981f2653c3088c0701fe1c5c63e93c919a901e607c8371329e194c20786ff19ba327c5d8807918160d6411992731bc61ee442186870cd219946698c812792336203cc0f906e2653c66e847d02965bb440c87e300b6334c3b786870756091202dc65b090d015e0199707073500ce26d800701f2014c019805b00f22c6c5e6837132aa0d641198c4f01322de49399243111647ac02b4099846603e41ac945b064607240ec8e0f18a61e44333923a80f3016c01984db013201e407897fb160503c604c807900b6136ccaa85f513be1d04443888b10621d0cbfd8bd312da3b5c98580f32f3d026600380f900a6577c02d803309b602645818bc732aa60849608bd30c7e20644b696ee8133001c07c80532bbe0d64119809932aa5c3c58a409984660d6400380f900a6577c04c970f185502664b681d910ce01040718371248d01e602d803317ae2c94caa815518c9016e1b7800701f2014c019807923aa02644b6864700b62c94151898508fa052c0ac82cd035250fcbda8819103a148c6818743071e0c5437a82df0bba07240ed92f918b5016e26d8153021e0a4c15482b1055e2bdc3728d0f01e22c5436d805b163a196c67b410f85de052c4f740998e562c840a98c6480f31cac00380f900a600cc58d8c4f08fa052c03c91d518a501e626d98d51106471c2a0403381f200cc03c872b189e475462995dd128901e6019800701f2014c39582b506c60dbc04c86df09b61bfc087807907a23184bd68b8103070c5c80e91e90f89043e1b18bbd015217d45be91cd030502661b78363043e1c741a790a280af314caef970f184900ce5c98363056a001c07c8053179a00cc41288a907a22f4c5e7821f177a0242019c0f9179a0d8c15a803301fa2f3c5eb83db177a2f4a019d6cd17a60ad4ca7800b0dde1774a3b861b105a2d7c886886723ba0242003c70309f2001c1cc8033056a026432b810f0b46070c33982bd000a005c6c98057039e1eb461d81a91e5a3e0c0cb8e8e80af0264003839900661cac4548057021e4c6426e89c715562a343738297129a0f020e1c10f056a024402b410f856a043c0e1997f07b6316a0e1c2b501fa070a087c2b5021e070e1ed8778821f03f445480570dfe4c4c40b82b507b6338c39582eb1825026601980070732015c08781c3074602643c38ce68133001c1cc805707464c4c8fd8821021e109c01980f901320e5e93791f68133015c37f9313102e137402e8819038602641cb97ad178502661b1828501310e8e00383990066043c0e182b500ae01e400383990066043c0e182b500ae137437f97cf072e02442108778872f2bcc60e8ce7052e32142ca86dd0bba5cd45e194d519da5c643db952a8387070c2d1931922962ac41b783a28387015c32d82b509f21c0c29286df26060e940e1436d8f2e1f8c15a849d0d1a10b430a86630cca0e945678aef2f4a0d8c31b410f8066001c1cc80570a4a13e40029319021e0db499d8397077e2ab21cbc5252632043c1b6933b056a087c1cb8c5d277a0f1c1b7834f0e390e5e2ca82b509ba1bfc373886d066630ac5be867f29060f1a1b6c0fd0ef1043e36f8525056a137437f84f90e06168c32d85b707a2070c07e83a5074e4c0cc86829315565d0c3fc4033800e0e6402b84f926321494019836d072e043c0408b2114e24cec5a6914b06de5c1c587439780ae149427c87030cae22a4395801707b600b41f09211072e2c7c373886d162a11fc1e6c0971d2d0db60199319000e0e6402b836d0e56005c1ed802d07990f860488b50879b14941cb8b0303524d821cbc52526264cec40e87791616490c127436d800e0e6498c803300ae0db4087cb250f0e2d6a019c0070732015c98c810f00660db629288e080670dc4ca784dd09f203e40408033000a452c87583231f964bac1e68aad16fa315c1cb86db2e6a0db45e943cd89f20dc4002803321d60c8c8a5852526264cec40b804b24924fda087c371000e0e6498c84f901f20f348a0994f00664e541f093e307fe101c08798210c42189c2af997323ce322c632938d19cd0f8627c83cd26320dc4ca78033000e0e6402b852507c203e42af8d4d064616921f0c0f906e2) (q (ReplayFast.packedGroup 6 0x145458a8900af015c438860680af44344ef403394fa015c54380330a4a4e1a02bca7f14fa016c53c849b00ae29ea02dc00515124c9436a84c10ef1015e0028a7d1512130447680890daa1abc53f405394f600cc43d8741093247da019c00531c62a2200bd2db03a2005a00cc677099a15ac3534017802e517c0074017802e19dc32c801900661bb42f786a48067196438988cb0de211ec274813d08aa0da447540198cb2219c10d92db0ab619dc35386ab0dda077200bc86704364b6c33b86590d7e1c4c95788cb002e12fc26281ab003218f4408839d0ac2594c00594ed0ed9006633b8017098a12fc0d586590e26232c35f8239059a342c15e80190a6e16d42b584cd03e5006633b8017098a12fc1a340178cb21a9422f86ab2b2208a404f85b5068d003e0028256801b00140888bc4800f3d743794005a6320064007800515a62ab44e3898d06e20dbc538973f1535001600680072bbe001400787030cae19cc6c9872b329e005c260995504b624640058779048e1eb437785dd006622f45528aa10ec62a32019ca6713f629b2016c49913c9006698c802d001a003c07c8019159a2a9cb9f91d5152900b6016800f01f229b453784db2632111c533402dacb60dc40168019801e003400395df0d0a03e411a84cb003100b600780f918650066019800c800f003c00380f915822b0c0168ac7003229acb2d8371162e249c4c64019800e03e40078ac3005a2b1c006808100320ad498c86f3162e348c24e803383521b1a016c00f000e2b0400684c126321de48178b168033219c006c00d001e001c00c80f915862b04016836f0d1e2a42016c00f01f200340038ac315820064ca7931f158e014c280400d8032003c07c870300662b340d4802d0cbe153cb2d97cf263e602c5368a9306aa2b4c00898d50f822144441838b225e0c54749822d045e18342ee800d3112124455a963324361a0c228402d81f22b340d48aa50b8e2b4c0169955015e402a029c3e7124e1de2019c01901f2003c029965b06e265540198aa70d1e054c54640538e06014c395802d002e02bc1f240538032136c00780f90066014cbe7931f06aa5a8454a8a651536226c0d485f50152635449c92f31aba473453b88871116128c547853f24821d0c8fa8417071a2094143868b03da1fc2029c4db01f22a9c5338e8701525fec0a58a79151a0aa4351403381f227b43088adc8033003c07c8ae115ae136c00c828f14ea0f6c0198ab124de094a019cad72f9e4c7c54f835515b1006656b80f915c2136cb2d8ab1262247ec4109955072d003e98c800f000e03e402b80190cae60841568033187e2fdc59b93b7195d00ce32b9821055a091c016994f0352094401981cf00a62f2c1d583fd1f8d014e07c93b71472002c02940338cae608415682510352091c0168b1907563fca00cc057001e001c02d8019192627f44fc8bfd04660d6401995df19920bf40d482d700222e9414082830f8220848fa838b0ade15c40938135036a220c3d8912f0b3500ce6228a4718e603e407f8cc90352075a00cc285001e015c02d8007006601e400c8be92bbe171c6004019801e015c02d8007006601e41ac80192bbe087c0208371165d0066214849d192e006465f844b17520264c39866502e1026642d8743174501e607c80531796577c11983591892199c2f395e1018217743c88c410c6e469a019c00f00ae016c00380790066261c4c48bcb0446308a03cc6670cd231dc6348bdb0ada076418a99408067291c0198bdb08525fb463b8853316615b2019ca470c8e00cc119800318021424429885100861f7c88686e12caa06ec412964f17f100ce206864700f214244298851221a00cc60086fd0e4a1ae488a4033885200ca03cc003081a191c1ac81fe80b7001c07c8703191e30fc5fb8cb30ca61c04119835908520a1465b95df03b231bc2658315081a19a424a82370d8217743e187e9267e1bbc1c382db00163d4c2344057a3aa003c39597ad000e03e402b807900a631145bb896d0c8e577437291eb163246c4443847d00b63e342ee883102b231040e9954d188501e6003800f2f5a1cac02b80f90ca601e46478cb3173e0a14aee86e523d62cdc8d8888708fa016c7c685dd1062056409881d32a9a32c203cc007001e5eb439580570b8e324c5d286e50e5206a44b58887110a22242968d030ff61d043bd8571093e08f459e847d130a016c0a584d719760fe40cc86db0756512410880c909ed015e39580f90e06325c65b8c491992194c24e8285047600cc00c8683197e196c02d863d1682102c1b1836d0f8e5eca00cc019198a4f1c2ee96eb0c263922019c0f9196e06a42228c76801f00ccbd6800e806700cc03c89ed00ae03c40488079001e00cc07c84db01e6304c089809881e75c1c01940f180665c1c019807900ae27b426d99550133101412940798066015c07c970701322c2403c8a99180501e6019800f00ae03e4b838c0b022601e204cc0f91816655403cc611180d015e01997070005003e26d8033001e01e44f680f30132655402b8bc306fe307423e805b01e102660038371329e0262079c0790066103c26d98210cb614fc4e3881d0096490cbdb80fc81e3052cb7688170ff603c49d68f35039203ec48340f1888e339a04cc447195501e6007807913da00ca03cc079001e00cc003809901e2) (ReplayFast.packedGroup 6 0x9b454f8881085d09b61ad8367089e2a540d4826d15224ddc549426d86b60d9c224826d151e13044768f71085d1126224836706b62a6a227c44906ce0d6c54d844f0436024a227c36706b64f64549444986b60d9c2248a950c864c3c5478f7115251126224836706b61264c718a8f10f61d040d48e3b2bbe526a224c35b0892024c1fc836706aa1a0439f8a9527ce152cc53837b1522201c01981111ef911261ad8002830b06142248188816363a4058420f8b2a083a226c0bb03350d7e03680650a6e17aa19bc4b700f10b3e10d86bf0e2616e42fd92c907fe1bc41af93bf059d09b62ac960f0e0a000c04984af13b209b485442e389b6495a0ccd1c7241227d20c0c36b005d04de4188797050a1874309841308320954bf69779237d024e5e58199009a22045eb404d809a04dc5e6404d81262c5c0cc930f178e01345e984c117962f3cbc598b8826f024c58b8199035204dc3d08bd2826f06a40498b17033213045e786493205024e0cc8bcb009a024c5e9855909822f1c7cb8bce812701349088bd2809b06645e5804d179a024c9bc8b168127066432195df1ee22f1a026d30f178e06644d78bca804f471409b401783ce300400b8ba9053608a4c0c8ad6802f01340138b410452079c600835b008219dc150832325be150c2ee8cbf2102355c1d28181002e113c624404d8452079c600835b004e2d0466486d715ae4ecc1198285175230e407182a10392114466294d509d2013419182e2809b009c5a0822903ce30041ad8cc90dae2b5c9d98ba908a2331487e8285181a21e43cb823304aa024c15080e310e244ec2269501296a539422f804d04ca236c28a83371d0a13d2228c22903ce30040138b4119921b5c56b93b317524b84cc6444d81260f046248d711c32585c52790fd0cca3312189c36b0081079e0138b4106d61134114402795ae1154438913b004e54ac600402784520d9422a88770f46009c5d48295062e22bc65f81e708a1009eb20835506d62d0456b91a9198a009c11486d9282605841ba942305521c1c22c957503ce332414286651da2124418582990626383419395d11706162c3ff8cb688b359048d48cc506d62d0422c802795ae32fc01396cd19911166114964106d62d0436c8ad7235233140f38cc9331a177414c85bb0ddd11461148cc915ae1b64bb68ba883cf19dc2a1402795ae115443b87a308a22ea4438913b197e54ac0f380271801115688c8228804f21e443b8d030f4611445d496b1282605640ab80271dc6342462441e795ae0ad40f395752682259422a83751801115611486d92f11114611483650db20a5418b94ad115e0724748444f845217742fd89a2889b5d94020400d801a0a4a225cf6f1c6e3d8a223c583088b15f487940a981520ac221cc40702920162218c2350536096a217c35b0a1d10b667a837c85b30b64c2b442188422a541b382b088430d6c05440b78df6507a002c005016d107e0029294882b00142594411800a58da10ec005043909ee002827a881b00143114405800a5b3a1fec005301d0fe60028e0284e7001413943f3800a56c21f3c0052da90f96002986c87c70014bf243e1800a59321edc00528fd0f4600292a8878f001496743c1800a4ae21dfc00519a10ec60028a60874f001450243a3800a33a21cec00514b90e6e00289a8873300145b74397800a2e9a1c3c00517390dce0028be486e3001466d436f800a32d21b6c00517e50da60028976868f00144b94333800a2ffa186c00519290bf60028cc285df00145ac42eb800a2eba16dc005168d0b5e0028cd6859b001466f42c7800a2e3a15ec00517890ac60028c08855f001464e42ad800a3142155c00518fd0a4e0028cac850f001460f4279800a33ba135c0051951096e0028bc084af00146724253800a3222128c0051919091e0028c66848b0014678423d800a2bd211cc005119908de00288c8846b001460d422d800a31d2114c0051995088e0028cc6843f00146754219800a0dca108c005160108360028b5c83ff001459a41f3800a2cfa0eec00514e50766002855083af001461641cf800a318a0e1c005188d06ee0028b7e836b00145914199800a2f520c5c00518bd060e00289a482e300145574153800a2b5209ac005159104c60028abc8227001456f410f800a2a7207fc00515d903f60028af081f7001465e40f9800a3162079c005194503c60028c10819302fc95240c1a162429c2768f08815f0a84a3396012e4502a600297d6813f001483f4099855654b2044c18b031e03dc13c405b85520dd418640539f7237b47d94033800a00cc5408a8900a62a2c02d8a870112026453d84ad14f2083453f4099800a2a240298a8b00b62a1cb3a8a7e8113001454480531516016c543864300662a040448a7d14fe472c53d8079150a1b8404c8871221a46aa04cc0051512016cc718a8681130014544805b150e28240298a8b00b660c454340798cda47641e9855304d5016e00280531516016c53e80791512447453f4079800a1b5c544405b806607145404053800a475453b8a8906b6014c543896310e25cac53f405394fe47540028a7715120d6c0198a810436086453c4033800a016c0198a8914fe014c53d855900f22a1c32198fb2406054453b407980b6014c53d83e30065014e0028a8900b611847b8805311da1304543405b94fe)))) (q (q (ReplayFast.packedGroup 6 0x2f415a8eb900ea02543ab87851a0240f4180950e81cf058c85c40bf81ce057405f40e79fda0e0483b8141017f0fe405ccf0b06aa08fcb5b80b920ee0e0415f8fed02be00e4000925b2d76077205cc35500725adc11f8001044e077c09981dd2d76034c7a781b9105d00e601c90bb057642e201cc0e30216397c05f802901ce0d546a18fed005642d40a2915b1ac6032c85783071d7202e43ab875325161d7485d94c108c209a4091812f05ca3c2c01c8f60824737cc10a8207217a40f42e794e705f21d92085c3551a863fb40bc90b881cf129483b40d9893a12640eb40b3aa1e57ac102402b888e549cb0586ed028e4934356802b03c606ccb0480b301b2038c18381ef01ce04a41918d27215e42f472f8f6107e20854014824d060601f4085828a81b3051c0d9802b1dda002c00784932a8d028692686ac805700ac094800b2c15019e06c81c68057051c0d980d701b200ac19186ed0d5a0284be0806702c6000473e823506b203f2033c02b0646272403480d901ae03440338cf90dda0284be0917131321c1435680b306aa051c09186cf054a0a9c16881e50a7a4bb427c939f03b252142138277045e07b4000818c83db3a547c08fc31cca1dc4b1e418d80fa08d4171822282471414b0540a181ae0d544e4837d0e0e2614a2582a3047605740b188e902b245840508277031a0e7ca3440a18d060b52015c6ed028e53b40348eed05ee0fe4383960b0da61cbc05089c9060e038c78d90f71da606cc10a802b01b2034467c90e91cda3dfc1f88075049a048c06441eb8002044a0e4c00100660d641cc41c781ae032c21e41bd82c242220d6d08501c60e1480481af03621334b4b417f8d3e1a645b1413385860102028c56702fe0f4c8ec80510266139428f8ffb0822106c9ee8780833b12bc0e34139892206fa093c1d921e50386327847080f300040708101024e005c36b813910e244348f991dd24162ad45688ac10b3a01e401984b727462b4a09cc1270dae040400091d732ae2a9410d8ad2824f038400088810dae049cbaf8a9e824f0384080888109b6000409380330272071457994630082190c43b836b00be29d41478abf016e4f245774139824e00cc070888100022b2c375845d062629d2093c00128c635a4a09410181c2040457088811599040607081a90002040445a88b1002e0b9ca4486b528c614bc296874110fa15c43a1838b071a084cc9f41018002066444197610352518c6ce93d926ee21c48fd9113287e184c0a591f9153e2afc5588acb08fa072c14740e184da04048ea80e1024e04e2070c0e100022a54260815125ea23b42d341278d0a038400081a9035a06643a18823203a5ecc985857106360c6401dc0c70332208c2b883ef035a1df436b946327b2367443b84a70ff61fcc943874b2cfa00ec0ce410181c204040de81c9024e04e20e4cadd135e2ada093c127035203840008199104615c40e484992f8229a20e4d7c114e106f608080e10002219c01981bd15ba518c0d4812710e24ddc53891fb158e1094a1f41bd8002258c43b887d24ea1d0c0de95e32f82072456141bd8c86658c07081a926ee63ec0a595e3293229aa080c0e1037a190c4778a9503524ddc0168a91151e583c080837b006506f600097611535040623080e10002190c4b188ef10f221c443d887d152a227c44d924123f61d043a181a926ee4074bd9810131f6136c29f930b0ae22a4418d83190d121a2c0a6840b082e5a0cb078559026607b40de882503d6172a136c0e104da475498796b510ce00cc16c8a9b08462aea16cc0010c86017c36b8ab331622a3a136d30f31020384000826d15661b5ca0d821b154109b6070800100be130447641e790fa222c89941c9a80229ba0e3c7052422364c32c93e903f506b640e887d13e904e64338032824f000469f41258ce648943554101835a128c2b840e190ce03840198a6d062e1b64000810110ee21f493a8743024a4074566412594da5004b5a8ac082030004cab8e3109822b4a070c033005e2a4c03780e10dae627cbe28ac081c32b340d4800128c634c443e8ac1019f1d0c0058099a8820e2a037c001008100be189800180de09b41aa800100c600bc067406380e21c1c191948f28b6517c96f8139080e026429e847d02b217e2017c26d06aa5adc136806306aa512c0ac836706ca0004213870700e22f6415180e10bf208ec0e684d7005e05a40ae816506b6402416c8383038e0984071402f84da018c1aa944b02b20d9c1b28001005e109c383807117b2052c07085f902ae446c0e481db0ef22e6cc5b88710bba47ec88681d30a82049c0f340e18abe43cc7bf816302da05a417a8e6d1e360494a2c80e128420402017c35504da00bc03742e186aa5902067c26d00c6512c0a583670066033c0f398d11561033e1b386e5019e193c36b9438819f487c552406f88a2018e8ea826c80b301bc720400184da4754000403d9fb63e6479e400186aa09b422883650002018c227835b20120c8c9bf83830566038a000c355005e01c41518707036208ecb20937317b205640ab816302ba057c0678f7d1e320b147358059007a048c07183df05c202fc0009485040e4112017c02f2d6e08ec8a1937288a30d941b38a6d110229d2227c1572d5511260a587a8885f14ac29985530c1246442b1435bacce4022136c35b06ce) (q (ReplayFast.packedGroup 6 0xb767fe804c85b31f4402642d58b72013213ac27500990b46c27804c85871334026406180c2013215ad8bb00990a9ec50804c854b13040264297b102013210dc21b00990a464f0804c851f5efc026428daaba0132145c9d9009909de4de804c84db21a4026426b8d360132134d2af0099097e91f804c84b74b2402642578e260132129cd93009909168ef804c847f21fc026423585da0132115c9550099088e35f804c843f484402642158bf60132109c5f30099082634f804c840f1a7402642058d2e0132101c677009907f633a804c83df19cc02641ed8cb201320f2c6550099078e300804c83b71a1487c41cf898a01320e3c4bb009906f625a804c837312bc02641a5896e01320cbc4c90099063e146804c831b12fc026415f8d5601320a0c6ad009904ce36c91e0825f0dbc17582af05b624141df406386d6018a08ec675034902b620d80ac80e30dac038410b8c72080a07ec22b087103be2008290815f0a541e5408b879e022a056c6590685009e32e81db004d01569c2884e809b015402681a900021b5c387807590fa1d0c1c5831510f61d0499440739fda05ec85c403b8dae0004387887b0e8206a42b7852f0ae221f43a1838d0716084c01d404d80e6013405680550dae641c02a920b110648249a58ad280e7013403980ad00aa2204649404d809a47545fe807527ce136402a86d706f6301203ac04d00e6324a026c05500ea01cc36b80012ec647545f8941b009a152c057855721e502be02a976323aa2f8c03f8078815b01cc655805519921b5c000941b18ca02b41d4865d2ec6307403c807f099e322a056c05519925d8c0178c1c80fb0c8c057407380fa03bc664807500aa0004020946310e247ec8a692c1183a322c056807318c902b69ec805480e71a0c2a984cf268e02b432e83c9075215fc039407d80aa000403a888100fa4e141a8407d80aa220403a80010dae01f4c7a8bbb17fa2cf41b582a30a6601c402c842f18e6082403c40efad6a01d602a800128c621c402a800100ea301cb958cb280eb01546598075000203bc66e804106d62d140fe942a81df0154659800128c621c48fd807506f20d3c96095e518f901d685c8055196601d41bb888119b901d66598bad00aa0004020836b168a07f48ea8cdc80ab088c02a823502a20474a1f40518ab2014202ac0ef05de01540a5807506e206a407e836300820584a1d40ef80aa052c03a837104465f04743824480ab03bc1bc805481df01d41b881a9048a504c12d944b05de289c1b180fc80ab01d41b881a928120bbc07e836300aa0914513810a80ab502417780fd06c601d41b8822300aa219cb07825b04a60c5c80e920d0f8502fe4c2847d09ae63f203ac0ef00aa5ad412280bf043e1b8420680750a66517c1778223025e0dd411a40ef80aa5ad412280bf043e1b8420680750a66517c177822301de08d4097c35726c503be02a96b5048a02fc10f91dd110e340c370840d00ea14cca2f82ef04461c1c15480fd2ffe0d8c0e7854b01de37fc192832708c6164c0de941281df0bbc02a918d018242dc1d285132246285412b40bf844601d402a859d04a6104cb5a82450cde14cc05f86bb01de0464248812f0776119c3f491c70a8a05448d48234825f43f403a40ef8a6606bc0d885c30ddd02fe03a80550b3a094c11196b5048a606c44387ed082619bc29980bf02321244bf58466817f01d40d781b10b86535203ac05504b65ad412286e500ea02fc17780ef04a6606c442927532da07a40d781b1025e087c33e85c4825f0a5437282230253165c81340ef817e0bbc03a80552d6a0914299825b0446154c0d792a107a6087c20684db0b2e0b0205fc0550a660d7c3aa86f3045602fc2178252817f015429986f30eaa08ac03a96b5048a096c37282233036220c07785630bee17f412b83d1289901d602a96b5048a096c3728533044602fc08c8253092219bc209981b0e5a221c44287ed24ea119c1dd807529220bbca2e80ef84b61b9411180550d8610c4224847c80eb04240cb851d09ae1ea202ac12f046a09ac111805505de0a5c1ab88b280ab04bc03a8129048a5114077825b0e0a015440a4129844604bc11a8075029609acc338128825f088c077825b10ce091403a814b01de096c13598332352103208ec81d24860472094d3d701f901d6077825b00ea219c12241238a4a5ea203ac22300ea09acc3380ef04b6504c11a811d849e03f203ac0ef04b6054403a410ba826096a077c2e9023a09148ea810b01dd04761748123046a110c924811c824709ac091944b0446052c743837109b21bac3d482530e524d244428889039e49243bd84ad014502b605684b91d85048e13582ef280249d4221411d80fa09ac9fd837102460474129412380fa09ac987824519f6088a08ed275244607a492481110dd613649e1820f0a06087c12b83bb32f1042e987825304d601f4111841323aa1bfc08886eb046a0d34081c97d17f503be135837100fa08d49fd8805225e49cc07e40bf8a66154c1f540bd823a0bca05cc2a305bd02a60b697bd03b1025627c99210b9101d6a098234807300e46f98355017e039c03a816d02ca02e4c0a80ef122a5a1412f950e80eb0d540738075031e02e47f68001035242ec15d80a880eb02fc08180751dd6639a03ac0bf01ce3fb41c090771cbe0b74b5d90250206) (ReplayFast.packedGroup 6 0xab40e1868f1d0e5d3c04940158736013458b86e3002a024c05f86670e4a221c441888b0f2e20c48978743013a05c205fc0bf037603dc134818a81ef00548ee8883238e070c1f3943e802b013458b80f701f206d40b8836301fa1b8c394827d038622140d084dd002a24dc9248e4703ae148c0d2839281fb05c407c80f7017e06ec154804d162e0e6c0c1827f05060a0411d964123520dd4a09827501d605840c581e92aea20ec72181d703461fbc0d2940d1cb503e602680bf03760dac38383211a0e03dc167893e81ef25b407b80bf0376199c02688bb062a508c1ba941300b6055c08d81db20a903de05f82e10375013607b81b5038a070c02680bf037603e48fc8887110620c4897974501265904a09816102e204e4bf640f98386154c0eb841301ee06d40e280bf037603f438382a92352504c0c5814b042e05c4370882d251e1ea407c84d7142903f60e1809307ce51b4b7940f7817e06ecbf38093038603a4b5040bf81fa2c5c05f804d8cce19ac337818b009a075a05fc1c30dca452444280bf01ee024c074936281ef03f458b927503861b9407b81b5052a4a6c0f491d90252062a07bc0fd162e0ba41b582a300e207142998059079102fe0e191491106471c0eb80bf01ee305ca2540f781fa2c5c0da80f7038902fe89780fd162e070c17480932e8a02fc0da40fd81fa45244429275280206d40e18cfb0126512c0a5983281fb184c0e18cfb0126213c442888324ea471ca00956f324606d207bd5dd02e102fe26d91c703761b9420987a9017e0f9a074c00106b205c206ed50f21760e2c0dc856081b300041068363047903560f684370c7902ce4ad83770abd026606c8302812f58d4072408f81660462044c41b08ae20da03ad12127ea2122025c33700ea012c0448081001601ba044c04b28be01d43798315063e00ca03ad1d500ea219c1cc8397058e5d1c40e9243049e00ca042c1d92c46439a025c253010a012c1bc8414809700041528867009601d4009821f0aba19242b9887d0e860104005808903520262044cb871ee22e7a042c86700ea0224152804b0daa0004009857310e25cac5cf8b8503521dac5bb81ed01090226197886700ea0e5c1638033039208cc26d970e810b0004387887b10fa1d043a1812480eb219c04291d5261e01d45b39763173d01d6042807523aa4c3c0448b6505f60402044c00103321f0c5cc8032810b4c3c17591d50732577c1c38123072d01d604482a5009600cc326821f0ab2020c98780010daa02140d480750a8d0226041825303760e5c00f83790005021e109806108e60502042cb79172a506c5cf4083843e1564987819c803f021400f8085010605441db83610065021698795df033a2c5c506838706fe04d2041d23308c2007c09183e0807f0dec0f18300803f13740a8829b27ca1eac4029487264e4fda009d1d5002606c410f857d07b1006e0a8800307cd004e10f85570576004c01f8187297e062414b81ef0e0a020c146801b01a616f4085808504d60e4c04b8da080370a340a080d50432007c00d84e71a1a3a5a041c70503de087c15d8013007e021c2ab8187297e0a5c04180651a0e3a5a041c2a70106081c1e68392810f061c10480d30436020a01fc21f052e580400982bb1bc1004e00983a9043e1c140f782bb0026164c1038b628027022410f82bb0e0a00fc14b80f70af63914a2281ef0e0a086440a8013112e021c0bf81f68113087c15d8e4502ca059c3b6808f06ca511438281ef15520794ae0857b01d2639c14b95e7028603741ab9695020e03dc044881501fa28b4184841c81fb2c5c182820b0222072402040dd843e15ec0a080dd01fa43aa092c1a927be04921efc2c30ded0b7e8e9848505be57c21ecc1af05860ea217cc2a91a4d0bde1f680e484c7157c6504217a3f64434c768544836f07cc07d947702a50256333941306ea46a415480951dae03fa095c12b1a4d05ae0ec8f92819b003c03b8375284642e203bc28501c6003c8ea81db127601dc97b83d9279a05ac0b381611fda397c3ce950f2176069c01480cd05f2098c17b95c72cf2085c81e8f95204a39340db98ae87b3003c14280e300ee076c97b814b23aa24ec037804106c600e4108820d04c2099433383d5060a17747e790d50dee493429981fe80ef003c0ed893b0e0e076c378807717b20be474b43d5a38247e217fc2ff00650f4e369855e879707b426781d0866f475400740518d0a0142026c33700990286050804c824b0494026406780ce01320d6c1ad009905fe0bf804c833b067402643c98d0a10ba05ac0b500990f16216804c8303060402642cf859e01320e8c1d10099006600c804c803b00740264045808a01320adc15b0099030e061804c82331a1408c43a9878a01320e0c1c1009907560ea804c804b0094026439f8b420132162c68505890e2e3a2804c870b0f5402640ef8d0a03ba1bdc3e9009907de0fb804c86e31a4c02641c5838a013201ac03500990d9e7d6804c83f707ec026411d823a01321b2c45b00990d6e23f804c86af34640264351905601321a7c46f00990d3621e804c86873a6c02643278c5e0132192cd7f00990c1e1ec804c815b02b402643038d0a0ff2180c56b00990236046804c85f31a14ada42f78d0a5b42179d2db00990bbe342882e85db1a14b5f42e58a86013216fce1f0099))) (q (ReplayFast.packedGroup 6 0x69c0d181a90cce00bc1ea91f9110e20c4bf683f10922222c3a18883238e1fb43cb85dd002a191c1428369068e136c0068389026e0c3c2a287bf0e8e053c0a68193134211ac12a83bb04621cec1de824a801b001c00481a90562152c0d0802f050a1c8c1aa83f907020034013837d0b1e0ca407182ed011d009e19183f8801b06a4158854b0342548cc0a800d0342001c391837d282e0654c73834a8037001c33391f911161d0c0178285071e0c548e883d4801b548c2ee899b29aa009c13940098cce003403c8239046e054c30896a102a2136c8fc946d1d0e151426f888711062224ba3860b083220c4366877b0d7a0a7414f80090ec21fcc00d82890706029c0cd401b80861b14bb881a70899003633382850c8e204c2f395e1044a10a41ac82330f82214401496a12a720e341c497ed074e01ec0d181a70865001e00691d50096001c00d8015006a000c02480788037003402582e923aa001cc4f80810156152c016801a805f01e4087402d8a961bcc37783290656118c08c81b102ee024a00dc00d23aa012c1748007313e0204055806f00821bcc19480ef01c60a141c1810f026a0e840a94007801a012c8ea802f0156001c158810f050a00e4bcf831517320d54a91831b0632191c0d4834706d2006c1748333005a0dcc215836d2c1e156402888250cca209c24884a30942385420d867f084e012c17491d50e0a1cdcbb9826531ce33f48328f9b08a6584472740398c8e0a140d4800d23aa006c02582e90e0a1f1c3e287c9106249243a0850927f60dcc1b6841b2c1e156402888252a9a15c407884910cba33f4bb9400780f21b5c8f783150002001a017c0390002003401781eb23aa006c025829b0e020ba4382809f02460544171802d09b604d4a1f822f0262205c33f841b2c1e014431e80ff0cba011e37c940a80730034017804b053601e41d78152805f012c14d8285328e0d6489d87c107120c54003c0070081003600680ab000200bc020807906d613f443e874300722e646054039801a5d8c00b402f801a0004321871500f2159c04c8016801b02ac00684910072018c08c823d050a038c0238015005e1254383836b05460884bf3825101da4fbc05e82b2808f02ac11e828501c600e4006849100c604642a5858f008e1c1c1b582a304420fb436982ef01121592023c039084e08f42b3828707e6005c11984db02a2011a031c0e9007206c405580df00c60a8417b81730589037e1b582a305ed018e15e81a1050e288411e403981d2025c05582cd0352360c006849d002a1264128841b092200e47f6837d32c20d2413382652ee612243b282f480730b340318287047a055400b400d801a0b340d4803901be03a404b8fff1fda360c274825d04ce4034a6a8435285e1012074c0e3050a08f2031c0630155037e01c800d0156018c0174039801a0b3405580392896005c0a597ab23ed00e600682cd057a0a1c14d840904790036055800d01be03a401c837d215e14cc25e84c30bd500e607480df01560dac151944b008208f40ab8039050a5b9407181db04420fb417b84631b5d03a606f800d002e02ac00a802f06d60a8ca2580410296055c01c96ed2dca2064418823d050a6374071825104420bdc2a9941881bf02ac06f97e7005d037e00b84db0ace109c074400d81be003414984d90ace005c074c0ab047a5f9c14383f302a208cc023c24f223e04dc3dc400d81be005400680e928a64fbc30b8047023103a67b980471efd037e14980ab084e00bc383836b002e45fc40e877d047659040389373057a2f64006814b224e3df40d080bc815702ac00740bfaec6302a055c0ab019a01e2057c70706ea504c0fc880901bd02ae8ea80cd0479029616d996d05d5026643891fb10f200049ec81372225024e1d9845e810b508ca09964102c24022017c01b005e0054143875f0451013614294ef22824e64071402f80360b3400a804d005e14cca2f827a805f006c15e801b050e08a426d802f24ad013600d8293050e0054114840f17f62074921824f047900be119823c8037219c01a802f00360dbc1cb830d07ca013419c811f0a4a02047bb404d86de005424e808121c614941864035805e020400a804b00060f1c00d830d267e155c116866909b200d407d86ef278a177431a82fc806b1bac14d85950db6083c3a78e6f015e4ce442f87eb105a14a429387ab014a51247009222803700bc00d8015081e000c025829b006a013440e924307b60cd2026d7a3002900d63758111020605f2017d6b52bbe02640424015809a024c01a802f002a091c02581c307ce0276be193f280ab0de4129404d802a00bc8ea8246806b00bc00a824701d24754049402f80aa024c000802f0626013400a80cd156100be00a809d006a01540178092813b013400a8c53015621f43a18c49000206a41c6896d0075015602680152ec63122026c6d723aa024c02593b300f1005604e80150002015c026805516ed027600a80bf110230fa026c0bf013a013400a97e704d201e432880f700ae2c6c0998c4c81ef005403c8651163204cc62140bf813a02fc07b9907002903de04e81c5162e005448e8aa4817f071458b40ab8002518a04ec2e7002901360498ae5002b05c402681bb002a21140494015813a0054156944b16ea070a04ec015055a01340dd81b502e20d8c055404d802a) (q (ReplayFast.packedGroup 6 0x15400383c70056009c38282a504a6000c01484150536004c07d8153045a651c32682330f72340c3f198ab002a07b401682fd2e5e102c0fd804508ea06340e782d1003217741af81b6805b08d413082448027009c00384150536087c15283c70026054401683f9287e0dc426d82e3102e08cc02380fe805b054404e402b804e001c009836f09b600a4155811323aa1084be582b0804f001c1298379000e004c013804b005210840158a9517ee01fc5ee402baec2001c00980270dae4ecc5664029800e087c2ac8002804f001c00182a511da00040d487150082033c43e40238046001c0018027002a08ac2af8e2104ed009e011960b29de001c001801f084e009c0f2825705aa0ffcb0a9711132214f409e802903b2157ca228f928053001c0fe870707ee509c31e4027884e001c00180230a465e9c01383bf01e62dac1d14027884e001c0018023075607642af90ca8047001c001852304360b6400a801b0046005c186815301f60ccc26c835904664edc2ca86db1a2e35ac0f985dd25be0e5a011d33b0ef25c1c078401f800e1bb41118027073e050400f80251f96008c0ec87cd087d008e00386ed004e007c01283270046056c0ec401f800e1bb401381410006089c193802304ae088c00f8149005602d400a8d7101a615a4b3f85b324c600a463583231a2a439c87a90cd201240c47be8f69018a036a014d71b2ce2067a013c149004d007e0a4801f004f100c164853d0af643ca00fc023000e00ac3768327003e05a40b6816f004a056c20f40038006094a011c00702920ffc29e821b059e5e9a00fc0070dda050419380b5002a35c40698f4e80070cdc0118007043e219c00981ef0aba000c1c286ef00ca00fa001c00723aa004c10f855d01060054001801f054a148c1b891c307a2012c07d8c190619008e003821f10ce004c2ae804b010600541bc80030842007c647910b06dd00860d883d8801b006c003800d00260ea4061839309d2070493e400d800e00cc10f8035006207440198039005a5804003801b0052087c01a80310e0e47b409080273096554c08f944b232a0c740118021067e0f14036806b03be45e416a83b50c0a001c10f802f07ba20040064039800e00cc10f8035006207b438383cf03aa00de101815e806b07643024033805260fc003855d0abe09b415280830096060400a83e3025e475c01b86fb10ee32bc647805d166d00a601486ca806307b4267402f81aa081437b402d800e087c00d80f5075a0b2c739802d09da0e52016c007043e03d400d8ca1068218140ec82cb1fc6110421d83c5291e359c1f140278b3e47b4188401b800e006c013999d2c16086c01282d90afa005401997a71cd1009e013801b000e00b4af3802f043600940d282d9002a3ad4bd394a311b900be12987070abe0a440ec90b6805b009c003802d28264fba016c2531a6a157c012833c804f006c0038027005a06940de81c7037200bcb3280b327de14f410e814306823d3c20f402f8036001c01681b9038e06f40d28027005e14f40a1813d2c923e4a017c01b000e00b40d281b903b100b60138007003607f43838343005a0a4408e8015005e00c401981d91cd100ce0fe94a330d60d32018c1fd07ea018416f402f804a163a016c007003607f41a18027030200a410d8009004a14ec00a97a7005a07d4516844b022e06441a08052805b1c1ca51802d02b20d24b7e808725c60d9a016c7071b420be4ae886ce805347542af4027804e15f4b054027800e006c03394ed004a111200dc007004e094c2b280292282582c00d95e7027a02c4188402984a6159401290b6804f001c0138013004a15948794027804e0dd49f74027800e1574b0591410e0e50f40b580f503da09c4137808a803734d49a68262801b2d2416d8b31320e2cda004c1e30a720ea2003c007003600a401991eb11121dec44191c7110a4924372800d001200b41b582a3289601c40a581530c22136c74396f3002a044c09884ad014604d42998059004d00b600d800d03ba006c00680290066001c8f58153052a1b94096402980125f9c014801b001a054c016802f001604d429180070dc6199c8fc88852492486408484dd11161d0c27f8883238e221c418924100120aa4006801b046e08e411d91a906ea504c04a805b01fe03ac0a585e1062a178c72f8545117601ec064402f805a001c333800d0036054c8fc8883238e221c6818009005e09fc46f83752826508c07f814b02ce1844b7980c1002a04c41d281cb147a00c2017c0070cce003400d81530052077400482a911760c548d4837500b603fc185918d09b61b7c1989575056e0ae477b402d808200a617080088037001c14280290036199c1ea85dd23f2221c41897ed0922038c37b8119044e039200dc02d050a0024003872301c6006c0ed809706aa590408f80770442157ca0c4029801200bc1708028805f002400d80070cce00b400691f9110a4924291835506c600bc0f9821127ee07fa017c02f005a4fbc29d8009054600b414280e304420bdca0c82f100e900be026802d850a0024383802906aa00b429980e32c82025c03b8949044204aca0c402d800e199c9d583d48053006c00440278aa60f24295948f02ba06fa00dc3130199003600080070dae413a004c0070012006c308800c80370b9c199400d800e220400380090036) (ReplayFast.packedGroup 6 0xe00040e28001000e000c0048005003e009418081ac800b001c00083a9000a065c16140058002001c01083928007000429d8007000206bc10d839301860ea400181a527fa0aec93e40038002001c10d839301860ea40d681a527f9000600380050026000c0008041003206a40fe800b002e5d8c0cc8823261615c429184910686009c006804500e50036a2f80508017001c0d4800100ae079c3a1838d04fe08ac00a91d701c221c4291910d0022213c007945f16c90016003801300060004020836b003204040d481fd0ca2001402b81e70e860e3413f822b002a475c430887910e21244681910d02be050442781e50bba021402c40058006004c00b80070075000e00382230016148c00c8003056a0a44056821500860014696800c8007001c00c81fd05ca005400981d9000603ec1d591252199000e4f680028017006400d8003002606a400e800b200a00a40118d5d03e500a600381fd00d2071c06b80cb01a2438c1a8822b0402399c00a4023a2b606cc841813f1e2e0afc020817b21dd002e0038043002606a400c850b004653b47f68d83015a00a40078007011a360c11d8375069e079401586ed02921f9c00583b903c100ae00590ea8053001c0c785b48047001c16e8018803b001c878900b00ce53b200dc0070446006c0c0801d20163fb402282a100aa517a00dc01b004605140a386f68047001ca9280a08037006401180292176010c003801b1c3a145ca9b83668037068400d8345019658248ad86f28053006401480070366493403380cb047e0d9c02186250a22014a014c105028a051c1fb8028804758d400c81a1333a0d4c2eb804f020a0fdc0118029a8be0112011c01b217611e41a24019807e006200dc0e71fd9003600382f302f20a3a002c007037207b40098223015a096c86c835b0a2e34b40548e968007001c001820305c9000e002802d0092165400180390052006c01b84dd001a267c01a401b800e006c18a8005000600e40e28013004600d41518f8d08fa0dac05c93e107865b948bd816902ba06a401e4023809200b4001803924e60a6c3db87bb239a00a402686db0045006e0028049005a16540018039005600dc36d84d92e6a00d4006c00700360034a25802102c6010c879402b800e07140098005009200b4326804b008e1b6c01780351f1a11f40a58159005206a4a1f802b2f6a206440e91fb006614bc681877d0e8620840cd901d2f3e15c405d824d0492090c1408efd0b524684a06402f800e07140098003328200e2011c007000600e496084db005e502c02d4003800e00c401a83cb004600dc01880350532138c00180ae80b7097c0194003800e00a40118037038a004c26d8031006a0054988881d0e8606a418a8323000a000c16a9575072209fc13a40318052136c01481510a822074921824f0059008e0118013000e00a410d82cf002a271c0244023800e159c01484f90086149401190ed03b206a4091933d006a00c40174023804606a499e802e80b30bfc57c40038006036202ac00307a5005e0018016800b000c002405380060732028c0030121013600183c08097000c1d8404980060e8a023c00307390116001837c8087000c2af403f8006158201cc003057900de0018292806b000c1434033800609e2017c00304a100b6001823c8053000c11440278006304a00cd0f30032058c0139073003243cc0bd817502c605e485d826513920fea013c0270026049c365800703da387401b4027804e049c01490f3000e088c0e7818d086e134c016804f005e04540d583de805f000c00383c501b900b6192922a8053009c0148d630de500a601480070446049c0c684d3283100a60138007009e00a4034806d03c602c49fa86f729160c42014c0032c02013c01390f3000e088c26980290276096442086f7005e10dc10a8205001a0f5c0c2831106ba0f1488282188053013c003822309a6009c9fa831129161bdcac2927c804f667400c401d8352004a00cc6cb0027001c00180130abe006400d800d004e288c1668cb7143e327c03c8001003a2d2436c941b002a000c166807f0062320200ec0010e0e0dac038801d1a0e42547ac909b249a413406383ef021a0a0403f84a8804f004c0138029191e2474566402980262204013c003003200342af836f055e1b8c26e802706d601c400e81b3249a032c183954b0555009e15786e3004e4d24014402785b60abcb1a82eb065a514c08883171ea100660018019059a02fc65b4019803222046478bf72416220c480810080330dbc15782b1005a33ec19d815105ae0bac16d986700fa0d5497d4013802600641b78027056200b416b825f05565d1ca0a826905d500b6158866b0dc210849b1402780320dbc013870709b62614151847d048213940a5815900560b5c37093490f52005414582aa8057084c0e9402785b6136c01382d70b2e19ac37082c126920bac014c3cb0029009e11a825f03d20aac8f9888524ea09a405240198dae220456680010ca2435c8f088711962443412f82d28027000c1668cb72ec60004605870700f2194402f8c8103fa097c66c8013054611f4120814b0516026c00a401380060b3400084fd10ee194438384db1692024405b8cd317620794249863d081607c2001c04b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41053 : (runProg 6 (evenMask 217) (s41053,get4 s41053 0) p41053).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z159 := (m.upC 3 1 [2, 1] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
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
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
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
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h31 h32 h42 h46 h47 h64 h78 h86 h87 h96 h106 h109 h122 h123 h124 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s41053 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3715,(R Z7479 u46 46),(R u1 Z12 1)⟩,⟨Z967,(R Z4641 u109 109),Z967,Z967⟩,⟨(R u68 Z1860 68),(R Z5565 u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u124 Z2709 124),(R (R Z6652 u64 64) u128 128),(R u124 Z2709 124),(R u124 Z2709 124)⟩⟩,⟨⟨(R u65 Z206 65),Z3881,(R (R Z7722 u64 64) u128 128),(R u65 Z206 65)⟩,⟨(R u32 Z1193 32),(R Z5095 u86 86),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2021,Z5737,Z2021,Z2021⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6914 u47 47),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4298,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1375,Z5325,Z1375,Z1375⟩,⟨Z2213,Z5998,Z2213,Z2213⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7127 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z697 78),Z4420,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u32 Z1618 32),Z5453,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2491,(R (R Z6346 u64 64) u128 128),Z2491,Z2491⟩,⟨Z3488,(R (R Z7292 u64 64) u128 128),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3758,(R Z7533 u31 31),(R u65 Z31 65)⟩,⟨(R u68 Z1008 68),Z4670,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1909 117),Z5654,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2737 117),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4136 u86 86),(R (R (R Z7765 u46 46) u64 64) u128 128),(R Z277 u86 86)⟩,⟨(R u121 Z1265 121),(R Z5127 u86 86),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2047,Z5802,Z2047,Z2047⟩,⟨Z2901,(R (R Z6958 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R Z545 u79 79),Z4334,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1423,Z5359,Z1423,Z1423⟩,⟨(R Z2241 u123 123),Z6074,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R Z3209 u122 122),Z7178,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨Z758,Z4498,Z758,Z758⟩,⟨(R u65 Z1703 65),(R Z5482 u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6412,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3564,Z7347,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3797,(R (R Z7617 u64 64) u128 128),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1069 117),Z4696,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1961,(R Z5681 u109 109),Z1961,Z1961⟩,⟨(R u53 Z2754 53),Z6781,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4169 u86 86),(R Z7800 u47 47),(R u4 Z347 4)⟩,⟨Z1302,(R (R Z5157 u86 86) u109 109),Z1302,Z1302⟩,⟨Z2070,(R Z5828 u109 109),Z2070,Z2070⟩,⟨(R u57 Z2927 57),(R (R Z7021 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4362,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1476,(R Z5396 u109 109),Z1476,Z1476⟩,⟨(R (R Z2318 u46 46) u47 47),(R (R Z6166 u64 64) u128 128),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3337,Z7200,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z843 65),Z4536,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1782,Z5504,Z1782,Z1782⟩,⟨Z2622,(R (R Z6491 u64 64) u128 128),Z2622,Z2622⟩,⟨Z3614,(R (R (R Z7396 u47 47) u64 64) u128 128),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3837,(R Z7678 u46 46),(R u68 Z166 68)⟩,⟨(R u87 Z1160 87),Z4731,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1977,Z5701,Z1977,Z1977⟩,⟨(R Z2805 u86 86),(R (R Z6862 u64 64) u128 128),(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u1 Z389 1),Z4267,(R Z7834 u47 47),(R u1 Z389 1)⟩,⟨(R Z1337 u122 122),(R Z5177 u86 86),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u57 Z2102 57),Z5855,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z3010 57),(R (R Z7052 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z681 78),Z4394,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1509,Z5420,Z1509,Z1509⟩,⟨(R (R Z2451 u79 79) u109 109),(R Z6278 u46 46),(R (R Z2451 u79 79) u109 109),(R (R Z2451 u79 79) u109 109)⟩,⟨Z3385,(R (R (R Z7264 u31 31) u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R Z913 u86 86),Z4614,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1822 4),Z5537,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2672,Z6564,Z2672,Z2672⟩,⟨Z3674,(R Z7444 u31 31),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3721,(R (R (R Z7485 u46 46) u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u4 Z978 4),(R Z4645 u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1865,Z5570,Z1865,Z1865⟩,⟨(R u53 Z2722 53),(R (R Z6669 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z213 65),Z3885,(R (R Z7737 u31 31) u46 46),(R u65 Z213 65)⟩,⟨(R u32 Z1202 32),(R Z5100 u86 86),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2026,Z5748,Z2026,Z2026⟩,⟨Z2869,Z6924,Z2869,Z2869⟩⟩,⟨⟨Z493,Z4307,Z493,Z493⟩,⟨Z1384,Z5333,Z1384,Z1384⟩,⟨Z2219,(R Z6018 u47 47),Z2219,Z2219⟩,⟨Z3158,(R (R Z7141 u31 31) u46 46),Z3158,Z3158⟩⟩,⟨⟨(R u78 Z701 78),(R Z4483 u109 109),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5458,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨(R Z2501 u128 128),Z6358,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3495,Z7299,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3762,(R (R Z7551 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1015 68),Z4674,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1928,Z5658,Z1928,Z1928⟩,⟨(R u117 Z2741 117),Z6725,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u87 Z310 87),(R Z4145 u86 86),(R (R (R Z7775 u31 31) u64 64) u128 128),(R u87 Z310 87)⟩,⟨(R u121 Z1274 121),(R Z5132 u86 86),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2055,Z5812,Z2055,Z2055⟩,⟨Z2908,(R Z6983 u31 31),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z555 4),Z4342,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1435 124),Z5369,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u42 Z2246 42),Z6094,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z7185 u47 47),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4507,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u42 Z1726 42),(R Z5487 u109 109),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2582,(R (R Z6446 u64 64) u128 128),Z2582,Z2582⟩,⟨Z3570,(R Z7359 u47 47),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3805,(R Z7640 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1087,Z4704,Z1087,Z1087⟩,⟨Z1965,(R Z5686 u109 109),Z1965,Z1965⟩,⟨(R u53 Z2758 53),(R (R Z6792 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4181 u86 86),(R (R Z7811 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1313,(R Z5163 u86 86),Z1313,Z1313⟩,⟨Z2076,(R Z5834 u109 109),Z2076,Z2076⟩,⟨(R u121 Z2940 121),(R Z7028 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4367,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,Z5402,Z1485,Z1485⟩,⟨Z2388,Z6182,Z2388,Z2388⟩,⟨Z3352,(R Z7234 u46 46),Z3352,Z3352⟩⟩,⟨⟨Z864,Z4546,Z864,Z864⟩,⟨Z1796,Z5523,Z1796,Z1796⟩,⟨Z2635,(R Z6518 u46 46),Z2635,Z2635⟩,⟨Z3618,(R (R Z7410 u64 64) u128 128),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3854,(R (R (R Z7686 u47 47) u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u87 Z1165 87),(R Z5077 u86 86),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R Z2001 u47 47),(R Z5717 u109 109),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2809 53),(R (R Z6878 u46 46) u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4280,(R (R (R Z7841 u47 47) u64 64) u128 128),(R u65 Z418 65)⟩,⟨Z1341,(R Z5182 u86 86),Z1341,Z1341⟩,⟨(R u42 Z2138 42),Z5862,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z3014 57),Z7075,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z685 78),Z4402,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1518,Z5425,Z1518,Z1518⟩,⟨Z2472,Z6294,Z2472,Z2472⟩,⟨Z3417,(R Z7274 u46 46),Z3417,Z3417⟩⟩,⟨⟨Z917,(R Z4622 u109 109),Z917,Z917⟩,⟨(R u4 Z1831 4),(R Z5551 u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R Z2690 u60 60),(R Z6578 u31 31),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3682,(R (R Z7457 u31 31) u46 46),Z3682,Z3682⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3729,Z7502,(R u65 Z23 65)⟩,⟨(R u4 Z986 4),Z4650,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1883 53),Z5575,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2727 53),(R Z6678 u47 47),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨Z225,Z3966,(R (R Z7747 u64 64) u128 128),Z225⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5106 u86 86),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2030,(R Z5790 u109 109),Z2030,Z2030⟩,⟨Z2882,Z6934,Z2882,Z2882⟩⟩,⟨⟨(R u15 Z512 15),Z4311,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1392 u123 123),Z5338,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2226,Z6034,Z2226,Z2226⟩,⟨(R (R Z3182 u46 46) u64 64),(R (R Z7157 u64 64) u128 128),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4489,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5463,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R Z2505 u128 128),Z6370,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3527,(R Z7304 u47 47),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3778,(R (R (R Z7563 u46 46) u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u53 Z1030 53),Z4685,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R Z1949 u46 46),(R Z5672 u109 109),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2745 117),Z6740,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4157 u86 86) u109 109),(R (R Z7787 u31 31) u46 46),(R Z329 u79 79)⟩,⟨(R u121 Z1280 121),(R Z5137 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2060,(R Z5818 u109 109),Z2060,Z2060⟩,⟨(R u57 Z2914 57),(R Z6998 u47 47),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4347,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1464,Z5383,Z1464,Z1464⟩,⟨(R Z2267 u60 60),Z6114,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3258 u123 123) u128 128),Z7191,(R (R Z3258 u123 123) u128 128),(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨(R u78 Z799 78),Z4511,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R Z1760 u106 106),Z5493,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2598,Z6462,Z2598,Z2598⟩,⟨Z3586,(R (R (R Z7369 u31 31) u64 64) u128 128),Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3826,(R (R Z7651 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1097,Z4714,Z1097,Z1097⟩,⟨Z1969,Z5691,Z1969,Z1969⟩,⟨(R u53 Z2762 53),(R (R Z6828 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4185 u86 86),(R (R Z7822 u64 64) u128 128),(R u68 Z371 68)⟩,⟨Z1317,(R (R Z5167 u86 86) u109 109),Z1317,Z1317⟩,⟨Z2080,Z5841,Z2080,Z2080⟩,⟨(R u121 Z2944 121),(R Z7034 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z615 15),Z4378,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1498,Z5407,Z1498,Z1498⟩,⟨(R (R Z2395 u106 106) u109 109),(R Z6218 u46 46),(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3359,(R Z7245 u47 47),Z3359,Z3359⟩⟩,⟨⟨Z885,Z4551,Z885,Z885⟩,⟨Z1805,Z5527,Z1805,Z1805⟩,⟨Z2658,(R Z6534 u31 31),Z2658,Z2658⟩,⟨Z3635,Z7428,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3873,(R Z7699 u31 31),(R u68 Z174 68)⟩,⟨(R u87 Z1175 87),(R Z5084 u86 86),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2007,(R Z5726 u109 109),Z2007,Z2007⟩,⟨(R u117 Z2833 117),Z6886,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z427 65),Z4287,(R (R (R Z7847 u47 47) u64 64) u128 128),(R u65 Z427 65)⟩,⟨(R Z1364 u31 31),(R Z5188 u86 86),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R u42 Z2157 42) u46 46),Z5871,(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R Z7079 u47 47),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3100 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z689 78),Z4408,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u78 Z1545 78),Z5430,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R Z6314 u31 31),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3425,(R Z7280 u47 47),Z3425,Z3425⟩⟩,⟨⟨(R Z942 u23 23),(R Z4628 u109 109),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u4 Z1837 4),Z5555,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u124 Z2694 124),(R (R (R Z6598 u31 31) u64 64) u128 128),(R u124 Z2694 124),(R u124 Z2694 124)⟩,⟨Z3690,(R Z7465 u47 47),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3738,Z7514,(R u65 Z27 65)⟩,⟨(R u68 Z999 68),Z4660,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1891 53),Z5580,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2732 53),(R (R (R Z6697 u46 46) u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z253 u14 14),(R Z4132 u86 86),(R Z7759 u46 46),(R Z253 u14 14)⟩,⟨(R u57 Z1244 57),(R Z5110 u86 86),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2038,Z5796,Z2038,Z2038⟩,⟨Z2892,(R Z6942 u46 46),Z2892,Z2892⟩⟩,⟨⟨(R Z540 u79 79),Z4322,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1399 32),(R Z5355 u109 109),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2236 u123 123),Z6050,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R (R Z3205 u122 122) u128 128),(R (R (R Z7169 u46 46) u64 64) u128 128),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R (R (R u15 Z728 15) u31 31) u47 47),Z4493,(R (R (R u15 Z728 15) u31 31) u47 47),(R (R (R u15 Z728 15) u31 31) u47 47)⟩,⟨(R u65 Z1692 65),Z5476,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6394,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3533,(R Z7339 u46 46),Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z88,Z3786,(R (R Z7587 u64 64) u128 128),Z88⟩,⟨(R u117 (R u87 Z1062 87) 117),Z4690,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z1954,Z5676,Z1954,Z1954⟩,⟨(R u117 Z2750 117),(R (R Z6763 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4161 u86 86),(R (R (R (R Z7793 u31 31) u46 46) u64 64) u128 128),(R u4 Z340 4)⟩,⟨Z1291,(R Z5142 u86 86),Z1291,Z1291⟩,⟨Z2065,(R Z5823 u109 109),Z2065,Z2065⟩,⟨(R u57 Z2920 57),(R (R (R Z7008 u31 31) u64 64) u128 128),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4354,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1472,(R Z5391 u109 109),Z1472,Z1472⟩,⟨(R u124 Z2285 124),Z6140,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3317,Z7196,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z817 1),(R Z4524 u109 109),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u106 106),Z5498,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2608 u122 122),(R Z6482 u47 47),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3594,(R Z7384 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3830,(R (R (R Z7659 u31 31) u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1102,Z4719,Z1102,Z1102⟩,⟨Z1973,Z5696,Z1973,Z1973⟩,⟨(R u117 Z2782 117),(R (R Z6847 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z378 68),Z4254,(R (R Z7827 u46 46) u47 47),(R u68 Z378 68)⟩,⟨Z1325,(R Z5172 u86 86),Z1325,Z1325⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5846,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2953 57),Z7038,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4389 u109 109),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1502 32),Z5413,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2444,Z6234,Z2444,Z2444⟩,⟨Z3376,(R Z7254 u47 47),Z3376,Z3376⟩⟩,⟨⟨Z892,Z4600,Z892,Z892⟩,⟨Z1815,Z5533,Z1815,Z1815⟩,⟨(R Z2663 u123 123),Z6546,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3649,(R Z7435 u31 31),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3877,(R Z7708 u46 46),(R u1 Z181 1)⟩,⟨(R u87 Z1179 87),(R Z5090 u86 86),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2012,Z5732,Z2012,Z2012⟩,⟨(R u117 Z2843 117),Z6905,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z436,Z4293,Z436,Z436⟩,⟨Z1369,(R Z5319 u109 109),Z1369,Z1369⟩,⟨Z2189,Z5974,Z2189,Z2189⟩,⟨Z3105,Z7087,Z3105,Z3105⟩⟩,⟨⟨(R u78 Z693 78),Z4416,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u87 Z1594 87),Z5447,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2484,Z6330,Z2484,Z2484⟩,⟨Z3463,(R (R Z7287 u46 46) u47 47),Z3463,Z3463⟩⟩,⟨⟨(R u87 Z954 87),(R Z4633 u109 109),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u68 Z1853 68),(R Z5560 u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u124 Z2701 124),Z6634,(R u124 Z2701 124),(R u124 Z2701 124)⟩,⟨Z3707,(R (R Z7473 u64 64) u128 128),Z3707,Z3707⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3716,(R Z7480 u47 47),(R u1 Z13 1)⟩,⟨Z970,(R Z4642 u109 109),Z970,Z970⟩,⟨(R u68 Z1862 68),Z5566,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u124 Z2710 124),Z6654,(R u124 Z2710 124),(R u124 Z2710 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3882,(R (R Z7726 u64 64) u128 128),(R u65 Z207 65)⟩,⟨(R u32 Z1196 32),(R Z5096 u86 86),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2023,Z5741,Z2023,Z2023⟩,⟨(R u117 (R u87 Z2848 87) 117),(R (R Z6916 u64 64) u128 128),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R u78 Z472 78),Z4300,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1378,Z5328,Z1378,Z1378⟩,⟨(R Z2215 u47 47),Z6000,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7132,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z698 78),Z4472,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1620 32),Z5455,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2493,(R (R Z6348 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3489,Z7293,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3759,(R (R Z7535 u31 31) u46 46),(R u65 Z32 65)⟩,⟨(R u68 Z1010 68),Z4671,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1913 117),(R Z5655 u109 109),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2738 117),(R (R Z6710 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z281,(R Z4141 u86 86),(R (R (R Z7767 u47 47) u64 64) u128 128),Z281⟩,⟨(R u121 Z1268 121),(R Z5129 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2050,Z5805,Z2050,Z2050⟩,⟨Z2904,(R (R Z6970 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z548 4),Z4336,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1424 124),Z5361,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2242,Z6078,Z2242,Z2242⟩,⟨Z3211,(R Z7179 u31 31),Z3211,Z3211⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z4500,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1706,(R Z5483 u109 109),Z1706,Z1706⟩,⟨Z2560,Z6422,Z2560,Z2560⟩,⟨Z3566,(R Z7350 u47 47),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3799,(R (R Z7622 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1078,Z4701,Z1078,Z1078⟩,⟨Z1962,(R Z5682 u109 109),Z1962,Z1962⟩,⟨(R u53 Z2755 53),(R Z6784 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4170 u86 86),(R (R Z7802 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1305,(R Z5158 u86 86),Z1305,Z1305⟩,⟨Z2071,(R Z5830 u109 109),Z2071,Z2071⟩,⟨(R u57 Z2928 57),(R Z7024 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z587 68),Z4364,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1478,Z5397,Z1478,Z1478⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z6168 u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3339,(R (R Z7201 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z845 65),Z4538,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1787,Z5505,Z1787,Z1787⟩,⟨Z2623,(R (R Z6492 u64 64) u128 128),Z2623,Z2623⟩,⟨Z3615,(R (R Z7397 u64 64) u128 128),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3839,(R (R Z7681 u64 64) u128 128),(R u68 Z167 68)⟩,⟨(R u87 Z1161 87),Z4732,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1984,Z5703,Z1984,Z1984⟩,⟨Z2806,(R (R Z6868 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u1 Z392 1),Z4268,(R (R Z7836 u64 64) u128 128),(R u1 Z392 1)⟩,⟨(R Z1338 u122 122),(R Z5178 u86 86),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u121 Z2123 121),Z5856,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3011 57),Z7053,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z682 78),Z4396,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u32 Z1511 32),Z5422,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R Z2452 u79 79),(R Z6284 u47 47),(R Z2452 u79 79),(R Z2452 u79 79)⟩,⟨Z3412,(R Z7268 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z914,Z4616,Z914,Z914⟩,⟨(R u4 Z1825 4),Z5538,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2673,(R (R Z6565 u64 64) u128 128),Z2673,Z2673⟩,⟨Z3675,(R Z7450 u47 47),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3722,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u4 Z980 4),(R Z4646 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,Z5571,Z1871,Z1871⟩,⟨(R u53 Z2724 53),(R (R Z6670 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z214 65),Z3886,(R (R (R Z7740 u31 31) u64 64) u128 128),(R u65 Z214 65)⟩,⟨(R Z1205 u23 23),(R Z5101 u86 86),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2027,Z5749,Z2027,Z2027⟩,⟨Z2878,(R Z6928 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u15 Z499 15),Z4308,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨(R Z1389 u123 123),Z5334,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2220,Z6022,Z2220,Z2220⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R (R Z7144 u31 31) u64 64) u128 128),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4484 u109 109),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z5459,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2502,Z6362,Z2502,Z2502⟩,⟨Z3498,Z7301,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3763,(R (R Z7556 u64 64) u128 128),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1016 68),Z4676,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1937,Z5659,Z1937,Z1937⟩,⟨(R u117 Z2742 117),(R (R Z6730 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z311,(R Z4146 u86 86),(R (R (R Z7781 u31 31) u64 64) u128 128),Z311⟩,⟨(R u121 Z1276 121),(R Z5133 u86 86),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2056,Z5813,Z2056,Z2056⟩,⟨(R Z2909 u128 128),Z6986,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4344,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u124 Z1436 124),Z5371,(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2249,(R (R Z6098 u64 64) u128 128),Z2249,Z2249⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R Z7187 u64 64) u128 128),(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R u32 Z777 32),Z4508,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u42 Z1729 42),Z5488,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2583,(R (R Z6448 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3574,(R (R Z7361 u64 64) u128 128),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3806,(R (R Z7642 u64 64) u128 128),(R u4 Z152 4)⟩,⟨Z1088,Z4706,Z1088,Z1088⟩,⟨Z1966,Z5687,Z1966,Z1966⟩,⟨(R u53 Z2759 53),(R (R Z6805 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4182 u86 86),(R (R Z7812 u46 46) u47 47),(R u68 Z365 68)⟩,⟨Z1314,(R Z5164 u86 86),Z1314,Z1314⟩,⟨Z2077,(R Z5837 u109 109),Z2077,Z2077⟩,⟨(R u121 Z2941 121),(R (R Z7030 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z599,Z4368,Z599,Z599⟩,⟨Z1487,Z5403,Z1487,Z1487⟩,⟨(R u78 Z2389 78),Z6194,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3353,(R (R Z7237 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨Z869,Z4548,Z869,Z869⟩,⟨Z1797,(R Z5524 u109 109),Z1797,Z1797⟩,⟨Z2636,(R Z6521 u47 47),Z2636,Z2636⟩,⟨Z3619,Z7412,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3861,(R (R Z7687 u64 64) u128 128),(R u68 Z171 68)⟩,⟨(R u87 Z1166 87),(R Z5079 u86 86),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨(R Z2003 u47 47),Z5720,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2817 53),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4282 u109 109),(R (R Z7842 u64 64) u128 128),(R u65 Z421 65)⟩,⟨Z1349,(R Z5183 u86 86),Z1349,Z1349⟩,⟨(R u42 Z2145 42),Z5864,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z3015 57),Z7076,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4404,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u78 Z1532 78),Z5426,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6298,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3418,(R Z7275 u47 47),Z3418,Z3418⟩⟩,⟨⟨Z932,(R Z4624 u109 109),Z932,Z932⟩,⟨(R u4 Z1833 4),Z5552,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2691 u60 60),(R (R Z6590 u31 31) u47 47),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3683,(R (R Z7458 u31 31) u47 47),Z3683,Z3683⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R Z7508 u46 46),(R u65 Z24 65)⟩,⟨(R u4 Z987 4),Z4652,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1885 53),Z5576,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2728 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z228,(R Z4126 u86 86),(R (R Z7753 u64 64) u128 128),Z228⟩,⟨Z1235,(R (R Z5107 u86 86) u109 109),Z1235,Z1235⟩,⟨Z2032,(R Z5792 u109 109),Z2032,Z2032⟩,⟨(R Z2883 u64 64),(R Z6937 u31 31),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z517,Z4312,Z517,Z517⟩,⟨(R Z1393 u123 123),Z5339,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2228,Z6038,Z2228,Z2228⟩,⟨(R Z3183 u46 46),(R Z7160 u47 47),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u15 Z707 15),Z4490,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1659,(R Z5473 u109 109),Z1659,Z1659⟩,⟨(R Z2506 u128 128),Z6372,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3528,Z7305,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3780,(R (R (R Z7565 u47 47) u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u53 Z1032 53),Z4686,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1950 u46 46),Z5673,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2747 117),(R (R Z6747 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,(R (R Z4158 u86 86) u109 109),(R (R Z7788 u31 31) u47 47),Z334⟩,⟨Z1282,(R Z5139 u86 86),Z1282,Z1282⟩,⟨Z2061,(R Z5819 u109 109),Z2061,Z2061⟩,⟨(R u57 Z2916 57),(R (R Z7000 u64 64) u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4350,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1469 u31 31),Z5386,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u124 Z2274 124),Z6122,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R (R Z3259 u123 123) u128 128),Z7192,(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4512,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1761,Z5494,Z1761,Z1761⟩,⟨Z2599,Z6470,Z2599,Z2599⟩,⟨Z3589,(R Z7373 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3827,(R Z7654 u31 31),(R u68 Z159 68)⟩,⟨Z1098,Z4716,Z1098,Z1098⟩,⟨Z1970,Z5692,Z1970,Z1970⟩,⟨(R u53 Z2763 53),(R Z6835 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4186 u86 86),(R Z7823 u46 46),(R u68 Z372 68)⟩,⟨Z1319,(R (R Z5168 u86 86) u109 109),Z1319,Z1319⟩,⟨Z2081,Z5842,Z2081,Z2081⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R Z7035 u47 47) u64 64) u128 128),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z618,Z4380,Z618,Z618⟩,⟨Z1499,Z5408,Z1499,Z1499⟩,⟨Z2432,(R Z6222 u47 47),Z2432,Z2432⟩,⟨Z3372,(R (R Z7247 u64 64) u128 128),Z3372,Z3372⟩⟩,⟨⟨Z888,Z4552,Z888,Z888⟩,⟨Z1808,Z5528,Z1808,Z1808⟩,⟨(R Z2660 u123 123),Z6538,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3642,(R Z7430 u46 46),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z175,Z3874,(R (R Z7702 u31 31) u47 47),Z175⟩,⟨(R u87 Z1176 87),(R Z5086 u86 86),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2008,(R Z5728 u109 109),Z2008,Z2008⟩,⟨(R u117 Z2834 117),(R Z6898 u47 47),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z428 65),Z4288,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R u65 Z428 65)⟩,⟨(R Z1366 u31 31),(R Z5189 u86 86),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R u42 Z2159 42) u46 46),Z5954,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R Z7081 u64 64) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3101 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z690 78),Z4413,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5443,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6318,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3427,(R (R Z7282 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u87 Z948 87),(R Z4629 u109 109),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u4 Z1838 4),Z5557,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u124 Z2697 124),(R (R (R Z6600 u31 31) u64 64) u128 128),(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3691,(R (R Z7467 u64 64) u128 128),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3739,(R (R Z7521 u64 64) u128 128),(R u65 Z28 65)⟩,⟨(R u68 Z1002 68),Z4666,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1900 117),Z5582,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2734 53),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u53 Z2734 53),(R u53 Z2734 53)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4133 u86 86),(R Z7760 u47 47),(R Z254 u14 14)⟩,⟨(R u57 Z1248 57),(R Z5111 u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2039,Z5798,Z2039,Z2039⟩,⟨Z2895,(R Z6943 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R Z541 u79 79),Z4324,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1400 32),Z5356,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2238 u123 123),Z6054,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R (R Z3206 u122 122) u128 128),(R (R (R Z7171 u47 47) u64 64) u128 128),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R (R (R u15 Z729 15) u31 31) u47 47),Z4494,(R (R (R u15 Z729 15) u31 31) u47 47),(R (R (R u15 Z729 15) u31 31) u47 47)⟩,⟨(R u65 Z1694 65),Z5477,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6398 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3534,(R Z7340 u47 47),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3787,(R (R Z7596 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z4692,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1955,Z5678,Z1955,Z1955⟩,⟨(R u117 Z2751 117),Z6764,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4162 u86 86),(R (R (R (R Z7795 u31 31) u47 47) u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1296,(R Z5144 u86 86),Z1296,Z1296⟩,⟨Z2066,(R Z5824 u109 109),Z2066,Z2066⟩,⟨(R u57 Z2921 57),(R Z7012 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4355,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1473 u31 31),(R Z5392 u109 109),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u124 Z2287 124),Z6146,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3319,Z7197,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z825 1),Z4528,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1765,Z5499,Z1765,Z1765⟩,⟨(R Z2610 u122 122),Z6486,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3595,(R (R Z7387 u64 64) u128 128),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3832,(R (R Z7666 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u87 Z1156 87),Z4720,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1974,Z5697,Z1974,Z1974⟩,⟨(R u117 Z2784 117),(R Z6850 u31 31),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z379 68),Z4256,(R (R (R Z7829 u46 46) u64 64) u128 128),(R u68 Z379 68)⟩,⟨Z1326,(R Z5173 u86 86),Z1326,Z1326⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5848,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 (R u42 Z2954 42) 57),Z7042,(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4390 u109 109),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨(R u32 Z1504 32),Z5414,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2448 u109 109),Z6254,(R Z2448 u109 109),(R Z2448 u109 109)⟩,⟨Z3378,(R (R Z7256 u64 64) u128 128),Z3378,Z3378⟩⟩,⟨⟨Z899,Z4604,Z899,Z899⟩,⟨Z1816,(R Z5534 u109 109),Z1816,Z1816⟩,⟨(R Z2665 u123 123),Z6550,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3651,(R Z7440 u46 46),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3878,(R (R Z7711 u64 64) u128 128),(R u1 Z182 1)⟩,⟨(R u87 Z1180 87),(R Z5091 u86 86),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2013,Z5733,Z2013,Z2013⟩,⟨(R u117 Z2844 117),(R Z6908 u31 31),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z440,Z4294,Z440,Z440⟩,⟨Z1370,Z5320,Z1370,Z1370⟩,⟨Z2198,Z5982,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7091 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z694 78),Z4417,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u87 Z1597 87),Z5448,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2485,(R Z6334 u46 46),Z2485,Z2485⟩,⟨Z3465,(R Z7288 u46 46),Z3465,Z3465⟩⟩,⟨⟨(R u87 Z956 87),(R Z4634 u109 109),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u68 Z1854 68),(R Z5561 u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u124 Z2703 124),(R Z6638 u46 46),(R u124 Z2703 124),(R u124 Z2703 124)⟩,⟨Z3710,(R Z7475 u46 46),Z3710,Z3710⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3718,(R (R Z7482 u64 64) u128 128),(R u1 Z14 1)⟩,⟨(R u4 Z973 4),(R Z4643 u109 109),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1863 68),Z5567,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2715,(R Z6658 u46 46),Z2715,Z2715⟩⟩,⟨⟨(R u65 Z208 65),Z3883,(R (R (R Z7729 u46 46) u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u32 Z1197 32),(R Z5097 u86 86),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2024,Z5742,Z2024,Z2024⟩,⟨Z2859,Z6920,Z2859,Z2859⟩⟩,⟨⟨(R u78 Z478 78),Z4305,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1379,Z5329,Z1379,Z1379⟩,⟨Z2216,Z6010,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7133 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z699 78),Z4480,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1623 32),(R Z5456 u109 109),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2495,Z6350,Z2495,Z2495⟩,⟨Z3491,Z7295,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3760,(R (R (R Z7538 u31 31) u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1012 68),Z4672,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1919 u109 109),Z5656,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2739 117),(R (R Z6712 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u15 Z290 15),(R Z4142 u86 86),(R (R Z7768 u64 64) u128 128),(R u15 Z290 15)⟩,⟨(R u121 Z1270 121),(R (R Z5130 u86 86) u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2052,Z5806,Z2052,Z2052⟩,⟨(R Z2906 u128 128),(R Z6978 u46 46),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4338 u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1429 124),Z5362,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u42 Z2243 42),(R Z6086 u46 46),(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7180,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u15 Z765 15),Z4505,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1712,(R Z5484 u109 109),Z1712,Z1712⟩,⟨Z2576,(R Z6434 u46 46),Z2576,Z2576⟩,⟨Z3568,(R (R Z7352 u64 64) u128 128),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3801,(R (R (R Z7629 u46 46) u64 64) u128 128),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1082,Z4702,Z1082,Z1082⟩,⟨Z1963,(R Z5683 u109 109),Z1963,Z1963⟩,⟨(R u53 Z2756 53),Z6787,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4174 u86 86),(R Z7805 u47 47),(R u4 Z352 4)⟩,⟨Z1310,(R Z5159 u86 86),Z1310,Z1310⟩,⟨Z2072,(R Z5831 u109 109),Z2072,Z2072⟩,⟨(R u57 Z2929 57),(R (R Z7026 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4365,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1479,Z5399,Z1479,Z1479⟩,⟨(R Z2320 u46 46),Z6170,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3341,(R (R Z7214 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z851 65),Z4540,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1789,Z5508,Z1789,Z1789⟩,⟨Z2633,Z6494,Z2633,Z2633⟩,⟨Z3616,(R Z7402 u31 31),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3840,(R (R Z7682 u46 46) u47 47),(R u68 Z168 68)⟩,⟨(R u87 Z1163 87),(R Z5074 u86 86),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1987,Z5704,Z1987,Z1987⟩,⟨(R u53 Z2807 53),(R (R Z6873 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4270,(R (R Z7837 u46 46) u47 47),(R u1 Z398 1)⟩,⟨(R Z1339 u122 122),(R Z5179 u86 86),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2125 121),Z5858,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3012 57),(R (R Z7067 u64 64) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z683 78),Z4398,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u32 Z1513 32),(R Z5423 u109 109),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R (R Z2453 u79 79) u109 109),(R (R Z6290 u64 64) u128 128),(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩,⟨Z3413,(R Z7269 u47 47),Z3413,Z3413⟩⟩,⟨⟨(R Z915 u86 86),Z4618,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1827 4),Z5540,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2679,(R (R Z6566 u64 64) u128 128),Z2679,Z2679⟩,⟨Z3677,(R (R Z7452 u64 64) u128 128),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3726,(R (R Z7488 u64 64) u128 128),(R u65 Z21 65)⟩,⟨(R u4 Z982 4),(R Z4647 u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),Z5572,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2725 53),(R (R Z6672 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z218 65),Z3910,(R Z7744 u46 46),(R u65 Z218 65)⟩,⟨(R u87 Z1215 87),(R Z5103 u86 86),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2028,Z5752,Z2028,Z2028⟩,⟨(R Z2880 u64 64),(R (R Z6931 u64 64) u128 128),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u15 Z500 15),Z4309,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨(R Z1390 u123 123),Z5335,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2222,(R (R Z6026 u64 64) u128 128),Z2222,Z2222⟩,⟨(R Z3180 u64 64),(R Z7148 u46 46),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z703 78),Z4487,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5460,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨(R Z2503 u128 128),Z6364,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3501,Z7302,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3775,(R Z7557 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1018,Z4678,Z1018,Z1018⟩,⟨(R Z1945 u46 46),Z5661,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2743 117),Z6733,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u87 Z317 87),(R Z4148 u86 86),(R (R Z7783 u31 31) u46 46),(R u87 Z317 87)⟩,⟨(R u121 Z1277 121),(R Z5134 u86 86),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2058,Z5816,Z2058,Z2058⟩,⟨(R Z2910 u128 128),(R Z6989 u47 47),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4345,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1441 u96 96),Z5372,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u42 Z2253 42),(R (R Z6100 u64 64) u128 128),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R Z3237 u31 31) u47 47),Z7188,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨(R u32 Z778 32),Z4509,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1735,Z5490,Z1735,Z1735⟩,⟨Z2584,Z6454,Z2584,Z2584⟩,⟨Z3575,(R (R Z7366 u31 31) u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3808,(R Z7649 u47 47),(R u4 Z153 4)⟩,⟨Z1090,Z4708,Z1090,Z1090⟩,⟨Z1967,Z5688,Z1967,Z1967⟩,⟨(R u53 Z2760 53),Z6823,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4183 u86 86),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1315,(R (R Z5165 u86 86) u109 109),Z1315,Z1315⟩,⟨Z2078,Z5838,Z2078,Z2078⟩,⟨(R u121 Z2942 121),(R (R Z7031 u46 46) u47 47),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z612 15),Z4374,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1495,Z5404,Z1495,Z1495⟩,⟨(R u78 Z2390 78),Z6206,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3355,(R Z7239 u31 31),Z3355,Z3355⟩⟩,⟨⟨Z879,Z4549,Z879,Z879⟩,⟨Z1799,Z5525,Z1799,Z1799⟩,⟨Z2639,(R (R Z6530 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3620,(R Z7419 u46 46),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3866,(R Z7694 u47 47),(R u68 Z172 68)⟩,⟨(R u87 Z1169 87),(R (R Z5080 u86 86) u109 109),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2004,Z5723,Z2004,Z2004⟩,⟨(R u53 Z2818 53),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4285,(R (R Z7843 u46 46) u47 47),(R u65 Z422 65)⟩,⟨Z1355,(R Z5185 u86 86),Z1355,Z1355⟩,⟨(R u42 Z2151 42),Z5865,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u124 Z3098 124),Z7077,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u78 Z687 78),Z4405,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1533,Z5427,Z1533,Z1533⟩,⟨(R (R Z2476 u46 46) u47 47),Z6302,(R (R Z2476 u46 46) u47 47),(R (R Z2476 u46 46) u47 47)⟩,⟨Z3422,(R (R Z7277 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R Z938 u23 23),(R Z4625 u109 109),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u4 Z1834 4),Z5553,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2692 u60 60),(R (R Z6592 u31 31) u47 47),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3684,(R (R (R Z7460 u31 31) u64 64) u128 128),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R (R Z7511 u64 64) u128 128),(R u65 Z25 65)⟩,⟨(R u4 Z989 4),Z4653,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1887 53),Z5577,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2729 53),(R (R Z6688 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4128 u86 86),(R Z7756 u47 47),(R Z249 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5108 u86 86),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2033,(R Z5794 u109 109),Z2033,Z2033⟩,⟨(R Z2885 u64 64),Z6938,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z529,Z4314,Z529,Z529⟩,⟨Z1394,Z5352,Z1394,Z1394⟩,⟨Z2230,Z6042,Z2230,Z2230⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7162 u64 64) u128 128),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4491,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u1 Z1663 1),Z5474,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6378,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3530,(R (R Z7306 u64 64) u128 128),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3782,(R Z7574 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u53 Z1033 53),Z4687,(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1951,Z5674,Z1951,Z1951⟩,⟨(R u117 Z2748 117),Z6749,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4159 u86 86) u109 109),(R (R (R Z7790 u31 31) u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1288,(R (R Z5140 u86 86) u109 109),Z1288,Z1288⟩,⟨Z2062,(R Z5821 u109 109),Z2062,Z2062⟩,⟨(R u57 Z2917 57),(R (R Z7005 u31 31) u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4352,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1470 u31 31),Z5388,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u124 Z2276 124),Z6126,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R (R Z3260 u123 123) u128 128),(R Z7193 u31 31),(R (R Z3260 u123 123) u128 128),(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨Z811,Z4520,Z811,Z811⟩,⟨(R Z1762 u106 106),Z5495,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2602,Z6474,Z2602,Z2602⟩,⟨Z3591,(R (R Z7376 u64 64) u128 128),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3828,(R (R Z7656 u31 31) u46 46),(R u68 Z160 68)⟩,⟨Z1100,Z4717,Z1100,Z1100⟩,⟨Z1971,Z5693,Z1971,Z1971⟩,⟨(R u117 Z2780 117),(R (R Z6838 u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4187 u86 86),(R Z7824 u47 47),(R u68 Z373 68)⟩,⟨Z1320,(R (R Z5170 u86 86) u109 109),Z1320,Z1320⟩,⟨Z2082,Z5843,Z2082,Z2082⟩,⟨(R u57 Z2951 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z619,Z4386,Z619,Z619⟩,⟨Z1500,Z5410,Z1500,Z1500⟩,⟨Z2433,(R (R Z6230 u64 64) u128 128),Z2433,Z2433⟩,⟨Z3373,(R Z7248 u31 31),Z3373,Z3373⟩⟩,⟨⟨Z889,(R Z4590 u109 109),Z889,Z889⟩,⟨Z1813,Z5530,Z1813,Z1813⟩,⟨(R Z2661 u123 123),Z6542,(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3644,(R Z7431 u47 47),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3875,(R Z7703 u31 31),(R u1 Z176 1)⟩,⟨(R u87 Z1177 87),(R Z5087 u86 86),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2010,(R Z5730 u109 109),Z2010,Z2010⟩,⟨(R u117 Z2835 117),(R (R Z6900 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u65 Z430 65),Z4290,(R (R (R Z7851 u46 46) u64 64) u128 128),(R u65 Z430 65)⟩,⟨(R Z1367 u31 31),(R Z5192 u86 86),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u42 Z2160 42),Z5958,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),Z7084,(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u78 Z691 78),Z4414,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u87 Z1590 87),Z5445,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2481,Z6322,Z2481,Z2481⟩,⟨Z3430,(R Z7284 u47 47),Z3430,Z3430⟩⟩,⟨⟨(R u87 Z950 87),(R Z4630 u109 109),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u68 Z1848 68),Z5558,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2699,(R (R Z6626 u64 64) u128 128),Z2699,Z2699⟩,⟨Z3692,(R Z7470 u46 46),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3741,(R Z7522 u31 31),(R u65 Z29 65)⟩,⟨(R u68 Z1004 68),Z4668,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1903 117),Z5583,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2735 53),(R (R (R Z6700 u46 46) u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4134 u86 86),(R (R Z7762 u64 64) u128 128),(R u78 Z263 78)⟩,⟨(R u57 Z1253 57),(R Z5113 u86 86),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2044,Z5800,Z2044,Z2044⟩,⟨Z2897,Z6944,Z2897,Z2897⟩⟩,⟨⟨Z543,Z4326,Z543,Z543⟩,⟨(R u32 Z1406 32),Z5357,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R Z2239 u123 123),Z6058,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R (R Z3207 u122 122) u128 128),(R (R Z7172 u64 64) u128 128),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R (R (R u15 Z730 15) u31 31) u47 47),Z4496,(R (R (R u15 Z730 15) u31 31) u47 47),(R (R (R u15 Z730 15) u31 31) u47 47)⟩,⟨(R u65 Z1698 65),Z5479,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6400 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3550,(R (R Z7342 u64 64) u128 128),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3789,(R (R (R Z7604 u31 31) u64 64) u128 128),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),Z4693,(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1957,Z5679,Z1957,Z1957⟩,⟨(R u117 Z2752 117),(R Z6775 u46 46),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4165 u86 86),(R (R (R Z7796 u31 31) u64 64) u128 128),(R u4 Z345 4)⟩,⟨Z1299,(R Z5146 u86 86),Z1299,Z1299⟩,⟨Z2067,(R Z5826 u109 109),Z2067,Z2067⟩,⟨(R u57 Z2922 57),(R Z7013 u47 47),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z581 68),Z4356,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1474,(R Z5393 u109 109),Z1474,Z1474⟩,⟨(R Z2290 u106 106),Z6150,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3321,(R Z7198 u46 46),Z3321,Z3321⟩⟩,⟨⟨Z833,Z4530,Z833,Z833⟩,⟨Z1777,Z5501,Z1777,Z1777⟩,⟨(R Z2611 u122 122),(R (R Z6489 u64 64) u128 128),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3596,(R (R Z7392 u46 46) u47 47),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3833,(R (R Z7672 u64 64) u128 128),(R u68 Z164 68)⟩,⟨(R u87 Z1157 87),Z4729,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1975,Z5698,Z1975,Z1975⟩,⟨(R u117 Z2785 117),(R (R Z6852 u31 31) u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z384,Z4258,(R (R (R Z7831 u47 47) u64 64) u128 128),Z384⟩,⟨Z1328,(R Z5174 u86 86),Z1328,Z1328⟩,⟨(R u57 Z2095 57),Z5849,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2955 57),Z7048,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4392 u109 109),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1505,Z5417,Z1505,Z1505⟩,⟨(R (R Z2449 u79 79) u109 109),Z6270,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3382,(R (R Z7261 u31 31) u46 46),Z3382,Z3382⟩⟩,⟨⟨Z905,Z4608,Z905,Z905⟩,⟨Z1817,Z5535,Z1817,Z1817⟩,⟨Z2666,(R Z6554 u46 46),Z2666,Z2666⟩,⟨Z3671,(R Z7441 u47 47),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z187 1),Z3879,(R (R Z7717 u64 64) u128 128),(R u1 Z187 1)⟩,⟨(R u87 Z1181 87),(R Z5093 u86 86),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2014,Z5734,Z2014,Z2014⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6909,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨(R u42 Z450 42),Z4296,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1372,Z5321,Z1372,Z1372⟩,⟨(R Z2210 u47 47),Z5990,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7094 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4418,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5450,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2487,(R Z6338 u47 47),Z2487,Z2487⟩,⟨Z3467,(R (R (R Z7289 u46 46) u64 64) u128 128),Z3467,Z3467⟩⟩,⟨⟨Z958,(R Z4635 u109 109),Z958,Z958⟩,⟨(R u68 Z1857 68),(R Z5562 u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u124 Z2706 124),(R Z6642 u47 47),(R u124 Z2706 124),(R u124 Z2706 124)⟩,⟨Z3712,(R Z7476 u47 47),Z3712,Z3712⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3719,(R (R Z7483 u46 46) u47 47),(R u1 Z15 1)⟩,⟨(R u4 Z976 4),(R Z4644 u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1864 68),Z5568,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2721 53),(R Z6662 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3884,(R (R (R Z7731 u47 47) u64 64) u128 128),(R u65 Z212 65)⟩,⟨(R u32 Z1200 32),(R Z5098 u86 86),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2025,Z5745,Z2025,Z2025⟩,⟨Z2865,(R Z6923 u31 31),Z2865,Z2865⟩⟩,⟨⟨(R Z490 u106 106),Z4306,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1381,(R Z5332 u109 109),Z1381,Z1381⟩,⟨Z2217,(R Z6014 u46 46),Z2217,Z2217⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7136 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4481 u109 109),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u32 (R Z1627 u31 31) 32),Z5457,(R u32 (R Z1627 u31 31) 32),(R u32 (R Z1627 u31 31) 32)⟩,⟨Z2498,Z6354,Z2498,Z2498⟩,⟨Z3493,(R Z7298 u31 31),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3761,(R (R Z7545 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R u68 Z1013 68),Z4673,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1924,Z5657,Z1924,Z1924⟩,⟨(R u117 Z2740 117),Z6716,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z304 u23 23),(R Z4144 u86 86),(R (R Z7772 u31 31) u46 46),(R Z304 u23 23)⟩,⟨(R u121 Z1271 121),(R Z5131 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2053,Z5809,Z2053,Z2053⟩,⟨(R Z2907 u128 128),(R (R Z6981 u64 64) u128 128),(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4340 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1430 124),(R Z5365 u109 109),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u42 Z2244 42),(R Z6090 u47 47),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R (R Z3233 u31 31) u64 64),(R Z7184 u46 46),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4506,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u42 Z1720 42),(R Z5486 u109 109),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2581,Z6442,Z2581,Z2581⟩,⟨Z3569,(R Z7353 u31 31),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3803,(R (R (R Z7631 u47 47) u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1084,Z4703,Z1084,Z1084⟩,⟨Z1964,(R Z5685 u109 109),Z1964,Z1964⟩,⟨(R u53 Z2757 53),(R Z6789 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4176 u86 86),(R (R Z7807 u64 64) u128 128),(R u4 Z353 4)⟩,⟨Z1311,(R Z5161 u86 86),Z1311,Z1311⟩,⟨Z2073,(R Z5833 u109 109),Z2073,Z2073⟩,⟨(R u121 Z2939 121),(R Z7027 u46 46),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4366,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1481,Z5401,Z1481,Z1481⟩,⟨(R Z2321 u47 47),Z6174,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3351,Z7220,Z3351,Z3351⟩⟩,⟨⟨Z859,Z4545,Z859,Z859⟩,⟨Z1794,Z5521,Z1794,Z1794⟩,⟨Z2634,(R Z6498 u31 31),Z2634,Z2634⟩,⟨Z3617,Z7403,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3841,(R (R (R Z7684 u46 46) u64 64) u128 128),(R u68 Z169 68)⟩,⟨(R u87 Z1164 87),(R Z5076 u86 86),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R Z1998 u47 47),Z5707,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2808 53),(R (R Z6877 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4272,(R (R (R Z7839 u46 46) u64 64) u128 128),(R u65 Z415 65)⟩,⟨(R Z1340 u122 122),(R Z5181 u86 86),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R (R Z2131 u106 106) u109 109),Z5859,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨(R u57 Z3013 57),Z7071,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z684 78),Z4400,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u32 Z1515 32),Z5424,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2454,(R (R Z6292 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3415,(R (R Z7271 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R Z916 u86 86),Z4620,(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1828 4),Z5541,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2689,(R (R Z6568 u64 64) u128 128),Z2689,Z2689⟩,⟨Z3679,(R Z7455 u31 31),Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3727,Z7499,(R u65 Z22 65)⟩,⟨(R u4 Z984 4),(R Z4648 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u53 Z1879 53),Z5573,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2726 53),(R Z6674 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z219 65),Z3914,(R Z7745 u47 47),(R u65 Z219 65)⟩,⟨(R u87 Z1218 87),(R Z5104 u86 86),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2029,(R Z5789 u109 109),Z2029,Z2029⟩,⟨(R Z2881 u64 64),Z6932,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z506 15),Z4310,(R u15 Z506 15),(R u15 Z506 15)⟩,⟨(R Z1391 u123 123),Z5336,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2224,(R (R Z6028 u64 64) u128 128),Z2224,Z2224⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7155 u47 47),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z704 78),Z4488,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5462,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨(R Z2504 u128 128),(R Z6366 u31 31),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3505,(R Z7303 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3776,(R (R Z7560 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z4680,Z1023,Z1023⟩,⟨(R Z1946 u46 46),Z5662,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2744 117),Z6734,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u87 Z323 87),(R Z4154 u86 86),(R (R (R Z7786 u31 31) u64 64) u128 128),(R u87 Z323 87)⟩,⟨(R u121 Z1279 121),(R Z5136 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2059,(R Z5817 u109 109),Z2059,Z2059⟩,⟨(R Z2911 u128 128),(R (R Z6991 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4346,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,(R Z5382 u109 109),Z1447,Z1447⟩,⟨(R u42 Z2255 42),Z6110,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3257,Z7190,Z3257,Z3257⟩⟩,⟨⟨(R u78 Z797 78),Z4510,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1744,Z5492,Z1744,Z1744⟩,⟨Z2585,(R Z6458 u31 31),Z2585,Z2585⟩,⟨Z3585,(R (R Z7367 u31 31) u47 47),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3823,Z7650,(R u4 Z154 4)⟩,⟨Z1093,Z4713,Z1093,Z1093⟩,⟨Z1968,Z5689,Z1968,Z1968⟩,⟨(R u53 Z2761 53),(R Z6826 u47 47),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4184 u86 86),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u68 Z367 68)⟩,⟨Z1316,(R (R Z5166 u86 86) u109 109),Z1316,Z1316⟩,⟨Z2079,Z5839,Z2079,Z2079⟩,⟨(R u121 Z2943 121),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4376,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1496,Z5406,Z1496,Z1496⟩,⟨(R u78 Z2394 78),Z6214,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3357,Z7242,Z3357,Z3357⟩⟩,⟨⟨Z882,Z4550,Z882,Z882⟩,⟨Z1802,Z5526,Z1802,Z1802⟩,⟨Z2649,(R (R Z6532 u64 64) u128 128),Z2649,Z2649⟩,⟨Z3633,(R (R Z7422 u64 64) u128 128),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3868,(R (R Z7696 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u87 Z1172 87),(R Z5081 u86 86),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2005,(R Z5725 u109 109),Z2005,Z2005⟩,⟨(R u53 Z2820 53),(R (R Z6883 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4286,(R (R (R Z7845 u46 46) u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R Z1363 u31 31),(R Z5186 u86 86),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u42 Z2156 42),Z5868,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R Z7078 u46 46),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128),(R (R u124 (R (R Z3099 u122 122) u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z688 78),Z4406,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u78 Z1536 78),Z5429,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6310,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3424,(R Z7279 u46 46),Z3424,Z3424⟩⟩,⟨⟨Z941,(R Z4626 u109 109),Z941,Z941⟩,⟨(R u4 Z1836 4),Z5554,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2693,(R Z6594 u31 31),Z2693,Z2693⟩,⟨Z3686,(R Z7464 u46 46),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R Z7513 u31 31),(R u65 Z26 65)⟩,⟨(R u4 Z990 4),Z4656,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1888 53),Z5579,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2731 53),(R (R Z6690 u46 46) u47 47),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4130 u86 86),(R (R Z7758 u64 64) u128 128),(R Z250 u14 14)⟩,⟨(R u57 Z1242 57),(R Z5109 u86 86),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2034,(R Z5795 u109 109),Z2034,Z2034⟩,⟨Z2891,Z6940,Z2891,Z2891⟩⟩,⟨⟨Z535,Z4316,Z535,Z535⟩,⟨(R u32 Z1395 32),Z5354,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2233,Z6046,Z2233,Z2233⟩,⟨Z3204,(R (R Z7166 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u15 Z716 15),Z4492,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1689 65),Z5475,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6386 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3531,(R (R Z7319 u64 64) u128 128),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3783,(R (R Z7577 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1041 53),Z4688,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1952,Z5675,Z1952,Z1952⟩,⟨(R u117 Z2749 117),(R Z6760 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4160 u86 86) u109 109),(R (R (R Z7791 u31 31) u46 46) u47 47),(R u4 Z339 4)⟩,⟨Z1290,(R Z5141 u86 86),Z1290,Z1290⟩,⟨Z2064,(R Z5822 u109 109),Z2064,Z2064⟩,⟨(R u57 Z2918 57),(R (R Z7006 u31 31) u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4353,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1471 u31 31),(R Z5390 u109 109),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u124 Z2278 124),Z6130,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3263 u123 123),Z7194,(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4522 u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u106 106),Z5497,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2607 u122 122),(R Z6478 u46 46),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3593,(R (R Z7382 u64 64) u128 128),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3829,(R (R Z7657 u31 31) u47 47),(R u68 Z161 68)⟩,⟨Z1101,Z4718,Z1101,Z1101⟩,⟨Z1972,Z5694,Z1972,Z1972⟩,⟨(R u117 Z2781 117),(R Z6845 u47 47),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4188 u86 86),(R (R Z7826 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1322,(R (R Z5171 u86 86) u109 109),Z1322,Z1322⟩,⟨Z2083,Z5845,Z2083,Z2083⟩,⟨(R u57 (R u42 Z2952 42) 57),Z7037,(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4388,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1501 32),Z5411,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2435,(R (R Z6232 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3375,Z7251,Z3375,Z3375⟩⟩,⟨⟨Z890,Z4598,Z890,Z890⟩,⟨Z1814,Z5531,Z1814,Z1814⟩,⟨Z2662,Z6544,Z2662,Z2662⟩,⟨Z3645,(R (R Z7433 u64 64) u128 128),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3876,(R (R (R Z7704 u31 31) u64 64) u128 128),(R u1 Z180 1)⟩,⟨(R u87 Z1178 87),(R Z5088 u86 86),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2011,(R Z5731 u109 109),Z2011,Z2011⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6902,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u65 Z431 65),Z4292,(R (R (R Z7852 u47 47) u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1368,Z5315,Z1368,Z1368⟩,⟨(R (R u42 Z2161 42) u46 46),Z5970,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z7086 u31 31),(R (R u124 (R Z3103 u123 123) 124) u128 128),(R (R u124 (R Z3103 u123 123) 124) u128 128)⟩⟩,⟨⟨(R u78 Z692 78),Z4415,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1592,(R Z5446 u109 109),Z1592,Z1592⟩,⟨Z2482,Z6326,Z2482,Z2482⟩,⟨Z3462,(R (R Z7286 u64 64) u128 128),Z3462,Z3462⟩⟩,⟨⟨Z952,(R Z4632 u109 109),Z952,Z952⟩,⟨(R u68 Z1851 68),(R Z5559 u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u124 Z2700 124),(R (R Z6628 u64 64) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3696,(R Z7471 u47 47),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3756,(R (R Z7530 u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u68 Z1006 68),Z4669,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1907 117),Z5586,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2736 53),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4135 u86 86),(R (R Z7763 u46 46) u47 47),(R u78 Z269 78)⟩,⟨(R u57 Z1254 57),(R Z5114 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2045,Z5801,Z2045,Z2045⟩,⟨Z2898,(R (R Z6945 u64 64) u128 128),Z2898,Z2898⟩⟩,⟨⟨(R Z544 u79 79),Z4328,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1418 u60 60),Z5358,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2240 u123 123),Z6062,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R Z3208 u128 128),Z7176,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R (R (R u15 Z731 15) u31 31) u47 47),Z4497,(R (R (R u15 Z731 15) u31 31) u47 47),(R (R (R u15 Z731 15) u31 31) u47 47)⟩,⟨(R u65 Z1700 65),(R Z5481 u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6410,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3563,(R Z7344 u31 31),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3791,(R (R Z7611 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1067 117),Z4694,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1959,(R Z5680 u109 109),Z1959,Z1959⟩,⟨Z2753,Z6779,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z346 4),(R Z4166 u86 86),(R Z7799 u46 46),(R u4 Z346 4)⟩,⟨Z1300,(R Z5147 u86 86),Z1300,Z1300⟩,⟨Z2068,(R Z5827 u109 109),Z2068,Z2068⟩,⟨(R u57 Z2926 57),(R (R Z7015 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4361,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1475,(R Z5395 u109 109),Z1475,Z1475⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6154 u46 46),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3331,(R Z7199 u47 47),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),Z4532,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1779,Z5502,Z1779,Z1779⟩,⟨Z2613,(R (R Z6490 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3613,(R (R (R Z7394 u46 46) u64 64) u128 128),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3835,(R (R Z7677 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u87 Z1158 87),Z4730,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1976,Z5700,Z1976,Z1976⟩,⟨(R u117 Z2787 117),(R (R (R Z6855 u31 31) u64 64) u128 128),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z387,Z4266,(R (R Z7832 u64 64) u128 128),Z387⟩,⟨(R Z1336 u122 122),(R Z5176 u86 86),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 Z2100 57),Z5852,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u42 Z2956 42) 57),(R Z7050 u47 47),(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u78 Z680 78),Z4393,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1507,Z5419,Z1507,Z1507⟩,⟨(R (R Z2450 u79 79) u109 109),Z6274,(R (R Z2450 u79 79) u109 109),(R (R Z2450 u79 79) u109 109)⟩,⟨Z3384,(R (R Z7262 u31 31) u47 47),Z3384,Z3384⟩⟩,⟨⟨(R Z911 u86 86),Z4613,(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z1818,Z5536,Z1818,Z1818⟩,⟨Z2667,Z6562,Z2667,Z2667⟩,⟨Z3672,(R (R Z7443 u64 64) u128 128),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3880,(R Z7719 u46 46),(R u65 Z202 65)⟩,⟨Z1182,(R (R Z5094 u86 86) u109 109),Z1182,Z1182⟩,⟨Z2018,Z5736,Z2018,Z2018⟩,⟨(R u117 Z2846 117),(R Z6913 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u42 Z456 42),Z4297,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1373,Z5323,Z1373,Z1373⟩,⟨(R Z2212 u47 47),(R Z5994 u31 31),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7117 u64 64) u128 128),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z696 78),Z4419,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u32 Z1617 32),Z5452,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2489,Z6342,Z2489,Z2489⟩,⟨Z3477,(R (R (R Z7291 u47 47) u64 64) u128 128),Z3477,Z3477⟩⟩,⟨⟨(R u87 Z961 87),(R Z4636 u109 109),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u68 Z1859 68),(R Z5564 u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u124 Z2707 124),(R (R Z6650 u64 64) u128 128),(R u124 Z2707 124),(R u124 Z2707 124)⟩,⟨Z3713,(R (R Z7478 u64 64) u128 128),Z3713,Z3713⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41053 ok41053)
