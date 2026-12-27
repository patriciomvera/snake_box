import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1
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
private def s35195 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 10847144912192639614982) (lf 981879283209945132) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1035941177349128326) (lf 1144034160576233562) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15906676941) (lf 1153003977508569102) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812062219) (lf 102266662068276) (lf 1812062219) (lf 1812062219)) (node (lf 8707709974640019669132) (lf 981883682867068980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 52232238784527) (lf 124809066430478) (lf 52232238784527) (lf 52232238784527)) (node (lf 16980549813) (lf 972874287273082912) (lf 16980549813) (lf 16980549813))) (node (node (lf 3556974613) (lf 1035940073407561804) (lf 3556974613) (lf 3556974613)) (node (lf 134702591025301) (lf 9298185933928534933558) (lf 134702591025301) (lf 134702591025301)) (node (lf 1558312547386998810) (lf 1022420480512458788) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 141304291885296) (lf 990896383437815856) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 990879889287708812) (lf 1080990363332509798) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12685107373) (lf 981896875395989580) (lf 12685107373) (lf 12685107373)) (node (lf 9076870068535266394310) (lf 124809066823742) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3424567) (lf 140751985475652) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3449251) (lf 1597575) (lf 1597575)) (node (lf 7046897705) (lf 1035922480349102124) (lf 7046897705) (lf 7046897705)) (node (lf 15638077641) (lf 9298194966416557129828) (lf 15638077641) (lf 15638077641)) (node (lf 1974511) (lf 1153006176934510612) (lf 1974511) (lf 1974511))) (node (node (lf 11611021453) (lf 1144013270325116980) (lf 11611021453) (lf 11611021453)) (node (lf 1071961176328683662) (lf 9371981916323250487348) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8191291231262545068174) (lf 1022431474555158548) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 139654554501302) (lf 972891879459389472) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 3825475609) (lf 1026933973664432206) (lf 3825475609) (lf 3825475609)) (node (lf 93696104730989123407855638) (lf 1035940076964331596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16980353229) (lf 1022431475763118118) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 990895284463042616) (lf 3293449) (lf 3293449))) (node (node (lf 12819062927) (lf 138547391594616) (lf 12819062927) (lf 12819062927)) (node (lf 17114325179) (lf 1035940072535146572) (lf 17114325179) (lf 17114325179)) (node (lf 128108608659657) (lf 1022439174492110918) (lf 128108608659657) (lf 128108608659657)) (node (lf 3375437) (lf 8560289163674697580624) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1105927) (lf 3441023) (lf 1105927) (lf 1105927)) (node (lf 11611234443) (lf 819754096281436212) (lf 11611234443) (lf 11611234443)) (node (lf 14698504387) (lf 1144052852273938552) (lf 14698504387) (lf 14698504387)) (node (lf 132507191877809) (lf 1153006177068728342) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 5435957263) (lf 1135007170716205110) (lf 5435957263) (lf 5435957263)) (node (lf 3557187603) (lf 1144016572148334646) (lf 3557187603) (lf 3557187603)) (node (lf 132505178595533) (lf 124809334931478) (lf 132505178595533) (lf 132505178595533)) (node (lf 1711436586065690684) (lf 972880884611383332) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1794203) (lf 1026940570734198874) (lf 1794203) (lf 1794203)) (node (lf 1515577) (lf 1080983769819512922) (lf 1515577) (lf 1515577)) (node (lf 17114587343) (lf 140752723509296) (lf 17114587343) (lf 17114587343)) (node (lf 3162391) (lf 140752253812792) (lf 3162391) (lf 3162391))) (node (node (lf 1297089471455625232) (lf 837769597792206892) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1441184869865881632) (lf 1144027563506270286) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 811083) (lf 17181728984) (lf 811083) (lf 811083)) (lf 3473749))) (node (node (node (lf 1384583) (lf 1026915281966759980) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307651596) (lf 8412634130898297126964) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121509793849485) (lf 124809334849548) (lf 121509793849485) (lf 121509793849485)) (node (lf 1666398940256026674) (lf 1153049058022850582) (lf 1666398940256026674) (lf 1666398940256026674))) (node (node (lf 1204243) (lf 12483338360) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 9371873831031705026614) (lf 33538930286629) (lf 33538930286629)) (node (lf 22817570836) (lf 828750299010629664) (lf 22817570836) (lf 22817570836)) (node (lf 14093884496544902398014) (lf 1153025969352065062) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 12684845205) (lf 139646903238752) (lf 12684845205) (lf 12684845205)) (node (lf 101716906541208) (lf 126456320426086) (lf 101716906541208) (lf 101716906541208)) (node (lf 57731139018789) (lf 140749837197368) (lf 57731139018789) (lf 57731139018789)) (node (lf 3260709) (lf 140752253845564) (lf 3260709) (lf 3260709))) (node (node (lf 88255274378863047984037892) (lf 1035930180420157484) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840344261) (lf 1080983764853325914) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941613) (lf 972865489837752332) (lf 1941613) (lf 1941613)) (lf 3473761)))) (node (node (node (node (lf 286727) (lf 3457393) (lf 286727) (lf 286727)) (node (lf 15503646887) (lf 9298140892434703007788) (lf 15503646887) (lf 15503646887)) (node (lf 7047028807) (lf 125352379449440) (lf 7047028807) (lf 7047028807)) (node (lf 15906480301) (lf 7674692289463813898254) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403029131) (lf 927840488345157684) (lf 10403029131) (lf 10403029131)) (node (lf 11879669903) (lf 1035926877187604532) (lf 11879669903) (lf 11879669903)) (node (lf 100949364644899552838074382) (lf 140752723230734) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147495) (lf 7674674284960909033504) (lf 8121147495) (lf 8121147495))) (node (node (lf 810731505810817156) (lf 112159112495180) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 9298194941127789690934) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610379350171) (lf 1022431475628900388) (lf 122610379350171) (lf 122610379350171)) (node (lf 17249042672) (lf 1153030368069730352) (lf 17249042672) (lf 17249042672))) (node (node (lf 10805797007) (lf 126452897874022) (lf 10805797007) (lf 10805797007)) (node (lf 139100905971885) (lf 9298140910026889052236) (lf 139100905971885) (lf 139100905971885)) (node (lf 1908841) (lf 140752723623998) (lf 1908841) (lf 1908841)) (node (lf 3244351) (lf 120960776192070) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 15637749927) (lf 9372026947921477763116) (lf 15637749927) (lf 15637749927)) (node (lf 5302231115) (lf 1135032458745413732) (lf 5302231115) (lf 5302231115)) (node (lf 17114718415) (lf 1153018271562596372) (lf 17114718415) (lf 17114718415))) (node (node (lf 1215980696489771014) (lf 918834388467810358) (lf 1215980696489771014) (lf 1215980696489771014)) (node (lf 7583703057) (lf 1135006070466347060) (lf 7583703057) (lf 7583703057)) (node (lf 8781650092016033906830) (lf 1044959918052671508) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 206716307046456) (lf 140751985180704) (lf 206716307046456) (lf 206716307046456))) (node (node (lf 14563877015) (lf 1080977169192976462) (lf 14563877015) (lf 14563877015)) (node (lf 105015777091751) (lf 1144026468021420108) (lf 105015777091751) (lf 105015777091751)) (node (lf 53332690034767) (lf 1044959919260631078) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260685) (lf 990896383974686776) (lf 3260685) (lf 3260685))) (node (node (lf 14966513807) (lf 1144052852743716988) (lf 14966513807) (lf 14966513807)) (node (lf 2089151) (lf 9372026965513663807564) (lf 2089151) (lf 2089151)) (node (lf 1080992019110461608) (lf 124809066971216) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3490125) (lf 127558114541672) (lf 3490125) (lf 3490125)))) (node (node (node (lf 581639) (lf 125353386082309) (lf 581639) (lf 581639)) (node (lf 12550758563) (lf 927843789899939892) (lf 12550758563) (lf 12550758563)) (node (lf 59928820162629) (lf 1022401787203895308) (lf 59928820162629) (lf 59928820162629)) (node (lf 132507057660081) (lf 1153012774138593302) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288604689) (lf 112162669387852) (lf 3288604689) (lf 3288604689)) (node (lf 12148170915) (lf 8412634131997808754742) (lf 12148170915) (lf 12148170915)) (node (lf 1080978823360118984) (lf 1022407285701640218) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141304224653533) (lf 972891879727824932) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698111115) (lf 1080983766396960858) (lf 14698111115) (lf 14698111115)) (node (lf 3825639465) (lf 125356808634464) (lf 3825639465) (lf 3825639465)) (node (lf 193520556818464) (lf 846777893270290488) (lf 193520556818464) (lf 193520556818464)) (node (lf 3293463) (lf 990896384243122236) (lf 3293463) (lf 3293463))) (node (node (lf 2886000675) (lf 819749696624312364) (lf 2886000675) (lf 2886000675)) (node (lf 14161584323) (lf 9371972923417646891086) (lf 14161584323) (lf 14161584323)) (node (lf 1941731) (lf 17181671523) (lf 1941731) (lf 1941731)) (lf 3408215))) (node (node (node (lf 1384581) (lf 1035922481355735084) (lf 1384581) (lf 1384581)) (node (lf 103915460059301) (lf 9371864822732938641460) (lf 103915460059301) (lf 103915460059301)) (node (lf 121509793800333) (lf 140754333827084) (lf 121509793800333) (lf 121509793800333)) (node (lf 2007251) (lf 1153022670011826202) (lf 2007251) (lf 2007251))) (node (node (lf 10134659219) (lf 139650460008453) (lf 10134659219) (lf 10134659219)) (node (lf 11363464596172608782372) (lf 8855419040162426601526) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 188024407965718) (lf 1022424878290599968) (lf 188024407965718) (lf 188024407965718)) (node (lf 141304358953183) (lf 999917875672891430) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14832607387) (lf 1035953267681312868) (lf 14832607387) (lf 14832607387)) (node (lf 9224227824150619963546) (lf 1135039059975962736) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 128108474179749) (lf 1022424880169648188) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227943) (lf 1153030369009254462) (lf 3227943) (lf 3227943))) (node (node (lf 99517413531813) (lf 1144016571477245996) (lf 99517413531813) (lf 99517413531813)) (node (lf 1026932878448541828) (lf 8486529214475047567450) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7584194605) (lf 1153018271025725452) (lf 7584194605) (lf 7584194605)) (lf 3391845)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 3288670247) (lf 1135001672419639340) (lf 3288670247) (lf 3288670247)) (node (lf 13490512069) (lf 131949449314400) (lf 13490512069) (lf 13490512069)) (node (lf 8523751535) (lf 1153035863346249742) (lf 8523751535) (lf 8523751535))) (node (node (lf 13624369291) (lf 1035926877187244037) (lf 13624369291) (lf 13624369291)) (node (lf 16040583345) (lf 1144013269855109172) (lf 16040583345) (lf 16040583345)) (node (lf 131406606508239) (lf 1022407285298987028) (lf 131406606508239) (lf 131406606508239)) (node (lf 1040503) (lf 7010609512704666730528) (lf 1040503) (lf 1040503))) (node (node (lf 12282159251) (lf 1144026463994478597) (lf 12282159251) (lf 12282159251)) (node (lf 1499191) (lf 9372026953419035902006) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675210) (lf 1044959919126413348) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3416479) (lf 999917876343980080) (lf 3416479) (lf 3416479))) (node (node (lf 12819112087) (lf 1144040758115811430) (lf 12819112087) (lf 12819112087)) (node (lf 1564735) (lf 112158239883340) (lf 1564735) (lf 1564735)) (node (lf 62129454243913) (lf 118760410144836) (lf 62129454243913) (lf 62129454243913)) (node (lf 3440961) (lf 8560289158177139441734) (lf 3440961) (lf 3440961)))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 12416589993) (lf 837769598329077812) (lf 12416589993) (lf 12416589993)) (node (lf 6107521035) (lf 9298240003512342544486) (lf 6107521035) (lf 6107521035)) (node (lf 62129454063665) (lf 1153025968144105492) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1171595) (lf 981884783385329718) (lf 1171595) (lf 1171595)) (node (lf 16174686381) (lf 927843790034157622) (lf 16174686381) (lf 16174686381)) (node (lf 62128917192783) (lf 1022408384944848918) (lf 62128917192783) (lf 62128917192783)) (node (lf 2072827) (lf 972874287541518372) (lf 2072827) (lf 2072827))) (node (node (lf 14563942553) (lf 1135020364117164037) (lf 14563942553) (lf 14563942553)) (node (lf 135802102669463) (lf 1035941176475959374) (lf 135802102669463) (lf 135802102669463)) (node (lf 69825498701903) (lf 1022420481317765168) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211535) (lf 1153030368606601272) (lf 3211535) (lf 3211535))) (node (node (lf 999887088542466190) (lf 7600869300864496861228) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 4228325425) (lf 981897974907617358) (lf 4228325425) (lf 4228325425)) (node (lf 1080992018976014504) (lf 140751447810128) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3178833))) (node (node (node (lf 1630343) (lf 819749699241558060) (lf 1630343) (lf 1630343)) (node (lf 33538124898341) (lf 1035930180957028404) (lf 33538124898341) (lf 33538124898341)) (node (lf 12248998395249496195084) (lf 1022413881831981068) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 141303419117745) (lf 990896381692985366) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11879456911) (lf 119859250782298) (lf 11879456911) (lf 11879456911)) (node (lf 12282388627) (lf 9298077847537477845046) (lf 12282388627) (lf 12282388627)) (node (lf 1080978823225868432) (lf 1022420479841370138) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 9445872513900345131196) (lf 140751985213476) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12550627467) (lf 1135026961925505114) (lf 12550627467) (lf 12550627467)) (node (lf 94300641405253634983526424) (lf 138550948364384) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 843875) (lf 118759604641848) (lf 843875) (lf 843875)) (node (lf 3244315) (lf 990899682778054716) (lf 3244315) (lf 3244315))) (node (node (lf 12013838499) (lf 819749698234925100) (lf 12013838499) (lf 12013838499)) (node (lf 8338874188302428700867) (lf 1080977168320561230) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056431) (lf 140754334498910) (lf 2056431) (lf 2056431)) (lf 3391835))) (node (node (node (lf 1646737) (lf 94567060668460) (lf 1646737) (lf 1646737)) (node (lf 103915728511117) (lf 8855364995867386429492) (lf 103915728511117) (lf 103915728511117)) (node (lf 8707800064226900869260) (lf 1022408384407977998) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2023603) (lf 1044953871141371930) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 927853682350473292) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740181) (lf 1026920777310273590) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777816) (lf 124809335013408) (lf 1777816) (lf 1777816)) (node (lf 141304358756543) (lf 972878686393401392) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12684894349) (lf 125353386246244) (lf 12684894349) (lf 12684894349)) (node (lf 4094074925) (lf 1144052856300486780) (lf 4094074925) (lf 4094074925)) (node (lf 9003056068993060733092) (lf 124809066807356) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3457325) (lf 999917877283504190) (lf 3457325) (lf 3457325))) (node (node (lf 8412526037914533249156) (lf 8412634126500250615852) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 6912860231) (lf 9371972930014716657754) (lf 6912860231) (lf 6912860231)) (node (lf 8389501005) (lf 1153030365653811212) (lf 8389501005) (lf 8389501005)) (lf 3539301)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 3825541157) (lf 1026915281094344748) (lf 3825541157) (lf 3825541157)) (node (lf 14027399365) (lf 139646433427552) (lf 14027399365) (lf 14027399365)) (node (lf 8523735119) (lf 8560289127390813863950) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887797105876965343236) (lf 1080962875676033076) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1071961176731369638) (lf 9298185932829023305780) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 122609439694991) (lf 1022420479438716948) (lf 122609439694991) (lf 122609439694991)) (node (lf 974903) (lf 7674701306558673305632) (lf 974903) (lf 974903))) (node (node (lf 2214797335) (lf 981897977390645326) (lf 2214797335) (lf 2214797335)) (node (lf 31339772698647) (lf 927853685907243084) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956382669815962) (lf 1022420480646676518) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3178761) (lf 7010609525898806263864) (lf 3178761) (lf 3178761))) (node (node (lf 14966841505) (lf 1135039056419192944) (lf 14966841505) (lf 14966841505)) (node (lf 12819325111) (lf 8855464088253328293964) (lf 12819325111) (lf 12819325111)) (node (lf 62129454227529) (lf 140752723673156) (lf 62129454227529) (lf 62129454227529)) (node (lf 3293509) (lf 999917878491463760) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 1342096881098178570) (lf 819754094670823476) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 13758980235) (lf 9372081023002843512934) (lf 13758980235) (lf 13758980235)) (node (lf 13577312605488242360368) (lf 999917874464931860) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1187857) (lf 1080963975053443126) (lf 1187857) (lf 1187857)) (node (lf 1080961228892078224) (lf 1035930181091246134) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 62128917192721) (lf 1022424877619511318) (lf 62128917192721) (lf 62128917192721)) (node (lf 2072701) (lf 972878685588095012) (lf 2072701) (lf 2072701))) (node (node (lf 1270064574753816586) (lf 1144027563976278094) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 9076653869361651925142) (lf 1144027567533047886) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8523604047) (lf 124809066709040) (lf 8523604047) (lf 8523604047)) (node (lf 3195157) (lf 999917876880851000) (lf 3195157) (lf 3195157))) (node (node (lf 999903581216882830) (lf 8486313016404165951532) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 4094107681) (lf 9298140911126400680014) (lf 4094107681) (lf 4094107681)) (node (lf 892971) (lf 15235514584) (lf 892971) (lf 892971)) (lf 3342673))) (node (node (node (lf 335897) (lf 927836090164428844) (lf 335897) (lf 335897)) (node (lf 33538124849165) (lf 1144016572014116916) (lf 33538124849165) (lf 33538124849165)) (node (lf 114912724082885) (lf 1022424876948422668) (lf 114912724082885) (lf 114912724082885)) (node (lf 9445818464107209818288) (lf 1153035863883120662) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 11879587985) (lf 125356808921188) (lf 11879587985) (lf 11879587985)) (node (lf 31339638579237) (lf 8412643139197063512118) (lf 31339638579237) (lf 31339638579237)) (node (lf 2785348) (lf 124809066528794) (lf 2785348) (lf 2785348)) (node (lf 2089087) (lf 8560081975002093977638) (lf 2089087) (lf 2089087))) (node (node (lf 10805797013) (lf 131950455947360) (lf 10805797013) (lf 10805797013)) (node (lf 101717040857256) (lf 125356808798308) (lf 101717040857256) (lf 101717040857256)) (node (lf 1859779) (lf 124809335210040) (lf 1859779) (lf 1859779)) (node (lf 3244321) (lf 120960776110140) (lf 3244321) (lf 3244321))) (node (node (lf 55528357437477) (lf 927843789363068972) (lf 55528357437477) (lf 55528357437477)) (node (lf 6778626117) (lf 1144027563506466894) (lf 6778626117) (lf 6778626117)) (node (lf 1859755) (lf 1152999579327774732) (lf 1859755) (lf 1859755)) (lf 3318163))) (node (node (node (lf 7379454317793767374980) (lf 1144008871808172039) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 6936768500368374268044) (lf 981883681256456244) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 1022421578547707918) (lf 1695823) (lf 1695823)) (node (lf 1859763) (lf 8560036935707285307424) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 112159112298572) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 1144014369366736950) (lf 103916265447573) (lf 103916265447573)) (node (lf 1794139) (lf 140754333990944) (lf 1794139) (lf 1794139)) (node (lf 9445881521099197104318) (lf 7010609521500759752752) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 14832279693) (lf 1144039658604183652) (lf 14832279693) (lf 14832279693)) (node (lf 1423205656064065580) (lf 8855365009061525962828) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 108203214782563847118798918) (lf 140752723607612) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3424565) (lf 1153043563148984382) (lf 3424565) (lf 3424565))) (node (node (lf 10846928731713944436742) (lf 927836087681400876) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 927851487757353094) (lf 1080983765390327898) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16980517101) (lf 1044953870201847820) (lf 16980517101) (lf 16980517101)) (lf 3457383))))) (node (node (node (node (node (lf 155653) (lf 3375473) (lf 155653) (lf 155653)) (node (lf 15503532199) (lf 8412697176895033917484) (lf 15503532199) (lf 15503532199)) (node (lf 1646665) (lf 9372081016405773746266) (lf 1646665) (lf 1646665)) (node (lf 15906676909) (lf 1153009475066789902) (lf 15906676909) (lf 15906676909))) (node (node (lf 2885804043) (lf 102266662084660) (lf 2885804043) (lf 2885804043)) (node (lf 8707709976289488437388) (lf 9298140896832749518900) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 52232104501263) (lf 124809334865934) (lf 52232104501263) (lf 52232104501263)) (node (lf 16443547829) (lf 1153018272367902752) (lf 16443547829) (lf 16443547829))) (node (node (lf 10182836929063844724740) (lf 1035940073541779532) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103915996881045) (lf 9371972910223507357750) (lf 103915996881045) (lf 103915996881045)) (node (lf 12765696389844702937114) (lf 1022421580024102948) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 17249059068) (lf 1153025970023153712) (lf 17249059068) (lf 17249059068))) (node (node (lf 990895282853200020) (lf 1080990363466727526) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 139100906021037) (lf 8412697194487219961932) (lf 139100906021037) (lf 139100906021037)) (node (lf 9076870068535266394278) (lf 124809335259198) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3178809) (lf 972891882009526342) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1204363) (lf 3473785) (lf 1204363) (lf 1204363)) (node (lf 11342766245) (lf 9371981911925203976236) (lf 11342766245) (lf 11342766245)) (node (lf 15638143177) (lf 9371981942711529554020) (lf 15638143177) (lf 15638143177)) (node (lf 17114718439) (lf 972865490374623252) (lf 17114718439) (lf 17114718439))) (node (node (lf 13758734477) (lf 1144013270459334708) (lf 13758734477) (lf 13758734477)) (node (lf 1450033) (lf 1080962874669400116) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 124809066479636) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 206716307161192) (lf 1153035864554209312) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 10268893333) (lf 1035941170838618117) (lf 10268893333) (lf 10268893333)) (node (lf 105015777091763) (lf 1080976073238118476) (lf 105015777091763) (lf 105015777091763)) (node (lf 138553297944780) (lf 124809066627110) (lf 138553297944780) (lf 138553297944780)) (node (lf 3178765) (lf 1153024871048380472) (lf 3178765) (lf 3178765))) (node (node (lf 14966546575) (lf 138547525812344) (lf 14966546575) (lf 14966546575)) (node (lf 1564855) (lf 9371981929517390020684) (lf 1564855) (lf 1564855)) (node (lf 132506789388489) (lf 1044959921408114758) (lf 132506789388489) (lf 132506789388489)) (node (lf 3391821) (lf 1153043564356943952) (lf 3391821) (lf 3391821)))) (node (node (node (lf 122887) (lf 3473791) (lf 122887) (lf 122887)) (node (lf 1400995) (lf 9297978767246163886132) (lf 1400995) (lf 1400995)) (node (lf 14698504331) (lf 1022395190134030348) (lf 14698504331) (lf 14698504331)) (node (lf 132507057856689) (lf 972865490508840982) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214731789) (lf 1144014369836744758) (lf 2214731789) (lf 2214731789)) (node (lf 3691405347) (lf 7600977392753112088630) (lf 3691405347) (lf 3691405347)) (node (lf 114912858316945) (lf 1044959918186889238) (lf 114912858316945) (lf 114912858316945)) (node (lf 208915598770236) (lf 972885282657959972) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 12550627475) (lf 1035947767908483077) (lf 12550627475) (lf 12550627475)) (node (lf 3825655861) (lf 119859250659418) (lf 3825655861) (lf 3825655861)) (node (lf 139652943790286) (lf 140754334122032) (lf 139652943790286) (lf 139652943790286)) (node (lf 3211543) (lf 8560289150480558047288) (lf 3211543) (lf 3211543))) (node (node (lf 1319065) (lf 7527091331768779194412) (lf 1319065) (lf 1319065)) (node (lf 4765294659) (lf 8486529207877977800782) (lf 4765294659) (lf 4765294659)) (node (lf 614443) (lf 17181638779) (lf 614443) (lf 614443)) (lf 3490133))) (node (node (node (lf 1646727) (lf 1026915282100977708) (lf 1646727) (lf 1646727)) (node (lf 90673421238057828838834188) (lf 8855355988668131672116) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 121510062301381) (lf 1022439170599796748) (lf 121510062301381) (lf 121510062301381)) (node (lf 2023669) (lf 972865490777276442) (lf 2023669) (lf 2023669))) (node (node (lf 1543675923) (lf 12483354744) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 981884780768084022) (lf 33538930286613) (lf 33538930286613)) (node (lf 6375923735) (lf 1022418281220735008) (lf 6375923735) (lf 6375923735)) (node (lf 14093884496544365527102) (lf 1153030367398641702) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14832328853) (lf 139647037456480) (lf 14832328853) (lf 14832328853)) (node (lf 103916399648939) (lf 1135033562417823846) (lf 103916399648939) (lf 103916399648939)) (node (lf 13134568226422340206660) (lf 140752723574840) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3309861) (lf 1153043563014766652) (lf 3309861) (lf 3309861))) (node (node (lf 88255274414891845003001860) (lf 1080966176693944364) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 918844288368394372) (lf 119854821277786) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584194661) (lf 1153009474932572172) (lf 7584194661) (lf 7584194661)) (lf 3490145)))) (node (node (node (node (lf 155659) (lf 3482023) (lf 155659) (lf 155659)) (node (lf 8486322021408760414342) (lf 9371927868729675431980) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 5436416069) (lf 1144039658134208608) (lf 5436416069) (lf 5436416069)) (node (lf 9298240007367613317292) (lf 972886380693209102) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10403045515) (lf 981883683739484212) (lf 10403045515) (lf 10403045515)) (node (lf 12819243175) (lf 1080962874132398132) (lf 12819243175) (lf 12819243175)) (node (lf 122609573945547) (lf 140754333843470) (lf 122609573945547) (lf 122609573945547)) (node (lf 991351) (lf 972878685319659552) (lf 991351) (lf 991351))) (node (node (lf 1237015) (lf 112159246712908) (lf 1237015) (lf 1237015)) (node (lf 9002839869819446395028) (lf 9371981917422762115126) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 121510733373595) (lf 124809066610724) (lf 121510733373595) (lf 121510733373595)) (node (lf 3187075) (lf 990906279042613296) (lf 3187075) (lf 3187075))) (node (node (lf 12819112091) (lf 1135033558256893957) (lf 12819112091) (lf 12819112091)) (node (lf 16980091061) (lf 9371927886321861476428) (lf 16980091061) (lf 16980091061)) (node (lf 62129454243941) (lf 1022425980218163268) (lf 62129454243941) (lf 62129454243941)) (node (lf 3350935) (lf 999917877820375110) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 1135001672419835948) (lf 11879653541) (lf 11879653541)) (node (lf 6107537483) (lf 1144039658134372452) (lf 6107537483) (lf 6107537483)) (node (lf 2089199) (lf 972878684514353172) (lf 2089199) (lf 2089199))) (node (node (lf 9961593089371192508422) (lf 927841587722567734) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11216124826914660876304) (lf 1144013269855305780) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1712209) (lf 140752723279892) (lf 1712209) (lf 1712209)) (node (lf 1024123) (lf 140752253616160) (lf 1024123) (lf 1024123))) (node (node (lf 12416393365) (lf 1080977169327194190) (lf 12416393365) (lf 12416393365)) (node (lf 105015777091735) (lf 981897980947415118) (lf 105015777091735) (lf 105015777091735)) (node (lf 69825498701915) (lf 140752723427366) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293453) (lf 1153025970560024632) (lf 3293453) (lf 3293453))) (node (node (lf 14966841495) (lf 1144052852877934716) (lf 14966841495) (lf 14966841495)) (node (lf 4228358201) (lf 1135019264605880396) (lf 4228358201) (lf 4228358201)) (node (lf 8855486620552901755048) (lf 124809335406672) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3359055) (lf 17181671640) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1171591) (lf 126452897726469) (lf 1171591) (lf 1171591)) (node (lf 12550758539) (lf 981886985428484148) (lf 12550758539) (lf 12550758539)) (node (lf 44535388872717) (lf 1022405085738827788) (lf 44535388872717) (lf 44535388872717)) (node (lf 141303419314385) (lf 972874286601994262) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 5436088337) (lf 113262180999246) (lf 5436088337) (lf 5436088337)) (node (lf 12148170899) (lf 8486421108292781178934) (lf 12148170899) (lf 12148170899)) (node (lf 941365585509941392) (lf 1022408385213284378) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141304224653501) (lf 1153035864822644772) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14698373275) (lf 119854821228549) (lf 14698373275) (lf 14698373275)) (node (lf 3825639449) (lf 126456320278624) (lf 3825639449) (lf 3825639449)) (node (lf 1585320401457250336) (lf 1022421581366280248) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3326231) (lf 1153025970828460092) (lf 3326231) (lf 3326231))) (node (node (lf 87650737709102135901454371) (lf 8412535047308448284716) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 13624729795) (lf 8855473096552094679118) (lf 13624729795) (lf 13624729795)) (node (lf 1941707) (lf 17181728988) (lf 1941707) (lf 1941707)) (lf 3424599))) (node (node (node (lf 1646725) (lf 1080958477495304236) (lf 1646725) (lf 1646725)) (node (lf 95119232770189) (lf 8043708256622689763380) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960629901) (lf 1022399588314824718) (lf 130306960629901) (lf 130306960629901)) (node (lf 2007219) (lf 972880883940294682) (lf 2007219) (lf 2007219))) (node (node (lf 10403094675) (lf 139650460065918) (lf 10403094675) (lf 10403094675)) (node (lf 11363464596172608782356) (lf 981884782378696758) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 188024407769110) (lf 1022425977802244128) (lf 188024407769110) (lf 188024407769110)) (node (lf 141304358953151) (lf 6936804530807277813808) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 10805747853) (lf 1080989263820882020) (lf 10805747853) (lf 10805747853)) (node (lf 9224218816401005428890) (lf 1144046259230720112) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9003074085041039229124) (lf 1022425979681292348) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3309863) (lf 972891881472655422) (lf 3309863) (lf 3309863))) (node (node (lf 125906229502117) (lf 7600977387255553949740) (lf 125906229502117) (lf 125906229502117)) (node (lf 1026932878649892996) (lf 8855464095949909688410) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 8389501029) (lf 7231952416195958210572) (lf 8389501029) (lf 8389501029)) (lf 3424613)))) (node (node (node (node (lf 1138821) (lf 3424627) (lf 1138821) (lf 1138821)) (node (lf 3825541159) (lf 1144008871808598060) (lf 3825541159) (lf 3825541159)) (node (lf 14027399367) (lf 1135039055815114848) (lf 14027399367) (lf 14027399367)) (node (lf 7584211023) (lf 120960775733262) (lf 7584211023) (lf 7584211023))) (node (node (lf 7453250302387237781643) (lf 1035926879268028468) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12819193999) (lf 8486529193584326639668) (lf 12819193999) (lf 12819193999)) (node (lf 122609573945487) (lf 1022408384810631188) (lf 122609573945487) (lf 122609573945487)) (node (lf 8523800631) (lf 7674692299359418548256) (lf 8523800631) (lf 8523800631))) (node (node (lf 819738705199775878) (lf 1144026464464650316) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 31339772796951) (lf 1135007169977974838) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675162) (lf 140752723410980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3514795) (lf 140751985311792) (lf 3514795) (lf 3514795))) (node (node (lf 14966595735) (lf 1144040758250029158) (lf 14966595735) (lf 14966595735)) (node (lf 8523341879) (lf 1135019264605683788) (lf 8523341879) (lf 8523341879)) (node (lf 66527500755017) (lf 124809335308356) (lf 66527500755017) (lf 66527500755017)) (node (lf 3522881) (lf 1153043563685855302) (lf 3522881) (lf 3522881)))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 15637815465) (lf 7527091336166825705524) (lf 15637815465) (lf 15637815465)) (node (lf 13893214411) (lf 9372026979807314968678) (lf 13893214411) (lf 13893214411)) (node (lf 13577312605488510992464) (lf 972886381095862292) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892706443) (lf 1026920779524898870) (lf 13892706443) (lf 13892706443)) (node (lf 16174686377) (lf 981886985562701878) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192781) (lf 1022413882503069718) (lf 62128917192781) (lf 62128917192781)) (node (lf 2089211) (lf 8560081973902582349860) (lf 2089211) (lf 2089211))) (node (node (lf 14564139161) (lf 1135020364721520718) (lf 14564139161) (lf 14564139161)) (node (lf 135802505322647) (lf 1080977172749746254) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376087631) (lf 1022421580829409328) (lf 6376087631) (lf 6376087631)) (node (lf 3244303) (lf 972891881070002232) (lf 3244303) (lf 3244303))) (node (node (lf 999903581619568790) (lf 8043591158634331406380) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 4228325409) (lf 8412697195586731589710) (lf 4228325409) (lf 4228325409)) (node (lf 909421) (lf 140752723771472) (lf 909421) (lf 909421)) (lf 3211601))) (node (node (node (lf 204817) (lf 102266125197356) (lf 204817) (lf 204817)) (node (lf 33538393350181) (lf 1080966177230815284) (lf 33538393350181) (lf 33538393350181)) (node (lf 12249124497688531386380) (lf 1022418279878557708) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 9445818464107210014928) (lf 1153025968278323222) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 14026940559) (lf 12483338336) (lf 14026940559) (lf 14026940559)) (node (lf 12550824099) (lf 9371864823832450269238) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 1022421579353014298) (lf 14698569923) (lf 14698569923)) (node (lf 9445872513900345000124) (lf 140752253648932) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14698111115) (lf 1144034161046044762) (lf 14698111115) (lf 14698111115)) (node (lf 101717107974313) (lf 139650460008544) (lf 101717107974313) (lf 101717107974313)) (node (lf 811043) (lf 124809066774584) (lf 811043) (lf 811043)) (node (lf 3277083) (lf 1153029269363392572) (lf 3277083) (lf 3277083))) (node (node (lf 12013854883) (lf 9297978762848117375020) (lf 12013854883) (lf 12013854883)) (node (lf 1613893) (lf 9298239990318203011150) (lf 1613893) (lf 1613893)) (node (lf 1958091) (lf 140753059471464) (lf 1958091) (lf 1958091)) (lf 3440987))) (node (node (node (lf 1384601) (lf 1135001673023848492) (lf 1384601) (lf 1384601)) (node (lf 130304812916909) (lf 927840487338524724) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132620) (lf 1022413881966198798) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056419) (lf 140751985131546) (lf 2056419) (lf 2056419))) (node (node (lf 12013723795) (lf 927853682484691020) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 1080963973644025910) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564262040) (lf 1022439171941974048) (lf 14564262040) (lf 14564262040)) (node (lf 9445881521099734106334) (lf 990893084902883376) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14832377997) (lf 1135032459349426276) (lf 14832377997) (lf 14832377997)) (node (lf 8389107765) (lf 8043708269816829296716) (lf 8389107765) (lf 8389107765)) (node (lf 9003074083391570215076) (lf 124809335242812) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522861) (lf 140751985426494) (lf 3522861) (lf 3522861))) (node (node (lf 8412526040113556504708) (lf 918828890037256236) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 98531217785703672605851654) (lf 8855473103149164445786) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389500973) (lf 972891878117212172) (lf 8389500973) (lf 8389500973)) (lf 3359079)))) (node (node (node (node (lf 1138823) (lf 3375481) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 9298185928430976794668) (lf 7046766629) (lf 7046766629)) (node (lf 14564270277) (lf 1144052852273938528) (lf 14564270277) (lf 14564270277)) (node (lf 16175194343) (lf 1153043559927758862) (lf 16175194343) (lf 16175194343))) (node (node (lf 9887797121270329483268) (lf 98964972961844) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1071953479747289230) (lf 9371972909123995729972) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 122609439662223) (lf 1022421578950361108) (lf 122609439662223) (lf 122609439662223)) (node (lf 17114783975) (lf 972881983854592032) (lf 17114783975) (lf 17114783975))) (node (node (lf 3825410071) (lf 981897977524863054) (lf 3825410071) (lf 3825410071)) (node (lf 34638307680279) (lf 981896881435787340) (lf 34638307680279) (lf 34638307680279)) (node (lf 139103053766861) (lf 1022421580158320678) (lf 139103053766861) (lf 139103053766861)) (node (lf 3211529) (lf 7231970454783723536440) (lf 3211529) (lf 3211529))) (node (node (lf 10403111055) (lf 1135039056553410672) (lf 10403111055) (lf 10403111055)) (node (lf 140200551866551) (lf 1026932873280389196) (lf 140200551866551) (lf 140200551866551)) (node (lf 66528037642281) (lf 1022431477910601798) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211591) (lf 1044953874765250640) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 1417387) (lf 8412535051706494795828) (lf 1417387) (lf 1417387)) (node (lf 13893198019) (lf 1135039055815180400) (lf 13893198019) (lf 13893198019)) (node (lf 13577312604388730732592) (lf 1044953870738718740) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1140973581) (lf 100064484589622) (lf 1140973581) (lf 1140973581)) (node (lf 1466419) (lf 1080966177365033014) (lf 1466419) (lf 1466419)) (node (lf 101553901283135817486237712) (lf 1022425977131155478) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 208915598884972) (lf 990893084097576996) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 1269907) (lf 1144027564110495822) (lf 1269907) (lf 1269907)) (node (lf 9076626847213796245654) (lf 119859250462810) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 140202699612367) (lf 124809335144496) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227925) (lf 1044953873154637880) (lf 3227925) (lf 3227925))) (node (node (lf 1318945) (lf 810742498980167724) (lf 1318945) (lf 1318945)) (node (lf 4094042145) (lf 9371927887421373104206) (lf 4094042145) (lf 4094042145)) (node (lf 909411) (lf 124809469689950) (lf 909411) (lf 909411)) (lf 3375445))) (node (node (node (lf 79791760605869320014184452) (lf 927836090298646572) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90671650296583557193433100) (lf 7600977391653600460852) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 114912724082829) (lf 1022425976460066828) (lf 114912724082829) (lf 114912724082829)) (node (lf 9445818464106941382832) (lf 1044953870872936470) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14027071633) (lf 126456320532582) (lf 14027071633) (lf 14027071633)) (node (lf 31339638579221) (lf 8855364996966898057270) (lf 31339638579221) (lf 31339638579221)) (node (lf 2785300) (lf 1022407286104293408) (lf 2785300) (lf 2785300)) (node (lf 69826438225983) (lf 1153018272770555942) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805797005) (lf 8926462048) (lf 10805797005) (lf 10805797005)) (node (lf 101717040857240) (lf 1135032462906196068) (lf 101717040857240) (lf 101717040857240)) (node (lf 1859747) (lf 120958628094008) (lf 1859747) (lf 1859747)) (node (lf 3359011) (lf 999917877149286460) (lf 3359011) (lf 3359011))) (node (node (lf 55528894308389) (lf 981886984891613228) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681079912863791333380) (lf 9372081009808703979598) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2056395) (lf 990873291277369356) (lf 2056395) (lf 2056395)) (lf 3375457))) (node (node (node (lf 1138699) (lf 1144008872412823596) (lf 1138699) (lf 1138699)) (node (lf 8707709976289488486564) (lf 8412697181293080428596) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 44535523139599) (lf 1022424877082640398) (lf 44535523139599) (lf 44535523139599)) (node (lf 1728691) (lf 6789194540624220913696) (lf 1728691) (lf 1728691))) (node (node (lf 7748434236364146507923) (lf 112159246516300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702859493557) (lf 8486529194683838267446) (lf 134702859493557) (lf 134702859493557)) (node (lf 1558312547588464714) (lf 1022408385884373028) (lf 1558312547588464714) (lf 1558312547588464714)) (node (lf 9408965512754617893054) (lf 972880885416689712) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14832607381) (lf 1144039658134208519) (lf 14832607381) (lf 14832607381)) (node (lf 103916399665325) (lf 927853681478058060) (lf 103916399665325) (lf 103916399665325)) (node (lf 108203214782563847118798886) (lf 1022424880303865918) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3473717) (lf 972886384317087812) (lf 3473717) (lf 3473717))) (node (node (lf 10847144904496058220550) (lf 8412643133699505373228) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486430125394151096454) (lf 9298239996915272777818) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16175177933) (lf 140751985016844) (lf 16175177933) (lf 16175177933)) (lf 3309929))))) (node (node (node (node (node (lf 90119) (lf 3408241) (lf 90119) (lf 90119)) (node (lf 12282290339) (lf 8855419034664868462636) (lf 12282290339) (lf 12282290339)) (node (lf 4899528773) (lf 1035953265466703968) (lf 4899528773) (lf 4899528773)) (node (lf 16980484301) (lf 8191102044336818536462) (lf 16980484301) (lf 16980484301))) (node (node (lf 5033385995) (lf 918833288956182580) (lf 5033385995) (lf 5033385995)) (node (lf 11879669927) (lf 9371927873127721943092) (lf 11879669927) (lf 11879669927)) (node (lf 100949364644900102929465414) (lf 1022439170734014478) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2023543) (lf 6936804522011184791584) (lf 2023543) (lf 2023543))) (node (node (lf 12147925139) (lf 1080976069681348684) (lf 12147925139) (lf 12147925139)) (node (lf 6936804533563976614036) (lf 8855473083357955145782) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610379350227) (lf 1022424878559035428) (lf 122610379350227) (lf 122610379350227)) (node (lf 141304291885296) (lf 1153029268558086192) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 990895282853200012) (lf 126451891093509) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 16980091067) (lf 8855419052257054507084) (lf 16980091067) (lf 16980091067)) (node (lf 8781695141208057757862) (lf 1022439173955239998) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244349) (lf 8191291226307494019142) (lf 3244349) (lf 3244349)))) (node (node (node (lf 1335435) (lf 3506553) (lf 1335435) (lf 1335435)) (node (lf 11879653543) (lf 1080958476622889004) (lf 11879653543) (lf 11879653543)) (node (lf 8560262142083443769540) (lf 1080989262948466788) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16040911055) (lf 1153009475469443092) (lf 16040911055) (lf 16040911055))) (node (node (lf 7527046280383705464964) (lf 102266796286006) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3288702993) (lf 9298239976024551850036) (lf 3288702993) (lf 3288702993)) (node (lf 8781650092566125297806) (lf 124809334915092) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1693419988264484920) (lf 120960775880736) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 10805780631) (lf 1035941172919189582) (lf 10805780631) (lf 10805780631)) (node (lf 101717107957927) (lf 112162669264972) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 124809335062566) (lf 1826911) (lf 1826911)) (node (lf 3195149) (lf 7674701319752812838968) (lf 3195149) (lf 3195149))) (node (node (lf 14966841499) (lf 139646903238776) (lf 14966841499) (lf 14966841499)) (node (lf 17114325175) (lf 1080976068808933452) (lf 17114325175) (lf 17114325175)) (node (lf 132506789388457) (lf 140752723689542) (lf 132506789388457) (lf 132506789388457)) (node (lf 3440973) (lf 1153049061915164752) (lf 3440973) (lf 3440973)))) (node (node (node (lf 188423) (lf 3506559) (lf 188423) (lf 188423)) (node (lf 1532075) (lf 9371765743541136310324) (lf 1532075) (lf 1532075)) (node (lf 8043708269824413548682) (lf 1022398488668962828) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 141303419347153) (lf 1153009475603660822) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3288473613) (lf 1144014369970962486) (lf 3288473613) (lf 3288473613)) (node (lf 12282405043) (lf 8043699250522946633782) (lf 12282405043) (lf 12282405043)) (node (lf 132505178579145) (lf 140752723296278) (lf 132505178579145) (lf 132505178579145)) (node (lf 141304224719069) (lf 972886382169604132) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698111123) (lf 1035947769988956250) (lf 14698111123) (lf 14698111123)) (node (lf 66524279136309) (lf 1135026965348057178) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332689952801) (lf 846777891659677752) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227927) (lf 7674701321951836094524) (lf 3227927) (lf 3227927))) (node (node (lf 1319057) (lf 7600878308063751618604) (lf 1319057) (lf 1319057)) (node (lf 13356277955) (lf 1026933972792016974) (lf 13356277955) (lf 13356277955)) (node (lf 109412288176133264657432618) (lf 17181925592) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539285))) (node (node (node (lf 1187973) (lf 1035922479140667397) (lf 1187973) (lf 1187973)) (node (lf 90673421238059478307602444) (lf 918833288083767348) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 121510062301325) (lf 1044959917515800588) (lf 121510062301325) (lf 121510062301325)) (node (lf 2056437) (lf 1153009475872096282) (lf 2056437) (lf 2056437))) (node (node (lf 1812111379) (lf 138550948438140) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 8412697182392592056374) (lf 31339638464533) (lf 31339638464533)) (node (lf 188024407965766) (lf 1022420480244023328) (lf 188024407965766) (lf 188024407965766)) (node (lf 115457101795695841518534718) (lf 8191291208715307974694) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 12684845197) (lf 1035953265466703877) (lf 12684845197) (lf 12684845197)) (node (lf 9224227824150620029098) (lf 1144040761672581222) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 13134568226422340206628) (lf 140749837393976) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3162407) (lf 972886383914434622) (lf 3162407) (lf 3162407))) (node (node (lf 99517413499043) (lf 102266125090860) (lf 99517413499043) (lf 99517413499043)) (node (lf 8412634141899923931268) (lf 1135026961187078234) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8389533805) (lf 972867688861040652) (lf 8389533805) (lf 8389533805)) (lf 3514795)))) (node (node (node (node (lf 286731) (lf 3506545) (lf 286731) (lf 286731)) (node (lf 1384489) (lf 1026915279752134700) (lf 1384489) (lf 1384489)) (node (lf 7047028805) (lf 1080990361923141728) (lf 7047028805) (lf 7047028805)) (node (lf 1957999) (lf 1153030365788028942) (lf 1957999) (lf 1957999))) (node (node (lf 13624270987) (lf 98965106982964) (lf 13624270987) (lf 13624270987)) (node (lf 11879637135) (lf 98964100350004) (lf 11879637135) (lf 11879637135)) (node (lf 122609573945543) (lf 1022399588717477908) (lf 122609573945543) (lf 122609573945543)) (node (lf 8121147447) (lf 8560118000500578123808) (lf 8121147447) (lf 8121147447))) (node (node (lf 3691175955) (lf 1135019265209892940) (lf 3691175955) (lf 3691175955)) (node (lf 9002857884217955877012) (lf 1080963974181027894) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 122610245066955) (lf 124809335046180) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227907) (lf 1153035865627951152) (lf 3227907) (lf 3227907))) (node (node (lf 14966595739) (lf 1135033558861054054) (lf 14966595739) (lf 14966595739)) (node (lf 16980091053) (lf 1026932871938179148) (lf 16980091053) (lf 16980091053)) (node (lf 66527500755045) (lf 1022431477776384068) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375425) (lf 1044953874094161990) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 12416524453) (lf 1144008871808794668) (lf 12416524453) (lf 12416524453)) (node (lf 6107553867) (lf 9372081021903331885156) (lf 6107553867) (lf 6107553867)) (node (lf 1958095) (lf 1153022669609173012) (lf 1958095) (lf 1958095))) (node (node (lf 1216014781417381894) (lf 927841587856785462) (lf 1216014781417381894) (lf 1216014781417381894)) (node (lf 11879686313) (lf 9372080995515052818484) (lf 11879686313) (lf 11879686313)) (node (lf 53331750412365) (lf 1022401787874983958) (lf 53331750412365) (lf 53331750412365)) (node (lf 1040507) (lf 1153012775078117412) (lf 1040507) (lf 1040507))) (node (node (lf 14563877013) (lf 113258624122958) (lf 14563877013) (lf 14563877013)) (node (lf 135802505339063) (lf 113262180696142) (lf 135802505339063) (lf 135802505339063)) (node (lf 6510338127) (lf 140754334040102) (lf 6510338127) (lf 6510338127)) (node (lf 3326221) (lf 972885284000137272) (lf 3326221) (lf 3326221))) (node (node (lf 14966841487) (lf 837768498280562732) (lf 14966841487) (lf 14966841487)) (node (lf 4228358193) (lf 1144026463994839116) (lf 4228358193) (lf 4228358193)) (node (lf 1049465172316979368) (lf 1022439175163199568) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3440975) (lf 140752388292702) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1237127) (lf 810742499852582956) (lf 1237127) (lf 1237127)) (node (lf 1417261) (lf 102266661765172) (lf 1417261) (lf 1417261)) (node (lf 59928551661581) (lf 1022407284762116108) (lf 59928551661581) (lf 59928551661581)) (node (lf 141303419314353) (lf 1153018271696814102) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 5436219409) (lf 113262181015630) (lf 5436219409) (lf 5436219409)) (node (lf 12550856883) (lf 8855355989767643299894) (lf 12550856883) (lf 12550856883)) (node (lf 1080978823360118928) (lf 1022413882771505178) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 141304224522429) (lf 120960775913508) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 12550627475) (lf 119855693889626) (lf 12550627475) (lf 12550627475)) (node (lf 8120639541) (lf 131953878499424) (lf 8120639541) (lf 8120639541)) (node (lf 193520556703776) (lf 1022424879901212728) (lf 193520556703776) (lf 193520556703776)) (node (lf 3162395) (lf 7674728343549600366652) (lf 3162395) (lf 3162395))) (node (node (lf 11208532131) (lf 8486322023603420708908) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 1035941172046774350) (lf 14161600707) (lf 14161600707)) (node (lf 1941675) (lf 1044959923018727518) (lf 1941675) (lf 1941675)) (lf 3473751))) (node (node (node (lf 1253521) (lf 1080958477629521964) (lf 1253521) (lf 1253521)) (node (lf 103915728511141) (lf 8412643138097551884340) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898132676) (lf 1022405085873045518) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023651) (lf 1153025968546758682) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 139650460008455) (lf 12013707411) (lf 12013707411)) (node (lf 11363446580124630417428) (lf 9298140897932261146678) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 1777864) (lf 1022431475360464928) (lf 1777864) (lf 1777864)) (node (lf 141304358887647) (lf 7010591507102250238000) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 12684894357) (lf 1080989263955099748) (lf 12684894357) (lf 12684894357)) (node (lf 9224227823600260169882) (lf 138550948364408) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003074085041039229092) (lf 1022431477239513148) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3244331) (lf 1153035866567475262) (lf 3244331) (lf 3244331))) (node (node (lf 6641602578041397330052) (lf 8043699245025388494892) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1630279) (lf 1026940569861783642) (lf 1630279) (lf 1630279)) (node (lf 7315693645) (lf 990899679556829196) (lf 7315693645) (lf 7315693645)) (lf 3457381)))) (node (node (node (node (lf 1204357) (lf 3506547) (lf 1204357) (lf 1204357)) (node (lf 7046766631) (lf 8486529189186280128556) (lf 7046766631) (lf 7046766631)) (node (lf 14564270279) (lf 1144046255204073568) (lf 14564270279) (lf 14564270279)) (node (lf 8523735143) (lf 999917874062278670) (lf 8523735143) (lf 8523735143))) (node (node (lf 1155085) (lf 1035926879402246196) (lf 1155085) (lf 1155085)) (node (lf 12819161231) (lf 8855464075059188760628) (lf 12819161231) (lf 12819161231)) (node (lf 122609439695047) (lf 1022413882368851988) (lf 122609439695047) (lf 122609439695047)) (node (lf 974951) (lf 972880884342947872) (lf 974951) (lf 974951))) (node (node (lf 1253401) (lf 1144026463994478599) (lf 1253401) (lf 1253401)) (node (lf 34638441930791) (lf 1144014369366933558) (lf 34638441930791) (lf 34638441930791)) (node (lf 9224371956933029609626) (lf 1022413883576811558) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3547567) (lf 140752253747248) (lf 3547567) (lf 3547567))) (node (node (lf 12819112079) (lf 131950321795184) (lf 12819112079) (lf 12819112079)) (node (lf 174830805049398) (lf 1144026463994642508) (lf 174830805049398) (lf 174830805049398)) (node (lf 66527500754985) (lf 1022439174357893188) (lf 66527500754985) (lf 66527500754985)) (node (lf 3547567) (lf 1153049061244076102) (lf 3547567) (lf 3547567)))) (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (node (lf 15637881001) (lf 7600878312461798129716) (lf 15637881001) (lf 15637881001)) (node (lf 13758980291) (lf 1135033558257041510) (lf 13758980291) (lf 13758980291)) (node (lf 13577312605488510992432) (lf 972891878654083092) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13892706443) (lf 1035927978779656246) (lf 13892706443) (lf 13892706443)) (node (lf 16174686353) (lf 102266795982902) (lf 16174686353) (lf 16174686353)) (node (lf 62127843418129) (lf 1022418280549646358) (lf 62127843418129) (lf 62127843418129)) (node (lf 2056411) (lf 6936804524210208047140) (lf 2056411) (lf 2056411))) (node (node (lf 1269787) (lf 1135020364117164039) (lf 1269787) (lf 1269787)) (node (lf 7010591510958326464662) (lf 113262180892750) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8523604059) (lf 1022424879364341808) (lf 8523604059) (lf 8523604059)) (node (lf 3260687) (lf 1153035866164822072) (lf 3260687) (lf 3260687))) (node (node (lf 999903581619568782) (lf 810742497369554988) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 4228259873) (lf 8855419053356566134862) (lf 4228259873) (lf 4228259873)) (node (lf 893027) (lf 140754334384208) (lf 893027) (lf 893027)) (lf 3244369))) (node (node (node (lf 335889) (lf 102266125213740) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 102266661961780) (lf 26941055082509) (lf 26941055082509)) (node (lf 12249124496039062568972) (lf 1022420478901846028) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 9445818464107210014896) (lf 972886381230080022) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 11879456909) (lf 12483354720) (lf 11879456909) (lf 11879456909)) (node (lf 12550824083) (lf 8043708257722201391158) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 1022424877887946778) (lf 14698569875) (lf 14698569875)) (node (lf 9445872513899808129212) (lf 1153049058962374692) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 14698373275) (lf 1144034161180262490) (lf 14698373275) (lf 14698373275)) (node (lf 101717107974297) (lf 1035953271103864932) (lf 101717107974297) (lf 101717107974297)) (node (lf 1876195) (lf 118759604838456) (lf 1876195) (lf 1876195)) (node (lf 3178785) (lf 972891881338437692) (lf 3178785) (lf 3178785))) (node (node (lf 8338730055520019054755) (lf 9371765739143089799212) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6778560579) (lf 9372026966613175435342) (lf 6778560579) (lf 6778560579)) (node (lf 1958059) (lf 140754334580840) (lf 1958059) (lf 1958059)) (lf 3473755))) (node (node (node (lf 1646745) (lf 1144008871808172037) (lf 1646745) (lf 1646745)) (node (lf 103915460010125) (lf 9298086853637220974644) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707854107422429315212) (lf 1022418280012775438) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2056371) (lf 6789149504627947126816) (lf 2056371) (lf 2056371))) (node (node (lf 14161207443) (lf 981896877879017548) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 100063611977782) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564262040) (lf 1044959918857977888) (lf 14564262040) (lf 14564262040)) (node (lf 9445881521099734106302) (lf 8560118009296671146032) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14832607393) (lf 1135032459483644004) (lf 14832607393) (lf 14832607393)) (node (lf 8389107757) (lf 927853679867445324) (lf 8389107757) (lf 8389107757)) (node (lf 1892455) (lf 1022439173821022268) (lf 1892455) (lf 1892455)) (node (lf 3309873) (lf 999920076306759742) (lf 3309873) (lf 3309873))) (node (node (lf 8412526040113757855876) (lf 9298077842039919706156) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 127007486189767) (lf 1035947769116541018) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315497005) (lf 1153035863212032012) (lf 7315497005) (lf 7315497005)) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3408249) (lf 1204359) (lf 1204359)) (node (lf 3825606697) (lf 9371972904725949218860) (lf 3825606697) (lf 3825606697)) (node (lf 15638012101) (lf 8855473108646722584676) (lf 15638012101) (lf 15638012101)) (node (lf 17114734831) (lf 972859992816402452) (lf 17114734831) (lf 17114734831))) (node (node (lf 11610988683) (lf 98965107179572) (lf 11610988683) (lf 11610988683)) (node (lf 1071961176731369614) (lf 8855473082258443518004) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131406606491791) (lf 1022424877485293588) (lf 131406606491791) (lf 131406606491791)) (node (lf 17114783927) (lf 1153025968949411872) (lf 17114783927) (lf 17114783927))) (node (node (lf 2214797333) (lf 113258623926350) (lf 2214797333) (lf 2214797333)) (node (lf 34638307581975) (lf 112162669068364) (lf 34638307581975) (lf 34638307581975)) (node (lf 14832853197) (lf 1022424878693253158) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 7674692312553558081592) (lf 3227913) (lf 3227913))) (node (node (lf 12819062935) (lf 1144046255673950320) (lf 12819062935) (lf 12819062935)) (node (lf 1564859) (lf 9371972922318135263308) (lf 1564859) (lf 1564859)) (node (lf 108807751456828358694338600) (lf 124809066889286) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3293511) (lf 140751985573968) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 11611234467) (lf 8486322028001467220020) (lf 11611234467) (lf 11611234467)) (node (lf 14698537163) (lf 1144046255204139120) (lf 14698537163) (lf 14698537163)) (node (lf 141303419363561) (lf 140751985082388) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 2214731791) (lf 100064618807350) (lf 2214731791) (lf 2214731791)) (node (lf 3691421747) (lf 102266796179510) (lf 3691421747) (lf 3691421747)) (node (lf 101553901350691461164236816) (lf 1022431474689376278) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1711436586065690684) (lf 8560118002699601379364) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 1269899) (lf 119855693693018) (lf 1269899) (lf 1269899)) (node (lf 9076653869361651826838) (lf 1026940574290968666) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967070927) (lf 1022439173015715888) (lf 14967070927) (lf 14967070927)) (node (lf 3277077) (lf 140751985377336) (lf 3277077) (lf 3277077))) (node (node (lf 6509830169) (lf 9297969755648862617644) (lf 6509830169) (lf 6509830169)) (node (lf 3825606689) (lf 113257751511118) (lf 3825606689) (lf 3825606689)) (node (lf 909387) (lf 127558584303720) (lf 909387) (lf 909387)) (lf 3391829))) (node (node (node (lf 1187975) (lf 981879285692973100) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651620) (lf 8043699249423435006004) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 121509793849541) (lf 1022431474018287628) (lf 121509793849541) (lf 121509793849541)) (node (lf 9445818463007429755056) (lf 140751985098774) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14027202705) (lf 131953878671472) (lf 14027202705) (lf 14027202705)) (node (lf 33538661834773) (lf 927841586850152502) (lf 33538661834773) (lf 33538661834773)) (node (lf 22817570836) (lf 1022408385615937568) (lf 22817570836) (lf 22817570836)) (node (lf 14093884496544902529118) (lf 8560118003799113007142) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 12684894363) (lf 9060679776) (lf 12684894363) (lf 12684894363)) (node (lf 833265998702641304) (lf 1144039662160953444) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1876069) (lf 1022439173552586808) (lf 1876069) (lf 1876069)) (node (lf 3178789) (lf 1044953873423073340) (lf 3178789) (lf 3178789))) (node (node (lf 55528894341157) (lf 102266124894252) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 1026940568519573594) (lf 125907571876035) (lf 125907571876035)) (node (lf 1663147) (lf 1153002877862707212) (lf 1663147) (lf 1663147)) (lf 3408225))) (node (node (node (lf 1006739467) (lf 819754097153851444) (lf 1006739467) (lf 1006739467)) (node (lf 8707655931444491223180) (lf 8486484157588052852788) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784583) (lf 1022425976594284558) (lf 52232238784583) (lf 52232238784583)) (node (lf 9224480056518695862450) (lf 6936768493214165762080) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1220629) (lf 1026932874152804428) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 8855464076158700388406) (lf 101716973625493) (lf 101716973625493)) (node (lf 1558312547588464666) (lf 1022413883442593828) (lf 1558312547588464666) (lf 1558312547588464666)) (node (lf 141304359002353) (lf 1153024870511509552) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14832607373) (lf 1144039658738401380) (lf 14832607373) (lf 14832607373)) (node (lf 12685107381) (lf 9298086866831360507980) (lf 12685107381) (lf 12685107381)) (node (lf 108203214782563297027211302) (lf 1022425979815510078) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3522869) (lf 120960776175684) (lf 3522869) (lf 3522869))) (node (node (lf 88859811120682653817520134) (lf 927836089292013612) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1035937878814244998) (lf 9372026973210245202010) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16175177901) (lf 140752253452300) (lf 16175177901) (lf 16175177901)) (lf 3391851))))) (node (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 15503515811) (lf 981879284820557868) (lf 15503515811) (lf 15503515811)) (node (lf 5436416071) (lf 1080989262411497568) (lf 5436416071) (lf 5436416071)) (node (lf 16980484269) (lf 1153018271159943182) (lf 16980484269) (lf 16980484269))) (node (node (lf 9597722763) (lf 927840488210939956) (lf 9597722763) (lf 9597722763)) (node (lf 12819243179) (lf 1026919677798645812) (lf 12819243179) (lf 12819243179)) (node (lf 100949364644900102929465358) (lf 1044959917650018318) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8523817079) (lf 7010591498306157215776) (lf 8523817079) (lf 8523817079))) (node (node (lf 12147957909) (lf 1080976069815566412) (lf 12147957909) (lf 12147957909)) (node (lf 9002857885867424759972) (lf 1035927977907241014) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610379350219) (lf 1022425978070679588) (lf 122610379350219) (lf 122610379350219)) (node (lf 17249059056) (lf 972886382974910512) (lf 17249059056) (lf 17249059056))) (node (node (lf 10805797015) (lf 126452763656294) (lf 10805797015) (lf 10805797015)) (node (lf 12685058221) (lf 981896877006602316) (lf 12685058221) (lf 12685058221)) (node (lf 9076870067985174806694) (lf 1044959920871243838) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3309885) (lf 1153035867104346182) (lf 3309885) (lf 3309885)))) (node (node (node (lf 1597579) (lf 3539321) (lf 1597579) (lf 1597579)) (node (lf 12416524455) (lf 9298239971626505338924) (lf 12416524455) (lf 12416524455)) (node (lf 1663051) (lf 9372026978707803340900) (lf 1663051) (lf 1663051)) (node (lf 1958119) (lf 972874286467776532) (lf 1958119) (lf 1958119))) (node (node (lf 1171471) (lf 102266796302390) (lf 1171471) (lf 1171471)) (node (lf 7583703085) (lf 9372026952319524274228) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125265038) (lf 1022439171136667668) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 206716307161144) (lf 999917875270238240) (lf 206716307161144) (lf 206716307161144))) (node (node (lf 12416393367) (lf 1035941173053407310) (lf 12416393367) (lf 12416393367)) (node (lf 101717107957911) (lf 1135019268766662732) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510338139) (lf 1022439172344627238) (lf 6510338139) (lf 6510338139)) (node (lf 3244301) (lf 972881985465204792) (lf 3244301) (lf 3244301))) (node (node (lf 12819030159) (lf 139647037456504) (lf 12819030159) (lf 12819030159)) (node (lf 17114325175) (lf 9298239989218691383372) (lf 17114325175) (lf 17114325175)) (node (lf 1080992019110461640) (lf 140754334302278) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3457357) (lf 122060556402782) (lf 3457357) (lf 3457357)))) (node (node (node (lf 319495) (lf 3539327) (lf 319495) (lf 319495)) (node (lf 1400971) (lf 918836590645182516) (lf 1400971) (lf 1400971)) (node (lf 1679437) (lf 1022399588180606988) (lf 1679437) (lf 1679437)) (node (lf 141303419347121) (lf 1153011674626949142) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 5435957261) (lf 112162669371468) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 918834385984782390) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579089) (lf 140754333909014) (lf 132505178579089) (lf 132505178579089)) (node (lf 141304224719037) (lf 1153030367264423972) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12550627467) (lf 1035947770123173978) (lf 12550627467) (lf 12550627467)) (node (lf 8120639543) (lf 1144034164602814554) (lf 8120639543) (lf 8120639543)) (node (lf 193520556818512) (lf 1022420481854636088) (lf 193520556818512) (lf 193520556818512)) (node (lf 3277079) (lf 972881985733640252) (lf 3277079) (lf 3277079))) (node (node (lf 2617548835) (lf 8043600165833586163756) (lf 2617548835) (lf 2617548835)) (node (lf 13624713411) (lf 9298185947122674466894) (lf 13624713411) (lf 13624713411)) (node (lf 1958125) (lf 127558584336488) (lf 1958125) (lf 1958125)) (lf 3359063))) (node (node (node (lf 1253509) (lf 1035922481221517356) (lf 1253509) (lf 1253509)) (node (lf 103915728511147) (lf 9298077846437966217268) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306155323533) (lf 140752723214348) (lf 130306155323533) (lf 130306155323533)) (node (lf 2007267) (lf 1153018271965249562) (lf 2007267) (lf 2007267))) (node (node (lf 1812127763) (lf 138550948454524) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 8486484158687564480566) (lf 33538661720085) (lf 33538661720085)) (node (lf 188022797156374) (lf 1022421579755667488) (lf 188022797156374) (lf 188022797156374)) (node (lf 141304358953199) (lf 1153035864956862502) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 14832328845) (lf 1035953267547095140) (lf 14832328845) (lf 14832328845)) (node (lf 9224227824150620029082) (lf 131953878564976) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 13134568224772871192612) (lf 1022421581634715708) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3211559) (lf 990900782423916606) (lf 3211559) (lf 3211559))) (node (node (lf 125906229436579) (lf 1135009372222488620) (lf 125906229436579) (lf 125906229436579)) (node (lf 1026930679425286276) (lf 1144034160576036954) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7584194637) (lf 972874285930905612) (lf 7584194637) (lf 7584194637)) (lf 3375461)))) (node (node (node (node (lf 286739) (lf 3359091) (lf 286739) (lf 286739)) (node (lf 2751782949) (lf 94566053838892) (lf 2751782949) (lf 2751782949)) (node (lf 7047094345) (lf 1144040757645852768) (lf 7047094345) (lf 7047094345)) (node (lf 7584211047) (lf 972891878251429902) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476885643) (lf 1026919680013271092) (lf 11476885643) (lf 11476885643)) (node (lf 12819243151) (lf 1135006070466150452) (lf 12819243151) (lf 12819243151)) (node (lf 114912858267791) (lf 1022405086275698708) (lf 114912858267791) (lf 114912858267791)) (node (lf 8523800679) (lf 1153022670414479392) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256632912558071889926) (lf 1135019265344110668) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 9002857885867424645268) (lf 9298239977124063477814) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122610245066907) (lf 1022439172210409508) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260675) (lf 120960776011824) (lf 3260675) (lf 3260675))) (node (node (lf 10805764239) (lf 1135033558995271782) (lf 10805764239) (lf 10805764239)) (node (lf 1135011022429913260) (lf 1080976068271931468) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 66528037642343) (lf 124809066872900) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408193) (lf 140751985492038) (lf 3408193) (lf 3408193)))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637749925) (lf 9372080991117006307372) (lf 15637749925) (lf 15637749925)) (node (lf 6107521091) (lf 1080990362460094566) (lf 6107521091) (lf 6107521091)) (node (lf 1974385) (lf 972880883537641492) (lf 1974385) (lf 1974385))) (node (node (lf 1216014781350232070) (lf 981884783251111990) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 11879686289) (lf 918836590779400246) (lf 11879686289) (lf 11879686289)) (node (lf 62127843434573) (lf 1022405086409916438) (lf 62127843434573) (lf 62127843434573)) (node (lf 1007707) (lf 6789194542823244169252) (lf 1007707) (lf 1007707))) (node (node (lf 12416458905) (lf 113258758340686) (lf 12416458905) (lf 12416458905)) (node (lf 101717107859607) (lf 1026933977221201998) (lf 101717107859607) (lf 101717107859607)) (node (lf 8523620447) (lf 1022418282294476848) (lf 8523620447) (lf 8523620447)) (node (lf 3162383) (lf 1153029269094957112) (lf 3162383) (lf 3162383))) (node (node (lf 855771900466610318) (lf 7527082324569524437036) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 4228358177) (lf 9372081008709192351820) (lf 4228358177) (lf 4228358177)) (node (lf 1080992019110232232) (lf 1044959922079203408) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3457359) (lf 140753059381352) (lf 3457359) (lf 3457359)))) (node (node (node (lf 1368199) (lf 819749699107340332) (lf 1368199) (lf 1368199)) (node (lf 26941055131661) (lf 1026922981702271028) (lf 26941055131661) (lf 26941055131661)) (node (lf 12249124497688531386436) (lf 1022408384273760268) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 132506789224625) (lf 1153022669743390742) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 9731956877) (lf 119859250765914) (lf 9731956877) (lf 9731956877)) (node (lf 12282388643) (lf 918834387595395126) (lf 12282388643) (lf 12282388643)) (node (lf 1080978823360086160) (lf 1022418280818081818) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 9445872513900345131228) (lf 1044953871812460580) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111123) (lf 119855828107354) (lf 14698111123) (lf 14698111123)) (node (lf 8120639513) (lf 12483231840) (lf 8120639513) (lf 8120639513)) (node (lf 827491) (lf 1022431476971077688) (lf 827491) (lf 827491)) (node (lf 3195163) (lf 972885284268572732) (lf 3195163) (lf 3195163))) (node (node (lf 11476967587) (lf 8855256905078282829868) (lf 11476967587) (lf 11476967587)) (node (lf 14161633475) (lf 9371981930616901648462) (lf 14161633475) (lf 14161633475)) (node (lf 1958115) (lf 140752723886174) (lf 1958115) (lf 1958115)) (lf 3359067))) (node (node (node (lf 1384593) (lf 94566926450732) (lf 1384593) (lf 1384593)) (node (lf 97318390243469) (lf 8486430114392524308532) (lf 97318390243469) (lf 97318390243469)) (node (lf 8117504253868195217548) (lf 1022407284896333838) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2023635) (lf 1153035864151556122) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 139650460082302) (lf 14161191059) (lf 14161191059)) (node (lf 101716973740197) (lf 9371927874227233570870) (lf 101716973740197) (lf 101716973740197)) (node (lf 14564262040) (lf 124809066577952) (lf 14564262040) (lf 14564262040)) (node (lf 141304358887615) (lf 7231952435987167510576) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 14832378005) (lf 125353252028516) (lf 14832378005) (lf 14832378005)) (node (lf 1548349) (lf 139650460008568) (lf 1548349) (lf 1548349)) (node (lf 8707908163813707907236) (lf 118759873077308) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375405) (lf 120960776126526) (lf 3375405) (lf 3375405))) (node (node (lf 8412490009117514285188) (lf 918828888426643500) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 56630151028807) (lf 9298185953719744233562) (lf 56630151028807) (lf 56630151028807)) (node (lf 7315693613) (lf 972886380558991372) (lf 7315693613) (lf 7315693613)) (lf 3506533)))) (node (node (node (node (lf 1335429) (lf 3539315) (lf 1335429) (lf 1335429)) (node (lf 3288670245) (lf 8855464070661142249516) (lf 3288670245) (lf 3288670245)) (node (lf 15638012103) (lf 138546787582048) (lf 15638012103) (lf 15638012103)) (node (lf 7449927759) (lf 140751985033230) (lf 7449927759) (lf 7449927759))) (node (node (lf 9887652990688889487364) (lf 1080962875541815348) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 855780697633505422) (lf 1026919679140855860) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 113813078204559) (lf 1022418280415428628) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986798647) (lf 1153024869437767712) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910037) (lf 1144026464598868044) (lf 1677910037) (lf 1677910037)) (node (lf 34638441930775) (lf 9372080996614564446262) (lf 34638441930775) (lf 34638441930775)) (node (lf 9224362949183415074970) (lf 1022418281623388198) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3383707) (lf 1153043562209460272) (lf 3383707) (lf 3383707))) (node (node (lf 14966595727) (lf 131950456012912) (lf 14966595727) (lf 14966595727)) (node (lf 12819325111) (lf 8486529206778466173004) (lf 12819325111) (lf 12819325111)) (node (lf 66528037642341) (lf 1044959921273897028) (lf 66528037642341) (lf 66528037642341)) (node (lf 3260741) (lf 120960776274000) (lf 3260741) (lf 3260741)))) (node (node (node (lf 565253) (lf 3506557) (lf 565253) (lf 565253)) (node (lf 1400875) (lf 8043600170231632674868) (lf 1400875) (lf 1400875)) (node (lf 14698520779) (lf 1144040757646000230) (lf 14698520779) (lf 14698520779)) (node (lf 13577312605488510795824) (lf 1153035863748902932) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1695887) (lf 1035927978913873974) (lf 1695887) (lf 1695887)) (node (lf 132503030833297) (lf 1026922981836488758) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192777) (lf 1022420479572934678) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056379) (lf 7231952429390097743908) (lf 2056379) (lf 2056379))) (node (node (lf 155032951603210) (lf 1135020364855738446) (lf 155032951603210) (lf 155032951603210)) (node (lf 9076653869361651925158) (lf 1135020368278290510) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825364451407) (lf 1022431476434206768) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178773) (lf 120960776077368) (lf 3178773) (lf 3178773))) (node (node (lf 999903581619536014) (lf 8412526040109193527340) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 4094107697) (lf 981897976518230094) (lf 4094107697) (lf 4094107697)) (node (lf 893003) (lf 14765719651) (lf 893003) (lf 893003)) (lf 3260753))) (node (node (node (lf 598033) (lf 918828890909671468) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 1135009372759359540) (lf 33538393350157) (lf 33538393350157)) (node (lf 12249124497688531337228) (lf 1022421578413490188) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 8892402629997261095088) (lf 1153030366324899862) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14026940557) (lf 125356808904804) (lf 14026940557) (lf 14026940557)) (node (lf 1482805) (lf 927841585239539766) (lf 1482805) (lf 1482805)) (node (lf 119860928987282) (lf 1022425977399590938) (lf 119860928987282) (lf 119860928987282)) (node (lf 9335178535360133824700) (lf 6789194543922755797030) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 120409073868947) (lf 131950321729632) (lf 120409073868947) (lf 120409073868947)) (node (lf 833265998702641304) (lf 1080989267377651812) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1892579) (lf 120958627897400) (lf 1892579) (lf 1892579)) (node (lf 3211553) (lf 1153035866433257532) (lf 3211553) (lf 3211553))) (node (node (lf 1351717) (lf 918836590108311596) (lf 1351717) (lf 1351717)) (node (lf 6778593349) (lf 1135020364117508174) (lf 6778593349) (lf 6778593349)) (node (lf 1859787) (lf 972855594232954892) (lf 1859787) (lf 1859787)) (lf 3490139))) (node (node (node (lf 1646761) (lf 1144008872278605868) (lf 1646761) (lf 1646761)) (node (lf 130304812884133) (lf 9371873829932193398836) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898083468) (lf 1022420479036063758) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1859795) (lf 7305658338692754096160) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 981896878013235276) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447589) (lf 1135007169977778230) (lf 103916265447589) (lf 103916265447589)) (node (lf 14564262040) (lf 140752723378208) (lf 14564262040) (lf 14564262040)) (node (lf 9445881521099733975230) (lf 1153022671488221232) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 12684796045) (lf 1144039658134208517) (lf 12684796045) (lf 12684796045)) (node (lf 68723570810925) (lf 8412643151291691417676) (lf 68723570810925) (lf 68723570810925)) (node (lf 57731273252903) (lf 1044959920737026108) (lf 57731273252903) (lf 57731273252903)) (node (lf 3391797) (lf 140752253861950) (lf 3391797) (lf 3391797))) (node (node (lf 1368103) (lf 9371864818334892130348) (lf 1368103) (lf 1368103)) (node (lf 127007486173379) (lf 9371981937213971415130) (lf 127007486173379) (lf 127007486173379)) (node (lf 16175177957) (lf 120960775716876) (lf 16175177957) (lf 16175177957)) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3424633) (lf 1335431) (lf 1335431)) (node (lf 7046832169) (lf 8855473077860397006892) (lf 7046832169) (lf 7046832169)) (node (lf 14564335817) (lf 1035953266674679908) (lf 14564335817) (lf 14564335817)) (node (lf 16175194319) (lf 1153003977911222292) (lf 16175194319) (lf 16175194319))) (node (node (lf 13758472331) (lf 1135006071070359604) (lf 13758472331) (lf 13758472331)) (node (lf 1071961176731336846) (lf 1035926878395613236) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 8781650092566125297862) (lf 1022425976996937748) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16577781943) (lf 1153030366995988512) (lf 16577781943) (lf 16577781943))) (node (node (lf 3825410069) (lf 113258758144078) (lf 3825410069) (lf 3825410069)) (node (lf 93696104730989123407855654) (lf 1026932877709574220) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16980353243) (lf 1022425978204897318) (lf 16980353243) (lf 16980353243)) (node (lf 3260681) (lf 972880885953560632) (lf 3260681) (lf 3260681))) (node (node (lf 14966546583) (lf 1144046255808168048) (lf 14966546583) (lf 14966546583)) (node (lf 17114325179) (lf 8855473095452583051340) (lf 17114325179) (lf 17114325179)) (node (lf 132506789404901) (lf 124809335324742) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342663) (lf 140752254009424) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 12550774955) (lf 8855256909476329340980) (lf 12550774955) (lf 12550774955)) (node (lf 13893197963) (lf 9372081028500401651824) (lf 13893197963) (lf 13893197963)) (node (lf 141303419363537) (lf 140752253517844) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3288473615) (lf 1135007170581987382) (lf 3288473615) (lf 3288473615)) (node (lf 3557187619) (lf 1135009372893577270) (lf 3557187619) (lf 3557187619)) (node (lf 114912858317001) (lf 124809066496022) (lf 114912858317001) (lf 114912858317001)) (node (lf 208915598884924) (lf 1153022670682914852) (lf 208915598884924) (lf 208915598884924))) (node (node (lf 1532059) (lf 119855827910746) (lf 1532059) (lf 1532059)) (node (lf 9076653868811560468630) (lf 1035947773545726042) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17114587355) (lf 1044959919931719728) (lf 17114587355) (lf 17114587355)) (node (lf 3293461) (lf 1044956072177893432) (lf 3293461) (lf 3293461))) (node (node (lf 6509830161) (lf 9371756731943835041836) (lf 6509830161) (lf 6509830161)) (node (lf 1441185969646010416) (lf 1135020364117311566) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 909355) (lf 17181638755) (lf 909355) (lf 909355)) (lf 3424597))) (node (node (node (lf 1253511) (lf 981879285827190828) (lf 1253511) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 918833286473154612) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 112713566560397) (lf 124809066414092) (lf 112713566560397) (lf 112713566560397)) (node (lf 974899) (lf 140752253534230) (lf 974899) (lf 974899))) (node (node (lf 7674638256168252850316) (lf 131953878687856) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 29140480991253) (lf 9298086854736732602422) (lf 29140480991253) (lf 29140480991253)) (node (lf 22817570836) (lf 1022413883174158368) (lf 22817570836) (lf 22817570836)) (node (lf 14093884496544902529086) (lf 1153022670817132582) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 14832378011) (lf 138547525812320) (lf 14832378011) (lf 14832378011)) (node (lf 101717040758936) (lf 1080990366889279590) (lf 101717040758936) (lf 101717040758936)) (node (lf 59930430971973) (lf 1044959920468590648) (lf 59930430971973) (lf 59930430971973)) (node (lf 3195173) (lf 140751985410108) (lf 3195173) (lf 3195173))) (node (node (lf 88253503491431971867082756) (lf 1026922981165400108) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311491) (lf 1035947767908532314) (lf 125907840311491) (lf 125907840311491)) (node (lf 9224444023323630321834) (lf 1153003977374351372) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3440993))) (node (node (node (lf 1812045835) (lf 819754097288069172) (lf 1812045835) (lf 1812045835)) (node (lf 8707709976289488486540) (lf 8855419039062914973748) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 44535523106831) (lf 1022431474152505358) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549861) (lf 7010555469509138186272) (lf 16980549861) (lf 16980549861))) (node (node (lf 3556941843) (lf 1035940071326973957) (lf 3556941843) (lf 3556941843)) (node (lf 134702591025317) (lf 1026920778652483638) (lf 134702591025317) (lf 134702591025317)) (node (lf 12765696389844702937114) (lf 1022418281489170468) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304291885296) (lf 972881984928333872) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 846764701211852940) (lf 1080990361923141637) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 139100906021045) (lf 9371873843126332932172) (lf 139100906021045) (lf 139100906021045)) (node (lf 135805324288167) (lf 1022431477373730878) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359031) (lf 1044953873959944260) (lf 3359031) (lf 3359031))) (node (node (lf 10847144912192706764806) (lf 9371873825534146887724) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1035941177416278150) (lf 1135026961187274842) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16980484325) (lf 1153002877996924942) (lf 16980484325) (lf 16980484325)) (lf 3457387))))))
set_option maxRecDepth 524288 in
private def p35195 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x420635b907f87420db43389078a0fb1adc814c2cd205141ee290847289e31adc166839906cd13b6276807509e1407635b83a10df52f2e35b839d06d9055e1228bcb02ae2aac29286b707421bec338901c9797055c55585250d6e174c3148a730a662a040aa83a117960db283cc6b7074218ac37d41578d6e0e740ab901ca0e71f3c38b88030c6d1dbe3b7826082af227444d82d305aa41cc0ab9075150214dc53950738cf641ca83bc61f0bbd41ce29286b70a6a41cc28c8a80a0eb10fc21d802ea0e714d40aa8a80a0e31ab435d906fa0321b7e356868f0c2a1b7a836c433208541ae2f886c282af10f453984410886177435b889d1136055c01782d506da2a3429883a1155541a637e86f4a0cf0e7c37a5065874a1bd2831c229044615b2830c5fd056209ea3ebc7130fad417e2f8905d8a6e1ab435d882d0e2e1f3c7f3505b90621f4282cc44320ad055e048815720af11040174439887210d4017450b884e1ab409a850b150214dc27f90558dba133626687d0a0a70a9c31a5051a05a2102827c5590ab600ba826c6910a721b72825c8350f4f202c3d350498c6a411e417883110091c2e385872f015541167e18802a08718247ff50418d5a40fe41d8717105a1aea81ec6ad0dbd40ee1538636a0731adc1ce8245203940de2aa867f0bfe15b281ac6b7203940ce05b8245073a0a72818c2450539406680c883aa05f18b4539502d90421fda1adc35b0b8915f61f8857c8f9b1fe440587cca05717143ea880b0ffd40a61cc8364a04f028c14046dd8d5a1b72812c4ab0c65408e27d845320431f3c41e87a0a03f0b3480ec13f06d9406e3e79019907a20b280bc0e9021140563138fea8e3f200438f501385a219f407a8338a0230f141fd500f807a088c0e681f0861f0cac1ab4305860a19ac187500d90561d5a076c0ef01da19f2805c2c706c9402616283389f6f1a7c7db5007807604ac03c5005839a07ba801c051079610cc1fc4495844a088c13d43ff892a40041ff83fd091a0f1423650018822104c2364495892a3ed27ffc6b7047e177a7fac23b1fe93ff6027822700f13fee11d86091ff310dc2ef4ff78c9613427fac62705353fce028841700f13fc613882b89fdf05640ae830c9fdb05ac0b8830c8ebf20ac3af4017809e005a7f5c223009e073410540178416005c03c4fe5847e0a040b3836a9fbf1ac42ff867f0da13f7621080789fa701b42774fbf8c5a12a27dcc14f02a600ba618cfdb0a8d30be41e87da899b1c4441f44c9899201c42664bf3895a10a42294bcb8cf614624c1cfb90a311e4e11d80b705391b062a785ef1fa51436619850d105a20bc38b87110f561f3c41d87dd0a5e1ab43608b9f0f262fcc7f38feb13062f2a3c9c6b50a3a30ba360cfdd0a5e1ab43608fc517e605044c18bcb0c3212b4371854b090e0e440dd80a703691b06215842917e62f2c0a089828a1b1b046188c330a1a1ab43c986bb0be22e7a50fc2c706191e4e05186090d7e1aec1b785eb183a0dcc54e81eb050208fc5af46c1986614343588607071a1b0433f8c1d0f261c1c36a47938a421e4c5cf87fd8f9e0f6438b87bb09b11b06286838d0c0e1ac438386d08a1b287c3608c310ffa1c5c3ed87bb186614bc7df8bf30a3e05043588fdf0a7a2f2c2868517086e3f445cf450d8d62147c7ef850d0a8e12ac2568b9f0c0a11b47f1c3d309b13f7e28a8437087a2e7c7e88bca985f05043568fe30a5e30bc28a4fbf943e1b046188c330d5a14ac7f28fdf0f261f44388883f1f7e0e44370869307462c127dfc7930fa21c4441f86b11f7e2d7a2b5c5550ad53f7e50f86c118623f943588b5f027e3f7c1c88fe986ce0da433585cd0dad3f7e3608c311fca3f7c1ce8f489fbf1b046188fe50d621c1c1b886d30d022a727dfc6ad1f7e3fa27b1c1d705460972360c5f318661ff438b882d0d5a1b023fecc330f9e20ec7ef8fdd0a5e1ff47b14fe9827e0d9a7b1cc310e0a0dd47b149839fba14bc35689830d221b747ec860d17e61ad421e80b70a32129425484d308260ff23fecc331fba1ab47f48bcb0c321b8c1c88feb0e0a37445af8fbf0ff93fa63488fe89fd704d40a084fd17e53fa67ee86ad0dc20e4405b8fd917e61ad40a0843d036a05d428a4fd98d5a3f627eec6ad0a4a3f8c7ee8bf29fcf1ab421684fa9fc71494356853d17961a447f14fdf9fbe3f961c28b5e9fbf30cc3e787930d6220ec7ef8bf302823f9c36b86691fca14942894fe78d62172c2e68fbd16bd3f9635886ad0cd2145c617cc2f087a1a1c5e58fe38c321b727f0c6b10c0a10dc36b86690a2d3f7e41d87cf18661ab42958fdd985e1a1c7ecc6dd0b7a13ea3c9c6ad0a3e2fcc2958fd88e2b1c543c94fdb9f861f6a7ecc51f0a422fcc5cf842b09f53f5e2f983770d793f5635686e30b661af27e9c1dd0acd3f4625685469f9f10742d74fcd8d5a1f3c3e887170e2220b441f86bb0b661b727e5c23f06d11ff6122836c86b720c43fe435986b601cc1ac4fc98d163f1e1a686a69f8b1abc27d478d8f1a3f0e41e883a9f8317cc360c3750d813efe1668b050d260b4c4c186e10dba0e4430686191796091405b82a1053a08941054fbd8a2e19ec1b54fbb8a2e3ee626984d5005d3ede2ab86270412161a7dac3cb08013ece34e86fa9f6314b421483f1090916a603680730571169e2d380770b51) (ReplayFast.packedGroup 6 0xf40f745158d6a1452289c6b50a250db635b836c8a331ad428c45118d6a144228bc6b50a2d3f8628d8fe08da71ac436941d58ab607521e8c55907a1161e2ab85868227013408940a580720292084c03b021115b62aa856c8ae315542b845858aae16122c1c5570b0516062ab858083db00f40f641f5807a07d20f8c03d03e107ce01e81f287cb00fc1f243e3807e0f8a1f4c03f07d10f9e01f83e687d700fc1f543658d6e0d921b3c6b706cd0da635b836886d71adc1b54fd78d563f5a2b7c5550add15ce2aa85728daf1ac436b46d58d621b52368c6b10da11b3e35886cea27b1aac89e5131807a44c288ec5fd2239435635a90d4a28f0ff42ac83cd0cf9451633e80fb228717642eb8093209d3a5e74b8f23077a3bf28a0c3cf088a008c26b513f8c2a15ea89ec6af168909762f781dd04b944ee21484ad090d44e62978539177d43ee013843f21f502ce21f80b3012544de20a841b07a144d60998356a267187c21984a4a263018400f81f0a25f0134027833e905f187c26086588e231c44417512d8bd642ba895c5eb0d7b1aac35e477190161dc2894c393109d449e2168fc4a24b00ec01e8c991a020b946a351238e9a04da35fc6ab0d7d448613385dea23f0e6c88944fd8a6a13f23d7c80b0f5d41be355906f0d791fb60ee85ef0a9e0dc415e83430aca1dee17487ed10161dea88ec039007a0ac411d827ca2370af41a1831ea23307746805117841e34a2144c289051e0db2880c05b2202026a88ac621048a0e5c15051138c3a1bd2888c61b0b051f3e3e7883d0fb6151a887d021089d1fde3fb88210f59443640587ec8e17010c38540ad808602b2885c6150af11c7640c871d00b543ae875805aa1db016c87681dea21317ac2a7830b0612075c1b785650d7a441e3f588211065441609380788e8320a43a051038ff21f526d3c12f1b4d204641888110cc143d60e090f50e891ce64158738a203375438d50ff8a4e14d42998bc0a1fb14e45d8500d8a5a2eea392d00d0e4943ee1fe84a8a1f3012c027829a8f0320843c048139042204c330477790621dda87bc7550e5f20a439750f590321d62879c393157d1f3634a84e50f9a15e26eac82b0e49369e06c80789a5b375469685771b4d43c606d8078a1df016c0f090ed8ebe1c6a875c71d10321ed2874c2b700f1439e02582a0a1cb25e44be8078a1c7034c03c478d8f1a0efa870c13300f1437e15890dd8c420a72841d0831f89436e35a8629087a1bec337851090771ad428a85130ba620ea86cd0d50a2e177c26a84d30482435e11e802ea1a704fc7e5c3811f95433e16a82d30871419e359862b20cd430e359869b0c461bd2617cc2f0f9d42de85b86f48f9720843e550938a6a42423fcc80b0ff14106297902f89da3eb2814c3d909b13f563ee8548948318d41518298907719bc37d44fb8a4e13ea3e8c0dd09a21eae03b82b88e2f1e8c388c8310fb915f641e87aa8a1715442be415782ae29cc30c850b0fa21c4441f909282af142c3e88711107e1f3c38b882d219a2aa412286ad02ae1adc849883b0fc63f54520836f205120ee1c88393148202dc861450b8d5a055c41d90930b7a142c27d8a808a1720ec849861914e614f4285483b9076178486690411551407e34786150db920ee8668aa9048a1adc867883b0aaa155c33c8a97153e0db42f5839120e120ee356901f06de20ec54081570d6e091481784fa9077433455482450d5a1adc869909310761c5c41686bea1ab175c33b8516a1a7183430c85df087a29ca868c3f10af1407e80f90cf848a055c35b889d1136050c0a581471502413c867501f848a055c35b889d11360dac33c901f20b2433c540501f82ae1ab412286b706d20e5c52083910fc60dac33c883b0e2e20b48668aa90d5a4344540851d203d434612281570d6e433e7e2902f884e10b481785dea19b0e14865c13f2193091435b839d06d1431e2d490c584620d82861c60d0c2a0a841048a9ea183130425150bf886611b285ec4ab0b12194a82cc6b71f760dac7de82d305aa416285dc5f90e0d1d36414874c8e3f1c7c02d4fbb8d6e1774124824b1f7542e62fd8652a16f19c41b247ff8c221b722e2c7ff0b8942d630e86f2a16717f421e9076a163188414c50af905a1b0a856c6ab0d221b8282bc6b70cf60b4c16a90570a3142ae35b85130cf60db2854c711105d429e2578636a07f1abc2f8903ea14b09142ef507f8d6e091483f50a388563f12840c24521014286219909f816e1292278c13f09e1427635b8245073e18ac1b286710df5426e122838121331824051827ea12f20f43e750958d5e13f2849c15721231a4436e508f87360d62371c6ad0dc5423630c86e29fd31adc7f4508b8c3a1be2844c82f10621e3a843cc2f0f55421630f8ffe8fc71a4c37044ff8d5620ec41f87170e2220b43e884fe8e271c4c3f144ff89fe420e2db86baa03f29942f886ba8a17420c2ee839d203e142c3819081827e4202285c3850bba174c2e586b7113a226c1b4907d06ca0534520866b0ce20b4c36b901d20ea2aac53986930c32142a80fc39d2106174c35b86f9155617740ab8f790726407c52050838d6e091409f9081210642141ce836d06d219e42ef86cb0e0542161ce90811556055c35b9084a107420455581570d6e420c1ce908586da0b3452083931ef1420e84086210e0d)) (q (ReplayFast.packedGroup 6 0x914833867106d948ae166839b245248aa923c2cd07360d9a922c5ed241d490e1cb9241848a0db291fc54f102548f62158454a4771a1c37051e9873e47a291cc2cd072e480291bc209067d48d62a487b70fb548ce1a182bd064148061229200a46308fc1c08364a45f211441b86e30b661aea916cb33095a2c8a915c69d07361bd2914c5d506d9489e30386d0a44b0b3433e52238d0e481a50fc681143d488621185b0a43f07742b2521d857a204a8f5c6810da120868f588210da1202e34e862b1015486e11d827ea43308ec14e52178d0619f290ac23b0bbd484e0ee82e8a42317ac2f98a16a41f0f642b3520d83d60c328e3c37d058e471a4c1c1eb1305482e1be900aa3f30df48fc5209a0ea177a8afc68322bd481e35d90190dc14816341856aa40717047e2520186da05a41b251ff810e00ba8fec5f122b547ee0f5856ca3f30b1c1b351f78f7e1a9a8fac71b105947ce38e8732a3e301dc03984f6a3df0af452951ed8bba09fa330c77d0cc120862e385cd104147ae331866b0dea17541b251e98c56091441051e78b761b728f2c12f06bd478e03684d0a3c30b1c1845177870245da13bc2770bbd477e39c8718a3bb07ac3018572a3b716dc35d51d986fe1b5a8ebc437235947560a591caa3a7181c1c686d6a3a318b42ef51cf86821a9a8e6c6910dc23f6c2a451cb886e147428b51c9858e19f2388c6bf0e2215228e3c24506d50b6e3dc87bf1026136c16d86a6a38b103c11090eba1d612ea8e1c6871f99470641f90a90d7546fe2f586baa37b148436b51bb870a3fa28dcc23f201546de34891b5a36215228d9c3c907c546b630480a308e53f364188fcd1f8a20fc8d651b18fba1f6c8548fc3235f1aec2d986dc9fb33f0c7ec51ad8b7a1b728d5c3d90bda13643e087bb221a1edc2b184e5235316241f68580a34f1f5c84a51a5a0321af28d1c6270b0146860e881eca33f0d3479e519d878a0fe28cdd11f095a466686c8836a32f17b48c5c3d909b2113c3d387c0a2d31a2c8b48fc507da1f4c8c58580a32b188c34d8415084616028c9c6230d36161c2c082290b613a7e7518e9f08fe380a8c8d05b1f89463e2ff867f0d9d463641486a30f8f1f1c40d518b8f7e46262c486a287c318041f0856aa30f204441f5185848a0a828c1c7d70e4145562ff9154a3030f648b0517fa15220728bec13309ed45ee11a85aaa2f316343525177847e0daa8bac2350b5d3f564188fd4a2e70df41b5517190622074353516f84620d5a8b6c05b0eca07e28b5c29d053e090c10551699f8a459e27287cb0fa545961228364a2c71634813c5ed204d458683490a2a2bf07ac183515d907e416c851515ba0361af28acc5f30d79205611082131029455e28e846c9063416c8548830a2ab19fc2b551538b961b3a8a8c42b09f5453e31586f8985f30bc2a4514d8ac6452e26c913f8f861fba88fc5f10d75205e2568816a21717c48519109a0361aea880c7af0fa943ee29086050da943663898546a1a3181429086cea16f08ac0fa5083846616aa834c4d920cb1ee43e9502787b2158a811c6290de51eb63d68ff18f961392250c5d309413f9e1e283fc9fcb16343514fc1806244027dec6ab22113ec635a90d89b4f1abc81149838d6e3f9241ec01b21f51f362a887cc90631aac841482b8d6a260a414c69521a1208635990b687ff01441ff481f8d6e3ef240cc5371fcd205e30b8fb0902b154489f480f8d66447a405c6b320c90a2635b82889013154488548018462369a27ec6ad09f913ee35784fa8ff71aac7e0430f824e0c3a3f9c609204d1fae35990688fc71ab43f147e981aa3fc22b1c54f0ac5040e01981028af315442bc41e1806a07820f1c03503c5077e01a81de87b700dc1ed40978062025a04cc0310131026e018809a821f011408740a9808602a2055c043015502be02180ae83f7011c0fd41fd808e07f20fcc04703f10806023820083ff011c0ff43f380920fca370c6ad0dc115ee2a8857a8f4720c43d147bd90621ef23f2c8310fd11c6e41e871a839720f40e547c7907a1fca3dbc83d0f8d1dfe41e877e80232004008479790021e5a3b0c8010ec11ca640087288e6b200439a479590021eda386c8190e191da640c87688e8b20643a2473b90321cea3bec7950ef91dce3ca87728f871f943e147a98fca1ea22e2c80b0b891f6640588088f7f208440f477990421de23dcc8210f7d1e7e41087ea8f171e2c3dc47878f161e7a3bac7d90ff51db63ec87868ed71f643ba47658fb21daa3b1c7d90ec51d3e415874e8eb720a43b24661902e1982390c8150cc11c6e407866084731db411c41cb8eb6072a02dc72100b51c6638d805a8e1f1c6402d40118e1e0042386c70d002145261ec85ed08aa025414081d70acd4236356908c8d771aac35d46e58d5a1b92281c6af0a05140635785008acb153c2b245678a9e159a89bc559226d444e3599112a223155c8885133898244ca417c5fb105d3f2e35b8fcaa1a71adc86950df8476437a845c6b3211542d635990b4a1b714ec86d50638aaa418a80bc03b202d40460289010a06718b4819504d8c324132805c6b72015401611190048417013c10543fd80a20ff2200c05108010fee02883fa87f301441fc4fb580a23ed237bc6b30ded1bd635986f48df31acc37c46f38d661bca37dc6b30df53ece3598fb283df) (q (ReplayFast.packedGroup 6 0x31c29dfc6310555345668a8d3f042234a268ac21f042a34529dec41524b14eee6778da90a8a36ea9dcc64f22f54ede037806d06c14ed603a807706c14ece2c58aa2a7632a542c68a9ca75f02ec38f47258e4a07029d6c34714714eae2aa8557046a16b403a8360a71b15542ad938c981b4ea4602859718194ea62c6858f180d4e9e2b08ce8a74b01240228cbaa7471bc438353a1869a29829cfc5550ab608bc0f8514d8bda0f648a6539d8a4e42529cdc5550ab20f9a92cc55724b1118e231841907c94e1e01d9386a73319b433c83a306714e5e6888ca905ca357a9cacd5f077a34fa9c9ccff0ac235329c8ccf11ab20ef469d538f81ae132a0a9c75b0e1d053e0a9814f209d4e3611681f0a1fb1b6487f90fca71733dc6b183bd1a814e261588654a70f03ac044904ea16b1bf485a53858842193c9c1c0dd099d4e061c6937f8cfe1b5a9bec6290a823eca9bdc6110d0e40f28fdc68323f54de62978b3aa6ef171c2e6829ca6eb403c9b093738c0615aa9b8c12902254dbe1e283e6a6db04a49b5c41509e54da621e84a4a6cf049408953658eae1ce40815363844e082a80bc123202d4d860e681eca6bf0b4c1248364a6bb15cc117856aa6b718041ef8572a6b31824140535781aa037423850598296147482c53558c9219042ef5353809a012c0dc535182aa415c9a7c155269a0db282bc67b20ad4d362ee8249049620aa9a5c3930fc60d1c9a4d1f710814d1e1cd8fb2a68b08d40978360a68714dc7e653418d2640f296ad2d510354cfe21b8510a67b08b40fa533b8e6a1d4a99cc37f23d54cde40d86a6a66b1524345933387721a9a998c6911f9947f68fe90a2a65f469436e532d83ba198232ec3b30d4d196e32e85c70cb520a62a888288a1f19ec282850f1f760db2995c6bb2036449a994c6290a824072993c7cf224d4c963fd904720a54c8e34593218d764c7e8bf86a2a63b0af434c871aa6374c14319518d8c2615442c7918ca0af14642219056a63342a435e53178b2e1a8a912c6b724494c5642087bf0d454c4e7e1901ea6231bf436852e18bde0d340ee92e0a61f4b742b2530d8b16183c829530ba5ba1a8a3e3c6a30f8e15e2984c2cb01da0c32983c6a5260b1efc4035303859a0d92829c5e920a54c062cf861b0ca54bfe935903c8cc34a4415e8660a5fb44343ea52fb88aa4be63d487eea5ef08bc0fa52f5883a0faa979c2bd0e354bc61e9844ea5df456c89352ed8d661a74975c2c50cf94ba63d4880ca5cf0a9c1df52d385464b4a972c671060d4b5e96b88428fcb1f94402528ba5162102971c59725c3159496e86a4a5bf165c2b152dd8fca207296dcfc320794b66165810506114b5e3ec8634a5ab3f0c36e52d383ae09ea968c13f22ed47ee30191faa08b4114319450d8a1a3032928c4c909a2034c254500387fa0fe4801925081e703d4079867c8f0f10cc31692c088ef189c14c446f8f0e1c3a235c4770b9611ba230c46b08c2177a967c2d304920daa966c57703f54b2e0938227065e0d723c3c741021d1dae2e685dd08e51d2e3418572894f1e1c3a544a18942129a2ccc6230df50aae02d876b0555164610a8047006a071c2c881fb0eb61d74387859903c14b2603b926ca58f037426852c581ae133a8ebc51d23ad4b0e2e385d308e54b063049214a57f04c427a514f8752453a95ece3721df03949504591806a16442c590eea57701dc03784ce8e17020438550498bca412295cc4090e394ade2f292b586e61af2959c69f0c4e08242c152b18b96177413d44678c0e116e34086d6867b116c23385de866b0cf43388334a44308d491052af8c5a1292800c0cf200103de07b867c83a307440f852ad8206002c04b52ab86620c9c33e52a98ad20f9a39fc7630e7d4a9e18c81c703f94a8e03e92a2a54b375439852a381561cc46ea8098a54301fc04b81390e9a1c8a94fc6790cda0cea94ec43d0a7a146294dc22b03e1412682486baa53341d4928529786124a561869293845a07ba948c2bd06860ba2947c37113cd400604380a485270a4c350c6b10d661c0a149c4c10c3e17ec21986a1094a4004149528d89b21ef440e528b8f7e1a92944c53523854a1e4ee837516a14a16345852709c93a567ad8f550a8a3a52941c5b3207949d635392698e36206a930d1070ac51a86260861f0bf61a8432b86f1200210cc93486b10e051a8621985fb0982187c11a81ad0946105c35084c10866187c0d684a3082e1bc42fd83f70b3e49d4930528181ce043a93fc12b05f20d8293dc745021d400621984c10c3e155c2aa9001046a16b420b927aa00313042fd861f0cae0a3c30f84c10bf6155c21984a3094a49643789275200149f6095830ca4f7128c93cc1ad093d49de6ce8d230aee36f2350c6a10b5949d62908702a4e70cac093835ea4e327941ba8b6ca4df1a3c36f90511011497e07d802e85270a4c2ef46a188661bc4381867f24de0d647f386a10ae60bbc92f526f865a0c8c92f526d80ea0d7a7f3c4111fcd49ae3df8840a4d30a1c2ef5267838e077a932c0ab010232b2931c26f03dd49861f3846ca4bf1ac402891471fce1b14236525d86ea0dcc4d6525b807e00e423852598ab20ff292bc8410f9613a292ac66b06d5490e1669242a4a7040c39c8742a4a318942ef524f8ef20baa926c2cd067148d691a84e8a49709149055249873e) (ReplayFast.packedGroup 6 0x1602a24cfc32099511e09c874d0e6d51161f1941f078e127aa21cdd5283151062fb856ca87f1c7439980a881f30fe4a0983fc81ef03e407b543d80fa02ec04c543b80ee13daa1cc6010ad950de0e381f8802b007400a812d286b107c03c5433882a01e2a06c081281950c603f80310196046402291230e1d4ea69d4850ca85f0cbc1af47258e4a0262a16c2d706b150ae31784c8a85315dc0ff5427882a4afa141c23b04f509e613c85cd05054d969b281c0a84b10741f3537383da4dcc0f85423884613caa10c07d0151485e1629216a83f0f1420883e2a83b106c277541b818e112c04c541980fe0262a0bc07d017602aa196c13306bd0c8e19683230cf94ae631486f885ff012495c40138026006c03c42ef85fe0bbc33e52ad9baa4ab27fbc4211fed505611a85ac8603042417883010cf9504e3128582a823107c09484eea81f120405552a9883a4aa29b0c22326c1503623f80aaa8170f0c2bb83f2a813107c26854078c521beaa02c68b0d4e206c3db84eaa8071a4c1c983430f1a40f2233c38908cd50061e483e88b7314f4288426581ca0b94081425b84b616e413253ff805a00a41f38075021143d608c80e721ea043a9fec0711fa54fee10781c703c54fe611a822d0ad94fde26784cb0bf611d27eec0dd1fb94fd604080a8a7e71a0433f81f0a7e34fac1d98d66a7df0ed41d78d30a7db4fb469883bd1a8d4fb61dc83bb1a5d4fae1dc83af1a954f9e045904e9937176464d53e5809a013c94f53e18162024a648cc9119fe351c1738c96a72702f463f4ca19f861b8264dc28127a609fa63cc28f2285001663c800509da33ba64ac06300be13da63cc6070cce0e3436b85d927b21b4433685cf0cee19e4358815f02e605bc140827f04564f4c63c8308991b0b8c08f810298f3479415883a30e0e44bc37d8193032e451260ec11701c6043a604c66d0cf20cfc8978111228511363368679032a063c19f40058aaa181c333838d0dae14842ac83e90a3e17649ec86d10aae093464a93db27260a0411593d3000a058c17e8105089a35dc6688d6918aa351c01b840d01864f5c09082210e4e1c7402380411a320a348a1444d8c0e0e342ec9393050232549e986670da21b5c290851f0456001417e85550ab20fa422683b91a9911361d7824d071a32542ab85550c0e199c36893db0bb24e4c140822b27a61b5c290851f000a058c17e859b056211325cfc727037a1c722cdc3b91abd113601b85550aae2e7c20683b918a6333c6a580c300fe0a2c04b8d170e4e011c10a871d037a301c602858f1811001616b85570aaa4f6c0dd855907d219e4333824d02fe4f14184813527c20ac438393e7000a316420683af18ae0a2c9f280bd051e310a002c7070aaa15641f493c5000a327422683af1935113620680c324e60a2c6468c93008a046410a8fc108963284963841f194500160618135054615542ac83e90aae047400287271baa1cec081800701c60ebc60e8b9f081a11342cd8718983b35ec9398cb8800b04740618135054615542ac83e9012e0014005807d02061cf41d78c79183a4fa61478c7a983b15542ab8b9f081a113438f859b8b2a166c60e4c798cda173c37d81a318f14f9e33685cf18ca365c65480c327ce026c04b844b00fa36bc64384c909260a3c37d53e7823a1c9c39d810301c60ebc66192731b0d4f966228c4f023a011c10a871f0e7a040c1d780e318ae49cc62353e18aae15549ed8d7718aa0ac42aa855907d235a41518557173e11349f08b97089635b46b8841f258d4f862aa855907d235a45cf858f1732112c6b88d6d026641ce20f84f6889b2e7c2aa8557183e2fb45cd8c250c1e10ac280844b089a41ca9efc7d90fa92e7e2ab8b9f07b22e949e8c58b17412e7e2cb858d07b22e7a9c9c5570aaa181c333838d0da232549ed86d70a4215641f485d927b219e40b3809d02f209bc18693d127c24f7c9c98c91077235dc6b493e30ac234029f1c5550aae2a5a9c9c5550aae351c6af8cff27260b9c54bca93152e163c54a53e19932199c33c830d27be0ee464b53df8cee19e4118836100be049c07d904ea7a30e3464a826f0bb241829e6d3cd1b2e102c6d75117a7a2445c68853dd85ce499a9edc64d0b4d32562aa86070cce0e3436b85210ab20fa42ec93d90b9e19dc33c855704fe09ec0b3809d02f24f7c64a939f045e0c242d6806300ea413c1af80fb06560a62656c11d194532569ed93dd192a04742768ca2992b32b41dd8c94995b32b403b8073045a13dc6a94cad8cee19e42aa855b0cce07c416b830927c203ec827805f27c603940718caca7c7040c39b874107760d7c6598311021d4f861dd83af24e634ca9efc5d927b219dc33c85550aae156c333804f092a082c807904f06120cbc07d53dda78a155c2ad8d771a62351c6688c991ad2087c064822d271a0474072840d05ae040c39e871f008e011468c8cb7065e082a9edc6790aaa156c3338341061207c403b807309ee0ee46b853d9807a00e414053d781864f5603f8096a7a715542ad929aa767065c1504a9fa7662a7a648d3d319320b8464853d385c60b94680527d86b249f41af53d18436085467d53cf806e00d468253cd881e10346c650ed838e43b29e5d26b0dbd4f2606180cb18b94ab639c92aca78f11a41f453c5806600dc64e53c385fa4e329e0c0470086)))) (q (q (ReplayFast.packedGroup 6 0xf648a592deab071f0c26c558187b24b7c89f84deaaff12bc31947e58c26165c2f183d9095e4b7c3f28632aafb08ec84c557b8b125242abcc3a90b3155de307858f29ed55d634a8812aae7154434494f283cb0b240f255718c461a6c2c1556f846e1712ab6d35b2ac955ae9ad9216aad310b428041e5847a0792ab3c5cb0bba0a0222fc23b2aca182411d855523ba07ac22f55658aaa180c8ee95352ab1558e01e803904f155861ec94d325ba4b7aaafc62b2abb0e947d955578e96555c2b65217a3ba47ec90b83c92aad556e34584e8aab347748fd9557883a0f8aaaac43308e54836341920caa730f64a9c5553873a492a7fcc5fb1ff15546346921caa9f3514330554d8852115206ac0d50149552e2fb874a878f0f1c2225549873e434aaa3c37b2371429e30990a6aa8b01bc036835eaa87163c31a54f1a9e22aa41a18b12a9e30d1ca785451873e51429a6d34d20ae0daaaa0c5130a2a19ec2ee836aaa7f0db42ea85dd0df619bc28c5241873e4902a9bc3d92a6e54eaa9ed10d0f4e4522971c5e325c554ee21585009e3301f404b92a5282d3a1e78c8eed07763a1aa9cc5e30b2e4b7c3f28634aa6f4bf42b35535878e177aa99c5c70ba611b2a98c3c707d154be118835eaa5b35140eb8660aa57178c2cb83d90856158c97e850083cf079c01752f1a5e215aaa94d4e329fa0f8aa93c3c707c554961ce900a8ae315b42b88411078a18041f155238d161a9aa86d50d15560d0c58a55218722434aa8fc2bd29e554762e98518aa370fc47c55519845653a2a8bc4ab08d511de1048476aa1f08cc15c52378d3e48da740d50f07620ecc74054c9a9921442a8ac58f1845544e03887aaaa2335546a89268aa1f3bc41da8e8aaa1b0d341a38a44aa17013402581b6a9ff507c2b5841729fd542606e82b8aa0f0f3c26b50aba156177428a457fa6c215fc2b65063a0c6082aa82c03f048a1adc2ef83c707c6433ca81c04f21cd54062d7856ca9ff4d742d7856aa9fb538c03b841d03da15b2a7dc13f06d153e60938360a9ef414c9829490a9eb2074a79c6af102153c61a68a429f9f15b47e78572a9df4c1435154ed86be0c2aa75c2a129d3034415c54e7827e537aa72c0b70369538e2b9935d03d9538609f9242a9bf0b341cc836ca13f18b484f54dd87264d025e5c245179546468498535232220faa6dc235082e16c2a6cc5fd0cb14b9633192e4a9af082434f92b3066e16241a086a4a017091480542058c420ac42fe865504f616240eb94d483ab090c10281d4a9ab17ac2b254d38b2e5242a68d4d11f72144c28a84d5088600baa68c4d308821442a67c4370146182423a54918d1a5242a66c03d00d200ec033835f0609532e93e830683cb07940ea54c98cee177aa63c13f298b0b1c8bb54c38bfa08fc13d54c18b2e52fe945937a8fd717e43f586630da152f611a85b0a5af18442f1937b0b2e4b5aa5dc61106e20a9ca014a418c4e4acc1048589148152e6310823b056217f414c900f04f552de11d85fd0bbd52d67db92b32967105c1fc54b18b2e52aa842c5fd087a421294dc60926b24a6c13f5307a60e18d2a57c1410a3152b68d2903ca9570d1434686a4a533155c94c51c18bca4702a49c5e529250c060958300a6971a1c9a554a98a524bba8e6c52f2399451e02891469b4f10ac6d3535b870e4d6aa2cc5e528b1529e343932ea863039ca1854a5823207029bcc53526f1528e35c9270a943149c7ea53418c224d02a46c5f92919527e0949472a1e301348784265823e0992a06c0c12819503e060940ea8171034a0552178aaa485a9eec20f27b94fc61a093f0a93b02ec95152cd842a4b328bcc68922f1072e2a981caa1af180486b547b81aa51eaa30c38b28c1513e1bf944ea93704c483945b9887a16e2933c20f24cd4b7e2f192dea70317fc9c04c9b8b92326a414c61710514c062fb9300a4c708ac93148158d1e2052908c5e52421202634788088fd718743f547e984621fa2407c69d101d4dbe208936ea6fb0e9c9be549988364e6a2ccc69b0b31477634191dca33b10448ce501188224042802c03d2009525e31680b7054152562cf8706a8db0e6c98151c1a3824d02165c2cb28d910e621c90cf02860daaa49d1a5268152461a386a488bf4b0422f827ca1af14849c041498dfa3f7a0a2c0a30aaa10dc7d884750bbe05140a483df21ad523e158921aa91b0e3437e86d4a9170e3436a5489838a070c03c535b8d0607ac3f9935b048208f401782cb020a0c32a43c51f26fd521621b851d0a2947ae1c491eaa907507c2c054818a42463aa3fc69f0b0d438611890e0a8fb189c2c2547b845609bc15c5479845607b2a3bc4210c9e51d611985b0a8e70cbc089543987c650e41f3520583da48140f7547180ee01c431082b883c3071c0f0546f8c5a128a7eec5d50bba12a2048c2331fb9023e048808f0bbd51b6164802ea8d700b40f754698926519e06984caa8cb187c21985fb0bbd43c609290f0a3931adc8e454638c560ea437a54618a42116a7ffd1771ffe517e0a3945d8286413aa2dc429089d516615387fb28af411c31b545588260fea14fc72f0e8202ac005810e852f0a7c2ea8296a8a72b047db8b64a8a309141b4537f8bfe4dfaa27d00b0d02173436b544d906a44342b3518d8d2a46329a7c67b0a1e4d3a70ace151f3211fc7c5544b8c36) (ReplayFast.packedGroup 6 0x485cb1b834d148d1f962cb85e32c7d0d3e6a4869d0e120d3caa48eed071a1acc3f292171e9a0d3452984b326fa13242768f549e9b3d3425984ad2b853d368dc8fd28fcb352438495491dda0e34b1c8f4d06820d343f28b3d14961a04162830901fa56023f2d221149e1f9493ad37d1491488634082c5061203f426d87bb23df425c8a84f4d9a921c241a795491dda0e342598fd31e9a561459e4f4d871a3bb42598f4d23734edc9da962d09a23d527a6c4b3071a001416b868125da50049be84c92b123d547a6854724420f6429495d69a931c241a79549071a181c6a48b2316362abc357868d068e1a9c40e87bd09b613641e9876d163e19fc8dc857306b254b4523476d81fa153c97194f303ae0aec16f876c9a931c241a795491dda0e34a9591b906b258ac6a48d451fa612cc55d91ef0d1a49d2a95d52b026a54d41a38abb2b622adc3f783d92b0554d6b1e85e7096658cc0dd956b104654d4aea556b8d521a9c2cb868d156d54d62158823103a1e9c3de84532b4a136a776c6b311a6235458e8eed0d3a3384ab596429ddb2c745a68eed2c5d46e635995349fa73c7c78e9409083e3f4a377c23f0d6646e43779564a75b2f74ab08ae28e570d349d6434f8e120e3430386b90d665524395869d2b7e19fc90b834f163a2c6c523834d2c6e1f4c9be878596320de62949126869f0934b21834f1682294c1a696370fa65714851434f89664bc43dc9637069a0d3c1dc8a4b06f215343c287dd09b61cec82d810301ca54eab21cb3b149a0d34ace87d32b8156feadf8b1d16462c6c58f85970bc658fcb20d37d163212c42948546ac7f1f843ef910d0f721efc2b284db0d52075c17280fd06820c1452355bf99c256fcb1ccb5716824604ae2c5292b874df459955bf99c212cc9be92bf2b131f84aea87e10fba443482d9599214614a459752bfab7e151a670cb3b169a2d24acc95c30fcd1caeaa48709071a181c395867f2b122c8c58d8aaf0d1a0d1c3539637103a201c3de84d907a647742b58359148e162415e957329e62c842da85bb1aa2465431a92bf07763382ac4c67f0c0e3bb4ac48b4115760d1cad9d6370fa64542ac4c67f0c0e4bc43cf9637069a0d1cae252f18966179c3d287df100e15341dd86370c7616f42c492f09ddb19fc3038b3b1dda2ad2a69c62b2b653bb61a3868d0d4e58dc40e87d30f7a428c26c852507a6477452682bd2ae655e45a5472b8e121cac5918b1b155e2c7c34683470a9e534c971881d03ae1ef4a7984db05760b7c07e876d948e1a04186472b8e120014303824d0d721acca9596312c7258f42599633075e0eec315823b0752177c21395890e561db41bc82d706b23c9c7768f25055e5022b1ecb5715760f64346963ba51a1a9ab1cc347077258cc55d55898bce12ccb1983bb27ae56242298ab70f4a1a348fb56378f721efcb0b86a8ac6b09e40bc8304ac6712cc2a687e10fbe44343df95b52b6158c65a6962f956a55845a4562b869a0d1c518552bac562adca958abaac5b4ed48be552baa562acab15c3470d1a1a9c40e905b0f7a54ec26c83d9167958a65ee8ae32ac22f82b13c3412a45580e1629602ac4b10dc2395623906658863dc84d8ac3f052c8e3561d8be24c8ab0dc59f25653d8e7b1856cac33563cb0bd5f509b158562c68ba2ac271624ac7545d90661fea897c66d059a0e64a6f8151225e5172b08c23f05624262b07c127218958368fd864d0141582ea0f856aa037406c8df56098bae19f2b03c37d09e158161048bf6ac070e1c8af56018d5655d2affc43d0a2957f62b083daa2e70b1c8b955fb881e1c72afcc6690a2d57de0aa94deabeb16241e9856aa4630b341cb92308e171c2c3d855f3aaa62a12af8c04f00a2161aaf7c5dd04f9550e3079542abdb165cac755eba6b62e92af4c533224d579eae386beabcb0dccaf1d5512bc320cc35f55df8e861d3c09b55dd91ba237c35d91bf0be22d5c9ad8b22947f0d341a38a3eabb7052ca62457b8c1e163c344857aabb320d435d55c5955e28c4acc95c4abaf29248fd8b2eabab2cf48869598aa2f233c525935b16794b9e1e99516a1131fec84492e6896b12d406186370b7a114aae9c2bd241943de87b81c08e4b01fc0618724a4a7494c08755d18bca4c8aae7c7bf2b1d57360728102a6cb039408e9364ab9700cc01b84deab93179435d95c7ab3a20caae2c6b3156e54d62aa955923ba180c315823b2a69570e84b95c1a14656fe292955ea4530b341cd9229268d56f6292907eab7704d4adcc2c724814b9e1ba92e6ab6f20cc3df95b5868e548aad9c3a90df556c65579599156d55d62a89574ab5f149485141d5859e0752ad6c247048600baad5c4af28b556a621e909eab4f44fc2b355a581fa02540bf55a3874648daad0c0fd09b51c8626c87c30e4148366ab8812a00f154430b85c481430e1c34191dd23f607ac906915f27f2107413c80a1200d567e1a6959d8f7e548aa77c02d07be538a23bd0c727f20d848ba8477024e091c121923705a30b4401754d1a9de414aa64d4d104865322abfc6132afd566e316843d0bbd56661ec92deab2f082419b5595848e00baa6dd2b329b63edaac9c60528c156467cb844b1bed563e34586a2ab1b0e8c150558b80e616c2ac4d5390b7a0f6497d92deab0f0f4c255846c8ef717a40ee859725c6159432f877aab0b)) (q (ReplayFast.packedGroup 6 0x406ca9d4ef1a0b642a4a9d850123b62e4a725c3412011389e2948c2f06f12a26071811724a526b61d4888d8a82501a2d0c37f1e9911de6179094849758bc58e41158e12092c302852128c204543b5867f21ae53bc9bf83850b422d34446834d0d3a11da446ca7f1eaa0e9c29483790fa6425c3dc96370fb613642a3854907a612ac1d983bd0ae611aca3d8f008ed71814a308521111a26b49238a53069a2a2451f862b2abe0e949be84ed1e6e3dbc9db93b5218e133c78783b51d4a05c40cb876b05392a261b889e2935b26b44464a3f9eb258b479049ad8c0a518434e8521071a1b5c33583a51e7d223630294610a42168651f835926b90456384860528c214844d690d726fe0e142d0811488ef0e949ae93f908ee017c1b045a1a6be16841a6888d054e2a24863935c95132a242768ef0951358b4787488d93b64eb49be89d88b43292c9d6927488ef0d9c9fc93b508ee0d842b6812726c207b4167833e822b1c24302852128c226b433f90d726fe0e144ee88d5022a0d349af836729de3bb45a583a5256608247db85a108ee389a08ad35f022a0d044da888d0d3a0d9ca7785550d663bb454483a5256608247db90130b420cdc1679595200504564da82a726be0c447768a89022a0e941048fb71c4f0cd41f6810b280904569fc962d218e0d8493f8115024e389c72594f781c6494aa7ad2f12b694d7e1ac935ea9a3548c6a892f0a75b12c4993c529264d26b638489ad27593cfe11d94b12132403c156833729f20cfa4d6c60528c226b4a68834d0c0a51842908f3f0b12163c9598b5529e70e1427854d1a48e293a4d6c60528c214842cb94d10b2e1a7430294610a423cfc1a083a529e60e141c689ad054e3bb452892b304123edc19a841726da16c41198f0ea9e71814a3085210dae13c43358337201e0824a588a511dda26b2a68c34d1e7f3cfc9da962d297a3ea26a4c34d1a9151b611f946ca48f0e1409f92469e7f3cfc79b54b184761fca9d6c7090c0a51841ac8521275a1b5c1c2935ea75b1c24302946106b2148433586c7180e4d7eb15935d89da3cda79fcf3f2846108cac552f3949a2d2455a94b1057a153c34694f4a5e3206c95fc68d25e548861f6810b0682501290ac2c5020e0d5418452018c4616028f0c607000a48528dcd05b09f5106e20d83eaa27f12ac2504fd38a4e46027aad37d14e11f863ec87e09ddb183c2c7868929a1287e33f85ff0ae51db62a08598869f53cc2768d5084971c241a7824b143e2c745918b1b13ae1db455796410fbe1ee43df84d907a6563c2c4859722aa2c7a3b6c68d068e1a9c40e905b0f7a136c26c83d30eda2c7c33f85ff0ad61624a7b85bd0c1e184c7e28b211632149434d83a9280d1db61a3868d0b2e1db43f6838b148d287e1a7824b0e12287c7768b411eaa4df459987cf895a14a43e74f5596822aec1a3963d0cfe17fcad94eed943e0d3c12587090bce12cc77689db054e3d545598fd3101a1c4c95f4fd38c6e18ec307858925662cfa7aac4b30bce1a341a395610d4e2cf44118825104e1efc33f85ff0fb21c4c38a92f10c6e151c1df860f0a4a0e442cc8b3e9ddb287c566c4b30a4e1f3e3e790a2943f0d3c1258b3b169a27742f382a7143e4df459690a7100a416cae04a1f969a2ad450290a30a4a0ea42cc9577169528161a3959d0fa5092e384838509e2092a1b3c03f007a15ca125c70904960d9c1c28a0486cf0d9c5668b8517321a341a3854f0d4e2074a7982bd0fca298a1b3c38506ce27b45628b830d1a165c9708f4d14b90d9e1c2836706820d341a38a3313862b2434082c723c217a42cb830701fa075c26d913f0ac90d9e1c2836713862b242f485970d52208c40e910d0f7a159490f84db03ae28cc07e8a1e86cf1abc1c2868d0d4e207440d905b074204fc1b38369057619c42ea871b0df617042928fc49a930dc43bd4791827e3fa20f3c1e72aad092e384838504961e44502c67f0bfe4dfc1d08d488f230e143c88eed15d228145f5868d068e17d41ec86a71046207488687bd241e13840eb81dd01fa287c53f4eed89663d541a38eec9eab179c4e38ae5054e56642cb879f100e18ea776c4b30d1a1a9c41287131dda151a3c8c79114762074a918a3f1e9b0b1c603c3a122c928ee82d91508f2356143c89523069a0d1c51d87e58742492a3c8c4b30bce10ac411881d104a1e9c82d87bd0e26114ca9d84db0a9a025409a80fd037605fa125c709070a092c3f2867f0bfe4dfc6038ae3068e3d34ace87909e9b2f8450082a7077e0e446a4d00b1a913bb6292909c9a931554315839f26be4804a7194fd2a09301e38483851e9a0d6439584ed1e3d1f9612596290e120e14603958515e21a341a386a70fca20741ac8a871a8a547a125c709070a35242ff867f1dda280457183710d1a0d1c53c86a7103a1ef409f824a9ddb1c241c285ff0cfe3d343958eed2c6e1a343e986a72a76207409a87bd259e13641e994e29e9b1c241c2937f0bfe19fc7a6834123c2058cadc4f4d858e58dc3e9953b026a4902125c2c706d6092c26d84d901fa0f4c8f0935d2a8a4794052817e9ddb27241b88a389a933524603caf3180e1a341a383d92c7535269d6958515e228343468371150e0d1c3f2c6a7103a416cadd953a869f1c243598607071a55247768d490d3a0d3c5918b1b2c821f7c3f28b1f0cfe) (q (ReplayFast.packedGroup 6 0x1a0459d8661163a092c2fc94830c2a2d2ca648ab5296e167c2b583d3248d5326b0d94b7a5622d22a41c66125e62c7297dc38b24194bce21591909ea73f7c2fc913d0da23d4c34083d9150d4ac629a9180a4eb167ca41856aa41f17b41ec85f90d62188415891e10476109c958827f03ae025497d920ea41b092c51fc6d90e0628fa125c24b16a5470e1d194b89ea32e549bf8f2118164ed41ec83eb1ea11b6e3dc84da84971b6c3c891c304960e2c36d51c3901640263958ce186b2570a125c6db04961a046709008a27b4bd41f584190ca5402639583590f22570a670c7911015092e36d87911fbe198436885f9163a2d34670824a8f231bf408a46db8db62d4c1b7879120121984291872b06b2355c89e8ab5149a578c5a8500990161e441b787090c3a2d44a8f86be8f231e4451fc6610a461bbe2768faa8db72d4c33085230db61bbc1ac872b1e42234e526837316a11bbe3779581049a40245a846ef8cc2148c526834d147d1b6e330852311a61b6c377811523860ea47bb51c3875a0ebc1d58f151d563d046e5c23123c91bbe46992870cc2148c377861d250e1acc6e594b705624ac478a81e9076e0eec7a091e51d551b6e56b86db1015234e33085231ec21e4638486dba4ea1986330879125e619843c8851b086e181435886db23861cac1ac95b30d5a1a1cae2839311aa234c52682bd241a21043f1903d0a4a1834a6447918cc257541b795c9073a14843c852d18c0a148436b866b25a15756ae48661070a1b6c8e186610e560d642908f20ab93470cad995c5072656e2ae2c6db1569198636d91c306b21cac33087032b8713b479e55bf82aa2f2a8e1d553238556ee409905b2405565630f84c10cad470ead986db23862ad49a5852527f1470e3309593238656ca36dd4e12b2a13b433095bb2b661a1ca828823103a206c3ec90a91f861edc8268b2d086602dc31695bf0d6247844ee95c10a4a1b6c9bc91332b522d34255903b8bd240eaae0d01f09ca2d2c1f68fb6ab7f1c0c5a88dc11b8a1fec96089dcab7756ecad995950d0e0504a4285250dc221043df9504ab7756ccaca95b98d0e54149bc8ca1103556ce3308b52ab6314d47e65595ac0e5652acec7bf29ad5656ac9959d0cc256541c891c30d0e05048e594850cde149429e8e4b165a210482651c3a6f2470aacac6610e0613b4aca535fa1aa4d7c28b55ad8746535aad2c4330982427aacec6612c0e2d4aacac3a31ee5562e0a59242ab1318442f294aca5b74b6c41655838e0e5552ac0d581151e0dc4508558186e60dd44da55778c424292ab5c5f306ea52b28e1cb3b16a2470c5a95557883a4e6aa30c621296d4bce1c2814b1fc1494e359862b214947e652694f515693bc67788b5095e7052c8fc4a8b8a7e5572330d4050cc11dae359862b1ff51986330811524a6518454595570ed64bcc5795481951e554457b52f38c5647a41c2956a95e72d44a4092f295171cac1ac81151ac257243558a8b2bca2bcaaaac6052aa9555e5f286052aad1dae3308115182652043b554d1822a55dc2f286bb10661efca689504aaef2d34a68c13f2455494eac9925328c21f9477854618cc22b5e08a880a8cc35014a688ad70bf6187488995570d5e5184ab585210daa463ca46836f070a2d244ee8ab5149a153c0ee868b0cc155ae5a8813f07421bd43388bcaa8c35184929555797ca2cecaaac521070a1b52a9fc14b1f75537e1d3869d0de9534656b84ed2226534456b91131de20df48f44ef18d723cfc778837513b9444e34e83a7222553461ac872b1e792f7e29f83a102aa54fa56bd4050dfa2f7c5a88be50d5e2b5c547834d048a13b409f94df15ee0d64a6855358b3e195a5efd40517bd40261b78373149a51b44da4bdfa0122b5c5ef95350d7e1cacae3553586de0dcc80d89b4aa5b0e0480d4bdf95ae2f7c35f836f06e613c45265009a80a4022a95c7fb2a3f20cc3df87cb0d3a0e9ca828fb3059a1494a9194f986820ce4085955aa0131fec41987bf15ae53e45efc82d212e20cc3df861d17be53848044bdfaa0a490c91c84f102ca2f7aa82cfc91499402659d9009165953e6395952295af501456b4e4b8f7e1f2c72554ef870e406aa02c53f27f30504a4253f7886e14748e590d526bf134c26a95ad0bbd496e035803f007201949fb925a95af2b5c9af4bdf8bf61304aaa4ad78dde1f9456b8a010ff620ccadb87cb0f7e2f7a56bc9dd0ff620cc41687bf212e4fe485095b52bd22b5a850c61d0a82130485053f98ff620ccaaf869d074a14943df87cb0d16392a9afc6fd24a549d6377927526bd2f7e57182c52abe0e94292937d17621a2c27294d707e22f7a9afc7e5167549d637e925324ea4a3441690972abe1494851912726fa2dd2946c7fb0d7617c44f752758dfa494c3f289dd06ea3cfa929c7e516a1491e94695b48ddf0e1c80d86eea013402489351db898210cc238501b856255f2725c4e92a46042c7255013898210cc8d650098a4a5572801c41907d51bbe37e83870dde2f945c085f10d7620cc3df95b515c651b459d46ef870e187437e86b30562117c377946d158d1bbe3778ef09eab03f409a81829e7f2d4455a95b70d7d2b1e58e8b49158e3c061ec96229de32ad4ada881d0f7a42a426c83d323ba2b1e5a891bf16911bbe1c382c722ee1bbc09a8ef1103a56d457b8ac715e2) (ReplayFast.packedGroup 6 0x1ffa27ec4fd099a424a95fc6af0dba2104add883ea51b155c2d38dd2a50f4dbc23651878c361a7c77844dd8f721efc8c384dc901f1bf44075187abea563a16cc5970bc61a1c4218841230e44343df856505b21a9222dc38b08b54a0e40987d31f89419626d90651f89461e2a786870d5a461a93ac0b70c5a427c915c5dd0539485e340838b0da148462cf8654a41b188435a85fb27ed47e629e94e4a3d302dc0db4ff19fe221028afc5d504fd457628e933e8ad717dc2b551498db620ca847d2830d7541fe2ea9098a013163490f4f619de220ca7a6c5251de130162cb8c049de31a2c3e587bf09ca46a4ac74ac78a3a533a395c69d1ab50f760f694fd2a010d4e90886ba8497199c2aa9005060d02861a9872b04960f7405083831ec102861ee80a10e062b1c8044bbf97262efc2578c12958f1cac1a9824b0cc30b340a5917687bb1cac1a9823f0496052c1c0839f06d10d4e050872b04961ad45638b510c0e00141a98b532a0a206c7e1904d165a08ecacd4353958e2d443308b1d01421caca828823221a0f745a6959906a50f7656383dd16a12b1e3308b1d0142447c8bf950487bb1cac125851f29190d4e5a4838d1e990b4605f93f4859f0b3c16840a184960284805872a81431cac12595db1de21cac125900b01410adeb10884081431cac12595db0e56092c35a8661158e0e1c162921722be47748fd86032ab21a0c1b3869f06a60d541ee85af004201e415b80a0840b08ec1024ac78cc22b1a805c51f08cd35be29f914e9aaf10f48054ae38bf21bf4367472b9aae2b8c1c5838520fe35bc356872b06b213b4847507f849605046b786871aae2b8c1c5824b0a3e0e14a82881b1f861edc82695c1165a1494aff500b8a7a14526b7cd5715c60e1483f4ae395c61c0c6b7900b201135be6ab824b1ade402e12581411aae0df45a88d5705ae13b457187030cc24a3441987b91f5605d40be900aa1931864ab5507f95c62d4a805ce7309b63aa48058dfa9adf562c1c74ae384962b8c0a58d6f20fd402e06193649e4f3a047934ae395c6402c1ac872b09da3554847cd5123f1402e6ab838b15c63bc20f3c36703cd3fa620c849e8a2314440b485189ab71bdc6ad86fa9adf14fc1254d578496355c6b78fe91ec3147c7b0866b1e913fa66b78d570496052c28f8fe92a821bc436986690cd63bca6b7cd57049635bcb0f95809adf35bc6ab824b20161c0cb0f83590e563c8a805c4ed1ade402c1ac872b1e3d402e3f28d569ec3147c77986691e913bce0a5851f06d6177428b4d6f89e2355e1258ef30d5a1b646ab89dd20163d842768d6f1e8e47e2805c3711e8e29327b0c9dd1aae3bcc125851f0d0e1b649bf8f4916921a04a648a4c9ea700f401d830c9e9b521c1254ef39aae3d345a98ef30496198458e89dd06e22934340851f0da64dfc37e96309de7092c3308b1d156a0d1c77994872c613bce37e8ef3285a3c8a7a6cae316a53d1e340851f1e913bce30e86fd1ea5355e6ab8ef29e7f56dc88f4ef3a50e3cfa6e4c4ed1e8d356e30e87089aaf4a1c5718703171b13b47af4ae38496297e29f955e8d8b153c5c6424b8d8a092c1c2824b027e43241254a3fa2ba1b82508c37f09e11b1651f824b0d8a0e1452f8a1117ce1abc362824b0cc2148c3818c1b1b92447c419882d212e54ec09a837d152255449218af894231b1412583850d8a092c1c08a10951f0db433886fa9423297c362908f0cc2148c1258a1106b21cac6ab8d5b151e2b8ca9d90a3026a56f2571c7d30fae520441b911e951f2f9453c8ae3223e55444194a118d8a297c847824b1de62a3c508911f29a220b430e90972b5e4d1a547ca5f0d8a423c779824b027e092c91592290a4a1bb4851952b0fa6567c5474ef397ca2804a68861d2a551b161258ef31ec2402c5f386af1e9a2be41ac86c5142642ee09f839d1f953d4630d92748d8b1a34548834d0cc20dc47a8954f1a8a3c8c0eb81dd257e1b143648c0b103655ec2b64f4d9e9a3bca805cef323d2092a7b0d52504953d36a79824a9e931b4c85d86d69de7092c33085231e9a3d847a484f106b21cac7a08f21022a56041d682b11de53d863818c1b15220dcc7b04f498cc2148c1258f4906b21cac1d08f289e930e6ca3695811e913d36330852314be092c8058f4d0e06306c7b085f106ea1aec509882d298a425c09a953aa017092c1638c0717cd297e805824b070a19848478a5f069a0dbcaf38b92a11f0df4125500b8cc22e54125908f0722402c3c88820a01719845ca908f2016297c1a6824b0a462e4c1b98f611e4204541ac861d28da54ac4f7500b8722402c125508f8cc22e54125914914be0d3484791e98f2247a2847ca5f0a462e4c1b98f49211e3c828a4c661172a3d367a6824b8cc2092c59d8b1d085645241c98ab52322184430a94831699452612595b925f652dc96b89dd241a2cec12595b90c0e1ac43308b1d0d0e1b6434086d10e0e4524306823b241e55945a45149963a10ac356903d20aa210c2928537165a187c8a48b492ab247748fd83dd0c9651128a4c7a7221a153c2f6956f22914b5ea5b92d6a9934b842c4858d25662d2aa5bc661163a2cec12594b7169a184497954b784960e4c55a8661163a2cec9798615290753245a55055a0aa428a96bc24b2b72483412594830db21c1c5a68fdf054e4b5c5a45483a41a))))) (q (q (q (ReplayFast.packedGroup 6 0x429a590c4ad0a5a151a528c9e1085212b4296872b232e151c5aa87df0bfe19fc3dc87bf2c322d824f0cb2114a2425c7e189e116be444c5b2964916620de4b215649964229444f08b5f1f86444c5b29643164229444f08b5f1f86444c5b2854109da1cac29385211f4d444e29786910ffd27865288fc316422d84276868b13c22d94297904d0dba2cc49f084c12c9127865b08b210e561bf48898dbf1b862ae4a7a89e094a329445904b6388620042528c7db0f761cac30284d907a614845288b3f0a4e151c255846d084e10cc27d8b310fae12c44228b5f209a2d9437e86ee94a31cac2908605280a10dc5b2846d0a5e56024f0d59314a11cae5b18b4b0e562d9429786911f9a46c459f85470956592c3dd882d09b21fec88f83d313c22b1c590564b96961cac5b286910a5e425c7e1904d0dba2cc42de84fb2c93527c59f56478cde59160a0929c8e572d8cb22964715720e9c395564796c256d440e90a90d762d845a595b5103a416c2db85f11642501427d8b3eac8b2d843458b4b0a4a150429f8b31167e57a43e987d7212e1efc41b87db0d4e1afc1dc8548ac87501459f56418a66442aae9c6870db955ee2958fccaae70af440854958a5641529fbc7b90f7e136498b86a307a6574c5aa53e18c2a1864598861116be14ac34393e1164245443e987d7212e1efc42287db0dc215241d99522a7c318342de8433098243b41f6928523721f22876c0b70945416632b865b0bf21c0a78dd58f24d6424a6b2c20f21d91fb61da8f2a883b09149f0441b8e0619521a7c34f083610741c28a58883b106c1a7831106b210742c4836f070a0e344f487ed25221df441395b48fdb075c0ee903716b9107615e86b106de0d1c3469491103a1ddc94881d7070a0e3447788eb13d21fb45ae85ff0cfe15b42b9841d1aca463c38394950c7a2d94ab98b4702824d7c9fb95269acb19fc2ff86cd1aca3584ae2441b8e060c441ac83472b850d3e1a7870306220d641a38d651ac253d4050834f155a296435b88a311420c441ac83472b6a1c0c40e8f231ac6416c8548375223e1aec4df8a690bca08fc82c8aa728ca2a141bc8a76869f0d3c8658a58869f0c441ac834f014256d440e905b104644341a3841b26fe147c8659151168d106e3de84472c820f64abd8f1b08363c7ab20d0cb16b955ee1ec957b24890d3e1888359069e5902996c37126590d3e15e83470d1a56d440e96431652244c48b953f069e2e2ab21c3470a424d727f0c1411fc1590652c8a691142228ca9f86052aaa14845428707014256d4923881d07a6416c1bc8a772c7f10cc260846ca3071abc8c19150aa7f207c28f953e802300443a98136ac7b17ec5e58679219e55daa7ecfd706ee0774a7e8832ac77130430f90b8a3a309148e85211a9aa441c8df50bd8a5a151c85e86a29ec717dc908859f1ec557f681b93610b05579e8bf912aa01317bc804528d8aaa4a32125c67904953bce1c28ef2aaef1adcabb52fb87424bea968c38d25a156a620695fcab371ad4acd4ff98d6a3fe2998c52b266154d62fb9534a3b717ec8ed51e18d624782897c5d9225d527e29e95a8a43f17bc90f47eb8dfa1faa07ac0f5293d207e28f838502960dac33595e7103d58e62c4858d0b0230e2b1bc06f09a158ce2c4858d0b0230cab18c06f0b614b762f7858d243e4b748bc445f8bda516a1e3c6210562117a046c08d078d522e303948aa4031a6c900562f8982127ab15c7d306f158a61ac8f3cac4717e422d44b5819212d2b0dc58f0b1a2a52ae2c8112b8913ae024804509d5585e3dc87bf2c31582eb0591beaac717fc1b3545b87b2516a0a2d5630d6a14740a2530b8b1a4c2c8b1560b8b1a4c7aafac0b71f7d516e256945aabcf172c36b53058b2e4c5c98295e2a637183c2c7931aabcb57043e955e38c2612c431955db8c1e18caaebd59321ae07b2ae0c5ff0cfe1ee43df95c0abab0f4cae9c58922a94c6e98d86a2ab93425c1bc55c58e3620743dd95c1ac2e1a8a0d8c141036156f62928546a14f179c85355bb86b23d021f2c23b05620a6a1e2c3c507c94ece0cc93b2a71317f43109388ab73187c25155b3896218daad7c4b30bce18daacfc5e713e93fee35a85570c4e3feaaccc4b1174d54d630d9534a11f207440d90a91f86423aac0c4ab0a8d482630f92088da71a04369557b85ce138299fc6b1267d532630d94c8a3d7181c8f5556f868e3caaab2c62d2431553e11d862105620a62aa0c5dd053554ae29590a29fa314c47e851538a6212c42a345158a2614543349152aa3f08ec14d55058b96174c32a47218c3616122a9c54f07b21c82161c55305861c6aa80c1230225079e34181e6a67f18b48f052dba03246fa908c61b242116d699f85b50b764b6c35d507f87b251120a2d07f0289524e3089492a9fb1de4174525b8bf6496aa7dc61b1de1496e01f803923b6496aa72c68d068a574a961c5c7258553462f286baa5874b0c23a8419099d533e29286faa37b18148de457f8cc615faa64c5f70b3e5322927d24f10655326b058584a35310a431991a9090952de2fc867f1ea1480e419882d1026425c901548da23e521e80c904ca90705046ab52118bee48428e0c611238152060a091f8a8db3fac14c54458b2e4c2c96f4821870a2082a16c38529f54cfe3558811102620fc419908ea5f714fc9a852d78d0e) (ReplayFast.packedGroup 6 0x4caa848cf01237d2ef637f82fb05ae198c8878bbd29a61494848510f8cc626b2848d1bf294206f49fb504ba3022c925fac141239528ae1ec84de8dff1a04aa98b6c856f0adc5158bf52bb62fe430882fb0dfe46fc4168fc318231a4481e4bf587220adc5159332856f0adcaed852f17ea0adc2928669177a10f4a574bf5abb60adc29886ff0a4a304433482fb209645745c846ff856e1a0460b852f2bb50adeaed82fb0d0259548488c170dfe2eac1ec82b722251bfe3409091182e2fd4b2a95db0cd21bfc5eb9659108a1c4c8a9915c8dff1a045fa95db0db21bfc88751538a7a454c5eb509185f646fcaed96550c2220b47e1909097eb576cb2a861105f6178c515868117fe1aec4168fc317e94cce9258b4297eb28acaed901f0dba2fd4349933315d5412e2f183d92096447ab2ac2fb0d0230ec2f595db0d7620b47e19655209a2f42b2ad5db0db21a0437f8a2b17f2443e276853d1f5928aeb2e95db05f61a0461d8c170c2214ac8298bab14562f5c2169190a0a7178c1ec842b214612cc8874a2babb61a0460b852b187628ac61a901f10861f64b2f4a2babb61a0460b852b1876184436c86ff0cd6199c33286630f0e28ac153966120a6201482d90952caa2db2b30c6250b124acc2c184ed16263c4c1c9828b1ee5597e17d86810cce1994986878714555976aed95b18d2256c2b2dd01922555966aed8681211a407c1c98c3526662c4ab2bc6110dc556ae25891990d75412e82595aaac23409c88386bcabb7408cab7d55316dd536e2c595daa6671a0c1d194db2b2d408e34086630e12518a5e3c54120452bfe294932a86a74ccc37d42fb8d060d4c5ac82fb2c0e2bfa17dc68306a60becab78bc706ea531c50c4bc786a61a0c331956f2c222f1c41690970d02595c30e896f12e24bec994901d17da2f142929126acaf1c248335611aade1a0c1a982fb18560e4ca498c252cae20b488f837d0ff62e6cb088a18acaf1a4c1c9956f0d060d4c33590971f8640f42de95bf17da1404b2ac135179555be341835316b14cce0a0951c9ff70ea414c435385f655bc050835317df179435d882d17873f0c889435385f655bc05083530d7616cc35f852f0d0e2d8436e88410f7e4cca1a9d56f05f602844198bc30d060d4c30d86630a5e3bc21a9c6872af62fac1a988330f7e1a8c2c492b317de2bf21a9d11f06a63fec5cc5653873a482aad6c66b10821efcad65651a09a14e47788840aadf55bc050564d882e08bc2d8556faade594c2a096532ca2593417d8bc32ade1a0c29286230cc62cbc59e919b163e3bc43ef88330a8e1fec25591d713bd594e5e195792add5946ab78bc32af20bec5e1956f0a4a188cb27c6632c9e1aec2db9168ac9f198c7b0564d8fca55be3418b5d073a55baacbc66b0cc6565aab7d24b0d062d72a7cc3b70c69512629f901ca7ef20cc41687b9212e136c84a8fc501ca040c0428c29a2461cda3cbc73d0f2e0f6a610c5fb2aed2f0e5e180a0978f1afc17d4bc3978e2f0c6108c290d06581c5ae53e189da3dca614c2fb0d1230a2990d0190d7d308617d86f50d121a0c6108c298c2a14bc36e8b61108220fc3df90a90d4e0ee435f4c21984e2c0cada881d2152447c3fd8b9d29de28725f7d5b50726423a5e1c68318461a1c17d957b17d219a429791b10a8e12aca4f81411786472c7e88b96978f1a0c3318bef184230a457d880b0a4a1a0c3408709178e20b484b853f0a822fa48938bc298531a04331872b20ce1c24ada917f178d308683c872a97df2fbc34486810cd6198c405955f074a1c242928bc710661f2c3df94f90d4d2f1e17d86830cd6447c35f836f180e2f1c58f4bef8d121a0c340866317de20cc41687bf212e1a9c1a383a91ab6149429f854115ca449c56c4bef85f61bd434182fb0d7e0dbc88f866b180e2c7c5ab8bc78ff653bc4ef46f58d1217942c7932085f71a0c34082fb185a198c5e3862b18421bd25e3c6830d020bec61687090c3a308434186811852028417d8c2d0cc61bec29f854127c22fbc5e38b01140b28141bc53e18d061a0417d8c2d0cc61bec9f08c29014214fc2a08bef178e1a2c1bc8e4b0fa54f8629286830d020bec61686631ab630861d08b5a85f71a0c3408c290db230845808b5b073a549438182fb072655ba610c3a30d061a046148687014219ac2978e4b1082407c610928ba9ae48dc40d810b0f6e13a2725c6631c95494630c85370db92cc62168b30a3d3512440d51b58d0e4a2c96b513f895a10a48cb42d985b24b5a83fd2d7096630c25b2d0a325fa49125b0c68723692d5620a83fc96971f5ca9540d981b20ae259fc47f1cb11cae3958b4a966318648c84a518c2246424f0c43d2be91cae4f08a5116621cac2a0853d16ca2cfc215919127c22d8255cc54707da44fa395c72b15722d942978b55167e13b428f8fa696ab2ae45b2852f16c21a2c5288b3113c245443e987d7212e1f2c42287db09d21b842a4810b072206ec8f44ab995721cac37e90b50cc62b8c5aa8b3f16bf149c8174b558a3e1caa55cca5116621cac5af8b550fbe1f6c7e1911316ca4df455c8b610d324fda5aac9e116be12cc5288b31088e1cacb268b3f087a14f42a3852f16ca18a49be8ab916c21a6483f8b550bfe19fca7f849f24a210642109154ac9b278425985270a8d592e82688452c931c4c5905643854e)) (q (ReplayFast.packedGroup 6 0x2bd688f910724892a362f286bc941f17e490b436986d22d3a4aec22f03dd0926169824906d90da609f8f23141e25744ad8245073a2f2c1b48671058e2a3457a8385182e1c0c3848fd725f6534cb1e882d17c614945c8909721452bd609f924315ea2f2c1638a8d06860d641ce8c191e5544ce0ff830d061208b48f2507d83fe3d22833c6910dc1408e12a8c4a98335384865836f048a0e444ae895b15ea0e4c60c92fb0c562f8c1c2813f182e0db454786710a4a47f48338b912c7a1c22285c6170a153c8e7918c170706432a791c6b9298e2a3411f83812a9241f457a83590686305c38183731e4540361a18f229ed702240174f4f8c5e1c1a77dc64d2409392e0ff803d00760c2a56ad0ff20191a0e0ff8069007a00ec03394ec83cf110c21b81e68d0315147b544a79df61b3478743138d9a3d3a17dc4e509d20fcc18984a7021d0816345852d237e20cc5af87b90f961efc26d84e90d4e047ca7b41ff83fe198c4d686810d0654e410282fb05ae02848df88330f72136c3df9523023e1f2c3458b5f15aa53dc2744ad58a4e14b456a468183fe1a0433183a71ab607fc1d3868305f614947258833237d1a0e10280a12a7207fc34186810cc613b4811861d29f64ca44468bc70a822d142938fa70a4617ec21984c122660a4c24f81951e724dbc75383b91e9a3d6aa7dd4fb03fe081417d86810fca1cac3e38b36a9f71a04a9c959703fe408c102866329f61f4cace83790fca2cdaacec1ff2a721a043f28b44ab2f149c2968bb8aa9f0214008553983fe198c8ae551d886658ba004c00903bd42e630e90b8a9f3547437d5023a04607fa3e3c68b07e2185c3e354af882e0feaa47c5fd291d4a2e344960aa35717ac93091be9e9b3d3423650bd8bd64caa7a6c17d08e1303e381865893e74a2c81341ff83fe1a0433589f320722dc24f9c2fb040a27ccac795db103927ce85e82fb040a16340ff89f3181e59545d14c0fa17a27ccb2a8f4c97ef177423649f3a3560bec85e82050b1a165c0ff866313e614345fe8c15237e20cc3e586272c662f3e1f6928493e70bec10290bd13e62d7eadb91be93e746ac17d90bd0bd608142c6858903fe1a045af8bf7181e1aec416909706f227cc5e74b5f8cc6186c2c491110bf646ac17d90bd040a16340ff86810e06194c25594af040a0bec05091bf106e1c4cade8b5ea95f5814577545b8d1613928d5c66917e942f63408703040a07fc34080a105f6165c61f858d1872186c2c490bd180646ac5ed852906f2460484b8f4d0fb617ecac08652a35758ec7e98baea17b07fc3408669217a59145ed50bd840a07fc34080a10cc60beca2d8597187e163461c83ed0cc6186c10282fb0d1614b427291ab0f961edc7a687df103617ec85e51ab8d1646aaa2dc58d0b2e30fc61c861b2c712d7e10280a10d021c0c5af4f4d83fe3d34aa98b289c9708143458e4a9e9b516c7a68623040a52bc292964ea95f198ca694f4d85f6516c1028663237e20cc3df95b51e9a45745624f4d8cc60bec102945b237e20cc3118f4d2ab9516eaa98681164d4b7e1ec86870c22165c96f95390fce44347e18823207a0ec435248098b1a2022812d025213d07fe10281ff0a5e02823e3c58d0f8d4886acb8fb7244248da9e5c39327965242a24c5eb0b2e46fc96dc6110d0e20d4419882d0fb21efc7e186350d4a0ec49bd528ba20e447a864c39321914a1e30f849ea4a31f64a7c47178bf610cc05b84c1250e51ba32ec21929a907fe10281ff05f617ac34387170dc2028435d88330f7e197238bc2fb25b607fe102934b040a1c5c34382fb0d02199c331928b28922c2431381ff161e17ec928965110822b7c37084332aee43caa24c20528920bea945c20505f64a2cb03872b28931634958d01f2b9e2102945c2050d0e4a2cad6923aa5170814343866b07224a2a928d4fb16113f6684b8fd8899b0de426692508e2f19ac38b95bf289252bc17d868128b62b449588aeca8b7581c38bd44905f61a0438b8b2725622d1238bd44905f61a043348b270bda2d44b228b370e2e516aa24c2fb289246faa32c2092a9d5126a57944928ca08143438669106620b43df8fc3203e1b74370872b0722591430c86870cd6535c5585449ab3a081434382fb0bd65124903559d85f608142f594af0d0e19ac9fb8fcd0e562c6c559911f240e20cc1c8959ca95f4d2c10254658cd656fa38bc7171fa151261c8924aa7ef4b6c80f4e4b9c9608120ffc68725ae49ac98b415382a607fa4f9c7032c751976343865d16c11bfe1c987e2840b554c33482fb0dfe51249fb8205225617ac99888350f4e51945a18b350282472c4f95465ac8a52ba4f9d45b16490ade08581b2840b1bfc9fb82fb0bd60adc333866506ea0814b0f94c7140e417484889fd13e60914a324bbda0321b8a102c681177a1c0c37f837506de0bec2f582b713ca1aec41a910d0409595684882faabb742a48df5449a8921bfcad893f6aadf0e4c36f872aa45f3f143eb922ea8935124a57d55316855126b0f8b4ea7ef2ef4ab753338bba125c150515385460a725decbbd0cd2454c9998b352c8a2d0a999cbbd0cc64ccc9948bb6a667198c15b861d2891454e8a987e5169d454e5de82fb0dfe17ac8df88350f4e516c3f291531685457629f94d2a2a750145924bbd977a0bec37f85eb0cc62bfc5a790790a4a) (q (ReplayFast.packedGroup 6 0x573a92dc36f27ca0ad4ace85d70aaa490c91c945f24b626a44bc89130bd658428b9c41b2b3a45cc15893032b7a057492155bd8cf2199c1c7930b82da0c2a981d59d22e64c2c158828b08360ad42ec86790cce0c1c9818b7124ba50d66bb864d1af14c2e3368679066e064419d50e986da0e3a872cd2f19fe0954629441bab3a106c9e9939f1989106eace85550ab656f433c866708360c2415a85d90aaa17242ad90e526162572872cd5f1a7e0edc6bb441bab3a173c2aa85c90ab64abc1c3895d083526462aa855b007a08ac87481ee856b1624ace82b519891656a2f836c856b0ad43818dc0856b15544c8959d0b121654ae98129286a57d415a90e4abeb173c2e4841f2c1550d6159959c932356749c482b30aae57d4ace85890b2a26449c493e52ba658542e785c90e06194c9cc8dc101ba048ca1a56158aae26442e785d70cf215542e4855b045607bc7ff872aac171c0c32955f58b1a155c4c8912f16dd4e269c4959c932326442c689a4abb758545d653898b1233162e485cf0835308e1bb911892ef28b42c68a228b2b16242e4959d0b9e106caed87030b2a155cafa959d0b1217242e7865301ba08c461189771af1308e9578d130ac236644bdc419273525deace85890b92173c32986790aaa155c333836f06e62a841aa8f5300f2107c6e04595ab3a16242e485cf0e06194c11882a32bb60c442aa855712ee25ec6118c2b0b261654b048da50aee34ac197828d198a4e246448a1d0ff620e438a8375068235e493f8cab01c6045c08787470e3e02f41e056098cda19e433985570cce104c8a356058aaa25f44bc85cf0bae19e42e48fff16b957d64c9858d134d57aea2f836aabb715542ab8c2d1872163462055d38cda19e419c828b253d573e99c9142a74f4e9c66d55bd84560ac40f7415982d605648a155b78bb21724158827cab5b0b94685559d8e0e53faa9cc6cd1a75545603580630cda19dc33c86730cce05bc0af9144a9ff15542ab85a721b74fb486d54fb82e611b2a7ccd131a82095463354f79a26358c1728caaa9db19b433b86790ce6199c0c8818b228952fe2aa855700e201bc2d554af8966284aa19c5570ab252ba9cad39519e94fb62ab8dd327ce165c2c58c36a7cf15542ab951518554e6633c8667061615542ab8dd31a26358c65582e515414ce63368679051e0a3419b533781d2450a985c27f02d64b6e9f68ce519c60edc66f52af8aaa156c1369255845607ba8b9c5cf0bb20e8c9cc818f0539436e86d8aa716d6155461385571866172427f858d22e61c1c99c50e383ba28a286dcb6b21b61c1416b8555184e156c0028a2903e60dc40ee83851a01436e86d8555184e155c8718c32a4a3175c2aa85c90ab2106491bc47307d145ce380928ca21303c49f350e389fe16346e950db8aaa155c2d350c19a9634cc1de8ce6a01b10845a74aa195562a6c2c68aa09fcb107c8714fb98bca41727d1c0a106d13aae7558f149f273b2c12a8df49d573ddc1da8eaa9e971a1c2958fd9266d3c8e40b87f71051386e70884831f0d30f67d18f9308fe386a61dcf851dca15dc2d78fa0982f18a421984a897f3407c3954be18c3e0144025843321812f7e3448fe497a31864ae94b678c461a6caf8448b8c3e172c2458652961b105420f849e95e7427c60b95f495471794308868715462bcc1d583ad260d2bce55185e50c221a1c9bd94bf24a2210a551c5e525b61af2512d1511682444c5a3431386263e024abc52f0a6a2f8237cc6930726446a37bc68926151b264958929005d0d4e36483530a4a1bdc1ce86f88def1b2437b852502aa4d4c9a8852f12ad1bde1ce86c986a62dac2978b4c86a70ea42928a2506a614944ce8b4d0b321cac46f88dd144a1ad433186850cda1a7455d84ff0a5a1bdc59986e70e12436c21e929d0a361b2459185df2616491c5ab83d30ae653fc1e881cf1f712896292899d0cde501c599852d169926760aa8bdf0ce219eca7c46f996d6267c4ce93508def1bdc37c866f0ba618a428c81551665265e1dd83b51e952656028943289ff2d9c27f8bf9132e2654a9f8aa315e60e443308a2516ce13fc5fc8997132a30ec1ba8bd095e72d9c1b483a10a5e30f2551caa316ce13fc5fc8997132a3c8c97d8c3c954719845128b6709fe2fe44cb8995161a1494a9f8af318762a8c1bb8bd1a5f62f42586cb6709fe2fe44cb899526a119865b384ff17f219845b384ff17f2265c4ca953f18761c245868b67047e13fc5fc814b22e60e04806510388f214b425684c91f31410e21684fb2206142a612c627041248dc0cd82a0974b1c1ca4544ff89fe43345b344ff86d2149c27f8aa318761c241b98c250d7e20b484b8ba5229d309661e8bd11e462d9a27fcc3b09fe28945b387e5187a3c8c1ba8bd1987a4c8483344ff89fe04d4a628b66974b1504af48bd089ff30ec27f83912a8e2d9a27fc995132e2d9c16391770286051c8278c2509fe419c61e8ba52212140a5d2c427085610b45d28bd10c52410a612c997132a17ac2f88c24a20f181c1c1823f24aa1b5a806caa306b20dcc8064c25abd63092244c42d2bd244042444f23872653845864c1988664aba60bc41307f92f8e2c488288a171a542854b918d6a582428c41e789a613542e581e68da70e2c36945158a3e145222bc541229d114622b85b708a12d3e2ab85550b59) (ReplayFast.packedGroup 6 0x8a62ab855b0452082a4d4c9a9196e359a7ffc179228532de19d8d471ffe32dc898912524a944c619d91311a8e3ffc4509254a26319e42ec836b1a8e3ffc725945e996f44c49c38cb70676351c7ff819d0322069c96d8a590cf215542ad86671c960c1c1849263266d4e1e898833b1a8e0ad433c85570cce0c6468c8feb060e2962898c33b0686351a7ffc04d009e576a4d4c33b0aaa4e1c4d4801d00be44c44518109192126a69c388779352001443b88a124aa296243bc37110ee49544f449a99ffe26a492a8b709fff0dcc7ff53918c1e18d265dccb1198615dc65d5387856a155c333833b0cf20c1c7f585cf0bb215542ad938700c6018402581ef053600141589083133e1c049f65387867619e433383091c9617642e4962f06d658cc35c9391270e523c13f92d922860a3c3828d88ac6719e42ec962f06d60ad42ab866706760c1c7f585cf16e2001489792db0536065414c562f867619e47258667061203acb0ac13d209d58161a195eb83ba33faaedccb706323462aced12f1a7d513603a807706ad4ee69dc8d9a86770cec15a92c9273550ee6de840f1b51118e2aa855908c54ee66d785771a414d8e2aa85590a3a0fa26d2cda51ba54a562f5944d237d303e68293fb1a390cee19d8c0f0e05438e2ab855b26c5303e60782b50b921b3422d835886770cec6e04c0fa1c6303c6e04fff91420dd47ff4c0f856a19e42aa855b0cce0d643818005252a4ee438182b506b2172433386d702560bf40bc952f2c2a303a871c133056a50ea19dc13321c60cec15a85cf0b9254bc32a4da59a5615dc6d253b9856a4ee4099943ba8760d7a9f3d45f1795371e0bd8dc6a7730cec6de50e38ab61554871822d03de001419d93b90e02374a9dcc55b0aaa438c11681ef271a0bdc01e8557277258142c5899324aa1caa9dcc5550aae30cc613858d09fd438e38390e2a74f08c4a84526d9ba636642b08d12a4b74e9c67a50e3867615546e98d991a2615849f38c26954f309c8718aa6a4ab176433c95eaa0f715542ab842127710cee2ab82b5046a155493685ac856b0ad4ace85c90cce496c19d86d10d9e05d483d433b8676496caed85552b3a192c15a80050ab625742ec867924aa1b34290962f02c60dac5ae914d165158be33c85550cce0c349d58c91153645345345255856a00142aa8559284a0cec2eb85c90cce1b5c22d846d070a49546c955db8b9e1724ace86571b7a107c27b813302624e5292dc33b056a0014ace85d70aaa1724333912f24b61934328962f143a4534aed89f6ac5f34442aa96332c5e30ac0ee8aaaac5f1554b178a9b069a36f4b168d5eac5f0774b1756339a2219e42e4866708b60e2c6bb830d04b205e4632562f8bae1724333914d14d2576e6de91bd29323d3292dc33b056a172433386cf0a42496aa9cc42312ed496e2ac855507d2172415a86670da2001490b83851b3249562ab925507b22eb44fb8ba314d21a2497052558aaa2d7283dc5cf0b92195432c938b154308d4806497784662d3a20dc5550aae25dc50e433b856a0cec20d8aa109da36e2550c005225e176433c85550aae199c0b3817d02f20dac1868aa1192258b46b88b5d06e225da630c5c90cce1b440be86ce88370ad4002833b225e56742e486670836194436886cf242e05a40bd8c61218a049c02f806724b531862c4939888370ad42aa855908360fa42eb85c920f5106e2eb85550b92155c238841b2bb62e7220dc2b52b3a16242e485cf0ca6001419d912f0aaa155c20d94f318c21b34ae78b5d12ee158412c8c5898c331846d5844b1b2544be2aa855b24a90cee2c482b52b3a173c2e48655067654e4b178557056a00144bb85550b92156c22d912eac5f1b34b0ac557000a25dc2aa85590a42576c1f483d91a6a316412b8d68aa73172415a86670b9e1624ace86570caa0ceca9c86d70aae00144bb85550ab60e2c897caa103e644baa9cc5550aae156436684652bb605cc1f483d91a6a33a46c1c3bb1ad10cee15a959d0b1217242e786550bb219e42aa833b2a72360c366816706d62d726c1c33b2a720ad42e486670dae05c469d8cf1076a0e8c6c1433b8aaa0ad4002866d0cf2156c0f7900503e608b419b833b03220e2c96d55398b9e17242c4959d056a1954607c0050aaa28746078cfd189a095c68086cd1a19303e0028555143a303c628825318aa1b346304c0f84aa0964a9c8d3088373424626844b1a090ad6381841b056a374a20dc41b2b3a15542ab82350b5a108c607960ba7b63702607c235201a303aafac37314b1303e2e785c9181d4e1e01c85d90cf24e1c1b59391013a04148274cc984e205946644fff8b9e175c33c85c914b2228c7ff89beab9f31546b4844b1ad94e461ba89e8a4b719b433b86790ce6199c8a2828d22e70a3c19f512f83ba3432872cc4b19be095466d50c190f621dca2f441ba2e6496c96d841b204705f49c84cc9a4860e3a20dc41b0cf2199c8b9925b199a0c2c96d85d90b9209f41c7902321ca332466f83b307324302811c877225d333696d817b272133261de902319b531266648ccd04aa31229f2c6770bb219e42e4855b0ab209f40bb809d02ca497a92dd173056a567492d93e4a86b027414053e5a7ca33d43268cf6a7cb50d41dc8d5f260719346b1525bab3a0ac420d93e50cf2199c92d838f1c960c2c0b0810502ee)))) (q (q (ReplayFast.packedGroup 6 0xb940e3811f278a084c02382a51b32303c3878d650eb609340fd89a91b2e15dc6c59259184710546c74c0f8aaa155c2018b051846365a582c40308121e0e92c8d8a8ebb19e433392af06124f4a19bc5550aae4f6c6cc42e1880625dc9e642a58426331468281c719fe34d458282a519d21d6c1a881f8854b1d741528783160a33a419b8c7b017631641708ccc86a30c6418a8cb9032235ea170cb0519d23314682805304260b841d583511af60c640c88cb8866f2c14674875d054a1e0c6628d0500a6084c1478d7b062a0eac1a88d6905ca05b464e42a5998a34140fb834d068e303c63c926719720a9469a833719d22c161d980bd27d235ea19bc3410cda19e40c78c7b018236345828191066d33166628d3519ff032406283b719d23164666c1711ad133162aa855b255e498c6b48c5907720eac05d8ce91af6065463d4c79868207dc085929f068e0d341098d05181e071c93381f9049a0a943b28d350e9231e46748b051b1a031c62c8cb7018231ea65bc5d70b9253ec8004b058aaa155ca3b8d970b1a165c6cc8651160931e61dc80c31ad2307462c81771939308e119864d0b552a9e08e810292f344bc126809688370ef469a4365817a0324639433b8bb21724a1a4303a7d64fc46a341598076056215ac58d0b1613fa125c5cf0bb2540a045c3030722173c2ec95030606022c55388eb0722106c125833b056a173c2ec855714b22dc41b983431a8e0d944bc8299053a34bc7f583b527ca063c6714aa786060e442ec86792069106e125830307220ad42e785d90aae106c7f58299225e0ac438094fe92f315545ae824b16e217ac2ab872b05460ac45b5858b0c1e21de31a90471519106e19d86790cce0c2c725830307220ad42e785d910ee013c86d841b053921de19d86790cce0c2c72583030722173c2ec82a10096106e08280b1209d0d964f4855516ba0cec2ad81f32bd62962125c00504960e2c19d867906ca33146ac8a5886cb156c002855503e60d942ec867906060e441b6808b0676106cb0290c0883715544bc8d5886cb022c19d855516ba58144f4424b81160c0c1c8833b0bb219e42aa855b06ca2d744f4824b03e6581452c424b8b9e176433c866704960c1c89782988453357c18a8d288117022c20d870281170ad420d8b1706060e442e785d90452436c15088c50aaa2c0c19d86790cce53fc15889d5225e0dd46b18d131af20ecc0ee8cf7148a56f4185808b06d9106e114833b000a106c4d48d630b92199c36786d106060ecc0ba8cf68837106c1148005225e0ad44ea83030aaa2c0c19d8d5f1a220eac0ee8cb71aed106e15a8557161615546118b0284530ad42ab8b0b0aaa2c0c181833b0452308c6af83b11a7d08a61818391056a173c2ec822905310c0e19d85c90cce21dc5538303271635e420d81750d9d106e19d82b5083621dc55383031af24e2c2aa8b030cf2199c58b8cff0b12358c8958835221a53540eb930b2a192a9e15a841b118623141b78aa6860721dc18189770846370243bc2b50aae106c585855516060c0c2c4887706de31e458b85eb225620d43ec8ccd054619349c88b10999b17642e482b50aaa106c5818c79162e0c0c2c4887706de44ac41a910d29aa075c666827d067605c48114ccd856a155420d8b0318f22c5c181858910ee0dbc8958835221a53540eb833b0cf2199c4ea89a9243e2914185816d199931e6181800508360ad44ea88770b12155c585855516062c5434492e1196d26a6326912490ef0c0c15a841b118a1554581833b0cf2156c33389a9162e00144ea895d060e291443b91189353162415a855716161554581921103ae26a4151864d1622183c8244303856a155c20d8b0b0aaa2c0c1818c238b1a2c52181c2b50836230c2aa8b0318462c5c00289d518f20c0c68881dd196f0e2c5224303800a15542ad92af060607ca63cc33b1abe0ad420d88c50cf2199c6bb8877076e56741834c23856a106c2aa8b0318460dbc8958835221a53540eb8dc7056a1554581833b0cf2199c9cb8fbd1489308e15a841b11862314553d255158126a615a855516060cec2ec86790b92199c13d830713aa308c522441b9352106c8738aa7196e53fc15892af067619e4333838f061605840bb81051c9636244778c78a1cf32dc55389a9255e0cec873939900763562873caa712ee01ac6ac50db8aae156c112820a9ab3436c02785cf0bb20e7487390da996f106c3814aa7883626a419d82b50b9e176433c90f9154e33146ac8cb724be4c0c14d81950e064e2a981c2b50676155c7f58229272a56f40c893e4a4bf2a9c2ec85cf21f219e419d8cc521b719e49f34d5988364e22662ce4b11410c0e2ec85cf21f219dc33c85570ab615647f5830305360a6405881a70342497a553caa7083633fc662870099ff173c2e4865521b52a9e15a8589196e0e74553408b8076156c2ac808b01d600ba65bc5cf0bb20a641148d86954f0b5c20d89a9071e0d0c2ec85cf21f20cec15a85c91a96357c9cf822904fa0a6c01c81a727c9106e4d4838b13520cec65b9337083635642e486670d9e05d49c5441b800a155450e855714460cec2ad81f319fe106c553858b224a357a20dc33b2606001419d841b1abd4cde2aa80050676156c0f98cb72262352cb02839d16b935663668d58a2630d3c5555125a97e543a65bc2b52a19) (q (ReplayFast.packedGroup 6 0x316412a82aa866f34d402c8d4d02e20cda24dc1f919aa039402c8d4d023e0224081873d0e5203f42aa855b0eba07cc69a824d0556316413a8337876e35a2155c07f018a025a044c1f919aa01646a68089023e03f401985550ab60b941718d051ad21d749cf81f3201e09d469a8d97049a347462c80c5008e4f543938b050e3907e60fc897919d107e602c8d4d07660ef46bd8d350516056468e40898aaa155c1068221043a365c69a864f084216aa02cc059011233a40fc8d931a6a05a46c142a599fe35a2056c27d071d02264bc81f880b307e402c87390aaa156c0568c590072022493181651a0a35a4173815b19d2047408180e101c6413c0268cb8815b02b402c8dd5066e0aac63d807d054a025a155c337055607e402c8739196e126c674811d0206038c0cd8cb8893719e4333812f1fde431219bc1f9018602ec674818918f50aae0fc82d7271a34141738d690556030c0ae8ce885570b5c0fc80591baa0aac04b807d18f6068c6ca90c5024e0c3e5aa8cb8855702b4152c24d054907e60fc805919aa039405687390206045c6c79411197107e602c8dd519aa07e462c830f055634d2187c0c5066e4f52155c2ab19d20b5c09790c4855733540fc8c59015a01646ea93d7049a0cdc69a82a58462037415c86511b3107e666a80e5054a02b402c8739055633a408e810305ae4e346828cc503f2085c10d8d3520f6365a152c047054a438c68e42ab855634d41878ccd01ca016439c810305ae0b9c9c68d04861f04bc05680d7007201643af81171b1e32e420f8ffd21e234741168d0502e235a412993dc855702b401c80e500b21ce411882ab0206045c6c78cb9083e43c2155c55b0aaa498c68282e7199907e60568cd501ca016439c8ce9023a040c16b938d1a0a0b9c6b481f91a6a1fa4328835918c233220fccce9023a335401980c90e3a1ccc6978039015a03f433b86790ab615640258087005e03ec09390731b1d02b602c875f006602b468e80470ece0c3c69a8211181e33a408e8d8d093607e438e873305560eec12683371ad231642eb85c91e9a05948008cd51a5f4fd463d4c0f861e34d402c875f015a34743b38dd5181e31640b98d92981f0cdc9ea8cd512f3057c6c943378aaa156c126825525263412187c0590ebe02b468e87671baa0cdc63d830f18b201f44bc8ce9012e09348978c0f1a0925e619b8c7b061e316403e80590ebe02b468e8767008e07e46c68dd5006604744bc8d05287a083c38e87590e6602ac25681c0861f0cdc63d80590ebe02b468e8767008e07e401985550ab6498c682820f061e059466a808102e233a408e943e861f156c2aa92631a0a0cdc11880ad1a3a01643af873901fa173c2ec86790cce35a418682e727ba0934697808919aa0394081811719720c3c1504d2f8bae172406a846d02ce05cc66a8ce9154f03945534c798bae1724138817d08da400219bc0ad1a3a01643af8767196e07e419b8ce9023a31e267fc1691b2531e6682820f051e35ec63c8311063a32e4093952e996f012c11880591baa15542ad803d271a07bc93182d7049a316495693d5022e33548848cb8866f01643af80ad1a3a341419b8c59181f303c6b4825927b9303e0ba8d92866f05c465b83371ad11d9e6c685550ab6033406080c7019634d463d8c5919d205c49318cb71ad2341419bc24d27b902b60fc8d8d015a03340608d35051a31ea0fcc4030ecd02b605690e3065e32e408b82a5062200cc38f8747183902b62aa855b03f21d1c39a83371a6a0a3463d9421015a316423c847f24c6362c68294330436365a19bd0e3065235ec2aa82171a0a403c17b83ad1ad101663a1805903f3303c871405980663474023805903f232e408b8337198a1c6467f8d2f1b1933fe67f841f1b1d34be06680cb1a6a372c6744cffa2fa363a662c5570ab2100c3b38aa11b2e10244c8c3fd1b151d9e2aa8557132107e63b381f91a6926a605d94208ecf1d9c6bd85cf0bb20a8c0d3829a932350549e647678722173c2ec81f90531126e2aa85570c5e18c42d38d9683f3049ca9780599a3a1d9c33685cf0aaa156c18889a90656016437d8d990936365c10a81f9038e341411681ef000a1c0a24dc5cf1b3217642aa855727b60a6202cc3110ece15542ab849b00b204746748d8f284e362ca148d970846505224dc32b06221d9c01985550ab60cdc4c88d97160a0d440fc81c71a0a4e3411681ef2a8e126c63d80bf017633fa24dc5570ab21cac2bb8d8b093610024c8c991024e013418880470ece331411a85550ab600f403c900d0806363438c80c7019a33fe62c92631a690cde10882151a6a0cdc6cb4991824e01342aa855700e233fc1078211042a341469a8d97132245ea67fc0b900e2011c2aa85570e322c14a0a8d96998b50dc68249a986221d0c4d44b558aae15642718d8f16aa362a607c32f062226a660e8cb886a3011c10a8718854b011c0228d1d065e32e20acc9a9054a048408d8ce919720134074818f02b10a961528351181e084c02385550ab631e48979263049a316401887190e1e37543ad81f9001a025a63cc0471a0a4f3c0e3916c86a3303c4d4803b0426011c2eb85d90aaa156c18c8315197235ec02680e9209e0d440d3819d012633a463d8cd524c6048463c93f5279e47ca607cc0f1b3131e605e93e893530d043ae8c9d1a0a) (ReplayFast.packedGroup 6 0xae469c42d185a236741718189000e36e42318da9019636f46568ca300660bfc3ac42e3800e15549b7800b068211a44bb8c5f0312001c6dc84631b52032ca1d897905c6111c9cd899119b22e7ca0c4991800e36e4231943b08d2317c005834112ee25e41718447031236a406585550ab601dc0b18cad0e32375404d824d03de342c12c81691ae125eea2187188eb31d640e0818892ef00cc01a803112ee31124bcc767065e4e92234c0071b7215542ac93c68017001c6dc800b0aaa15641f4846918bd026631782b88017062415280071b72118ca1d85551b7a25e46518d5300164dbc6ce400b844206240618031000e012417f872700621c6439c85550ab615649cd83e900ee111c04c8fc10016093408181ef2b590b46168800692f306240618031054a001c6dc85550ab20fa49b7844702c6336403f80990e4e25e417f8d9c92f308846a94977989a4f0c6294159809a05623c1c0c9018631423b3c049008e347a171c2e3000d0a960908d528337032c9c94189800e1d9c0cd82a5273606240b59250880719443844189807e4e6c0c49250854b1d9c003819b02de0a9219bc55727c60cdc15a859715390a96025803f0ab6156420180b1005d066e3b3819b000e19b42e785d70bb219e4641846318fe057c0b98175054a4e6c168836b2a2a31f425181910326321437d90ff08fa2caa3b3c007293233ba0c4c55b0ab2012c043802f0cee19e40c7818901f5100e02586770cf21c2c0c780fa866f155c54f93e2861f173c2aa85c90aae169c4bb8658854b4d8c86a419b800e0cdc2018007273610642ab84792022066c15285590aaa018c1f480a7000e0c3c01f866d0cee19e433986670e16064c8a280fb013e413a394c38703dd100e2ab8479202233ac23f8728866f001c2aa833708064dbc6754403800e25ec201470b82765852201c0070aaa1564a128767014e173c2eb85d90cf215542ab82d10946368c20182e3088e056c0b88cd706d62cbc395840f0182162c38584ba8807100c17147678aaa4dbc6cd4337800e0cdc3b3430f82d605bc187476792f652646d4441b8aaa155c20d472992f633b220dc64f21050cbe19790e2866f001c19b8cf1018215542ac83e9088e11a49518c4a866f001c2eb83ed0b9e029c25584a30aaa156419b83e908075264223949d18bd0cde2eb85d90cf215542ad866702b605cc0b8816b06d635cc65282e3235a4a5c2aa855b03e634341738a48861f175c2aa85c90ab248da171c5550ab20fa2168c55526dd0aae29790fc854b36b423f8da083f336ec6ce84e3197d03c602680f1066d066e24084831b3503ae952809680b301840318b4e801f066c1b44007801e001c64e803b0bae176402c804d01d2064c0cf81ab0352413c6748d7b012605dc1d78d6880b332e4075805919a903ae0078007193a00ec075813d034a092c8274059800e327402c816f1b25016667480591b25077e02591fe80b3039c0038c9d02f605e46b48c5900fe01649eb91230e45066e2aa855718190566074904e819b192c2d3400f801e364a044c12d20e5003e6ca830f011233a40038c9d001e05ec6b483bb075e1ca469a400f800e3274074803b009a003c7ff4089800e05bc64e4059849a096412b8d05225e34d2007c00702c63272003c00700b2353407e821d043234d43ae8d04800f02246c680591a9a047c0038cb901c6056462c819b02061cf40078761019a1d9c69a8d1d2ba6436a0cdc0591a9a15542ad82d705ca0b8c6828d6904ea07ca0acc0071972038c02280891b1a01646a6811f01fa00cc2aa855b018e003c08182d705ca34143ae939f03e634d46cb93cd0335003e0228d8d00b2353408f80330aae156439e871f0806101c4c840078112363402c8d4d023e00cc02681f905a21cf40ac800718f6010c38c875f05563414172826502063354070800f03be0cdc62c825905490cde2ad855900723daa155c0891b1a05640fc80591a9a047c0038c7b05a21cf407e86790cce0aac16b83090206039467f8cd48557016407e875d1a6a010c6a6811f006615542ad939f03e6365c0cdc24d277d001e0448d8d02b20b4439e81f9009a01646a6811f006615542ad819b1a6a001c682803d22123354072810305ae0b8c807939f03e635a468e8d97049a09d41a88c591baa0aaa003c2d10e7a066c69a80891b1a05640fc804d00b2353408f803305ca09940818cd5000e003c884871900721d7c62c825503bd066e02c8d4d01fa1d746828265033633520acc0591a9a03340608d3518f6056419b42d1811236343b082d1019a03043b38d3518f60cde1468d1c85a302246c681f900b2353408f80330e3e01246c58c23006602246c681f900b2353408f871f00921e0a0fcc403080e1e0a044c0591a9a047c07e86790cce07e466a80e501120b5c18581030eba1cdc69a872f066e0b4463d433780b203f433c866701120c2c3ae8d351a9a0ef41d88ce9032a35ea044c0591a9a0cdc674841b066e33a402c8d4d12f2022463d497987661ca61478d7a81130cdc67481f919aa039402c8d4d023e022408185ab8e6e1cbc24dc0bd27e90cde0fc8cd501ca01646a6811f0112040c39b874d0b9e175c2ab8559066e056468e90db2ba64ce463d81932aba020409c8d9515e643fa19bc49b1a0a07e466a80e500b2353408f808902061cf43948d35066e))) (q (ReplayFast.packedGroup 6 0x557c0b581c703be078e29785351279077e29280c900f205ac00c83fd13c21494aaf80c900f205ac0e3853912420f64492803f09e624b42d6858d1efd071e00c83fd0a4a06244a989e1033724e429689608313149c4b0416b8746006429292b30c4e3edc10494b5266602dca4b909f052e08ec32782b882b719fcab1414d871604c209dc38d025d04c60ff82c51ea504be11d860727b10326292955f00960144064812f12763efc1d180f0825f1494aaf80c90a5a258a07dc04f009a19ec337833e81e3013c02585dd0ba60a82064c52501920e8c9a985390a6a050448d40c980a2013c02585250c5a3f74ac640bf88220f1205cc14d05aa2f2a043c03100864eba02ac525229d014e006805500a632bc0b98cc080af1234087405380aa0034029816b02f233c2029c055001a014c0ad816719e1014e06480550072003402980b9000e0f4c33b86790aaa156c07d805701e2323c63680e3018202fc6768cdf083e498c066808719b6496c66e812f02fa339417381030e7e4fea097c00d19e103c633b867901f6032402a813102e603c406090731b5503c602b81731905032602a80c902e636e2064c00d19dd015e01c855b0ab2077a02ac055018a015c69c805700aa02ec064828d1901032607880c900ae015405d800d19de04bc09d952f089a322209dc66d0b9e176432893a7000a4ecca69870481e3032402b813b2ba6436c066960901e244bc00281598806370209dd5d321b632fc6a983191a4503c600385550aae342c93b80f11b79032602b8055018e36a202bd3bd0192015405d80c700ae31fc0068ced0b9e175c0cb849e8193015c02a80c7018a34dc05d8c7f051a0034676866d0cf2032403b8423082a4ee409d8195067e0cb209dc055018e031469b80bb18fe0a346908cbd000e0f4c2eb85c908e215542ab8d4f2ba60c6457d83d91595032614685570ab20fec06440f18ac22bea064cd9b197a173c2ec93b309c636b202bd49b083e015406280bb001a02e46368cdf00ae124c267865119ed015e00a800d19d632bc2718cf280ab015462d800d1896015c0cb8c430182582462e405780aa015c62d40af810202ba02bc5d70aae1564b04909f0801015662384e3001a312c6318055032e310a02ac0c118ba0034625949b18bd0036061800d279201540448c5e80ab00340618055188e4f2405e8c4301920a3462780cd18ca005462d857700ae012c05c86790aae199c6228c5f083e43843ae8c530616574c62682e5063228f202ac0c3001a03249e480cd18ca02f4621828d189e005462d857700ae012c884805480af001c2aa8557007a259c2b08c4c80ab030c00680c9017a310c1468c4f27920334632801518b615dc2ec86790aae0a3c1b6872a801b032c00680c9000e066c1e98c791ada0a3c1d78d7e801b02f40068c81017a0034b048c7d000e03240668c870ab615549318c6f0ac200e405c8557083e0154635808718e215dc4b490e12ba631d418c8afa80ab107c0788007017a0034b048c7d078603240668c870ab615549318c6f0ac200e405c804d0252438403c8c75044a31c42bb80550f3256a4223938e80ab071c02b80550eca1d8c3ba81fd27f60d142ce40f1817a0034b0480c90ab615549318c6f007203c4a0880bd001a3202078c479017a31f4078841f190103c605e80c9019a321c64080bd18d6001c2b080c900aa02e42aa8557010e31c4a0585770f3a25a43b290e1254e31d2043c04f21b64384ae94015891e043a006c00d009600e4043813b209d0036064828d019a156c2aa92630cf2155c00a80b7051203c40878159001a33ec68385770e5505662ab8cbb0e55043e2ab855928a9003600380f10ac2021c0648039051a19b433b86790aaa155c333815903522e44a699609011600346538c930312327a006c0870cda534c04586790cce19dc5c880070ac2012c01c904f01c20a342aa8557001a0b9c0878d751a3235ac0c4c5350aee2fa2087c0070ac2021c1468057017205f413880a5088e043c3cc87651a4a367c0e392cc821f001c1ed83c31b3d0036029805502061cdc39e874d0ec24fec0f18ccb1a4e003429a813881e30324043828f002a012c01c904f01c20a34066855b0aaa498c0298055198634a46888d8702b232a46e9865101e2040c39b873d0eb61d84a1b9267045209349d340f19952156c2aa92631a220b9c9cb87e91aed0336210841a802b0324043804b0072413c33b8679021603ec14780cd01c20324146804b00a602e40878015063a0c646a5823102563f946c040159a360c5c68b8d2304620052066c0c9051e05dc025828d0ab6155493180550e921d9406680f11a360ebc68c40f18ab61554931803900aa02e418e83191a06352c0e3823120f604ac0fd80791b0e104c2bb8d7c819b1d9406683af1a0650dc68d40cd9a3250dc68040c98192032c33b867906ca1e0c69b804b010e00e482780cd021634ec0b3817901f5033665980f10cf2199c336867703522e4469d846520020014291400b8aaa155c0664007800e526400395570aaa156c0058189041a36f4168821f271a07bc69c82f7000a498ca4787091b810b466de821b1a15062600580071b72118ca1d8189007e15542ac8da91b7a032c17182d1278e4f0c9cd83e918be058c0388077088e3364a189419197e1cb40ac878b02f60cec25e862f0c62) (q (ReplayFast.packedGroup 6 0x12f696f88b88627558446e81c710d500661ec806900ce05341af803f00d6447400c884f068e13dc796401980d2019c0a6835f007600f400c81fd87160c1200cc3d900d2019c1af8039007a00fc03581fd10fa0d1c75b8deb04aa096427b8313003107f601e803f03ba0bfc75b414d80d2019c032806b0192056c0fe814d097a53cc46788d700d2019c032806b0192428c3e987b90faa443400b86870d5a153c1ec85ed16ca458c2b18a2b1026162416f92b3112512f60ad896f113625345b281dd06bb04ec43741fd82b6019c01f806b05c6147c27b8f7d07b2235a0cdc35d00d2019c032806b03fa03240cd80171342111c36c8fa309ee106c83f89331332447443982550032148c29e87031f59006600c8fab0ca23c3a1aec06700d6005c36c803909ee1c0c6fd41fd80ce01a4472846906ba07f20cdc067007a01a403584bd11ca11a41ae819b09de3ae225ec9a1088e005c0338065007a00fc034806b019212f47d184f71d8641fc76883d9089626644b98ec90bee3fdc2b744bd80ce00e401e806b09ee379224fcfd71101124e29a91fc891b0e144704469858e1a0a231c98d10ce224c211c1dd2421106e7e88fdb17a110461228209292d0fee494911d10b10fe61c98347077d0fa62988bd087b744744b543c582625332196c2ff11360d0c45d42ff868e0d3443e42d18bca0b42171c245103d077e1b0834d00ce01ac27b8f3c82d70484715401782d6005c47540878a3a3e9a00cc039007e0cb200bc2e305fe05ac0ef862b00ce006403584f3002e557c9be8a8b296a068c0cf83f90142021c46543838f721f2c1b3c4db151213a2043c06900ce019403580c9010e25143458366810f01a4033806500d6032430b803b007200f401f83f11bde3b147198f7b1caa1f347058117183a103410d80870e8d005e035806709e60b8c17f80a10d16005c29285410a7e22ac457836786f21f4c3dc87cb0f7e136c2748fc71511005e034806706be0ea4032801900d6534c2cc8671002e0ff4341836510fa22ac1a6852d1e710b8e17f816b03be0b8c033806b06221a3427980a10c560d9c29286e90a8214fc46588cf06f21f4c3e58ef109ca0fc446d43678752019c032801900d201ac2cc80170e560ff41b288cb0a5a546a1b2c0b71fba525a17fc16b11c10b8e17f880b1176019c00c806b0752453c0cf853f09e6430c2a0894d12b6261c1fe892d07e20b8c82142ff80ce01ac27982fe865b56447be41df82d6077c033806b09ee0cb219dc69b28c50ce61f88f8e865b238417fc80b00ce01a4452835f068e3cf2171ce55063a3d920efc16b03be2382168c52d2b5509c634a81fb87e213920efc16b007a00fc0ef911d0dfa02840fd88e505a2213c3fd88330f7e09c4454868b21223f1c459954b10f909c601c803f0bf6476c13842d190a656d48bf87fa84e300e401f884f11561fec2f9883715fe1c4c457843708e214b4ac041fb8142019c03586fd223a019403480c904e207ec472427191ca09c488f87fb10ad09c60508833106e1efc3898549037609c416296271c9509c601d8039071e05fa0fdc69d00d2019c032806b01920e94aaf911d0c5600e401e803f0bf6476c13881fb0ade1d2c1b382d106c219ac0d4833883f700e401f81fb0d7620b441b90970e26151c255847108d6109c2838fc5128a4a2c4a042d18bf600e401f864b0c9a48ac2384271803252d20efc16b11ba02840b5806900d6077c41994d105a209c42d842d182d6077c41994d10fbe019c03584f70512165c7388fa905a200e46fc803d1d9e00ec71d806700d21c241af86cd1e7653340978f5d05ca096442642d1807237e403f803b1c76039401e8ecf007e3dfc033806500d201ac06485490a8e0474a0d87270e76040c13282d706c23cea0efc7bf2b1e165c0ef828991ae09c60ad88e484531a242c786a2838f0e0c097416b80d2019c0b594e106be0e7c92590cb070a071c0fec8bf113e26840cd82bd0d1a019c03584f72a2256d20e3c16b073e091409f836d0ce245740b590cb027e4924122862b073e2a3c292836d0cf219ac1c2838106de492ca708067007a00fc03581df09ee1afc4169097038e148c2fd857324a6109c7e281fc838f3e8c35f882d212e01a4033835f04523cdc1bc8541038d08a635588af1116253442e94e5106645620fec8af129a2d7c4a041fb8bd617cc43041df8d721c220e3c8ab125a0d14443419b917e227c1a289a082d7019c03489a502d613c491c94f306fa1c0c4508361069a3d020b5c8c3134a05ac1a74189884e4cfa075c07d017603aca10416b8d060b1c47540c9819201e401c803f0a4a557c0b58189038e476c0cd8039007e476c29785391239071e489852f11f10626064807902d6062400c85252abe071c48985350a7223d447889e103be0ff20e3c0c900f21494aaf81fb038e066c292853927f224620fdc3a3019201e400c8525016e10cc579820903f5077e2d892b28313032403c816b031214bc7d14189807200f401f85252abe244c30083670ade26940c485af23b6066a0c4c66b074648820b5c3a3019201e400c852502d606240ef80b7087a2bcc95982090b3e07eea4b829703c708ec15c41df803252d4292955f0336056c29c89251266447c4199601057656fc46541c78a6a14cc49c41898a4a557c0f1818912a505ae06480790a4a) (ReplayFast.packedGroup 6 0x7fc183430d83fe0c32184c1ff06110c0633286670cd2198c180474791a2545a39fc6892635051630081448e6f174c961472d8d5e480a380c5f72c191a0e0ff8fec8cc317dc7a8459d83fe4c222cad40f0a8a43da2b9c0e3020515be22583128ac7005c2ec85948a3710f4a374501870a4dfa25ec43328dd127e2e385cb094512762ff845a891b04843534469a1464bf48134463a2a2440440b43fb893a12642ef430b83fe0c2a1fcc1ff202d0f6e018897a85e3089c09582f106ad0f1620580370196048438c43a5806202ec3874389825a50721bdc3f125090d762bc87f70909024600b80910c9e16a2196c0b70c5a0e748c243138186506217fc5e30d164c1216cc6130fb21ebc25791a883e30e94a3241df802e19d486790a4838f071c74e83b11d1d071e1de87ec833712cc2578b2c82b709e413f81cf03e1053600b804d220904ee18b8c1c8263456c280412f82d23c52035c1dd1da101a622f902106f1019e1ec8f80807f1a4401f40658d2214bc997403f8a5e1b7201ec2bd247d00ee3ff901929a100e61c982a70f1a537200cc6110c69005e01e8017003204bc0338065007200fc034806b0276032409893f7105a3f0c96b8bd1007616249598981124a476c84889008077005c00c812f00d2019c032806b027603243438131105a3f0c370839110661efc01e93f70a9e00ec12686b90d5a1a941a088130576535c7258462827704ec452813b007a00ec00b8019025e1a1c01c803f048a11a443e8fd703ba20d457a910d1152402490f88b50b2e155c31388b91ff2476c4579343115504ee01d801906ea04bc1a3812f007a0064ae3912a8263006401d85f30d7a0dbc2788131093d00f601d8017003204bc343806700ca01a403587fb106620b43df8fc30276032496b901f231200f401f92b31302259c2fb856e8277005c00c812f00761fec41987bf0d0e04ecada803d007e22cc45c85f70ade1d2c2c482ff0d4904ee034806706be005c00c812f00761fec4168fc3049a1ae436c80650c5e0a9ca6e870105723bdc452846905fd00ee00c812f002e00ec09d8aa30b12163c43392b3109e0e4c8e0413b8076005c097868700ce019401e803f00d201ac435813b029a21842b7874b0b12167c4268867069a4f2c352884f10360324989414d8076005c00c812f0d0e019c032806900d605340648fcd10a6562c42e414d803217ac2a7803b002e04bc34386ad109e214c234884d06e60af48fa86bc827700ec43580190bee17ec09d909110ad00ee00b8019025e1ae436c8067007e01a4035911d0e02053401d86090c06241409d85b107b227cc2c6898125660d7c45c83471e5d00ee88e814d002e1b6400c86b90e0208ec09786870d5a019c0328039007a01a4035827d27b20a8c1b7803b027616c4895882d10723f0c38a83f911720324959901f130100ee033803b007a00fc034856f23ba16241b08897069a38b43528d611d7e0b7c934414d8476005c00c812f0d0e019c0328039007a00fc034806b0c2217940a6827d27b20a8c1b78a8d295a529c41a80c90fb218d42c485970ade0e4c459414da23a005c00c812f00d201ac30486030b62512400b8019025e23f488f8aa3105a163c7e1896729ba4acc459413b87b62182097c06700ca01a4035812f019204ec12288e0825f005c00c812f10de1fec41986ad11761a4c1c988e12ad611a42dd921d113504ee09d84ff0c42005c00c812f10de1fec4168fc3212e0dd42f9901f130e155c0a68909214625340ad892d2b3617dc4b796110b124acc37f88ba82b73f0c846839311c257dc45d414d807200fc8ed8ff9125a4bbc4a6413b802e0064097886f0ff620b47e1806700ca01a40358611264a53742c488bb2566032480f8986825f006401c803d0476447427f85e5025e447c35e890906de4d62097c019223a13fc2f280170c2208ec033806500d201ac41a882d0fb23f0ca6e88bb0192407cb2b89870722290200cc12f03360d7400c812f0336077c18980170d0e056c09d81c710c20b6442b812f10d6066c00b8039007e053442e91db07f613347d142d9869a005c343806700ca01a403582d929820324894413b833604bc09d8852862721340e3888083bf066c09783c506fe0e24429419b825e006401c803d121a21cc11d93590336227c1bd88e48337005c36c812f10e6447438089a100ce01a416b81de825f04bc472812f0336227c1be83c48337005c09789a10db2019c01d806905ae0d341b087031c5a35841a680170d0e1ab401e8fc729ea207445f881124720b7c75d412f8032066c097806900ce0c4c16b836103ba00f4196834d06e23ad2196c03d069a3afc3668eba825f0c4c0ee8371091a04ba0a6c605007200fc0a6431386260f14865888086270c4c442837f118d0c4eac9838511010a2634381fda6921b820cdc15b003223f40cd9593111d066e0ad896f002e1ab4033806905ae0d341b8836111ae0e146a284f129ea22ca0a6c4370a3611d2097c067007a01ac27b8ec08033066c00c90cd051100660a68017007200f400c88bb03fa21bc11d911d0cc204bc303827d071218441b782a32806226a0fec019029a0f64034806706be00f401f81fd065a226c0ee8eb683fb00ec01e81fc80330f640348067029a0d7c00b8065003212f4189824d05720d1c01c803d007e3adc6f582551ddd)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a862fd963e8bb725144a145d18d621acc2e8870313f517463508dd10d6a1acc2ed85d1055637140e18b0d09dd280e22385229403322c0758c6893f736d467c85451ba127e6378870293e717242eb847086670ccc9b849f184ae03aa17ac1ff05ea19f24f0c26f01a9277e02480471ced272e4e589df043e084476e49df93963b5c10a8ef49397084c110821d1db126de10a82211ce9269673c82131d19268611095fa933b13f44a7499989fe12cc2588b7a932b3edca5a919d005a538a4c8cb79171e0de45c2447d987a120423e8e0c931b376423f8df0931712b4294854723ee1f7a2ddc5bb257d00e61a38038930f02f47044985a2ce57a24c1c5e70fb21e9c22795d50c6526060ff85570d3e4baa301c5550c06177a0efc67903bd25fe31391e09157012c45541cf845609b415c40ab84d6073c0f64001808a0a7c05580010e1d25ee0ff91d892ef444c2978c3092e718b4876496f8a1206ba4b5c1d30415259e36c89650a6a28024b2c52f0a4e282a4b0c1af036602dc2a14941896625024adc527168d254e219862509452536026804f066922ce3ed8548817f02fc7f483ea8ffb1ff4a9d445f88be0f6445949458a5e14d453c49439522149c5424941895e27e249ec259127315841cf4933926648b45a6493383362c742588b18925b2ac455a8f23155d24a62a28f9c924b17342e39502924707dc18fc693063d0aae87f82ab15aa2f9a490ca4b057a2aca442cac1057a2962431c61f26d10e7e4ef839d13be53841cf42c9859207ba1cfc86314360e7c50e89cb110a26dc2dac2bd07261a4c2da486393be272c44289b7073e28741c988631126280c3728a0c910b492c4ef439f941a277c431839f110a280a1cfc9210d5e277c122839f0c5628649a38599139628542a894f5241626da490ca1912421ba437685250a7e150450189fb2bd21f4c3e5837b1de22852490d14f124214fc5014921941a453c292833b142a15044fd861708c60fc44f884850f9a12ac25885892172285a48ec385259d246629e888a922701b41ab490d945252bc4fb4909922e267c2598962920b179c259863a9203165c3fb48ff87b2452c92248fd80ea478a47cc22f046a0c2a47ac5f122b645420dcc1b526ce06e2478c527221523ae57392390e552396af8898891c3167c2b548dd8a5e14d45f241118412044246dc2f703d90f261e483e681df145c077810891af01fc09b48cf846208b413c48cb8bf2187437e8652883714c420d436b86d64b3c33c82d5111d231e28f91d29187032c35386a3091a47122ddc5bd0b764a0a45fc0e7027122ee457852b234d22d65a588ae8cbb088432e42cf858a0c1a088c62528fe0fdc05b83a30542091c12182cf005e0444ad146e58d2622bc3eb852b0d5a3f142de85c10dca55cc41f448f8826123ca3348af8a5621148334891870a148a432c72b09e22c1a425c0fd06820c2209ec241013a04f4059482988421342068c43326ae03447f384a287c303749c283e1099d1b062f291a5222517d676a8ec70aee3ab22b3c6152125137e310865288cf20a4828904c86375504a3742ed863613a2131c84b05da250c131898b11261caa176c72b04c6262c1c285f50c0e0bb4ac984670ace23fc26f85ed12c90bb6131898b0bea08fc1c28031006e00cc44882ed11fe028c29090d71bb637b49ff929a85db098c4c585f52b961f143be87bb212e08fc1c28035006654ec09a836b057626141a682ec8beb098c4c58385006200dc43288af1122572c3e0910d0f4e1b044b2867f237a23fc21585f508a922ce97c86c0915f2194131898b2b2623fc2fa856784c6262c01880372b2623fc215845511661e9226fc2c71305098e2b3886506ea137c448856710ca17cc018803522b220d43b88263046e594c39544df8ace219401b803309be3f5a2b3c84b006a00dc2b388ff252a2594437889106e622ba2b3c567124617c445a87a72bb122e61b986be916b00c401b954c89bf20cc3dc84de8acf159c457d5cb0f7257822b3c56712fe187c01b8007115e250c45a8865117223fc836872a9173572c3e087a7006200dc2f8923c916b572c3dc945c915f22bc2b3897f006e001c842872a8acf159c47f911f106622ce3dc95ca8acf1cac01b80070d6e159c41a87870ff621922b3d10d0866179401b8007006a159c4b28601083922be1ba88648f5b0dcc523470b81ce04da242c69507e2185c299842d0f5a121200bc0170e1522ae00b8fe49153005c6ac48a5802e53b2450c01724a9227e00b94889137005c4ca4897802e58f2449c0172a7d223e00b92089117005c9a84887802e4d32167c017059d221600b92fa9103005c9af487d802e4832439c0172ad910e600b843890df005c9ad42cb802e0b2a435c01721c1219e00b934e829f005c0a74861802e3022287c0170a1d217600b905690b3005c94c4857802e4512429c0172285200600b8800909f005c7dd484d802e3ec2415c01720e9207e00b882a9023005c7fe47ff802e3fca017c017005d01e600b80788fef4bc4a5547ed977a2a323ced3f30da11e662239102896b179c25a44898a6612223c6c6111e35107635b91d082a3054420e478b8bda54da3c1c52f236d15ce08b85728eeb03946464411872e10423b2c53d13c11d6e1d0899c8eb307fc90a474b83fe47223a4c1ff25b119960ff92ec860f) (ReplayFast.packedGroup 6 0x303c13e49f3a63e1afa4dbc621056253622e9c3b51d45053e33b866d0cf2053c5c844a98b9e582425445cb8b96174c329448b891656e24a2c369136e4ea2452c3b31e79083e10789451c4500ce01991df0ee91c7e05e80bb1c0500c6018871f0e321cf46ea95cd27aa0b5c45242c9800e0f4c4f941f58a1e145a07cc2c905de07d2039c07700e603e2690c679225e0c32036c07500da133a494c9291d51169607294470ee9168e2d285a300f1347e20c91b29a3b1064a9340f9902203e268dc5cb0ba6195a68cc62d1a311b562fc86d49a3301cc06e82b9258223f2365c2c50611191e36586470e0934467938e811d360ef477f4cf399e61c122e8c4650ba21182414c0dd0c9e20a2686c5cd0baa195a66ec0e5288e5732664c9e104de0094a3c4c5b99ba3a4462d8e84932f265c77e83af1e0531663288704954f0394a238aa6853f1ad421e8c591991000e040807f1bad000614f80010e1e1ccc001927a99874de44ad43e187c21322038c0712c612c1e5838cc29a0f10247c14cfd83fe4baa647c5f3191d3336103829a8b731a1c96a86a485273e8c8658ccd26fe16e467e8b4712b62d747ac8fa71d4a46042a183b9075e2ca47d58f371ede18141498cf299fb41f467e4d03869a3d2a67eccfd26f2340a682cec1267a3c7a681c6910d5a3d642dd8ea51fb207f43dd8a5505ba136a67ed37920fa292c67e89db06e23d6267ed37f0c0e33cc5a1934b23862aca2dcd37f19fa3f845ae8b29227e0f6459c8f7d280216e267ecfe11e9219a40ff85b919f933fe0a0851699fb33fc67e8f5899ff2924b258a4699fb14bc3488cfd2c962cd40fe8ea499fb1a445928b1923d23f1a67dc4b312ed33e61b889e899e71c1c36a41fd87720ebc0fe4c15960e3052678c1412bfd33ae7528fa70a8a3e5a45fd33b117d08f611e802e99d30ee479e4cdd99ba0eb41d58e7a99bb3a1c1db8e7e99af0ebc7b94cd58d6a42ca1d2d4170e5e0e92666c7031f55332e59b84ad164d33262fe9076801f003c9464cc5800e0f4c6898d2b29ee49b49fd4cc3975212b45ea425585ca09544d74cc1a7422e6a187c5cf0b920c3c32945bb8a5616ea19ac3a3066932fe09990c4997b395c73085771c9132ee30f84a89973001c20684051b4532de1a3834d14691b8e91788310b7a20fc3714cb380960144250436385aa0d8c4474ca99e820ecc7bb4ca79266151a652c13f112d327e2fd9594993b41a41bc48198d7e20b484b881899273f643ed4c8f8bd60e7a179c22b05e53226a1e92a51351321e53c8ea2987b10cc7a6439b8c560e6c1228c4705411eae2d493fd0f5613da583cc3d160e12c45bf42918e0e4342143c2870522177a641cf4d0a4530f62598b069287250c1cf4c3b8102165250dd005070e403a452c24d071d165606585948fdb18443f64195832a22920b5c11d02d5250e2f58a1a874b010c1d2439b8d3a0e6a107c11d1285078610781e09783187ca8e48db845a236a2b1c6790ac51d6e29f875a8bbb15d461d435d8c2e0d721edc0c307b510e62ee8438960f2f042578b94943b04b4a114a13a2921b0a06dc0db099d071e0e38a1c842f2c1c10b49678e6a26a245fc081117d2596316922b28dd2206915888087ef259c4b28a1284ef09dc61e42af855e0ab403c41d380a2504c1fb81d298f7178c2f4839e85930b240fa4c3da7a22e6a41ed001107a029223ec47d1c3630f2239c4731dc531e62f29457151931d608e81191c3d31c6291818098df0b2c1864c6b9016082a5fbc3b91e5502f605e80c31bb111ce18c8e56886b430c4058bf687cf11ac302918f08e610d41f34c658cce19e433b8856953f0c7418c8f2a862b394c72483151c9d04e63a78138942f285c54f4c618c564782179c2f323411426284852292d73fac4b5830a81e703cc912811298b70ec473e42c986120b241824c59847a207a628c0e92a01313e52384b314992c161399120842f2c1410b8eaf04363bd25cfcbe5173d311e112896a988b17242ec8280988717242ec827e8ccb4edc33295449847172c8f64b978b8e457a13bc5970b1e2e5a134c26904ed303e2cc862b2abe51b256ec34315b930363048472981308cca744c058bc64c3c98b4bf78c5645aa1cdc39b24992fa62e595ee952718bcb0d8597152526664cc83688fc31f8431b4be597ca3c941d78f1c849f093c0754be78bca17a4acf4b0d8bfe538a0e8d37303a22c325f2c3b307723d125ded2bb2a112e7e74c8e8907563a4a582c21716092de692d90e5073d2d56003827918a234c469f893d19f92d3e21984a2969717345fb41d383a600ba252c629094a128421d83fc930f032c4c3421d8b3218acaaf916a842f087c10b821d160e3af2582cb0716092c362ad867c960f08349ba89ca960b08641108eb295f712cc25888f2925324a47d64a799e6a0ecc7b649b794f20da24d2c9b713492bd66a18d410cf92b567338de90ade3c12009c01301492a7e7418efd07723bda547ca8f1f4a10247c34a8f881e101c7ca4a798b1e301231dc22b04620c2a31cc63b0b6618e243bc5e510ed287677b8e8307663c0a50dd261225525064a089ef096227aa50bc2a3142d286631395f0942f3a5c1dd83b71d1d251608e89448b5f16bc5b38078942b101c7c64a0d845a0c324fdc12728e524e612a8938928b045c7214943823238721e2c7390789)) (q (ReplayFast.packedGroup 6 0x402b8179114208342ec85c904fe0a762aa93c31b3908362ec85c902f209fc33c85550ab625741068aa1060e3152106c5c90aaa155c2d385cf0cb227e41958ce719be0eb467241f3846a49fa02bc17b0001002633c85550ab60c3c0f9400189da0d5410692db00120834129829d00ae19e40028d97061a14842aa8359276e4ed426884cb28d211e400081671b3900066c58cad0bb2000486e432ba7de31dc699400186220cac19480531a2a00046398c6c853b083400480051b82094c29085c90b9e195c6cb85d917324e8c800829c84a7001463e4009841a4b6c004820d0bb21724129816704fe365c66d8cb084a700241068dc102fe173c2e487030e12195c232853f0a4500266568dc1041a19e40058509098e0c249cf8c9119de00246b88d0b04a634e2263cdc1041a15542ab94150bb21c0c63e92c92132297c291435582be05cc110420d9b82343c66980571b1605f40ba80c5195a05a43668007006e176433c855513f21c241b68cab0a46111c26284c7015a338c50d89cb0ece1c646ea8e8118ad02b60628cad000e0f4c2ec85550b9208b4056827d16f2026c1068d1500f20d548714ce38bb219e42e4827d19c5334e36685cf0b92195c3844c5798ae50646694d0f9b821b340058d019956010a671c30b19a3176433c89f921d132ae29f87028e3f19e4185871e9937156c2ac80b182564314082802f0162214a64cd3c325b52e662e485cf0cae176413f800707a615545aa8b7907762e6264bc3af1b1131f633c85550ab62574633c30d2755215e83c838e851f08c433686770cf219cc3339273051e215a631c6530e3d102e116840a98ab36546b8430f9b2e0c2203ac075061e16a25ccc2c9000e0f4c2aa85572b9e08546bb827717313136118927e92a724f46ba42558cf20c2464d82c9000e0f4c6988c991a023154ae782551a8d24f600385551b9a318c49e8d0e8adf0b2429143b19a7a35741d88d84844319b433981970326319210ac0071a0215846bb42138426088410a8d168427357c1098d2884cb001c6b68c550ade334210cc00707a6175c2e484710eba19e418585d911421fcc0b38d95277a33446728c991a8e34046bb8d6d1b02086413243038606339c67183ab19c91d864508d948e7b311400385551af2374c633893d1a251ca66bc8cab05ce344a12bc25304ae31321e2c00707a619b433b86730aaa156c333872903a1048608e8121192d09961e28264881717642e4827d000e0f4c2aa8952843331f414687668013102c0038037001a328c66c8d0b01ca040c39e87390ec2002410c8d528013002438c4d9d96aa24e41dd8cb09b3708c432895089acf24f46854cb1988a001c2aa8cb0845b001c1e9866d0cee19cc2aa8667045a0bdc0e84939800e155462a8d01127235da66dc1670aaa2d541dd8d7098ef4fbc1dd8d6698e700340008c73077631da4bcc00d12f2362c624cfc118bd026e003803712f2362c38c8dd518be026c1ed8c48818b003466f80c51895142628481670591010e00383d30bae172466d40018086001c01b870f0e5e00049324d99a132148a6cbc00707a617242ad822d240902b62ec85c9271a02b26c5cd8b000d365692e928f14ad0a961528cee98fb01240218c7c8817001c2058da89a1319b4339804f051a0cbc6324cad995a33ba66dc6cd1905317662e8daf1a1224f46b64cb199b63394625893d19e9011e023804519610c6e316831a9b27018c02e84d0996b13b41494caf8bf24c4206fd05901be1ffcadc4953a4da53e41cf431d8b9e172418e86548b6316c4671811b195d16c608c812119690c765508658862f04a49b6907309450c5618a8317063901c62d380710b621ffc21089529b1f17dca714025804a006c0118241111d2a7e7708a9f1ca51b3eafc86ce9b1b11949c74d8b880a367206dc49101b528562078a14928b09dc25989449b0f1a1c97f86a69b0713fc1a78b10982b1a3460a431d863a3b7a38fd28d29ee0cda05ec0bd0e3e378a6c0c22104363ad25e8d26b17a130563448b0a95bb185c53985372a1929ce5398cb715b905ae90c9015052d047e0b58e8b023e048471149b5937e26d429589b2821f043c1644b07960e3052172ce2f05ca3b026bfc4ed1d5135f69d884fe94e732dc5394d7b8832036a489c06f1225056e304815a976b2e142568bb49ae70d3479c4d6b8a7e35a6384914e9acb0d6478f4d3f82aa34fa4a6c06100be0d844a647e18fc2152a459cfd9116535862768f9c9ab312c44bb45b7ab1e4c8c40e85b72371353e2c483ed24021caa6a6c84f2bed352e25695988e5b149c3964d45816e437a65dc04b00a232ea30bc617146e0d1c5404ccd8d3200f230bc34d1999122629986af0c2e12226a0c1110e553336540834315d530861a38aae980b075c2cb8c049433090c666457b858a0c2a05fd531017d15e61c98ab282231a7c088450b8c1e163c2bd857903ee0fb41b2411194320442244c3f10aa2449c2448d410faa029c11b87f90a160a82454cfb70e55081e31382070b0d225e454839d184203c444b4d41885a40acaf44d3f915202e41ce9577049234da69dc597243d34de221844101e200ba69ac525072234be0aa888ba6a6222a693c39329250b662f382d886bb0fc41ae450b83ee142a692d12b0d7a17cc1cf4d23895618e224bc4971f69303e2fe82b10476) (q (ReplayFast.packedGroup 6 0x2e442914009801a000433c85550aae010c019800502e6014c0048b55061a24e412b893d073e148428f8057192226ec4dc86f7135d015e00285cf06b255741fb4053801a010c01981730cce000433685550aae169c12990b5032a053c450808b26f20ec2019c0430bb219e42aa85c9008e09fc019800916aa0c343b089388067010c2ec85c9008e09fc00686790aaa156c4ae830d0066002c9a2876104a900ce02186790bb21724023827f0ab615544ae830d0aae169c00680010cda19dc333831d02be2e44019404782e60032021c1750019005e1648214801b01cc0068016801f1d7439e400d8002003c037800707a619b42e785d70cee19e42aa92af00a60c2c288800d0d9a1bcc6e7808b24da53dc543852b14f500362eb80010cee144400792af0cf2014c185804700de0e3c2b1828b001a02d4021400d800e00dc67b8dd31a5633140068121081a1d7c1a84053808e003c000807300de19b433c8169051e3424029838b06b2583c19f40538cda173c37d8703053a015c6e04047801e4abc039804700a602d4adb871e80a700142eb80010cee144400383d30b92320a023c005049a003c9578073000219b42eb86770cf219cc2ab866700ea14440b483871a1232fcb0793b5222e32b402980470a46451c2238cb91f8225e46254075870e4eaa039c00f000219b433b86790b92199c0be8167172201cc04d80750ca21194368852280eb003c2aa855b24c605f403a8c91000201cc33c88a100de0c3400383d305c202b4290900101aa3e8c181807b0516084c9e080a924b6293a054c007006e0034090870f0e5e02a4642854518fd02b6000800f02fa01bc0b380750cf2199c33b866d1722148c7d18219277501d633c86670cee00043368167172205f400780ad08ca01d429140ad8002003c0be85550ab6498c33c830d218a04cc00a409b8aaa156c931806f0cf20c3404d8c91066e35dc2cd8cf4813715542ad92630cf20c3486340738cf2199c33b80010cda059c5c8800f0aaa156c931817d0bb200143f9852280df54e40668015a7763e8a007c5d90aaa17240588015001e09fc0048d9c801f005496d80150162000433686770bb219e433381671722003c1068008801f17642e4801504f6173c058800f0cae119406b8679061a00042ab93b5107a3632007c00f002a19e418680010e0e557c1ac401580de15540588a1b1a2a0f1400a817d02d2175c00086770a22003c36687090a4647c42238c9f054a043c65c876719de317c1ed8cd880df003c366870300de0054000866d0cf20c2c42b406f802a05f42eb80010cee14442e480b1001e1b34384800707a619b42ec86730aaa199c126838704fa07448078217018a148c8f88447193e0a940878cb90ece312200ac17d018a05a42e485cf0162000400786cd0e12195c00383d30cda175c2ec85550ab208b413e8b790e06356c00a832f24e6345403b806f034e01cc25491f1099632b4223809a802b19b400086770b92173c058800f0d9a1c2432b816902fa19cc632801501a61764116827d0e06037c1be85d70a22148c2768447098a02b206fc5cf071e4d1c1ac40b1816203842ad85550bb2172413f895d01bd038605880010cda19dc2ec86790aaa156c3338167172203844ae820d800a3662070c0b101bf4b6c33c8c668163003c00580010bae19dc2888042801f00042e785c9001e02c406f86550656002462180d708ca50246e040df8cce19b433b867915422bd46bc83b71ac502c6058817d08164e2a058c001001e175c33b86791542403447c822f0a2205f4019c5d90b9209f42e7866d0de6373ca7b94f91369003e2e785c90cb2003c6e78db30a8a33da000c001006602c405ac6510806001429087d0816313b46e040758b92199c05a4033806605cc0b7815f044100ce00080df000a44bc33c807501620c1c2ab85550b92199c36893db000e0f4c170803302f2058c80b8cb12ba6436c10980470606014c00380370b621c646ea82650e1e1d340d688530772038466788d718a500ce00080df000a01d405885570aaa172433386d127b6148400383d305c20c0c14580170426059c80093c109da0a946a98ca31ae2336464083b90066030467640b18002156c2ac820d02f2058c058420d80ea199c06f8001000a44bc33c823124fa1484690960f041a005e00b817e841b059c80083a3035d037e18780751142000410680df13f20c0a10ac00707a619e42aa8307188a365410a95cf1982351a195cdd3000e0f4c33c85550aae49b41868729152d0c3e000807511420c3c0bc816319350c3e2aa855b061e498c284817e861f083406f87090bb219e41868cbf20c2315206fc5571af233dc6e08c97277a0a2c6d2872a80eb00042e785c901be001436680751b82508c32987aa81bf000406f817b255e05a4106867906160c3c66882b10e110c3e33c830b0b9e172463140df82d205f4000817b1a12037c1c3828f041a340414ec2310b9e17642e4865329d508362aa85572a72582a06fcd090cda19e433983592c1e45cc63240b5800a366c368405781ba107c43540018002015c0bc817b02de02d496d8005053902d6000817b00ae172433386d102de05e428f85550aae169c0058caf25b6156c2ac93ab01be04142a180b5005d037e2ab85550b4e173c2eb812b046a037c2a14057800205bc276805725b6) (ReplayFast.packedGroup 6 0x1adc0a3802f2036037c0e983df22ca11c433583e087df44c452243dba1461f4c3dc8b6505ce28aa1e2c91712aa11a44be43b789c6396a1d8c419158e13221b5d2c70842104c900436787de164c937436386ee484a1aad31f0ff50d461d08820861705ec185433fa6520e84338838522c90b860aa8d4c8453167c88893612881040e15182a7020627dc114813513ae0ea43ad8245206651444f689eb06de27bca1689f517ce52a2114c2a7020627dc1d4862b0546275c3ad9031206627b405389eb0c2614cc21685030faa1ebc24384b113dd040e15389ef054e444c41f90a9061e53444fa40158c5e3e8c00a851f170e08a4293830f175a13b4081422993324c9c5bd41038a824df4567810306b229941a18f3882071f9459240159f4618bc28f830f002a14942938b8b006f04548a740159f4618bc28f830f006e00545c58ad71589005634580150f921f2c3db905b0f7a1f7c40d90951f8a136c26c85490a8e3f24af6848d085e039408184b70f2d005604287dd103a0052042c68b010a13a200ac547096e15240de868b09d24eb43578fc90d4e08a41778a890f76419484b85c1085e425438d80e70029021682d87bd212a3f1426d808501ce577c60e40378d16491cada8037103a206c412905b0f7a1edc38984db09d613a4272854701c60f0c17086af212a3f14161954e85c318bc5c582e1022a115a19ecb23120e224c5c24337870a0c8e3838fde861f4334191426986460c3c19b833d1f4614bc34886e1108a1c4c2a481bf0a8e20fc82d88410f7e1f2c28f84e909ca101c19f94f304d10cfe2979095166213ec07384bb0862448c3d8433d870a17e434886d712f619a43358fa31de614bc37088410f7e0cf452e8fc9170d0cf6348852f0dc221043dc91cd1176136c0dd8f54866f241c4498b85171e1a4429a86e1108a1c4c41f905b10821f2c84a8b311f8a10c48e684e909ca151c0df80e7080e04dc25d87950ea50cbe1c58f4686572a2426e4323861e1a4458e852f0dc221043df8323155e56d45924323861e1a4458e852f0dc221043df83a306560cbc1918a46865f0e2c6e4432b861e1a4458e852f0dc221143898b25064b07f42a4430f87264334557830f07160c9458c8539148e1a445928bd11f8d0c96088872b163a18541c58a470d2214bc36e88410f7e0c8e7e48b24863b350458c430f872643341878141163614d409a8aaf163a11dc59884fd07662c6430a8f4b02222192187c393219a2abc1c8830f1fbe2c7c58e832329161b4c36a89d7148e2c946a48b22861f0e4c8668aaf07222c74191830f063a588c59143238a5e1a4428f8b1b099a0bd458c81bb016e04440d7872b0216495c2b3431d872643345238aaf07224dfc58f830f164652e459289d7069a13b41b881dd1a090c3e9bf8b1f163a1b6431791130c22178c67988430b9a181c3ec8a4113ae4c3439543038d0e562217dc34306e6500c1df85b326321e3a17ac52b11650bce343931524750bc630d859f2bf90bbe293836685c32ed425984b116e50b267eb8377249d0a9634890930a6a3fc214fc34d1b0d0a763b683fc847b090411e428f875206ca143c5d31ed909fe1f8800484fb07fca65426d8bee168c3294269958a56d45c3426586e6294a12bc533265509561c089f684a704444ca424ba282022a116c67f0d3e1982110cd1f22a9009697484528003000401242198002346210bc001053d085600085d081f3000407c421380020bd2106c00119a907e60008cfc83eb00041b141d380020a1a0e8c001160903ce00080f2832b00043324159800209a20a7c00107f50486000841c821f000495540f78002223a076c0012aed023e000808e81c300043b540df80021e1a06bc0012b3503560008ff881a70004a3040d1800203da066c00105dd03160008322817700049aa40b580021672058c001258102b600084608153000419e409b800203b2045c0010bbd0226000867c804f009c0168441103d01ee0008a7d0e961caa03bd2c922e901d665087ba80e74acc395406f8916128202cc1f52155015e05d8f1880a71a1c60a40478c4e2862021c32505e100ce22c8d1c802f09b417940158cbe0bea007d3771101002e26180d080131adc1b540078ce2074a002c533130900062768db90002017c03184f700020164030855b0aaa002400281ef00be01740318dc10d9a14840098dbd000e15546b88d6718bd0026000805f00c613dc0008dc1001227e4125400980a2013464a81f8800315542e485570cce0004004800b02f205ec0b7800f000a1b4489793db196202d40028953000e15547d1854518b9003e004800b001e02240ac400f801205e400b400b801205bc004800b02f200ca006c0772c6d002e0068009000217243338a1d02f61b440058014801b00240b7800f00120034019c17b193217642e4827f0aaa3672007c00d002e002c00740178cf2199c33b80010cda00240b18b910add003e00685d90b9200240bd827f0ab615544ae85570b4e22842e78679063a1964183808918a900360bc8009800219b42e785550b92155c333800d0012003c002912f02e6147c0ba815f0da2348402193db1922065437d85db12a5003e004800d008e00cc0ba815f1142010c3ae800f0806005a021c8011a124b240ca844d10c100ce0238009001a000433686770cf2199c06682c902be)))) (q (q (ReplayFast.packedGroup 6 0x564c10c952f1ae628f2147d6471359099629391510fa6425c3e587db15724a1210bc21726fa09940a28abe84cb15048a7937d0dfa0cfc55d423d8a3e33c210bc6b9034605149be89ad075202dc850866f21be085ca518264842f028435c81a3075215044d6869b0d0a08f40a2937d016e437c0ff872b13820dd41aa82170b1216345598ab70eca3f9c2b5423d8d72068c0a2937d135a0ea405b90a10cde1a1486f925d047a099656783692c8a23d4575423d847a20cc3df82651f8e28e2132c8330f7e3f24519964511ea28da11ed15920d6270a11bc527250a13ec2a383ed084e12ac9434217957a1afc47a8833155e1f2c5e78bc0841b1afc1c18832811307fc16580888383012c0288cb3182e364a0dac62907521e4a0d1c5411ad106461a9852716810576285902d100e02dc0ae9543046e454a0aec5510c1e163c28587f5205a0d6c4038427204905160a283a102ba15049be875b2a9204fc0d981b518a24004638415d8a820e8495c90a10e11055e99486712071051699486710a8242740ae8bca82770c2c183413980a2009c20040d58c3a0352000c5fd0d6a000410b412f887a050429e881e817f04e44738a571b2a1ad40a088d3025e10f429e929d290a009c26a8b27047a08345b484b312ee2dc4314937d09da180c55f80bf16b60af434c83d91b22154a097c13911a605044738a571b2a0dbc59b812f164e332cb258b710a7e35ac30e8a8b16da53c455f82bd0d1a56d440d88250efe1c4c2a681bb075e0c84085828e825f147421b86090146475c0978157109904e66ca824d06e60644afa88d3027604e40b08a4882730dcc469813b088e0644afa81450272313c4bb413b86e6220c6ca836f0276291c09781a18a7a4fe20c8d4050f5a0dcc0c88a4911a60676296919a832335ac1b9853b1106365435a85fd0002050410b41878c2610a4257848682c317c430c8531223e20d43d387af17e603ac89d415babea2dc209dcd950bfa220c1b7815b14ce147421b80a323ae055c09d415b9b2a0dbc80d87ac82af19045cb41459106365435a85fd0002050429e821682770504426413984ca2a92099c42b231504be8eb8ac70832028c95d9383028a056a096c8f506d104ae52a80e981d2055c5558129827e4922074c0e9137642ec52a40e981d22a0409484ff025a29940958aab0dfa2aa41b4837511e904ae09586d90e060e1452a412d825213fc52a889d194904a6094812ba1962952094c62f14aa0e1438441258a561f547e240f5a21e46f2074c0e90e061d6c52a40e9913a224c52a40cf88660482061cc951c2d02be18486cb0ce2468c4b5407d87f205fa021cf13015e3a0c07a8e4d0086381c03e80c31e1a151478a8f17034606b473380cf1bd201fc4cb817b0e1603a43a840cf815e3a0c0218e0700fa030c78685451e2e06b478a817d132d030e05780431c0e061c455812d0266071c07a8e4d0086381c0578e83034206b47338f171e2a030c247844708ca37a418980e90e4d030e07a81911c9901f607a8e4d0086381c0c380cf1e1a22ac09681331c523bdc03e813b183a3c0c18c829480fb03d47268e2901c63bdc0578e830e861d0439c8755191a3bf409280c300fa37a2092c0f51c9a02bca528e82819f03d472680af1d06010c70380cf03423c0c1d98ef70266049478b84e326d63c22067c1251e2e03d472680cf1c5202bc74180cb1cce4d9487a84e31e1210548be83431ded049607a8e4d019e38a40578e830196010c7038187034606b47338f0326ca0ecc87a82d71dee0c4489a40cf815e3a0c06580f51c9a04640218e07019e3c5c0d181ad071207043ab8dd507be2b52067c0431c0e02bc74180cf1cce068409540cf825a02bc74180f51c9a04640678de90e4a112c1c48f04819f03d472680431c0e061c06783fa81eb3c4c0218e07015e3a0c0d48f17030e04a44558f0d0a8a3e8a03ec17d1e29010e0218e67025e02bc74180431cce04940ce8e4d0232069478b8f131e2a059c6f4807d0b2a3c3420f917d01e904ae0b08996824b010c73380af1d0604bc4cb40f5815e285a074c0af1d0638a408e873b0e8a573409c82d706860c447898ef7026651342774043815e3a0c24d873100863934073874f010204da021c12b1a860f8420181251dee010c78980e9060203d4199808888070f8409580af038e03a44fd43e1825602bc741849b0e661cec714811d2b9a0b5c1f092cb038d0f860578e831c5206ac78b83e11e1a5044789412b815e3a0c24d8081025638a4398818f8e9e039409b412b814e0a5c1d18187024a3bdc095835e824b02bc74183b9024a3bf209cc119250102be0c78f17032e066414b804f030e227c789818f1e2e06640cb8187086a06347338e07010202bc72680e7083e10547868f0912ca50342a1873109f204e21fec04f052d0fee44d819189c63c220c7cf13015e39340c384e31e12014420a889e830f47c4789412582f63c52057c191031e381c1fd8e29024a061c0c98e671e2e039404081c507fa3bf409b87510ea61cec39a87751dee02bc24084831e1a3c242098811052d0ff60ba8f1487f705bc78a43f78af22d1a1f0c11d18750f7e0bb8996852b0a5476d41478a8a3cca0a1c143070204fc9674143828e0b540a19176828f0e0421c909b0c121adc0a381d31f95051e0518381047e4a6c21c909b0c12) (ReplayFast.packedGroup 6 0x134030806301f642344218841107e1fe43df81d303620c04020897500b611fc72c8ee70632230410e85ad0626263a02dc051009e01342398809118208744c740418d0e42a488680130722016c8c48051009e0134547872104c625a432e80411cb23b9c18c88b7072e1caa020c04b018601440278041009a030423f8e571dc611cc08d815280b71fe435680130096030c028804f0082013403080630aea0d9c40a85ad197a046c189884906160c847c380c108f6268402d87330ec607840f78d2483c3004c02580c300a2013c771865b003e09340f085f524c626a46f841ef80a2013c00f8061191e07bc1cf900704a217d2190c47f0aee3b9a185c30b24dd0c4e2c68809061711fc7d243018616268a0d8c391211a20fc85488410f7e186402580c300be014403081b106020c4c4c4821d06bd0c4e02f806100c615d42d6865b2a5e0e64471430180be01440278687060216e42c4865b0e4254bc189917907322362189d1bf12d10c06028804f12ea1a948bc85890e42263a0e9c391211a210c3fc830100264c044c785f717c6074a180c01326020e44846883f21520c044c4831306820d1c3fd834d116e21a4b018894862717dc30c85b90b12137a185c391211a20fc8548013136e1fec4384301802617dc0e9858908cd074e028804f0cb634b42e581d283633cd423f8f3081f70e444978937247620fc85487fb136e216a009c0130d721c0c0d8853f01f507ee95b82bd0e5903ee5b381fb01f626244a7892f051f1a5413f40fb836207ec37886b30dd203ec5b3828f027e2d9c027804b009a49041cd8296851f1a2c39588d104fe233207dc05f00c20d7c1b080fb03f107ee2a081b0807b24ec8cd8916802706c401e80130e062d9c4c786890a7e25442a0827f126d004e0d8805100960a3c2fc86fd002607ec4a6845b0a3e150c167c0f12b7107ee37e805f00c613dc7d185f900a2013c00f8021009601841af829721be03c4062864d2b72150c0a0851f0a2e116c33481ed03f650e45a58f37061e106c65b429d91de234451f88c8818b013c02586210541004e0d8828f0dfa14941c88013018a53cc132c1fb0d0e1b8442087bf04ca1a9a0fdc34f118903161c285f900be018422d82c7072e0d7c1848163238d004e0d8828f0dfa17e400e802100c6004c14e959308b60f8c28f84d70a860314028804f003e012c030831b05623bea062c04b00a256e421385f908b6147c3588525018a07ec07e906512aa4d2c45840c583fe0314167429d851e06c4009801d00be04240fdc05d009e006c0258621033206940c1817f0a420f94052401387221bf42fc852500be017400e801f00420184031838b0d9a1b1c1c6810903da06640d2818100262f842a1843708da50e42c481fa851f06c4383853f022907ee17988ee807b00f40fd81b10e0e014402586ed06d213fc14784b1096624bc5a7890a851f13fc1b48b671312149429f8541129e24bc2318695085a242c1ae85210c0a162c147897083f700f40d8899b12be1c145b386ed131e14fc4a881fb0346121449b41fb80a2012c25884b3126e2d3c487403d934606c42928051009e1bf44d386ad03f6262410e87210b3e22f44b886930dfe21043dc9029061e00f410541fb8dfa269c0d885250d1e407c42087cb053a07ec497429d8dfa269c30a868f06d201440258be12b72242c21e9495129d0a3e22d801f00c219fc1474295861e243a147d38107b909961a6834710fd06c60258051094209940d888cd003a012c1d0813f245206e2132c1b104ca0a5449f814107524d4a132c533051d06c6132829d03610b2e30096248363012c02884a1123e012c02884a1126e24ec025804d2b621e0c48d81bb0361099613282cb0dfa258c4d383010c7a193487c824511dd0c060258051094224ec29685f9009e007c030872113260c042c6897d0cfe15b41858f85095a575c48b430b809e012c2bb8e0508fe3b92180c05100963e4470c847f1f410b2e02580510942017c02e804d00c2018c14e893b123e24ac5b385af124e24bc2c782cb192a0edc7c642cb80960144250892f12562d9c493858f00be017403080630b5e013c2ee8afb2b2622241b0834d1e850a767d182958a5a0a3e02f806300a2012c27b8e1484cb1b64025805109420994383891f00be0144027806309ee24bc343852f1dd23e2c9a588ad043a249c80f8577262909967d1805100be018c27b804b0a62385210ec051009e186ca3f4219a3321b0a10bc6132b65059600683a91a89051635980df001903d62cf9570801b003485080f4825b0d1c1a1812a81eb068c07a84570d9a0034302854108664df44d683a9016e30647df869b097e3f9c14e816508e903d60d180f5001b04b42a089ad229e1a6c37e800d0fa2085a096c15d028a087410c828f043a0514a518b25025a2d0a10cc2192b6a207485487fb20d6275a10ec541028a2c9c5b68b510752501c3379645168a02dc1324219a4e20dd479f89d6801b15041d480b7043a003493a4217816e0ea42a092752a2612920b2c02b02ca06e2105d593025505767d182170c5e068c2768541135a1a6c342866307524df431486b3047a0cfc0b38abd15662704357815c82cf02dc90c823b0c0e0e348e982ad05423fac10582810052059c0dc415d847a18bc05b85e902ba2b9c1538acd0a4e2b2c7888c190866)) (q (ReplayFast.packedGroup 6 0x542c0a0813f0722234445d88d48037010400d801300b6264c3838051009e192c390405b8082269c00d8013009e012c38187070ca218fc325951f003e0084030806310f6016c4be903722aa07b4ac983e280b71a242c6914d25c2245cac988a28083006c020801300ba018c26781c10c521bc401e4041802619441d4804b07f900f6027804b00c20a5c150823b2a1100762f681328037006c02e801300c6115c26580c90a3a36345b3805f1f4613dc00e805d0026018c26584470096030c2559327293a37ea00ec051128e0ce448d401b8192006c4aa801d1356004c255803d0082264c02d899f0bca1cfc4d3405b80360074009895512c612ac29184c1264e24ea020c051009e01042cf87208083258c00984ab133e534441b852721b100f64b1801b12aa00744d580130956017c028804f009601844be85eb237e20d441687d9212e280c48b837912762f844cf94db132618940388584803b006c4aa80130956007429089171b2610ac2fc80c1232e25f200ec01f00c2522c369918f10f607b4451897d03ba3b4a00dc01b1356147c064401b8026006c00e84c1122e00f429289630956466488f401d80260174031801c807b006c21e801300ba018c65d801d8236134200dc01300ba018c08d84ca8027004c01e8041003a006c4b1806b127612c402d406b8082004c01e801d0036078c11d824d0096030c028849f196612f406b85251212245c4aa85e701d6369a00dc013007a010400e80510096029400d84bd00d6020c07890bb119903c600d8013007a010400e80a500d6020c051804b088e07bc06140838bca017403082b901f6010c153905d10bd01ae0258051003612f40528013007a010400e806b014603ec2a1847c80d7012c028801b097a111c00980c300c60724128401b814a004c01e8041003a006c0e981b101e2020c035829481e30144025849f196651bc0788525084e0e44b2b8843107e1f6482d82950bce0a8c3088051009e18dc00c858928fa054c06089448363006c0528013007a010400e85e50402020c659862d01e214941c892230361020e04188f284030294009803d008200747dc806b11ed074e00d80a5002600f4020801d009e012c14b8ff50722074c2f2907104c5074e009801b0476013c025951f0b8e074c028831b121e01ac49b41d3803e01841c6879d04f5072629083e6814b004c052811b8a3a032664a8faa814b004c01e8041003a0294064847911f62bec7cf851f05a2243a064c0510096032428d88f28193475c07d40a5802600f4020801d00a2012c223801b00d6146c041c5e70c22017c02e8051009e0184031891f09663b9c7c38083054618dc4018fc329ba22b40648fb7203e249a041c611009e012c7fa8297124e0e4436f8577208901ae223801b049a004c01e8041003a179c02580c300a211f408d8429095e14946d8808300d6429a041c6110d5a2014401835b1f86020c0e494dd203e08043b4823880d7004c01e804100a2012c23e8525003a12bc08d81d3088e006c12685e70186013c15182a9052e0e440cc96571d3e210c075811907761f640358f572afe09d42c88eca8037004c01e8041003a012c061805d00a2013c00d80610572029402182a70636216c075806a84c701440258903128e442c82f85250942249a128c93703df322403541e380ba018415c887b054e010a07dc05d00a2012c03082b900860a9c25e885a80d70144025898d1be9007607d899b133e0144025801d093e32cc29e80c10a4a25244b68c951f5646042908268803b03ec4cd8051003a006c00f802100961b2423e8543003e018428f948b0da6463c64a886d113207b4035896c81f7267c00e801b003e00844ac80fb0d92078c4a4904d107e211485487131642241c8eb87fb10d9078e40c88df06ea0dcc09f886d298a226207dccb312b2267c348853d2af62522078c051009603c4a374041807a004c02080fb229e078c27681991ee5078e27681e303de012c02683a9035d07be49481a51ee50106009803d01f6014402580c3075201020f1c91f0a8232ca07dc3910d660174027804b00c20a5c07889250c56078c045403d807a03ec028804b059e03c449280ed1199078602f806309ea3dca0e9c04b018601440268b3f1cad01be026804b028206bc0dd89251a7e23bc3c188d480833db423f8f68807b004c01e805f00a2013403184f71cba138c7c7403d80260184031804100de00f40e98b6701f624dc2fc88cb018216b20e9c0fb1275046e02580c300a2013c771847f1dcd00f6020806f0752012c009893b00a211f42a1805f00c6258c27a8fab0a3a00f2037c041002601440258cb32b7210f4037854117c2245c885895480df012c02895b9087a01bc659849f0b122f840308063023603041e28b670b59046e2a089aa8083004c08d804082a7254427d895e82370e445f0804b00a201bc2c495b9087a046c0a941b1929e242c81f901f0dc21a14472415385e6268c4a7910b1215046e02580512b7210f40378be10c3e127c36c804f00c2018c06085ad0b0e1a4433186d1070a0a72020c3910026010407d892f247620fc82d811b0daa0e14466411b8a42147c47990a3123503ee009806300be012c061805100b611fc27b8f8e8183485c00f80211fbe463c33f838d0a4254a202dc05f00c613cc7ce40418026012c0618391009e) (q (ReplayFast.packedGroup 6 0x2436c862f03822c942908ba4838314ac308842b20a604940af8b58833306640d8c51f00121b643178ba48333002436c838d0c0e02940cc878d001206c436c80a50b12163c39581c107264acc55b41c183820024308829e838300240d886d9014a293a0d8c5970f1906663438611167a178c2cb8a4b069a08ec97192d3260d0296004862f071a0c8a004c0091f4501d670780571be501a611a814c809f013c745400980ea06c40cc800900d202940e083ef2b26531c5a38b291fa62d720e0c06903620b5c05281e1038230ac0e48bad25a22dba0e4c38d241d07060d8834f160607047e98ad2838306c496881c90381029603481b10c0e1ac433f81d3078e0fbc05281e195de0d3c60040a5a17602920e9c67f0c3623848f082b1006654d2052c2d7110a1abc5b7834f00a62c2c2a895c480d3074c03440858f6e0212034c06929e606c427682ab0a863eb405281c1168d029634580a503c20d345948b4713162ce20f0ca8514ee1f3c53440a5858a02940f08bbb16fe3f4c5e441e183c22e2c5ce83790f8e1f4c8c38ba283c344fc3e78bf0838314840518b39264e4b9c64e40698362074c6008bd906f21f4c3e5852909da150c1388fa7186e148434f8bad296e01a46154009838201d4276838d00121a1c2978f5b03fa3e9c7538173291d00261c6807509da0704303819903c22d0c968800904d2592c5db41e18a563d6c7d3852104d222d485183af185d070603a819903620e3430385250a860724134800903822d0c9a581d3156507060e088b4801304fc11f8008833301d40d8838d118e147c0a08669196a144c0cb819921bd077e28f948283a708ec15883a3016e43720e4c521202507061c88d4483630e341d487ea83133aa46748f5e80eb0e3403a954909fe13b40c4922721f6198c5e384c912663e720c4c1150213231c28f81410a7e19a4289407580ea06c45d285210212070485181888383070403a81b1174a14843eb91811752072445741c180ea0e340e041899f8a06244c841c98722434c59141c189fe1c1c8f58fdf152a340c613407582120e3403a832317d501d60848bfd03822e942908b8503621a4403a902883830e448698b40836304240c5c9570a4e2ff2084c51f1749026e04d810882bf10ac2598982810708ec041415386e6579c7e4414782ca068a044c37f2a49004e00980888003004c000412f802604ba0a1c013028504ce00982e08237004c13640278026009a07dc0130b450166009805881ef004c0fa40f180260aba007c013001d03a60098c6e81b7004c48c40098026002206bc01303bd024600980908193004c44f40c58026079a061c01301ed030600988868153004c43e40a580261c02041c01310e501e6009886e80e3004c433406f8026143a035c01310b9018e009885880c3004c400405f8026213a02ec013105500be009802e80b7004c03c4051842a02a4675404f828e3ce2026c6811ee1010634c81fa807b06f42a440218bc6536a00fc52b0037324c2a340138036013401e80510a42147c02e801300c6132c0278393003e235446488b511a1007e01e801300a214846c985f90042018c1f1804d0082017400f8061070a016c90b82c7298a09f47fb920480b7006c01e801300a214840318fa3009a147c02e84cb009e0e4c36c805b0a5e099202dc0e90dca253a027c04f065a229a028c04d007a010402f806300b6014443f88a7220e0e14428837109ee3d62028c051007a016c035839d110501ae1a1803d009a018402f805b06ae325479b4051808200f4026805100c2017c02d8357237601ac44183431e5101ae01e804123760134453405180360e441c991bb114d01360098051007a53cc395801b002612ac30a868f1f4614bc025cc310db900f6026806f007a013c025911511cd00f6037801300ba018c26783a30c5a00f2028c05d00a2013c031947f043a01aa037c04d00361b644608393014a0e74473406b8c4a133a026c06b00de018402f8361009e013419a406f8082006c009804b009a01bc1c88393035e4d4c4538245010501be030805f00d60d8400d86d90e060144027806f025621fc343812d2382423c76f8f310d4a22642c485770e422252037c01b0db20dcc35f88330f7e01bc47188bd073a0292037c6871f8d01ae03583a300e101ae035801b0db21c0c0f0406b80361b64381806b00ba013c02580610722239c471829701824a2415c806f11a1020e027804b00c60a8406280da80e301c4310801300ba018c31684ce80e301c400d86d9002643e462c80c100d6020c45340c18096030c009805d00c6093415880eb09a2133c0518c6901bd020e03588e70036004c02e8051009e018442a82b90106193c41f87212add01c611d8070814b017c027804d00c21c0c1af8a9e80e301ac473806b00e2229c035801b2ade20fc041885480e301ac2ea8051009e161c2c286850b122354038885500360e4c041883f0a5e1b82041d0a90ff501c64288355117901ae02091c680b7004c369959308b619146c94041827e235402085250036016c37f901f028204d436c80130956014402785430922151c3ee905b00d616f4281894728fe22c2035c6dd0d0e267202dc0410a4a004c2558c30808301040af805b031601440268f751ca2138c7b3405b8036050409f839100a2013c468836516622332020c1350036) (ReplayFast.packedGroup 6 0x1d61c280d7180d018603b8fa300ea018404e84ed0f32068c59b409d80ee018404e8165166d02767d1809d00ea02bcabc872a813b01847d180770a5a051c59b406180ea3e8c03086fd013a064425980b50a4e14b45a1823d166902d67d180610dfa02740c885e700ea557c22383a929a61664342872b0c1e163c3198807205a1efc28594911259027603086fd00ea111c00a89330992020e2768f98802b005400640758a82020c03b806100ea2cdc37e8b3280eb018403b86e91f4602748ae8074813b3e8c03080770106027437485250c561bf405a87af102e1cac0668ef10fbd03365908fa2816b01840418fa30dd21f548a8915d1681027627f86fd16d9020e04180610dd24572041c0831f4602740048b4313ca45443ea87d90a82590c59a409d80ee2d1403b8fa30bce018437886e90a4a18ac8a887d5028e2cdc16c84890e55020e31780610e12020c29d862f088e13242768fa30966147c7cb40838c5e045403040778c563e8c35c814700ee067459a4077a23e0674419882d0f7e425cada915115622a2c59540619016111c041914f0752518c22b853f0cc6018403b809d15c605d4657409d926613246b040778a7e3e8c861872b0aa214942238077013a02bc5958ab10d5e283ca7a8a48815f12b440b90870a8d02764998b33090a2d0203bc72b088e18bc0cd858f09923e94751807714f1023e395858d0b1e2d5a041c08308ae2cd2041c4791ade023a030c06101060272030c14700c259044788b2c80c301845a8409d828e2d0c5b696411669023e59a8b4306d2118c19d872a8107202c5598f3f168901d65a28061888e332c9938b36805314bc9a5868b23620c9410640258a4e1a2ca509171068e0ee41064023ab4e1362004c0150c0e009490b8f4f00110056303802508b60e340148671002a07a4972830d02f2233a00ac0250c0e0e3401180290d3a02740f2845b1f460024ac98015096613b490b86e70dd619c4805862f04fa075c0f585a70476478414c82a1084e54c4a3d849701060c240308135022a01d4a9d878b0faa307c30781b08107041c08280f100ba132421240298c5600a201bc179061900a61c68023001218bc35880252b26181c01b809d047607e4805808b0106023ca8380290e9202d4057832928f655940a7955e813b3fac11d827b092a311c13e408383f208ec12540378c0e0e34004862f004a008c04180e92b26034404e900b0d6231841d4956703d254c431785a7099213b47da9141084a033401b40e983fe47ec0f58fcf046609e2068c02503ca020c805838d0c0e564c3588629011e4cfc057c62903fe559c611843b00ba03a43a480d10df60e9c030408f8482023a04ec607004a116c7d19593001212cc00a408f887e022a041c0090c5e020c135947b0c563fea041c607004a116c04a81e500460e347d192172016564c004862f0d6202d404182a30c564784213805d002a179c25984530f52203485395af0c1e04545e640838c0e0e341414023871a181c012845b2b260024317869b0c46008cab88587283e105c8ee94bd28ea5934b1a4075a32e2fb2011c1090b32188c303802508b60e348059593001218bc12686b10476020c4bf8203041205ac146809d050202bc0748023011e066406481bb0c5e0dac15185251f46465400a85e709661f84309807483331a6c0bf95070425018617e92c900c205fa074c541088902be317959306d60a8c10185990a4a1a6c35883cf0796084c06680af0b123e8c00a84b3120a20343898be50a95027604e817928f603a418283cb2592464a0b5c97f047604242cc869b0c0e009422d838d2016564c358921b04f605ac04e8173093211141e784ed019a3442084c69b0c0e009490b80090c5e4e8ca6940a5952604aa012d0bb001218bc1c68025014a042428f81b503323f7a0dac0250212147c0048b430a3e2cf429095850029042605280250012522c084862f033304545a140a5804a0664004862f174a147c0da80a517e106d6004862f174a147c2908b8b2b0a300201bc0c9173d009627c80090c5e0e3401280371fbe04540524037801218bc0da8037174a059e2908014806f3e8c0da803700124eb4358816701be2cba0b3c009275a059c5bb40378c564784213802509f20024317859703920d34354881d20b63f142928036839300947d18009275a06d40cc862f071a059c52d81c929621a2460241c98476296c53780a329624a6c34d8207201e59340e941b59f462b340044167875218ac4d6937d0eda15043318166804b00945ac81c90b123e8c00490d7270202948aa862b07a6478421380150bce12cc0da844e8393009400481c916b2435c00a938083933e8c0e48a3b100907267d180090bce12cc215838d0c0e2414151921b012a114c0dad1ef0f4100967d1819900120e3435885e3039200940eb88ff0012178c358838d03323e8c0e4802503ae15943cf88072bc61f9c84b81e32afa2eb40da8b7a83c7002415186350b7a13ea012c23b00120e3430387f3050209ec04a82a3164a10ac2598025120907260f181d7039212cc00e41e38b1616242f1855d0c5e23fc0e4900f03a609dcabe80df05462f341bc93df042d074e959957106b2543427687071e79072611d87f3164906c63ec87a70bce114c0d88636838314ac29b8b7483630254151921a833306640d88b431f46))))) (q (q (q (ReplayFast.packedGroup 6 0x22a45584161861e2ca206ec4ed1f2d024606e86b10122463c9bf8161206d0256344809483cb43345a18b3d03ca2d1c1a681e9001217e437e861d13b607240ee8ebf2c5a3b420f2c34d0d0e00244ed81e525ba4b84395858925662484909877d104e3f1a081c103008507a65a18a4b167a2d046a4800913b5053e89e83eb28e2053a04ac58f0129079e129872a83cb0dc452541e38a7e050428a41db87260d1c6c341d386820dbc1dc8c5a839f316c74383af076a3baa0e5c6870a5604547a582bb1fb20d0418487bb2b41072697b90b70ca905968cb8c2a809705945808af10392012c58141c982ca2c0457881c902ba2b648cd8ac9280a2b9457f8c8f2a922ada0e4caf10a5a057456c41b58e0e2e320d8c611182105968668ab68097012c9988ae5087a14bc3488bef02d646c42a38afd0f9612ac27283ed0a7a4a1a025cab715b2012c572905f20ba3ee45648c8f2a5a2bf2025cad9291a2b2421b81a127f2147456c85251ab218643488afd02ca136402585fb2b0d066e38490c2833338e42a28e228323130425e41878d0e5794a95416b906621048d741658f761ee47e18833235d01b6317806c82c319440e7412180ba0482052c0a51af901360268e9a82bf1a4429584e5054a1f242de91b882b70e3c6ca8b8c829f4bd4801865a82631a4c86440f78cea03da092c39305f5046631781a2822b1abc2dd400f8d6a003a079c6b701e5042618a8a9e820f43cc5b840cb82320112056c18105f20612022c0e7008a032c23740ab84563324a3d80ab0c4202b2048c0911052037c9c241058c5e23f2080c22f0ad251ac95440ff8c760ae2074c2b10992093400490bb1f4603a438280ff16462dac599816116d103fe85d8009054603fc08088350fb22c6459385e5042d040607f90bb0012534459340ffa176002407f8805100642a42be8101223e2cda080d0a90f4612cc2f3824d020238440758bf2820342ec00480a7030e14c488f8b7081ff42ec15190a72b5e184459c40e99f4600241588d6b01d203fc5c48ba7275a2df207fc0ff17a62b345dc40ff854612b407f932717f503fe2f382172c922032074d0bb01ae018485d82d11631035e0308b2281a310a430985e70f4e1ebc3ec85c508a644ec127821680d7055403540cfa07a34d436e40cd8c02033a05ac98125663edc08883cd296502563079306810b13540174057903a021440d401d803a015c05a80950bf610cc076409596a6157400e8057016a033426084330bf6569405b89730a4a4dbc8ed8f4d014629640ad8095098211e4317844716e227a447488ed0bd61af438881dd0846086441a8987037a103c8758771043e096a066c5210e2d02d600e80b50a423e8c06680d114b21abc59c837901ae0d345b740d786e207742a787d30ef20ba432f82db16dd03461c294f307de54341ac83711e4103360048a2d069e2754a7989e8816b007402b80b5237e015c00e802316e102d64169097016a0de4ab48135112e2d4a05ac0231671015e02b80b52b06007205ac057019a2dac00489e91a922dba02bc0cd003a02d45b88b6b0bc6015c4f484230b2e2dba02bcb710146034459c870500ad034657f8b52816b00740a180d7016a0334068813501fe28a407489fe81ff04d42f583771fae04c441a85c3085a1dc412e80f1854e2f52068c0cd01ae03c40ee85eb06e61af44198779106a4434921854f0d5e034427f955116210346921929101a103c69218a2901e228b2074d5690fae20dc95b40d7848a033461f94e70a9e1abc06b40b58d6e007406f80cd01d203fc20880b50202352451741018b2e574205aca2d188202d421140ff8a9e1abc0788a2d18822c541bb931d225903c62a786af0b2e1fdc4ea8423162d03a62a786af145230fc27f8fd7084616344198c332aa2104458840d79882240458b40d193aa34ec58a40cd94b20914a7383ee813b3c3c85b8ecc812f109c7e24057849a11e406f80b718d2015c6454023827e225a00ec09707b2008c00e809d09b20e0411f800907b217b421585890a9e1abc3e087bb0f7244343d3953d212e20cc922923d0b8e17f4a9d81d7012a04d413c91771f960aec33882cd0e360a2c2c180cd0b161a5c58840cda23e30e205ac2b5186d027604b809d003a00240668b70812f0074011809d1652025c2b0855f00122ebc1b986bd10661de4948923115a5025e00e809d09b21ee4419809700124ad45d740978bd600245d7401d812e00745944097803a025c5d78385175a0d3c2788ad2812f27dc04e837103ba3f5c419877925220914a738ad2803b027405a87fd003a0f6c51685270141007605a809d004623fc1ec85ed0856007422a96210f49007643a8879003a01fc0ed840f018e025c39387230e3a1d341a5810120521f143be82eb058204da066c5ed06e63c0435e40b5813a077447f4023a29a008c04e8bad1652033405a8bae819b00246a489f6816b108c85d89f6815f0e04a614023a29a02bc5ca8911122a02740118baf0bd64cac8df921123563f54418883303b60f5c3ee87b90a8e136c065810121d5008e4888915001227dc2f781dd243e008c3f387ef0fe20f5c1ea90970e261f0c3b983791f8a136c2e18431020203fc2a48547019612ec87587b50f661c346ea82bf0396506c108825e815f149c5ca409d94d213e42ed918080ef1844215815f0249) (ReplayFast.packedGroup 6 0x1dc53d89b3150a082c0448a7f0dfa55545254089854e1a2caf682ff0b2e51144118a6b07a61f6469190be80ef564c0e940678ee21f6412e85bf2b5d0146028803f00ce0024019807717da281c5c384ff096640a48cb87c10b7a1f6481d40778e0e00cc3c8406780661bf48668b4680a300fc004803300a201dc04485f9141e053c53d8a5d09da019a044c033101602241ac86172b850226019838b0da616842768dc3011213fc5c28beb0d160452044c06102cd01de01f81de80a300fc0198b8b00a207945424051807e00cc5f8800914160e2c5078bfd20520f6447f84b30f822e343d3825908a1011603f8aa6807f01dc86680530bfe00cc5a38a4b0f22485a00dcfa3003600fc022805100ef00cc8668b4280a319fc028852121a21404348852f0db21c1c2668fd902ca1eec7f186a080a31a442978009061e454421580770faa1f5c84b91910ee222bc3ed85bf0b66185427f82f500aa151c1da83af22c228842258260808b00fc00d867f0bfe3e8c2978053008a0c3c290850100a221043e587bf2ab656d4195405180a619fc2ff80090dfe407c0f38a30808b111c029867f0bfe14bc0048033030e33ecb0b8a7f1082015480f8a7c807f006c33f85ff1f4614bc36c80332b26127490b830f0e0e00fc0c396172696210491d901f072223ac116924b156500fe00d9593061e0e2c2ff921705ae19fc7d186d900661c1c01f8089168500fe348852f1fb200fc45a90550f7613a41c98a890c2a138443283d311c1006e7d1801b00a2072c0ff86d907163d242769593061e1a4429786ad001200cc8c09029229a154c47f8a0712961eec3dc82bb03ae07647e187b70fbe0c3437f86e109d2139401e85490a8e058c20483af008a39aa0e5c0512b260c3c0198bed116a0e449258b5880a30e2cac9830f00a21a443568115a052154c47f87c30576075c41291cf060d0146866838b0066072c59e401b803604ac7d1852f219a4d2c0288033149501467d1801b0d2214bc7ec803f0f760bba00dc01b1f4500fe3e487cb20b6210427d85bd007d006e348852f0db200cc3588115061e181429081df05ea006c7ec81bb09561eec26c83d3169611ac85f95330a8613b402841df85ae074e01981e4822b0b5c348852f001200cc0f2842b022a460417a916120ca28fc82a801b1fb20e7c1da844908960b742df876e839f1a64996416198b6073c0e983b3077a3be2054d3ad09fd00ce05480330db21c1c28f86ee81530b8c01986d9065e02a47d180330db2077c0b0964b02c902a60a080a882cb29240298b34806700cc7d140f194b2014c5b74033828200cc05481410a3e00cc30284370d9e07b438340338a3e00240f681df006605942648b0701e23e5c3d58f0a82cb17e422d8bd900a629da019c2e303da07ec0198161095a10a40b2919700a62a6a019c2e303da00cc2568160806707b428f918f0e0e13b40198cff1f2e192c110403389da463c7cb864b0066455202ac67f0bfe01520fdc1ed065d03c607889fe80d701acadf41f583fe04aa0f1c1fb0096078c1c983752925078e0fd804b297607d40f18b5b2a4a2a620fdc1f503c618bc3848b8d06ea13c45ad41f583f607f4ac981f5163d07f60fa8cfb169107d60fa8a1103f707d4a7981fb054e18445a4808f2b5d07ee0fa81e30db218bc3838b8d21f653cc1b88a4683eb0a9c30886d90c5e012ca5d94dd10861f6481d81f5150e293cad7958314c107d6ac9830f03df12cc7d141e383c607bc0fa804b29762a641c28a4e83eb07d412681ef29c20e3a0fac1ef070a293c0298b5883df078c1c5837d16b5078e35c836f049a078c1c7813f1a4e490c02541e386fa2fbc5a4408f9786200a039d519181240da003c0070b010156178857f2991014e86680530012003403980551666023c7e4881d20b60de45a0853f280a13b43cc833c80ab014c004800d011e01544ec918d1f9214b439588230c461a6c16c89d7280a4eb44ed405580120a9c02a834d05ae0dc403984ed03dd023e1a6807300a60b5c5a68009001a277459682a70bd23524309809516921cac311869b2bfa1624345930680ab014c0f18fa300a6015402982d700e60d341a88009001a3f2440d88250f6e1c4c0fa918f03ca4a141f695c3276a58b4a5e9193011e3eba0fac521194d01ce1a682d700e6014a0f7c4a7218e3c7c3668f3683db14fc0a0851f03d30ea441d40738dfa1874a6f8ce080a7014c1a6800903d201cc86689db1e962772039d0cd00a607a49bc807300a60d340f68393051107b61a6805303d22acc7a58ab480e7014c34394f303da01cc97041ed83d2014ca799379069a07b42dc91b50c2a1864395811125662cbc2cf8b3283db07a402994f326f20d34343858925661cac9a4901e80e716242c6807283d71ab47e191e70e35014e0f5867f069a002416b81ed1f461a9c35486850d12162481b915526c20f4c0f7833729e608a402941ef83d22d1c3958c9d28262ce20f6c1ed103a1ddc0f783d30f7a13620f7c1eb0cfe0d3400482d7143e2c340eb81ef19f20ba20f7c13f123907b615e81e91f9243340f640578a4e015a0f6c0a1168e330c02b41eb83d20b5c0f280a1069e149c02b8fc883d30b8c7d1834d05ae077c0f48b39069e548c296881b0f6e516c13883ed28a507a63438fc710363f0c3db83e90a5e13949a5901f07da)) (q (ReplayFast.packedGroup 6 0xb5c0f0425f847e2e32125c24b03f9066e0728c292b9902b60a080ac810b1ad404280128127091c04940098012066a0a3c009028d068e00481a28233002408c40bf801202fa12ec0092b2d096e0048d4a80630024018425980122efa129c0091b29094600488dc849f0024a78424b801244e2120c009126908fe0048702847b0024384423980121c1211ac009126108be0048c2c845b0024584422b80122afa110c00915d9087e0048b36843b002453a421980122eaa10ac00917ad084e0048b6c84230024609420d8012295a105c00917fd081e0048b4484070024552420180122bda0fec009183507ee0048ade83eb002458b41ed80122d420f3c009186907960048b1283bf002462041d980122e4a0e9c00916e1073e0048b0e839700245e941c980122f6a0dbc009175d061e0048c3e82d70024517416780122da20b2c0091771056e0048c02829f00245fd414980120e3a08ac0091485041e0048aac81eb002454140f1801226f2071c0090a4503760048b7c81ab00245c440d180122b42054c00914cd02960048b26813b00244fa409180122822044c00913cd021e0048a2680ef0024305405f8d6a08ec69b81d10531016602f824900b20db4220844305aa00ba039c0091ad5019e4b781b680ab103c683405396422f6201fca4d007e29640298061148d014e0048a57025600fc52c9405004a292a01fc0090256295c0148a4c806700a47d140219392008400489d513a61a4401f803313a900feabd89c6804300fc4e7815d004100fe02989c7007e2742029c61d0a4e00344e289d1085a0a3c4e6869b22d100fe00489d3007e270c0ce8052807f00fc029c00d138900fe296803f09da021a01fc52d00a6147401f4053801218744e9869b00a6012c7b091be80a71a6c06a861d0b3e03d41428ef11a1a1f7cac0403f8012274c0ce89c30bf627341ff83f109da3e22019c00913a614bc34881410066271429e81a113861e0c0b585f103761f2c90384e907220ada019c00913a641344228713107e42a442087b90a5e592c35d854709b2270c2f084ab07a610dc8ab4021938a002416889d2803b0024083401b8012056a00acc51035d00464618546801343347d1801b007e004400a8021003a002402985272095002630e82d70bf200242ae86fd0392014c290955509da3b340ee89e4803b008416b801d007d0086029803f004200cc5d6803f004200cc0298521185614045b7403380a60b5c00486fd00661a6c1788b9b2aaa2d62019c6fd00a600cc2909555231e2d62019c05300122e8434a827f001a2dea010c053001200841cf8a2d02920e144f24021807e0dc4010803302920e140304033888e45443e987b900661bf4276861d0bf2014c16b86af0012072460f84db2aea0b7c03083851d8100ce37e84ed0c3a17e402982d7001201540e484db16b203f41c2880f05ca3592010c2d7219a03c200ac0111f46006c01f8015006601cc0108acd184d00867d1801b007e01cc8a887d50fb21f4c00a8009088e004429386af0a9e33340338a29121a27540108a2301a204444ff4067807e1abc8a887d3199a1f540338b6b29e62c42033c371054e019a039cfa30036004400a803300a600fc5d68077185501462a781ce8067014c33f803305222eb2019c053007e2b3427f40159f46006c01f801100a6149c00484ed09fe02a456681671f4e3eac3788f6f002a014478782a7006501469bf805309fe0b5c0048091218e01cc06e8f371c2612dc1a5834907660e9475281711bed00560298009002a00345e2401589da2b340b3805300120054019c00d13f9005616b81dd054e0272008c01102563e8c00d803f002207d400a8527071600cc65784ed00a213fc56681671f4e1bc4a278b2480a33e8c00d803f002207d4019838b195e1b4c27f8acd02cd00ce1c580110036432c5b74011802a3e8c00d803f00a200cc00891510fa61ee43e587bf00eb1a2c03a40119f46006c01f80891222245434585270d5e2ca4b038ad32b6a207440d905b0f7a1edc16184fb212a136c274842f0862038c0084089871607fc65787e5164500ce7d1801b002a13b4028803f001200cc0448a6914c61e4430e80a50fa60de40068a5a814b17e434580090f721efcae084d90d4629840e485611da102267d1801b0d1600fc8a887d30f721f2c3df8075ab6a0bba028c03f0c5e2b340b3803309da3eac3c88706802b3e8c00d803f0a4e1abc00486050a42564c028867f231e01d4317820b0d161c1c27680150c461a6cafe85892b1e3e9c6db95c510364e8c3db8f6f05da015a00ac62f0a42463c3839593001200549d6800d14dd005629095930a4e0024307858f0f9a0fc400a8eed13610056317918f002a1c1a03ac52100a21404ac9801b14b21484280867f2b262b8c5294051ab263e8c00d803f00ea2a6c1058089152a1bf402840898d16149c3178089100e1efc08a80a50d450456311869b1de10226004839f054e31ec10b800d14d901d6ac985210c0a3e8c00d803f0a4e002403a820b0d1657b417f94451046207440d83d30fb21ef43db928509d210141e1808907e61e6c39c857309b502260108eed095642fc4d84077ab26007203ad5930256564c7d1801b007e0074004800d00a21bf4ac9860514e21f1c54e862300ea294a028c5210ddd00fe0048033007e014430285212b26) (q (ReplayFast.packedGroup 6 0x1445e440f7a176432caa98023027e2f2c1ce8249011a323c1b790af01da432c85d9553004604fc5e5839d04920234338909702a6223407b4153a12e42ec8659553004604fc5e5839d0492023464780ed05760dbc0f5861702a607f45d9819d17b907f689588330f7e548c09594fd140d054e52e8b8302a62e1a0f5c6ab21461af441981eb10261cb436241eb8d161a6456740f78d5602bc85189f714d22e740288ad281db432c85d9553004604fc5e5839d0492023433d82bb06de02e43ad8d2f00b24a7469f8d370a4a05f42f08151005e03b43618833105a03dc34881ea81ef1f2c3dc86ab01ee2be45488ccd181503de26c84db07a60f441f684e509ce1a64544802115c22b4c22f8b0281db04fc1ce8249179619ec94e875b219642ecaa98023011a03b4117816b03fa041c0db845f039103b686590bb2aa6008c09f8bcb073a0924046867b05761a441028021022a0344100804b0a9e460c110929d08be07ea046c6710cd60e7431082451b1e08a42fb90631a7e03b407b808d0541081636c8393027e2f2c33d82bb21960dbcaa9839d048a08740968247040a1f8a10ec393027e2f2c33d82bb21960dbc1ce80232aa6091429787e3107e2114123905b0e260d0c054915101ea4a747e8821c848f0e4c42088470f021c5418f83bf03ee0a8c8584243896612c406e4227a09a2b6a102c24b2c8a09420ebc15500b104ce09f8252819b049c113942e80a753840ef805318020da4014823f171a0e0451685f306fa04ac58a83592a1a0af47a094fd18562bfc44880cd17b1014e0ef823f00522e340298bad0a3a04cc0eb8b1480a701ac0ef8369223e20dc389853d00a507860148b8c837f038c7d3413d8486091c04240d780521afa04bc65102c100ce0df84b90a9500a61b790cb0066025c7d18cc3005204f437180d6827b3e8c04b803306e602bc0128b6e81af3e8c014803316860a241dc8b6080530eb404b823f00863e8c1d583af006600a41348375055a13b46618dc51e7a3aa47d691e50a86065c162813d01be385c13180e301d637f2019c029012e00cc1d783ad047e010c15882ad01ae13b475480c90762104c3b240d7a3ae527c0744033812e00cc5b78033005207841b7901b0072447c4168fc306d214bc8564033812e00cc014826906de08145ae91bf10661ee43df8b5f01ad08168fd80790b12587401c403386e600ca0f0c029012e09a40f0820516d60d4c91d883f21525772102c5e503c2025c134836f0d7620cc41687b90f7e3f0c9bd95b501af035c56041e1812e2dbc27f80e197de3e8a014c37513ba025c1ba89e906e600a4a5140d7858a097204bc09704d20dd407089e3169a035c0d18b33280a01e45a08b570a5242f2070c0e12946018401c94ef04d1038605080e100c200e41b98375280a07844ed82050e8d03860308039280a051413483751656276403c8b2f237e20cc41b87bf0e26149c99a409786ea09ac07084ab00c200e413694d1105a425c25891d70c1218bc35981a3165608ec3158527012e022a136d1d70c5e2ceca68882d212e068caf48b2c81c303841ba826b93ba0dd400682d113b10386030803906de182435980e1047655f431580df0116109ca6882a30bca20d441687d9212e18dc31c860f0c2616243958b2b2ae21a6c7e2828b299d09a61b9803e84cb0c5c0d7426393c21a0a130d12b22fe2f7a12ec4db1096548a086d5c910590016276810d042a0014105875b0425001634c8fa31c4e0a3c00281bb03ce0fb434d944b0c9a34441ac81db8fca084a086cfa32b6a206c3db810d0eb614fc10f85990a5a08da086cfa32b6a206c3db881d0f7a416c34684ed03b609040b2823504ba516caad86af09f6136484a83c3021a0b0c5b141dbab6a207482d834706f2081c3f2835901ea35446aa94f480ab285402a8f9a83af0df409695ba828719c409f9240807300e40a181db165100e6052803906e62c940a18b29014a00a458e403982862ca401c8687164900e60528143165200e436e883f215244ac58f87fb13ae2c9401c814316521b7442087bf03ae2c8c13191fb0b12167c130872a84c73f1c523426182864ac4594423784e21caa0edc52f163900e601c8aaf02862ca430c86150639075e0a18b29014a2fbc58e4039964a00e458f8b5f014900e659280a503b6275c2f981d703fe050c594869307260dd43fd803920de55ac41a8b230e5616fc3b8823f1ec5076e0eb80a502862ca48fd858915464f2c591859f0e55075e58e8a47068a050c59480a50d26075c4eb8fd723ee20ca0ebc0a503ae2c8c3d680a50286349c59441d782862ca405281d70d2655ec58d86b5087a034a0ebc14316522c6430c81431652076c592403b8a6200ea0a1c0a5164a075c58d853f2abe2abcada881d028642a445c8a4683af02940eb8b19163a2c940f0c3790fa61f2c2db928506f6353a0ebc54103ae1874aae8aaf164a2c74ada881d1036209482d87b70e2608dc3c241d7814a2c8c0d185e504ae2c620a1c53f0282009c59280a52abe3084557952316be207458f90a92ab21fec4eb40af968e57cc0ad837303c2282c5a38381036a09840ad81e114160b5c5a38143171617c41b986bd106620e43bc8715015e48c457740af86864a441df81d7054602ba130c1e1141654845a341e182b60dcc16b824d03c2052412f41e1a9c2) (ReplayFast.packedGroup 6 0x3fac688810d01660154027804d011a0ecc4ef8ea11bc2398c4d280c70061009e000800c802705040f48141002605d4060401382ea02d4009867b02de009c01a80be804f05bc05a867b004e00d61d39132804f02d42768094802702d40a0802709da1acc28c844302de00d400980bf012b0e9c1ac8094806b19c434e86eb226600d205ac14109da036437d8fb3111620ec338816f02ea44cc1ac80bf012b008c78f405380521fb201ac0bf1719005e126801b29c2066c126801b00c6005c1c9834f00a5005e12682a7008602d48b7802300360dbc0cd813f1796005c75f82bb0172018c01a8395148a07d43c482c902261d1460e8e4e806b008c01a81e5022a1dec04a81e2806b184401a824d003604fc5e5867b0ce219ac01182a7008602d48b78e690ff64c94a2c8839081e086c38a83c1019603cc727419b849a0a9c02180b522de006c1ce80231e5502561268371171a52ec1538043003617a4308813f179619ac3388017004607943439307012a162411685712345057e0af83a907220e741d1819b00520c0ca498abc833727a45609089068e2dba0afc39d0752057c1c883a304564d0442087bf2b6a084a0afc39d03a504b61f6815e81db22fc24d40cfa2925342050c0971879026e218819a80e3026c0c0405980520e1c02c403f825a28cc1a68ace8047008c038803f069a04b455e40718db2093c0318050804702841a6803f049e5434343802300e229cc30c80cf107e42a4a6880ec80e30284011950d047e01c2050c0232a1a028429e8369047e4102050c24f2a1a29cc0959487117101c6050853d2081018e317807080b318bc02c404b8c5e018a015c04b005503b6076802a80bb0174015405180a200aa003c00700550016002802a8323064401541b58c5e06d2004c62f001103fe31780fe8003000401541cfa30e00aa08dc11b005501ce31780728397303c01541b9ab4a00aa07dc0fb0055069e431802a8347346c015419d8c5e09620ccc62f258906563178bbc83172f040154187aa0a00aa0b3c1f1005505863178a2482ab58ec01541538c5e1cda0a8d1db0055034e069802a817702ec015414f905e00aa0a1d0df005504d6845802a826318bc3f441258c5e08f2086c64d00550426310802a81ef187c01540d98c3a00aa064c5fb0055030e2fb802a816b18bc2d440b38ca200aa04bc4c10055021e159802a80ef18bc03b405f8ca600aa02ed4e1000d016611e8b8c805f00a412f402d8a9248d43ef8a890db500ae02c8029005a01cc015402d805601647d1802d1682068c35f810d166500b6038802b805e04d402c82390d7e2e34416802b005a3e8c0c592431f86425c8e38d8317960b4c05c839d24861adc80f850d0c4e017c819832d00ba08940e885a901b2044c4b0405f9f46025c37f837915b500b67d1805916824cc45b5402b80b21afc4168fc304722e3401781350d6a0d4c0438b6b0dfe407c55d850d074602d410481110c4e52d40a4802b005a017a043c0591f461afc41b871324862f2c035867b0a7a021c2a38bf5160d021e02c86bf105a3f0c37f8226805f021c1a9805900e608e435f8b8d105a3f0c0178b6b0dfe407c55d850d02224134599402f80e608e4adf80b9073a0b4c69b81551cda075c035806f02ea05f47328151076639cc0178e69226e45f2043c059010e2d0435f882d1f8601c45fe8957012f2ff4122839d0dfe407c574850d24860b34612408780b23e8c35f882d212e4e72031c609181a35ec23a405982ce04fc031816700b2061c038c143047a518a02cc167048a0e7402c814f0a6a1b6434c823907261b847bc88410a861e0419681f72236594c101405982ce05541a986d90d320c44108961f040608e41c983430dc2210442387810e2a1be491981f702160e7485d90cb065a042403880590492021c1b7817d0396513448988db23aa0efc12d84cf1f2502360cc8e3480b7016c11e914e80b706cc30e8fb30df63144338866f00b602347d1405b824e06541ac92c9141a016a046c4ed036618747d986fb0ce23144184908b011a093c04b804e811b00a484581610ca23a5200ac163002901ee0d38e1e80c7073c9218166809749e4adc4023aa1a093cad88616800f001caa9824f06b203b401180e326b9001e865813f17960e7412486710c42091405c86b700a21b6402580c3206602dc196805d0c92190c32382b328de311c00383f5016603240be82651f55012e031805101da432c85d9553004604fc5e5839d0492023415d836f048a01ec02580f714d628dc09889b281ef0dbc092912b004220cc0ee87790c2e0ba2025c04b02a629ea03dc36f00f6012c07b81538dfe0d0c12340f794c2417c536407b86de01ecb2d86fe80f7008403d8a3520be28ca03dc36f225620cc3bc8363069a29cc82f8ace80c7014436c80ed219642ecaa98023027e2f2c1ce8249011a0aec1b782450a4a018c03d80f7024a008456e94fc824b0e4c1a1812522560a8c41990b10f02248a07bc5b5009501ee12280b90d6e054c06140638a4a014485d90cb2aa6008c09f8bcb073a09240468c8f01da19ec338836f048a02e435b80f7146e26cc1c9906f026201ec535806302a740cc02e8649213d03de29a8051a17603dc310813f179619c4292901d01da02bc1ce82492aa6008c865808d01721aac2928533037202dc57089ff14ee)))) (q (q (ReplayFast.packedGroup 6 0x1ee43e587bf03ca00967e48074802f3e8c0a38016800f0024003402186de015200bc01729c2002436c8050802f005c59a802100521afc41987bf1f920092010c0170012004c59540178012004c00b8b432bd21f5c41b80d6802f005c16b8009002614b401495e10f961efcada8021039e08da010c0251565005e00480130a5a1a2c01486bf2bc220b43e587bf212e1a9caf48023039e09c47e48a7c801f0174004cfa3005e002400781d3002e00cc004800f040e00849d6821e8043003c0048207002e00bc0e98027003210ac0184017805e002400781d30112023c2f482a70c2240ecad782170956006410f949f086618b405b8207025a128a007c02f1e9e002409f803b24860e7481c90cb2176003c33d801702d600841c986e501222fd406d805e806700e467d8018805f0024031802f0232501410f8207275a07b2018ca51040d009e12680b702323d3c018400f841a42ec865801701e10026007800901c202bc013800f001200cc0578029151a20b47e194dd007a00fc020811129c24de45fc4041801200a40da8f4f001e00cc05785792176554c00b8020807f00a4546882d1f8606c201ec00f001200cc0578611005217940328bb08077531c01d4033805217947d186c3105a3f0c00481b51e9e00cc09f90bb06fa490c00b802129ba01044df403380523e8c36080091e9e00cc00d8029036a005c2f28fa30d8620b47e19097001e2ce405b803102c20062019c0290bca3e8c36188370e2620b484b8009001e0b5c5f7895b212a3f1401e809b019d00c60518a0101bd00260318119001200c459640278bca095a004c2d100c604640078b2b0c5601242928045004e018c01f8149001213b408c86b300650126092914e806700a42f286c3106e1c4c41690970032182405180331f8a109c2de887718f212ac25b91ad08e20064051824d08ba46740ac81d10a92379c7838eb1037a012410d8fc080130a8c0228019004e018c01f8149014618ac1d4804f04762fa414c8223039a00240928c6a808b018c0304027801e018c02c815f004e002437a872a807f04940f0400f80e600fc0a080291e9e06d41c3815f008a355c007804d0086012c0b88eaa809b0e1c026809923e23eaa026d3fd1f55012e25580290c620a9c4a0846b05960f4c4a1400f808a05046ab8f4f007e00a40da838702be01345fa93f90cf6012c0cb81c502da05c40a980ff001d012e5fa84d30cde05046ab838702be012c05682f7013e04c40428043050e06640ea92c88097071c0ca8c86808b3d3c01f8029036a0e1c0af82d7028213e428e817502fa05ec025804523f250aa022ce6f1d4637d40228e36809714740f78018807f00fc01c801903de00a403981b51e9e00fc01c824d028213e402582a9009a05d40be817b00a639bc95e8df480a70aa47a78039049a50ac082907300a63dcc0a084f91bf603ac73992a121de039c03d8dfe80a705041c891f8809b05046ab805a809700a4021826704e631e401c86b50c1a022c21e80e8807f00fc092801a807f050427c802900c63d3c0da801700d60e7429e806f03ae2fd40ba817d02f6006406b942b128220d46fa8ea31c6e39bc3d387d9096a43ba01dc15f249500e68eb8ac70832028c21b851d0d6a05045fa81a10cd219bc1e4804b00da01e4038402f80c2006601781d9003206dc01c811901ba00ec29f93ad01a900ee01781d9003206dc01c811901ba14b4a15804d010500e60178019036e004c06a803902ae1f9410c80dd01521a2c7e3881d20b657a2017c019007200fc0a5924300a200ec0178f4f007200ec0148019171a005c12a403f8076006401c8053072200fc92590d313ee01448658f4f002d014e01d801900a600ec00c8b9501ae20e438a882d212e2e2c014802f14d20d0c1df806906f22dfa034c2a3206600e2017c03b00720df4017405ba8563e7a029cad3007f00ec00c8bad0d1600a406b89f3106616243dc87bf25663f245d18a6904c21bd40ff8b9d0186586201dc0290076004c35f88330f7e3e8c01f95b5105a425c5c38379028e2dea01fc03b1f4600a400986bf105a425c41987bf01c603640ae803f074e557429284ed0e223dbc1d9952316f60de45c3403f95860de4562403b80c600e200cc03900ba00e402d86110bca006402983911a5e149401d40198032016c2f28611007700e4a7090cb06de529c9978693159d006601c813f003201a404383911f96092403b80b90241006601c94e100a60e4401c90d3011a00e4029813f0722434c5e586710cd6016c9258029151a20cc3df88350fb209242f282a328f200642c4857123463e8c01f8691188e00ec353832d16f5023636c8f4f0205014e02980878a4a00e429a806b0072016c014949329c22b12029c05300b501a60e08b810a622dca02dc05b0149017ea15804d1ed9016e02d94e101a1016e052805d014a42ec04e94bb2aa602a202ac13328a2094a027c6b30c5602c2026c243033900d611f805e80630b447d14027804e04640188035176d00c6013806302322cd42f28029006100d61688368806352a41b4402784160da408c93ad0429004e29f8013028213b406c90811516009c1d486fb0b3220ec0d9866f027214648e580312a8a4b24034814d0996021c0d1403180b605f47d1859901b21bec33881350062072c0a440318366314408f817d0276) (q (ReplayFast.packedGroup 5 0x6b40768e16802b001400b8543028213e4008810b000613b4107823f04be05f47398e3d1bf601fc0138cdd0e860b5c60e8311068658a2009c14300350046002823f0022004c0cf8e1f02c6397a009c005002208fc0128005000608fc0d58013004200540c081230a8632a40c28181001202b40f98c4d030e03ba00ac0050042004c11f84ed002a05ec71e4015800a08fc0d48003035613b412f817f00fa150c00a86b50a0a043c4528bf68043001411f80031afd004e002823f000613b40098e2502ee05e40104013800a08fc00184ed002600840bb8e3e804300141494013800a08fc0d5817902fa004c7184011802200bc002823f03520082017c005047e0092013c07f031d00460028003047e00440d2819f1c8a394c72f816900270ebc12f4011800a004412f802709da00140be8012805b0014009402789da0014001823f1d52001407e8003030208fc7398005047e029c00180bd1bf600140728081023a08fc004802709f24a8466e824d05ae017400d402781c6111c644402589da3972008c00501fa000c11f836f02fe060c00881ab1c8a390463a83bb008600942d595cc804b331c16b82e70156391a008c00501fa000c1b7818302fe029c11f81af002239941d78e6c8023001411f93e1000a0394040836f014e03f4001823f026e1d4439d877500220ebc7474011819a0a5c0028127001254bc8628231064e0cc4186854304de1ad4282801101f1000e002823f032e06340c9801702de05cc0018e011c3e39046ef80e50049000e002801702e605bc0c68197047e000c6ff8e211bba039c012c8d712ce1d4a001c005032e08fc0108005022e005c0ba825f02e606340cb81c3047e008c27c84ed1ce637ec00185a513e2337479e804305ae4312011c0050a8500862768e16802f00142768013847e3eaa008c6b5021207e4269813d001b1ad406180c5011500060a0853d0001001e7f38f4c800b001c9be8009002e004c002800d04160854147816703cd0036003937d001203641d38fb30a4a005c7d1831100261a2c0068235048200440b2400d8012001c00b8fa300260014918800c800f001400b90bb1f46002400982070a4e13b411580070a8205140df4005801e0024002937d1f46005c0098213043e0036103800d2c55004600680571f8e1f4c3ef802d21460042006c7bf0f961ee401240078426281410f400589da009c006800500420b5c003402186b2008c01081491e3d001600b8009074200140944007804e003400b802f000e1f4c3df95b503b604aa017c0170012004c10387e501e9001e00b8fa306f2001c10f4027801a3e8c00b8009002608840fd83790fa6) (ReplayFast.packedGroup 4 0x84aa9802e800b0014ac58030800b3e8c276800501c600b2002c009002a149c06480111f4e008c04b80f7217e0f4c26c87c3104a005cb0980048023005401a817b00220e1c01d857b00120324001802702aa0404050403b862200f2008c0150622004401e8027233e005a01ac035002a0c4401d803d8682005c02b95228077009c0c440078866001c25e403581c6002401a8097000500d601a8173001207140e18027000603dc0c5815102364dba01ac173001207140e1819701c6032401180f7012e10cc0a884a326de03ec002c005006900e600280ae803b001400e4033800a0fda018c00503a500be002834e804f001411f4025800a2dba010c00503e9005e00281de802b00140ad4011800a041a001c4ed000a08fc00880031f5900460028003055613b49fc801902823e8c87f8015047e14b429781c917b23eac6df8dc31ce600a483585f10d1601fc12f883314260b6c0ba8aa700210056002823f002a13b46fd4015802a0014001823f205d0056002823f1f4614b429781c9005213b412f817d1f550046002823f1afd000e0028017002a05ec12f823f09da058c00880030a8613e47548e73004a335a00ac005004213b400b80110216000c11f80090a8613e435a81410a3a141c00a836f02fe39cc012806701a64002012c005047e))) (q (ReplayFast.packedGroup 3 0x1b8442087cb09ca0fb401593e0802300347d18005002222d400782068023000c003800b80120e4402e80b70025001e00680052aa6000c00a801d016e0444003801900224bcc30a872a800f002407b80c9029e055404b8191000e002c11987590ffd00567d1800d00060054aa98207000a14bc34886e1107e416c42087cb09da45442728f73003e00641f681ad095612f200ac0092aa60014103852b115e1f5c0dc90a3003100461c8924b040d0036001800900030004007801b00125914269866f0cf614f40a08d57087a000407b86b5016e069c09e8af301760034023829b025e4014049817d006d00160028031002e) (q (ReplayFast.packedGroup 2 0x1efc478958f003216240aa4007800a00a47d1852f0d0e001400385b326421b72003c0051f46001c0dd8b60800f001400386bd10661efcb0940078012001402e800302aa006435e882d1f8648ec1c894a70c2a1cac9599481092600ca002c0070006002c004800300220064219809701ee00147d1852f0d22) (ReplayFast.packedGroup 1 0x9c00180090002002c0078007000a56c45a1400b801e0094003cfa3000a000c003800d0072002401486bf1066)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35195 : (runProg 6 (evenMask 217) (s35195,get4 s35195 0) p35195).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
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
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 63] [60] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h32 h42 h43 h44 h46 h58 h64 h78 h79 h87 h96 h106 h107 h112 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u41 := (R u57 (R u43 (R u42 Z2086 42) 43) 57)
  have good : Claims4 f s35195 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z943 u23 23),(R Z5165 u112 112),(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R Z1817 u107 107),(R Z5836 u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u117 Z2785 117),(R Z6916 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4258 u29 29),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1127,(R Z5394 u124 124),Z1127,Z1127⟩,⟨Z1986,(R Z6082 u44 44),Z1986,Z1986⟩,⟨(R u121 Z2979 121),(R Z7429 u44 44),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u42 Z456 42),Z4494,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1330,Z5497,Z1330,Z1330⟩,⟨(R (R Z2320 u41 41) u46 46),Z6362,(R (R Z2320 u41 41) u46 46),(R (R Z2320 u41 41) u46 46)⟩,⟨(R (R Z3312 u96 96) u124 124),(R Z7656 u46 46),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u78 Z700 78),Z4694,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u78 Z1534 78),(R Z5680 u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2660,(R Z6582 u44 44),Z2660,Z2660⟩,⟨Z3575,(R (R Z7811 u44 44) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3861,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z990 4),(R Z5184 u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u68 Z1863 68),Z5855,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7067 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u78 Z268 78),Z4310,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1181 87),Z5411,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2025,Z6146,Z2025,Z2025⟩,⟨(R (R Z3050 u107 107) u124 124),(R Z7474 u44 44),(R (R Z3050 u107 107) u124 124),(R (R Z3050 u107 107) u124 124)⟩⟩,⟨⟨(R u4 Z563 4),Z4530,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1364,(R Z5527 u29 29),Z1364,Z1364⟩,⟨(R u78 Z2394 78),Z6426,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3357,(R Z7693 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z745 79),(R Z4722 u124 124),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u79 Z1595 79),(R Z5699 u124 124),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2695,Z6642,Z2695,Z2695⟩,⟨Z3671,Z7840,Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z88,Z3883,Z88,Z88⟩,⟨(R u117 Z1059 117),(R Z5324 u124 124),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1914 117),(R Z5872 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2895,(R Z7187 u64 64),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z341 4),Z4364,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u57 Z1245 57),(R Z5430 u29 29),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2059,(R Z6218 u46 46),Z2059,Z2059⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7526 u44 44),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4626,(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨Z1394,(R Z5562 u29 29),Z1394,Z1394⟩,⟨(R u79 Z2447 79),(R Z6490 u64 64),(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3422,(R (R Z7729 u46 46) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5088 u29 29),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R (R u32 Z1632 32) u64 64),(R Z5737 u112 112),(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨(R u53 Z2731 53),(R (R Z6686 u44 44) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4166,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1100,Z5357,Z1100,Z1100⟩,⟨Z1959,(R Z6014 u46 46),Z1959,Z1959⟩,⟨(R (R u57 (R Z2929 u41 41) 57) u58 58),(R Z7292 u64 64),(R (R u57 (R Z2929 u41 41) 57) u58 58),(R (R u57 (R Z2929 u41 41) 57) u58 58)⟩⟩,⟨⟨Z387,(R (R Z4410 u29 29) u124 124),Z387,Z387⟩,⟨Z1299,Z5463,Z1299,Z1299⟩,⟨(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),Z6305,(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58),(R (R (R (R u42 Z2162 42) u44 44) u46 46) u58 58)⟩,⟨(R Z3234 u64 64),(R Z7604 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u78 Z684 78),(R Z4670 u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1446 u96 96) u124 124),(R (R Z5578 u29 29) u124 124),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2576,(R Z6529 u64 64),Z2576,Z2576⟩,⟨Z3493,(R (R Z7765 u46 46) u64 64),Z3493,Z3493⟩⟩,⟨⟨Z887,(R Z5110 u29 29),Z887,Z887⟩,⟨Z1750,(R Z5819 u112 112),Z1750,Z1750⟩,⟨Z2753,(R Z6788 u44 44),Z2753,Z2753⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3829,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u87 Z961 87),Z5170,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u4 Z1828 4),(R (R Z5840 u112 112) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2789 117),Z6995,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u65 Z206 65),Z4272,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u87 Z1158 87),(R Z5398 u112 112),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2003,(R Z6098 u64 64),Z2003,Z2003⟩,⟨(R u57 Z3001 57),Z7438,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4502 u124 124),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1337,Z5501,Z1337,Z1337⟩,⟨Z2325,Z6378,Z2325,Z2325⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7672 u64 64),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4700 u124 124),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨Z1544,Z5685,Z1544,Z1544⟩,⟨Z2666,(R Z6598 u64 64),Z2666,Z2666⟩,⟨Z3609,(R (R Z7823 u44 44) u46 46),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1006 68),Z5189,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u53 Z1874 53),(R Z5860 u124 124),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2846 117),(R Z7117 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4322,(R (R Z302 u15 15) u23 23),(R (R Z302 u15 15) u23 23)⟩,⟨(R u32 Z1202 32),(R Z5415 u124 124),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2029,Z6162,Z2029,Z2029⟩,⟨(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R Z7482 u44 44) u64 64),(R (R (R Z3078 u44 44) u58 58) u64 64),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z581 68),Z4538,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1372,(R Z5531 u29 29),Z1372,Z1372⟩,⟨Z2403,Z6442,Z2403,Z2403⟩,⟨Z3376,(R Z7701 u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u79 Z749 79),Z4730,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5704,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨(R Z2714 u124 124),(R Z6654 u44 44),(R Z2714 u124 124),(R Z2714 u124 124)⟩,⟨Z3677,(R (R Z7844 u44 44) u46 46),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3950,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),(R Z5329 u29 29),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1936,Z5966,Z1936,Z1936⟩,⟨Z2901,(R Z7226 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z351 4),(R Z4376 u29 29),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1270 121),Z5448,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2077 u112 112),Z6238,(R Z2077 u112 112),(R Z2077 u112 112)⟩,⟨Z3198,(R Z7552 u44 44),Z3198,Z3198⟩⟩,⟨⟨(R u78 Z634 78),Z4636,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u32 Z1405 32),(R (R Z5566 u29 29) u112 112),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6495,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3428,(R Z7737 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u1 Z823 1),(R Z5095 u112 112),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1694 65),Z5742,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u117 Z2738 117),(R (R Z6697 u46 46) u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4172,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1107,Z5362,Z1107,Z1107⟩,⟨Z1968,(R Z6028 u64 64),Z1968,Z1968⟩,⟨(R u121 Z2933 121),(R Z7352 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4417 u29 29),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1310 u58 58),Z5484,(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨(R (R u43 (R Z2212 u41 41) 43) u44 44),Z6318,(R (R u43 (R Z2212 u41 41) 43) u44 44),(R (R u43 (R Z2212 u41 41) 43) u44 44)⟩,⟨Z3243,(R Z7624 u44 44),Z3243,Z3243⟩⟩,⟨⟨(R u78 Z688 78),Z4676,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1497,(R Z5582 u29 29),Z1497,Z1497⟩,⟨Z2602,Z6538,Z2602,Z2602⟩,⟨Z3501,(R Z7781 u64 64),Z3501,Z3501⟩⟩,⟨⟨Z901,(R Z5114 u29 29),Z901,Z901⟩,⟨(R Z1763 u106 106),Z5823,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u53 Z2757 53),(R Z6828 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z976 4),(R Z5176 u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1848 68),(R (R Z5847 u112 112) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2808 53),(R Z7026 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4293,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u87 Z1164 87),(R Z5402 u112 112),(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2011,Z6114,Z2011,Z2011⟩,⟨(R u57 (R u43 Z3011 43) 57),Z7444,(R u57 (R u43 Z3011 43) 57),(R u57 (R u43 Z3011 43) 57)⟩⟩,⟨⟨(R u79 Z531 79),Z4509,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1341,Z5505,Z1341,Z1341⟩,⟨Z2342,Z6394,Z2342,Z2342⟩,⟨Z3331,(R Z7679 u44 44),Z3331,Z3331⟩⟩,⟨⟨(R u79 Z737 79),Z4706,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1553,(R (R Z5690 u112 112) u124 124),Z1553,Z1553⟩,⟨Z2672,(R Z6611 u44 44),Z2672,Z2672⟩,⟨Z3616,Z7830,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1013 68),(R Z5313 u29 29),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u53 Z1891 53),Z5864,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2878,(R Z7144 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z4340,(R u87 (R u79 Z321 79) 87),(R u87 (R u79 Z321 79) 87)⟩,⟨(R u87 Z1212 87),(R Z5420 u29 29),(R u87 Z1212 87),(R u87 Z1212 87)⟩,⟨Z2038,Z6182,Z2038,Z2038⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7507 u44 44),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4545,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1377,(R Z5537 u29 29),Z1377,Z1377⟩,⟨Z2409,Z6454,Z2409,Z2409⟩,⟨Z3384,(R Z7717 u64 64),Z3384,Z3384⟩⟩,⟨⟨(R u79 Z753 79),Z5077,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u32 Z1611 32),(R Z5725 u112 112),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R Z2718 u124 124),(R Z6669 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4132,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1081,(R Z5335 u29 29),Z1081,Z1081⟩,⟨(R Z1946 u46 46),Z5982,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2905,(R Z7261 u46 46),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z366 68),(R Z4392 u29 29),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1277 121),Z5452,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2082 u112 112),Z6254,(R Z2082 u112 112),(R Z2082 u112 112)⟩,⟨Z3206,(R (R Z7560 u44 44) u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u79 Z639 79),Z4644,(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1418,(R (R Z5570 u29 29) u112 112),Z1418,Z1418⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6513 u44 44),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3445,(R Z7744 u46 46),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z845 65),(R Z5099 u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1706,(R Z5747 u124 124),Z1706,Z1706⟩,⟨(R u117 Z2743 117),(R Z6708 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4180 u124 124),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1116,Z5369,Z1116,Z1116⟩,⟨Z1973,Z6050,Z1973,Z1973⟩,⟨(R u121 Z2938 121),(R Z7390 u44 44),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4470,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1317,(R Z5488 u112 112),Z1317,Z1317⟩,⟨(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R Z6334 u46 46),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2291 u106 106) u107 107) u112 112) u124 124)⟩,⟨Z3247,(R Z7638 u44 44),Z3247,Z3247⟩⟩,⟨⟨(R u78 Z692 78),(R Z4684 u124 124),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1511 32),(R Z5586 u29 29),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2610,(R Z6550 u44 44),Z2610,Z2610⟩,⟨Z3531,(R Z7788 u44 44),Z3531,Z3531⟩⟩,⟨⟨Z914,Z5132,Z914,Z914⟩,⟨(R u43 Z1782 43),Z5827,(R u43 Z1782 43),(R u43 Z1782 43)⟩,⟨(R u53 Z2761 53),(R Z6868 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z984 4),(R Z5180 u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1857 68),(R (R Z5851 u112 112) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2820 53),Z7034,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z250 u14 14),Z4300,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u87 Z1177 87),Z5406,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2018,Z6130,Z2018,Z2018⟩,⟨(R u57 (R u43 Z3015 43) 57),Z7455,(R u57 (R u43 Z3015 43) 57),(R u57 (R u43 Z3015 43) 57)⟩⟩,⟨⟨(R u4 Z551 4),Z4522,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1349,(R Z5521 u29 29),Z1349,Z1349⟩,⟨Z2347,Z6410,Z2347,Z2347⟩,⟨Z3351,Z7688,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z741 79),Z4714,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u79 Z1591 79),Z5694,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2678,(R Z6626 u64 64),Z2678,Z2678⟩,⟨Z3639,(R Z7834 u44 44),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R (R Z1044 u23 23) u29 29),(R Z5320 u112 112),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨(R u117 Z1907 117),Z5868,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2884 u64 64),(R Z7164 u44 44),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z334,Z4354,Z334,Z334⟩,⟨(R Z1234 u96 96),(R Z5426 u29 29),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2050,Z6202,Z2050,Z2050⟩,⟨Z3158,(R Z7517 u44 44),Z3158,Z3158⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4550,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1390,(R Z5541 u29 29),Z1390,Z1390⟩,⟨(R u43 Z2418 43),(R Z6474 u44 44),(R u43 Z2418 43),(R u43 Z2418 43)⟩,⟨Z3413,(R Z7724 u44 44),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z757 79),Z5083,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u32 Z1618 32),Z5730,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨(R u53 Z2725 53),(R (R Z6674 u44 44) u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4146,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1093,(R Z5339 u29 29),Z1093,Z1093⟩,⟨Z1951,Z5998,Z1951,Z1951⟩,⟨Z2909,(R Z7282 u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z377 68),(R Z4400 u29 29),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1290,Z5458,Z1290,Z1290⟩,⟨(R (R (R (R u42 (R Z2157 u41 41) 42) u44 44) u46 46) u58 58),(R Z6274 u44 44),(R (R (R (R u42 (R Z2157 u41 41) 42) u44 44) u46 46) u58 58),(R (R (R (R u42 (R Z2157 u41 41) 42) u44 44) u46 46) u58 58)⟩,⟨Z3211,Z7576,Z3211,Z3211⟩⟩,⟨⟨(R u78 Z679 78),(R Z4660 u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5574 u29 29) u124 124),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6518 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3471,(R (R Z7759 u44 44) u46 46),Z3471,Z3471⟩⟩,⟨⟨Z877,(R Z5104 u29 29),Z877,Z877⟩,⟨(R u42 Z1729 42),(R Z5751 u124 124),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u117 Z2748 117),(R Z6730 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4187,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1123,(R Z5390 u112 112),Z1123,Z1123⟩,⟨Z1977,Z6066,Z1977,Z1977⟩,⟨(R u121 Z2943 121),Z7421,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4486 u112 112),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1326,(R Z5493 u112 112),Z1326,Z1326⟩,⟨Z2295,(R Z6348 u64 64),Z2295,Z2295⟩,⟨Z3261,Z7643,Z3261,Z3261⟩⟩,⟨⟨(R u78 Z696 78),Z4690,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1525 u14 14) u29 29),Z5659,(R (R Z1525 u14 14) u29 29),(R (R Z1525 u14 14) u29 29)⟩,⟨Z2634,(R Z6566 u64 64),Z2634,Z2634⟩,⟨Z3566,(R Z7795 u64 64),Z3566,Z3566⟩⟩,⟨⟨(R Z938 u23 23),(R Z5141 u112 112),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1813 u107 107),(R Z5832 u124 124),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2781 117),(R Z6876 u44 44),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3826,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z950 87),Z5166,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨Z1818,Z5837,Z1818,Z1818⟩,⟨(R u117 Z2786 117),(R Z6945 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4260 u29 29),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨Z1128,Z5395,Z1128,Z1128⟩,⟨Z1995,(R Z6086 u46 46),Z1995,Z1995⟩,⟨(R u121 Z2981 121),(R Z7433 u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4496,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1331,Z5498,Z1331,Z1331⟩,⟨(R Z2321 u41 41),Z6366,(R Z2321 u41 41),(R Z2321 u41 41)⟩,⟨(R (R (R Z3313 u96 96) u112 112) u124 124),(R Z7659 u64 64),(R (R (R Z3313 u96 96) u112 112) u124 124),(R (R (R Z3313 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u78 Z701 78),Z4696,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1535,Z5681,Z1535,Z1535⟩,⟨Z2661,(R Z6586 u46 46),Z2661,Z2661⟩,⟨Z3581,(R Z7818 u44 44),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3862,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z999 68),Z5186,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u68 Z1864 68),Z5856,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2843 117),(R Z7077 u44 44),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z274 78),Z4312,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1182,(R Z5412 u124 124),Z1182,Z1182⟩,⟨Z2026,(R Z6150 u44 44),Z2026,Z2026⟩,⟨(R (R (R Z3073 u44 44) u58 58) u64 64),(R Z7478 u64 64),(R (R (R Z3073 u44 44) u58 58) u64 64),(R (R (R Z3073 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4533,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1368,(R Z5528 u29 29),Z1368,Z1368⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z6430 u44 44),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨Z3372,(R Z7696 u64 64),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z746 79),(R Z4724 u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5701,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2704,Z6646,Z2704,Z2704⟩,⟨Z3672,(R Z7841 u64 64),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3884,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),Z5325,(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R u117 Z1917 117),Z5954,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2898,(R Z7197 u44 44),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z345 4),Z4366,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u57 Z1250 57),Z5443,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2060,Z6226,Z2060,Z2060⟩,⟨(R (R (R Z3184 u46 46) u58 58) u64 64),(R Z7541 u44 44),(R (R (R Z3184 u46 46) u58 58) u64 64),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u78 Z631 78),Z4629,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1395 32),(R (R Z5563 u29 29) u124 124),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R (R Z2448 u107 107) u112 112),(R Z6492 u64 64),(R (R Z2448 u107 107) u112 112),(R (R Z2448 u107 107) u112 112)⟩,⟨Z3424,Z7730,Z3424,Z3424⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),Z5090,(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R u1 Z1663 1),Z5738,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2735 53),(R (R Z6687 u44 44) u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4168,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1101,Z5359,Z1101,Z1101⟩,⟨Z1961,Z6018,Z1961,Z1961⟩,⟨(R u121 Z2930 121),(R Z7302 u44 44),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4412 u29 29) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,(R Z5481 u112 112),Z1300,Z1300⟩,⟨(R u43 Z2207 43),Z6306,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨(R Z3235 u64 64),(R Z7617 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u78 Z685 78),(R Z4672 u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1478,(R Z5579 u29 29),Z1478,Z1478⟩,⟨(R Z2581 u58 58),(R Z6530 u64 64),(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3495,(R Z7767 u64 64),Z3495,Z3495⟩⟩,⟨⟨Z888,(R Z5111 u29 29),Z888,Z888⟩,⟨(R Z1760 u106 106),(R (R Z5820 u112 112) u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u53 Z2754 53),(R Z6792 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3830,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z967,Z5171,Z967,Z967⟩,⟨(R u4 Z1831 4),(R Z5842 u112 112),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2805,(R Z7017 u44 44),Z2805,Z2805⟩⟩,⟨⟨(R u65 Z212 65),Z4282,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u87 Z1160 87),(R Z5399 u112 112),(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2005,(R Z6100 u64 64),Z2005,Z2005⟩,⟨(R u57 (R u43 Z3002 43) 57),(R Z7439 u44 44),(R u57 (R u43 Z3002 43) 57),(R u57 (R u43 Z3002 43) 57)⟩⟩,⟨⟨Z493,(R Z4504 u124 124),Z493,Z493⟩,⟨Z1338,Z5502,Z1338,Z1338⟩,⟨Z2330,(R Z6382 u44 44),Z2330,Z2330⟩,⟨Z3318,(R Z7674 u46 46),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z734 79),Z4701,(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u78 Z1545 78),Z5686,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2667,Z6602,Z2667,Z2667⟩,⟨Z3613,(R Z7824 u44 44),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1008 68),(R Z5190 u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u53 Z1879 53),(R Z5861 u124 124),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z7123 u44 44),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4326,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1205 u23 23),(R Z5416 u124 124),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2030,(R Z6166 u64 64),Z2030,Z2030⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7485 u46 46) u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),Z4540,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1373,(R Z5534 u29 29),Z1373,Z1373⟩,⟨Z2404,(R Z6446 u64 64),Z2404,Z2404⟩,⟨Z3378,(R Z7704 u64 64),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z750 79),Z4732,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u32 Z1607 32),(R Z5705 u124 124),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2715,(R Z6658 u46 46),Z2715,Z2715⟩,⟨Z3680,(R (R (R Z7845 u44 44) u46 46) u64 64),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3954,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),(R Z5332 u29 29),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1937,Z5970,Z1937,Z1937⟩,⟨Z2902,(R Z7233 u44 44),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z352 4),(R Z4378 u29 29),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1271 121),Z5449,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2078 u112 112),Z6242,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3199,(R Z7556 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z635 78),(R Z4637 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u32 Z1406 32),(R (R Z5567 u29 29) u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6498,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3430,(R Z7740 u64 64),Z3430,Z3430⟩⟩,⟨⟨Z833,Z5096,Z833,Z833⟩,⟨(R u65 Z1698 65),Z5743,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u117 Z2740 117),(R (R Z6698 u46 46) u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4174,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1108,Z5365,Z1108,Z1108⟩,⟨Z1970,Z6034,Z1970,Z1970⟩,⟨(R u121 Z2934 121),(R Z7357 u44 44),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4418 u29 29),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1311 u58 58),(R Z5485 u124 124),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨(R (R u43 (R Z2213 u41 41) 43) u44 44),Z6322,(R (R u43 (R Z2213 u41 41) 43) u44 44),(R (R u43 (R Z2213 u41 41) 43) u44 44)⟩,⟨Z3244,Z7633,Z3244,Z3244⟩⟩,⟨⟨(R u78 Z689 78),Z4678,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1498,(R Z5583 u29 29),Z1498,Z1498⟩,⟨Z2607,Z6542,Z2607,Z2607⟩,⟨Z3505,(R Z7782 u44 44),Z3505,Z3505⟩⟩,⟨⟨Z908,Z5127,Z908,Z908⟩,⟨(R Z1764 u106 106),Z5824,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u53 Z2758 53),Z6831,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3837,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z978 4),(R Z5177 u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1851 68),(R Z5848 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2809 53),(R (R Z7027 u44 44) u46 46),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z225,Z4294,Z225,Z225⟩,⟨(R u87 Z1169 87),Z5403,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2012,Z6118,Z2012,Z2012⟩,⟨(R u57 Z3012 57),Z7447,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z543 u107 107),Z4510,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨Z1344,(R Z5506 u124 124),Z1344,Z1344⟩,⟨Z2344,(R Z6398 u64 64),Z2344,Z2344⟩,⟨Z3337,(R (R Z7681 u44 44) u64 64),Z3337,Z3337⟩⟩,⟨⟨(R u79 Z738 79),Z4708,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u32 Z1560 32),(R Z5691 u112 112),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2674,(R Z6614 u46 46),Z2674,Z2674⟩,⟨Z3619,(R Z7831 u64 64),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1015 68),Z5315,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1900 117),Z5865,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R Z2880 u64 64),(R Z7153 u44 44),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z322 79),Z4346,(R u79 Z322 79),(R u79 Z322 79)⟩,⟨(R u87 Z1215 87),(R Z5423 u29 29),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2044,Z6186,Z2044,Z2044⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7510,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4546,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1386,(R Z5538 u29 29),Z1386,Z1386⟩,⟨(R u43 Z2412 43),Z6458,(R u43 Z2412 43),(R u43 Z2412 43)⟩,⟨Z3385,(R Z7718 u44 44),Z3385,Z3385⟩⟩,⟨⟨(R u79 Z754 79),Z5080,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u32 Z1612 32),Z5726,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u53 Z2721 53),(R Z6670 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4134 u29 29),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1087,(R Z5336 u29 29),Z1087,Z1087⟩,⟨(R Z1948 u46 46),Z5986,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2906,(R Z7264 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4394 u29 29) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1279 121),Z5453,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z6258,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3207,(R (R Z7563 u46 46) u64 64),Z3207,Z3207⟩⟩,⟨⟨(R u79 Z640 79),Z4646,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1422,(R (R Z5571 u29 29) u112 112),Z1422,Z1422⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z6514 u44 44),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3446,(R Z7747 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z851 65),Z5100,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1712,Z5748,Z1712,Z1712⟩,⟨(R u117 Z2744 117),(R Z6710 u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4182,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1117,(R Z5370 u124 124),Z1117,Z1117⟩,⟨Z1974,Z6054,Z1974,Z1974⟩,⟨(R u121 Z2939 121),(R (R Z7391 u44 44) u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z427 65),Z4472,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1319,(R Z5490 u112 112),Z1319,Z1319⟩,⟨(R (R (R Z2292 u106 106) u107 107) u124 124),Z6338,(R (R (R Z2292 u106 106) u107 107) u124 124),(R (R (R Z2292 u106 106) u107 107) u124 124)⟩,⟨Z3258,(R Z7639 u46 46),Z3258,Z3258⟩⟩,⟨⟨(R u78 Z693 78),Z4686,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u32 Z1513 32),Z5655,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2611,(R Z6554 u46 46),Z2611,Z2611⟩,⟨Z3534,(R (R Z7790 u44 44) u64 64),Z3534,Z3534⟩⟩,⟨⟨Z915,(R Z5135 u124 124),Z915,Z915⟩,⟨Z1788,Z5828,Z1788,Z1788⟩,⟨(R u53 Z2762 53),(R Z6869 u44 44),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3858,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z986 4),Z5181,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u68 Z1859 68),(R Z5852 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2833 117),(R Z7035 u64 64),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R Z254 u14 14),(R Z4302 u124 124),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u87 Z1178 87),Z5407,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2021,Z6134,Z2021,Z2021⟩,⟨(R u121 Z3036 121),(R Z7456 u44 44),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4524,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1353,(R Z5524 u29 29),Z1353,Z1353⟩,⟨Z2382,Z6414,Z2382,Z2382⟩,⟨Z3352,Z7689,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z742 79),Z4716,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1592,(R Z5695 u124 124),Z1592,Z1592⟩,⟨Z2684,Z6630,Z2684,Z2684⟩,⟨Z3644,(R Z7835 u44 44),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5321,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨(R u117 Z1909 117),(R Z5869 u124 124),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2885 u64 64),(R Z7165 u44 44),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4358 u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1235,(R Z5427 u29 29),Z1235,Z1235⟩,⟨Z2053,Z6206,Z2053,Z2053⟩,⟨(R (R (R Z3179 u46 46) u58 58) u64 64),(R Z7518 u46 46),(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R (R Z3179 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4552,(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1391,(R (R Z5559 u29 29) u112 112),Z1391,Z1391⟩,⟨Z2441,(R Z6478 u46 46),Z2441,Z2441⟩,⟨Z3415,(R Z7725 u44 44),Z3415,Z3415⟩⟩,⟨⟨Z758,(R Z5085 u124 124),Z758,Z758⟩,⟨(R u32 Z1620 32),Z5731,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R u53 Z2726 53),(R Z6678 u44 44),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3707⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4148,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1097,Z5352,Z1097,Z1097⟩,⟨Z1954,Z6002,Z1954,Z1954⟩,⟨Z2910,(R Z7285 u44 44),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z378 68),(R Z4402 u29 29),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1291,Z5460,Z1291,Z1291⟩,⟨(R (R (R (R u42 (R Z2159 u41 41) 42) u44 44) u46 46) u58 58),Z6294,(R (R (R (R u42 (R Z2159 u41 41) 42) u44 44) u46 46) u58 58),(R (R (R (R u42 (R Z2159 u41 41) 42) u44 44) u46 46) u58 58)⟩,⟨Z3231,(R Z7577 u64 64),Z3231,Z3231⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4662 u112 112) u124 124),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1443 u96 96) u124 124),(R Z5575 u29 29),(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6519 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3477,(R Z7760 u44 44),Z3477,Z3477⟩⟩,⟨⟨Z879,(R Z5107 u29 29),Z879,Z879⟩,⟨Z1735,Z5752,Z1735,Z1735⟩,⟨(R u117 Z2749 117),(R Z6744 u46 46),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3758⟩⟩,⟨⟨⟨Z175,Z4188,Z175,Z175⟩,⟨Z1124,Z5391,Z1124,Z1124⟩,⟨Z1981,Z6070,Z1981,Z1981⟩,⟨(R u121 Z2944 121),Z7423,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z436,(R Z4488 u112 112),Z436,Z436⟩,⟨Z1327,Z5494,Z1327,Z1327⟩,⟨(R (R Z2316 u41 41) u46 46),Z6350,(R (R Z2316 u41 41) u46 46),(R (R Z2316 u41 41) u46 46)⟩,⟨Z3263,(R Z7647 u44 44),Z3263,Z3263⟩⟩,⟨⟨(R u78 Z697 78),Z4691,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1531,(R Z5660 u124 124),Z1531,Z1531⟩,⟨Z2635,Z6570,Z2635,Z2635⟩,⟨Z3568,(R Z7798 u44 44),Z3568,Z3568⟩⟩,⟨⟨(R Z940 u23 23),Z5142,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1814,Z5833,Z1814,Z1814⟩,⟨(R u117 Z2782 117),(R (R Z6877 u44 44) u64 64),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3827,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z954 87),Z5168,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u4 Z1822 4),(R Z5838 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2787 117),Z6968,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z193 1),Z4266,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R u87 Z1156 87),Z5396,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1998,Z6090,Z1998,Z1998⟩,⟨Z2999,Z7434,Z2999,Z2999⟩⟩,⟨⟨(R u78 Z472 78),Z4498,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1335,Z5499,Z1335,Z1335⟩,⟨Z2322,Z6370,Z2322,Z2322⟩,⟨(R (R Z3314 u96 96) u112 112),(R Z7666 u64 64),(R (R Z3314 u96 96) u112 112),(R (R Z3314 u96 96) u112 112)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4697 u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u78 Z1536 78),Z5683,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2662,Z6590,Z2662,Z2662⟩,⟨Z3601,Z7820,Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3863,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1002 68),(R Z5187 u124 124),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1865,(R Z5857 u124 124),Z1865,Z1865⟩,⟨(R u117 Z2844 117),(R Z7081 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z277,(R Z4314 u29 29),Z277,Z277⟩,⟨(R u32 Z1196 32),Z5413,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2027,(R Z6154 u46 46),Z2027,Z2027⟩,⟨(R (R Z3074 u58 58) u64 64),(R (R Z7479 u44 44) u46 46),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4534,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1369,(R (R Z5529 u29 29) u124 124),Z1369,Z1369⟩,⟨Z2401,(R Z6434 u46 46),Z2401,Z2401⟩,⟨Z3373,Z7699,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z747 79),(R Z4726 u124 124),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u87 Z1597 87),(R Z5702 u124 124),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2705,(R Z6650 u64 64),Z2705,Z2705⟩,⟨Z3674,(R Z7842 u64 64),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3885,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),Z5326,(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z1919,Z5958,Z1919,Z1919⟩,⟨Z2899,(R Z7201 u64 64),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z346 4),Z4368,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1265 121),Z5446,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2068,(R Z6230 u64 64),Z2068,Z2068⟩,⟨Z3196,(R Z7547 u44 44),Z3196,Z3196⟩⟩,⟨⟨(R u78 Z632 78),Z4630,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1398,(R Z5564 u29 29),Z1398,Z1398⟩,⟨Z2463,Z6493,Z2463,Z2463⟩,⟨Z3425,Z7735,Z3425,Z3425⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),Z5091,(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R u65 Z1689 65),(R Z5740 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2736 53),(R (R Z6688 u44 44) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3715⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4169,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1102,(R Z5360 u124 124),Z1102,Z1102⟩,⟨Z1965,Z6022,Z1965,Z1965⟩,⟨(R u121 Z2931 121),(R Z7306 u64 64),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4414 u29 29),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,Z5482,Z1302,Z1302⟩,⟨(R (R u43 (R Z2210 u41 41) 43) u44 44),Z6310,(R (R u43 (R Z2210 u41 41) 43) u44 44),(R (R u43 (R Z2210 u41 41) 43) u44 44)⟩,⟨Z3237,Z7620,Z3237,Z3237⟩⟩,⟨⟨(R u78 Z686 78),Z4673,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1495,(R Z5580 u29 29),Z1495,Z1495⟩,⟨(R Z2582 u58 58),(R Z6531 u64 64),(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3498,(R Z7777 u44 44),Z3498,Z3498⟩⟩,⟨⟨Z895,(R (R Z5112 u29 29) u124 124),Z895,Z895⟩,⟨Z1761,(R Z5821 u112 112),Z1761,Z1761⟩,⟨(R u53 Z2755 53),(R Z6801 u44 44),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3831,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z970,(R Z5172 u112 112),Z970,Z970⟩,⟨(R u4 Z1834 4),(R Z5843 u112 112),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2806,(R Z7021 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z214 65),(R Z4288 u112 112),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u87 Z1161 87),(R (R Z5400 u112 112) u124 124),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2008,Z6102,Z2008,Z2008⟩,⟨(R u57 Z3003 57),Z7442,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u43 Z509 43),Z4506,(R u43 Z509 43),(R u43 Z509 43)⟩,⟨Z1339,(R Z5503 u124 124),Z1339,Z1339⟩,⟨Z2332,(R Z6386 u46 46),Z2332,Z2332⟩,⟨Z3321,(R Z7677 u64 64),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z735 79),Z4702,(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u78 Z1546 78),(R Z5687 u112 112),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2668,Z6606,Z2668,Z2668⟩,⟨Z3614,(R Z7825 u44 44),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1010 68),(R Z5191 u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u53 Z1885 53),Z5862,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 (R u87 Z2848 87) 117),(R Z7127 u64 64),(R u117 (R u87 Z2848 87) 117),(R u117 (R u87 Z2848 87) 117)⟩⟩,⟨⟨(R (R Z306 u15 15) u23 23),Z4328,(R (R Z306 u15 15) u23 23),(R (R Z306 u15 15) u23 23)⟩,⟨(R u87 Z1209 87),Z5417,(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z2032,Z6170,Z2032,Z2032⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7500 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4542 u124 124),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1374,(R (R Z5535 u29 29) u112 112),Z1374,Z1374⟩,⟨(R u43 Z2406 43),(R Z6448 u64 64),(R u43 Z2406 43),(R u43 Z2406 43)⟩,⟨Z3380,(R Z7707 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z751 79),(R Z5074 u29 29),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u32 Z1608 32),(R Z5706 u124 124),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨(R Z2716 u124 124),Z6662,(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3683,(R (R Z7847 u44 44) u64 64),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4126,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1076,(R (R Z5333 u29 29) u112 112),Z1076,Z1076⟩,⟨Z1943,Z5974,Z1943,Z1943⟩,⟨Z2903,(R Z7237 u64 64),Z2903,Z2903⟩⟩,⟨⟨(R u4 Z353 4),(R Z4380 u29 29),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1274 121),Z5450,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2080 u112 112),Z6246,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3200,(R (R Z7557 u44 44) u46 46),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z637 79),(R Z4638 u124 124),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1407 32),(R (R Z5568 u29 29) u112 112),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6502,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3441,Z7742,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z840 65),Z5097,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5744 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u117 Z2741 117),Z6702,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4176,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1113,Z5367,Z1113,Z1113⟩,⟨Z1971,Z6042,Z1971,Z1971⟩,⟨(R u121 Z2936 121),(R Z7369 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4419 u29 29),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1312 u58 58),Z5486,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),Z6326,(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124),(R (R (R (R Z2289 u106 106) u107 107) u112 112) u124 124)⟩,⟨Z3245,Z7634,Z3245,Z3245⟩⟩,⟨⟨(R u78 Z690 78),Z4680,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1499,(R (R Z5584 u29 29) u124 124),Z1499,Z1499⟩,⟨Z2608,Z6546,Z2608,Z2608⟩,⟨Z3521,(R Z7786 u64 64),Z3521,Z3521⟩⟩,⟨⟨Z911,Z5130,Z911,Z911⟩,⟨Z1765,(R Z5825 u124 124),Z1765,Z1765⟩,⟨(R u53 Z2759 53),(R Z6859 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3840,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z980 4),Z5178,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1853 68),(R Z5849 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2817 53),(R Z7028 u44 44),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z228,Z4296,Z228,Z228⟩,⟨(R u87 Z1172 87),Z5404,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2014,Z6122,Z2014,Z2014⟩,⟨(R u57 (R u43 Z3013 43) 57),(R Z7448 u44 44),(R u57 (R u43 Z3013 43) 57),(R u57 (R u43 Z3013 43) 57)⟩⟩,⟨⟨Z546,Z4511,Z546,Z546⟩,⟨Z1346,(R Z5507 u124 124),Z1346,Z1346⟩,⟨Z2345,Z6402,Z2345,Z2345⟩,⟨Z3339,(R (R Z7684 u46 46) u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u79 Z739 79),(R Z4710 u124 124),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R (R Z1579 u15 15) u23 23) u29 29),(R Z5692 u112 112),(R (R (R Z1579 u15 15) u23 23) u29 29),(R (R (R Z1579 u15 15) u23 23) u29 29)⟩,⟨Z2675,Z6618,Z2675,Z2675⟩,⟨Z3620,(R Z7832 u64 64),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1016 68),Z5316,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1903 117),(R Z5866 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R Z2881 u64 64),(R Z7158 u44 44),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u87 Z323 87),Z4350,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R u87 Z1218 87),(R (R Z5424 u29 29) u112 112),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2046,Z6190,Z2046,Z2046⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7512,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z599,Z4547,Z599,Z599⟩,⟨Z1388,(R (R Z5539 u29 29) u124 124),Z1388,Z1388⟩,⟨(R u43 Z2413 43),Z6462,(R u43 Z2413 43),(R u43 Z2413 43)⟩,⟨Z3386,(R Z7722 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u79 Z755 79),(R Z5081 u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u32 Z1614 32),Z5728,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u53 Z2722 53),(R Z6672 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4136 u29 29),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R (R Z5337 u29 29) u124 124),Z1088,Z1088⟩,⟨(R Z1949 u46 46),Z5990,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2907,(R Z7273 u44 44),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4396 u29 29) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 Z1280 121),Z5456,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z6262,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3208,(R Z7566 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z641 79),Z4648,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1423,(R Z5572 u29 29),Z1423,Z1423⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6515 u44 44),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3469,(R Z7754 u44 44),Z3469,Z3469⟩⟩,⟨⟨Z859,Z5101,Z859,Z859⟩,⟨(R u42 Z1720 42),Z5749,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R u117 Z2745 117),(R Z6712 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3738⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4185,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1119,Z5371,Z1119,Z1119⟩,⟨Z1975,Z6058,Z1975,Z1975⟩,⟨(R u121 Z2941 121),Z7412,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z428 65),Z4482,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R (R Z5491 u112 112) u124 124),Z1322,Z1322⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),Z6342,(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3259,Z7641,Z3259,Z3259⟩⟩,⟨⟨(R u78 Z694 78),Z4688,(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u32 Z1515 32),(R Z5656 u112 112),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2613,Z6558,Z2613,Z2613⟩,⟨Z3550,(R Z7791 u46 46),Z3550,Z3550⟩⟩,⟨⟨Z916,Z5136,Z916,Z916⟩,⟨Z1797,(R Z5829 u124 124),Z1797,Z1797⟩,⟨(R u53 Z2763 53),(R Z6873 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3859,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z987 4),Z5182,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u68 Z1860 68),Z5853,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2834 117),(R Z7048 u44 44),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u78 Z262 78),(R Z4304 u124 124),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1179 87),Z5408,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2023,Z6138,Z2023,Z2023⟩,⟨(R u121 Z3038 121),(R Z7460 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4526 u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1358,(R (R Z5525 u29 29) u112 112),Z1358,Z1358⟩,⟨(R u78 Z2383 78),Z6418,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3353,Z7691,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z743 79),Z4718,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5697,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2690,(R Z6634 u44 44),Z2690,Z2690⟩,⟨Z3649,(R (R Z7836 u44 44) u64 64),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1056 117),Z5322,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1911 117),(R Z5870 u124 124),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2890,(R (R Z7166 u44 44) u64 64),Z2890,Z2890⟩⟩,⟨⟨(R u4 Z339 4),(R Z4360 u124 124),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1239 57),(R (R Z5428 u29 29) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2056,Z6210,Z2056,Z2056⟩,⟨(R (R Z3180 u58 58) u64 64),Z7520,(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4622 u112 112),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1392,(R Z5560 u29 29),Z1392,Z1392⟩,⟨(R u79 Z2442 79),Z6482,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3417,(R (R Z7726 u44 44) u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u32 Z777 32),Z5086,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u32 Z1623 32),(R (R Z5735 u112 112) u124 124),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u53 Z2728 53),(R Z6682 u44 44),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3708⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4158,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1098,Z5355,Z1098,Z1098⟩,⟨Z1955,Z6006,Z1955,Z1955⟩,⟨Z2911,(R (R Z7286 u44 44) u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z379 68),(R Z4406 u29 29),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1294,(R Z5461 u124 124),Z1294,Z1294⟩,⟨(R (R (R u42 (R Z2160 u41 41) 42) u44 44) u58 58),Z6298,(R (R (R u42 (R Z2160 u41 41) 42) u44 44) u58 58),(R (R (R u42 (R Z2160 u41 41) 42) u44 44) u58 58)⟩,⟨(R Z3232 u64 64),Z7586,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4664 u112 112) u124 124),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1444 u124 124),(R Z5576 u29 29),(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2560,Z6522,Z2560,Z2560⟩,⟨Z3488,(R Z7761 u44 44),Z3488,Z3488⟩⟩,⟨⟨Z882,(R (R Z5108 u29 29) u112 112),Z882,Z882⟩,⟨Z1741,(R Z5817 u112 112),Z1741,Z1741⟩,⟨(R u117 Z2751 117),(R Z6747 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4254,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1125,Z5392,Z1125,Z1125⟩,⟨Z1982,Z6074,Z1982,Z1982⟩,⟨(R u121 Z2945 121),Z7424,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z440,Z4490,Z440,Z440⟩,⟨Z1328,Z5495,Z1328,Z1328⟩,⟨(R (R Z2318 u41 41) u46 46),Z6354,(R (R Z2318 u41 41) u46 46),(R (R Z2318 u41 41) u46 46)⟩,⟨Z3292,(R Z7651 u64 64),Z3292,Z3292⟩⟩,⟨⟨(R u78 Z698 78),Z4692,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u78 Z1532 78),Z5661,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2639,Z6574,Z2639,Z2639⟩,⟨Z3570,(R (R Z7808 u44 44) u46 46),Z3570,Z3570⟩⟩,⟨⟨Z941,(R Z5145 u124 124),Z941,Z941⟩,⟨(R Z1815 u107 107),Z5834,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2783 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z956 87),(R Z5169 u124 124),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u4 Z1825 4),(R Z5839 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2788 117),(R Z6981 u64 64),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u65 Z202 65),Z4270,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u87 Z1157 87),(R Z5397 u112 112),(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2001,Z6094,Z2001,Z2001⟩,⟨(R u57 Z3000 57),Z7435,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4500,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1336,(R Z5500 u124 124),Z1336,Z1336⟩,⟨Z2323,Z6374,Z2323,Z2323⟩,⟨(R (R (R Z3315 u96 96) u112 112) u124 124),(R Z7668 u44 44),(R (R (R Z3315 u96 96) u112 112) u124 124),(R (R (R Z3315 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4698 u124 124),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u78 Z1543 78),(R Z5684 u124 124),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2665,Z6594,Z2665,Z2665⟩,⟨Z3603,(R Z7822 u64 64),Z3603,Z3603⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3864,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1004 68),Z5188,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1871,Z5859,Z1871,Z1871⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7113 u44 44),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z281,(R Z4316 u29 29),Z281,Z281⟩,⟨(R u32 Z1197 32),Z5414,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2028,Z6158,Z2028,Z2028⟩,⟨(R (R (R Z3075 u44 44) u58 58) u64 64),(R Z7480 u44 44),(R (R (R Z3075 u44 44) u58 58) u64 64),(R (R (R Z3075 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z580 68),Z4536,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1370,(R Z5530 u29 29),Z1370,Z1370⟩,⟨(R u43 Z2402 43),Z6438,(R u43 Z2402 43),(R u43 Z2402 43)⟩,⟨Z3375,(R Z7700 u44 44),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z748 79),(R Z4728 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u79 Z1598 79),Z5703,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨(R Z2713 u124 124),(R Z6652 u64 64),(R Z2713 u124 124),(R Z2713 u124 124)⟩,⟨Z3675,(R (R Z7843 u44 44) u46 46),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3886,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5328 u29 29),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z1924,Z5962,Z1924,Z1924⟩,⟨Z2900,(R Z7214 u64 64),Z2900,Z2900⟩⟩,⟨⟨(R u4 Z347 4),(R Z4374 u29 29),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1268 121),(R Z5447 u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2072,(R Z6232 u64 64),Z2072,Z2072⟩,⟨Z3197,(R Z7551 u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z633 78),Z4632,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u32 Z1401 32),(R Z5565 u29 29),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6494,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3427,(R Z7736 u44 44),Z3427,Z3427⟩⟩,⟨⟨(R u1 Z814 1),Z5094,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1692 65),Z5741,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u117 Z2737 117),(R Z6694 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4170,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1104,Z5361,Z1104,Z1104⟩,⟨Z1966,(R Z6026 u64 64),Z1966,Z1966⟩,⟨(R u121 Z2932 121),(R Z7342 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4416 u29 29),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,Z5483,Z1305,Z1305⟩,⟨(R (R u43 (R Z2211 u41 41) 43) u44 44),Z6314,(R (R u43 (R Z2211 u41 41) 43) u44 44),(R (R u43 (R Z2211 u41 41) 43) u44 44)⟩,⟨Z3242,(R Z7622 u64 64),Z3242,Z3242⟩⟩,⟨⟨(R u78 Z687 78),Z4674,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1496,(R (R Z5581 u29 29) u124 124),Z1496,Z1496⟩,⟨(R Z2585 u58 58),Z6534,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3500,(R Z7778 u46 46),Z3500,Z3500⟩⟩,⟨⟨Z899,(R Z5113 u29 29),Z899,Z899⟩,⟨(R Z1762 u106 106),(R Z5822 u112 112),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2756 53),(R Z6824 u44 44),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3833,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z973 4),(R (R Z5175 u112 112) u124 124),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u4 Z1837 4),(R Z5846 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2807 53),(R Z7022 u44 44),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4290,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u87 Z1163 87),(R Z5401 u112 112),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2010,Z6110,Z2010,Z2010⟩,⟨(R u57 Z3010 57),(R Z7443 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4508,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1340,Z5504,Z1340,Z1340⟩,⟨Z2334,Z6390,Z2334,Z2334⟩,⟨Z3323,(R (R Z7678 u44 44) u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z736 79),Z4704,(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1548 u96 96),(R Z5689 u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2671,(R Z6610 u44 44),Z2671,Z2671⟩,⟨Z3615,(R (R Z7826 u44 44) u64 64),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1012 68),Z5192,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u53 Z1888 53),(R Z5863 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2859,(R Z7132 u44 44),Z2859,Z2859⟩⟩,⟨⟨(R (R Z307 u15 15) u23 23),Z4338,(R (R Z307 u15 15) u23 23),(R (R Z307 u15 15) u23 23)⟩,⟨(R u87 Z1211 87),(R Z5419 u29 29),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z2033,Z6174,Z2033,Z2033⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7501,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4544 u124 124),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1375,(R Z5536 u29 29),Z1375,Z1375⟩,⟨(R u43 Z2407 43),Z6450,(R u43 Z2407 43),(R u43 Z2407 43)⟩,⟨Z3382,(R Z7711 u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z752 79),Z5076,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u32 Z1609 32),Z5707,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R Z2717 u124 124),Z6666,(R Z2717 u124 124),(R Z2717 u124 124)⟩,⟨Z3684,(R (R Z7848 u44 44) u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4130,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1079,(R Z5334 u29 29),Z1079,Z1079⟩,⟨(R Z1945 u46 46),Z5978,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨Z2904,(R Z7247 u64 64),Z2904,Z2904⟩⟩,⟨⟨(R u68 Z361 68),(R Z4390 u29 29),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1276 121),(R Z5451 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2081 u112 112),Z6250,(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3205,(R Z7559 u44 44),Z3205,Z3205⟩⟩,⟨⟨(R u79 Z638 79),(R Z4640 u124 124),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1413 32),(R (R (R Z5569 u29 29) u112 112) u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6510,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3443,(R Z7743 u44 44),Z3443,Z3443⟩⟩,⟨⟨(R u65 Z843 65),Z5098,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1703 65),Z5746,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u117 Z2742 117),(R Z6706 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4178 u124 124),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1114,Z5368,Z1114,Z1114⟩,⟨Z1972,Z6046,Z1972,Z1972⟩,⟨(R u121 Z2937 121),(R Z7387 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4420 u29 29),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1316,Z5487,Z1316,Z1316⟩,⟨(R (R (R Z2290 u106 106) u107 107) u112 112),(R Z6330 u44 44),(R (R (R Z2290 u106 106) u107 107) u112 112),(R (R (R Z2290 u106 106) u107 107) u112 112)⟩,⟨Z3246,Z7635,Z3246,Z3246⟩⟩,⟨⟨(R u78 Z691 78),(R Z4682 u124 124),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1500,(R (R Z5585 u29 29) u124 124),Z1500,Z1500⟩,⟨Z2609,(R Z6549 u44 44),Z2609,Z2609⟩,⟨Z3527,(R (R Z7787 u44 44) u46 46),Z3527,Z3527⟩⟩,⟨⟨Z913,(R Z5131 u112 112),Z913,Z913⟩,⟨Z1771,Z5826,Z1771,Z1771⟩,⟨(R u53 Z2760 53),(R Z6864 u44 44),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3841,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z982 4),Z5179,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1854 68),(R (R Z5850 u112 112) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2818 53),(R (R Z7030 u44 44) u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4298,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u87 Z1176 87),(R Z5405 u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2016,Z6126,Z2016,Z2016⟩,⟨(R u57 Z3014 57),(R Z7452 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4512,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1347,Z5508,Z1347,Z1347⟩,⟨Z2346,Z6406,Z2346,Z2346⟩,⟨Z3341,(R Z7686 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z740 79),(R Z4712 u124 124),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u87 Z1590 87),Z5693,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2677,Z6622,Z2677,Z2677⟩,⟨Z3637,(R (R Z7833 u44 44) u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1023,Z5319,Z1023,Z1023⟩,⟨(R u117 Z1905 117),(R Z5867 u124 124),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2883 u64 64),(R Z7162 u64 64),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u87 (R u79 Z327 79) 87),Z4352,(R u87 (R u79 Z327 79) 87),(R u87 (R u79 Z327 79) 87)⟩,⟨Z1224,(R Z5425 u29 29),Z1224,Z1224⟩,⟨Z2047,Z6194,Z2047,Z2047⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7514,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R (R (R Z620 u14 14) u15 15) u29 29),Z4548,(R (R (R Z620 u14 14) u15 15) u29 29),(R (R (R Z620 u14 14) u15 15) u29 29)⟩,⟨Z1389,(R Z5540 u29 29),Z1389,Z1389⟩,⟨Z2415,Z6470,Z2415,Z2415⟩,⟨Z3412,(R (R Z7723 u44 44) u46 46),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z756 79),Z5082,(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u32 Z1617 32),(R Z5729 u124 124),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u53 Z2724 53),(R (R Z6673 u44 44) u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4142,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,(R Z5338 u29 29),Z1090,Z1090⟩,⟨(R Z1950 u46 46),Z5994,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨Z2908,(R Z7277 u64 64),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z373 68),(R Z4398 u29 29),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1288,(R Z5457 u112 112),Z1288,Z1288⟩,⟨(R (R Z2131 u106 106) u107 107),Z6266,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨Z3209,Z7567,Z3209,Z3209⟩⟩,⟨⟨Z644,(R Z4658 u112 112),Z644,Z644⟩,⟨(R Z1441 u96 96),(R Z5573 u29 29),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6517 u46 46),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3470,(R Z7758 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z864,(R Z5103 u29 29),Z864,Z864⟩,⟨(R u42 Z1726 42),(R Z5750 u124 124),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R u117 Z2747 117),(R Z6726 u44 44),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3739⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4186,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1120,Z5372,Z1120,Z1120⟩,⟨Z1976,Z6062,Z1976,Z1976⟩,⟨(R u121 Z2942 121),Z7416,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4484,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1325,(R Z5492 u112 112),Z1325,Z1325⟩,⟨(R (R (R Z2294 u106 106) u112 112) u124 124),(R Z6346 u64 64),(R (R (R Z2294 u106 106) u112 112) u124 124),(R (R (R Z2294 u106 106) u112 112) u124 124)⟩,⟨Z3260,(R Z7642 u64 64),Z3260,Z3260⟩⟩,⟨⟨(R u78 Z695 78),Z4689,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1518,Z5657,Z1518,Z1518⟩,⟨Z2623,Z6562,Z2623,Z2623⟩,⟨Z3564,(R (R Z7793 u46 46) u64 64),Z3564,Z3564⟩⟩,⟨⟨Z917,Z5137,Z917,Z917⟩,⟨Z1803,Z5831,Z1803,Z1803⟩,⟨(R u117 Z2780 117),(R (R Z6874 u44 44) u46 46),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3860,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z989 4),Z5183,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u68 Z1862 68),(R Z5854 u124 124),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2835 117),(R Z7052 u64 64),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4306,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1180 87),(R Z5409 u124 124),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2024,Z6142,Z2024,Z2024⟩,⟨(R u121 Z3040 121),(R Z7473 u64 64),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4528 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1363,(R Z5526 u29 29),Z1363,Z1363⟩,⟨(R u78 Z2384 78),Z6422,(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3355,(R Z7692 u44 44),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z744 79),Z4720,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u87 Z1594 87),Z5698,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2693,(R Z6638 u46 46),Z2693,Z2693⟩,⟨Z3651,(R (R Z7839 u46 46) u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1058 117),Z5323,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1913 117),Z5871,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2893,(R (R Z7169 u46 46) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u4 Z340 4),Z4362,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u57 Z1244 57),(R Z5429 u29 29),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2057,(R Z6214 u44 44),Z2057,Z2057⟩,⟨(R (R (R Z3181 u46 46) u58 58) u64 64),(R Z7521 u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64),(R (R (R Z3181 u46 46) u58 58) u64 64)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4624 u112 112),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨Z1393,(R Z5561 u29 29),Z1393,Z1393⟩,⟨(R u79 Z2443 79),Z6486,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3418,(R Z7728 u46 46),Z3418,Z3418⟩⟩,⟨⟨(R u32 Z778 32),Z5087,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5736 u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨(R u53 Z2729 53),(R (R Z6685 u44 44) u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4160,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1099,(R Z5356 u112 112),Z1099,Z1099⟩,⟨Z1957,(R Z6010 u44 44),Z1957,Z1957⟩,⟨(R u57 Z2922 57),(R (R Z7289 u46 46) u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z384,(R Z4408 u29 29),Z384,Z384⟩,⟨Z1296,Z5462,Z1296,Z1296⟩,⟨(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),Z6302,(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58),(R (R (R u42 (R Z2161 u41 41) 42) u46 46) u58 58)⟩,⟨(R Z3233 u64 64),(R Z7587 u64 64),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u78 Z682 78),(R Z4668 u112 112),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5577 u29 29),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨Z2572,Z6526,Z2572,Z2572⟩,⟨Z3489,(R (R Z7762 u44 44) u64 64),Z3489,Z3489⟩⟩,⟨⟨Z885,(R Z5109 u29 29),Z885,Z885⟩,⟨Z1744,(R Z5818 u112 112),Z1744,Z1744⟩,⟨(R u117 Z2752 117),(R Z6763 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4256,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1126,Z5393,Z1126,Z1126⟩,⟨Z1984,Z6078,Z1984,Z1984⟩,⟨(R u121 Z2977 121),Z7425,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u42 Z450 42),Z4493,(R u42 Z450 42),(R u42 Z450 42)⟩,⟨Z1329,(R Z5496 u124 124),Z1329,Z1329⟩,⟨(R Z2319 u46 46),Z6358,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3311 u112 112) u124 124),(R Z7655 u44 44),(R (R Z3311 u112 112) u124 124),(R (R Z3311 u112 112) u124 124)⟩⟩,⟨⟨(R u78 Z699 78),Z4693,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1533,Z5662,Z1533,Z1533⟩,⟨Z2648,Z6578,Z2648,Z2648⟩,⟨Z3572,(R Z7810 u44 44),Z3572,Z3572⟩⟩,⟨⟨(R Z942 u23 23),Z5147,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R Z1816 u107 107),(R Z5835 u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u117 Z2784 117),(R Z6900 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3806⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35195 ok35195)
