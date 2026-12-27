import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s23032 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 1144026463994478599) (lf 90119) (lf 90119)) (node (lf 1026919682161262724) (lf 1144026463994478646) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 119311441748167) (lf 15235530972) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249067261) (lf 122059750178896) (lf 17249067261) (lf 17249067261))) (node (node (lf 11476770955) (lf 10603642926) (lf 11476770955) (lf 11476770955)) (node (lf 12550824083) (lf 9298194943326812946490) (lf 12550824083) (lf 12550824083)) (node (lf 122610245099679) (lf 7969669061156398088212) (lf 122610245099679) (lf 122610245099679)) (lf 3522861)) (node (node (lf 810731505810817156) (lf 1135030262003892320) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4765294659) (lf 1022418279878557708) (lf 4765294659) (lf 4765294659)) (node (lf 13282128667113555558440) (lf 747685506053357600) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3309929)) (node (node (lf 12684845197) (lf 112155823800366) (lf 12684845197) (lf 12684845197)) (node (lf 1679437) (lf 124809335046180) (lf 1679437) (lf 1679437)) (node (lf 2056437) (lf 122058408591408) (lf 2056437) (lf 2056437)) (lf 138546786959365))) (node (node (node (lf 1597603) (lf 123154362794068) (lf 1597603) (lf 1597603)) (node (lf 3288670247) (lf 1008926169741606966) (lf 3288670247) (lf 3288670247)) (node (lf 53332287348809) (lf 990879888347234316) (lf 53332287348809) (lf 53332287348809)) (lf 3383707)) (node (node (lf 9961593089371192508422) (lf 1026919681690992692) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 103915996881045) (lf 125351037141070) (lf 103915996881045) (lf 103915996881045)) (node (lf 123710025212113) (lf 999913476418306068) (lf 123710025212113) (lf 123710025212113)) (lf 3260741)) (node (node (lf 3825410071) (lf 117653515976748) (lf 3825410071) (lf 3825410071)) (node (lf 125907840344261) (lf 140754333843470) (lf 125907840344261) (lf 125907840344261)) (node (lf 1941675) (lf 990910676015448096) (lf 1941675) (lf 1941675)) (lf 3219847)) (node (node (lf 990895282853200012) (lf 1144037459110920238) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8707800064226900869260) (lf 124809469362224) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2072821) (lf 140750106329144) (lf 2072821) (lf 2072821)) (lf 139646903238702))) (node (node (node (lf 1368199) (lf 1008926172358901850) (lf 1368199) (lf 1368199)) (node (lf 1400875) (lf 8043699252721969889338) (lf 1400875) (lf 1400875)) (node (lf 1558312547387064346) (lf 1153003977508569102) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 3326223)) (node (node (lf 9731956877) (lf 1035930179480633402) (lf 9731956877) (lf 9731956877)) (node (lf 12416622761) (lf 1144039658134208596) (lf 12416622761) (lf 12416622761)) (node (lf 9445746397716005191840) (lf 122058408378390) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3260753)) (node (node (lf 14563942553) (lf 117653516222508) (lf 14563942553) (lf 14563942553)) (node (lf 1035945575462789254) (lf 1022424877619511318) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941733) (lf 792723701350400036) (lf 1941733) (lf 1941733)) (lf 9060384773)) (node (node (lf 999887088878043278) (lf 9371783757939645825076) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 15101206673) (lf 114361826566224) (lf 15101206673) (lf 15101206673)) (node (lf 17181868248) (lf 17181671612) (lf 17181868248) (lf 17181868248)) (lf 1144013270459334708))) (node (node (node (lf 1253509) (lf 1144039658604183652) (lf 1253509) (lf 1253509)) (node (lf 3154436111) (lf 1135009369000935482) (lf 3154436111) (lf 3154436111)) (node (lf 15101305051) (lf 140750105985038) (lf 15101305051) (lf 15101305051)) (lf 3211553)) (node (node (lf 10134659219) (lf 117658348077140) (lf 10134659219) (lf 10134659219)) (node (lf 138551150198964) (lf 9371972933313251541088) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076771388835266596) (lf 7969786158045244817434) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3318163)) (node (node (lf 12550627467) (lf 5234933806) (lf 12550627467) (lf 12550627467)) (node (lf 14027399365) (lf 124807187529760) (lf 14027399365) (lf 14027399365)) (node (lf 17248936113) (lf 7969786164642314584102) (lf 17248936113) (lf 17248936113)) (lf 125354929856612)) (node (node (lf 11476967587) (lf 9371972909123995729972) (lf 11476967587) (lf 11476967587)) (node (lf 64327135043605) (lf 1022435875822960708) (lf 64327135043605) (lf 64327135043605)) (node (lf 208915598884980) (lf 140752253911108) (lf 208915598884980) (lf 208915598884980)) (lf 102263641767994)))) (node (node (node (node (lf 548875) (lf 117656804573262) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 125351037091894) (lf 56628540203047) (lf 56628540203047)) (node (lf 119311441649815) (lf 6493893502061884063756) (lf 119311441649815) (lf 119311441649815)) (node (lf 17249067233) (lf 140752388292696) (lf 17249067233) (lf 17249067233))) (node (node (lf 13624270987) (lf 10603888686) (lf 13624270987) (lf 13624270987)) (node (lf 11363716797751741530148) (lf 1144026463994495052) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1008928926708973726) (lf 7674566191972782178324) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3473717)) (node (node (lf 84023517546404981246148614) (lf 1144039660281905252) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 14161600707) (lf 1022425976460066828) (lf 14161600707) (lf 14161600707)) (node (lf 893003) (lf 990888685782564896) (lf 893003) (lf 893003)) (lf 3506539)) (node (node (lf 12684894357) (lf 1144026463994478638) (lf 12684894357) (lf 12684894357)) (node (lf 59928820162573) (lf 1022425978204897318) (lf 59928820162573) (lf 59928820162573)) (node (lf 2056419) (lf 7969885249331675054128) (lf 2056419) (lf 2056419)) (lf 139646432804871))) (node (node (node (lf 303109) (lf 126452897726548) (lf 303109) (lf 303109)) (node (lf 3825541157) (lf 1144034160575987766) (lf 3825541157) (lf 3825541157)) (node (lf 12691760790363645214744) (lf 120958896668684) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 3260681)) (node (node (lf 86871083442310) (lf 119857371365430) (lf 86871083442310) (lf 86871083442310)) (node (lf 9002857884217955877012) (lf 1135026961187029070) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 141302345490641) (lf 5903651740395191353366) (lf 141302345490641) (lf 141302345490641)) (lf 3211591)) (node (node (lf 5972893717) (lf 139646432886828) (lf 5972893717) (lf 5972893717)) (node (lf 1026932878448541828) (lf 1022413882368851988) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1958059) (lf 140752253616160) (lf 1958059) (lf 1958059)) (lf 3441021)) (node (node (lf 88521357615247) (lf 1144052852273938478) (lf 88521357615247) (lf 88521357615247)) (node (lf 44535523106831) (lf 140754334122032) (lf 44535523106831) (lf 44535523106831)) (node (lf 16980549813) (lf 140752253812792) (lf 16980549813) (lf 16980549813)) (lf 981883680853491717))) (node (node (node (lf 204817) (lf 1135026961925505114) (lf 204817) (lf 204817)) (node (lf 12550758563) (lf 9298077849736501100602) (lf 12550758563) (lf 12550758563)) (node (lf 122610379350219) (lf 7305631307199385174030) (lf 122610379350219) (lf 122610379350219)) (lf 3277077)) (node (node (lf 10805715085) (lf 112160789921868) (lf 10805715085) (lf 10805715085)) (node (lf 3959840795) (lf 9371927891819419615318) (lf 3959840795) (lf 3959840795)) (node (lf 827491) (lf 999907978994302998) (lf 827491) (lf 827491)) (lf 3359063)) (node (node (lf 50031738707979) (lf 1144031961552699436) (lf 50031738707979) (lf 50031738707979)) (node (lf 5436416071) (lf 124809334931478) (lf 5436416071) (lf 5436416071)) (node (lf 15906676941) (lf 120958896865316) (lf 15906676941) (lf 15906676941)) (lf 139647037456389)) (node (node (lf 6509830169) (lf 1008905279020580916) (lf 6509830169) (lf 6509830169)) (node (lf 6107603027) (lf 14765490275) (lf 6107603027) (lf 6107603027)) (node (lf 17181638840) (lf 7674737355146901635140) (lf 17181638840) (lf 17181638840)) (lf 117656804573238))) (node (node (node (lf 1384593) (lf 1144040758250029158) (lf 1384593) (lf 1384593)) (node (lf 11215841098488869093392) (lf 9371909862027747311674) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 139103322218701) (lf 1153030365788028942) (lf 139103322218701) (lf 139103322218701)) (lf 3424547)) (node (node (lf 10403111059) (lf 138549069316180) (lf 10403111059) (lf 10403111059)) (node (lf 450607) (lf 9371981942711529554020) (lf 450607) (lf 450607)) (node (lf 1062975421309026468) (lf 990900780007997466) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3490145)) (node (node (lf 120407194820755) (lf 138546787041326) (lf 120407194820755) (lf 120407194820755)) (node (lf 1663051) (lf 1022435873407041568) (lf 1663051) (lf 1663051)) (node (lf 140753462198480) (lf 1153022670817132582) (lf 140753462198480) (lf 140753462198480)) (lf 138549069406332)) (node (node (lf 8338730055520019054755) (lf 102260219002934) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 102762974708232082422267924) (lf 140752723673156) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 141304224522429) (lf 936857581124190278) (lf 141304224522429) (lf 141304224522429)) (lf 1008908577555300357)))) (node (node (node (node (lf 1204359) (lf 138546787237893) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 119852807913526) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 999917878962176198) (lf 6051198665889813790732) (lf 999917878962176198) (lf 999917878962176198)) (lf 2105569)) (node (node (lf 9887652990688889487364) (lf 125354929586222) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 101716973740181) (lf 9298140910026889052236) (lf 101716973740181) (lf 101716973740181)) (node (lf 1144036915530088606) (lf 7231862348601457147924) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3277113)) (node (node (lf 711652314142883974) (lf 102258474074156) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 46734412161093) (lf 124809469067276) (lf 46734412161093) (lf 46734412161093)) (node (lf 909387) (lf 999900283083882528) (lf 909387) (lf 909387)) (lf 3391859)) (node (node (lf 14832607393) (lf 117653516222510) (lf 14832607393) (lf 14832607393)) (node (lf 114912724082829) (lf 124805710676006) (lf 114912724082829) (lf 114912724082829)) (node (lf 1728691) (lf 1153035865627951152) (lf 1728691) (lf 1728691)) (lf 9060139054))) (node (node (node (lf 1351813) (lf 981902375571374166) (lf 1351813) (lf 1351813)) (node (lf 7046897705) (lf 1035953265466703926) (lf 7046897705) (lf 7046897705)) (node (lf 123709622509721) (lf 7969885229540465754124) (lf 123709622509721) (lf 123709622509721)) (lf 3195149)) (node (node (lf 3288473615) (lf 139648580960310) (lf 3288473615) (lf 3288473615)) (node (lf 7986421815) (lf 1135032458745249870) (lf 7986421815) (lf 7986421815)) (node (lf 123709890961569) (lf 6789122477532624715798) (lf 123709890961569) (lf 123709890961569)) (lf 3342663)) (node (node (lf 10268893333) (lf 1144016568389681196) (lf 10268893333) (lf 10268893333)) (node (lf 56630687948871) (lf 1022431474555158548) (lf 56630687948871) (lf 56630687948871)) (node (lf 1663147) (lf 7674593222366639472676) (lf 1663147) (lf 1663147)) (lf 3359103)) (node (node (lf 122606352326799) (lf 1035926877187260468) (lf 122606352326799) (lf 122606352326799)) (node (lf 53331750412305) (lf 1022431476971077688) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523800631) (lf 120960239239248) (lf 8523800631) (lf 8523800631)) (lf 1026919680147488820))) (node (node (node (lf 598041) (lf 1035951068658057312) (lf 598041) (lf 598041)) (node (lf 26941055082509) (lf 1008908577555464250) (lf 26941055082509) (lf 26941055082509)) (node (lf 122610245066907) (lf 846767998940528654) (lf 122610245066907) (lf 122610245066907)) (lf 3227927)) (node (node (lf 14027071633) (lf 1135019266887614540) (lf 14027071633) (lf 14027071633)) (node (lf 1126003273486450858) (lf 8412724223781565628506) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1876195) (lf 120956346236950) (lf 1876195) (lf 1876195)) (lf 3227993)) (node (node (lf 1270064576834265098) (lf 1144039658134208556) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 5973286981) (lf 124807187480602) (lf 5973286981) (lf 5973286981)) (node (lf 7449927759) (lf 1153029267752779812) (lf 7449927759) (lf 7449927759)) (lf 10604306486)) (node (node (lf 10805829777) (lf 1144013269855010868) (lf 10805829777) (lf 10805829777)) (node (lf 14430134419) (lf 12617318499) (lf 14430134419) (lf 14430134419)) (node (lf 1007675) (lf 7969930296323065118788) (lf 1007675) (lf 1007675)) (lf 126452897726518))) (node (node (node (lf 1646761) (lf 10603642924) (lf 1646761) (lf 1646761)) (node (lf 3959857203) (lf 9298140900131284402234) (lf 3959857203) (lf 3959857203)) (node (lf 1135030266232520908) (lf 1153040261392826382) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3227941)) (node (node (lf 1220629) (lf 1144031963700510806) (lf 1220629) (lf 1220629)) (node (lf 8523309111) (lf 1022395190134030348) (lf 8523309111) (lf 8523309111)) (node (lf 57731273252903) (lf 140752387784730) (lf 57731273252903) (lf 57731273252903)) (lf 3457381)) (node (node (lf 120409073868947) (lf 102260219002926) (lf 120409073868947) (lf 120409073868947)) (node (lf 6107521091) (lf 140752723378208) (lf 6107521091) (lf 6107521091)) (node (lf 140753327751344) (lf 999907980068044838) (lf 140753327751344) (lf 140753327751344)) (lf 98964972404780)) (node (node (lf 55528894341157) (lf 1135009369000722486) (lf 55528894341157) (lf 55528894341157)) (node (lf 48934106587159) (lf 1022435876628267088) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445872513899808129212) (lf 120959567462470) (lf 9445872513899808129212) (lf 9445872513899808129212)) (lf 112159246417996)))) (node (node (node (node (lf 1335435) (lf 139647037456462) (lf 1335435) (lf 1335435)) (node (lf 126455112851590) (lf 138546787287094) (lf 126455112851590) (lf 126455112851590)) (node (lf 999917328870719638) (lf 6493974566855176880140) (lf 999917328870719638) (lf 999917328870719638)) (lf 3260675)) (node (node (lf 13758505101) (lf 98966650388532) (lf 13758505101) (lf 13758505101)) (node (lf 103916265447573) (lf 9371972922318135263308) (lf 103916265447573) (lf 103916265447573)) (node (lf 193520556769312) (lf 122058408362004) (lf 193520556769312) (lf 193520556769312)) (lf 3547567)) (node (node (lf 963857191810515078) (lf 918833285130780716) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 97926681079912863791333380) (lf 1022424877082640398) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1958125) (lf 140750106132512) (lf 1958125) (lf 1958125)) (lf 3539315)) (node (node (lf 14832607373) (lf 1008926169741606958) (lf 14832607373) (lf 14832607373)) (node (lf 130306155323533) (lf 1022425978875985968) (lf 130306155323533) (lf 130306155323533)) (node (lf 8389566517) (lf 140752253747248) (lf 8389566517) (lf 8389566517)) (lf 8926167086))) (node (node (node (lf 319495) (lf 1135024762163740677) (lf 319495) (lf 319495)) (node (lf 11879653541) (lf 1144040757645852726) (lf 11879653541) (lf 11879653541)) (node (lf 15101272217) (lf 1153002877996924942) (lf 15101272217) (lf 15101272217)) (lf 3162383)) (node (node (lf 5435957261) (lf 963872585442574394) (lf 5435957261) (lf 5435957261)) (node (lf 1515577) (lf 1144031961552699476) (lf 1515577) (lf 1515577)) (node (lf 141302345441489) (lf 1153012774138593302) (lf 141302345441489) (lf 141302345441489)) (lf 3359055)) (node (node (lf 10805780629) (lf 1144026463994478636) (lf 10805780629) (lf 10805780629)) (node (lf 127008023060679) (lf 1022408384944848918) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693613) (lf 846773497975144484) (lf 7315693613) (lf 7315693613)) (lf 3473791)) (node (node (lf 122606218043535) (lf 837768492375031860) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027432137) (lf 140752723574840) (lf 14027432137) (lf 14027432137)) (node (lf 17248985305) (lf 122060287737944) (lf 17248985305) (lf 17248985305)) (lf 1135006070465789957))) (node (node (node (lf 1253511) (lf 1035953267547095140) (lf 1253511) (lf 1253511)) (node (lf 11068532857727317475340) (lf 963872580610719802) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 9224371956933029609626) (lf 990888684574605326) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3195163)) (node (node (lf 1543675923) (lf 123155906297934) (lf 1543675923) (lf 1543675923)) (node (lf 1126002723126591642) (lf 9298194960918998990938) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1876069) (lf 7305631313796454940698) (lf 1876069) (lf 1876069)) (lf 3391835)) (node (node (lf 12550660251) (lf 98961684070446) (lf 12550660251) (lf 12550660251)) (node (lf 7047159881) (lf 1022407286104293408) (lf 7047159881) (lf 7047159881)) (node (lf 1958119) (lf 120957285761060) (lf 1958119) (lf 1958119)) (lf 10604306516)) (node (node (lf 2617548835) (lf 9371927873127721943092) (lf 2617548835) (lf 2617548835)) (node (lf 48933972369429) (lf 17181409403) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056379) (lf 990910678431367236) (lf 2056379) (lf 2056379)) (lf 139646903238710))) (node (node (node (lf 1812045835) (lf 123155906297900) (lf 1812045835) (lf 1812045835)) (node (lf 12550840499) (lf 9298167921729048674362) (lf 12550840499) (lf 12550840499)) (node (lf 140202833862871) (lf 140752387686414) (lf 140202833862871) (lf 140202833862871)) (lf 3260711)) (node (node (lf 10182981044251920580612) (lf 1135026963469008986) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 466977) (lf 1022405085738827788) (lf 466977) (lf 466977)) (node (lf 130857387704486) (lf 990882088712699936) (lf 130857387704486) (lf 130857387704486)) (lf 3178857)) (node (node (lf 14832378011) (lf 1026922976333217838) (lf 14832378011) (lf 14832378011)) (node (lf 13758980235) (lf 1022424878559035428) (lf 13758980235) (lf 13758980235)) (node (lf 974931) (lf 972868785957175334) (lf 974931) (lf 974931)) (lf 8926167084)) (node (node (lf 125906229469349) (lf 963882476215304246) (lf 125906229469349) (lf 125906229469349)) (node (lf 12618104419557713788998) (lf 140752723771472) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1153061709118554334) (lf 999917878491414608) (lf 1153061709118554334) (lf 1153061709118554334)) (lf 1026932871938015237))))) (node (node (node (node (node (lf 548871) (lf 1144026464598868044) (lf 548871) (lf 548871)) (node (lf 1026919682362613892) (lf 5637783606) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 119311441748119) (lf 15235514472) (lf 119311441748119) (lf 119311441748119)) (node (lf 17249067261) (lf 140752388227152) (lf 17249067261) (lf 17249067261))) (node (node (lf 13624254603) (lf 102265185058862) (lf 13624254603) (lf 13624254603)) (node (lf 1482805) (lf 9371981919621785370682) (lf 1482805) (lf 1482805)) (node (lf 140202699612319) (lf 1153003977911222292) (lf 140202699612319) (lf 140202699612319)) (lf 3211569)) (node (node (lf 1237015) (lf 1144037461258649696) (lf 1237015) (lf 1237015)) (node (lf 13356277955) (lf 103363489062924) (lf 13356277955) (lf 13356277955)) (node (lf 1621353597059530792) (lf 7305703374689027883040) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3342697)) (node (node (lf 14832328845) (lf 963882476215304238) (lf 14832328845) (lf 14832328845)) (node (lf 44535388921869) (lf 124805576458276) (lf 44535388921869) (lf 44535388921869)) (node (lf 2007267) (lf 140750106263600) (lf 2007267) (lf 2007267)) (lf 138547391594540))) (node (node (node (lf 7158066364012550996100) (lf 125353251864660) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1026940568519524406) (lf 3825541159) (lf 3825541159)) (node (lf 53332287348761) (lf 7674638245168773726220) (lf 53332287348761) (lf 53332287348761)) (lf 3178761)) (node (node (lf 87420906365067) (lf 1035926880945750068) (lf 87420906365067) (lf 87420906365067)) (node (lf 9002857885867424759972) (lf 138546787287118) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123710025212065) (lf 122060555845652) (lf 123710025212065) (lf 123710025212065)) (lf 3293509)) (node (node (lf 5972893719) (lf 119852807667756) (lf 5972893719) (lf 5972893719)) (node (lf 918844288368394372) (lf 1022405086275698708) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958115) (lf 972865487422292000) (lf 1958115) (lf 1958115)) (lf 3375485)) (node (node (lf 990895282450497676) (lf 1035953265466703918) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8707854109071898132620) (lf 140749300326448) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007269) (lf 999907981276004408) (lf 2007269) (lf 2007269)) (lf 139647037456430))) (node (node (node (lf 1630343) (lf 1026940570734198874) (lf 1630343) (lf 1630343)) (node (lf 3154485291) (lf 8265060181606887161914) (lf 3154485291) (lf 3154485291)) (node (lf 1558312547386998810) (lf 5903651735997144842254) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 3178773)) (node (node (lf 10805715087) (lf 1135009371282964538) (lf 10805715087) (lf 10805715087)) (node (lf 12416622745) (lf 1135033558256894036) (lf 12416622745) (lf 12416622745)) (node (lf 9445746397716005126304) (lf 140750106050582) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3375445)) (node (node (lf 14564139161) (lf 119852807913516) (lf 14564139161) (lf 14564139161)) (node (lf 1035945575395639430) (lf 1022425977131155478) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 2072813) (lf 1153018272636338212) (lf 2072813) (lf 2072813)) (lf 117656804573189)) (node (node (lf 999887088878010510) (lf 918833285265195060) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1008921229187940496) (lf 124808529936464) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 17181868216) (lf 14899708008) (lf 17181868216) (lf 17181868216)) (lf 112159112134710))) (node (node (node (lf 1384581) (lf 1144039658738401380) (lf 1384581) (lf 1384581)) (node (lf 1450033) (lf 1144016568389894202) (lf 1450033) (lf 1450033)) (node (lf 139103053766861) (lf 999906878945787918) (lf 139103053766861) (lf 139103053766861)) (lf 3244321)) (node (node (lf 10403094675) (lf 119857371365460) (lf 10403094675) (lf 10403094675)) (node (lf 483383) (lf 9371981940512506298464) (lf 483383) (lf 483383)) (node (lf 134705543946405) (lf 1153018271965249562) (lf 134705543946405) (lf 134705543946405)) (lf 3375457)) (node (node (lf 14698111115) (lf 119852807667758) (lf 14698111115) (lf 14698111115)) (node (lf 14564270277) (lf 1022424878290599968) (lf 14564270277) (lf 14564270277)) (node (lf 17248919761) (lf 990888686185218086) (lf 17248919761) (lf 17248919761)) (lf 125354929872996)) (node (node (lf 12013838499) (lf 9371981916323250487348) (lf 12013838499) (lf 12013838499)) (node (lf 12544308436063486623812) (lf 124809335308356) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 208915598884972) (lf 140752388128836) (lf 208915598884972) (lf 208915598884972)) (lf 963872580610506757)))) (node (node (node (node (lf 286739) (lf 119855827861582) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 126450682937398) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 122609976631447) (lf 846754804666581004) (lf 122609976631447) (lf 122609976631447)) (node (lf 2105597) (lf 14899970152) (lf 2105597) (lf 2105597))) (node (node (lf 7453250302387237781643) (lf 117658348077102) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93091568007182266614972436) (lf 1026932871938080844) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9371954918371161194654) (lf 7969714097152671875092) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3506485)) (node (node (lf 10256777044238889312262) (lf 1135033560538775654) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 1613893) (lf 1022431474018287628) (lf 1613893) (lf 1613893)) (node (lf 892971) (lf 999895885037305888) (lf 892971) (lf 892971)) (lf 3285391)) (node (node (lf 14832378005) (lf 125351037091886) (lf 14832378005) (lf 14832378005)) (node (lf 12249124497688531386436) (lf 1022431475763118118) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 2056371) (lf 990900781484392496) (lf 2056371) (lf 2056371)) (lf 139647037456428))) (node (node (node (lf 565253) (lf 138546787287045) (lf 565253) (lf 565253)) (node (lf 7046766629) (lf 1026943867054456886) (lf 7046766629) (lf 7046766629)) (node (lf 12691792317210438467608) (lf 122058408296460) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3293449)) (node (node (lf 1187857) (lf 123155906297910) (lf 1187857) (lf 1187857)) (node (lf 31339772796967) (lf 1144034160575987790) (lf 31339772796967) (lf 31339772796967)) (node (lf 123710025113761) (lf 6051252714582900473878) (lf 123710025113761) (lf 123710025113761)) (lf 3227975)) (node (node (lf 3825475609) (lf 963872580610506796) (lf 3825475609) (lf 3825475609)) (node (lf 1026932878649892996) (lf 103364025933844) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1859787) (lf 140752387833888) (lf 1859787) (lf 1859787)) (lf 3473789)) (node (node (lf 122606352326811) (lf 98961684086836) (lf 122606352326811) (lf 122606352326811)) (node (lf 12322920481182758551622) (lf 103366441852984) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 16443547829) (lf 120959433932868) (lf 16443547829) (lf 16443547829)) (lf 1008905279020367879))) (node (node (node (lf 335889) (lf 1144034161180262490) (lf 335889) (lf 335889)) (node (lf 12550758539) (lf 9371864826031473524794) (lf 12550758539) (lf 12550758539)) (node (lf 122610379350171) (lf 990879888481452046) (lf 122610379350171) (lf 122610379350171)) (lf 3326229)) (node (node (lf 11879456909) (lf 981896879556739148) (lf 11879456909) (lf 11879456909)) (node (lf 11585104749883086422042) (lf 8486529212276024311894) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 843875) (lf 999913476552523798) (lf 843875) (lf 843875)) (lf 3424599)) (node (node (lf 1270046982567772170) (lf 1008926169741606956) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 5973286983) (lf 124804636934166) (lf 5973286983) (lf 5973286983)) (node (lf 16980484301) (lf 122058408493092) (lf 16980484301) (lf 16980484301)) (lf 10604306476)) (node (node (lf 6509830161) (lf 1026919677798498356) (lf 6509830161) (lf 6509830161)) (node (lf 6107619411) (lf 15235514556) (lf 6107619411) (lf 6107619411)) (node (lf 1024123) (lf 990900782826569796) (lf 1024123) (lf 1024123)) (lf 119852807667717))) (node (node (node (lf 1646737) (lf 1144052852273938437) (lf 1646737) (lf 1646737)) (node (lf 11879645328) (lf 8265123232001670463546) (lf 11879645328) (lf 11879645328)) (node (lf 15101305037) (lf 999913476015652878) (lf 15101305037) (lf 15101305037)) (lf 3506467)) (node (node (lf 12013723795) (lf 139648580960340) (lf 12013723795) (lf 12013723795)) (node (lf 1040439) (lf 9372081021903331885156) (lf 1040439) (lf 1040439)) (node (lf 9003074083391570215076) (lf 990906277566218266) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3514795)) (node (node (lf 102815008776331) (lf 139646432886830) (lf 102815008776331) (lf 102815008776331)) (node (lf 5302231115) (lf 124809335013408) (lf 5302231115) (lf 5302231115)) (node (lf 140753462198448) (lf 103365233934374) (lf 140753462198448) (lf 140753462198448)) (lf 139648581017726)) (node (node (lf 1351717) (lf 981886979388424246) (lf 1351717) (lf 1351717)) (node (lf 12544308434414017740820) (lf 1022435875957178438) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 9445872513900345131228) (lf 990910678565584966) (lf 9445872513900345131228) (lf 9445872513900345131228)) (lf 1144016568860000314)))) (node (node (node (node (lf 1335431) (lf 138547525812302) (lf 1335431) (lf 1335431)) (node (lf 92370185240710) (lf 123151745450038) (lf 92370185240710) (lf 92370185240710)) (node (lf 999917878962176150) (lf 7674512144379207122956) (lf 999917878962176150) (lf 999917878962176150)) (lf 3162371)) (node (node (lf 9887797105876965343236) (lf 126454441230382) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915996995749) (lf 9371927886321861476428) (lf 103915996995749) (lf 103915996995749)) (node (lf 1843297) (lf 1153018271562596372) (lf 1843297) (lf 1843297)) (lf 3359035)) (node (node (lf 7895918115861830975622) (lf 5234868268) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 55531042054213) (lf 124803965845516) (lf 55531042054213) (lf 55531042054213)) (node (lf 909355) (lf 1153022670414479392) (lf 909355) (lf 909355)) (lf 3424627)) (node (node (lf 12684796045) (lf 138546787287086) (lf 12684796045) (lf 12684796045)) (node (lf 121510062301381) (lf 103365904982064) (lf 121510062301381) (lf 121510062301381)) (node (lf 1126034062429536434) (lf 972874283515314224) (lf 1126034062429536434) (lf 1126034062429536434)) (lf 102263641554990))) (node (node (node (lf 1613957) (lf 1008923973335646294) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 1135032458745249846) (lf 11342766245) (lf 11342766245)) (node (lf 14564384969) (lf 140752253452300) (lf 14564384969) (lf 14564384969)) (lf 3244301)) (node (node (lf 5435957263) (lf 918836589168787514) (lf 5435957263) (lf 5435957263)) (node (lf 31339772698647) (lf 1144039658134208590) (lf 31339772698647) (lf 31339772698647)) (node (lf 141302345474257) (lf 7969714098252183502870) (lf 141302345474257) (lf 141302345474257)) (lf 3375437)) (node (node (lf 10805780631) (lf 981896874993221676) (lf 10805780631) (lf 10805780631)) (node (lf 98530627489893313900199942) (lf 1022435872601735188) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9224444023323630321834) (lf 747687705076613156) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3383707)) (node (node (lf 87421577519247) (lf 1135006070465806388) (lf 87421577519247) (lf 87421577519247)) (node (lf 12396576851988690042896) (lf 124809335210040) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7986798679) (lf 122059750867024) (lf 7986798679) (lf 7986798679)) (lf 1035926877187244037))) (node (node (node (lf 598057) (lf 1135030260460388448) (lf 598057) (lf 598057)) (node (lf 11068532859376786292772) (lf 1035930175722340410) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 120410684874907) (lf 999890386271125518) (lf 120410684874907) (lf 120410684874907)) (lf 3277079)) (node (node (lf 14027202705) (lf 1144026466142371916) (lf 14027202705) (lf 14027202705)) (node (lf 1126003273486450842) (lf 9371954915616207143002) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1892579) (lf 140752253534230) (lf 1892579) (lf 1892579)) (lf 3277145)) (node (node (lf 10404369013426299748362) (lf 1144040757645852716) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 7047028805) (lf 1022424877887946778) (lf 7047028805) (lf 7047028805)) (node (lf 8523735119) (lf 7969885242734605287460) (lf 8523735119) (lf 8523735119)) (lf 102265185689658)) (node (node (lf 15100813471) (lf 8043744285419708792884) (lf 15100813471) (lf 15100813471)) (node (lf 14698569923) (lf 15235252328) (lf 14698569923) (lf 14698569923)) (node (lf 2072827) (lf 990906280384790596) (lf 2072827) (lf 2072827)) (lf 138546787041285))) (node (node (node (lf 7379454317793767374980) (lf 112160789856300) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3557187619) (lf 9371927876426256826426) (lf 3557187619) (lf 3557187619)) (node (lf 123710025195735) (lf 122060555796494) (lf 123710025195735) (lf 123710025195735)) (lf 3309861)) (node (node (lf 46732801122323) (lf 1008926173902405722) (lf 46732801122323) (lf 46732801122323)) (node (lf 8523309103) (lf 1022398488668962828) (lf 8523309103) (lf 8523309103)) (node (lf 108203214782563297027211302) (lf 6125057710773940551712) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3506533)) (node (node (lf 10805797013) (lf 963872580610506798) (lf 10805797013) (lf 10805797013)) (node (lf 6107521035) (lf 1022408385884373028) (lf 6107521035) (lf 6107521035)) (node (lf 974965) (lf 1153030367398641702) (lf 974965) (lf 974965)) (lf 112155286667269)) (node (node (lf 88253503491431971867082756) (lf 1144016568389681206) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 65426915254343) (lf 124809335406672) (lf 65426915254343) (lf 65426915254343)) (node (lf 9335178535360133824700) (lf 140752253927494) (lf 9335178535360133824700) (lf 9335178535360133824700)) (lf 963882476215304197)))) (node (node (node (node (lf 1597579) (lf 117656804573268) (lf 1597579) (lf 1597579)) (node (lf 126455045701766) (lf 139646433132598) (lf 126455045701766) (lf 126455045701766)) (node (lf 1777753) (lf 7305631306099873546252) (lf 1777753) (lf 1777753)) (lf 3326211)) (node (node (lf 918813498284261508) (lf 963869286907691060) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 101716973625493) (lf 9298194953222417596492) (lf 101716973625493) (lf 101716973625493)) (node (lf 193520556703776) (lf 140750106034196) (lf 193520556703776) (lf 193520556703776)) (lf 3178821)) (node (node (lf 1253401) (lf 1008905279020367916) (lf 1253401) (lf 1253401)) (node (lf 97926681115941660810297348) (lf 1022431474152505358) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1941731) (lf 990899680899006496) (lf 1941731) (lf 1941731)) (lf 3252619)) (node (node (lf 846764701211852940) (lf 1135026961187029038) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 121509793800333) (lf 1022431476434206768) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852564565) (lf 140752387964976) (lf 7852564565) (lf 7852564565)) (lf 126450682675205))) (node (node (node (lf 581639) (lf 1135024762902249558) (lf 581639) (lf 581639)) (node (lf 12416524453) (lf 1144052852273938486) (lf 12416524453) (lf 12416524453)) (node (lf 1008925627905540248) (lf 5903633721598635327502) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 3211535)) (node (node (lf 3288604689) (lf 981886983952089146) (lf 3288604689) (lf 3288604689)) (node (lf 3825655861) (lf 1135026961187029076) (lf 3825655861) (lf 3825655861)) (node (lf 123709622460577) (lf 990888685111476246) (lf 123709622460577) (lf 123709622460577)) (lf 3457359)) (node (node (lf 12416393365) (lf 117653516173356) (lf 12416393365) (lf 12416393365)) (node (lf 963880284776317062) (lf 1022413882503069718) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 8389501005) (lf 7231916400593078714404) (lf 8389501005) (lf 8389501005)) (lf 3506559)) (node (node (lf 720663361889681550) (lf 8043618184630142189620) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 15101206733) (lf 107764756799556) (lf 15101206733) (lf 15101206733)) (node (lf 17248985273) (lf 140751985410136) (lf 17248985273) (lf 17248985273)) (lf 1144013269854748677))) (node (node (node (lf 1384583) (lf 1135032458745249797) (lf 1384583) (lf 1384583)) (node (lf 3288719399) (lf 981886979388637242) (lf 3288719399) (lf 3288719399)) (node (lf 9224362949183415074970) (lf 1153018271159943182) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3244315)) (node (node (lf 1812111379) (lf 126454441230414) (lf 1812111379) (lf 1812111379)) (node (lf 12685107381) (lf 9371981937213971415130) (lf 12685107381) (lf 12685107381)) (node (lf 57731139018789) (lf 7969714100451206758426) (lf 57731139018789) (lf 57731139018789)) (lf 3440987)) (node (node (lf 14698143899) (lf 1144013269854748718) (lf 14698143899) (lf 14698143899)) (node (lf 13490512069) (lf 1022408385615937568) (lf 13490512069) (lf 13490512069)) (node (lf 2089199) (lf 140752253648932) (lf 2089199) (lf 2089199)) (lf 117658348478550)) (node (node (lf 2885984291) (lf 8412724202890844700724) (lf 2885984291) (lf 2885984291)) (node (lf 46734814781461) (lf 17181925564) (lf 46734814781461) (lf 46734814781461)) (node (lf 2072701) (lf 972885278631592004) (lf 2072701) (lf 2072701)) (lf 139647037456438))) (node (node (node (lf 1812062219) (lf 126454441230380) (lf 1812062219) (lf 1812062219)) (node (lf 12148170915) (lf 9371954898024021098554) (lf 12148170915) (lf 12148170915)) (node (lf 123710025162911) (lf 140747018665998) (lf 123710025162911) (lf 123710025162911)) (lf 3375405)) (node (node (lf 83418980840614172431630340) (lf 1144034162723766362) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 401441) (lf 1022407284762116108) (lf 401441) (lf 401441)) (node (lf 127008761233574) (lf 738678306798600224) (lf 127008761233574) (lf 127008761233574)) (lf 3211625)) (node (node (lf 10403094669) (lf 1035930175722176558) (lf 10403094669) (lf 10403094669)) (node (lf 14698504387) (lf 1022425978070679588) (lf 14698504387) (lf 14698504387)) (node (lf 811091) (lf 140752253665318) (lf 811091) (lf 811091)) (lf 119855693643820)) (node (node (lf 810740302977712260) (lf 981896874993221686) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 12617969311018801217558) (lf 124809335472216) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 140754603163886) (lf 972891875701358672) (lf 140754603163886) (lf 140754603163886)) (lf 1026932874152804428))))) (node (node (node (node (node (lf 155659) (lf 9060384846) (lf 155659) (lf 155659)) (node (lf 30239321546787) (lf 119852807864374) (lf 30239321546787) (lf 30239321546787)) (node (lf 122610110881991) (lf 17181728988) (lf 122610110881991) (lf 122610110881991)) (node (lf 2105599) (lf 122060556402776) (lf 2105599) (lf 2105599))) (node (node (lf 10403045515) (lf 112160789856302) (lf 10403045515) (lf 10403045515)) (node (lf 29140480991253) (lf 9372080998813587701818) (lf 29140480991253) (lf 29140480991253)) (node (lf 140202699579551) (lf 5903651739295679725588) (lf 140202699579551) (lf 140202699579551)) (lf 3375413)) (node (node (lf 10256632912558071889926) (lf 1035953269224816740) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13624713411) (lf 124807187365900) (lf 13624713411) (lf 13624713411)) (node (lf 1621353596925313064) (lf 7674638256163890004000) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3359083)) (node (node (lf 14832607387) (lf 1008918473160097838) (lf 14832607387) (lf 14832607387)) (node (lf 42336231399437) (lf 103365233893414) (lf 42336231399437) (lf 42336231399437)) (node (lf 2007251) (lf 990899681972748336) (lf 2007251) (lf 2007251)) (lf 139646432804869))) (node (node (node (lf 106501) (lf 125351037140999) (lf 106501) (lf 106501)) (node (lf 7046766631) (lf 1035947767908483126) (lf 7046766631) (lf 7046766631)) (node (lf 53332287332425) (lf 990888684440387596) (lf 53332287332425) (lf 53332287332425)) (lf 3211529)) (node (node (lf 711647915559436422) (lf 102265185058870) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 9002857885867424759956) (lf 139646433132622) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025179345) (lf 140752253517844) (lf 123710025179345) (lf 123710025179345)) (lf 3342661)) (node (node (lf 2214797333) (lf 125351036895276) (lf 2214797333) (lf 2214797333)) (node (lf 8412634141899923931268) (lf 1022407285298987028) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 2056431) (lf 122060555943968) (lf 2056431) (lf 2056431)) (lf 3391869)) (node (node (lf 990895282853150860) (lf 1135032458745249838) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 8707854107422429315212) (lf 140752723509296) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007221) (lf 122060556140600) (lf 2007221) (lf 2007221)) (lf 98965106638900))) (node (node (node (lf 204807) (lf 1035947767908483077) (lf 204807) (lf 204807)) (node (lf 3959791659) (lf 8412634134196832010298) (lf 3959791659) (lf 3959791659)) (node (lf 12765696388194831515674) (lf 1153006176531857422) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3195157)) (node (node (lf 11879456911) (lf 1144016570537721914) (lf 11879456911) (lf 11879456911)) (node (lf 101716906541208) (lf 1144052852273938516) (lf 101716906541208) (lf 101716906541208)) (node (lf 9445746397715736690848) (lf 7969885235038023893014) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3424597)) (node (node (lf 1269787) (lf 139646433132588) (lf 1269787) (lf 1269787)) (node (lf 1646665) (lf 1022431474689376278) (lf 1646665) (lf 1646665)) (node (lf 1941709) (lf 7305739405685070168100) (lf 1941709) (lf 1941709)) (lf 119855827861509)) (node (node (lf 999886538786652302) (lf 8486421107193269551156) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1728595) (lf 118759873077336) (lf 1728595) (lf 1728595)) (node (lf 140753864687800) (lf 17181687996) (lf 140753864687800) (lf 140753864687800)) (lf 9060335670))) (node (node (node (lf 1646725) (lf 1135033558256893957) (lf 1646725) (lf 1646725)) (node (lf 26941189365801) (lf 8265105217603160948794) (lf 26941189365801) (lf 26941189365801)) (node (lf 14832853197) (lf 1153029266276384782) (lf 14832853197) (lf 14832853197)) (lf 3277089)) (node (node (lf 12013707411) (lf 123155906297940) (lf 12013707411) (lf 12013707411)) (node (lf 483375) (lf 9372081019704308629600) (lf 483375) (lf 483375)) (node (lf 1099008066820260036) (lf 140750106083354) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3408225)) (node (node (lf 14698373275) (lf 123151745204270) (lf 14698373275) (lf 14698373275)) (node (lf 14564335817) (lf 1022425977802244128) (lf 14564335817) (lf 14564335817)) (node (lf 17248919729) (lf 792724800862027814) (lf 17248919729) (lf 17248919729)) (lf 126454441230341)) (node (node (lf 11476983971) (lf 9372080995515052818484) (lf 11476983971) (lf 11476983971)) (node (lf 12544182333624451366932) (lf 124809469526084) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1711436586065756268) (lf 990906280519008326) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 981886979388424197)))) (node (node (node (node (lf 548883) (lf 123154362794062) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 138546787237942) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211661586583) (lf 1152999579327774732) (lf 118211661586583) (lf 118211661586583)) (node (lf 17249050849) (lf 17181688028) (lf 17249050849) (lf 17249050849))) (node (node (lf 1155085) (lf 119857371365422) (lf 1155085) (lf 1155085)) (node (lf 11363716796102272647188) (lf 1144026463994544204) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1144037465621479582) (lf 990879888884105236) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3522869)) (node (node (lf 118208171548823) (lf 1144052854421438588) (lf 118208171548823) (lf 118208171548823)) (node (lf 46734412128323) (lf 1022435872064864268) (lf 46734412128323) (lf 46734412128323)) (node (lf 909411) (lf 1153018272367902752) (lf 909411) (lf 909411)) (lf 3482023)) (node (node (lf 12684894349) (lf 138546787237934) (lf 12684894349) (lf 12684894349)) (node (lf 12249124496039062568972) (lf 1022435873809694758) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1859795) (lf 1153030368069730352) (lf 1859795) (lf 1859795)) (lf 98964972404782))) (node (node (node (lf 1155205) (lf 138547525812308) (lf 1155205) (lf 1155205)) (node (lf 3825606697) (lf 1135030259721961526) (lf 3825606697) (lf 3825606697)) (node (lf 12691792317210304249880) (lf 140750105968652) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 3326217)) (node (node (lf 1140973581) (lf 125354929586230) (lf 1140973581) (lf 1140973581)) (node (lf 3825655847) (lf 1026943867054456910) (lf 3825655847) (lf 3825655847)) (node (lf 141302345490593) (lf 6125039690877872898070) (lf 141302345490593) (lf 141302345490593)) (lf 3260743)) (node (node (lf 5972959257) (lf 1008908577555300396) (lf 5972959257) (lf 5972959257)) (node (lf 1630279) (lf 124807187431444) (lf 1630279) (lf 1630279)) (node (lf 1859755) (lf 6494001601647080685604) (lf 1859755) (lf 1859755)) (lf 3506557)) (node (node (lf 88521357582479) (lf 981883680853508148) (lf 88521357582479) (lf 88521357582479)) (node (lf 1712209) (lf 124807187726392) (lf 1712209) (lf 1712209)) (node (lf 8523800679) (lf 140750643232836) (lf 8523800679) (lf 8523800679)) (lf 1026919680013271092))) (node (node (node (lf 598033) (lf 1026943867054456839) (lf 598033) (lf 598033)) (node (lf 102266058326154) (lf 102260219166778) (lf 102266058326154) (lf 102266058326154)) (node (lf 121510733439179) (lf 1153009475066789902) (lf 121510733439179) (lf 121510733439179)) (lf 3162391)) (node (node (lf 14026940557) (lf 1026932875830526028) (lf 14026940557) (lf 14026940557)) (node (lf 103916399648939) (lf 9298185951520720978006) (lf 103916399648939) (lf 103916399648939)) (node (lf 811075) (lf 1153040261929697302) (lf 811075) (lf 811075)) (lf 3178841)) (node (node (lf 1270064574753816586) (lf 1144034160575987756) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 7047028807) (lf 1022407285701640218) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 140750106165284) (lf 1957999) (lf 1957999)) (lf 10604306478)) (node (node (lf 1297089471455625232) (lf 1144013269854961716) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14698602707) (lf 14899708003) (lf 14698602707) (lf 14698602707)) (node (lf 1040507) (lf 999907982081310788) (lf 1040507) (lf 1040507)) (lf 119855827861558))) (node (node (node (lf 1384601) (lf 1144052852877934716) (lf 1384601) (lf 1384601)) (node (lf 1466419) (lf 8412697184591615311930) (lf 1466419) (lf 1466419)) (node (lf 16980386013) (lf 1153035863346249742) (lf 16980386013) (lf 16980386013)) (lf 3178789)) (node (node (lf 14161207443) (lf 1026938373388664918) (lf 14161207443) (lf 14161207443)) (node (lf 1040431) (lf 9372081023002843512934) (lf 1040431) (lf 1040431)) (node (lf 1892455) (lf 122060555894810) (lf 1892455) (lf 1892455)) (lf 3375461)) (node (node (lf 120407194820747) (lf 918836583665713198) (lf 120407194820747) (lf 120407194820747)) (node (lf 6107537483) (lf 124809469231136) (lf 6107537483) (lf 6107537483)) (node (lf 130857723101360) (lf 140750106181670) (lf 130857723101360) (lf 130857723101360)) (lf 139648581034110)) (node (node (lf 24741763391523) (lf 1008908577555300406) (lf 24741763391523) (lf 24741763391523)) (node (lf 12544308436063486509076) (lf 124809335324742) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 9445872513900345131196) (lf 999917877820325958) (lf 9445872513900345131196) (lf 9445872513900345131196)) (lf 1144016568994218042)))) (node (node (node (node (lf 1597575) (lf 139646433083397) (lf 1597575) (lf 1597575)) (node (lf 1035920284480454790) (lf 125351037141046) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 972895731106496662) (lf 5903633720499123699724) (lf 972895731106496662) (lf 972895731106496662)) (lf 3195139)) (node (node (lf 9887797121270329483268) (lf 138549069316142) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 103915996995733) (lf 9371954907919625748556) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287299617) (lf 990893083023835156) (lf 53332287299617) (lf 53332287299617)) (lf 3506491)) (node (node (lf 963853893275631750) (lf 117653515911212) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 55531042086981) (lf 1022413881966198798) (lf 55531042086981) (lf 55531042086981)) (node (lf 614443) (lf 120958896832544) (lf 614443) (lf 614443)) (lf 3473779)) (node (node (lf 14832279693) (lf 139646433132590) (lf 14832279693) (lf 14832279693)) (node (lf 114912724033677) (lf 124807187660848) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566565) (lf 1153040263674527792) (lf 8389566565) (lf 8389566565)) (lf 112159112134702))) (node (node (node (lf 122887) (lf 1026938371845161046) (lf 122887) (lf 122887)) (node (lf 11879653543) (lf 1144039658134208566) (lf 11879653543) (lf 11879653543)) (node (lf 14564384921) (lf 140752387670028) (lf 14564384921) (lf 14564384921)) (lf 3260685)) (node (node (lf 2214731789) (lf 102265185222714) (lf 2214731789) (lf 2214731789)) (node (lf 3691307031) (lf 1144052852273938510) (lf 3691307031) (lf 3691307031)) (node (lf 123709890896033) (lf 990879889018322966) (lf 123709890896033) (lf 123709890896033)) (lf 3457357)) (node (node (lf 12416393367) (lf 1008918473160097836) (lf 12416393367) (lf 12416393367)) (node (lf 98531217785703672605851654) (lf 124809334915092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8389501029) (lf 1153012775078117412) (lf 8389501029) (lf 8389501029)) (lf 3408255)) (node (node (lf 122606218076311) (lf 1144013269854765108) (lf 122606218076311) (lf 122606218076311)) (node (lf 12396644407632502259728) (lf 124809469427768) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7986798647) (lf 140751448539216) (lf 7986798647) (lf 7986798647)) (lf 1035926877187244039))) (node (node (node (lf 79791760605869320014184452) (lf 1144037459110920197) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421184014633310388236) (lf 1135009369000886330) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 9224371956933029675210) (lf 1153012773601722382) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3326231)) (node (node (lf 7674638256168252850316) (lf 10603888718) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1126003273486385306) (lf 9298185953719744233562) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1859779) (lf 140752387751958) (lf 1859779) (lf 1859779)) (lf 3342681)) (node (node (lf 10671579283) (lf 1144052852273938476) (lf 10671579283) (lf 10671579283)) (node (lf 5973352521) (lf 124809334964250) (lf 5973352521) (lf 5973352521)) (node (lf 8523735087) (lf 1153030367264423972) (lf 8523735087) (lf 8523735087)) (lf 112160790339660)) (node (node (lf 15100813457) (lf 8412679166894570913844) (lf 15100813457) (lf 15100813457)) (node (lf 14698569875) (lf 17181409379) (lf 14698569875) (lf 14698569875)) (node (lf 2089211) (lf 999913479639531588) (lf 2089211) (lf 2089211)) (lf 138547391594550))) (node (node (node (lf 1138699) (lf 10603888684) (lf 1138699) (lf 1138699)) (node (lf 3557187603) (lf 8412724206189379584058) (lf 3557187603) (lf 3557187603)) (node (lf 140202833862875) (lf 140752253468686) (lf 140202833862875) (lf 140202833862875)) (lf 3162407)) (node (node (lf 46732801155093) (lf 1026940572411920474) (lf 46732801155093) (lf 46732801155093)) (node (lf 8523276335) (lf 1022399588180606988) (lf 8523276335) (lf 8523276335)) (node (lf 131407143297191) (lf 7305649331493499338784) (lf 131407143297191) (lf 131407143297191)) (lf 3539301)) (node (node (lf 10805797005) (lf 981886979388424238) (lf 10805797005) (lf 10805797005)) (node (lf 13758980291) (lf 103365099675684) (lf 13758980291) (lf 13758980291)) (node (lf 958563) (lf 999913477626265638) (lf 958563) (lf 958563)) (lf 112159112134700)) (node (node (lf 88255274414891845003001860) (lf 112155421147190) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 48934106488855) (lf 124809469624400) (lf 48934106488855) (lf 48934106488855)) (node (lf 2089087) (lf 122059079090246) (lf 2089087) (lf 2089087)) (lf 963882479503720524)))) (node (node (node (node (lf 1335443) (lf 119852807913477) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 1026938369496236086) (lf 1384489) (lf 1384489)) (node (lf 53332287348821) (lf 7674566187574735667212) (lf 53332287348821) (lf 53332287348821)) (lf 3416479)) (node (node (lf 1171471) (lf 981883685417205812) (lf 1171471) (lf 1171471)) (node (lf 134702591025317) (lf 9371981929517390020684) (lf 134702591025317) (lf 134702591025317)) (node (lf 1585320401054597152) (lf 990899680093700116) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3195205)) (node (node (lf 1677910037) (lf 102258474139692) (lf 1677910037) (lf 1677910037)) (node (lf 97926681115943860034904068) (lf 124809334865934) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2056429) (lf 7969885240535582031904) (lf 2056429) (lf 2056429)) (lf 3449251)) (node (node (lf 990879889287708812) (lf 1144034160575987758) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 8707854109071898132676) (lf 1022435874480783408) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7852564533) (lf 140749300367408) (lf 7852564533) (lf 7852564533)) (lf 138546786975749))) (node (node (node (lf 1171591) (lf 1144031961552699397) (lf 1171591) (lf 1171591)) (node (lf 12416589993) (lf 918836583800078394) (lf 12416589993) (lf 12416589993)) (node (lf 1794139) (lf 990874390923231246) (lf 1794139) (lf 1794139)) (lf 3244303)) (node (node (lf 5436088337) (lf 1008908581716361274) (lf 5436088337) (lf 5436088337)) (node (lf 31339772813353) (lf 1144034160575987796) (lf 31339772813353) (lf 31339772813353)) (node (lf 141302345441441) (lf 1153018271696814102) (lf 141302345441441) (lf 141302345441441)) (lf 3211601)) (node (node (lf 14563877013) (lf 123151745400876) (lf 14563877013) (lf 14563877013)) (node (lf 1035937878814244998) (lf 103364160151574) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 8389500973) (lf 7969786163542802956324) (lf 8389500973) (lf 8389500973)) (lf 9060057093)) (node (node (lf 8191075032088930599054) (lf 8264979113515059462196) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 14027432081) (lf 124807724630084) (lf 14027432081) (lf 14027432081)) (node (lf 16443449529) (lf 14899970236) (lf 16443449529) (lf 16443449529)) (lf 1144013270325116980))) (node (node (node (lf 1646727) (lf 1135032459349426276) (lf 1646727) (lf 1646727)) (node (lf 26941189316623) (lf 1008908577555513402) (lf 26941189316623) (lf 26941189316623)) (node (lf 9224371956382669815962) (lf 1153022669206519822) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3277083)) (node (node (lf 3422724115) (lf 138549069316174) (lf 3422724115) (lf 3422724115)) (node (lf 16980091067) (lf 9372081016405773746266) (lf 16980091067) (lf 16980091067)) (node (lf 107598678076773038304280644) (lf 7674584209669826576410) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3473755)) (node (node (lf 12550627475) (lf 102258474139694) (lf 12550627475) (lf 12550627475)) (node (lf 14027399367) (lf 1022413883174158368) (lf 14027399367) (lf 14027399367)) (node (lf 17114718439) (lf 140748495061028) (lf 17114718439) (lf 17114718439)) (lf 119857371734106)) (node (node (lf 87650737709102135901454371) (lf 9371954894725486215220) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 48933972254741) (lf 1022425980218163268) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436586065756268) (lf 122060556238916) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 918836583665713157))) (node (node (node (lf 9597722763) (lf 139648580960300) (lf 9597722763) (lf 9597722763)) (node (lf 12148170899) (lf 8486529196882861523002) (lf 12148170899) (lf 12148170899)) (node (lf 140202833862815) (lf 5903633724897170210836) (lf 140202833862815) (lf 140202833862815)) (lf 3440941)) (node (node (lf 12147925139) (lf 1026943870946803808) (lf 12147925139) (lf 12147925139)) (node (lf 3825606689) (lf 1022408384273760268) (lf 3825606689) (lf 3825606689)) (node (lf 1071983720075411622) (lf 7305658338692754096160) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3228009)) (node (node (lf 12684845205) (lf 1135009369000722478) (lf 12684845205) (lf 12684845205)) (node (lf 14698504331) (lf 1022431475628900388) (lf 14698504331) (lf 14698504331)) (node (lf 679987) (lf 999900284157624368) (lf 679987) (lf 679987)) (lf 126450682658821)) (node (node (lf 1026913085091496068) (lf 1026932871938015286) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12618104419557713788950) (lf 124809469689944) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 140754603163870) (lf 122060556337232) (lf 140754603163870) (lf 140754603163870)) (lf 1135019265344110668))))) (node (node (node (node (node (lf 286731) (lf 117653516173317) (lf 286731) (lf 286731)) (node (lf 30239724216359) (lf 123151745400886) (lf 30239724216359) (lf 30239724216359)) (node (lf 122610110881943) (lf 5903597691702104670220) (lf 122610110881943) (lf 122610110881943)) (node (lf 17249067233) (lf 140752254074968) (lf 17249067233) (lf 17249067233))) (node (node (lf 11476787339) (lf 10603839534) (lf 11476787339) (lf 11476787339)) (node (lf 31339638464533) (lf 1135019264605536332) (lf 31339638464533) (lf 31339638464533)) (node (lf 1144037465621479638) (lf 6789122476433113088020) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3424565)) (node (node (lf 10256777027746147745798) (lf 1135032461027147876) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14161584323) (lf 1022424876948422668) (lf 14161584323) (lf 14161584323)) (node (lf 909421) (lf 7969786161343779700768) (lf 909421) (lf 909421)) (lf 3457387)) (node (node (lf 10805747853) (lf 1135019264605519918) (lf 10805747853) (lf 10805747853)) (node (lf 44535388872717) (lf 1022424878693253158) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007219) (lf 1153029268558086192) (lf 2007219) (lf 2007219)) (lf 139646903238700))) (node (node (node (lf 172037) (lf 126450682986501) (lf 172037) (lf 172037)) (node (lf 3288670245) (lf 1135026961187029046) (lf 3288670245) (lf 3288670245)) (node (lf 103971162662587912732344344) (lf 1153018271025725452) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 3227913)) (node (node (lf 79174434898054) (lf 112160789856310) (lf 79174434898054) (lf 79174434898054)) (node (lf 9002839869819446395028) (lf 1008926169741606990) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123710025179297) (lf 140752387735572) (lf 123710025179297) (lf 123710025179297)) (lf 3162439)) (node (node (lf 3825410069) (lf 138546787041324) (lf 3825410069) (lf 3825410069)) (node (lf 1026930679425286276) (lf 1022408384810631188) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1958091) (lf 120957017325600) (lf 1958091) (lf 1958091)) (lf 3416479)) (node (node (lf 88521357615255) (lf 1144039658134208558) (lf 88521357615255) (lf 88521357615255)) (node (lf 8707854109071898083468) (lf 140749300523056) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16980549861) (lf 120958627938360) (lf 16980549861) (lf 16980549861)) (lf 963869282075574277))) (node (node (node (lf 204805) (lf 1035947770123173978) (lf 204805) (lf 204805)) (node (lf 3959808043) (lf 8486421110491804434490) (lf 3959808043) (lf 3959808043)) (node (lf 122610379350227) (lf 6493974567954688507918) (lf 122610379350227) (lf 122610379350227)) (lf 3227925)) (node (node (lf 14026940559) (lf 112160789872716) (lf 14026940559) (lf 14026940559)) (node (lf 1531963) (lf 9298140915524447191126) (lf 1531963) (lf 1531963)) (node (lf 9445746396616225063072) (lf 990900779739562006) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3490133)) (node (node (lf 50031738707987) (lf 981902372551442476) (lf 50031738707987) (lf 50031738707987)) (node (lf 4899528773) (lf 1022435872735952918) (lf 4899528773) (lf 4899528773)) (node (lf 16980484325) (lf 990893084097576996) (lf 16980484325) (lf 16980484325)) (lf 138547525812229)) (node (node (lf 1318945) (lf 9371864822732938641460) (lf 1318945) (lf 1318945)) (node (lf 5839167571) (lf 124809066807384) (lf 5839167571) (lf 5839167571)) (node (lf 16376332472) (lf 17181409384) (lf 16376332472) (lf 16376332472)) (lf 8926167094))) (node (node (node (lf 1253521) (lf 1135033558995271782) (lf 1253521) (lf 1253521)) (node (lf 3288719405) (lf 8486466146488078221370) (lf 3288719405) (lf 3288719405)) (node (lf 16980353243) (lf 990900779202691086) (lf 16980353243) (lf 16980353243)) (lf 3359011)) (node (node (lf 14161191059) (lf 125354929586260) (lf 14161191059) (lf 14161191059)) (node (lf 1040443) (lf 9298194966416557129828) (lf 1040443) (lf 1040443)) (node (lf 1099008066820260004) (lf 7969885237237047148570) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3473761)) (node (node (lf 102815008776339) (lf 126450682740782) (lf 102815008776339) (lf 102815008776339)) (node (lf 972891882211819716) (lf 1022431475360464928) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17248690353) (lf 1153018272770555942) (lf 17248690353) (lf 17248690353)) (lf 126454441500774)) (node (node (lf 12013854883) (lf 918836583665713206) (lf 12013854883) (lf 12013854883)) (node (lf 12544308436063486623764) (lf 124807723941956) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 208915598835820) (lf 999913479773749318) (lf 208915598835820) (lf 208915598835820)) (lf 981886982408585274)))) (node (node (node (node (lf 77978150488493595035746308) (lf 126452897726542) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 139646433083446) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 122609976533143) (lf 5903624713299868942348) (lf 122609976533143) (lf 122609976533143)) (node (lf 17249050849) (lf 17181671528) (lf 17249050849) (lf 17249050849))) (node (node (lf 42334217707533) (lf 123155906297902) (lf 42334217707533) (lf 42334217707533)) (node (lf 101716973740197) (lf 8486466156383682871372) (lf 101716973740197) (lf 101716973740197)) (node (lf 1144037465621446814) (lf 6493992585651732906004) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3178809)) (node (node (lf 118208171532435) (lf 3624255532) (lf 118208171532435) (lf 118208171532435)) (node (lf 55531042021443) (lf 124809334849548) (lf 55531042021443) (lf 55531042021443)) (node (lf 1007727) (lf 990893083829141536) (lf 1007727) (lf 1007727)) (lf 3359091)) (node (node (lf 14832377997) (lf 139646433083438) (lf 14832377997) (lf 14832377997)) (node (lf 121510062301387) (lf 124809335062566) (lf 121510062301387) (lf 121510062301387)) (node (lf 1859763) (lf 936845486496284720) (lf 1859763) (lf 1859763)) (lf 8925921326))) (node (node (node (lf 1220741) (lf 139647037456468) (lf 1220741) (lf 1220741)) (node (lf 7046832169) (lf 1144037459110920246) (lf 7046832169) (lf 7046832169)) (node (lf 15101272279) (lf 990899679556829196) (lf 15101272279) (lf 15101272279)) (lf 3178765)) (node (node (lf 2214731791) (lf 138549069316150) (lf 2214731791) (lf 2214731791)) (node (lf 3825655831) (lf 1144037459110920270) (lf 3825655831) (lf 3825655831)) (node (lf 123709890961617) (lf 6493974572352735019030) (lf 123709890961617) (lf 123709890961617)) (lf 3293511)) (node (node (lf 5973155865) (lf 1035930175722176556) (lf 5973155865) (lf 5973155865)) (node (lf 47834058006599) (lf 1022424877485293588) (lf 47834058006599) (lf 47834058006599)) (node (lf 2056395) (lf 6789149506826970382372) (lf 2056395) (lf 2056395)) (lf 3539325)) (node (node (lf 122606352326807) (lf 1026919677798301748) (lf 122606352326807) (lf 122606352326807)) (node (lf 53331750412365) (lf 1022424879901212728) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523800663) (lf 140750777450566) (lf 8523800663) (lf 8523800663)) (lf 1026919677798285319))) (node (node (node (lf 335897) (lf 1026943869403299936) (lf 335897) (lf 335897)) (node (lf 24741897609229) (lf 981886979388588090) (lf 24741897609229) (lf 24741897609229)) (node (lf 121510733439131) (lf 1153011674090078222) (lf 121510733439131) (lf 121510733439131)) (lf 3211543)) (node (node (lf 11879587985) (lf 1035940075085283404) (lf 11879587985) (lf 11879587985)) (node (lf 103916399648923) (lf 9372081014206750490710) (lf 103916399648923) (lf 103916399648923)) (node (lf 811043) (lf 122060555862038) (lf 811043) (lf 811043)) (lf 3211609)) (node (node (lf 1270064576834265106) (lf 1144037459110920236) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 5436416069) (lf 103364428587034) (lf 5436416069) (lf 5436416069)) (node (lf 8523735143) (lf 990899681167441956) (lf 8523735143) (lf 8523735143)) (lf 98966650806324)) (node (node (lf 10805829785) (lf 1026919677798547508) (lf 10805829785) (lf 10805829785)) (node (lf 14430134467) (lf 15235530940) (lf 14430134467) (lf 14430134467)) (node (lf 1007707) (lf 891820485338775620) (lf 1007707) (lf 1007707)) (lf 123154362794038))) (node (node (node (lf 1646745) (lf 10603577388) (lf 1646745) (lf 1646745)) (node (lf 3691421747) (lf 8486484160886587736122) (lf 3691421747) (lf 3691421747)) (node (lf 16980353229) (lf 999917874062229518) (lf 16980353229) (lf 16980353229)) (lf 3195173)) (node (node (lf 7748434236364146507923) (lf 1135024764445753430) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3959873583) (lf 16845865059) (lf 3959873583) (lf 3959873583)) (node (lf 65427989127207) (lf 140752253567002) (lf 65427989127207) (lf 65427989127207)) (lf 3424613)) (node (node (lf 120409073901723) (lf 102259816349742) (lf 120409073901723) (lf 120409073901723)) (node (lf 6107553867) (lf 124805308022816) (lf 6107553867) (lf 6107553867)) (node (lf 140753461969072) (lf 990900780813303846) (lf 140753461969072) (lf 140753461969072)) (lf 8925855788)) (node (node (lf 55528894308389) (lf 1026922976333217846) (lf 55528894308389) (lf 55528894308389)) (node (lf 1761367) (lf 124807858159686) (lf 1761367) (lf 1761367)) (node (lf 9445872513900345000124) (lf 122060556255302) (lf 9445872513900345000124) (lf 9445872513900345000124)) (lf 112155823800325)))) (node (node (node (node (lf 1204363) (lf 139646433083399) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 126450682986550) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 999917878962077846) (lf 7674539165976971395084) (lf 999917878962077846) (lf 999917878962077846)) (lf 3227907)) (node (node (lf 13758472331) (lf 139648580960302) (lf 13758472331) (lf 13758472331)) (node (lf 103916265447589) (lf 9298185946023162839116) (lf 103916265447589) (lf 103916265447589)) (node (lf 193520556769360) (lf 120958896734228) (lf 193520556769360) (lf 193520556769360)) (lf 3350935)) (node (node (lf 963857191877664902) (lf 139646432821292) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 97926090784102505085681668) (lf 103363623280654) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 109412288176133264657432618) (lf 122058408460320) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3506547)) (node (node (lf 14832607381) (lf 1135024762163740718) (lf 14832607381) (lf 14832607381)) (node (lf 121510062301325) (lf 1022424879364341808) (lf 121510062301325) (lf 121510062301325)) (node (lf 8389566549) (lf 120958091067440) (lf 8389566549) (lf 8389566549)) (lf 9060335662))) (node (node (node (lf 188423) (lf 1035945571099918422) (lf 188423) (lf 188423)) (node (lf 12416524455) (lf 1135033558256894006) (lf 12416524455) (lf 12416524455)) (node (lf 15101272265) (lf 999880490666328078) (lf 15101272265) (lf 15101272265)) (lf 3326221)) (node (node (lf 3288473613) (lf 102265185271866) (lf 3288473613) (lf 3288473613)) (node (lf 7986405415) (lf 1135024762163740756) (lf 7986405415) (lf 7986405415)) (node (lf 141302345474209) (lf 7305658333195195957270) (lf 141302345474209) (lf 141302345474209)) (lf 3490125)) (node (node (lf 14563877015) (lf 1135019264605519916) (lf 14563877015) (lf 14563877015)) (node (lf 98531217821732469624815622) (lf 1022405086409916438) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7315693645) (lf 6789194542823244169252) (lf 7315693645) (lf 7315693645)) (lf 3441023)) (node (node (lf 122606218076303) (lf 7527109350565335220276) (lf 122606218076303) (lf 122606218076303)) (node (lf 12396644407632368042000) (lf 124806918635576) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 7986667575) (lf 120960776110168) (lf 7986667575) (lf 7986667575)) (lf 1035926879402246196))) (node (node (node (lf 1187975) (lf 1144037459715145824) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292748) (lf 1144016568389845050) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 9224371956933029675162) (lf 846773496498749454) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3162395)) (node (node (lf 1204243) (lf 119857371365454) (lf 1204243) (lf 1204243)) (node (lf 9224218816401005428890) (lf 9371972930014716657754) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1859747) (lf 6051252716781923729434) (lf 1859747) (lf 1859747)) (lf 3359067)) (node (node (lf 10671579275) (lf 98959670804526) (lf 10671579275) (lf 10671579275)) (node (lf 7047094345) (lf 124804905369626) (lf 7047094345) (lf 7047094345)) (node (lf 7449731119) (lf 122060555976740) (lf 7449731119) (lf 7449731119)) (lf 10604306510)) (node (node (lf 1008894837821472912) (lf 8265123228703135580212) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 981902380672499858) (lf 17181728956) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056411) (lf 936856481612562500) (lf 2056411) (lf 2056411)) (lf 138547525812278))) (node (node (node (lf 1006739467) (lf 119857371365420) (lf 1006739467) (lf 1006739467)) (node (lf 3959873587) (lf 8486511182484352008250) (lf 3959873587) (lf 3959873587)) (node (lf 123710025195679) (lf 122055320993806) (lf 123710025195679) (lf 123710025195679)) (lf 3227943)) (node (node (lf 10182836929063844724740) (lf 1035947771666677850) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 466993) (lf 1022401787203895308) (lf 466993) (lf 466993)) (node (lf 130857387704518) (lf 7969732118148251156512) (lf 130857387704518) (lf 130857387704518)) (lf 3457383)) (node (node (lf 12684894363) (lf 1008908577555300398) (lf 12684894363) (lf 12684894363)) (node (lf 14698520779) (lf 124807187562532) (lf 14698520779) (lf 14698520779)) (node (lf 958547) (lf 1153035864956862502) (lf 958547) (lf 958547)) (lf 9060335660)) (node (node (lf 125906229436579) (lf 112155823800374) (lf 125906229436579) (lf 125906229436579)) (node (lf 65426780905495) (lf 124808529248336) (lf 65426780905495) (lf 65426780905495)) (node (lf 1720444884832141422) (lf 140752388145222) (lf 1720444884832141422) (lf 1720444884832141422)) (lf 1008918475777507404)))) (node (node (node (node (lf 1597587) (lf 119855827861588) (lf 1597587) (lf 1597587)) (node (lf 2751782949) (lf 1144031961552699446) (lf 2751782949) (lf 2751782949)) (node (lf 48934106603593) (lf 7969714092754625363980) (lf 48934106603593) (lf 48934106603593)) (lf 3514795)) (node (node (lf 9961448974183116652550) (lf 1008905283181477940) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 134702591025301) (lf 9372081008709192351820) (lf 134702591025301) (lf 134702591025301)) (node (lf 123710025212121) (lf 999907978860085268) (lf 123710025212121) (lf 123710025212121)) (lf 3227973)) (node (node (lf 2214797335) (lf 5234933804) (lf 2214797335) (lf 2214797335)) (node (lf 125907840311491) (lf 140752723230734) (lf 125907840311491) (lf 125907840311491)) (node (lf 1941707) (lf 990900780410650656) (lf 1941707) (lf 1941707)) (lf 3187075)) (node (node (lf 990895282853200020) (lf 1135030259721961518) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8117504253868195217548) (lf 124809335144496) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852433461) (lf 103366441893944) (lf 7852433461) (lf 7852433461)) (lf 138547391594542))) (node (node (node (lf 1237127) (lf 1144031962157006934) (lf 1237127) (lf 1237127)) (node (lf 828759099802173604) (lf 918836584202731578) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1558312547387064394) (lf 999881590177972238) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 3260687)) (node (node (lf 5436219409) (lf 1026922980225876026) (lf 5436219409) (lf 5436219409)) (node (lf 11511025036863824265240) (lf 1144037459110920276) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 141302345375905) (lf 120958896750614) (lf 141302345375905) (lf 141302345375905)) (lf 3244369)) (node (node (lf 12416458905) (lf 139646433083436) (lf 12416458905) (lf 12416458905)) (node (lf 8486466154191170060422) (lf 124807187447830) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7315497005) (lf 990888686051000356) (lf 7315497005) (lf 7315497005)) (lf 9060139013)) (node (node (lf 999887088878043286) (lf 8486340042399976734772) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15101206729) (lf 108864268427334) (lf 15101206729) (lf 15101206729)) (node (lf 17248755897) (lf 14765490280) (lf 17248755897) (lf 17248755897)) (lf 1144013269854748679))) (node (node (node (lf 1187973) (lf 1135032459483644004) (lf 1187973) (lf 1187973)) (node (lf 3288719375) (lf 1035930175722389562) (lf 3288719375) (lf 3288719375)) (node (lf 123709890977997) (lf 120958896685070) (lf 123709890977997) (lf 123709890977997)) (lf 3178785)) (node (node (lf 1812127763) (lf 139648580960334) (lf 1812127763) (lf 1812127763)) (node (lf 16980091061) (lf 8486529217773582450784) (lf 16980091061) (lf 16980091061)) (node (lf 107598678076773038304280612) (lf 7674638252865355120666) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3490139)) (node (node (lf 14698111123) (lf 112155286749230) (lf 14698111123) (lf 14698111123)) (node (lf 14564270279) (lf 103364831240224) (lf 14564270279) (lf 14564270279)) (node (lf 17248936145) (lf 846773498109362214) (lf 17248936145) (lf 17248936145)) (lf 123155906617440)) (node (node (lf 11208532131) (lf 8486529193584326639668) (lf 11208532131) (lf 11208532131)) (node (lf 64327403610133) (lf 1022431477776384068) (lf 64327403610133) (lf 64327403610133)) (node (lf 1711436586065756268) (lf 120959433244740) (lf 1711436586065756268) (lf 1711436586065756268)) (lf 918836583665713159))) (node (node (node (lf 10403029131) (lf 98966650126382) (lf 10403029131) (lf 10403029131)) (node (lf 12550824099) (lf 9371972912422530613306) (lf 12550824099) (lf 12550824099)) (node (lf 140202699612375) (lf 6789077440436839301140) (lf 140202699612375) (lf 140202699612375)) (lf 3457325)) (node (node (lf 12147957909) (lf 1035951070201561184) (lf 12147957909) (lf 12147957909)) (node (lf 1597507) (lf 1022413881831981068) (lf 1597507) (lf 1597507)) (node (lf 13282128667113555558440) (lf 7969741125347505913888) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3260777)) (node (node (lf 14832328853) (lf 1144016568389681198) (lf 14832328853) (lf 14832328853)) (node (lf 981896882577490058) (lf 1022435873675477028) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 111830139851395718072385586) (lf 1153022671488221232) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 126452897726508)) (node (node (lf 8412526037914533249156) (lf 1135019264605519926) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 122610110882003) (lf 140752723837016) (lf 122610110882003) (lf 122610110882003)) (node (lf 140204511707358) (lf 140752254009424) (lf 140204511707358) (lf 140204511707358)) (lf 1144026463994478597))))))
set_option maxRecDepth 524288 in
private def p23032 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11662eb845888af175c22b42d98bb20b6222ec5d708b911562eb845488b7175c22d45ef8ba617ba0f4c4d703d1029e01e80a689fb134c27e4113807e044a08ac03f0229046601f8118822f00fc08b40a9807a02a2052c03d0149026e016809a820300bc0804111807e0442273c4d109cd13ee26984fa89f3134c27c44f789a613da0fdc03103f5080e018820283ff00c40ff420180620802192c03306490c8e0198322865300cc194432780660c9a195c03306550b462ec82d085a7176416942d58bb20b5216bc5d905ad389e2e58e2689d3134427444eb89a213aa2f9c5d30be517c62e985f08bdb174c2f645eb8ba617aa78bc5cb1e2d327e0188c9e9e5715047774ea78bae3a9a10ac041042938760198e1c8c27184c0074f29894e10ea044c0890a653c9e02a80f70c8a1892792c33f09aa0c242c94f238b2603bc6a24f218a5a092c12485931e3f0f3c1e880229dff34646da84951b7535162968d449dc704a40158ee29a8b14ac0458e829a5f0aec77f81f11a8a13c46974f1d8b061702650c5a309a2139c2e1823b19413c6e2d185c09e3314e40f882529e2f173c2e68adc9d8f3b1c78ac043082d355e7058d5709b63772272c5a31c5a139267ccd1b09b633e2763c41708260c2419e4eab886e3b1a650c5c10b86050c1624c9f80b6004c0ff4c37994230dc1d48c9e8bcb172c2f247259d561c92789c68505120ae42e14f118b2a14d42efc5cb0bbd3bce2698ef29e1f1a2433fc70d0cfd3c366a68c9b050e3682785c36f1c3d3c265968b77050e2eb2783c2db005e00c4782c5a51c713c063c78f009e07195c0a5478f85da0bac3c74f018a4a3bd43ec82e90f4117862e585e08d7715642b546938e1a1aea2f2c5e50d253b8e1ee8ee29dff07c429c84c90b3a09bc15d84df1dfb0a24378c6f10e1a1a2277dc6ef0e3a19f277cc3311b993bde10f8b909dbf3b7c02a4ef58ab617ea779c55909f11cc624287308daf1b5c39986e3092d3bc621785c09ddf13442d184e49ddb017c031826a9dd71c3437846278e36189c02a4ec19d820152774c6ef0e3a1ca2773c13500e53b4e769842a8c9b1c7c3264ec7887201ca393c13f1d8d1c4639387110afd18a631480549da3073476886509dc73b8c07c8ee58d9e191639086449dc70d442164ee180aa024476fcecb0c493b7606c81069cbf04dc08846319cbe18c276dc90b0662237276cc3c100e53b5e2ce87138e3a1c4c2bf46d18e361b4276ac65f0c731c7c31c4ed38da23b4638d86629d9f0b9c17589f09d9b0b944d44ecb8e4218c2764c1411d8f033c039458181a201ca292c5810a4a170a762c6310e42193a314c62901f21c2c3244ec3885a39a602a8e690da53b06313871b0d7d1496292856b0ad2034c75fc23d04d519c638d86709d7b218443180729d77031c0394eb9828601ca2eece1f0b2e14242ee4e87850209fc7434e3f9c7e1b5a75bc0cf03ad1b2e38e86ca9d6b10747034eb3828608f4758c0d300e51bde38686f69d5f1b9424c4ead879610fa755c7270dc939d62658e749d5316b42a785f69d4f14ac2c6845a9c2f176470a82d71c2e09fc1408e8a8caf1c7c32b4ea58cca3a2673480549c2b1764298824904963852383c5450ad1145e38385168e63156c2fc46e98bb2164413f82811d12117236cc5d908ae164416c461d8c3a1c9235cc7330dad188671f86b88887172c39887350c42187439186d90885187e30f86e88887110c22085090aee1772751c0e902313a6e29e8e9b0bed3a862ec85fe9d3f17640b78e8089e7132c2794e9d8a76179e2cb85e69d3739b42f14e998466139a382c6210e0a145a74bc47b0989085626984d704291b7e30f86de9cf3176473c4e958a763a4e2e68e8f0bba3a4639186210dae1cc47174e8f86de154c2e685730aee17dc71e843e9d1b1c9c36c4e8b86fa3a261bd80229d0f0de41ba80229d0b17dc71ece3d0db115e62bc85f69d07135426b80229d030f34240845c9cff16bc2fb4e7d8e561ad638686b49cf7059c0b580229cf30b742f94e7789a2169c2a384e69cdb39b43984e75866213ca739c5170dba1c343834e71878e0fe22fbc5cd0bed1ace36b87330d6539be36b8e6d8e661c8a735c0e10201084e02082129cd31c2c3144e6786060cf2732c0310466077c0ff4e63808208d41094e618c8a397e390866082a30f3422b414f82a200140a740e581ce03942c94e5d84f20b4272dc3ff0b253966017813b00e5395e0ef81fc9a0316941524cf399e6340410f8cfa99e708941158cf29cab010411b80729ca70b14154c5a5055139460c3818d055119be390866e9c9f04fc0eb4e4d808208d410c46a78e3e1a9a2f2c6210e461792725c5d30a8e169c2f64e4980ce10ea384c6b70a2e187c3844e47878e10741fc4e4582d205b40114e438e661a4a720ce2b092d38fe39986e29c7b187439a4e139c26117271dc3af09353896264859d0a72389271cc279055138de20e84969c6b13442724e338ca21c6c31e4e318bae0ddc22d4e2f8b9a154c1b785f70af210fa716c3630b8138ae70d86e29c530c7c0114e278b3214f42ef4e2583e21382711c3af092d38862e686d70db2188430e87230e6a177428385f69c3f173c1e4843e9c3b0c0c1ad85a3064d386e39987309c3314f42f14e1788b6164416b4e1588b6384e1e983d5004538461b583310755) (ReplayFast.packedGroup 6 0xd1c18080f9203a0c5a814c29b0201409e358865493e70bb417282e913e5404624a8e088cdb40443364637862e1a5c31b4f6386ca01c40378f62a04b01c4036843aa0470414005820aa043407407c501f8a32149c1d1501d8d2e192a80dcd99203306446c15017869a189a2f9c5a90be50e661c883990a654056202843aa0270e4c1e150118cea08327f3c0c11fcd403e06380a6a01b036407c500b895e10ea804c5a309cd401e1c98322a00b036c07c5003810e029a800c40f06753ffe3278ffd8c8a03e27fdc00501253fe606c80f90c8619343854ff7856607641074fcd81ee3f340834ff581be053408386510cb53fce32b862e9fe301f406080a49fdf08e40ff4fed847607f27f5c26f05760a227f4c0cf1c9d3f9e03e809a9fcb0f342094fe387960f1c55d44dd9dd213727f0c0df02093f7e03d80a09923009c015802919213f6611e8fd89fbb032c75f45058c4a1b842824fdb864e0e727ecc0c504d53f5e11e8fd580d609aa7e9c3c707cd3f4609981168153030c0544fcf81ee3f36322864e9f9709bc7d04fc984563a227e3c5971e9d3eb629b8fac9f8b18d43244fc386da0e327e0ce890da610a27dfc5a10b813ef629d85e29f7703a40894fb9883617027dbc1f10b3a137a7dac6df1f671cb47ccc5970bc117ee7cc85fb0bd93ec60f882889f5f0f242204fad862a13827d5c2db1cb93ea616d8f9e9f4f3c8416b4fa58b5638d27d1c13102213e8626585b50e253e7e13c82d28e3b155c38e4f9d8b3217827cdc6670e451a3609b81168aff1a342bf4219846e08622fdc5190bf53e662c385fb0a520b427cbc50d0bed3e5613c82a49f2704cc0884f918c8a188a7c7c5971e6a39bc38c4f8d82ca385a7c5c1651f0d3e261e383e29c5738ac24c4f8786ee119422d4f8584f2164a7c1c597083a17847c0c72509313b0676083b28bbb0f242ee4e9b86ee3a6a7bfc32d08213dd62cb85af083a3dd424c4f7d8b263dee18383229c43388421f85090a223de62ef8e6d0bed3dae2cf87128bbb165c2ee8e21087e1cd47b54f778d321afa7bac6e50dc6187470d8f738bbe141c2fb4f719c3610fc7b5c5110bed1b2618a859b078e0f8c36186c907f20cb427b4e6b89ee13ec28c8e6b1ed6084a7b7c1e303f53db6363872c9ed7077c2734f6986060cea79fcf35075e3cbe797872c88d311a479f41d583aa131a7b3c46d0bd53d96746843e9ec717042d282c49ec30c5c34b80549ebf151c2d385ea864315241908e349ebb1c4439a466b8dbe19aa7a0c5471e813d6e18a8f509eb304d40884f578b423c4a757c5dd1d5d3d5616d82d69ea708f41624d2387f21b2c36d4cdb844a189a66cccd907ea336a38bc1f10e2d33fe67f84f11a451c8629b87209ea3384438c4f4f8a7a177a7a6c46b098d3d2e18a8de08bbb3a3430e85dc9e930c5420e83c70b360f8a7a3c6150c753d160848f438c9a186a7a0c5a71c693cfe2a585ea9e7b02140524f3b8a3e17aa6f3c3af1bcd38fe71f84989e731b1c3794f3788ce17aa79ac53b0bbd118e2a584630bd51c361d7870c9e67031c0544f318d261b72797c61f092d3c4e2a5846f0bd53b761e58ead86da10fa74dc45f08a9387e11c82029c3316842e14e1386de10fa708c3e30d8a1b6a399c01f02211cc6074811087a3105c20883d102211c9e23983cd08a91c8618a84dc8e3f0314054471d8486145a38dc6130c351c661b68e1e8e2f167478947158b963a6a2eec5cb0bb91c3e2eb8e1289cb1344272470d8aa23842385c0371db917562ea87308e0708f439346ff8b9e3ab237ec5cb1c311bbe09a82c489bb132426e40f7804e03da0fac02903e907ce01481f2863300ac18c431780560c5a18dc02b063502460128090812700940494095804a0252084c0370211041e01b8106821700dc0854105806e041207dc02701f5027e01a809e814300d4050420d80720832107c039041d082e01c820a863b00ac18e42118072084207cc02701f10cd601d8334866f00ec19b433380760cca333c7330ccd18ae399862a8d931ccc36446198e161862350c70b0d4119e638586788c6b1c2c31a46eb8e161bfa31fc70b0c7d1b0638586c08d5b1c2c35646178e36185a355c71b0df91a7e38d869e8cef1c6c33b46518e361942323c71b0c8d1a6638d86aa8d1b1a6434646818d321a02363c6eb0d8d1ade37586b68a2f1c3428b462d8e3a18b2343c71d0d0d1b1638e86c48d4b1c7437746978d2e1a92380c6970e051b5634b86d48d631a5c35846e18dc21c02339c6e10ce5185639086148d3b1c8434e46598e421962309c71f0c2519d638f86748aff1c642bf466b8e2e15fa334c7150afd199e387857e83bb19ac0ee462d8cd20772315c66703b9015631680548c4b18ac02a46238c4a015230dc62300a9003e30d800e8c33186400746178c2e003a30ac615001d0b2e2e882ca8bc7172c2f1443f8b9e10fa220c5cf088111162e7844489bf132426f44e18992138272fc03f1cbd3bd62ea8ef49d3308cc1094e6b89a23a62017c02f1cd5399e0218e669d4700fc7514f2d8aa639fa740c5d71d0105462eb81509cbb176472e4e578466395a10bc041042d086e020821a867f010c19f434380860d0a19ec04306790cee021833a8683010c1a045fd8baa17f22fdc5d50bf517e62ea85f88bff17542ff4219808208620fec03103f9)) (q (ReplayFast.packedGroup 6 0x133c315512d85be44b286ec4a521b9319625d8c64a05304ec814504f8a82413a800c35d2001455e11c81fc8e17047438544698c1a11a2801c0c5200513e601a84f8904b0d6c4124bfd81822ff28aac3632121149628e85249d33077c74c4e6786b6399a72bc0311cad44e613e91389dcb04a477241cf83a2073c039515386ee119422c51519e56453e2ac84f7a1e613da75cc23d1d71453611c81fa8f5f048c18083f506361ebc214511986464464193514b86ba0d028a4c07100de084c00e8114a28f00dc09186269f4b07ec7d281fc9fab01c47ea4089818a029c8018088a28b0d7427b5143818e45060db8f3ca27f04bc313511f819a447a89ec38121e544ee1ca90f2a27309ec0115137804207f289ac303200d44ce06383c2a26314ec1b6838a8b0304cc2c0512f8c0a17f27c2c5d91f0944b623785f282bb05840ae8e82a2570dac1c544698b4211a283cc35d067937e622c845b079a123a6f6c59120ce41e2637cc6f1bf20ea46f651298ab213da893c45b03561152892c5590ad93ffe06c8ffea01b04748065123881e044a890cecb21d5447e1ca809aa23b423c280511b80ee02b404951198a92139a88bc017014d44560ec820aa2270d7c039511180f64362887c079004a02f408f80370c36193432b8105221b0b8c0a5510b8b7a0392318c631012544260dc8ff0a20f06c47f851059d121b4c21551038d620152880c01f21ff0d841ca8322a1fb3a2433281cca1ef007c87b50fb8b7240ba794c35f0282101479450f98c66024c1c083229dbf01e405c8edf21d943de204833a9ffb409c19b46cf88523ff43675089a112073287ac35d067543ce181835b064543c61ca83c2a1df0d8c21d50ed81720e1c04950eb80f2024a768c11f1da2041a853c43d09113ffe08e8fff214d43a611b82c4a1cf06ac0eb50e580ee02b405050e38a8215aa870c6051de9437e1af833a8ed71db43b58072a02f00ec80b429d8b4a09e472d428f853a0a3c2c94fbb836a3eea632c36518c90a7e0808291053e164a041c1252009020604080830a653eee2038fbaa1bb0d9409b84070875436e130809ea10708cc84150d98752028286bc06900e2026c00d83228c53009c31450d5860213c419a4fbb826e3eea869c307065143460da8fbaa19f0fd40834391819a0e44041809aa19b036c14380f6a19704dc203811283ff00840ff50c98052048c01b83591f91431e08f80df1da20412772c0f91dca109a076c40b01da044a862c01b014d39260358e48a18708ec2734ff9823a3fe2860c545074939860e68e6101f13da61ad8f68a17f00ac1a88e88a00f0d8480350bd80f6027a85dc0851d05418e1e49062a17342dc46282e3116142de17382eb114927b617589eca16b00fc0748e8302ae0442859c0af163542c6591812916d142a608e90a781b2041277bd0a717ce0d3c5fb4b83a1523bdc5c14b33825a049459950af816a42b603c80909fdf134426b8feea1572f0c24a8bc6a15308ac1128b72a14f0d5c1a98bde961702d405e8b0aa14b0a6c5dc4bfd80fa029a5b6cb6d17ea12545fe50a381b63b8a850c0b500f20244318c63103992ee626884d71771427e7218684a13b136c5b1509b823e041a84cc03b006e2d0a84bc58d09a6135419e8414a12b2dac5f9849517f5424e1e58440a123134426a8326a11f1b843124bff97fe2fe424a8b70a11b2dac5d982fd173d05b606683c282d305b40b48e82977308ec0ff4ba596e22ee417e8ba4a11708d410b41638c0617f20afc16302be008a27cc03709f23102734ce69084d387609b84090229319606883c296431694017482586060c9a27cc03b18d213e42078c788f5f1a8436944f9964200e462a8c7b0f5e31c4412806f00e2045400e80e109f2085a412c7af18e231ec412908702292096590803b18d2007c070833f09f330e401d8c690072315427a85a51c3a168c27c8c65189e0f7426d88248f5f00ec634803918aa31ec5908137022a03842d28e1d0b7a168c61c8c6518ba3994627828709b61eba590c03b18d22c8458f85c1026e1024818440d881a164a844c6610c8a03da843c1350b91421611b8216805f04c4017508383be07ea6afc2611abd13e673284f8a10309fc12482d09a9730ac6a582511b0141fe2dd8592a0fb030c79e507ba0ee0b5a22fc37708be116283cc16f20ee0b62374c5910dd141de298824904961c3a83ac37708a9080e11d8202a0e700740ff50719de61aec827823520a541be31f865ca0db16bc1e58e20a0d707c42bf4571879641922b7c5710a3215ba834c545077615a2833c591088e114470a82d8a0cb177c7378e12a0c71b5c709506184de16dc333505f803a084a82ec135022d1ba622e837d0dd110461e68410a0b7114470b505986d60eaa82bce9f02de14c416c505588e6054274dc23904d51a0e2398e9a84d308bc05b809104d23b2c341505381a609aa828c38b075a15a2827c5590ad1413628b86688aff3fac137857ea0973bac36e46b78d6e1bca716ce2d0655412623a85f8a08f0cc479687390d260eaa822ce130dbe1cb42f1504383be084a820c141207f03440eb503d84fa03f4152503b89e2383a81cc13d087540de0b29035879a3e1a819c261041540c608a902f81da03ac2c946418d621902816c1ad01490e9e1ee80d901f50e7e1d3851f073d40ae13d82c4a03b) (q (ReplayFast.packedGroup 6 0x29bc7858a5286d30da4523437186e20dcc30c436982c6299c52f841d078e1b8c361892f0a9625ec1f1830b08de17bc5378497075a0e741b486ff14a61b7c39d8f2d150616848f545ef925e11bc2a583770bde0e724bdc92f0b3e44b44df492f92f62a048978e2f0a7a24ba717c16314ce120c5298a6f079648ac832436b88fa44ba0b1c16314fa0dac53b81f7885e184478d416382c60dac53b8a810a6a11e45418a531d2607da1b5c36b1502058e0b1897b92f62a0a0b1c48502c50dae529836b148e488c54192290e461ae470d8e2f14de0eae1e6848120e90dae9128a531d2a29bc24083cd075e0dac29d922714be179c2cb872b1e7e1a4c20d8f7f075525ee176897aa457165c52f41f783ee29ba914c6fd125d489e4bd8555244b2a0c911c485225d07960f28212a047194433b9022a44301dc04f4111a05e044290fc5a10bd548766ca8c9307ba361a90dc28105b103ee09480db01f519ae2e78edd079619aa30cc6190cba052a902ce2703e2481439452198796384a8ecd1d90e45137e26f8ee91e21485e3738496a42b0364314521386da145a336c21f0cd947662e791d8a32b11848ca4fad8b363eb2279c5ad09e546ce23991b28e43166c3904fb78a723eda77ec5391f6e07c477e5211824a18a2042c085018a070a903c537240d115e236815b08ee115a907c365078548361d683a288eb11d483a520b88da3d7a904c3c9078e2b22275c54709d5481e18a90d2a4071cac895c6b521a51c261b58708a1a70ebc89544798c1211e27e6c11d1f9917f60ad81bc88f311e42fe4fcd81b23f322f8c46d0be1416623390d29f230eb42b64f3b875e41622f7c3ad092d16a62d485ee9c5338a439d4e3586b2189a07dcf9101f519b60ec866d03e938a630f8e228b570e1c318445788ae11642c28f3a89cf147c293856a863f0eec2b741f788c2434a087c5490b5638d418f84e703ee38a478f913901fa055408780ee826304c408a517b8b5645ea008c011240548163438288a40701640805201847a39627cdc4c91f363c420b8c28102e20b4a8ffc03f007a06ea79acf351cda3cb28fec135022947ee12387048bf70b742fd505782de12043749056a3f33bec78c51f783e23edc378828ca13f09c412281f10596427c14645f385be17ca389c7130db610fa8fac5a905be17b2382c55706d61c128d3c36f234d41d62329074a3e71ca436283e6a323132c8c844f38a9e13ca8f8c0c30149434e0ad91e8860b0c14869845ca3df0cac1b0856ca3db05bc8f451eb8a86180c2f551e9890205428bdc4eb22f5115622a818508b9479e298845a822704c408944f78ab213da742ce850e3113de27b8e34a0a314dc18a836d0ab6150c38c86dd0d6a41428f2cca51c0e0f746f0496585d60bb44b249eda3ba27b453d51e385da223a042c1c3037e021405351e19b7636b41ee8c9aa3bf34a46d482fd1b31477617382e51341476e11a826aa3b3132c1b79190a3af05947d451d5813209aa750c4851d41474e172888ea3a3120c8e7c15b22a547361b0832aa3970c5453a4e3f9c7e3c2a8d0c0d9023a46827a1cf43020d47260a081d6a38f0d8c19547098e1244aa36bc3af0dae1c62275c033006213aa8bdd17b09cd3d6e1e48f5aa38b1ca436283e2a31f14f47a782670486463c39551c3899615441b78516a383010c78f840d01dd46fe0ac8fa89d4b073401c8ea4a37b02ec11790fca37714ac2c951b98b4a09e47908f5484fb09ec13e51b7a272164a8dac3c7231146ce2178fe4a363136c18c51af929a3c2c49f51ad887210bc08a499d94520ba44ce51ab8b0a171a7aac2791ea946a618a912aa3330c548cc51a78aae145a27ec041008613f28d2c20b0cf319e4329505588c2059482a51a381423b5676a81cc8c6301e405a8630a3433f3c082519f81b603da844c0db024a42228cec02700560faa8c4c4cb23111a2e363868aa3373ce4270519987d63f0c078808d0335465e1ee8d20a32b056c23b8456a3270f342c9441188e610428c8c5510e090e7e193839ea25b152c896518f8cfe095a8c6c30b075a0e7222fc47702b6117a8c5cfe7033946262d9871281c7038c080518786c60c8a8c2c06d00ce09aa8c1c36b07194606065809aa0ef41dc37482d69c5316ac714517f87920db422245198a32149c1ce4305860a0ca28bec363064d38a62a48e351c52139a8bdc1f7004545e61828322a23b0d5c88e5177827a040236cc6d90a6211628bac89705d222c2388c5cf07921c428b9d0770dd20b628b8ca3b05d226a2714c1f71c513d9673f83cb1eca1cd24f4c9e905ce45be1718a1a93d3298c17589e8a0f705bc83d411381c2044a26fc5350b2a137a745c37708b109f62c8827d1d1611728b6c47708c245ae8b3815f22d3115c22c83d506fa008a8b3c3d306f611528b2c26704863c62341c3cd0d05458e0ad845c8e5f1a0439751618b92457e25d856e9db30efc76c4fa78bb23e9a367c1290d9d0a7e09d829e9cc304947304f218bb23c82792c0431e491ebe1a587ae9f13165c7c4429d8bb20a72768c0df1da1443e06f910ea2bb047c0e650478aa6411a82dc44720b53d461e48f509eb7166c7ad4581807e1602866c127219944460599110a1b302cc86c50d586a64352867c123219d456e08f90a0a2b3049407c43a782460e9a0eec4cf03b918b6267862c8c57) (ReplayFast.packedGroup 6 0x4945a980270176189c31e8be5163242f412e9279a4d22e1a5f2c02d01e216342c784d709aa00f403e802301de44245f2526ba4d62e5c93c82fb16c549e69358b971e4a3fbc76592791fda42b45a9928782f22f8a7f6c4d109ae09447f6526ba4d63f6458c8fdd160e01dc7929269170e3fbc01c8ef717be3b2c0138125248a2de488d821f0c4e198c31e80a1075e0732941d23d16c549d606d9274a4a714ac28d8199073a3f9a924c18517c53fbe5ef80b3017202f458c8b0724922d8a792d2690c9e03c40138b870072494c5a0811d1fde4a0c3118f2517be02e49438b069e4b494c5a080d91e4a193c1b2835d25122f82943c58f09a2135c05f80bd172e2d8c11e9157031a04fc7294f25a4a62d0432780d90b1e16242698583250e2f8484b8f252513433c5ee5287a4a62d0432781430e160fbc5f29285894a10ea941cb4109a613541a28be7069a2f7419f927b87de1c2a910c0ad2441494e9298b9705f649ae5b18bbd03222f8a92dc1ad03ad494e5f4823d026a2e1c01c802724d62f9c16285bf044a2f84094862324f6163c26884d70b0602f405c8b63160e455c7284fed9fda2de27f7c21f04421a3e5bc9245172d0ab601c82250c45083e0d7811682170ab49228be716f2076411182b909a613542c1925b00e2171c7f782bf0d1e193433a820f09e22f7419f925307de042c5a0528180fa02ac052526b97ce0d14935834d24fb494c5ee4f2781b23c9a7f7c2831fde49f45bc527f8c923bdc744527d977a0a1c0c48b2ea4f7159c5ef5279960e49de0c68bbca49314ac28d92491fcd49d609280f682af055c741495d85d62572939c0af01762c52938c2f9175939ee93882e91cf6225a938c96b0fb21f6c296858f13e60b640b388b0a45f48bc7884b4396722d2c2788b4280df01bc03882c496b72d945ad84f116dd49be26b84d103f949b614b8bb8a4d70d4c1ac8be0a09304ec824526989a6135c842526789a6135419e5265867a2f725bdcbdd09b62dea931c4db16fe0f74592509d89a2135c7f6416ba13a2dba0b3c16702d63a0a925d24b17390b5e296858f05ad39ee296858f09ae13543d0896b0f460b8c4bf8e7b05b14986291851b0ad9497e5828bbd070e2f0a92ec5230a3615a25accaf916ba09445ac525b819e09aa92cc5230a3615aa92bcb9f1702094458752558b06171a929c4d309aa102419f4b7396e6136c5c3525189a6135c845524f82ba0b62926c36121211cbe7a7872f22c90b5e0ae82d6a13b42745ac50aba1562d8204bc52b0a36025a923c4d709aa491a865c1b92195492e59483dd172d49260c7839ca48f057c753524589a2135c8ab524384e2167412281f11e323c3c14452419702136c5f150bb81d242ea7dfc42f1f7d48fe29085290ad548f60678ebe9d770d9475d523b9b320bec694504985320b12303c607209131ce6fe8c73075237ba91cc4af1c1948de1e692348fc317743f0516980ba016421d455d8aba13f2722d1671c8a45a287bc35f21ee387291ac03f008610627a3cf470141469e0ad8e8099ab0fd466a51a380ee468a7d1c0e11f45444e02191128e13091438450d1826a434264bcdab192e0f746db50458b9e41142bd91a6a4671ae42bd8e12a4630d7419f51b78b4a175c295837d236d46ee2eb91bb08b945ee1e983d50a3e45ea2d4c2df0b513dae1e48f6a812f025c1d245e58bca0b2a917c72b1dd63eda916c54323e948ae13f824905b139d62a88e74a3271a1c7f5407f80fe008a81ec5d723253d560ac8f549c73169481e80fd1fda38e28bdc37d22f51c262648708a453182477a47078ab61c1a1b4c535075e0da28fdc5d123f509360f0824c89bb14d426e8f10a44b48941ce52278a6a38b21c7c38f0ad148960cc83a0a41715a42b580d3078547ae6c384db1a8510c623d85850862043420951e7818a476a8ccc1a920f945fe1768894a25b0c5474e8f6d1f11438e0b78e309ee3096405b82529c7b1ae47b84a6f9e1638f4537508f85da223283ac4611fa705948f38f549f9f10747e94a5f8a2a297a123c247234d29de3048a768e130c5429b87089e9b0eec7a64f7f80de075a759c3c71d653d9e0ad8f869e6f0f2418a83ea9e07036408e8fce9d6710741f14709875e1c2271bc36d079214dc18a85cd0992230438c8f5b0dba1b6c77586b50a2e1b14390838d0716153c1f5822b06ae02e40948a469c5f16bc2ee4e2d879241926f1c3c923311c9639285e0950745fc7378e9c950314a47d544f3807600e42794a7d9e06190a53bc55b209129be2a985f694cf0dbc5404a538b46294a52fc24f0719294e2ad8468948f423c281492f8b423d9a460c71920963eb20b1c1631181126e1af833e88d315048718f1b09ca15a422bceb30b850da62ca85df0e4a126a0b1ca5f125e0da453b816308d2291a0b1c36914ee24bc1c0860d08ae29bc1b6816314a629f418a892f06d229dc30685a11c5a378a529c92f06d229dc306920a82c70da453b816314ce11f45418a531503154c7b2445786d229dc22b892e937f120c897436986d2294a2f7c5430c16168479b436986d2058c53385ef14de3b7435c86e3137d17be1b4816314ce17bc2418a831e5a1cec30f89bf94be25ee1d78e368bdf0da41d7816314ce297c20e84970dc6386c796912f1505118e724920e86d30da435c892f148e297c2d0860b08c6)))) (q (q (ReplayFast.packedGroup 6 0x1e3c030805f00c6019430387a11d7a1cbc3c3460780663cac89787750c0e208c7c7884309061d82303c7751dda181c3b787988c0f181478085450ab6017c03287950ef23e3c3bd856f0c0e0f0a3cac59922ca07c4584867d0d0e3fac3e347758c0a3c042a2859900663cac3ba87950ff645940f8867d0d0e3fac3c787d90f861814580472f8b321cba430c59d1f610cf6870878f067a21843c38b31165207c458a87bc96631e3c3d082dd05ca1faa594c78f0f421e1c1338eed006234e2497d2070d663c2a306c60d0a8624ba047c08f18c52c7e76981cc96370b742f6c5430b4217b21c7c38f24152c562a185a50bdb182c2f64b118b5e3de2586c5971c591dbe584876e8eeb15143ba4b0b84de26c2584c31515f52c062a28f0095ff182c91644eb8a8613aa57dce271dd2389257bc59b1c6d2bd601b8bdc89d3150427443eb850a0faa579c31503e2353a578c3dd1bb92b2e1b68f64951f00dc7a249b189923b5a366cd1b232e32322ffccf91a4d13d61988e7089d7182c90f4427a3f23eda1bcc3151c490cf62d384ea827318347df40878272029c27a8379010e14ca09cc0c706ba431419e408f9baa0ea46e64049809201f4047813903322d8209cc07d16d5023e5cb804980fa012403f830b0bfe02dc21381390966042c3668b9916ba2cec5ce83f5173e062c594924b01b24074047894090b30f747ff46cd8272109c2b38f1c8967163442c841486872e441598bb68273109c1a185ff016e02b405c807d015601fc2c7858316ce2d1458d8b9b17e249445c586cd17620acc25981391662491415383dd16fa0a1c4d546cd827e12ca213c4270bfe02e40568b1b00fa2d9c0a08343015612ce0eb81b117e9109e1a185ff016e02b40558365084e12cc58a902d028216340eb81b10d9912ce2ff80ad015612cc2c189a38ace170a366c419087512ce1b28567163e146c01e8f011d71109e2ff80b700fa2d742b38b70868717fc03e8343084e12ec2578b6a884f02e403e8b67097a2fe21a1c5ff017201f42c68343082a104c8168b8716cd0d0e2ff807d0686268c25986cd084e2cdc25a8b488d9b2da425a8bfa896701fc185852b0a360e9425a84b316e1109e24980b700fa0124026807f09a2134c4d88b5d16ca494418083f516b60cdc5478acb0d4e0c543668426936312fc25a8c04934717fc05c807d16ce2fcc2518bf490b30d7484b434389a613541a145ff961e01f457c8191160901f6026807f016a02bc57f807d16162bc49288b1315fa40b4584830109e217fc57a8b7915ee037c42c89a3066e409c84d49a3a05a2c241f783f516222c3425283652071216603e80b50bfe2bd40268b0b015e2bc457f925115fa2c4c8168b0909e2216403f8301007a02ac2c784d30b062bcc4d183f5161a0d9475c924516020a9c57d8287056626c25bcd1431621268e7fe870a8bff02d403e8aff16162c4c0578af124a22bf48168b0909e2216401e90bb0bfd216603f84d109a600c442c84db15f517fe03e80b515fe02bc578925115fa2c2c589902d161213c403f924515f6136c291852d0b1e134426982d902c624140dc85ff16f2268a03ec07d017a2f7c03f830b24a62f0a03ec0af00fa2bfc2b38b1e96f7013402586e10a012dce03f830b16f613c45b9407d80fa02ac053502d89a6135483c4fef86020cca7ebd1a502092bfe05d80bd24e62bfc5cd8b9f072e3f9a7e2cfc521d53c961a48e8897c70d34744407f80fe45545f14ed5a242188a734d26917112fa606d862897cf16748fb4be380fe49345f14aff817602d457f4b47825a047c5a34be587ea39a25f1c5230a3615b403f92551fae42425c4c03b00722e225dccbb917d92f8676a90bc97bf02f4859423f843608fa0abc4a7239105560aa815697bb047490a4bbd869644fa5dccbfb07ea2d225d7c3c707d52e5e0c7818d17952e1e2568bf896f30bcc73d44dd8b2a13725b1c03f01d200b25a9c1070caa2d0636a842a965f02d47684b198b1a1a3e01f804308290a961b2843a842b0384865407f80fe2f8a085c4d309aa48c203fc07f165e065c5de407f80fe2c645d7822d04521a3a03fc10b16322ebc093807f1682036415280f71fde0852152cb19175e134426b828317d1085601b8b19175e049c013927e80ff2c645d782150c920a945bc90cd17ca2d4a016c4d709aa00b403f42a596322ebc09382150c9203c42c78583215a0a0c15280f701b649245a94b0780fa40b210ac10b1fde042c5ef8b0716322ebc09380271d1200e45c38b6300e208525b1c02702162f7c5838b19175e049c744803b24ce2f72583c34506aa0d2493e8be082172c64078858f0b06042c1539245172e0bdc5d7410b96322ebc0858bb916c5042e58c8baf024e134c26b8b070216422c5c34b07a15a2de45f38b5301b62c645d781271e4a03dc3248635172e49dc58382511fd942b626884d704013fb603c80b701213c9658c8baf09a2135c5f4c28704022de25f3cbe7250e2d8a5f3cb19175e2ee617e8bb896332c645f2d24917792c667928ecb16a62c645838be7172e2f949414be7816e3fb48564be596a62c64583926b1e4a3b2c8578fed17732e5c2b38be896332d4c06d8be51e4a191493b8b63024a03dc1418bb916f2499458c822b17cd499626984d5068a2f9c1a6926497cb00e493c4b1996323f745cb4b1996c6) (q (ReplayFast.packedGroup 6 0x40219cc235067a393419c91488f030a8c13d82128efb030c8a0471382462d4a288c0b921d51436288850d0e2518de87683870c6d1dce06f814c8e9313442d185928e8f3ee47ad40078442408c31e809f000a001c7eb4745827a43ba3a1c4070e8306bc089473d8b46170a341c35d2265115e1b284568afb0b7423844758a86182c83844119c6643921f4c08101350c8611a8ef285170be417d92428413173c909406184120a2c120832100521844030846b0776151418f906907d2149c80f839d0132399c8ed8d5d1aaa13c469a406180c21fe429a85951d0e1bcc363877d0fdd0fa6308846b07760c7c834901f04724752190c0610b46104423a83e9064218447a6831f0e0617221f4c74107d21cf223ac42f0c220eec19f84750e0e1d043a48e2f0e8511d621b843908d618441dd831f20d208e480f809900e510463f783e90ee50b5e11d82c483ab0f040ea428b851620743088461004a009c6198ca503263702145c2090afa165c015802705ae3e6439486c507ca46745d7841b078a1a0c173828b05c61f2a145c46108ea0a2c73384110fe61d1c40342d78b2e00ac01382d7175e1b143c042d78b2e3e6439486c5233a0f143cd87450f520b6c16b479ba0aa41d43d3457d8b2e1e0401480270af91a0e3f287e308c210bc208868321e60a2a3c0c7291f311d1e29d8eab1cfa177a23ac68308ea20f21f4c5970efa3db47e3428b805630bc6d540618a7601843cd42098c1a1d1c10486110f020a2c42d8a5310890a2e41580290056166c29c84e11e720fa2104c2411022219441c87d30c2220ac104868905161ee43cec5a50b8108262d986f71cea08243ce428b8052009c15d826f0b3e0a2a432c479108b21ac17587d2904f03948bb47b3857217223cdc02500563f0a1f4c02b004e106c21783e9078e20e2345c27116c90906345884504822194233824109d62192345c79b02c63ac43d982710052009c41383c90b3e4674345828c985f00940158027185e064c64e4eb184822bfc43246b78d6e38923cdc241163621923bec3c923391d961468f0f04b10906413879b0f661df429e802500523f1c395867f04b2090412281631eaa1d923cdc77d0a7a00940148e270e5619fc12c82430f3515f63628687233a15f41464eab804a00ac8c140618d6a0182743c029005616542704e8381be052a0aac25f166100c601881549cf300c475d41678062059a0aec03102b9395601892469ca300c48db41cf8062073a722c031222538e601891729c6f00c47224e2d80623e32529c03114a511a60188468821f00c40874e17806241da70ac03120ad37b601891c09bab00c48dc4dd3806245aa13ec03104f9373e018916c9b9b00c483d4d4f80623b622c0c0310b01351601891389a7300c475c4d13806237b20afc03102bd33e601890b482d300c40b44ccb8062419a374c0310dd13326018905a98c700c47d34bf980623c7a5fac0311e412f9e0188f2297cb00c46a24be180623aaa5efc0311d911c0e018870297bb00c47434bbd806238525dbc0311c2d2ec60188e828e1f00c43874b9f80623952011c031004501ce0188072973b048c5f242d780620b5c58a4b9b83be455c2a08fa4973300c41b28eb08f8f00ec3e34b978b9e3daa5c8c03b17792e1e931807e96fb14dc8d44a5f8b36489a285c50b14bd2de600e8e38848f173c1234b718b32481242ec59510b92d9629c8be68f3300ec3cc477ba2aa1dea5aec59b1e6d1f5608e87d496b70d1c7f7406586be01925a2c21f22292cee23f8fe4966302bc85e4b298b4a3e5258ac5a51f090a8e2d282a29603180c828485d8b963e6a421c5a51ca1208e2ce909e89ef150427b47fb8c2245823eac0d901ed1f1e05e8f248edb0e1c3bc47539a320be46d045f3806214b492745a78b4239e2192c76d0b4e1d7c00a805d0eae1d8c2f98755064a0ebc3ac83151ba517ce2d387d506ee005402e85451fb5169e2f985a700861d3c3a8c59922521d9c75487350c3a3d3c3a545f38be61d4c17887508be71d5c3ea87c7091e0f347e945a78b4e17cc3b447eb85da1d322d3c5a70ed11056021803f079a10522d3c5a70026005402d805d1e8207ec88c45f38a8e17ca3eac48d0fa91f6666483a919951f563ab87c7808600f463947218e32412c39047c39dba3cc438642a78b4a0a9a3dec4070d191eb62dd902e8f43030c727479f826a04423ccc34d0e5d0cce0128ed4814302bc5f040098c7e1ab4050800906651e56113825b22291e3e11b813b05220b123c6c025017218923c3c23b053641cc8144783804a02b430d477b827a0d8c21d85bd22160a7c81483cf22311de605a90ea8eeb0d3c1ab8dce884f1674122842705ee3bf23b8c2fb05ee344a18bc351062d1dbe48188ab05e222f23b0c1350dde1694088472f80523f22303c1a720f90fb6091810687cb0fb42bb83e4863f184418f44e9806213a222bc03108ad13a675c85c2867f1504804433d806200fc77340658812387400f833e80c70abc8544031a1c200c43c787eb05c61f62018cf070061018639585e280bf14c41d04033830a3662018c05f00621e343c787bd0c0a3bb43b882671b3900c63c7805f0f7a1e34018803300c21eb43028eed0ee2099c8f54061806200cc274405f867a00cc795805f0f3e21742ce878322ca07c433e86871fd61f5202fc0331e56) (ReplayFast.packedGroup 6 0x26620d809901aa2b7454980a31f3214ec795872b061644aa06acf0b0dae1b7c7d98a9e81472b7456b8a930e4a3e6204cc4350866106c790833f1e560c2c0fc8f45013201cc436884b0b2e384204cc05703a2026406a80a3021e0b827a2c3ad077a418c42580729e433c841718f369e7b2b74575859b1c213ce65558ab51f1e2a22123cf110a6a1cac12389a09e6f28ec5148a5f14693cc616080729e4b21b44318a5f10953c8e2cb8b569c230f247088f0a9e4329cc5428f1f9f6a3c2a748ce8f1d221782787d03d0b72139a783c5991e7d26b61e6815b09023a0491b87a905c1233613b82711359231e7c788c714be2332780c8d1125e241a73ecf2f1f3139d629285a30a820a4c861873c97ef14d43dc4b6fa252101422a47259cfa481a149c33f0b463cac1498f7c8aef29745288b4b125915ce24b87250dc615dc2b98e3c95f72d5c4ec894d15f62b5a5abc3c907c61b0c36286b90e523c2c7888ab2926329cc52b8a6312622d2e29e8b0c8e4b1c9424b4b1380fe0c2c77b8b6f17ee2c4c5ab910f169521568c0819c86eb0dd41d143ff891a06741ff8e751bf11fa642a82e70fd139e601e8e78873f050475b437586ea0e7a22ac3cd08a9104663a8df31bfe0ea42084efda44a11c2430c34910c132b61808347066d30ee61d825d19593216385810701be321277dc65f0cc219347658ffb020d3bb606f909a9dd30c2c8e24ee7879a38c276cc01722ed086e0928ed88433086410d4d47894e351a76fc5cf23851e0e01a87829bdb087c7fb4b7985b62de2084c11d021132060928c808f3708ec3cd45f38b1e17ca6f1c5371bc5007600e8dec81f7009c07d4333816a0cca76cc0b523453b5e2d685dc9dab16b474248a585d20b9445243ff87fe38c42464de9807637a2412c5e30b2e47ca2fcc4850bf107e60fc82e0883345f441283cf08311dc616685328a5f06ec20381c0882330cc6528c7519a6104438542cf8ee214ba0b3c5d9059e059c2c94d7d982a0944655477380f61dca688c0b91f89316605780bb18b132de17682e712d931ae65b8d7d05f63442605c0bd015e31aa13dc0af016a302a10dce99043609ec1514c95824a3252769c0c71e7930261c981a4980f301c6044c83824a047c6414ec9828610ea623c0af016a303260cc44b09111dd63ba90fd1832311a75ec2bb0c8e49d275cceb91b393aee2c1858f0b1a2f9a603c0bb180d3ae66b384f11b1935ae1118d6a9d63170c072829e9d57032c2744e9784a2456a743d1eb1b3939e606284e89ceb149c06583e885270a4c7b7405f8a42017a737c0a70379399e22584709bd300dc6634dc98a3614ac1ce4d598a3614ac1d240ef8b1e1634077413181c204c26a3c14121cd30663ba8c1921f930761b191788d3f1a7c60e4d0b86be0d0265bc2f705f2342a643c4c909962ba260cc353069a37225f4c12517d1079e11b81e6982330646084c479bd20d1c6eb4c1d988e31f40908c86983302ec60c4c11983202fc05b8c1c96b3009c0148025182105ae0b58b590f712ec66a3822904623562077c0ef17611dd605e81cd0cc6199431387c70ee931fe01b8cb68d3f049463f409586a6136c34f80949b4f3fcc0a541e383c6080426b8592996f00ec01c8cb69a8f351c1158da69a0b00dc6824e51808208d40394c3d806a30f2698c0c30266496a34fc6330d3e0c72682c035187532c611582251a61311e0938125023a32c241ec03d1079308e6718c270eda361a15fc2b3057d306660c80b5017a308a60ccc1901723412604cc09188e02b460c4e33815e3b4263fc12b023e31fa604c0b5015e3022157c2af234114be6bf82f91a19147628e852f074532ce0928cb29c4b010c1ad8072812b094404a480784a2201a603c0b1016e301a084c0d902112e7601b8b9c996704a408e8cb29903047c0968c8097c700ec5f14e0381d2045208cc40f023135a601b80270c36193493d843a9abb00ac7b04d5589e20acc3e84d35828243ba4f5c9eb05ea25d2691ca7319130b8c5144c43869e3b7a31bc34f060218da617c35f0875304e28d852b0741303e1d491110c822d6a5d7c0b90c36189c31c863321ca0ebc0494b6589c60caa5a9cd69044235fa1ccc3990135229e45382f51109003603c80771885001e12f82b5000d001677183dd000a003431b457b9bfe30cc1c38de08aeb316c1d48d8c8aaf44a40b145178a7a090c2e5836f0aae15d428b86dd0e56384c2bb8f4e8aeb15ec2ba906494a70f2c6919218936310bc74b44698b4611a24a8c60514a524967d78e6f1f8d247601e8e7890d7037c1aa871290cb08c40138127202d21861d491110c820cd242dc0cd06c243c2422c3f501b21b3a3f1c14108751ed60f88f191df63eb210bc7b50fc5079e0f382168fc71f8c498483d818a01ca41cc839182602f46074839817202d4644482b9b5a47346da41e383c6080235bd207062a1ada40ec59b0b3e2782408d0111c051bc643086f11c49201e26d87b88ff307c446047e5a2de298a0d9c1b303351f8e48882f512391ed63f187e489e71ed427987be8fe712bc90747ef89b60d4c28247e592520bbc48b47e385e60bc448747d38a1215dc21f45a78e76187c71d454b8a9611bc2d347cb97fa06ea3dcc92521c20bac4a847a986f63942033c0670589109e13884268f4f09c44d8479b852e07ea073c45b01ce))) (q (ReplayFast.packedGroup 6 0x8e419f837501463ce210bc087052a15942b085670b7e106c170826311aa085c2c58ecd0b2e3e6439587290e461cb433f86c50d72187c24b91af0a7a091412b8253011a07ac15380f1032e0f941f3851d070e0f2454942179d9a02247cc87231c86169410b8e5b0b26100c0e1421784da14bc0a282cb048a085a46ac93115090a56219808705c216942928295019e13a6274851780b609aa14ac4330b4a39e412382950823016c02b826a852b10cc2d28e7907de115c7558e0d080e101472d82950821091e0c2852e8397072c474888910ea238c28b88d48397072c47a8877113a2bcc46541cb918e3c0446e409988fe44ba043d0e1013217bc1238099010e106c0e588e511870f3458a903711d2235444c8f071191072e0438247039623aa123c0990bde091a178ce9d1f8e24d2123c2f1010e091c8f142f1848e021c48142478132091c178808708361b9c2cb8f990e46386c73e8ea9075a1c944618b6f11b5230e79f88a68dcf234446e8e230dce1b8c35a8e1b240e3aa44839151121520960e8859705ce22d479f88b2848f0bc404c80870836151481b81d11f321cb430f82468bcb24347cc872b0d6a40dc2f247258a3e149c2b642f1810e24347cc872b0e5a1ad430f82f10bcb234c29d88df21a6481c1858f2b12110bc604c841b0a8a091e1bb8465206a0604906849681ab3a4446a409981aa0b7404380d50132423c04380d5013207e60fc82ed110d07e6748917e813323ac16e809881bb0c2c79540d5810e035406e81cb85ce22da06ec0d5010e10cc20d80dd05e2021c06a80dd0396179446b41cb81aa10cc04380dd0c16106c2b98e7505ce22cc7ad88be81bb037447982471d22240206ec0dd05ce22ea06ec41b01ba072c0e882e71f1e22ca0e8c2e71185072e20d81ca81bb03742a281d081ab021c4758087086603540fc8aab0c16106c2b98e750d77234c7ad89088ae711bc27541f98c16150c35d81f914f62b4c2b98ae283f3106c0fc40d5810e026646f88fb1e161b7c3968f991219021e04c8087090205bc74f92370dd23c3a043c09901aa021c16e8725103b0bac50147d38bc61f4c2f047258aa61c9455d8a110b621c544a147259d2213f61758a18810f026416e809901aa13f40438725103a0bac502481d9f1e0bac4fa4087810e205e3928f990e46386c1758ea914151c961758a0c89fb035427e86d71d221c461758a208daf0bac51644fd89fa03542a9841b038a165c7488f3f126627ec2d88714838b071436b8a6f0b6227fa27ec09901aa021c27bc167038a10067cc87231c363aa41758a24838b0bb44cd41679d2229bc2d885ad146d035604c8167157a035416e8ac481ab0354552416782ce283c174898e82cf026416e81c4810f1514894855909fa1aec04384010b72059a0e2cf170132106c16d81c505162b945698a95145e253c4ee859707923f1c584826f0e522b847d085a309ee2b8a145c7110145071604c81c5145e0ba44d041c582b2021c16d841b038a16e43888f2505162fd416c4711867e3cac0f5830b0e22165c7cc8e110e5228a48c989d88e232b744f2859f1c210a2e166854505b61764792881d17ba14cc2af922506162bec79e41c58a8a0b6c0ac856f247e32841d682d91e6e0b6c40e8c870836161c13685c3057207142da828b0dca125a145c61d0e223e6456e41c595da254c4f18b7115d1021e2a285d91de644a42ac8405081215b41de80870389026604c9059051512762e685ad1eba3aa2145c09905161c9424e857985ce297224ec41b093a150c30586bb09d611bc17381630af228fa392c28b013210cc20d872505e313ac30582df08de39d41738a6b137a290c17888158b3e3d42392c28b013217942a1860b0d7613ac23782e7149e058c51e87098a9e3b522f2c5430c161aec20d80dd09d611bc1738163148215e67148ea885171f9404c85430c161aec219828b14f62b4c5718aaf0ae70dbc2e8860b0b4213ac16f846f13ba253c73a8a9504e20914570853f23221c5a145c0990866106c0fc84eb0c1610cc16f846f1cea2a245598aab139a1fe449f41f98a86182c35d84eb05be11bc73a81f90af215cc36b8e3f12720a2c54c45798ba22b6c4a68a9315ae15443844573938e24bc4f041f994e6292c4978a7e813302644d6810f03f212761738a4c83f307e474882e714b507e653082f31325043e55e8aa5158a03564a28517132902664d680988147035405140998132043c0fc824685e3472c521424794a20bc450341f9848e07e424e8f8f196d12761738a54848f106c0e581f9949e0bc450241cb8a8a0b9c52a85dd0ae616b41d6912502c5043e04c810f03960b9c53541cb9d220b9c53c410f8132106c08781d103960ebc1738a4083a31b5c74882e71491043e04c841b0a8a03742a981cb075a15b429392250616043c2cb8f990e521c8c3628e1b0af20f8a0e5ce7d021f0b9c53840dd81ba418c2ac8f9081bb29bc17385ad02c5026604c8aaf083610cc21a80991e722aac55a83c901ba165c7cc8ee91e5503762a280dd0ada149c9128ab506163c8a06ec3c9075a0ef455a8815102e206455980730b2e3e6429a821d16ae1cb441283130c3e12740e581c90c46191455a8a5705c224fc141824524ea03dc06e85e48133106c04c8ae514f62b4c2cb83c91f321ca436283e306163cac57084c9048d) (q (ReplayFast.packedGroup 6 0x28e05d80b5184902661b29132812f0d942b7405f80fe0d4c1a38bee806300c4275805f006211bc2f4843303a1021e410884f062a1fda018c0310866017c848807f0a56134404388531042213c29a83150fee2034586884101de02642328180810f00c4219805f2122148c28d8087012e028c2df81510ada4104846415180fe00ac2689245073e159c77b8c0317662ec45b59241025601f442685048147017c0438c04812f017c0438e550062025c30285f309a6028c0a8409780be021c72a8217080a091a043c05f0a4614ac2c6858f0b12146c2c18433032e06140cc808701de115404b840703962f9a043c4350866017c848851b0a563bf423883bd00e607142b385bf0b1a162426884d309ae160c04382db03c608fa043c1c50c0a27b4018c43300be4244295852d0b1e00c4077809908aa101c0c0818505b2021a0e8c5230a36482a043d091030206640c28465032e39ec291858d0b1e162428d85830836021c0e5d1330e3e15b20c0cea71caa060402b83251ab20f0a043cbe7104a1d62018c1d1006218140fc403183a2017c2c6803109a216242c182db03c601fc21a843304c6021c01f80410086015c008804923922e045c78b6b16922fb459a821f023e0d1c6b4408780620744131805f0b1a13442c4858305b6078c219909102ba0a4c8978407010e072a149c1d103f3017c73d81f9211d098e16d843300be4244295851b086a06442be8efd038a0ef402d826b058a2e920e8c05f0a5a163c018815905b100c602f803104c618140e88e7a84c7098c602805e84c700c402f84d1038a1d743ab87590ec6297c3b44031a446017c26983ef04c6101c20282930b7e0bc40188041171e2d245f68c031aaa2eca018d099009201fc015803116922fb46018bb316aa0d1c118812101be3d0a178c05f1cf610cc848852b0a36134c20d8efd075a125c3718e1b053b3aa414ac2e702c50a4e02f82931809085e02f807f0b0610cc1f78031042e39e422b8b1d17e62d546078bec852706440c291ff0389098e02f8247180216fc02f8433212214ac28d81911dfa159c635424780be163491a81c51801085e92c805e838b10cc02f90910a4614ac28d85831dfa115c2b5416797420bf45da40ef8902115204bc4651ca9021e6ac8097032603ba02fc1670bde017c0e288e500be059c04c83cd042e2c542198087038a40dc2eb82630526091c48082f11cda0a52149c293157d091e0b39237048d0a562028ea9225223fa123c1670132085c81b816508661ba422a903d0a3e149c123429395ca253c4ee8a9516122b82131c33f04720a4a10bc05f0ede07160b389ad02de07120b3c16705ba017c10b875f010e085c21a805f02ce098c8978951080a0a747a991291c3e393443c88ff115623f4697889e84c7017c10b88f300be085c48182631d222362131c05f1202085e0b3805f021e085c55f825785d6284a10bc05f04ae1c4412b816700be0b6c20d83c904c6165c7cc8e910e521b1434383e306163cac503893d1392085c556426384ae017c36b425780be059c0878ad30792043c02f841b15ca28bc4a785971f8e1ca4362868707c60c2c7958ae105b6277410bc1f11fd5059e870805f0ede085c0b3848500be05440b3848500be101489480a282cf017c89789ec82a315e455f40a381460b9c535857714f1028e53d8ad315ca2b8c557894f048a14f48ec8fc680bf017c16e80a280bf028c02f83cd162a17640438433206e05940e2839f02a211fc0b38df90a3e149c1ff8827048f16e4905416780be028c0a885d9010e11240b385b90ac215943b88e5a82cf017c0519037086639d420d80a300be059481b81c502a211fc461840522520f3458a85e50dce3e643918e1b1d52228c43d890511b61adc467415181460594219923702a2059c22a41c5886612048f68e9f246e059e374851f0a4e40f42dc838e80bf438402f408991ea23dc44e88771a5e22a202fc0870112028c16d85d902ce16e42df8567104e071402f839f086a10cc246871f0d3e34946fe8ca31c1636946678c0b06ae08c46b4405f814602240b385b9038a021c2b28567091a06640c2857d05b648ac8a6833f08323bf402f82d90b2248d45ee41c58bb210d408841678112059c051857d070206640c28197010e0224246871f058e33c463c8c35194e01ec88d80db1b4d059e2468e0c8113028c044810f8ab63a82044c0a305b6021c0ac922b229a0cfc21984350112033c7288ef3032206340e3841b021e159c2b2837504c6059c123410f81460b6c04381592456453421984350112033c7288ef30322071c7a9841b038a10140878257048f38ac75482eb142d043e19f8ef305b6091c0878eaf15b60a2e6f9903b1af507160c88e0c82cf205c0b384010389098e16d810f05163ce2044c0a302b2021c2ec82630ac21594044852e84c7028c0ac8087086614bc73c858720060b6212bc4f7102d091e5768a3b12aa27946978aea8147438405184eb08ce095c05182470c16150c7ab907105ce058c2a785ad116e22cc74288ba84af028c12384330836182c3f28f571cea231435d8c88848f028c10bc08709d6064421985a10c1639e412340a3814642e20e8c1d105ce22ec74888b4814726b4051821705ce27ac74882ed12dd085e4d68ecf0147043c219808708360a542b38565042e033c0c6819104d6) (ReplayFast.packedGroup 6 0x3f60af8005021612bc0188605033206141b284af02ba03f20afc08717490576257809908ca121a085c08724c2160c2e185e9030a163c92282a70a5a0b6417040fd8b1210ec8b481371d75021e0028087095e0d9404ac0311d91021e00280498b7e4972016d2511711001692a8005005a05f40438bca805b021c04a81a1010e00b400290a502760a6401781010966035c0858e69068e23cc0248bfb1702300c5a48bed0e5e194c8674095810e255c0024087800a00b40cb8195214a3c742b380fa805b0014016817d179600140bf802d800a00b4043909503420a6401788f300fe2dac5f98b550b562c3a043c005010e065c85540879e3a182c49a802d000a065c2c7807f061614ac28d83a10b1a13442c1893301fa11c404391bb17ca24c40dc8fa2805b02540168b6a812b240c00290a5126a01fc01584d100fa00b484a8bfb1702300c096822b09b6213487e402d832a001604a8b6b012a00b4002890102ba069484e8005005a0254480815d16c612cc085834712150576275926d00fa0574170807f0056134c26b82830586421467c8b830966239408583470c46191403f8bfb166a0e9c5a44095812a112c2b38004812b0254016818300fe0c2c268909d02d50256225860b012903ee5ca807f09a22c145bb880717a5025622580050ace24d4002802d030a42740c18b9500fa025426b84d508e203ec0af4095870201fc5e38b2d160a2ddc5e983dd0129112e4ae802d9e3a181473d802d0f4d03ee02e8057078500b6296858f05b1001649a807f0616240c0028dc9212a03ec47b807f09a2021c01680d712322fea07dc8cf000b03ec49a800517fe2db422590ab00fe0c2c295851b11e9001607d88390306001241cc18501f720e4855883917fe498411e893500fe0c2c295851b0bd23bf421e819901f623f430287a71cf5045e207811691fb0b6c37740fba48a49445c18903120201fc015804911ca2c4c311865911fa0b8414183990a0a2dfc5928b4d170e03ea47ec049248a01fc01582c70732053c5a64839920a4984481890100fe00ac9228199107223fc92888fd17063a923facbb90fe925760c28bd68feb01fc26887f510360c5441a495783262f2a4a1c299002124f60de875a8137033404d4347868e01fa49ac6111e3924ce017893191e601fc1858b6124be2c143188b50800b240c03f8bc717862c140028b2c92333b8c59a490b809201fc1858bd3165a2ddc59f8c9704562bd2482c07f178e2cb48518b5091e72d1c47948ff920601fc5b48b6711fe2c8a481c07f069e0d445f8415d85b6057402d80590589240659990b0907301fc03e883916d22d9c47fc00515f123f603f8afd171a2e2c0028b2691ef01fc5fd8bf3166a001458748f58bd23bf2479cb6902462cda472c039006e2ce22f9ccb713120b94525448d8be62d4a1dac48d1dce123a19ac349066a3ddc1da48e386ba05b61cb816c868f0d1c1a88bea915339dc7a081fb00420c8a452c8a9114923761128be28f5f0f743d740078162001a46dc2311ad5236646c812b1929236668781271919235e01386269153096c454487b90f636e234fcc810d3d23566518af11c09233e03f8b3516aa428c5fd410d821a0b1234fccb30d3e048c63e48b5919e22d46fd83531ba1233e1aa834f06ae376a461c8c31b2608846bc48c3844a08bc6b048b586a20d646eb48a984be31423d3c2e70f4d21ae24a886a914b357c62b48a38d724862033c06900cd18864bd86210e19227e17682eb12ad169e2d38f2c89eb16cc27a487b9b66125468b41dd8dbe077243cc5410ad1213e79587b8908b16cc2db8a38904b0bb41758962904316dc585481784ce090c12948158a7a1c721d1c3bb0a8a0e8a408c16f0dd237322f5c5430c1e17aa24ec4cb0939070e0e18e0303811fbe09a90308f4f0bb44ae47718da210aa3b7c59515411d8e191806f0b911d7e1b78e7324311c7e19f856d0b911c4619f87b88dcf3c442ef853d0f7105a62c681688dc70ddc86041698b1e05a48dd46d78042437a35dc51f0a4e15a235bc5850b851a7e6408cb3191517ce111822d1acd179662380ad1899174608e9005102a467a2c5c07f0616304a2bec8a511060b8c440408b8496022a2bccccb08b515de116822f1b3d15b611d81fa8ad72044695453585f63382297c0d11c9d148e29085290ad914768c08019229914662eb8449200614ca27bc2fb1b0507fe195832900e207fa242c359069a37aa23fce0719a60fd46f9445581be433a21accff1a3910662cc859713a110061ee884487ff165c2ca8599139d093629e8bf6810314cc040824c83cb08dc0f240e79796039a1f4c16f176d0f9665a8d1f07ea34820fcc5d10f4d039e2f681f91c5a039c1f280e723b90f965328a7b0b5e29e4496853d14a229742a985971ef10ef61618f3081cf36f407383b99b6e345424a8db081cf07e46e080e7091d0a4e2c285c0833f0ef41dc807281cf175c0ad81a1033e0e44066829308b60ddc1dc91ab1cb204ec16080e6873f42f483787728527157c149439984561fba1bac15b08b10bc61178e888527158c06683e884c7155456542479d1e41b211fc1eb067d085e20e8c6e83f3121c6de41818abe06020e8c22f044e088469941cb850e094448c41c58abe14620c0c5630a650546066839881df0d341a98dca8147028c68480b71841))))) (q (q (q (ReplayFast.packedGroup 6 0x16d43008f5705be151c2728eef064600544a842dfa25e160c24185ed0c023d5c2d082df06f217141718a2a8b8b171417289848b8b13243a3853713ae23344a58aa7133247ec38b437992ee290c4de892d06f229d22dac58d23a622f22c6c6010bf5160e12b90e1157d0ed68a98465076914ce78586b316f911b61e687a91d010c1e3088f2b0e923c6c1839186886327e41748982864327cc19043339d321e02190c7a70a65002605983a90011098e089819a810b021477991290c220354257842f0ade0c8436b82128113237c47d8f0b11d5021606a849f087210bc2578611086211ac230846d010a02220c2c989138e2a648b28938810b056421c842f010a070c8d69003243502268978d0b011206148408263067e21e4540914c84c7172c1318332811344bc72685cb1f5248ac7a9914d067e0224131c58d0b8a098a27ec33114a510c606a849f225e11b421c842f086242e2236c0d5095e18442b744318386021406291172359059e2a785ad0a763de206ac0d50c121e740b3437984ce090c3da416781aa182489784a10b92164c2b740d588da03541bc890d08da118406a837915ba11ac21885a50c222ad40b392191de22b3a0b3cac514762a7c36e86db0d6a1b141718a8502b20b6c0b3858315d510c623680d506f22b144f2859f08c22b741e4846b153e3c5c21886db0e3110c630889e514763f2c5768ef30b8217248748f1b08622bac4108ace86f3035423684fd01aa11b48bf80d508c211ac23682eb144e18445068f0b0dba3bac3ce89ff136616d4493858306f228ca2dac9f105ca25a2299c96b05c625fa06ac0d50f4e1f9423580d508c216d43d385328b6b1e9c4ce40d581aa16d22c1c6111e5617a41b083c10bc90356308846b0b0603541d683c1077e179436c87610b130bb42c447619d2a3a7439586b522620c54176898a8db31b64399c98105d227da36cce95103903562c180d50c2211ac4d885e90db238bc7c785dd0b6227e236cc57920da299c3b7458388d6160c299c3990a6517a643c856f0a523f542e48f5500ce1796795833f0646172401083bd0ad916364758f8f0b1917167c788a687a33b1c84383d08667423c5498abd129a2b5c5848e9d13b21cac7d482db1dd605fc1998fac81ab03542dac4610b5720944ce4593a30a3d4a2c7c825157916362cb83c9190e280454e8a99127216d4492906b028a3ea44e340d588d603547c7858b914e234a2c4c2eb12bd035606a85838b062652131c263114e2a32131c8890b06098c2bc458385d2286a2bcc2ed132114ce7c78b0d151114b616d8b2887a30f441ae90790e663b1a295c5991131147e5fc849a800b00143f74519800a14620c0c0050301146e002907e810300140404151800a0542287c0051d611436002903089af001441344d5800a1d82269c0050f3d134600287ac8967001481e4111800a044200ec0050039126e0028b148897001487d428f800a0a3a14fc005053d1036002910a8803001420640e5800a03921d3c0051cb50e960028532874300142c943998a7a14ec49c438f86020cda1a3c5210a5215a21a1c01b00420dec387433383d63c1215fc00504f241fc59442a58b0e1712100c5790db1072e04685e480bf048402f41a58b5e21120b5c4bb208105a601a8bae82cf166c6f1415f825a2c7a0aec51f071d042e0138c4281f700a41cc40878a1e143203fc235173501f61a58b9c80bf088c15f404981a60d9469c402d848a2bda002c005005a2f2a002c05f006200b4024805d000a1f8c2538c00805b017c0248043008200fc002858f09a2134c0c5802d0b7e06446808c9f1e121ec43db87a516e60d0c5a1402d805a2f5a02fc049008600fc002807f068e017c03e818717f62fb45a48401166901f602f807f06160124295851b074a01f202fc05f24a901f601f804316321fd202fc0050322062c2c7804900b6135c26881fd00b2394a024c10b00be160c04380490ace115a024c07d000a062c02484d70b1e3404268818f040203ea043d25500fb001402f84b5009214bc0bc818b031e01f45e7405f8216012400280870282160c25881790316063c2c5805f1d6e01f40b485ed000a12c4238405f800a063c0c5858f09a2135c02f8d0104020572043c08724a905762c78d010b1601fc1858b95165a2ddc582925f03962eb2043c087021701245e54087800a04fc02485831e3a12dc0bc818b031e162c0438eb700fa05a407ec5ed08e1021e002818f0092427407d4049800a021c0a08031009212ec1524049810e00c400281410b0601242e184bd031a06440bb81891c92075c600807d8b1201f2024c049010f001403f830b0b06021c2e38f1d24da06340c88c032482159c26892570f71021e002818924c200140c8807f0616372492284d1031a2fec6018bf3161e2cd4920838707ba2a2a03ec1b1035e3aea016c191000b00b4002927116c10016002802d00bf16fc5eb402d89a613540028031093603f402f810b0ace16fc03e8193005a4914043817d00fe2dac5f98bb317622c3c5aa812b070e0cca03ec08709a6135400280310936042c016924500fe00ac07e85bf16d62e0446c8c0300fa0e62085c00501fa16fc043908c81fb3014043c197010d00c62178030810f160c043810b1346001408584af006203f4812926e81fb03f40cc808700fe0c2c268816702d5) (q (ReplayFast.packedGroup 6 0x1e427b82e3032e0ede741848d0cb501b66cc85e5032a1794765800b18b6406c68683b71b22366c0db83891752308c17c806c8bcb19643228ecb020632f40058c5b203634341db8d911b3606dc67180df0836324c04192750b3e10bc61380790a221db47a8814c885f406c6868d99033213da1dbd01b0016316c032891d02860b3a031c103197a002c62d8065076e364448e813d0286324c6bf806320363434326865f1b0610bc05a809d184d10be0818cbd2036457468643b79b36040c65e901b1a1a02f408f80370016316c03281b707d6338c8ae90c70cca0ad46b38d9d0e5e10ba081c00b0bd102760cc8d988017002c67180331b05002e081800b028a027480d8ba9038206ec1308d67059e03841db4103801601ec64980db0206190c32b857585ca052a081d01b1a1a324c092919f0506040c65e901b00ca1bbc1674103a036051404e81030375123680d8d0d192604941c486470ca2020c8cf8eed03b2107414182bb07de36546bf814300de10ea005c1452036027400581ba85430a84841400b8592002a1dbc78f23fa102c59083a08017406c6868b311926049431e8647233e0a0c00580650dde35fc8668d430e7a399214bc2b303b1002e80d8d0d00f62cc40058297059317ec6c142978c76196464980db2219082e09d82d68017359c80d8d0d166218f433b8651168a350c0ec8cbd076e0a5c00580db0416324c164848c876f406c6868b310c7a19440ec8cbd0cee2d146a181250256324c6bf82c9853600ba14bd01b1a1a2cc431d865900f618f433b8d67168a350c0a6814b0ca2076465e8ecb0c8e0b3c17c84f705920a5c0178c930106467c1e4859f1b320a240cc8685184e1ae4756877883b3047c7f0406d8ef635fa032c06507124094034c0311b0501963d9806d00d201c46bf8b9f0476359c6ce901b1a1a01940ec85e51b2218246c683b7070236641cd8d871d0e0c0418c869b0d4e43545fe8574876f36440ec823b1a8601a4038806d173e359c6cc821d0306338c1db8125032a324a1dbc0bd005200e430d863922220eda304cd7f00ca076411d8d43005201a4038806d173e359c01c901b1a1a17946c880bd043a18241c490fd092a366c6ca84051d91182608f812d024a32f46ca8c9301c238722f2c06500e20e240b68d9883b336741c4835706a6364442d8d8680cb35fc80d8d0d184e08ec6a1802900d201c40368b9f1ace076410e806518b618242f28cbc8c130874034807100da2e7c11d8d431ace0764014901b1a1a309c0328c5b016a367408f86091b2a432432985b50d1f338c334c1b71b35182603880958712025427b45fb832e36622f4cc5b0bcb06e46cd4065816a359c01c8d9d00ee098486d863d0cee40cc10682b509da3ae465e80651b2a176e0968e348807100c14f43899b320e242e2d0191a1914ce1188be288ab065c6c143b79fce316a1c4c1c7071232f401f83b71b2212bc06a43b7875a15ba1c4cd99071236442508d9a87130e246cc8195184e0e2480d8d0d017a047c24981cd0cbe19843268ecb076e43b40498d87070243cc6c68d9b1b3205fc24f8ce308aa36521dbcd9900f205fc6714389a036343405e8d99023e124c5d38ba3192603642998c27039a398432f86610cca18e43268ecb0c8a1b0484d90a90faa0f1c2db826f0b3e199c33486c30712316c01e80d508360f8c1a78387076d0e2688d922121ca01dc1c183890e3a0242299cd990a66365424f8d9a8a67406c6868d99092614cc0c18ce28a67106c64980d9017a3b4473083ef07ea11a490e451780e2087419d82ff1ab911ce1f78f6888d33da46c6442fa086350a209c22b044a350c74c8d6687d70d541a4834f1b2a36346c384051ed10f461a8834b1b0e363418190008747047c0928cbd1f46324a183c7d9187d07de6768ceb095233ba09cc13903ee0c1c18fc5410c223282183c36b021a06347c7843115323c4439188a3151107de09c81f71f1e0c1c2ed85c4860f44bc2ad86111e36129443c41f7831a234c7c78139a452165c2e5810d031a18442928ac924122a4c4ec853b0bbe1cac3948eeb0d8a04e456d918904da0c1c56b831507d63eb209cca93109627642ac846915ae2c244a6410d885e18441d1831f03ee11ec239810d027214ec8478f8f1d26207209cc31f03ee11ec09c917e863f10bc3088ef10b0a1a3c2a341f788f611cc086842f0c223bc42c2868f0b4a04e40fb847901aa131c1d6831f15ba2b14575853315690c7e4758f8f15562b5c5be86b50e560c7a086c42f0c223bc42c2868f027207dc0c683d1021a139c06a85470e4e11ec28b410d885e184477885a50b92149411e8413021a1352209c6111de21614217841308f646cc09c81f70b8b063428bc8d11196231c46443d1885e18441d1c5c9247a10bc30885c9027e15bc1df83c109562e7c77981d307a10c7e29d83ff0bbd023e0478c3707ba31ba0c6c31f0c220eec35d846b074615142b48707031a14a40ba82d506410c9e0658e9a863f0c7c30883bb0d7611ac1d180cb0a2e0c7c1dd846b0c22131c21b86bb074615141ce80cb17c208e48048327003e34e435b842f09861c1c8d685c517fa06ec0ac83208b8b12447c583208b6b037c15a810482d301dc01a80b5004a05a487e458d98aa0acc620454781aa1302199c235066513962e5881486f300fc78a42df8b1a) (ReplayFast.packedGroup 6 0x2cc1cf401580b2015c0eb81c7008644a400a805d048e120423283231e56059c42b880310320da4431416782ce095c402881b0b4e1fc20b3c597054221440b387f685433dd4404843106d220d2123c0432252091c150884b10323c7c41742a18b5a3aa417387350c3a3c4437e82950fc21f9a14ac01300b646fc0fd8710848f211c407882916961dfa111c223008644a402c805700b601743b587671d521cd430e86fd0e95088e021912923fe056c0ac8223052a21a2111c14504461fb417287a284470b9c75484430fcd085e308808f0c161814416886d008644a443385ad10a6085c41d8223102629bc42484810649088e021912910ce3aa439c86b5002a01743fe83231e56217c9038812842f3aa439b86cb083a13d4409408fa25e182c159808f04461844150824710ae0fbc02c8043007a017421d8217105d0a86305808f04460acc150883f06f2106c417859714be384406e88628543182c04782230542010c40d91290bba16b441b42a1811e182c15982230086010474784fb246a0f1471085b10b5a1f42111c2b3105a21b453785b10fad023e305822310920acc021803d105a0a84429808f18e50a8618887688447088c1509237103d0a86111860b0542160c40f83110eb10a861598043007a31cc2498059008600f401f805d103e206c21d846518de0c1c3f883f51bcd088e30582b300b2010c01e805d0b2e0b3c2498c73011e212c11188310876085a111c04300820de42df923509f6088c1e28847093a0a843e68d710556368a047c01500ba1194191923700ba0164249843b008600f401f8c6f011e10740c5817f12790b3e30582b3059e215c420923710663cb439a861d1d3a1fdc8e7832588ca0c92167c60b056600f401f82cf10961d740e981bd02b20b9c3f34311807a00fc0e985fc859f010c01e846118e50ace159861110190b260e987568567204c40c82b310090b1637e8776856700f401f82b3101238bc7ba880b038e17f43ab42b3808644a491b880f1dae202a150c041007a13c462983a91ae9088e021803d1bea31dc1d48e0083b3010c02084fa83973cbc2f141b78a76480c2f3417d8a923bba090c565074904262d28d450741040e2cf91b481d31504650409d85ba17c204ac0c903ad021e44782e9115501b60748f9280d30d7c24f901480bf0384201811480233184008819118e90046630801118ba3134034805f128630e202fc03f1882047c013801118ba010c634804118aa00fc620805900b60b1414187d500be1922034c0bb0822000202fc8dd18f50046020803f1882163402f801100d201b461c4069810e3034012804318d202540e58069069a31ea034c05f008200fc62a8c41024201a406f8c4502fa318204ac18b18e9021e0c98c6080bf017c008c2830026016c0088c39050e07ec627405f807e31040208c55010e0254348805e812b010c6348c6d0692010401f858d0e7e310463c83f518e23154111812109f21f1c7448c4d094e1f3c1d887c4810f010c634803f18820fd4638805d00b20fbc9428c7880db3c0c084406984460acc54740658536420a031c03b01f500ce01c8cda8003366400085c4801703248e440019b0600040198ce28003360c04e82c9184e018c6ca8069197a0004005834506ca3644150910e8017018c04a8d94800335fc64980db184e002c1d18087004a01a465e800100ca361c03690eb062206dc32d863d028a308c0818d90836f00dc06d86470ca2189c93a82bd020901b6319806d0ca20762034cc9300ca05140318d95038e002c1c48ba9026e06dc6bf8069010e05140318d9506ca0d7c6c88d9d1b1a308c4328632836f04dc2de811080cb309c0a280631b2a071c005838906c6019465e81371f4601a621d80310335019606f80631b2a0d8c185808700160e8c1c480651d921d146bf8c9300d2041403690eb07021cf48e3406d9d7a18ca034c0df00f2193c76586450cb243ac2e8814c80cb018c0348d948003002c0328d9908aa366c64980db0106190c31c8657020636440db806d00020fac1508be880db002c1c4806c8543104c6ce41b780c636541f784071ff232f2081c00b1e66316c03d85751661018e0318d82810f02d4613800b015e4a0462d4063813a018a036d0a70299018e613803319c601e46cd800b071236640cb8c9301b6018c24a8d9100da020c321864b0c9a195c36a814d087a021c1f78488810f366c00583a30852041c1e88cbc80db106c90e83931e364732031cc9301b601e405a841b00160e8c5d38ba31cc242240e686312142018c1ef83d90cbe198c29f8d8d0cae1b441a5814b029a10ac122827106da0fcc043904c80cb02d40578c271fe2316a031cc9301b6002c1d180b50c6239841c090f32439002e0058c5b0d1e002c62d806d1b22406c686842f184e02d401280650cb23b2c0318d95020632f408f80370712037c03c877902960e043418d8d0696433c3298e89226613dc1b082e31b3a361c42c872f044a324c6a182a11acd01b621780651d96018c6ca8103197a406c686806d19c6308c43583ef07ea11a2036c00b0cd2316a032c42f00ca406c1674065a036343461380b50c9e19840818cbd023e002c62d8065039a366c0db8ce309ee076403c82e320920eda031d01b1a1a040c65e811f0016316c0318d991b3606dc67180df00da193c082842f184e))) (q (ReplayFast.packedGroup 6 0x76c3f2860d0ff2253c497893e83e707cc12a8b1b153d095649c81db09b2389c395867f030907ce0ed81f30443251458d8ac51c4e1cac33f9165132907ce04e81db04421e143c481f3163625520f9c3150a6e0db42ce81ef8bbe2a0c39587291dd61ad43628fad071a44c40f981ef00f20d5c05c8ee084431fe40ed409d83b602741108ac5245e2512110c09d04132c6c3f2409d84121c840ed843d013a04e454f409d8a86183c04e825484131c840ed822104120f7426e8a9f1636095649c8427149508260ed8209163624e43458a4a84431c8454a81db0ffe20041e4859d127214e40f88fb707761bb437986f506260c3c35c861f0d8e1a04785843f07ce14541b980f501e6126424b80bd07663b0435f86bd0c2e3b2c139862b21da088412a4209953e137c0f8893883b7271c0ed83d883e70f2418a8b5d02520f8a0edc53713a20c541b687bb0f7e132438c87211eb6230436e86db0dbe08ac1ac86b50d8a1cb41c58fc316ba0eb405c81290c4619bc0ed82090a9a07cc78889e483e7183c2a1856883b7076c28581f287b3271c4e889dd125e27321e8c24504e20c543da82f70de10ef61e4824504e20b2c34a86df088909d6251849f01a906de7c788b682c725c40b1897d0c1609d20b1c3bd12fe220c0b1897312de06dc4b683ab1d2225d20dbc3d912ee06dc18583151e5625e20b1c1630c1625f44b883d912ee0ef44bf83d10b5e1ca439186cb1c36391c754832d0aad058e488827512fa0f644bb83bd12fe16bc38a86fd0a9e1ca40b186cb22520cb4723897084eb0ef44bf8f5709d611d4916846702c625c44ba854f04e90f661ec860d12f90f6644183bd021a25cc4b7897f1e5a1cd430e89711c5e3a744ba845f12d90f462cb8f4f12210ef64b783bd12ee0dac44143bd877a25d44b88f0b0dbe1cb413e8979125e25b44b886051f323d5c4be43bd937e220a1ddc59b23360f8a1dbc58915290dc61158be884eb0f2426585ad1d523a1439b87350fba1f7c4db8b971d1a09cc13a8faf06e210fa1d8c133207d0a2e16d828a8747169413c805d1ea90e7e89485a50b82170c20290251c920b0c7224109a1c2163a008c01102110e26008854686f3004423643698022147a06ac01101a902160088084868700441a1404980220122198c011102108060088200864b00441f4431180224802183c0110779039e00880e6833f00440cf42cf80223aaa164c01117310b160088456856700443d441cf8022073a155c01122f50a860088e38852b004471b428b802238b213ec01112a1095e0088e16848f004470a42238022375210bc0111ba50766008827c83af00446e741cb8022353a0e4c0111a7106f60088d1282fb0044374416780223322039c01118c501760088bf480b300445f0405780222f7a021c0110e0501060088bbc807f004438740238022008a01ec01100e5005621181c90931004e08f812d19990046020805700b20044009801503a61d6a00ac03d007e24f2009c01500b2015c0208011007a00fc25581bb0eb5004602b8013002211ec3f54011807a005402b805d002201042498059008600fc20b84bb095e33bc6948e3319a5017625c84a906f1010600a80570082015c00a805d2472059a02ec01300ba015c01f8059007a05f40de8f2d0e6a18743ac80150c1e0eec3b48e9d0ea905f602b8015097612fc0b3c043007e382466a8df680bb015c02c805d059200f401f81bd0ead017602b8015008312a425284a10081016e72085f680af016c00a805700ba15cc1e1405b80b6004c17587d680b7016c009816705d61e920b3c01302ce00540ec8059075a015c02e859902fa1f442a785ad07861f147488f790f9a142423291e9208e1f220bec2eb0025059e00980430ea21d3c02dc05b0f4e004a02dcfa900b3004c3f581590bea0bb40eb40138026184402c878b00ae005402e801300b2016c305886d0786206442b83ad0a7a072c20d816708ca10540be405b808644a443440598c0a004e009805906d629dc23c8015077618342ae87690eae1d9c3ae874d0e961d543ad85cb0aa2132c121853f0ebd0166009860d002a004c02c84a50942085c020883e80b321b4111882f0026016402b803d007e016c02e876b062206f442581451506200c2358e0c8447004c02c805700b601740e9876a842f016402b805b00ba11ec3b5417d905e215c021883f22d20cc420e8dea802743840094041808600fc23f40138026010c02084fb051621a2009c0130446085c00a8471072605f2111c2171096004c43688631e221c8c35c882f1e162062009c01500ae0174009846f0785004e009805b0b523d7c3c581fb0f82218c0f88d5a842f005402c805700b601741e1876b08ca215c1d5883f105e45a475a416790da20bc40c8b0d1095005600a90e102ce0bb43cb41678f460ba43ed4015802a059a0ebc7a305ce1e4a0b3cef502ce00f400882610f460bac3c84167807a004402180411ae60ea46bb408f8062170200ac611042e1814111805900ae075c123808f0c22085c302822300b2015c0eb80432252120400a8167101e3aa439a861d0589059e021912905ce0bb40b387231c363aa4796883682cf3c4437e82950f25005604780590c22015c10b86050446075c240843d002a06ac0219129008200f401f8869107e20641988d6f198e319c6f28ce904c2) (q (ReplayFast.packedGroup 6 0x13340c3817316062d3c03c80df0c2500760078b3d006e133c26681ab03622d3c58b80df03dd003e0078b2b028e00a2007c029008e2d3c099801d177600ac26784cd01b600bc0d68b17006a01ec30986150d3618ec12a8bc5179212c400787e3034e0d7c5e09111177d003e00e8bbb099a00ac0148047169e036c01781ad162e00d4267807b0c261a6c12a8bc5001e1ac426583ef081232b45df402f8052011c5a780db003a2eec02284cb1fa20fbc01786a9195a2efc2048bc507ba408412a402f8052011c5a780db003a2eec01584cf099a1a7412a8bc508122efc01d8bc90c2a01e40c78b02805300745dd802b099e13345af8029005e2cac5e681b9036a2c5c5a78035015e01ec06d86190c2a18ec17290bc805f00a45af801d17762bbc26580e102620fbc5e68407037206d4205840f178a2c5c5a78bbf06a202bc03d838f0d3218f40aa90db17262e14017829f066500a65af8fa3165600745dd84cb022e2f141a883dd03f22f3434d86970d4e192c0419159169e035c751811907de0e3c5df401d803a2f0402880f500522d7c24a8bc5022f1ef45e6402997a201447e883ef026600a45c9801d1782133426584c9045e0d5c27f86f90d4e2f3419b8117177d03d600e8bc100522e4c26584c901ea1bac5e8822f06ae13fa07acbd10da601440d98fd107de3e8c595802700522e4c00e8bc1017e0114117835701ea10ac5e241b380a200a45c98aef16be0bf45d58bd509a23d62028c02917262f340d7820c803b00a45c98361003a2f140d98b5f0b02011c10e8b4f041e06b458b825f016201ec04f863d0d3219c433b81f5170a08dc1198bab16ea2f4411a805102622caa107c04706c2397c7d1801f21fe0c8c1c981a2836700745e2813715de06cc1078029172602ec00e8bc509962f545e483930b7e471c2dc8bd10aee39ac12080f4841f0c0c8008bcc83eb133c26581f4803b00a45c9801d041b0bec5af41f584b608320f7c07b0c2500761b080291726011426784cd0266160402380d1043a2d3c0f78fd11f263e8c00b80d701d62cac013801d17562e7c5e88b8506b200e40528b17016201ec38d401d843a2f44595801707de0d8457784cd09960d6410886f90df61a9c3378337046a2efc5e48b75003a0e4c5b241ef808e2d3c10e80291726133c26581ad162e02c412f90bd0c7a19dc355820d170a08dc1108baa836704542258bd4805300a408dc56717a9023611e8272805300a45af808d00d900a60468bab099613240d98bc506c6015c08d8bd111b608e45c28b7500521a3409881ad16562c5c14382610cd900a601484cb0992014407a8b7b0d5d06ce0678133011a2eac5e0804506aa06cc728803d170a087411c803917a22dd410880290e021b8402a878d01662c0c5838b1683670d5409984cd09960d6c5e88bbf04221be4353833707de083c5e6408d97822bbc26684cb026a08f4146833d1c4a2f441b18bbf011a2d7c0238b4f09aa21840d68b16811b08f419e8345099e133426584c9011a2cac09883ef005e0cdc141829b0d522dd4337822b03e902365e28bc1092a02f426684cb011a2c0c0d98b1707520cd20d9c1ef1fe102360788bc5178212540e3808d04362c5c0d981c7056304d4398819a84370ea410d428d9782011406780c501962d7c58b8b0305622f141aa828d02d10ac626684cb179a3eec2038b4f10c20a467b48bbe851b014c0658b03018a2c5c03b80cf16be02ac09a8bc1092a0a345958bcd1ea62bbc14185a509a606d48448b4e851b2bbc26684cb02620fbc01785a5052210045df83370c824362139c36101a60cf212cc50117a109561a881f8846b133c264828703e908865e882118996132411883590a0107e626684c907ba0c6a0f7c1b91799069e1b2900a823708d402b40f588122efc01d804500a20d34881406d85f22eaa02fc0bd01762f045c982350591014626684cb07de10245df834d066d013e1128bd0808b01145af811f167a0494595812b175604b45e2811b15de017a022c045008e2cf408e81731655011e0d3806c808b2d3c0a38b2b023a2cf40948bc501b6011c02284cf099a07bc58180c9009e1be4309807b162e06b407a404f97a2014402781f38996132428041ef969e051c5958bd101b6011c0228051009e133c26684cb099201e430a86fb0a01076e03c817d830e2c0a0a4c173169d051e0c58bc881eb029400b8e5e81e705bc0be409d813a15cc07980f5028e273455a8e27127d051e07980f51e220dbc07983c90992173c70986dd12aa14e438e89a881eb03d449f87230d723c2a07ac7230d723c2c395867f139a45944c740f38fca08844e8409d813a076c2ce84c90b9e07cc3f283c903de20043ff8939149614e40f88271048a09cc0a48f191ee2096411780f304aa024c07a8633051a208c33b86890d0a051c775866709c20c3c30b862b056e096c108414984e207c42ce867d0cfe1a1c39582890572389c54f860b1c3103ce122827103e214e41e4859d0c4e186c3198675062603cc1c582590cfa19ec352868703f2390c14482cb02920ac4172821109c218b41878612842313bc108438b84aa024a189c24504e207c429c859d10461d940a4809284e70f241ac83530775095603c8373077907be0f987e503b61fe40f987e5062a14dc1b6809d03b616743c2878904aa07bc4aa425583e6) (ReplayFast.packedGroup 6 0x3643ea8cc31a32368409582bb0209015e6d082311b8d015601d80519ed236ba026c04d094a36d4027c3571b8d01360a1843b080a36bc1a68dc6808f06a467282b50b6a19e43ca40038006371a022c18b1b81000e350863f1b6a30b405c80430006353402280471b76326c8648cc301c205cc6728079009a36b41ad8daf222231840d68f58809b18d48764003985a36d4021804d00060a6c105404d8c6a36d461680b90086013c1b18dad070e0132027cdaf17b6010c1b3804f19360a4c28784e30f0d013e6dd8db5185a02e4012812911ba35b46e0804f02f23392027c63f2222479c630404da1d63394025c1791b81000e35080b919360d141af835b1b7636b48f08129070e0c7418b84d9000642fc72b82251ad9011e35080b900860d1406780451b7604a4864872f0f32330c01c8daf067235b2022c34506be0d8c6d78dad06020e1c8d8403586960d446d783031b5900be6889004805308e402b401d86ca12ec3f1400f8096011c5e28051001e2cf401a8b2b01b200bc00e8bbb09260fb4327865500522c0c89d805506962efa014c045001e2cf401a8b2b01b200a40178037099e133430a807900ee2d3c7698b16808b012c2498047178a003c59e8051006a2cac06c83ed0c9a197c32a804503a62d7c0e6804d00a9012e0078b3d006a2cac06c8047178a01441f6864f099a133c0078b3d006a2cac06c8029006e185400e8bbb005e0d8442d8b0300ee2f2458b83932265011e023802f094a2f32023c035005e013c0258b17008e00745dd8c090131013e00e8bbb005e31941c98bc880971334267800f167a00d459580d9005200dc0238b0300ee1854327863b0c26012c5df802f008a013c38590a924420cbc3c18207170a3a645ba806504522e4c0248baa809f003c59e8035165603640148037008e013c581404b803a2eec025802e809f02b403b807e808f00745dd802f21fe006c017801d223e2eea01ac01d177600bc1b08047027a00d45818395019a435c01e4035806a00745dd802f17a20d345df804ba26a2f2201ac04b0052003c59e8037008a013c33a8035172602dc31286e117a2012c0f94035808e04f400e8bbb005e0d840078b3d0996012406982c91ca208e401a404f8096132c26486f904b1012e023813d005e087416480aa808f00bc00e8bbb001e2cf45e28051179244d45df834b008e062c3588b5f0caa3bb40274029804e00940148b2a805f012c5af802f178a2f542df806c809700745dd802f178a0d8c5e0800f167a00dc02284cf099a05040258b4f01be03045818025017201e430a86130c5e017c58b80c3007a0874311834921d644f45df405f801e2cf406f805e8183063c5e4404b803a2eec0178bc506c6012c1f787e3094e2f32025c00f167a05cc59580d9004e00dc26784cd0e16193c30a8175160601dc8cc8b16805f00bc5af804b1656003c59e80c101be0522060c02f16be012c5958051018205cc0ed8b4e8183003c59e8037099e13341f6864f0c2a00940be405f816600745dd800f167a00dc02284cf099a185403f864f0752041c2398bbe809700745dd800f167a012c02f407f899e13347a3405f979a003c59e80d9004e00dc26784cd0e16193c30a8bc9031e2c0c03b8079162e1df45a7402f978202f424a802f1656003c59e8045039a197c32680510e1501560228b4080a300745dd800f167a012e1f783f5052100be5e08495017a0d5400e8bbb001e2cf402281cd0cbe1a9c0238bbf21e60e047b483ef1da23bec0178b4e808f133426583f5066d007626684c9003a011c5e2835104aa0c64595804b008e2f1400e8bc904aa2cac0078b3d099605fc5a780df031601445df80d500a90146867902700a1015600e8047178a095459584cd09920d4418c83811792062c5af800f167a05fc5a780df005600dc02284cf0d060d744718b1707862c0c13d807b01a618543098b930c76188c3178fed04ca4882023c01d099a132402a8bc100be2d7c068804706320e043f98bc880bf017c5d585bf17a9017e02a8bc105fa046c5c94055899a132400e834f06320e1c5818bc900aa063c5af405597a202f4264802b0616003c59e8037008a132c88e8225045e08ac5c28b9300fe2dd2027c17f169d012e5e0838700532c0c0ca8bc8803b011c00e8b5f0d3619340078b3d00522f140258b2b027a015405d80bd00be013c5c98bc1170a2d3c0248297175502ae0328b9280ab003c59e8037008a1a5c01580550d3a2f44156822b170a3a645ba404b80561a5c0148bc50d361934055801d16be1a5c32586a30ce6003c59e804b017602d405e8b9316062f0402487d517560a0c5e48235072e14745ba40ab801e2cf401b804500aa003c59e90a9056a2e1474c8bd104562dd2032c22f17a100a600e8b5f0d2e192c0078b3d00522cac06c83dd22b101461fa8cac809f02d4017c17b160500a6015869b00522d3c0bf8bc88053003c59e8037099e133406f861300ea01ec03c8b1716060304053401d8d3600ac017801d178a0f740148b2a803b011c34b869b0056003c59e8037008a133c266801d0156033c06180c900aa2e4c58b8b03009e08b41138077170a2eac5ba861300ca0364595401d8d3600ac5e6801d02ad011e1a98bd0806b2e145d58ded16e900be34b864b001e2cf4017900d165500be34d802b0053003c59e8037099e)))) (q (q (ReplayFast.packedGroup 6 0xab432280630afe1f5201acdc71b6a002c661802519360474013864f0ca6191401488dd0f3214cc6b68d4d1b42077c3ea82830ad9000e0c78002805302f405c80351a3100260038db50016330c0128c9b01b2047400487e307de041c329804300523f32021c00b1986009464d811d004e00dc02180011b8e02fc1ab82f08053002c66180251936047401380371b423c340148001017e08b40278e88801337040038db51a3202f46e28753000e36d40058cc3004a326c06c811d004e00dc0a18ec9009a01a41f78dc71b5e041c3298e89001208741178c61107a360a003c02506ca01146e08007038e05b40cd40079a32001c0b58d18800f0d940688141007a002c6618025193604740258049173e0c1c16b80011ada3534003804718c1012e0058cc3004a326c6d082af1e1a08e40324045809601141f78d1900a2017c0608c2c80bf0e040058cc3004a326c06c811d020e193c76580b52236024c6308075201d014602283ef0016330c0128c9b01b2047408386530c7e193c7658d19018230b405a805101323182028c07724420244133920f01a6360a022cdc5008a03446a3404586ca10ec7648dc71b42346403f80251936002c66180370462011402f8dad069a0142022cda1004a326c0058cc3006e0d4c118805e804b011401240af9ed236b2012cdc5004a09d46e040259a32035c0578ce51b82065461680251b763bfc0058cc317b603841f783f51b5e0d7419d801f06120a7c2e440e180f2002c661811f1dda3fd4327843d1d961de41c080fc804b01e405a80250016330c06f8dbb023e00dc2c1863122b62cbc86381cd07e2107c070865f21fa36b432b8385061a05340a58613087e091413b820503da0772070cdbb0016330c1f783f500a1035e6e280d7093e370206bc13d0016330c68c811f01ae37040bf819519ca30b405a8b2f039a0fbc3308745034e3b2c6d6876d1b69035e6e08d1900fe04f46e2800b1986047c5ed817f00d233946d780e108761d140d383451b5a36d46e380631a9a035c6d0823105fa443c6c183271859038668c800b198605fc67280df1b8a04f40348daf0836047c1f78eed0c9e194c0ca8ecb0cb21ab461680790ef242bc7fa814b070214fc21e824508e2392c8e38dad16b632b43b68edf242d035e2069028815f05fc6e040ab80fe346204fc4af1b8101fe05a80af185a2ff4630406d817a0d540af4055a3c20d84809403b8962370201ac18f1859002e6e2806d035e01fc6d080ab19ca00d425384070e86326c0938f291b5e00ec86e8db500ae01540058c2c80ab042c69a8dac806b01b40d7803500aa30b405c8db509560ec201ac035185a0156076806c806b01fc6d08dbb025e02ac672806d026606bc04f8daf081e00d48918741003e035c64d90011b6a032401783871b5a015402b862881933da48f0409f8156339403c802500fe36846dd812f00da06bc01d834b01922e4474486250c66192437080930702027c7d18c9b23c243348cf8d4d050607fc8418dc709b235b42788500813f01fc6d08dbb025e0d2c012803b01923a2432480ab19ca01b40d790051936044c1f7809e819301fc02b409f9b760d2c01d80251b4204bc7e0407f80da06bc04f807f1ad9027e11b905f1eb101fe03f8c610156339403d806d035e038427c82610192027c31e87bd1f4636ec64d8dc702520d6446b40f5985a03b60c78dc081c302c40598d831b6a12ac7f440c9844a371a055c04b00d901fe036807f1a6102366d691e10c6d01fe0368607035e2f6c09980ed09463fc48f881a3002e0a7a036cd1900fe02ac06480e11b763bfc036875321a2339407a812d09f2318417d8d83047a0234069833d1b5a371c01580f7217a18f401985db1ada08ac8218d4c81ef09848a48d6c81c33eec070821503723fc40cd40e19f76339409b8d1918c204146d780e11936049406d875305f6360c0248db5222218f432380f705063d4a082c1370192124c0558c2e819303246d790f71a3202ac3a990d119ca01fc6dd812d039a197c31c80f518c201ec0aa90db1b0635b411e905f23f903d60dc8ff104c503260648fbb19ca038464d8d19024a009c09b80ab00fe073432f86650c7243746da8dc722221f1c46e822f18c208746b68d83229220f2070c0ab0261032605581311b760d2c68c803b015601fc64d80c921a2339406d8e6123c2370468c807f1b7604b405590d119ca073432f863901c206e4630911102aa36d40468d8281c302ac043846124521242064c0571b76326c0138d19016f04b487e40ab8156101c2e440ab816e02ac67280c183063702055c0c917b6030426980b70156326c2038dbb081e36bc1a5803b1a3204b41f7807f01b6370477291e10736169421586d30b46371c0ff872f1a9903265ed80c109a6169405b80ab1936101c6dd840f1b5e0d2c01d8d1900fe3bfc6e083970306371c67280db0192000411792111eb244048f040c99b8e326c046851d23c20dc46a640c1816e101c6dd840f1b5e0d2c68c83ef00fe11ec0af8dc11dfe3d8c0b640b78156326c2038dbb081e36bc1a58d1907de01fc05b81b519ca057c06d82fb1dfe360c04691e10d9d02de15880ab88162f6c070829f0ea501fe05a80af185a4424630403586aa00d48008db480db0d646e3406585ee000202fcd191b4204ac01386230c8a186c32681371986) (q (ReplayFast.packedGroup 6 0x354029869f0c2201340c6810d0926004c62c803b009e452c2768a4706b20d4c6ec4053806e30f2027c0d518b21a7c2498de901de381c8f28ec2807743cc0218de909b2121428240138d3e34846828d0918960d6405891051d860f9487986cc801b1844292818d021a124c09d8053009a0f041df81cb060e0c445cf8293043a08ec06a8389026248fc779833f09d6452c030804f0202038c021801700aa00ec2488e0f0bea156c0a88c07001a004c09c85ff120d015609d861100a601341e083bf060e040400b80e3021a04c405381ba80a706340c38611021a04c4292818b03a606241498f1b053e1e1c00f8017065200ec65f80371a9236fc6db8c291b56317c09180ad01f500ee30881d501490036603801300a6003460a807d183d0036603805300aa003401d4055995e01f4683403b980e00ec1288d7d00fa33da01dc34d04d2024401d863300fa1aac21a850280a7306c67a8d03189233f4006825104ba09a2009cc7f0026014c1ac80b680a730c46628d531b123a5c6734013869a004c87e404f82760c4407184e708b500be30684b1010a127c89784af083618440c6810d08c200bc56e8ac5153e2b3c1e48ead1eb61b6c57586cb209e2ad427a8aec805f04340c68611083610e421b849f095e12c4042846100a600bc02b80550add00be20d8fe30b5e00bc08487331d5a1b6c36583f9065a44a456184fd154500be2b78055009e2a5c5488937130e132429c8555048600bc5434055867e08e441e81c2809f16bc20d91c7009e156436482ed1349013e1a0804f00aa3d6c18a8ef91551015602a8ad480af2b1c2188ab71eb62b3202ac4fd1561014e2588085095e106c308818d021a23bc46888e911f216bc38c8f5b0db6241c365904f1db639c2028c6b708b9013e56c8ae71eb62a6a026c4c704ea1312025c5af079638f439185e30a0e14247b2404784e2040a022c2e1000500fe223803e808747342b7403b987632ba01ac5d9057d00be2e7875e8053149c0ae40258bb20442007c5450739002e2c385c28013067414c81a08007000c0558dc5001631840d891070011002e00180ad01e900260018c2d01723ccc6da4003801236ec0058cc3004a326c06c800f005e31840148db51dfe3704001841d02f2063c6728c2d07da193c3298ecb0c7e14441d790e48007002c66180251936036408e80f9001236ec0058cc3005236d41aa80251936047401380370c923a2402b800b198600dc0128c9b004e04740048dbb005236d41aa86491d12003c6e08eff000600041178dc68053371401d8daf005e318400784930016330c0128c9b01b200d40148d1922b23ffc6e0864311c618e461682e9244100a60078493006a00ec6d7835d001236ec0058cc3004a326c08e803701a20f0c1c0802907de10847b4833b1b5a0bfc28b80451ab900a60078493005100ee0078493001236ec0058cc307ea3714014c029006b0eb40048dbb004a326c8f083dd06c2216c6e08393078620ac0688e4b1cce066a017cdc5001e00246dd80251936002c661802f084210947fc402f801e00240178daf006a36d477f81b1018600246dd800b1986009464d91f11fe2006c03a8c2d011a00ec021821d008b015c09f803c8087009c8a390f88077030c00784931efd00d60048dbb0016330c1fa80c7092600240128c9b0016330c6e080551ff100be00784930012009464d800b198600bc01a8eff018e0d741e18dc1072647847fc4035836202a2017c493001236ec0058cc3004a326c06c811d07de10747b48dad01f2192431a86a1005e36d477f9107036247c4616807521d900be063835d21ea0f0c17f8381062d003e0048dbb005e36bc1a580251936003c0058cc301b21c4a017c0091b76009464d800f005237048f0800b198643cc1c08393073636d46168355005e00d4672803b0c66446c8cc8c60807700246dd800b1986009464d811d0ee100d606c90eb1d8a0fb2017c025001200a48f08dbb1b8243cc1c98db500da3462014c00b198600947fc8c9a801f00246dd800b1986009464d80d9023a00dc1f783f51b5e003c07c8649005242fc05740298016330c0128c9b01b2047400780f90c961b540048dbb00a610b2007c0091b76002c66183f51b5e0fbc01280c88013002c66180251936036408e8bd9001e001c24980091a3201fc0148e61039a197c330864d0c8a1c2c85487d5078e167c13782bd20c21a14144822b1b8d00a600380091a3201fc249800b1986009464d811d004e00dc87e804f013e36d2004c03b000f371400380090016330c0128c9b1ff23ffc1f78dc118320ba4171815902c5001e00480071b6a106c0058cc3004a326c67280291a32020c7fc8fff0c8616dc31c8657005e318468c84f71fb21d4a017c0bd22221dcc5298fde805300240038db5083633940058cc3004a326c06c811d01f23ffc32186390cae00bc0d88c6100f600a41778e82805f002c66180251936036408e80f90c86195c7fc83ef19ca021c01781a31fe231848538772805f002c66180251936036408e80f90c86195c7fc81c7031e126461686e5005e01e474683830dfe0532014c0b3217900260038db50016330c0128c9b001201c41a2836306be36b46d783db07c2370401a870b21520fdc0148dc71b5e36b40058cc3004a326c08e8bd9001e010c6b6904300c63532021c11d004e) (ReplayFast.packedGroup 6 0x114302889705d62202022c0450c22021a020c0412456080416c837b06fa0a0401140458b7e018459d804480c3124c302848f0541017602e88c303a212546588d8e80bb3a24311865d1d96053c29a8495182e337466f8251012100fe2c9803e80b733646424047806e324406f81530cb61974313872f045e323c69d8d3d07ba011a01fc05b02ca00fc29182d500b500fe01f805b8c0a0c8201fc6110abe158c037805b00ce01742eb83a502de0c941258249007e3d9c1e1405d8c0a42e401685d70ac6157c02d83a50ace0ae412582491e6615b40f2833f02e2229401183d30a3609b443f889110de2dc444a405b80de18441bb80670785015e1b78e270e561c8c91984e4808b0bb48ba403d921e00f41768928807b00f49118870807b247c0168921124e09f4126803d0b2a15c449189bf10e1010e022802d8ae6015c0168601008609f42ea87b910e6010c43a8057008617bc5808876805b010c01685ef128e015c301894104fa3d5c3dc8b010861015e0328043005a015c2f682dd00e624aa02bc0430bde13ac2378aff00c2015a021c04300b64384104405b805a010c1738b1b00ca2962021c57300ba00b458d860b0bde150c8fa8061008617b402d89bb113a274c2ea82e713b1016e2d0805b00c60f44047843080c717bc87082e715ad016e2d085ef0ba62904536831503e2016c6a8405d95fe017403b80790ff2018a03cc07700ba01ec031c06300f101ee1e48ead0db61b1436e86f70d6a17d42cd8315118246742858af708ea13ca03cc2eb00a501de02e802d00ee01e43008b0100c627542ea88a080f3018c03e407780ba1fe48708b1b00c6014c1718a7e80bb00b40328430805b017401690e100f20a0c04e807680f30a0c03c90e10ae6018c54c4079a1c211d403b85cf1dba1b6c141806315d22c6c53f827102062b02016caff00f215cc016805d00ee11d4031807a80fb02744f0407b883a01ec4e285b309fa270a03dc41d1eb6277c3e189ca80f32bfc58d89b905c626aa03bc0770bde152c7ab86011a4501de30590e100f617bc91689d90bde2a4c2f7894d15ae2c6c53983d10fc9017658d87a6808f036c53e80f8805b17bc30685a10b062bfc03b807b00fa182c58d8f1300f20edc016804712962b441e88a6a808f18342c18aff00ee01ec03e8b1b00f216843058f13076e00b423a85cd0e32017436d8a75008e2b7a016c5ef0c1a1eac48d89d713b600b44de407d8bde1834569809d15c101ee57f806280f318343f440778c1a0b7a039c2f3122901c64a2893f129218844a9406d889a0aca034c1370a19016e02d81e280cb182c2f685a1011d018e275846f00c318342f6860b1e563c6c018902506c622a202fc5cd1c363e5c333405d8b421d1a02dc2030d6d010e1958fd50085015e3dc809d1299014e01e8a3300a6287402b8a350ab6180c2fc88ac80af22b401e8a3300a6287482c8a230c1611d47ab8a3113fa1c2450a403d80ae28d40298a1d021a00f202bc8ad00a6488c50e403d807a28aa029c0571466014c02d803d1469016e50a80571466165c029841d115a282479f89fd23a2288c126857080af11d451885b3099613ac305854323ea119c2378b1b142a26bc51189fd13de167c138866a80a728ac456805308fa28d4504847714ce288a029ca2b00a6288c456805706d628d202bc0570c1a28ca02bce2f1429014e51588ad08c2473c8ca8a0913fa16142f58a77146628d40298f34807b282401e8a23049a3a4a01eca0905ce27bc24985f502ca014c02b89fd007a0ed202bcf35143a091c45640538b2e285201ec15b06ee11941d58f87142a282450e83c50b2e154c2d7841d009a0f8c02d85452319009e08e80268027004c015c2c301fe2ca2009c0130582014c2d285c68027014c13c85a50bb2004c02e807309660e841e7819f0bb2058402f85c08027414c02b912f0396067c2f6805304f200ac81f801305a500ae02b912f0396067c2f6805304f20cc4015833f08e2039c7aa88430a4214a46a587b923de355a015c0570056067c14d8063007a0d847958061247e3d52031c0d1019a05640cd402b80ae44bc0e58053165200ac06880e702fe3ea2015c27905462ca402b912f0396067c029803d06c217247958061207e00ac16940618bb20cc40fe80210032078402fc37f0301015e0e582790b4a176402a816707410156870848680a709e40298d01009216fc91f8e5c80a704f41b285a51cba4204125836908760f0425c84e9247d009e01b80271e4d013e0bb82d8809b1b0c3628e1b0e523dca01dc611001a1722015c17f01cd004e073816508e10036308879d0c22004c09f81d3001a0634086806f1ea643a416b8fd10ade3bcc19f84b509560d048e68ddd1bde333c6518e051aae1eba009c611009a0f041df83070b261844026838901aa00340868013228600ac0dc905c80571844015818d09261a7c652804f1a4234246938cb5045e03647718d1b00762ff4051404f8c22381c308804d075a063424981f701b6428c0278cd11b2e377c05d90f31da20fd46f8404f86b2013c65d8d850e2643cc1fa8d8a809f08bc05d803b1bc1004e308923f001a0354015804f002500ae0c68027005601848a78c9c809f18441c4810d21a2417409a836b022a03ac16c8320802703543088e0f01aa004c117822b044a34fc74c8d628027))) (q (ReplayFast.packedGroup 6 0x3acc06e88be80c7020c2cb852a80c3438416390b8806746fc00ec069083600ec03190e100661ca4343801d00da256c4b580790b323fac137823f00c101b64128e9105d6258200ec06d00c600cc394868700c6438400e895b12d6166403b401d80f60074232872d0c3e2594175895f1c762582034c06321c201a44ad896b00fe0232034c89f00c601a4047809112ca3e04713409185d600f2047c07b00db4384036408da1c2245a03dc06321c201ec4ad896b00ff166471387290d0e01de7f581eb067e01da03dc89f05f2018c0ac8e270e46386c17d82eb245601ec7798ea912cd01ee74c8e6304260cfc11b805303e234da03cc95b057625aa03bc9a703e2256a034c159092618440e9818d001a33bc7038d2900d202346d4812b014231d406280a71db2462a034c4370c22019c0e482fb000101961a38f5480c7018c870807680c7018c04785af00ca024403f8a6f00f1019600e8063011e01a403d80791e5a299c39d80910c3e1194032897b00fd01a60c6806500d202441e58ead0dbe1cec04c406988c201a204ccf2d00f1018e087806300ed01d60e9807480570b6c015407588ee056c0e0405985f63e0a023c5ab013a28d417489a68083161c26b82a4801b074c006401d82de0102003d23d000e12f48af4007808e00742df8031000d011e2df856f019e3f540e4400d805e0352005c18d0c22000c006800b21c2162a006c1910109002e00584390075002e308800d001634a43088da90256023401d8e0f0462011c1e080cb018a37fc6198c7506ae05a2023c43700ea063430880591ca208e46bd833f1ab600e48e38de109b603ec4738891016a165c8c7400b8c22002c01d90e102d6011c85c408d8c2236a400082fd0ff634a2006c611031a00342de843700ba471c046856f097648ea046c2c5059e15ea041c08d05d2020a049c10d0126025603e87230d720bb4444888d1e16221a049d0b700fa1cac39186931c36021c81b8ea905da224c44388850aa63cec045c32d225101f67cc86fd10e90096724802480eb01bc03e818d00e901a60e986110a4a043423b815b232a075c26084c30b0a006403483c11cdd01f603781d300fa04340c68611010a017412687b90bc61c8c70d808b128e10c423b815b060a3d2c4a0408b9e5a0bb4489407d9d22022c3918e1b00fa155473f810d1275022e78887b90c22017203ec10d0096245203ac36b021a251449c89491d3a1ca4362803b08363e241858315109d009e2d1802680df01bc870887c80df0bb4437406d807a0ba4175891680232ca4160801080c70bac03e40618b56018401e8053013a0bb444f8b7100f9018617482eb122e01dc4ad89a705762dc2026c597009a0f9a02ec5a3031a1494795833f1e360d8c2e1831f1ef60a3a027ce8d0c3a1f4a023c347009e0b4201fc9e7007e292c17a8162807f22cc01f89bf148100fe031922308620f2c51e8e130dbe1cb413e8f111489009e2e380090b810096812826a8037036c53e919e802316441eb91370551002630280090022111c01f801a8023006c01285bb0bae07642598005002206fc00d8025004e0b6c12b402582b6059401340098c22004400d85bb0b7e181401280090516011c0ad90b8808f085c00c84591d1606741c891810e49002600d828b001100962eb829901ca0a7c1e680e6801316ec00d80110bae009c240815b001200143e5400982b60022011c47705290046308801b002200941618eb70a5e1c92008c01b004a008c008828b0af9004600d80210bae00640088025089e06440234023804a008c0c88179008d016e01a816704ad011e00d8f9f004f181485c402380360094011849b0af9008e012801b004e085c16187a1012a0f541e984510046022c2be4027895a085a012c05b004e148400d82c10506175c2dd815b0322073c0c5818f06f20d14002804703b20d0c15481e11f4a401c91e8024808f016c023801a80b7009c2989127037a056c22c84830641009e013805b06ea181400d802700b6459c2eb82950032004422982ab05860b048158377060a149c2df805d097e03441e1914500c20a6414d821903d101867aa88d513d1017691e872480b7120c0d5802700820c82013c01b004e011e2418447007f126c1904027803601b401f801b00da011c0139162808f175c2b08120807f175c0c040278b76006c0c885d703160f3400282c10506073c0c78345004b33046158dc3193236046d980b9045e009a00dc02500c206f400d40339f3a3e644ac401b8b7601842eb8025007e146c123800502b6010407981910376006c2b085650a31006e2eb802500c200fc0ad851b00820b340798449030216fc7b385bb00de09fc3cd833f065622d40cc819716b2091c002819103761a7c03382c7087a3044053801b00ea0cec89481e718fe00cc02d80470eea0744115821f1ac9016e63f869f19e6186c3268657029e016c6544047982222d45ac869f00b900ce63f8c11116a2d6434f804700ba00ca023c69f19f632ac0238cd680671dd40e681d10cc634b40198d40805b00b48b84091805a266a047c02d132d02360168894810700b4457407f805a264a03ec02d12d101ee016899e80f300b44c64077805a26a2039c02d153d0196016898680c700b45244061805a0b8401f404580ce01bc1e14025805a00fc17085bb008a04d4012404582ca) (q (ReplayFast.packedGroup 6 0x1e400b800500063e3c01f4005800200140c6803e800b00140258578800b3ef439186b906da1bfc0064003831a0006003800b000600b400780050b2e3e6439587290cfe1b14365800100c210741e38fcf1d660c2c795805300120a0c8d083fd07f6022c03a400980d600f48b2806880030014001800100120ba400e4009805a003c7cc87290d8a165c2e5800905c60f1c759804f10420c2c795803a800300140018001237e0026171806680030004016800f1f321ca4362859705c63f3c75985b701e20c2c795800902b20b6c5bc803500b60042004c001001e00b47cc87290d8a165c759830b1e563f3c07883c705061cb430f87230d7200ec7a4885d007e09b4004800f00f21bfc8498015003500262a285d7001211941bb82a70dc60714040400580da0b8c01282e90065000e00280790006002c01683a3003a01ec2f0872b0e4619fc35c80290a7a463c40b824f03d6411419f8044800700b4002807900063c7c037400580160eac8d3803f000a004c7958c1d004d004e0168fbd0e561ad4007806f0006481c01d82e300a50016123800a8007018c17180648003002c00f8013000a000c00f839f001612040ad8017001e000401f8fbd0e561c8c39686931c36187c14e803705c6018c033897b0049000623280011c61007e02180050006002c2408021003e00fa010c4650002438a00fc00b006600140018481002e003c1c0802f003e3cac0158021230e1d8a00fc01f00461c8a017c00b000a000c2408ef30072172472484630099008e176802300e100ae00280030016120419f871f204a07ea011c2430a76172c0398705005e01745848022800700ac001804100621e74021402b8016000c16d82c700b2014400b807901d201dc017802b00ae1ee2000c29300021ada020c055000900a601480491e160102022c05f00ee00ba00fc3ff0dcd005e003802c800b002c00b8013001e007c002856b1c1a01f402283931e56001c0234045802e002c009800f003e0014022856a80fb002c00b8013001e007c002856b239e011602285c880f7438420c4037a1c200da023d0e1008d01e687085aa80e343840384077a1c2027203ad0e1034900b6870802c80e74384643406fa1c21f92036d0e1143501ae87089b480d343844b54067a1c229a2032d0e1141d018e8708a5680c3438450f405fa1c22aaa02ed0e11399013e87089c08093438449f4041a1c2253201dd0e114fd00be8708ab2805743844f04029a1c22512012d0e114c5008e8708aa4801b438455c4005800a008c0068016804700c40014005801638348e7815b004a1fcc0148005004500a68d38433005100960358e490052469a00fce0d0322000a00bd0e10641003e00590e1001e26841738058801f0ba417690e1145d001e02f800a800b16fc000c0010ade00140178e491d7d0016000856f0d76005c007803f1fba15ea000c0170a4a16f40a1800706ca069c024843b0002124c0e582c1046e08ec7078de11a52001426b802b19220d4c64191bc802f050c1b1843b031a01748e3400d801600340128016801b18440064017a1c2005c1b183651e56148c7aa805f008d005e00b80550fc631aa00bc5bf0286013a006c1d302b2003400f8131007606740c691ad002e215404d856e803f074c006801302b201840ea83c100ce01041a3801e8083067406591de803f063401f85d9008245dc168801f0326461c2bd406183a600340c6801302b201847f380a7033a005c8bb803a80c3074c0ac81ba80bf01443d340598066058a01fc03f0b124384039403fa1c2162401f89c71272389c395867f0b1243844c4803f12720e640308184807f017c01f91d721c2162402c4061847e205a02fc2c721c217ca02cca930e663c7c544401380260192028c2ed0065013e04b843a806f280451c8a1f0e1a283a011c6bb00a1006600c84770015006601b801908c21844261401988c2002c0118019201e01d201cc067008a00e2026cef30073476c2b7403783a6002a015c039006e32e2009c2db0025002e030800b009e42da005c06100da020c00580870056226444d8f99078e10742d78729009a1b2c1fe82eb2341013e030806d00d2438401580630106002c043807700fa1cac394867f0d8a01bc027853d1e560cfc18581eb102e2224759888a809f020c03e87230e521b14395867f00de09340278b110b5e144c2aa8889078e3f3c02c805f050a094a03bc16507690186036806921c200ac03180830016021c03088c511d623c47cc841d0e521b14759830b02ca3cac484912d076a234a036d0e10106024c45890e10106024c174889680d34384041807d0e461ae404480950105013e041843111da2c24470402b80c200ac87090b7118900ae041800b05b6000c30282db0026021c03482790bb2013c2d2802b077236f41d3848a805700ac75b82db0026148c7d540698516013e03491d7010601a402790e100fa024c47582230e4616ac1e481450d721102034c04f21c2018404180931189013e0418069009e11ac03682db000612dc042406d80c2020c45d81b7007d013e034828300c2020c043806d117222ec02786e5002a01f445b87290e46165c36286b91f9e424c37f801b86e6006a036c2db0006438424580131f5205fc0bc852d0b7e21ea034c46108ca021c8eb808300fa1ca43628061117200fc45b85971e92) (ReplayFast.packedGroup 0 0x400c8001021a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23032 : (runProg 6 (evenMask 217) (s23032,get4 s23032 0) p23032).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h31 h32 h46 h47 h64 h78 h86 h87 h91 h96 h103 h106 h116 h120 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u95 := (R u31 Z1553 31)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s23032 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4511,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z915 u86 86),(R Z5453 u91 91),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2217,(R (R Z6690 u46 46) u47 47),Z2217,Z2217⟩,⟨(R u124 Z3291 124),(R (R Z7840 u47 47) u116 116),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4922 u15 15) u87 87) u91 91),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u121 Z1280 121),Z5579,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2440,Z7048,Z2440,Z2440⟩,Z3534⟩,⟨⟨(R Z490 u106 106),(R Z5040 u15 15),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u1 Z1663 1),Z5986,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2690 u60 60),(R Z7421 u116 116),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3799⟩,⟨⟨(R u78 Z686 78),(R (R Z5248 u87 87) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1924,(R Z6386 u46 46),Z1924,Z1924⟩,⟨(R u121 Z2931 121),(R (R Z7649 u30 30) u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z4181 u86 86)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4564 u106 106),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z976 4),(R Z5481 u91 91),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2247,(R Z6789 u46 46),Z2247,Z2247⟩,Z3341⟩,⟨⟨(R Z303 u15 15),(R Z4946 u15 15),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1331,(R (R Z5711 u103 103) u106 106),Z1331,Z1331⟩,⟨Z2482,(R Z7160 u47 47),Z2482,Z2482⟩,Z3637⟩,⟨⟨(R u4 Z554 4),(R (R Z5093 u86 86) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1750,(R Z6100 u64 64),Z1750,Z1750⟩,⟨(R u117 Z2741 117),(R Z7479 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3868⟩,⟨⟨(R u78 Z702 78),(R Z5297 u87 87),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1973,(R Z6482 u47 47),Z1973,Z1973⟩,⟨(R u124 (R u121 Z2973 121) 124),(R (R Z7696 u30 30) u64 64),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,(R Z4250 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4624,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1023,Z5524,Z1023,Z1023⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z6916 u64 64),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3390⟩,⟨⟨(R u68 Z361 68),(R Z4974 u15 15),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u124 Z1435 124),(R Z5778 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2503,(R (R Z7254 u30 30) u47 47),Z2503,Z2503⟩,Z3692⟩,⟨⟨(R u68 Z590 68),(R (R Z5148 u86 86) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1816 u103 103),Z6202,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7510 u116 116),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,(R Z3934 u106 106)⟩,⟨⟨(R Z755 u95 95),Z5339,(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u120 Z2076 120),(R Z6545 u30 30),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u124 (R (R Z3099 u116 116) u123 123) 124),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u124 (R (R Z3099 u116 116) u123 123) 124),(R u124 (R (R Z3099 u116 116) u123 123) 124)⟩,Z4312⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4690,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u31 Z1146 31),(R Z5549 u106 106),(R u31 Z1146 31),(R u31 Z1146 31)⟩,⟨(R u78 Z2378 78),(R (R Z7000 u30 30) u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,Z3470⟩,⟨⟨(R u65 Z415 65),(R (R Z5012 u15 15) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5842,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2585,Z7338,Z2585,Z2585⟩,Z3756⟩,⟨⟨(R u78 Z633 78),(R (R (R Z5211 u87 87) u91 91) u103 103),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u68 Z1857 68),(R Z6310 u30 30),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u120 Z2894 120),Z7573,(R u120 Z2894 120),(R u120 Z2894 120)⟩,(R Z4098 u15 15)⟩,⟨⟨(R u65 Z843 65),Z5407,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2156,Z6610,Z2156,Z2156⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7814 u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩,(R Z4384 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4520 u103 103),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R (R Z5458 u91 91) u103 103),Z935,Z935⟩,⟨Z2224,Z6719,Z2224,Z2224⟩,⟨(R u120 Z3298 120),(R (R Z7847 u47 47) u64 64),(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1310 u30 30),(R Z5662 u103 103),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R Z2449 u103 103),Z7076,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3568⟩,⟨⟨Z517,(R Z5046 u15 15),Z517,Z517⟩,⟨(R u65 Z1700 65),Z6002,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2724 53),(R Z7430 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3808⟩,⟨⟨(R u78 Z690 78),(R Z5257 u87 87),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1940,Z6422,Z1940,Z1940⟩,⟨(R u121 Z2939 121),Z7668,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4187 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4572 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z984 4),(R Z5487 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2266 u60 60),(R (R Z6844 u30 30) u46 46),(R Z2266 u60 60),(R Z2266 u60 60)⟩,Z3355⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R (R Z4958 u15 15) u91 91),(R (R Z332 u87 87) u103 103),(R (R Z332 u87 87) u103 103)⟩,⟨Z1339,(R Z5730 u103 103),Z1339,Z1339⟩,⟨Z2488,Z7173,Z2488,Z2488⟩,Z3644⟩,⟨⟨(R u4 Z561 4),(R (R Z5101 u86 86) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1763 u106 106),Z6122,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2745 117),(R (R Z7485 u46 46) u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3876⟩,⟨⟨Z733,(R Z5312 u87 87),Z733,Z733⟩,⟨Z1984,(R Z6492 u64 64),Z1984,Z1984⟩,⟨(R u121 Z2979 121),(R (R Z7729 u46 46) u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩,Z4281⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4644,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),Z5530,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2323,Z6939,Z2323,Z2323⟩,Z3417⟩,⟨⟨(R u68 Z371 68),(R (R Z4992 u15 15) u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u31 Z1459 31),Z5795,(R u31 Z1459 31),(R u31 Z1459 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7275 u47 47),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3716⟩,⟨⟨Z619,(R Z5164 u86 86),Z619,Z619⟩,⟨(R u4 Z1825 4),(R Z6218 u46 46),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2785 117),(R (R Z7527 u30 30) u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3970⟩,⟨⟨(R u32 Z777 32),(R Z5366 u103 103),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u57 Z2089 57),(R (R Z6553 u30 30) u46 46),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u124 (R (R Z3103 u116 116) u123 123) 124),Z7797,(R u124 (R (R Z3103 u116 116) u123 123) 124),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩,(R Z4336 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4708,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z1205 u56 56),Z5558,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2388,(R Z7021 u64 64),Z2388,Z2388⟩,Z3481⟩,⟨⟨(R u65 Z424 65),(R (R Z5019 u15 15) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 (R u31 Z1558 31) 32),Z5856,(R u32 (R u31 Z1558 31) 32),(R u32 (R u31 Z1558 31) 32)⟩,⟨(R Z2609 u116 116),(R Z7379 u46 46),(R Z2609 u116 116),(R Z2609 u116 116)⟩,Z3762⟩,⟨⟨Z638,(R (R Z5220 u87 87) u91 91),Z638,Z638⟩,⟨Z1871,Z6330,Z1871,Z1871⟩,⟨(R u120 (R Z2906 u116 116) 120),(R Z7587 u64 64),(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩,(R Z4116 u15 15)⟩,⟨⟨Z859,(R (R Z5421 u91 91) u106 106),Z859,Z859⟩,⟨Z2160,(R Z6626 u64 64),Z2160,Z2160⟩,⟨Z3200,(R Z7821 u116 116),Z3200,Z3200⟩,Z4393⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4545 u103 103),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R (R Z5465 u91 91) u106 106),Z942,Z942⟩,⟨(R Z2236 u123 123),Z6734,(R Z2236 u123 123),(R Z2236 u123 123)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨(R Z249 u14 14),(R (R Z4931 u15 15) u87 87),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1317,Z5685,Z1317,Z1317⟩,⟨(R Z2453 u103 103),Z7087,(R Z2453 u103 103),(R Z2453 u103 103)⟩,Z3585⟩,⟨⟨(R Z540 u91 91),(R (R Z5059 u86 86) u87 87),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1723,(R Z6018 u47 47),Z1723,Z1723⟩,⟨(R u53 Z2728 53),(R Z7441 u47 47),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3835⟩,⟨⟨(R u78 Z694 78),(R (R Z5268 u87 87) u106 106),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨Z1954,(R Z6442 u116 116),Z1954,Z1954⟩,⟨(R u121 Z2944 121),(R Z7677 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4196 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4592,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z990 4),(R Z5494 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2275,Z6864,Z2275,Z2275⟩,Z3373⟩,⟨⟨(R u4 Z340 4),(R (R Z4965 u15 15) u91 91),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u31 Z1348 31),(R Z5741 u103 103),(R u31 Z1348 31),(R u31 Z1348 31)⟩,⟨Z2493,Z7191,Z2493,Z2493⟩,Z3651⟩,⟨⟨(R u68 Z574 68),(R Z5114 u86 86),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1782,Z6146,Z1782,Z1782⟩,⟨(R u117 Z2751 117),Z7495,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3880⟩,⟨⟨Z740,(R Z5322 u91 91),Z740,Z740⟩,⟨Z2039,Z6510,Z2039,Z2039⟩,⟨(R u57 Z3012 57),(R (R Z7755 u30 30) u46 46),(R u57 Z3012 57),(R u57 Z3012 57)⟩,Z4292⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4656,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1088,(R Z5535 u103 103),Z1088,Z1088⟩,⟨Z2334,(R Z6961 u30 30),Z2334,Z2334⟩,Z3425⟩,⟨⟨(R u68 Z378 68),(R Z5000 u15 15),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1495 u95 95),Z5817,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7288 u46 46) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3727⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z5182 u86 86),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u4 Z1833 4),(R Z6254 u30 30),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2818 53),(R Z7545 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,(R (R Z4064 u15 15) u91 91)⟩,⟨⟨(R u78 Z786 78),(R Z5381 u106 106),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨(R u121 Z2125 121),(R (R Z6561 u30 30) u116 116),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7803,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R Z4906 u15 15) u86 86) u91 91),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),Z5564,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2395 u106 106),(R Z7030 u64 64),(R Z2395 u106 106),(R Z2395 u106 106)⟩,Z3491⟩,⟨⟨Z440,(R Z5028 u15 15),Z440,Z440⟩,⟨(R u31 Z1566 31),Z5954,(R u31 Z1566 31),(R u31 Z1566 31)⟩,⟨Z2623,(R (R Z7396 u47 47) u64 64),Z2623,Z2623⟩,Z3780⟩,⟨⟨Z644,(R (R Z5225 u87 87) u106 106),Z644,Z644⟩,⟨(R u53 Z1888 53),(R Z6346 u64 64),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 (R Z2911 u116 116) 120),(R Z7615 u47 47),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩,(R Z4126 u86 86)⟩,⟨⟨Z882,(R Z5429 u91 91),Z882,Z882⟩,⟨Z2193,Z6654,Z2193,Z2193⟩,⟨Z3208,(R (R Z7828 u46 46) u116 116),Z3208,Z3208⟩,(R Z4476 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4552 u103 103),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R Z5471 u91 91) u106 106),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R Z2241 u123 123),Z6781,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3323⟩,⟨⟨(R u78 Z269 78),(R (R Z4942 u15 15) u106 106),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1326,Z5697,Z1326,Z1326⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7134 u30 30) u47 47),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3620⟩,⟨⟨(R Z545 u91 91),(R Z5076 u86 86),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1735,Z6070,Z1735,Z1735⟩,⟨(R u117 Z2737 117),(R (R Z7452 u30 30) u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3841⟩,⟨⟨(R u78 Z698 78),(R Z5285 u87 87),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1966,Z6466,Z1966,Z1966⟩,⟨(R u57 Z2953 57),(R (R Z7684 u46 46) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4214 u87 87) u106 106)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4613,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5502 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u124 Z2287 124),(R Z6900 u64 64),(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3382⟩,⟨⟨(R u4 Z347 4),(R Z4970 u15 15),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1394,(R Z5760 u106 106),Z1394,Z1394⟩,⟨Z2497,(R Z7226 u64 64),Z2497,Z2497⟩,Z3680⟩,⟨⟨(R u68 Z583 68),(R Z5137 u86 86),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1799,Z6182,Z1799,Z1799⟩,⟨(R u53 Z2760 53),(R Z7502 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3884⟩,⟨⟨Z749,(R Z5330 u106 106),Z749,Z749⟩,⟨(R u120 Z2068 120),(R Z6530 u64 64),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u124 Z3090 124),(R (R Z7760 u30 30) u47 47),(R u124 Z3090 124),(R u124 Z3090 124)⟩,Z4305⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4674,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1101 u30 30),(R Z5542 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2345,(R Z6978 u46 46),Z2345,Z2345⟩,Z3443⟩,⟨⟨(R u1 Z389 1),(R (R Z5005 u15 15) u103 103),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1499 u95 95),Z5830,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2560,Z7300,Z2560,Z2560⟩,Z3735⟩,⟨⟨(R u78 Z628 78),(R (R Z5198 u87 87) u106 106),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u4 Z1838 4),Z6294,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z7562 u46 46) u116 116),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,(R (R Z4084 u15 15) u106 106)⟩,⟨⟨(R u1 Z814 1),Z5396,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2140,(R (R Z6567 u30 30) u64 64),Z2140,Z2140⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7808 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R Z4366 u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4914 u15 15) u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1268 121),Z5570,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2433,(R (R Z7035 u47 47) u64 64),Z2433,Z2433⟩,Z3503⟩,⟨⟨(R Z462 u14 14),(R Z5034 u15 15),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u32 (R u31 Z1612 31) 32),Z5970,(R u32 (R u31 Z1612 31) 32),(R u32 (R u31 Z1612 31) 32)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z7407 u46 46),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,Z3793⟩,⟨⟨(R u78 Z682 78),(R Z5229 u87 87),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u117 Z1907 117),Z6370,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u57 Z2921 57),(R Z7625 u116 116),(R u57 Z2921 57),(R u57 Z2921 57)⟩,(R (R Z4150 u86 86) u106 106)⟩,⟨⟨Z905,(R Z5445 u91 91),Z905,Z905⟩,⟨(R Z2210 u47 47),(R Z6670 u64 64),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3258 u123 123),(R Z7834 u47 47),(R Z3258 u123 123),(R Z3258 u123 123)⟩,Z4489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4512,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z916 u86 86),(R (R (R Z5454 u91 91) u103 103) u106 106),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z2219,(R (R Z6694 u46 46) u116 116),Z2219,Z2219⟩,⟨(R u120 Z3292 120),(R (R Z7841 u47 47) u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4923 u15 15) u87 87),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1288,Z5580,Z1288,Z1288⟩,⟨Z2443,(R Z7052 u64 64),Z2443,Z2443⟩,Z3546⟩,⟨⟨Z493,(R Z5041 u15 15),Z493,Z493⟩,⟨(R u65 Z1689 65),(R Z5989 u30 30),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2691 u56 56) u60 60),Z7427,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3800⟩,⟨⟨(R u78 Z687 78),(R Z5249 u87 87),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1928,(R Z6394 u116 116),Z1928,Z1928⟩,⟨(R u121 Z2932 121),(R (R Z7651 u30 30) u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z4182 u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4566 u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z978 4),(R Z5482 u91 91),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2249,Z6823,Z2249,Z2249⟩,Z3351⟩,⟨⟨Z309,(R Z4947 u15 15),Z309,Z309⟩,⟨Z1336,(R (R Z5715 u103 103) u106 106),Z1336,Z1336⟩,⟨Z2484,(R (R Z7167 u46 46) u47 47),Z2484,Z2484⟩,Z3639⟩,⟨⟨(R u4 Z555 4),(R (R Z5094 u86 86) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1760 u106 106),Z6110,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2742 117),(R Z7481 u116 116),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3873⟩,⟨⟨(R u78 Z703 78),(R Z5298 u87 87),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1974,(R Z6489 u64 64),Z1974,Z1974⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z7715 u47 47),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩,(R Z4252 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4626,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1027 53),Z5525,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R (R Z2319 u46 46) u47 47),Z6917,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,Z3412⟩,⟨⟨(R u68 Z365 68),(R Z4977 u15 15),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u124 Z1436 124),(R Z5781 u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2504,(R (R Z7256 u30 30) u64 64),Z2504,Z2504⟩,Z3707⟩,⟨⟨(R u68 Z592 68),(R (R Z5149 u86 86) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1817 u103 103),Z6206,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z7511 u64 64),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,Z3938⟩,⟨⟨(R Z756 u95 95),(R Z5352 u103 103),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨(R Z2078 u103 103),(R Z6546 u30 30),(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u124 (R (R Z3100 u116 116) u123 123) 124),(R (R (R Z7766 u30 30) u47 47) u116 116),(R u124 (R (R Z3100 u116 116) u123 123) 124),(R u124 (R (R Z3100 u116 116) u123 123) 124)⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4692,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1182,(R Z5550 u106 106),Z1182,Z1182⟩,⟨Z2382,(R Z7013 u47 47),Z2382,Z2382⟩,Z3471⟩,⟨⟨(R u65 Z418 65),(R (R Z5013 u15 15) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u31 Z1554 31) 32),Z5846,(R u32 (R u31 Z1554 31) 32),(R u32 (R u31 Z1554 31) 32)⟩,⟨Z2606,(R Z7342 u64 64),Z2606,Z2606⟩,Z3758⟩,⟨⟨(R u78 Z634 78),(R (R Z5214 u87 87) u91 91),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u68 Z1859 68),Z6318,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u120 Z2899 120),(R Z7574 u46 46),(R u120 Z2899 120),(R u120 Z2899 120)⟩,(R Z4100 u15 15)⟩,⟨⟨(R u65 Z845 65),Z5411,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2157 u46 46),(R Z6614 u46 46),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7816 u47 47) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩,Z4385⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4524 u103 103),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,(R (R Z5459 u91 91) u103 103),Z938,Z938⟩,⟨Z2228,(R Z6721 u30 30),Z2228,Z2228⟩,⟨(R u124 (R u120 Z3301 120) 124),(R (R (R Z7849 u46 46) u47 47) u116 116),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨Z225,(R (R Z4928 u15 15) u87 87),Z225,Z225⟩,⟨Z1312,(R Z5666 u106 106),Z1312,Z1312⟩,⟨Z2450,Z7077,Z2450,Z2450⟩,Z3569⟩,⟨⟨(R Z518 u15 15),(R Z5049 u15 15),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1712,Z6006,Z1712,Z1712⟩,⟨(R u53 Z2725 53),(R Z7431 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3823⟩,⟨⟨(R u78 Z691 78),(R (R Z5262 u87 87) u103 103),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R Z1945 u46 46),Z6426,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2941 121),(R Z7669 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R Z4188 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4581 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z986 4),(R Z5488 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2267 u60 60),(R (R Z6845 u30 30) u47 47),(R Z2267 u60 60),(R Z2267 u60 60)⟩,Z3357⟩,⟨⟨Z334,(R (R Z4959 u15 15) u91 91),Z334,Z334⟩,⟨Z1343,(R Z5731 u103 103),Z1343,Z1343⟩,⟨Z2489,Z7188,Z2489,Z2489⟩,Z3645⟩,⟨⟨(R u4 Z563 4),(R Z5106 u86 86),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1764 u106 106),(R Z6129 u30 30),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2747 117),(R (R Z7487 u47 47) u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3877⟩,⟨⟨Z735,(R (R Z5317 u91 91) u106 106),Z735,Z735⟩,⟨(R Z1998 u47 47),(R Z6493 u30 30),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u121 Z2981 121),(R (R Z7744 u30 30) u46 46),(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4287⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4648,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),Z5531,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2325,(R Z6942 u46 46),Z2325,Z2325⟩,Z3420⟩,⟨⟨(R u68 Z372 68),(R Z4994 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R Z1472 u30 30),Z5802,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7280 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3719⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z5165 u86 86),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u4 Z1827 4),(R Z6226 u116 116),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2787 117),(R (R Z7528 u30 30) u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,(R (R Z4052 u15 15) u86 86)⟩,⟨⟨(R u32 Z778 32),(R Z5367 u103 103),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u57 Z2095 57),(R (R Z6554 u30 30) u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7799 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,(R Z4337 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4729,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),Z5559,(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R u78 Z2389 78),(R Z7024 u47 47),(R u78 Z2389 78),(R u78 Z2389 78)⟩,Z3485⟩,⟨⟨(R u65 Z427 65),(R (R Z5020 u15 15) u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u32 (R u31 Z1560 31) 32),Z5862,(R u32 (R u31 Z1560 31) 32),(R u32 (R u31 Z1560 31) 32)⟩,⟨Z2611,(R Z7384 u46 46),Z2611,Z2611⟩,Z3763⟩,⟨⟨Z639,(R (R Z5221 u87 87) u91 91),Z639,Z639⟩,⟨(R u53 Z1874 53),(R Z6334 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u120 (R Z2907 u116 116) 120),(R (R Z7595 u30 30) u116 116),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩,(R Z4118 u15 15)⟩,⟨⟨Z864,(R Z5423 u91 91),Z864,Z864⟩,⟨(R Z2161 u46 46),Z6634,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3205,(R Z7823 u46 46),Z3205,Z3205⟩,Z4418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4548 u103 103),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z5466 u91 91) u106 106),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R Z2238 u123 123),Z6742,(R Z2238 u123 123),(R Z2238 u123 123)⟩,Z3317⟩,⟨⟨(R Z250 u14 14),(R (R Z4932 u15 15) u87 87),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1319,Z5686,Z1319,Z1319⟩,⟨Z2454,(R Z7117 u64 64),Z2454,Z2454⟩,Z3589⟩,⟨⟨Z541,(R (R (R Z5062 u86 86) u87 87) u103 103),Z541,Z541⟩,⟨Z1726,(R Z6022 u116 116),Z1726,Z1726⟩,⟨(R u53 Z2729 53),(R Z7443 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3837⟩,⟨⟨(R u78 Z695 78),(R (R Z5275 u87 87) u106 106),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1961,(R Z6453 u30 30),Z1961,Z1961⟩,⟨(R (R u121 Z2945 121) u123 123),(R Z7680 u116 116),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩,(R Z4200 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4596,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R Z5497 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u124 Z2276 124),(R (R Z6880 u46 46) u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,Z3375⟩,⟨⟨(R u4 Z341 4),(R Z4967 u15 15),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1349,(R Z5742 u103 103),Z1349,Z1349⟩,⟨Z2494,Z7197,Z2494,Z2494⟩,Z3671⟩,⟨⟨(R u68 Z577 68),(R Z5130 u86 86),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1787,Z6150,Z1787,Z1787⟩,⟨(R u117 Z2752 117),(R Z7499 u116 116),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3881⟩,⟨⟨Z742,(R Z5325 u91 91),Z742,Z742⟩,⟨(R Z2053 u56 56),(R Z6518 u46 46),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3013 57),(R (R Z7756 u30 30) u47 47),(R u57 Z3013 57),(R u57 Z3013 57)⟩,Z4293⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4668,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1098 u30 30),(R Z5537 u103 103),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2339,(R Z6968 u47 47),Z2339,Z2339⟩,Z3427⟩,⟨⟨(R u68 Z379 68),(R Z5001 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1496 u95 95),Z5822,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7289 u46 46) u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3729⟩,⟨⟨(R Z624 u14 14),(R Z5186 u86 86),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R u4 Z1834 4),Z6262,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2820 53),Z7547,(R u53 Z2820 53),(R u53 Z2820 53)⟩,(R Z4068 u15 15)⟩,⟨⟨(R u78 Z788 78),Z5382,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u121 Z2126 121),(R (R Z6562 u30 30) u116 116),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7804 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,(R Z4361 u91 91)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4909 u15 15) u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1244 57),Z5565,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2428,(R (R Z7031 u46 46) u47 47),Z2428,Z2428⟩,Z3495⟩,⟨⟨Z450,(R Z5029 u15 15),Z450,Z450⟩,⟨(R u31 Z1568 31),Z5958,(R u31 Z1568 31),(R u31 Z1568 31)⟩,⟨Z2639,Z7398,Z2639,Z2639⟩,Z3782⟩,⟨⟨(R u78 Z679 78),(R Z5226 u87 87),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u53 Z1891 53),Z6350,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u57 Z2914 57),(R Z7617 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩,(R Z4141 u86 86)⟩,⟨⟨Z885,(R Z5430 u91 91),Z885,Z885⟩,⟨Z2197,(R Z6658 u46 46),Z2197,Z2197⟩,⟨Z3209,(R (R Z7829 u46 46) u64 64),Z3209,Z3209⟩,Z4477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4556 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R Z5472 u91 91) u106 106),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2242,Z6786,Z2242,Z2242⟩,Z3327⟩,⟨⟨(R Z277 u86 86),(R Z4943 u15 15),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1328,Z5700,Z1328,Z1328⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R Z7136 u30 30) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3632⟩,⟨⟨Z546,(R Z5081 u86 86),Z546,Z546⟩,⟨Z1736,Z6078,Z1736,Z1736⟩,⟨(R u117 Z2738 117),(R Z7464 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3854⟩,⟨⟨(R u78 Z699 78),(R Z5290 u87 87),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1968,Z6470,Z1968,Z1968⟩,⟨(R u57 Z2954 57),(R (R Z7686 u47 47) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4233 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4616,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),(R Z5508 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2290 u106 106),Z6902,(R Z2290 u106 106),(R Z2290 u106 106)⟩,Z3384⟩,⟨⟨(R u4 Z351 4),(R Z4971 u15 15),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u32 Z1395 32),(R Z5766 u106 106),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2498,(R Z7234 u46 46),Z2498,Z2498⟩,Z3684⟩,⟨⟨(R u68 Z586 68),(R (R Z5139 u86 86) u103 103),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1813 u103 103),Z6186,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2761 53),Z7504,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3885⟩,⟨⟨(R Z752 u95 95),Z5332,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u120 Z2070 120),(R Z6537 u30 30),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u124 Z3091 124),(R (R Z7762 u30 30) u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩,Z4309⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4685,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u31 Z1134 31),(R Z5543 u106 106),(R u31 Z1134 31),(R u31 Z1134 31)⟩,⟨Z2346,(R Z6981 u64 64),Z2346,Z2346⟩,Z3445⟩,⟨⟨(R u1 Z392 1),(R (R Z5007 u15 15) u103 103),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u78 Z1532 78),Z5831,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2576,Z7302,Z2576,Z2576⟩,Z3737⟩,⟨⟨(R u78 Z629 78),(R Z5207 u87 87),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u68 Z1848 68),Z6298,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z7563 u46 46) u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,(R Z4088 u15 15)⟩,⟨⟨(R u1 Z817 1),Z5397,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2145,(R (R Z6568 u30 30) u64 64),Z2145,Z2145⟩,⟨Z3158,(R Z7810 u116 116),Z3158,Z3158⟩,(R Z4368 u91 91)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R Z4916 u15 15) u86 86),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1270 121),Z5571,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2434,(R (R Z7036 u64 64) u116 116),Z2434,Z2434⟩,Z3527⟩,⟨⟨Z464,(R Z5035 u15 15),Z464,Z464⟩,⟨(R u32 (R u31 Z1614 31) 32),Z5974,(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z7409 u116 116),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,Z3794⟩,⟨⟨(R u78 Z683 78),(R Z5230 u87 87),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u117 Z1914 117),Z6374,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2926 57),(R (R Z7629 u46 46) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z4158 u86 86)⟩,⟨⟨(R Z911 u86 86),(R Z5446 u91 91),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R Z2211 u47 47),(R Z6674 u46 46),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R (R Z3259 u95 95) u123 123),(R Z7835 u116 116),(R (R Z3259 u95 95) u123 123),(R (R Z3259 u95 95) u123 123)⟩,Z4490⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4516 u103 103) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z919,(R (R Z5456 u91 91) u103 103),Z919,Z919⟩,⟨Z2220,(R (R Z6698 u46 46) u64 64),Z2220,Z2220⟩,⟨(R u124 (R u120 Z3295 120) 124),(R (R Z7843 u46 46) u47 47),(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4925 u15 15) u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1296,Z5586,Z1296,Z1296⟩,⟨Z2446,Z7053,Z2446,Z2446⟩,Z3563⟩,⟨⟨(R Z514 u15 15),(R Z5042 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u65 Z1692 65),(R Z5990 u30 30),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2692 u56 56) u60 60),Z7428,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3801⟩,⟨⟨(R u78 Z688 78),(R Z5251 u87 87),(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1931,(R Z6409 u30 30),Z1931,Z1931⟩,⟨(R u121 Z2933 121),(R Z7663 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4185 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4567 u106 106),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z980 4),(R Z5483 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2253,(R Z6825 u46 46),Z2253,Z2253⟩,Z3352⟩,⟨⟨(R Z329 u103 103),(R (R Z4952 u15 15) u91 91),(R Z329 u103 103),(R Z329 u103 103)⟩,⟨Z1337,(R (R Z5716 u103 103) u106 106),Z1337,Z1337⟩,⟨Z2485,(R (R Z7169 u46 46) u64 64),Z2485,Z2485⟩,Z3641⟩,⟨⟨(R u4 Z557 4),(R (R Z5096 u86 86) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1761,Z6114,Z1761,Z1761⟩,⟨(R u117 Z2743 117),(R (R Z7483 u46 46) u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3874⟩,⟨⟨(R u78 Z704 78),(R Z5301 u87 87),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1975,(R Z6490 u64 64),Z1975,Z1975⟩,⟨(R u124 (R u121 Z2976 121) 124),(R (R Z7727 u46 46) u47 47),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩,(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z4629,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u53 Z1032 53),Z5526,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2320 u46 46),(R Z6931 u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3413⟩,⟨⟨(R u68 Z366 68),(R Z4978 u15 15),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5788 u106 106),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2505,Z7273,Z2505,Z2505⟩,Z3710⟩,⟨⟨Z599,(R (R Z5156 u86 86) u106 106),Z599,Z599⟩,⟨Z1818,Z6210,Z1818,Z1818⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7515,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,Z3942⟩,⟨⟨(R Z757 u95 95),Z5358,(R Z757 u95 95),(R Z757 u95 95)⟩,⟨Z2083,(R Z6549 u30 30),Z2083,Z2083⟩,⟨(R u124 (R Z3101 u123 123) 124),(R (R (R Z7767 u30 30) u47 47) u64 64),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩,(R (R Z4328 u91 91) u103 103)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4701,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1183,Z5552,Z1183,Z1183⟩,⟨(R u78 Z2383 78),(R Z7015 u64 64),(R u78 Z2383 78),(R u78 Z2383 78)⟩,Z3472⟩,⟨⟨(R u65 Z421 65),(R (R Z5014 u15 15) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u31 Z1555 31) 32),Z5852,(R u32 (R u31 Z1555 31) 32),(R u32 (R u31 Z1555 31) 32)⟩,⟨(R Z2607 u116 116),(R (R Z7361 u30 30) u64 64),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3759⟩,⟨⟨(R u78 Z635 78),(R (R Z5215 u87 87) u91 91),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u68 Z1862 68),Z6322,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u120 Z2900 120),(R Z7576 u116 116),(R u120 Z2900 120),(R u120 Z2900 120)⟩,(R Z4101 u15 15)⟩,⟨⟨(R u65 Z849 65),Z5417,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z2158 u46 46),(R Z6618 u47 47),(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7819 u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩,Z4389⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4528 u103 103),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R (R Z5462 u91 91) u103 103),Z940,Z940⟩,⟨Z2230,(R Z6730 u64 64),Z2230,Z2230⟩,⟨(R u124 Z3302 124),(R (R (R Z7850 u46 46) u47 47) u64 64),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨Z228,(R (R Z4929 u15 15) u87 87),Z228,Z228⟩,⟨(R Z1313 u30 30),(R Z5671 u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R Z2451 u103 103),(R Z7078 u46 46),(R Z2451 u103 103),(R Z2451 u103 103)⟩,Z3570⟩,⟨⟨Z526,(R Z5056 u15 15),Z526,Z526⟩,⟨Z1717,Z6010,Z1717,Z1717⟩,⟨(R u53 Z2726 53),(R Z7433 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3830⟩,⟨⟨(R u78 Z692 78),(R (R Z5266 u87 87) u103 103),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1949 u46 46),Z6430,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2942 121),(R Z7672 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4190 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4584 u106 106),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z987 4),(R Z5492 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z2268 u60 60),(R (R Z6847 u30 30) u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,Z3359⟩,⟨⟨(R u4 Z335 4),(R (R Z4960 u15 15) u91 91),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u31 Z1346 31),(R Z5732 u103 103),(R u31 Z1346 31),(R u31 Z1346 31)⟩,⟨Z2490,Z7189,Z2490,Z2490⟩,Z3647⟩,⟨⟨(R u4 Z564 4),(R Z5108 u86 86),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1765,(R Z6130 u30 30),Z1765,Z1765⟩,⟨(R u117 Z2748 117),Z7489,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3878⟩,⟨⟨Z736,(R Z5319 u91 91),Z736,Z736⟩,⟨Z2030,(R Z6494 u30 30),Z2030,Z2030⟩,⟨(R u57 Z3010 57),(R (R Z7747 u30 30) u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩,Z4290⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4651,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z5532 u103 103) u106 106),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2326,(R Z6945 u64 64),Z2326,Z2326⟩,Z3422⟩,⟨⟨(R u68 Z373 68),(R Z4996 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1478,Z5805,Z1478,Z1478⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7286 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,Z3725⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z5171 u86 86),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u4 Z1828 4),Z6238,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2806,(R (R Z7530 u30 30) u64 64),Z2806,Z2806⟩,(R (R Z4056 u15 15) u87 87)⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z5372 u103 103),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u121 Z2121 121),(R (R Z6557 u30 30) u47 47),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7800 u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4732,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1235,Z5560,Z1235,Z1235⟩,⟨(R u78 Z2390 78),(R Z7026 u64 64),(R u78 Z2390 78),(R u78 Z2390 78)⟩,Z3488⟩,⟨⟨(R u65 Z428 65),(R Z5023 u15 15),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u32 (R u31 Z1562 31) 32),Z5868,(R u32 (R u31 Z1562 31) 32),(R u32 (R u31 Z1562 31) 32)⟩,⟨Z2613,(R (R Z7392 u46 46) u47 47),Z2613,Z2613⟩,Z3775⟩,⟨⟨Z640,(R Z5223 u87 87),Z640,Z640⟩,⟨(R u53 Z1879 53),(R Z6338 u47 47),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u120 (R Z2908 u116 116) 120),(R (R Z7596 u30 30) u64 64),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩,(R Z4120 u15 15)⟩,⟨⟨Z865,(R Z5424 u91 91),Z865,Z865⟩,⟨(R Z2162 u46 46),(R Z6638 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3206,(R Z7824 u47 47),Z3206,Z3206⟩,Z4420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4549 u103 103),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z966 u87 87),(R (R Z5467 u91 91) u106 106),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z2239 u123 123),Z6749,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3319⟩,⟨⟨(R Z254 u14 14),(R (R Z4935 u15 15) u87 87),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1320,Z5692,Z1320,Z1320⟩,⟨Z2472,(R Z7124 u46 46),Z2472,Z2472⟩,Z3595⟩,⟨⟨(R Z543 u91 91),(R (R Z5064 u86 86) u87 87),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1729,Z6054,Z1729,Z1729⟩,⟨(R u53 Z2735 53),(R (R Z7449 u30 30) u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3839⟩,⟨⟨(R u78 Z696 78),(R (R Z5276 u87 87) u106 106),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1963,(R Z6454 u30 30),Z1963,Z1963⟩,⟨(R u57 Z2951 57),(R Z7681 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4206 u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4600,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5498 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u124 Z2278 124),(R (R Z6882 u47 47) u64 64),(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3376⟩,⟨⟨(R u4 Z345 4),(R (R Z4968 u15 15) u103 103),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u31 Z1358 31),(R Z5752 u103 103),(R u31 Z1358 31),(R u31 Z1358 31)⟩,⟨Z2495,(R Z7198 u46 46),Z2495,Z2495⟩,Z3675⟩,⟨⟨(R u68 Z580 68),(R Z5131 u86 86),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1788,(R Z6154 u46 46),Z1788,Z1788⟩,⟨(R u53 Z2758 53),(R Z7500 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3882⟩,⟨⟨Z744,(R Z5326 u91 91),Z744,Z744⟩,⟨(R Z2055 u56 56),(R Z6522 u47 47),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z3014 57),(R (R Z7758 u30 30) u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩,Z4295⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4669,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1099,(R Z5540 u103 103),Z1099,Z1099⟩,⟨Z2342,(R Z6970 u64 64),Z2342,Z2342⟩,Z3430⟩,⟨⟨Z384,(R (R (R Z5002 u15 15) u103 103) u106 106),Z384,Z384⟩,⟨(R Z1497 u95 95),Z5826,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7291 u47 47) u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3732⟩,⟨⟨(R u78 Z626 78),(R Z5192 u86 86),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u4 Z1836 4),(R Z6278 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2821 53),(R Z7551 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩,(R Z4076 u15 15)⟩,⟨⟨(R u78 Z799 78),Z5384,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u121 Z2128 121),(R (R Z6565 u30 30) u64 64),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7805 u47 47),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,(R Z4362 u91 91)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4911 u15 15) u86 86) u106 106),Z175,Z175⟩,⟨(R u57 Z1245 57),Z5566,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2430,(R (R Z7033 u46 46) u64 64),Z2430,Z2430⟩,Z3498⟩,⟨⟨Z456,(R Z5030 u15 15),Z456,Z456⟩,⟨(R u31 Z1571 31),Z5962,(R u31 Z1571 31),(R u31 Z1571 31)⟩,⟨Z2658,Z7404,Z2658,Z2658⟩,Z3783⟩,⟨⟨(R u78 Z680 78),(R Z5227 u87 87),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u117 Z1903 117),(R Z6361 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u57 Z2916 57),(R Z7620 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩,(R Z4142 u86 86)⟩,⟨⟨Z888,(R (R Z5443 u91 91) u103 103),Z888,Z888⟩,⟨Z2198,(R Z6662 u47 47),Z2198,Z2198⟩,⟨Z3211,(R (R Z7830 u47 47) u116 116),Z3211,Z3211⟩,Z4480⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4557 u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z970,(R Z5475 u91 91),Z970,Z970⟩,⟨Z2243,Z6787,Z2243,Z2243⟩,Z3331⟩,⟨⟨Z281,(R Z4944 u15 15),Z281,Z281⟩,⟨Z1329,Z5701,Z1329,Z1329⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7148 u46 46),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3633⟩,⟨⟨(R u4 Z548 4),(R (R Z5088 u86 86) u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1738,(R Z6086 u46 46),Z1738,Z1738⟩,⟨(R u117 Z2739 117),Z7469,(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3861⟩,⟨⟨(R u78 Z700 78),(R Z5291 u87 87),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1971,Z6474,Z1971,Z1971⟩,⟨(R u57 Z2955 57),(R (R Z7687 u64 64) u116 116),(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4245 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4617,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5521 u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2295,(R Z6913 u46 46),Z2295,Z2295⟩,Z3385⟩,⟨⟨(R u4 Z352 4),(R Z4972 u15 15),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1396,(R Z5767 u106 106),Z1396,Z1396⟩,⟨Z2499,(R Z7237 u64 64),Z2499,Z2499⟩,Z3690⟩,⟨⟨(R u68 Z587 68),(R (R Z5141 u86 86) u103 103),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1814 u103 103),(R Z6193 u30 30),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2762 53),Z7507,(R u53 Z2762 53),(R u53 Z2762 53)⟩,(R Z3902 u86 86)⟩,⟨⟨Z753,Z5333,Z753,Z753⟩,⟨(R u120 Z2072 120),(R Z6538 u30 30),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u124 Z3094 124),(R (R (R Z7763 u30 30) u46 46) u47 47),(R u124 Z3094 124),(R u124 Z3094 124)⟩,Z4310⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4686,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1135,(R Z5544 u106 106),Z1135,Z1135⟩,⟨Z2347,(R Z6991 u64 64),Z2347,Z2347⟩,Z3446⟩,⟨⟨(R u1 Z395 1),(R (R Z5010 u15 15) u103 103),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u78 Z1536 78),Z5837,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2581,Z7314,Z2581,Z2581⟩,Z3738⟩,⟨⟨(R u78 Z631 78),(R (R Z5208 u87 87) u91 91),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u68 Z1851 68),Z6302,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2843 117),(R (R Z7566 u64 64) u116 116),(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R Z4092 u15 15)⟩,⟨⟨Z833,Z5402,Z833,Z833⟩,⟨Z2151,Z6602,Z2151,Z2151⟩,⟨(R (R Z3179 u46 46) u64 64),(R (R Z7812 u46 46) u47 47),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩,Z4373⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4920 u15 15) u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1271 121),Z5572,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2437,Z7038,Z2437,Z2437⟩,Z3530⟩,⟨⟨(R u78 Z472 78),(R Z5036 u15 15),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R u32 Z1623 32),Z5978,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2665 u123 123),Z7416,(R Z2665 u123 123),(R Z2665 u123 123)⟩,Z3795⟩,⟨⟨(R u78 Z684 78),(R Z5233 u87 87),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u117 Z1917 117),Z6378,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u57 Z2928 57),(R Z7640 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z4169 u86 86)⟩,⟨⟨(R Z913 u86 86),(R Z5448 u91 91),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2212 u47 47),(R Z6678 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3260 u95 95) u123 123),(R (R Z7837 u46 46) u47 47),(R (R Z3260 u95 95) u123 123),(R (R Z3260 u95 95) u123 123)⟩,Z4508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4517 u103 103),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z922,(R (R Z5457 u91 91) u103 103),Z922,Z922⟩,⟨Z2222,Z6716,Z2222,Z2222⟩,⟨(R u124 Z3296 124),(R (R Z7845 u46 46) u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4926 u15 15) u87 87) u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1302,(R Z5661 u103 103),Z1302,Z1302⟩,⟨(R Z2448 u103 103),Z7071,(R Z2448 u103 103),(R Z2448 u103 103)⟩,Z3566⟩,⟨⟨(R Z515 u15 15),(R Z5045 u15 15),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1694 65),Z5998,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u53 Z2721 53),Z7429,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3806⟩,⟨⟨(R u78 Z689 78),(R Z5256 u87 87),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1937,Z6418,Z1937,Z1937⟩,⟨(R u121 Z2934 121),(R Z7666 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z4186 u86 86)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4569 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z982 4),(R Z5486 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2264,(R Z6828 u64 64),Z2264,Z2264⟩,Z3353⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R (R Z4954 u15 15) u91 91),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1338,(R Z5725 u103 103),Z1338,Z1338⟩,⟨Z2487,(R (R Z7171 u47 47) u64 64),Z2487,Z2487⟩,Z3642⟩,⟨⟨(R u4 Z560 4),(R (R Z5100 u86 86) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1762 u106 106),Z6118,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2744 117),(R (R Z7484 u46 46) u116 116),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3875⟩,⟨⟨Z732,(R Z5302 u87 87),Z732,Z732⟩,⟨Z1976,(R Z6491 u64 64),Z1976,Z1976⟩,⟨(R u121 Z2977 121),(R (R Z7728 u46 46) u116 116),(R u121 Z2977 121),(R u121 Z2977 121)⟩,Z4277⟩⟩,⟨⟨⟨(R u4 Z149 4),Z4632,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1038 53),Z5527,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2322,Z6934,Z2322,Z2322⟩,Z3415⟩,⟨⟨(R u68 Z367 68),(R (R Z4991 u15 15) u103 103),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1447,Z5794,Z1447,Z1447⟩,⟨Z2506,(R Z7274 u46 46),Z2506,Z2506⟩,Z3713⟩,⟨⟨Z618,(R Z5157 u86 86),Z618,Z618⟩,⟨(R u4 Z1822 4),Z6214,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2784 117),(R Z7518 u46 46),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3966⟩,⟨⟨Z758,Z5362,Z758,Z758⟩,⟨(R u57 Z2086 57),(R Z6550 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u124 (R (R Z3102 u116 116) u123 123) 124),(R (R (R Z7768 u30 30) u64 64) u116 116),(R u124 (R (R Z3102 u116 116) u123 123) 124),(R u124 (R (R Z3102 u116 116) u123 123) 124)⟩,(R (R Z4330 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4704,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u32 Z1184 32),Z5554,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u78 Z2384 78),(R Z7018 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,Z3477⟩,⟨⟨(R u65 Z422 65),(R (R Z5015 u15 15) u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u31 Z1557 31) 32),Z5855,(R u32 (R u31 Z1557 31) 32),(R u32 (R u31 Z1557 31) 32)⟩,⟨(R Z2608 u116 116),Z7378,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3761⟩,⟨⟨Z637,(R (R Z5217 u87 87) u91 91),Z637,Z637⟩,⟨(R Z1865 u116 116),Z6326,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u120 Z2905 120),(R Z7577 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩,(R Z4104 u15 15)⟩,⟨⟨(R u65 Z851 65),(R Z5419 u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z2159 u46 46),(R Z6622 u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7820 u47 47),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩,Z4392⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4536 u103 103),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R (R Z5463 u91 91) u103 103),Z941,Z941⟩,⟨Z2233,Z6733,Z2233,Z2233⟩,⟨(R u120 Z3304 120),(R (R (R Z7851 u46 46) u64 64) u116 116),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨Z244,(R (R Z4930 u15 15) u87 87),Z244,Z244⟩,⟨Z1316,Z5675,Z1316,Z1316⟩,⟨(R Z2452 u103 103),Z7083,(R Z2452 u103 103),(R Z2452 u103 103)⟩,Z3581⟩,⟨⟨Z532,(R (R (R Z5058 u86 86) u87 87) u91 91),Z532,Z532⟩,⟨Z1720,(R Z6014 u46 46),Z1720,Z1720⟩,⟨(R u53 Z2727 53),(R Z7440 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3833⟩,⟨⟨(R u78 Z693 78),(R (R Z5267 u87 87) u103 103),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1952,(R Z6434 u46 46),Z1952,Z1952⟩,⟨(R u121 Z2943 121),(R Z7676 u116 116),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4194 u87 87) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4588 u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z989 4),(R Z5493 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u124 Z2274 124),(R Z6859 u46 46),(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3372⟩,⟨⟨(R u4 Z339 4),(R (R Z4964 u15 15) u91 91),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u31 Z1347 31),(R Z5737 u103 103),(R u31 Z1347 31),(R u31 Z1347 31)⟩,⟨Z2491,Z7190,Z2491,Z2491⟩,Z3649⟩,⟨⟨(R u4 Z566 4),(R Z5110 u86 86),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1770,Z6138,Z1770,Z1770⟩,⟨(R u117 Z2749 117),Z7490,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3879⟩,⟨⟨Z738,(R Z5321 u91 91),Z738,Z738⟩,⟨Z2032,Z6502,Z2032,Z2032⟩,⟨(R u57 Z3011 57),(R (R Z7753 u30 30) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩,Z4291⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4652,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1082,(R Z5534 u103 103),Z1082,Z1082⟩,⟨Z2328,(R Z6958 u64 64),Z2328,Z2328⟩,Z3424⟩,⟨⟨(R u68 Z377 68),(R Z4997 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1479,Z5816,Z1479,Z1479⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z7287 u46 46) u47 47),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,Z3726⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z5177 u86 86),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u4 Z1831 4),(R Z6253 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2817 53),(R Z7542 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,(R Z4060 u15 15)⟩,⟨⟨(R u78 Z785 78),(R Z5376 u106 106),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨(R u121 Z2123 121),(R (R Z6558 u30 30) u47 47),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7801 u116 116),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R Z4904 u15 15) u86 86) u87 87),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1239 57),Z5561,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u78 Z2394 78),(R Z7028 u47 47),(R u78 Z2394 78),(R u78 Z2394 78)⟩,Z3489⟩,⟨⟨Z436,(R Z5027 u15 15),Z436,Z436⟩,⟨(R u31 Z1564 31),(R Z5914 u30 30),(R u31 Z1564 31),(R u31 Z1564 31)⟩,⟨Z2622,(R (R Z7394 u46 46) u64 64),Z2622,Z2622⟩,Z3778⟩,⟨⟨Z641,(R (R Z5224 u87 87) u103 103),Z641,Z641⟩,⟨(R u53 Z1885 53),(R Z6342 u116 116),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u120 (R Z2910 u116 116) 120),(R Z7614 u46 46),(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩,(R (R Z4122 u86 86) u87 87)⟩,⟨⟨Z879,(R Z5425 u91 91),Z879,Z879⟩,⟨Z2189,(R Z6646 u116 116),Z2189,Z2189⟩,⟨Z3207,(R (R Z7827 u46 46) u47 47),Z3207,Z3207⟩,(R Z4473 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4551 u103 103),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z967 u91 91),(R (R Z5468 u91 91) u106 106),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R Z2240 u123 123),Z6773,(R Z2240 u123 123),(R Z2240 u123 123)⟩,Z3321⟩,⟨⟨(R u78 Z263 78),(R (R Z4936 u15 15) u87 87),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1325,Z5696,Z1325,Z1325⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7133 u30 30) u46 46),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3613⟩,⟨⟨(R Z544 u91 91),(R (R Z5072 u86 86) u87 87),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1734,(R Z6061 u30 30),Z1734,Z1734⟩,⟨(R u53 Z2736 53),(R (R Z7450 u30 30) u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3840⟩,⟨⟨(R u78 Z697 78),(R Z5283 u87 87),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1965,Z6462,Z1965,Z1965⟩,⟨(R u57 Z2952 57),(R (R Z7683 u46 46) u116 116),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4212 u87 87) u103 103)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4604,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R Z5501 u91 91),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u124 Z2285 124),(R Z6898 u47 47),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3380⟩,⟨⟨(R u4 Z346 4),(R (R Z4969 u15 15) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u31 Z1359 31),(R Z5759 u106 106),(R u31 Z1359 31),(R u31 Z1359 31)⟩,⟨Z2496,Z7220,Z2496,Z2496⟩,Z3677⟩,⟨⟨(R u68 Z581 68),(R Z5136 u86 86),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1789,Z6174,Z1789,Z1789⟩,⟨(R u53 Z2759 53),Z7501,(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3883⟩,⟨⟨Z746,Z5328,Z746,Z746⟩,⟨(R Z2056 u56 56),(R Z6526 u116 116),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3015 57),(R (R Z7759 u30 30) u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩,Z4296⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4672,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1100 u30 30),(R Z5541 u103 103),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2344,(R Z6972 u30 30),Z2344,Z2344⟩,Z3441⟩,⟨⟨Z387,(R (R Z5004 u15 15) u103 103),Z387,Z387⟩,⟨Z1498,Z5827,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7293,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3733⟩,⟨⟨(R u78 Z627 78),(R (R Z5193 u87 87) u91 91),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u4 Z1837 4),(R Z6286 u116 116),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2822 53),(R (R Z7561 u46 46) u47 47),(R u53 Z2822 53),(R u53 Z2822 53)⟩,(R (R Z4080 u15 15) u103 103)⟩,⟨⟨(R Z809 u96 96),Z5390,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z2131 u106 106),(R (R Z6566 u30 30) u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7806 u116 116),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4913 u15 15) u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u57 Z1248 57),Z5567,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2431,(R (R Z7034 u47 47) u116 116),Z2431,Z2431⟩,Z3501⟩,⟨⟨(R Z461 u14 14),(R Z5031 u15 15),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u32 (R u31 Z1611 31) 32),Z5966,(R u32 (R u31 Z1611 31) 32),(R u32 (R u31 Z1611 31) 32)⟩,⟨(R (R Z2660 u116 116) u123 123),Z7406,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,Z3789⟩,⟨⟨(R u78 Z681 78),(R Z5228 u87 87),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u117 Z1905 117),(R Z6362 u30 30),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u57 Z2917 57),(R Z7622 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩,(R (R Z4148 u86 86) u103 103)⟩,⟨⟨Z899,(R (R Z5444 u91 91) u106 106),Z899,Z899⟩,⟨Z2209,(R Z6666 u116 116),Z2209,Z2209⟩,⟨(R (R Z3232 u47 47) u64 64),(R (R Z7831 u47 47) u64 64),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩,Z4488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4560 u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z973 4),(R Z5480 u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2244,Z6788,Z2244,Z2244⟩,Z3337⟩,⟨⟨(R Z302 u15 15),(R Z4945 u15 15),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1330,Z5707,Z1330,Z1330⟩,⟨Z2481,(R Z7155 u47 47),Z2481,Z2481⟩,Z3635⟩,⟨⟨(R u4 Z551 4),(R (R (R Z5091 u86 86) u91 91) u103 103),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1744,(R Z6098 u64 64),Z1744,Z1744⟩,⟨(R u117 Z2740 117),(R Z7470 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3866⟩,⟨⟨(R u78 Z701 78),(R Z5296 u87 87),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1972,(R Z6478 u46 46),Z1972,Z1972⟩,⟨(R u57 Z2956 57),(R (R Z7695 u30 30) u116 116),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4246 u87 87)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4620,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1018 u116 116),(R Z5522 u106 106),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R (R Z2316 u46 46) u47 47),(R Z6914 u47 47),(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,Z3386⟩,⟨⟨(R u4 Z353 4),(R Z4973 u15 15),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1418 u60 60),(R Z5773 u106 106),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2500,(R (R Z7253 u30 30) u46 46),Z2500,Z2500⟩,Z3691⟩,⟨⟨(R u68 Z589 68),(R (R Z5147 u86 86) u103 103),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1815,(R Z6194 u30 30),Z1815,Z1815⟩,⟨(R u53 Z2763 53),(R Z7508 u46 46),(R u53 Z2763 53),(R u53 Z2763 53)⟩,(R Z3914 u91 91)⟩,⟨⟨(R Z754 u95 95),Z5335,(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u120 Z2073 120),(R Z6541 u30 30),(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u124 Z3097 124),(R (R (R Z7764 u30 30) u46 46) u116 116),(R u124 Z3097 124),(R u124 Z3097 124)⟩,Z4311⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4688,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u31 Z1137 31),(R Z5546 u106 106),(R u31 Z1137 31),(R u31 Z1137 31)⟩,⟨Z2376,(R (R Z6997 u30 30) u46 46),Z2376,Z2376⟩,Z3469⟩,⟨⟨(R u1 Z398 1),(R (R Z5011 u15 15) u103 103),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u78 Z1545 78),Z5838,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2582,Z7337,Z2582,Z2582⟩,Z3739⟩,⟨⟨(R u78 Z632 78),(R (R Z5210 u87 87) u91 91),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u68 Z1853 68),(R Z6309 u30 30),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 Z2893 120),(R Z7568 u30 30),(R u120 Z2893 120),(R u120 Z2893 120)⟩,(R Z4096 u15 15)⟩,⟨⟨(R u65 Z840 65),Z5403,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2152,Z6606,Z2152,Z2152⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7813 u46 46) u116 116),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩,Z4375⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4921 u15 15) u87 87),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u121 Z1279 121),Z5576,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2439,Z7042,Z2439,Z2439⟩,Z3531⟩,⟨⟨(R u78 Z478 78),(R Z5037 u15 15),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1659,Z5982,Z1659,Z1659⟩,⟨(R Z2689 u56 56),Z7418,(R Z2689 u56 56),(R Z2689 u56 56)⟩,Z3797⟩,⟨⟨(R u78 Z685 78),(R Z5234 u87 87),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R Z1919 u103 103),Z6382,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u57 Z2929 57),(R Z7642 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z4172 u86 86)⟩,⟨⟨Z914,(R Z5452 u91 91),Z914,Z914⟩,⟨Z2216,(R Z6686 u64 64),Z2216,Z2216⟩,⟨(R (R Z3263 u95 95) u123 123),(R (R Z7839 u46 46) u64 64),(R (R Z3263 u95 95) u123 123),(R (R Z3263 u95 95) u123 123)⟩,Z4509⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23032 ok23032)
