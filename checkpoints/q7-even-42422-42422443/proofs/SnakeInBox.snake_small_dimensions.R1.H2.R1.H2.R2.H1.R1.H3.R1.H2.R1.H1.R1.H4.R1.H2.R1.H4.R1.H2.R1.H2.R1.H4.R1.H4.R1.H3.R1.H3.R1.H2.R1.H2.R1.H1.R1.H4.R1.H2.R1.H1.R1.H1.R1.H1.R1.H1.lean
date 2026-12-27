import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s34144 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473761) (lf 7969822190140798730272) (lf 90117)) (node (lf 12013854883) (lf 139646433132588) (lf 12013854883) (lf 12013854883)) (node (lf 62127843418185) (lf 1144040757645852756) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507191877809) (lf 7231862344203410636812) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1646737) (lf 131950321729580) (lf 140752253648932) (lf 1646737)) (node (lf 12819243151) (lf 9298140896832749518900) (lf 12819243151) (lf 12819243151)) (node (lf 9076798002144061571222) (lf 140752723214348) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17248985305) (lf 140750105985038) (lf 17248985305) (lf 17248985305))) (node (node (lf 10403111059) (lf 1144016568389681159) (lf 120958627938360) (lf 10403111059)) (node (lf 31339772698647) (lf 1144052852273938486) (lf 31339772698647) (lf 31339772698647)) (node (lf 53332287299617) (lf 124809335013408) (lf 53332287299617) (lf 53332287299617)) (node (lf 3326211) (lf 140750106034196) (lf 3326211) (lf 3326211))) (node (node (lf 12684894363) (lf 1144037459110920199) (lf 8191327260602071187536) (lf 12684894363)) (node (lf 1613893) (lf 1080983764853276748) (lf 1613893) (lf 1613893)) (node (lf 62129454227497) (lf 124809469460574) (lf 62129454227497) (lf 62129454227497)) (node (lf 3424565) (lf 972859989864153110) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1335431) (lf 3391851) (lf 990899680899006496) (lf 1335431)) (node (lf 1026919682161262724) (lf 1144046255204073516) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1728595) (lf 9372026971011221946454) (lf 1728595) (lf 1728595)) (node (lf 974899) (lf 7969849200743446724620) (lf 974899) (lf 974899))) (node (node (lf 13624254603) (lf 1008905279020367877) (lf 7674674293757002055728) (lf 13624254603)) (node (lf 7583703081) (lf 963872580610506806) (lf 7583703081) (lf 7583703081)) (node (lf 14564384969) (lf 140754333843470) (lf 14564384969) (lf 14564384969)) (node (lf 2089211) (lf 140752253468686) (lf 2089211) (lf 2089211))) (node (node (lf 10256777027746147745798) (lf 139647037456460) (lf 972891881338503248) (lf 10256777027746147745798)) (node (lf 101716906541208) (lf 138550948364346) (lf 101716906541208) (lf 101716906541208)) (node (lf 141302345474265) (lf 140754334023716) (lf 141302345474265) (lf 141302345474265)) (node (lf 3162383) (lf 5903651740395191353366) (lf 3162383) (lf 3162383))) (node (node (lf 14832607381) (lf 1144052852743716988) (lf 14832607381) (lf 14832607381)) (node (lf 1630279) (lf 15033172052) (lf 1630279) (lf 1630279)) (node (lf 1958125) (lf 1022439174357893188) (lf 1958125) (lf 1958125)) (node (lf 3473729) (lf 7969732114849716273178) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1351813) (lf 3252619) (lf 1153012775078117412) (lf 1351813)) (node (lf 3288670245) (lf 12080218164) (lf 3288670245) (lf 3288670245)) (node (lf 12544308434414017740820) (lf 9371981940512506298464) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859795) (lf 1153002877996924942) (lf 1859795) (lf 1859795))) (node (node (lf 1171595) (lf 9060319286) (lf 8191210149419573297200) (lf 1171595)) (node (lf 12148170899) (lf 15033172022) (lf 12148170899) (lf 12148170899)) (node (lf 121510733373595) (lf 1022408384944848918) (lf 121510733373595) (lf 121510733373595)) (node (lf 9445872513900345000124) (lf 846761402273316884) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10268893333) (lf 17046683655) (lf 990900782423916606) (lf 10268893333)) (node (lf 139100906021045) (lf 8412697184591615311930) (lf 139100906021045) (lf 139100906021045)) (node (lf 843875) (lf 1022421580829409328) (lf 843875) (lf 843875)) (node (lf 3293463) (lf 990882088041611286) (lf 3293463) (lf 3293463))) (node (node (lf 14966595727) (lf 139646432886828) (lf 14966595727) (lf 14966595727)) (node (lf 5973286983) (lf 131956025983066) (lf 5973286983) (lf 5973286983)) (node (lf 8389533805) (lf 124809335472216) (lf 8389533805) (lf 8389533805)) (node (lf 3375437) (lf 7231979445490303877146) (lf 3375437) (lf 3375437)))) (node (node (node (lf 335889) (lf 3506559) (lf 103365099716644) (lf 335889)) (node (lf 3959775243) (lf 963869282075836468) (lf 3959775243) (lf 3959775243)) (node (lf 103367511432038389123694614) (lf 1022401787203895308) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2023543) (lf 1153009475066789902) (lf 2023543) (lf 2023543))) (node (node (lf 10805715085) (lf 102260219002885) (lf 140752253747248) (lf 10805715085)) (node (lf 103916265447589) (lf 1080981565829988406) (lf 103916265447589) (lf 103916265447589)) (node (lf 69825498701915) (lf 1022431474957811738) (lf 69825498701915) (lf 69825498701915)) (node (lf 141304359002353) (lf 846767999343181844) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 10404369013426299748362) (lf 1026940570868416602) (lf 990910678431367236) (lf 10404369013426299748362)) (node (lf 3825606689) (lf 14630469708) (lf 3825606689) (lf 3825606689)) (node (lf 1099004218327990436) (lf 1022431476971077688) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227941) (lf 120958896750614) (lf 3227941) (lf 3227941))) (node (node (lf 999903581619536014) (lf 138546787221548) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 6107537483) (lf 139654083887216) (lf 6107537483) (lf 6107537483)) (node (lf 8523735143) (lf 846758103201513484) (lf 8523735143) (lf 8523735143)) (node (lf 3178841) (lf 140747823972378) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548871) (lf 3391845) (lf 882808891795603488) (lf 548871)) (node (lf 24741763391523) (lf 1135024762163740716) (lf 24741763391523) (lf 24741763391523)) (node (lf 62128917192721) (lf 8265123247394833252438) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419117745) (lf 990888684440387596) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7379454317793767374980) (lf 138546786959367) (lf 1153018272770555942) (lf 7379454317793767374980)) (node (lf 12819161231) (lf 9298167918430513791028) (lf 12819161231) (lf 12819161231)) (node (lf 1777753) (lf 1022407284896333838) (lf 1777753) (lf 1777753)) (node (lf 140753999134936) (lf 7674728318260832927758) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 14161240211) (lf 5637767175) (lf 882809993186279486) (lf 14161240211)) (node (lf 93696104730989123407855654) (lf 1008908577555447866) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1585320401054597152) (lf 1022408385884373028) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3383707) (lf 1153025968144105492) (lf 3383707) (lf 3383707))) (node (node (lf 14832328853) (lf 1135032459349426276) (lf 120960238551120) (lf 14832328853)) (node (lf 55531042054213) (lf 1080987063388209228) (lf 55531042054213) (lf 55531042054213)) (node (lf 909421) (lf 17181728956) (lf 909421) (lf 909421)) (node (lf 3424567) (lf 140752253534230) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597579) (lf 3375473) (lf 1153035864554209312) (lf 1597579)) (node (lf 10846928731713944436742) (lf 1008905279020384308) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14698602707) (lf 9298167939321234718810) (lf 14698602707) (lf 14698602707)) (node (lf 111830139851395718072385586) (lf 990899679556829196) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1155085) (lf 1026919677798285319) (lf 828759095439196208) (lf 1155085)) (node (lf 16174686353) (lf 1135009369000722486) (lf 16174686353) (lf 16174686353)) (node (lf 1008925627905540248) (lf 1022413882368851988) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 1711436586065756268) (lf 6051207677487115059220) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 963853893275631750) (lf 14362402902) (lf 120960776110168) (lf 963853893275631750)) (node (lf 11585104751532957843482) (lf 1008908577555513402) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 141302345474209) (lf 124807187578918) (lf 141302345474209) (lf 141302345474209)) (node (lf 3293455) (lf 693636812966674454) (lf 3293455) (lf 3293455))) (node (node (lf 990895282853200020) (lf 12080021548) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12027736550504451858438) (lf 16912449620) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 1941675) (lf 1022431477910601798) (lf 1941675) (lf 1941675)) (node (lf 3178821) (lf 7231916395095520575514) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 3375485) (lf 7674638258362913259556) (lf 188423)) (node (lf 7046832169) (lf 1026919677798481972) (lf 7046832169) (lf 7046832169)) (node (lf 48934106587159) (lf 9371981942711529554020) (lf 48934106587159) (lf 48934106587159)) (node (lf 8389566565) (lf 846759202847375374) (lf 8389566565) (lf 8389566565))) (node (node (lf 3288473615) (lf 123154362794038) (lf 990899681972748336) (lf 3288473615)) (node (lf 1482805) (lf 16912449590) (lf 1482805) (lf 1482805)) (node (lf 120410684874907) (lf 124807187447830) (lf 120410684874907) (lf 120410684874907)) (node (lf 14093884496544902529086) (lf 6789122476433113088020) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 12416393365) (lf 123154362794068) (lf 1153040264614051902) (lf 12416393365)) (node (lf 1564735) (lf 8412724206189379584058) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 1022435874480783408) (lf 1892579) (lf 1892579)) (node (lf 3244315) (lf 846773497035620374) (lf 3244315) (lf 3244315))) (node (node (lf 14966546583) (lf 963872580610506796) (lf 14966546583) (lf 14966546583)) (node (lf 7047028805) (lf 126458870415456) (lf 7047028805) (lf 7047028805)) (node (lf 7315693645) (lf 124809469722718) (lf 7315693645) (lf 7315693645)) (node (lf 3178833) (lf 990899680496353306) (lf 3178833) (lf 3178833)))) (node (node (node (lf 598057) (lf 98964972404780) (lf 1153025969217847332) (lf 598057)) (node (lf 12550758563) (lf 1135006070466052148) (lf 12550758563) (lf 12550758563)) (node (lf 122610110881991) (lf 1022413881831981068) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798679) (lf 846767998940528654) (lf 7986798679) (lf 7986798679))) (node (node (lf 14027071633) (lf 981886982408585274) (lf 103366441893944) (lf 14027071633)) (node (lf 134702591025301) (lf 1035947767908483126) (lf 134702591025301) (lf 134702591025301)) (node (lf 15101321435) (lf 140752723329050) (lf 15101321435) (lf 15101321435)) (node (lf 141304358904033) (lf 1153018271562596372) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1794203) (lf 1144034161180262490) (lf 140752253911108) (lf 1794203)) (node (lf 1441185969377509408) (lf 16912449612) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 57731273252903) (lf 104466221916222) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211559) (lf 7674701301061115166742) (lf 3211559) (lf 3211559))) (node (node (lf 6509830161) (lf 14630469676) (lf 6509830161) (lf 6509830161)) (node (lf 14698504387) (lf 1135024762163740756) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 846759202713157644) (lf 17114718439) (lf 17114718439)) (node (lf 3293529) (lf 990882088712699936) (lf 3293529) (lf 3293529))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 140750106132512) (lf 286739)) (node (lf 88255274414891845003001860) (lf 1135026961187029036) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 132506252353737) (lf 8486511197877514797142) (lf 132506252353737) (lf 132506252353737)) (node (lf 1153054011731607728) (lf 882808890453426188) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 2885787659) (lf 139647037456428) (lf 972880884745830438) (lf 2885787659)) (node (lf 1071961176731369614) (lf 9371972909123995729972) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 53332287348809) (lf 103363623280654) (lf 53332287348809) (lf 53332287348809)) (node (lf 140753998905528) (lf 936826794798612494) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 46732801155093) (lf 123151745384455) (lf 120959031279678) (lf 46732801155093)) (node (lf 3825655861) (lf 1144016568389828666) (lf 3825655861) (lf 3825655861)) (node (lf 123710025212065) (lf 124807187562532) (lf 123710025212065) (lf 123710025212065)) (node (lf 3260681) (lf 1153035863748902932) (lf 3260681) (lf 3260681))) (node (node (lf 10805747853) (lf 1144039658738401380) (lf 999920078051590232) (lf 10805747853)) (node (lf 97926681115941660810297348) (lf 1080989262411497548) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 909411) (lf 1022431477373730878) (lf 909411) (lf 909411)) (node (lf 3391803) (lf 7231844337501482516506) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 120957017325600) (lf 7158066364012550996100)) (node (lf 15503532199) (lf 1144013269854765108) (lf 15503532199) (lf 15503532199)) (node (lf 14698569875) (lf 9371972930014716657754) (lf 14698569875) (lf 14698569875)) (node (lf 2007251) (lf 990910674673270796) (lf 2007251) (lf 2007251))) (node (node (lf 9887797105876965343236) (lf 1080962874132037637) (lf 120958896963632) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 119852807847990) (lf 3959857203) (lf 3959857203)) (node (lf 12765696389844702937114) (lf 1022424877485293588) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 1711436586065756268) (lf 7969669061156398088212) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410071) (lf 15301910628) (lf 122060556173406) (lf 3825410071)) (node (lf 103916399648939) (lf 1144016568389894202) (lf 103916399648939) (lf 103916399648939)) (node (lf 141302345375905) (lf 1022435873809694758) (lf 141302345375905) (lf 141302345375905)) (node (lf 3227925) (lf 7231844335302459260950) (lf 3227925) (lf 3227925))) (node (node (lf 10805797015) (lf 1135006070465789996) (lf 10805797015) (lf 10805797015)) (node (lf 963880284776317062) (lf 125358687682646) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1958059) (lf 124807858159686) (lf 1958059) (lf 1958059)) (node (lf 3293509) (lf 1153018271965249562) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1237127) (lf 3473789) (lf 1153018272636338212) (lf 1237127)) (node (lf 12416524455) (lf 12080283700) (lf 12416524455) (lf 12416524455)) (node (lf 48934106488855) (lf 9372081023002843512934) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564533) (lf 7969669057857863204878) (lf 7852564533) (lf 7852564533))) (node (node (lf 5435957261) (lf 131950321729590) (lf 990906279042613296) (lf 5435957261)) (node (lf 11363716797751741530132) (lf 123151745450038) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224362949183415074970) (lf 1022435872735952918) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 141304358953151) (lf 990879888884105236) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14564139161) (lf 139646433132551) (lf 1153043563148984382) (lf 14564139161)) (node (lf 69823216705591) (lf 8855464078357723643962) (lf 69823216705591) (lf 69823216705591)) (node (lf 64328477483045) (lf 140752723509296) (lf 64328477483045) (lf 64328477483045)) (node (lf 3244321) (lf 1153018271696814102) (lf 3244321) (lf 3244321))) (node (node (lf 12819030159) (lf 1135009369000722476) (lf 12819030159) (lf 12819030159)) (node (lf 13490512069) (lf 126459138850916) (lf 13490512069) (lf 13490512069)) (node (lf 7315497005) (lf 17181728872) (lf 7315497005) (lf 7315497005)) (node (lf 3342673) (lf 936833391868379162) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1384583) (lf 1105964) (lf 990900780679086116) (lf 1384583)) (node (lf 11068532859376786292772) (lf 8412679166894570913844) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 135804250415255) (lf 1022421578413490188) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023655) (lf 1153018271159943182) (lf 2023655) (lf 2023655))) (node (node (lf 1543675923) (lf 1035930177802911802) (lf 8191210153817619808312) (lf 1543675923)) (node (lf 9002857885867424759956) (lf 1080987063388209206) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14967070935) (lf 1022418281220735008) (lf 14967070935) (lf 14967070935)) (node (lf 17248952545) (lf 990893083023835156) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698373275) (lf 1035951068658057312) (lf 936857581124190278) (lf 14698373275)) (node (lf 97322144410151951708749891) (lf 125351037141068) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1108016365720846534) (lf 108864268427334) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3375405) (lf 990899680227917846) (lf 3375405) (lf 3375405))) (node (node (lf 1843361) (lf 16912449580) (lf 1843361) (lf 1843361)) (node (lf 44535388921869) (lf 1035951066443415636) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856913489) (lf 846761401736445964) (lf 62129856913489) (lf 62129856913489)) (node (lf 3440987) (lf 7231916398394055458848) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1138821) (lf 3228009) (lf 990896382364074016) (lf 1138821)) (node (lf 125906229469349) (lf 1135030259721961516) (lf 125906229469349) (lf 125906229469349)) (node (lf 131955422724240) (lf 8486529212276024311894) (lf 131955422724240) (lf 131955422724240)) (node (lf 958547) (lf 999902480765272076) (lf 958547) (lf 958547))) (node (node (lf 2885902347) (lf 12080685108) (lf 972868785957175334) (lf 2885902347)) (node (lf 3288703017) (lf 9372080995515052818484) (lf 3288703017) (lf 3288703017)) (node (lf 12691760790363645214744) (lf 1022431474152505358) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1040507) (lf 972855591817641998) (lf 1040507) (lf 1040507))) (node (node (lf 12147925139) (lf 138547525812300) (lf 140750643232836) (lf 12147925139)) (node (lf 3825639449) (lf 123157785346106) (lf 3825639449) (lf 3825639449)) (node (lf 141302345490641) (lf 1022435873675477028) (lf 141302345490641) (lf 141302345490641)) (node (lf 3195149) (lf 120956212019220) (lf 3195149) (lf 3195149))) (node (node (lf 14832377997) (lf 1135039056419192944) (lf 122060555485278) (lf 14832377997)) (node (lf 1026930679425286276) (lf 1144046255204073548) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811083) (lf 1022425980218163268) (lf 811083) (lf 811083)) (node (lf 3522875) (lf 1153009475872096282) (lf 3522875) (lf 3522875)))) (node (node (node (lf 303109) (lf 3424627) (lf 6494001601647080685604) (lf 303109)) (node (lf 2751782949) (lf 8264979113515059462196) (lf 2751782949) (lf 2751782949)) (node (lf 48933972254741) (lf 8486529217773582450784) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023635) (lf 1153043559793541132) (lf 2023635) (lf 2023635))) (node (node (lf 1215980696489771014) (lf 1144013270459334708) (lf 7231979457584931782704) (lf 1215980696489771014)) (node (lf 3691405347) (lf 139646433067062) (lf 3691405347) (lf 3691405347)) (node (lf 122610379350219) (lf 124804502716436) (lf 122610379350219) (lf 122610379350219)) (node (lf 141304224522429) (lf 5903651739295679725588) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 5972893717) (lf 16107217008) (lf 17181409384) (lf 5972893717)) (node (lf 9224227824150619963546) (lf 8855401027962940342330) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9445746397716005126304) (lf 140754334040102) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3162391) (lf 7010501420816051503126) (lf 3162391) (lf 3162391))) (node (node (lf 10805764239) (lf 442412) (lf 10805764239) (lf 10805764239)) (node (lf 1035945575395639430) (lf 139652339056726) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1663147) (lf 124809335406672) (lf 1663147) (lf 1663147)) (node (lf 3227975) (lf 972880883940524058) (lf 3227975) (lf 3227975)))) (node (node (node (lf 335879) (lf 3383707) (lf 855787294299766820) (lf 335879)) (node (lf 828759099802173604) (lf 125356405981236) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 65426780905495) (lf 124809066274904) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007221) (lf 6493974567954688507918) (lf 2007221) (lf 2007221))) (node (node (lf 9731956877) (lf 139647037456438) (lf 972874283515314224) (lf 9731956877)) (node (lf 101716973740181) (lf 139646433132598) (lf 101716973740181) (lf 101716973740181)) (node (lf 16980386013) (lf 1022407285701640218) (lf 16980386013) (lf 16980386013)) (node (lf 9445881521099734106302) (lf 6493992585651732906004) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1270046982567772170) (lf 1135024762163740679) (lf 891820485338775620) (lf 1270046982567772170)) (node (lf 2089151) (lf 9372026955618059157562) (lf 2089151) (lf 2089151)) (node (lf 107598678076773038304280612) (lf 124807187726392) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424547) (lf 882808891124514838) (lf 3424547) (lf 3424547))) (node (node (lf 855771900466610318) (lf 119852807847980) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 14564270277) (lf 131956831289446) (lf 14564270277) (lf 14564270277)) (node (lf 138554573168868) (lf 7674485122781442850828) (lf 138554573168868) (lf 138554573168868)) (node (lf 3490133) (lf 1153040262198132762) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1384581) (lf 123151745122309) (lf 990910676283883556) (lf 1384581)) (node (lf 12819243179) (lf 8265123228703135580212) (lf 12819243179) (lf 12819243179)) (node (lf 135804653068439) (lf 1022435872064864268) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 882808890587643918) (lf 16577781975) (lf 16577781975))) (node (node (lf 10134659219) (lf 1135009369605242938) (lf 990899682509619256) (lf 10134659219)) (node (lf 31339772796951) (lf 1144039658134208566) (lf 31339772796951) (lf 31339772796951)) (node (lf 1843297) (lf 1022424878290599968) (lf 1843297) (lf 1843297)) (node (lf 3195139) (lf 972880883537870868) (lf 3195139) (lf 3195139))) (node (node (lf 14698111115) (lf 1135030259721961479) (lf 140752253927494) (lf 14698111115)) (node (lf 13624729795) (lf 1035945568885194828) (lf 13624729795) (lf 13624729795)) (node (lf 62129454243941) (lf 124809066807384) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211569) (lf 936831192845123606) (lf 3211569) (lf 3211569))) (node (node (lf 87650737709102135901454371) (lf 123151745450028) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12249124497688531386436) (lf 1080989262411497556) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510795824) (lf 7674566187574735667212) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3162463) (lf 8191147090228696973344) (lf 3162463) (lf 3162463)))))) (node (node (node (node (node (lf 548869) (lf 3490145) (lf 990893083829141536) (lf 548869)) (node (lf 12013887651) (lf 981902372551442476) (lf 12013887651) (lf 12013887651)) (node (lf 62128917192781) (lf 1135039055815114836) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347153) (lf 846767998806310924) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1384601) (lf 131948911886343) (lf 6789194543922755797030) (lf 1384601)) (node (lf 16040583345) (lf 9371927873127721943092) (lf 16040583345) (lf 16040583345)) (node (lf 9076770979996205891734) (lf 140754333827084) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17248985273) (lf 7674701296663068655630) (lf 17248985273) (lf 17248985273))) (node (node (lf 12013723795) (lf 1144016568994218042) (lf 140752253812792) (lf 12013723795)) (node (lf 34638307581975) (lf 12482871354) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457315920) (lf 1022439171941974048) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3416479) (lf 7969849205141493235732) (lf 3416479) (lf 3416479))) (node (node (lf 14832378011) (lf 1035953267547095140) (lf 972891875701358672) (lf 14832378011)) (node (lf 46734412128323) (lf 1144034160575987788) (lf 46734412128323) (lf 46734412128323)) (node (lf 13282128667113555558440) (lf 12617318499) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3473717) (lf 1153040261929697302) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1597575) (lf 3441003) (lf 1153029267484344352) (lf 1597575)) (node (lf 1026919682362613892) (lf 1144052852273938476) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5839167571) (lf 9372081014206750490710) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 990896381021896716) (lf 811091) (lf 811091))) (node (node (lf 10403045515) (lf 1008905279020367879) (lf 7969822198936891752496) (lf 10403045515)) (node (lf 7583703057) (lf 981886979388424246) (lf 7583703057) (lf 7583703057)) (node (lf 14564384921) (lf 1022405086275698708) (lf 14564384921) (lf 14564384921)) (node (lf 2056411) (lf 1153043559927758862) (lf 2056411) (lf 2056411))) (node (node (lf 84023517546404981246148614) (lf 1089620) (lf 120960239239248) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 139650460008506) (lf 1531963) (lf 1531963)) (node (lf 123709890961569) (lf 1022413883576811558) (lf 123709890961569) (lf 123709890961569)) (node (lf 3211535) (lf 6051225692985136201750) (lf 3211535) (lf 3211535))) (node (node (lf 14832607373) (lf 1144052852273938439) (lf 14832607373) (lf 14832607373)) (node (lf 12027664485213765386246) (lf 15301640276) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1941731) (lf 124807723941956) (lf 1941731) (lf 1941731)) (node (lf 3522881) (lf 990882088310046746) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1613957) (lf 3449251) (lf 6789194542823244169252) (lf 1613957)) (node (lf 3825541157) (lf 98961684267060) (lf 3825541157) (lf 3825541157)) (node (lf 12544308436063486509076) (lf 9298240000213807661152) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859763) (lf 5682272792713718054926) (lf 1859763) (lf 1859763))) (node (node (lf 1187857) (lf 1089590) (lf 1153025970023153712) (lf 1187857)) (node (lf 12550824099) (lf 15301640246) (lf 12550824099) (lf 12550824099)) (node (lf 122610245066955) (lf 1022413882503069718) (lf 122610245066955) (lf 122610245066955)) (node (lf 9335178535360133824700) (lf 7305604288900155785236) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10805780631) (lf 17046757502) (lf 1153030369009254462) (lf 10805780631)) (node (lf 16980091067) (lf 8855419042361449857082) (lf 16980091067) (lf 16980091067)) (node (lf 811075) (lf 1022424879364341808) (lf 811075) (lf 811075)) (node (lf 3326231) (lf 846767999477399574) (lf 3326231) (lf 3326231))) (node (node (lf 14966841505) (lf 102259682132012) (lf 14966841505) (lf 14966841505)) (node (lf 7047028807) (lf 138553095848026) (lf 7047028807) (lf 7047028807)) (node (lf 7584194637) (lf 1022439175700070488) (lf 7584194637) (lf 7584194637)) (node (lf 3440973) (lf 7969849208440028119066) (lf 3440973) (lf 3440973)))) (node (node (node (lf 598033) (lf 3539327) (lf 140750106165284) (lf 598033)) (node (lf 1400995) (lf 1008905279020630068) (lf 1400995) (lf 1400995)) (node (lf 122610110882003) (lf 1022405085738827788) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800679) (lf 6493992582353198022670) (lf 8523800679) (lf 8523800679))) (node (node (lf 11879456909) (lf 102260219002887) (lf 1153043562209460272) (lf 11879456909)) (node (lf 103916265447573) (lf 1135024762163740726) (lf 103916265447573) (lf 103916265447573)) (node (lf 69825498701911) (lf 1022435873004388378) (lf 69825498701911) (lf 69825498701911)) (node (lf 141304359002337) (lf 6789194534027151147028) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1269907) (lf 1035947770123173978) (lf 972885278631592004) (lf 1269907)) (node (lf 175926021652528) (lf 15033172044) (lf 175926021652528) (lf 175926021652528)) (node (lf 9003074083391570215076) (lf 124809335210040) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 999902481436360726) (lf 3309861) (lf 3309861))) (node (node (lf 999903581216882830) (lf 139646433067052) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 5167996939) (lf 139654889193596) (lf 5167996939) (lf 5167996939)) (node (lf 16175194343) (lf 7674512144379207122956) (lf 16175194343) (lf 16175194343)) (node (lf 3211609) (lf 6125057710773940551712) (lf 3211609) (lf 3211609))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 972880884343177248) (lf 155659)) (node (lf 55528894308389) (lf 1144031961552699436) (lf 55528894308389) (lf 55528894308389)) (node (lf 12396644407632368042000) (lf 8855419057754612645974) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1153054011731837136) (lf 1153018271025725452) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1138699) (lf 139646432804869) (lf 828753597881057318) (lf 1138699)) (node (lf 855780697633505422) (lf 9371954894725486215220) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 53332287348821) (lf 1022408384407977998) (lf 53332287348821) (lf 53332287348821)) (node (lf 140753999134904) (lf 1153029266276384782) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 7748434236364146507923) (lf 117656804573260) (lf 891817192441036862) (lf 7748434236364146507923)) (node (lf 93696104730989123407855638) (lf 1026922976333365306) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 123710025212121) (lf 1022413883442593828) (lf 123710025212121) (lf 123710025212121)) (node (lf 3178761) (lf 990899680093700116) (lf 3178761) (lf 3178761))) (node (node (lf 12684845197) (lf 1135032458745249799) (lf 140752254009424) (lf 12684845197)) (node (lf 55531042086981) (lf 1135030259721961548) (lf 55531042086981) (lf 55531042086981)) (node (lf 893027) (lf 17181409403) (lf 893027) (lf 893027)) (node (lf 3178809) (lf 140747555536918) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335443) (lf 3408241) (lf 990910676015448096) (lf 1335443)) (node (lf 10847144904496058220550) (lf 1035926877187260468) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14430134467) (lf 9371954915616207143002) (lf 14430134467) (lf 14430134467)) (node (lf 2023669) (lf 882782499758440460) (lf 2023669) (lf 2023669))) (node (node (lf 42334217674763) (lf 1026919680147488820) (lf 1153022671488221232) (lf 42334217674763)) (node (lf 131953274978448) (lf 1144016568389681206) (lf 131953274978448) (lf 131953274978448)) (node (lf 1794139) (lf 1022418280415428628) (lf 1794139) (lf 1794139)) (node (lf 1711436586065756268) (lf 6789077440436839301140) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1253401) (lf 14630821978) (lf 999917877149286488) (lf 1253401)) (node (lf 11585104749883086422042) (lf 1026922976333430842) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 141302345441489) (lf 1022424878693253158) (lf 141302345441489) (lf 141302345441489)) (node (lf 3326223) (lf 6051252714582900473878) (lf 3326223) (lf 3326223))) (node (node (lf 990895282853200012) (lf 981883680853491756) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 127007083520195) (lf 17046683732) (lf 127007083520195) (lf 127007083520195)) (node (lf 1958115) (lf 1022435875957178438) (lf 1958115) (lf 1958115)) (node (lf 3195205) (lf 7674638252865355120666) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 3391869) (lf 7969786163542802956324) (lf 319495)) (node (lf 7046897705) (lf 1035926877187440692) (lf 7046897705) (lf 7046897705)) (node (lf 52232775721031) (lf 9298240002412830916708) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566549) (lf 7231799294908138962958) (lf 8389566549) (lf 8389566549))) (node (node (lf 5435957263) (lf 125353251864630) (lf 1153029268558086192) (lf 5435957263)) (node (lf 29140480991253) (lf 17046683702) (lf 29140480991253) (lf 29140480991253)) (node (lf 9224371956933029675210) (lf 1022424877619511318) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902398014) (lf 846764700808249364) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 14563877013) (lf 125351037140999) (lf 999920076306759742) (lf 14563877013)) (node (lf 4228341815) (lf 8855446063959214129210) (lf 4228341815) (lf 4228341815)) (node (lf 1859779) (lf 124809335144496) (lf 1859779) (lf 1859779)) (node (lf 3277083) (lf 7231916392896497319958) (lf 3277083) (lf 3277083))) (node (node (lf 12819062927) (lf 981886979388424236) (lf 12819062927) (lf 12819062927)) (node (lf 5973352521) (lf 131956428636256) (lf 5973352521) (lf 5973352521)) (node (lf 7315693613) (lf 15235514472) (lf 7315693613) (lf 7315693613)) (node (lf 3211601) (lf 882790196339834906) (lf 3211601) (lf 3211601)))) (node (node (node (lf 79791760605869320014184452) (lf 8925921324) (lf 7674728330355460833316) (lf 79791760605869320014184452)) (node (lf 12550758539) (lf 1144013269855010868) (lf 12550758539) (lf 12550758539)) (node (lf 135804653084887) (lf 1022418279878557708) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986798647) (lf 1153012773601722382) (lf 7986798647) (lf 7986798647))) (node (node (lf 14027202705) (lf 1008908577555300357) (lf 140750106329144) (lf 14027202705)) (node (lf 103915996881045) (lf 1080983764853276726) (lf 103915996881045) (lf 103915996881045)) (node (lf 15101321431) (lf 1022407286104293408) (lf 15101321431) (lf 15101321431)) (node (lf 17249050865) (lf 7231952420594004721684) (lf 17249050865) (lf 17249050865))) (node (node (lf 12550627475) (lf 1026943869269082208) (lf 1153043563551637572) (lf 12550627475)) (node (lf 175925618933792) (lf 17046683724) (lf 175925618933792) (lf 175925618933792)) (node (lf 108203214782563297027211302) (lf 124807321976894) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3227943) (lf 7969849206241004863510) (lf 3227943) (lf 3227943))) (node (node (lf 1297089471455625232) (lf 15033172012) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 14698504331) (lf 1144031961552699476) (lf 14698504331) (lf 14698504331)) (node (lf 1958119) (lf 7010438364923710062604) (lf 1958119) (lf 1958119)) (node (lf 3342681) (lf 738678306798600224) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 548883) (lf 3457383) (lf 7231979448788838760480) (lf 548883)) (node (lf 88255274414894044227608580) (lf 1144034160575987756) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 132506252353681) (lf 8855446079352376918102) (lf 132506252353681) (lf 132506252353681)) (node (lf 1153054011597390000) (lf 936852085981970444) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 5033271307) (lf 98964972421172) (lf 103365233934374) (lf 5033271307)) (node (lf 1071961176731336846) (lf 9371981916323250487348) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 53332287332425) (lf 124807187382286) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753864687800) (lf 1153035863346249742) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 10182836929063844724740) (lf 123154362794060) (lf 104466221957182) (lf 10182836929063844724740)) (node (lf 31339772813353) (lf 12482936890) (lf 31339772813353) (lf 31339772813353)) (node (lf 123710025179345) (lf 1022424878559035428) (lf 123710025179345) (lf 123710025179345)) (node (lf 3293449) (lf 990910675210141716) (lf 3293449) (lf 3293449))) (node (node (lf 12684894357) (lf 1135033558861054054) (lf 120960775422040) (lf 12684894357)) (node (lf 97926681115943860034904068) (lf 1144039658134208588) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 1007727) (lf 124807321288766) (lf 1007727) (lf 1007727)) (node (lf 3440955) (lf 7305631313796454940698) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1089541) (lf 3539313) (lf 140752253616160) (lf 1089541)) (node (lf 15503515811) (lf 102266661453876) (lf 15503515811) (lf 15503515811)) (node (lf 48933972369477) (lf 9298239996915272777818) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007219) (lf 1153040261258608652) (lf 2007219) (lf 2007219))) (node (node (lf 9887797121270329483268) (lf 1080962874132037639) (lf 999902483181191216) (lf 9887797121270329483268)) (node (lf 3557187619) (lf 123151745384502) (lf 3557187619) (lf 3557187619)) (node (lf 12765696388194831515674) (lf 1022431474555158548) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 208915598835820) (lf 990874391325884436) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 5972893719) (lf 15301927012) (lf 17181671612) (lf 5972893719)) (node (lf 103916399648923) (lf 8043744288718243676218) (lf 103916399648923) (lf 103916399648923)) (node (lf 9445746397716005191888) (lf 124809335062566) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3277077) (lf 7969714098252183502870) (lf 3277077) (lf 3277077))) (node (node (lf 10805797007) (lf 1144013269854748716) (lf 10805797007) (lf 10805797007)) (node (lf 1035937878814244998) (lf 126458199326806) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1859787) (lf 140752723689542) (lf 1859787) (lf 1859787)) (node (lf 3342661) (lf 1153022670011826202) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1368199) (lf 3506557) (lf 7231952429390097743908) (lf 1368199)) (node (lf 11879653541) (lf 117659824472116) (lf 11879653541) (lf 11879653541)) (node (lf 52232641470487) (lf 9372081028500401651824) (lf 52232641470487) (lf 52232641470487)) (node (lf 7852433461) (lf 1153003977508569102) (lf 7852433461) (lf 7852433461))) (node (node (lf 3288604689) (lf 138546787041285) (lf 936845486496284720) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 126450682986550) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224371956382669815962) (lf 124809334931478) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141304358887647) (lf 8191075026037589147668) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1269787) (lf 139647037456468) (lf 140750239891518) (lf 1269787)) (node (lf 1564859) (lf 9298185936127558189114) (lf 1564859) (lf 1564859)) (node (lf 57731139018789) (lf 140749300523056) (lf 57731139018789) (lf 57731139018789)) (node (lf 3277089) (lf 7969822184643240591382) (lf 3277089) (lf 3277089))) (node (node (lf 14966513807) (lf 1144016568389681196) (lf 14966513807) (lf 14966513807)) (node (lf 14027399367) (lf 131956697071716) (lf 14027399367) (lf 14027399367)) (node (lf 16175177957) (lf 17181925480) (lf 16175177957) (lf 16175177957)) (node (lf 3375445) (lf 1153035864151556122) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1646727) (lf 117656804573228) (lf 990906278237306916) (lf 1646727)) (node (lf 11068532859376786292748) (lf 8855401024664405458996) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 122609976631447) (lf 1022424876948422668) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023639) (lf 7674674275065304383502) (lf 2023639) (lf 2023639))) (node (node (lf 1812111379) (lf 1035930177937129530) (lf 855785091249979448) (lf 1812111379)) (node (lf 9002839869819446395028) (lf 1135030259721961526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 17114587355) (lf 103364831240224) (lf 17114587355) (lf 17114587355)) (node (lf 1157564759124345056) (lf 828743702276407316) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 12550627475) (lf 1080987063388209157) (lf 1153035867104346182) (lf 12550627475)) (node (lf 13356277955) (lf 126450682986572) (lf 13356277955) (lf 13356277955)) (node (lf 1108016365720846502) (lf 114361826566224) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440941) (lf 882787997316579350) (lf 3440941) (lf 3440941))) (node (node (lf 1335331) (lf 17046683692) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 1080987063388209236) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454063665) (lf 7674539165976971395084) (lf 62129454063665) (lf 62129454063665)) (node (lf 3473755) (lf 7674638256163890004000) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 1204357) (lf 3309929) (lf 8191210140623480274976) (lf 1204357)) (node (lf 810740302977712260) (lf 1144037459110920236) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 131956429430928) (lf 8855464093750886432854) (lf 131956429430928) (lf 131956429430928)) (node (lf 958515) (lf 140750105968652) (lf 958515) (lf 958515))) (node (node (lf 9597722763) (lf 12080701492) (lf 999920074696146982) (lf 9597722763)) (node (lf 62125695672361) (lf 102259682132022) (lf 62125695672361) (lf 62125695672361)) (node (lf 12691792317210438467608) (lf 124809334865934) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007707) (lf 1153040261392826382) (lf 1007707) (lf 1007707))) (node (node (lf 810731505810817156) (lf 139646433067013) (lf 972886383780364358) (lf 810731505810817156)) (node (lf 11511025036863824265240) (lf 125356808634426) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 123710025113761) (lf 124809335046180) (lf 123710025113761) (lf 123710025113761)) (node (lf 3244301) (lf 140752253517844) (lf 3244301) (lf 3244301))) (node (node (lf 14832607393) (lf 1144046255673950320) (lf 140752388325470) (lf 14832607393)) (node (lf 1026930679425286276) (lf 1144052852273938508) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 811051) (lf 1022431477776384068) (lf 811051) (lf 811051)) (node (lf 3350935) (lf 6493992588950267789338) (lf 3350935) (lf 3350935)))) (node (node (node (lf 565253) (lf 3473779) (lf 846768000416923684) (lf 565253)) (node (lf 3288670247) (lf 8412553066105004310580) (lf 3288670247) (lf 3288670247)) (node (lf 64327135043605) (lf 8855464099248444571744) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023603) (lf 140746884448268) (lf 2023603) (lf 2023603))) (node (node (lf 1215980696489771014) (lf 102263507337270) (lf 7674701315354766327856) (lf 1215980696489771014)) (node (lf 3959840803) (lf 688182) (lf 3959840803) (lf 3959840803)) (node (lf 122610379350171) (lf 140752723279892) (lf 122610379350171) (lf 122610379350171)) (node (lf 139104127525053) (lf 6051225691885624573972) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3825475609) (lf 16107233392) (lf 7674728344649111994430) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 9298122885732774887482) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9445746397715736690848) (lf 1022418282294476848) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3211543) (lf 7231862349700968775702) (lf 3211543) (lf 3211543))) (node (node (lf 12819112087) (lf 5637586988) (lf 12819112087) (lf 12819112087)) (node (lf 1646665) (lf 123159932829786) (lf 1646665) (lf 1646665)) (node (lf 9224444023323630321834) (lf 1022439175163199568) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3260743) (lf 120958896783386) (lf 3260743) (lf 3260743)))) (node (node (node (lf 598023) (lf 3408255) (lf 936852087592583204) (lf 598023)) (node (lf 1400875) (lf 131953475846196) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151174) (lf 1022395190134030348) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 7674566188674247294990) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805715087) (lf 102263507484730) (lf 1153040263674527792) (lf 10805715087)) (node (lf 103915996995749) (lf 981902372551442486) (lf 103915996995749) (lf 103915996995749)) (node (lf 138553499295962) (lf 103364428587034) (lf 138553499295962) (lf 138553499295962)) (node (lf 9445881521099733975230) (lf 6789140490831622602772) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1270064574753816586) (lf 1135024762902249558) (lf 7969930296323065118788) (lf 1270064574753816586)) (node (lf 4228325425) (lf 9372080998813587701818) (lf 4228325425) (lf 4228325425)) (node (lf 107598678076771388835266596) (lf 1022421581366280248) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3506467) (lf 891816090379272214) (lf 3506467) (lf 3506467))) (node (node (lf 999887088542466190) (lf 123151745384492) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 14564335817) (lf 138553901154406) (lf 14564335817) (lf 14564335817)) (node (lf 1957999) (lf 1152999579327774732) (lf 1957999) (lf 1957999)) (node (lf 3539285) (lf 120956614672410) (lf 3539285) (lf 3539285)))) (node (node (node (lf 1646725) (lf 123154228576300) (lf 972867686445547556) (lf 1646725)) (node (lf 11879669903) (lf 8412697181293080428596) (lf 11879669903) (lf 11879669903)) (node (lf 135804116066455) (lf 124809334849548) (lf 135804116066455) (lf 135804116066455)) (node (lf 17249001689) (lf 936852086116188174) (lf 17249001689) (lf 17249001689))) (node (node (lf 10403094675) (lf 1135009369000722439) (lf 990906279579484216) (lf 10403094675)) (node (lf 34638441930791) (lf 1144040757645852726) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332690018385) (lf 1022425977802244128) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227907) (lf 120958896734228) (lf 3227907) (lf 3227907))) (node (node (lf 14698373275) (lf 1135030260460388448) (lf 1153043563685855302) (lf 14698373275)) (node (lf 14161600707) (lf 1144031961552699468) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498697) (lf 14765490275) (lf 57731273498697) (lf 57731273498697)) (node (lf 3260721) (lf 1153035863883120662) (lf 3260721) (lf 3260721))) (node (node (lf 11208532131) (lf 126450682986540) (lf 11208532131) (lf 11208532131)) (node (lf 12249124497688531386380) (lf 1144039658134208596) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312604388730732592) (lf 990879888347234316) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3318163) (lf 792721502327144480) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90119) (lf 3514795) (lf 8191183119025716002848) (lf 90119)) (node (lf 8338730055520019054755) (lf 1008923970718318636) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 53331750395921) (lf 1144046255204073556) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419347121) (lf 7231916387398939181068) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1646745) (lf 138546786959365) (lf 7969786164642314584102) (lf 1646745)) (node (lf 16040468623) (lf 8412724202890844700724) (lf 16040468623) (lf 16040468623)) (node (lf 9076798002144061472918) (lf 1022399588314824718) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443449529) (lf 990896381156114446) (lf 16443449529) (lf 16443449529))) (node (node (lf 14161207443) (lf 1089612) (lf 999900279326097464) (lf 14161207443)) (node (lf 65425170161703) (lf 102260219150394) (lf 65425170161703) (lf 65425170161703)) (node (lf 1585320401457315872) (lf 124805308022816) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3514795) (lf 990896381558767636) (lf 3514795) (lf 3514795))) (node (node (lf 10403094669) (lf 1035953267681312868) (lf 1153040265822011472) (lf 10403094669)) (node (lf 55531042021443) (lf 1026943867054456908) (lf 55531042021443) (lf 55531042021443)) (node (lf 13282160193960348811304) (lf 15235252328) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3522869) (lf 999920073622405142) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1204363) (lf 3457387) (lf 990906277968871456) (lf 1204363)) (node (lf 1368103) (lf 12080037940) (lf 1368103) (lf 1368103)) (node (lf 6107603027) (lf 8412724223781565628506) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 1153025967607234572) (lf 811059) (lf 811059))) (node (node (lf 13624270987) (lf 1008905281637974068) (lf 990893084902883376) (lf 13624270987)) (node (lf 11216124826914660876304) (lf 1008908577555300406) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 15101272265) (lf 1022407285298987028) (lf 15101272265) (lf 15101272265)) (node (lf 2056379) (lf 140747018665998) (lf 2056379) (lf 2056379))) (node (node (lf 14429659287) (lf 1106004) (lf 999913479102775376) (lf 14429659287)) (node (lf 11585104751532957909034) (lf 963872580610719802) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 141302345474257) (lf 1022418281623388198) (lf 141302345474257) (lf 141302345474257)) (node (lf 3244303) (lf 846761402407534614) (lf 3244303) (lf 3244303))) (node (node (lf 846764701211852940) (lf 1144052852877934716) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12027736542807803314182) (lf 15435874388) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 2056429) (lf 140752723673156) (lf 2056429) (lf 2056429)) (node (lf 3547567) (lf 846767999745835034) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1105927) (lf 3187075) (lf 846773497975144484) (lf 1105927)) (node (lf 7046766629) (lf 981883680853688372) (lf 7046766629) (lf 7046766629)) (node (lf 1761367) (lf 9372026976508780085344) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 5903633721598635327502) (lf 1728691) (lf 1728691))) (node (node (lf 1140973581) (lf 1105974) (lf 7674728336952530599984) (lf 1140973581)) (node (lf 12550824083) (lf 15435874358) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066907) (lf 1022418280549646358) (lf 122610245066907) (lf 122610245066907)) (node (lf 2089087) (lf 7969687075554907602964) (lf 2089087) (lf 2089087))) (node (node (lf 12416393367) (lf 117656804573268) (lf 990906279982137406) (lf 12416393367)) (node (lf 16980091061) (lf 9298140900131284402234) (lf 16980091061) (lf 16980091061)) (node (lf 811043) (lf 1022425978875985968) (lf 811043) (lf 811043)) (node (lf 3162395) (lf 7305658333195195957270) (lf 3162395) (lf 3162395))) (node (node (lf 10403111055) (lf 12482723884) (lf 10403111055) (lf 10403111055)) (node (lf 5436416069) (lf 139652607492186) (lf 5436416069) (lf 5436416069)) (node (lf 7584194605) (lf 124809066119256) (lf 7584194605) (lf 7584194605)) (node (lf 3457357) (lf 1153025968546758682) (lf 3457357) (lf 3457357)))) (node (node (node (lf 335897) (lf 9060139013) (lf 7231979450987862016036) (lf 335897)) (node (lf 1532075) (lf 1026919677798547508) (lf 1532075) (lf 1532075)) (node (lf 119311441748167) (lf 1022407284762116108) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800663) (lf 846766899428884494) (lf 8523800663) (lf 8523800663))) (node (node (lf 14026940557) (lf 102263641767994) (lf 140749300367408) (lf 14026940557)) (node (lf 101716973625493) (lf 1144031961552699446) (lf 101716973625493) (lf 101716973625493)) (node (lf 69825364451415) (lf 124809334964250) (lf 69825364451415) (lf 69825364451415)) (node (lf 17249067249) (lf 7674638249566820237332) (lf 17249067249) (lf 17249067249))) (node (node (lf 1269899) (lf 1135026961791287386) (lf 999920076709412932) (lf 1269899)) (node (lf 175926021652512) (lf 15301640268) (lf 175926021652512) (lf 175926021652512)) (node (lf 1892455) (lf 124806918635576) (lf 1892455) (lf 1892455)) (node (lf 3326245) (lf 140750106050582) (lf 3326245) (lf 3326245))) (node (node (lf 1318945) (lf 688172) (lf 1318945) (lf 1318945)) (node (lf 6107521091) (lf 1026938369496236116) (lf 6107521091) (lf 6107521091)) (node (lf 17114734831) (lf 5903633720499123699724) (lf 17114734831) (lf 17114734831)) (node (lf 3227993) (lf 6493992592248802672672) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 120958896832544) (lf 286731)) (node (lf 55528894341157) (lf 1008926169741606956) (lf 55528894341157) (lf 55528894341157)) (node (lf 12396716465226405969936) (lf 9298140915524447191126) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1153054011731837104) (lf 7674674273965792755724) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1006739467) (lf 139646903238700) (lf 855787294433984550) (lf 1006739467)) (node (lf 1071961176731369638) (lf 8855464075059188760628) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 48934106603593) (lf 1022413881966198798) (lf 48934106603593) (lf 48934106603593)) (node (lf 1153056760913395896) (lf 1153030365788028942) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 1220629) (lf 119855827861580) (lf 936853188714823742) (lf 1220629)) (node (lf 93696104730989123407757334) (lf 1080966172667117626) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 123710025212113) (lf 1022418281489170468) (lf 123710025212113) (lf 123710025212113)) (node (lf 3211529) (lf 1153029266679037972) (lf 3211529) (lf 3211529))) (node (node (lf 14832328845) (lf 1144039658604183652) (lf 1153043564356943952) (lf 14832328845)) (node (lf 97926090784102505085681668) (lf 1144037459110920268) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 893003) (lf 17181925564) (lf 893003) (lf 893003)) (node (lf 3277113) (lf 6051252716781923729434) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3457393) (lf 1153040262600785952) (lf 1597587)) (node (lf 88859811120682653817520134) (lf 1080962874132054068) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14430134419) (lf 8486529214475047567450) (lf 14430134419) (lf 14430134419)) (node (lf 2056437) (lf 990906276626694156) (lf 2056437) (lf 2056437))) (node (node (lf 42334217707533) (lf 1035926879268028468) (lf 882808892869345328) (lf 42334217707533)) (node (lf 1466419) (lf 622646) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002698) (lf 103364025933844) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 208915598884980) (lf 846759203250028564) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1677910037) (lf 14630838362) (lf 118759873118296) (lf 1677910037)) (node (lf 105016045559987) (lf 1080966172667183162) (lf 105016045559987) (lf 105016045559987)) (node (lf 123709622460577) (lf 1022425978204897318) (lf 123709622460577) (lf 123709622460577)) (node (lf 3178773) (lf 6493974572352735019030) (lf 3178773) (lf 3178773))) (node (node (lf 990895282450497676) (lf 1008905279020367916) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 127008023060679) (lf 119861129461846) (lf 127008023060679) (lf 127008023060679)) (node (lf 2056431) (lf 124809335324742) (lf 2056431) (lf 2056431)) (node (lf 3227973) (lf 7969786158045244817434) (lf 3227973) (lf 3227973)))) (node (node (node (lf 581639) (lf 3416479) (lf 990888686051000356) (lf 581639)) (node (lf 11342766245) (lf 1080962874132234292) (lf 11342766245) (lf 11342766245)) (node (lf 65427317923927) (lf 9372026978707803340900) (lf 65427317923927) (lf 65427317923927)) (node (lf 8389566517) (lf 7305586271203111387150) (lf 8389566517) (lf 8389566517))) (node (node (lf 2214731789) (lf 126452763508790) (lf 891809490222497840) (lf 2214731789)) (node (lf 31339638464533) (lf 117653516222518) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675162) (lf 1022425977131155478) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544365527102) (lf 7674566191972782178324) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 12416458905) (lf 138547525812308) (lf 120959030591550) (lf 12416458905)) (node (lf 8523341883) (lf 9298167921729048674362) (lf 8523341883) (lf 8523341883)) (node (lf 1859747) (lf 124806381764656) (lf 1859747) (lf 1859747)) (node (lf 3178785) (lf 7674638250666331865110) (lf 3178785) (lf 3178785))) (node (node (lf 14966546575) (lf 1008908577555300396) (lf 14966546575) (lf 14966546575)) (node (lf 7047094345) (lf 138553498501216) (lf 7047094345) (lf 7047094345)) (node (lf 8389501005) (lf 17181728988) (lf 8389501005) (lf 8389501005)) (node (lf 3244369) (lf 1153029267081691162) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1187975) (lf 8926101548) (lf 882795693897973796) (lf 1187975)) (node (lf 24741897609229) (lf 8043744285419708792884) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610110881943) (lf 103363489062924) (lf 122610110881943) (lf 122610110881943)) (node (lf 7986667575) (lf 7674638246268285353998) (lf 7986667575) (lf 7986667575))) (node (node (lf 7674638256168252850316) (lf 1008908577555300359) (lf 7674701319752812838968) (lf 7674638256168252850316)) (node (lf 6936804533563976614036) (lf 1135026961187029046) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 17114603743) (lf 1022408385615937568) (lf 17114603743) (lf 17114603743)) (node (lf 17249050849) (lf 7305739396888977145876) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550627467) (lf 1026943867054456839) (lf 140750642544708) (lf 12550627467)) (node (lf 1597507) (lf 119852807913548) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 107764756799556) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309863) (lf 990896381692985366) (lf 3309863) (lf 3309863))) (node (node (lf 1319065) (lf 15301640236) (lf 1319065) (lf 1319065)) (node (lf 119860392116362) (lf 1080983764853276756) (lf 119860392116362) (lf 119860392116362)) (node (lf 2089199) (lf 990874390789013516) (lf 2089199) (lf 2089199)) (node (lf 3359067) (lf 1153011675298037792) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548899) (lf 3178857) (lf 7674701306558673305632) (lf 548899)) (node (lf 125905424130211) (lf 1035951066443415596) (lf 125905424130211) (lf 125905424130211)) (node (lf 131956429430984) (lf 9298167937122211463254) (lf 131956429430984) (lf 131956429430984)) (node (lf 974965) (lf 972880883000999948) (lf 974965) (lf 974965))) (node (node (lf 1812062219) (lf 98965106638900) (lf 140750106181670) (lf 1812062219)) (node (lf 1071961176328683662) (lf 9298239976024551850036) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 53332287332377) (lf 1022424877082640398) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056315) (lf 990910674807488526) (lf 2056315) (lf 2056315))) (node (node (lf 10182981044251920580612) (lf 125353251864652) (lf 140750240579646) (lf 10182981044251920580612)) (node (lf 3825655849) (lf 117660227125306) (lf 3825655849) (lf 3825655849)) (node (lf 141302345490649) (lf 1022425978070679588) (lf 141302345490649) (lf 141302345490649)) (node (lf 3326217) (lf 1153040261795479572) (lf 3326217) (lf 3326217))) (node (node (lf 14832378005) (lf 1135033558995271782) (lf 140752254074968) (lf 14832378005)) (node (lf 125907571876035) (lf 1080990361923141708) (lf 125907571876035) (lf 125907571876035)) (node (lf 909387) (lf 140750239850558) (lf 909387) (lf 909387)) (node (lf 3473723) (lf 7969714100451206758426) (lf 3473723) (lf 3473723)))) (node (node (node (lf 106501) (lf 3359091) (lf 1153043561135718432) (lf 106501)) (node (lf 1035920284480454790) (lf 7896044232040197341236) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 46734814781461) (lf 9372026973210245202010) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056439) (lf 120955675148300) (lf 2056439) (lf 2056439))) (node (node (lf 79174300680324) (lf 1144013270325116980) (lf 103365905023024) (lf 79174300680324)) (node (lf 3557187603) (lf 126450682921014) (lf 3557187603) (lf 3557187603)) (node (lf 104576584825607806998102042) (lf 1022435872601735188) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224719037) (lf 675621314945531924) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2214797333) (lf 15435874309) (lf 122058408001630) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 8265105217603160948794) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8302034753247350751392) (lf 124805710676006) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3293461) (lf 720658410730946582) (lf 3293461) (lf 3293461))) (node (node (lf 12819112091) (lf 102258474139692) (lf 12819112091) (lf 12819112091)) (node (lf 8486466154191170060422) (lf 131955757547606) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1859755) (lf 140754334302278) (lf 1859755) (lf 1859755)) (node (lf 3162439) (lf 882808891392950298) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1630343) (lf 3539325) (lf 990893084097576996) (lf 1630343)) (node (lf 12416524453) (lf 119858847760436) (lf 12416524453) (lf 12416524453)) (node (lf 52232641372183) (lf 16845865059) (lf 52232641372183) (lf 52232641372183)) (node (lf 2072821) (lf 693632414920163342) (lf 2072821) (lf 2072821))) (node (node (lf 5436088337) (lf 138547391594550) (lf 1153035865627951152) (lf 5436088337)) (node (lf 103916265447603) (lf 131948912214070) (lf 103916265447603) (lf 103916265447603)) (node (lf 15101305051) (lf 1022439171270885398) (lf 15101305051) (lf 15101305051)) (node (lf 141304358756543) (lf 720657311219318804) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 50031738707987) (lf 1026938371845161046) (lf 7674737355146901635140) (lf 50031738707987)) (node (lf 17114325179) (lf 9371972912422530613306) (lf 17114325179) (lf 17114325179)) (node (lf 64328208785445) (lf 140754334122032) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326241) (lf 990893083158052886) (lf 3326241) (lf 3326241))) (node (node (lf 14966841495) (lf 622636) (lf 14966841495) (lf 14966841495)) (node (lf 14564270279) (lf 138553766936676) (lf 14564270279) (lf 14564270279)) (node (lf 16980517101) (lf 5903597691702104670220) (lf 16980517101) (lf 16980517101)) (node (lf 3424597) (lf 8191327230915257237530) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1187973) (lf 119855693643820) (lf 936838889426518052) (lf 1187973)) (node (lf 11068532857727317475340) (lf 9298122882434240004148) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 118211661586583) (lf 1022425976460066828) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 1153022669206519822) (lf 17114783975) (lf 17114783975))) (node (node (lf 1812127763) (lf 1080966174076698682) (lf 1153025970560024632) (lf 1812127763)) (node (lf 9002857884217955877012) (lf 1144037459110920246) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 17114587351) (lf 124807187529760) (lf 17114587351) (lf 17114587351)) (node (lf 3162371) (lf 855787293226024980) (lf 3162371) (lf 3162371))) (node (node (lf 14698111123) (lf 1080987063388209159) (lf 990910678565584966) (lf 14698111123)) (node (lf 13624713411) (lf 131948912214092) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 124808529936464) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3457325) (lf 990900779739562006) (lf 3457325) (lf 3457325))) (node (node (lf 2617548835) (lf 117653516222508) (lf 2617548835) (lf 2617548835)) (node (lf 59928820162629) (lf 1135030259721961556) (lf 59928820162629) (lf 59928820162629)) (node (lf 13577312605488510992464) (lf 6493974566855176880140) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3490139) (lf 7969786161343779700768) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 1138823) (lf 3342697) (lf 1153025968949411872) (lf 1138823)) (node (lf 1026913085091496068) (lf 1144039658134208556) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 1080987069898621072) (lf 9371972927815693402198) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974947) (lf 7231979437793722482700) (lf 974947) (lf 974947))) (node (node (lf 10403029131) (lf 98961684070407) (lf 140752253665318) (lf 10403029131)) (node (lf 3288702993) (lf 12482723894) (lf 3288702993) (lf 3288702993)) (node (lf 12691792317210304249880) (lf 124804100063246) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 1007675) (lf 999920073085534222) (lf 1007675) (lf 1007675))) (node (node (lf 1237015) (lf 139646903238732) (lf 999907981544636486) (lf 1237015)) (node (lf 12416622761) (lf 126456320278586) (lf 12416622761) (lf 12416622761)) (node (lf 141302345490593) (lf 124805576458276) (lf 141302345490593) (lf 141302345490593)) (node (lf 3260685) (lf 1153043560330412052) (lf 3260685) (lf 3260685))) (node (node (lf 12684796045) (lf 1144046255808168048) (lf 17181671528) (lf 12684796045)) (node (lf 125357547602052) (lf 14362001492) (lf 125357547602052) (lf 125357547602052)) (node (lf 614443) (lf 1022435875822960708) (lf 614443) (lf 614443)) (node (lf 3375425) (lf 7231862351899992031258) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1155205) (lf 3506547) (lf 7674593222366639472676) (lf 1155205)) (node (lf 3825541159) (lf 8855274923874838855732) (lf 3825541159) (lf 3825541159)) (node (lf 12544308436063486623812) (lf 9371972933313251541088) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2056419) (lf 5534689832924518449166) (lf 2056419) (lf 2056419))) (node (node (lf 148435143614470) (lf 102263641554998) (lf 7969849220534656024624) (lf 148435143614470)) (node (lf 12550840499) (lf 14362001462) (lf 12550840499) (lf 12550840499)) (node (lf 121510733439179) (lf 1022405086409916438) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513900345131228) (lf 6493947549655459119124) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5972959257) (lf 16912523388) (lf 8191237178713918963774) (lf 5972959257)) (node (lf 9224227823600260169882) (lf 9371909862027747311674) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9445746396616225063072) (lf 103365904982064) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3227927) (lf 7674584207470803320854) (lf 3227927) (lf 3227927))) (node (node (lf 14966595735) (lf 123151745204268) (lf 14966595735) (lf 14966595735)) (node (lf 4899528773) (lf 125358956118106) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 124808529248336) (lf 1941613) (lf 1941613)) (node (lf 3293511) (lf 103364428627994) (lf 3293511) (lf 3293511)))) (node (node (node (lf 204805) (lf 3441023) (lf 972880884611612708) (lf 204805)) (node (lf 3959791659) (lf 138550545711156) (lf 3959791659) (lf 3959791659)) (node (lf 103367511432038939215151126) (lf 1022398488668962828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 990879888481452046) (lf 16980549813) (lf 16980549813))) (node (node (lf 11879456911) (lf 12483338298) (lf 999920075367235632) (lf 11879456911)) (node (lf 103915996995733) (lf 1008923970718318646) (lf 103915996995733) (lf 103915996995733)) (node (lf 1826911) (lf 124807187480602) (lf 1826911) (lf 1826911)) (node (lf 9408965512754617893054) (lf 846766899831537684) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 1270064576834265106) (lf 1144031962157006934) (lf 990906280384790596) (lf 1270064576834265106)) (node (lf 4228325409) (lf 688204) (lf 4228325409) (lf 4228325409)) (node (lf 1099008066820260036) (lf 1022424879901212728) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3178789) (lf 936852086653059094) (lf 3178789) (lf 3178789))) (node (node (lf 999903581619568790) (lf 126450682921004) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 972891882211819716) (lf 139653412798566) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 7584211047) (lf 5903624713299868942348) (lf 7584211047) (lf 7584211047)) (node (lf 3424599) (lf 140752253567002) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1253521) (lf 125353251864620) (lf 999920074561929252) (lf 1253521)) (node (lf 12819243175) (lf 8486484157588052852788) (lf 12819243175) (lf 12819243175)) (node (lf 9076798002144061571270) (lf 1022439170599796748) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249001657) (lf 120958896685070) (lf 17249001657) (lf 17249001657))) (node (node (lf 12013707411) (lf 1135009369739460666) (lf 8191291218610912624696) (lf 12013707411)) (node (lf 34638441930775) (lf 1135039055815114806) (lf 34638441930775) (lf 34638441930775)) (node (lf 53332690018337) (lf 1022431475360464928) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260675) (lf 999902481302142996) (lf 3260675) (lf 3260675))) (node (node (lf 10805797013) (lf 1144037459110920197) (lf 140750776762438) (lf 10805797013)) (node (lf 14161633475) (lf 1008926169741606988) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498665) (lf 15235514556) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309873) (lf 990910675344359446) (lf 3309873) (lf 3309873))) (node (node (lf 11476967587) (lf 131948912214060) (lf 11476967587) (lf 11476967587)) (node (lf 12249124496039062568972) (lf 1080990361923141716) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 141303419363537) (lf 720652913172807692) (lf 141303419363537) (lf 141303419363537)) (node (lf 3375457) (lf 1153018272367902752) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155655) (lf 3375461) (lf 1153022670414479392) (lf 155655)) (node (lf 1351717) (lf 1080981565829988396) (lf 1351717) (lf 1351717)) (node (lf 62127843418129) (lf 1144052852273938516) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057660081) (lf 7674638245168773726220) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1646761) (lf 138547391594540) (lf 792724800862027814) (lf 1646761)) (node (lf 12819193999) (lf 8855446060660679245876) (lf 12819193999) (lf 12819193999)) (node (lf 9076798001593970114710) (lf 1022405085873045518) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248755897) (lf 1153025967741452302) (lf 17248755897) (lf 17248755897))) (node (node (lf 12013756563) (lf 1105996) (lf 1153043562746331192) (lf 12013756563)) (node (lf 65424633159703) (lf 981886979388571706) (lf 65424633159703) (lf 65424633159703)) (node (lf 1585320401457250336) (lf 140752723378208) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3547567) (lf 855765300040679444) (lf 3547567) (lf 3547567))) (node (node (lf 12684845205) (lf 1080989263820882020) (lf 999920077514719312) (lf 12684845205)) (node (lf 46734412161093) (lf 1035951066443415628) (lf 46734412161093) (lf 46734412161093)) (node (lf 13282160193960214593576) (lf 17181409379) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3408183) (lf 120956346236950) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335435) (lf 3285391) (lf 936836690403262496) (lf 1335435)) (node (lf 30239321546787) (lf 963869282075590708) (lf 30239321546787) (lf 30239321546787)) (node (lf 6107619411) (lf 8855446081551400173658) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 7674728317161321299980) (lf 679987) (lf 679987))) (node (node (lf 7453250302387237781643) (lf 1026919680013271092) (lf 8191183127821809025072) (lf 7453250302387237781643)) (node (lf 16174686377) (lf 1080966172666970166) (lf 16174686377) (lf 16174686377)) (node (lf 15101272217) (lf 1022408384810631188) (lf 15101272217) (lf 15101272217)) (node (lf 2072701) (lf 5903633724897170210836) (lf 2072701) (lf 2072701))) (node (node (lf 14429642899) (lf 14362386518) (lf 140751448539216) (lf 14429642899)) (node (lf 11585104751532957909018) (lf 981886979388637242) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123709890896033) (lf 103365233893414) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260687) (lf 7231817313704694988822) (lf 3260687) (lf 3260687))) (node (node (lf 990879889287708812) (lf 98961147199532) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 98531217821732469624815622) (lf 16107044948) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1941707) (lf 140754334285892) (lf 1941707) (lf 1941707)) (node (lf 3490115) (lf 846773497304055834) (lf 3490115) (lf 3490115)))) (node (node (node (lf 122887) (lf 3219847) (lf 7231916400593078714404) (lf 122887)) (node (lf 3825606697) (lf 1008905279020564532) (lf 3825606697) (lf 3825606697)) (node (lf 52232775721043) (lf 9372081019704308629600) (lf 52232775721043) (lf 52232775721043)) (node (lf 9224480056518695862450) (lf 6124994650483552600078) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731791) (lf 119855827861558) (lf 7969876242132420296752) (lf 2214731791)) (node (lf 837768498751226002) (lf 16107044918) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610245001371) (lf 103364160151574) (lf 122610245001371) (lf 122610245001371)) (node (lf 14093884496544902529118) (lf 693635713455046676) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14563877015) (lf 119855827861588) (lf 1153035866567475262) (lf 14563877015)) (node (lf 138551150198964) (lf 9371927876426256826426) (lf 138551150198964) (lf 138551150198964)) (node (lf 1876195) (lf 1022431476434206768) (lf 1876195) (lf 1876195)) (node (lf 3195163) (lf 1153012774138593302) (lf 3195163) (lf 3195163))) (node (node (lf 12819062935) (lf 102260219002924) (lf 12819062935) (lf 12819062935)) (node (lf 5973286981) (lf 125359358771296) (lf 5973286981) (lf 5973286981)) (node (lf 8389501029) (lf 140752723837016) (lf 8389501029) (lf 8389501029)) (node (lf 3490125) (lf 7674728324857902694426) (lf 3490125) (lf 3490125)))) (node (node (node (lf 598041) (lf 8926167047) (lf 855774096133701668) (lf 598041)) (node (lf 1400971) (lf 1080962874132299828) (lf 1400971) (lf 1400971)) (node (lf 119311441748119) (lf 1022408384273760268) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800631) (lf 1153011674090078222) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879587985) (lf 963872583764852794) (lf 972880885953790008) (lf 11879587985)) (node (lf 134702591025317) (lf 1008926169741606966) (lf 134702591025317) (lf 134702591025317)) (node (lf 1576329145255452758) (lf 124804905369626) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 17249067233) (lf 990888684977258516) (lf 17249067233) (lf 17249067233))) (node (node (lf 1532059) (lf 1135026961925505114) (lf 120959433244740) (lf 1532059)) (node (lf 175926021586976) (lf 16107044940) (lf 175926021586976) (lf 175926021586976)) (node (lf 65427989127207) (lf 140752723574840) (lf 65427989127207) (lf 65427989127207)) (node (lf 3162407) (lf 7231979443291280621590) (lf 3162407) (lf 3162407))) (node (node (lf 6509830169) (lf 14362001452) (lf 6509830169) (lf 6509830169)) (node (lf 6107521035) (lf 1080981565829988436) (lf 6107521035) (lf 6107521035)) (node (lf 1974511) (lf 6493929530858903093260) (lf 1974511) (lf 1974511)) (node (lf 3277145) (lf 7231862355198526914592) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 548875) (lf 3506533) (lf 103364831281184) (lf 548875)) (node (lf 88253503491431971867082756) (lf 1080983764853276716) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12396716473473078722576) (lf 8412724221582542372950) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1085498367919390896) (lf 855787292689154060) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 1812045835) (lf 139646432804871) (lf 936852087726800934) (lf 1812045835)) (node (lf 1071953479747289230) (lf 9298185932829023305780) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 48934106603545) (lf 1022418280012775438) (lf 48934106603545) (lf 48934106603545)) (node (lf 135256306548920) (lf 990906276760911886) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 46732801122323) (lf 123151745384453) (lf 972881985733853246) (lf 46732801122323)) (node (lf 1515577) (lf 1135009369000869946) (lf 1515577) (lf 1515577)) (node (lf 141302345490653) (lf 103365099675684) (lf 141302345490653) (lf 141302345490653)) (node (lf 3227913) (lf 990906277163565076) (lf 3227913) (lf 3227913))) (node (node (lf 14832607387) (lf 1144039658134208519) (lf 140751447851088) (lf 14832607387)) (node (lf 97926681079912863791333380) (lf 1035953265466703948) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 892971) (lf 1022424880303865918) (lf 892971) (lf 892971)) (node (lf 3359035) (lf 846764701210902554) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1597603) (lf 3482023) (lf 999920074293493792) (lf 1597603)) (node (lf 10847144912192706764806) (lf 1135006070465806388) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14698569923) (lf 8855464095949909688410) (lf 14698569923) (lf 14698569923)) (node (lf 2007267) (lf 1153035863212032012) (lf 2007267) (lf 2007267))) (node (node (lf 9887652990688889487364) (lf 1035926877187244039) (lf 972880885416919088) (lf 9887652990688889487364)) (node (lf 3691421747) (lf 5637767222) (lf 3691421747) (lf 3691421747)) (node (lf 12765696389844703002650) (lf 124807187431444) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 208915598884972) (lf 7010438369321756573716) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 2214797335) (lf 15033491552) (lf 140751985410136) (lf 2214797335)) (node (lf 105016045559963) (lf 1135009369000935482) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345441441) (lf 1022431475763118118) (lf 141302345441441) (lf 141302345441441)) (node (lf 3195157) (lf 6789122477532624715798) (lf 3195157) (lf 3195157))) (node (node (lf 990895282853150860) (lf 1080962874132037676) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 127008023044291) (lf 123159664394326) (lf 127008023044291) (lf 127008023044291)) (node (lf 1958091) (lf 1022439174492110918) (lf 1958091) (lf 1958091)) (node (lf 3260741) (lf 990888685379911706) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1171591) (lf 3441021) (lf 792723701350400036) (lf 1171591)) (node (lf 11879653543) (lf 1144013269854945332) (lf 11879653543) (lf 11879653543)) (node (lf 52232775720983) (lf 9372081021903331885156) (lf 52232775720983) (lf 52232775720983)) (node (lf 7852564565) (lf 7674521152677973508110) (lf 7852564565) (lf 7852564565))) (node (node (lf 3288473613) (lf 126452897726518) (lf 1153030368069730352) (lf 3288473613)) (node (lf 11363716797751741530148) (lf 119852807913526) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9224371956933029609626) (lf 1022431474689376278) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 115457101795695841518534718) (lf 7969714097152671875092) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 14563942553) (lf 139646903238740) (lf 140752253861950) (lf 14563942553)) (node (lf 8523341879) (lf 9371954898024021098554) (lf 8523341879) (lf 8523341879)) (node (lf 1876069) (lf 140749300326448) (lf 1876069) (lf 1876069)) (node (lf 3211553) (lf 990888685111476246) (lf 3211553) (lf 3211553))) (node (node (lf 14966841499) (lf 1080966172666970156) (lf 14966841499) (lf 14966841499)) (node (lf 7047159881) (lf 139653010145376) (lf 7047159881) (lf 7047159881)) (node (lf 8389500973) (lf 17181925596) (lf 8389500973) (lf 8389500973)) (node (lf 3260753) (lf 990906277566218266) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1253511) (lf 1089580) (lf 1153029267752779812) (lf 1253511)) (node (lf 26941055082509) (lf 8265105214304626065460) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441649815) (lf 124807187365900) (lf 119311441649815) (lf 119311441649815)) (node (lf 2089207) (lf 990888684574605326) (lf 2089207) (lf 2089207))) (node (node (lf 1204243) (lf 1026922978548154426) (lf 7969849224932702535736) (lf 1204243)) (node (lf 9002857885867424759972) (lf 1144034160575987766) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202699612375) (lf 1022413883174158368) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304224686305) (lf 7674674278363839266836) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 14698111115) (lf 1026943869403299936) (lf 990906280519008326) (lf 14698111115)) (node (lf 4765294659) (lf 123151745450060) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 124807724630084) (lf 135805189808295) (lf 135805189808295)) (node (lf 3326247) (lf 1153025968278323222) (lf 3326247) (lf 3326247))) (node (node (lf 1319057) (lf 16107044908) (lf 1319057) (lf 1319057)) (node (lf 44535388921925) (lf 1144034160575987796) (lf 44535388921925) (lf 44535388921925)) (node (lf 1974385) (lf 6051225687487578062860) (lf 1974385) (lf 1974385)) (node (lf 3391835) (lf 747685506053357600) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211625) (lf 7969849211738563002400) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 1080987063388209196) (lf 125906229436579) (lf 125906229436579)) (node (lf 123159329702032) (lf 9371954913417183887446) (lf 123159329702032) (lf 123159329702032)) (node (lf 958563) (lf 120958896668684) (lf 958563) (lf 958563))) (node (node (lf 2885804043) (lf 98961147199495) (lf 1153025969352065062) (lf 2885804043)) (node (lf 1450033) (lf 9372026952319524274228) (lf 1450033) (lf 1450033)) (node (lf 103971162662587912732344344) (lf 1022425976594284558) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1024123) (lf 8191327224318187470862) (lf 1024123) (lf 1024123))) (node (node (lf 83418980840614172431630340) (lf 125351037075463) (lf 120959433932868) (lf 83418980840614172431630340)) (node (lf 3825655833) (lf 119859250413626) (lf 3825655833) (lf 3825655833)) (node (lf 123710025179297) (lf 1022431475628900388) (lf 123710025179297) (lf 123710025179297)) (node (lf 3178765) (lf 999920073488187412) (lf 3178765) (lf 3178765))) (node (node (lf 12684894349) (lf 1144040758250029158) (lf 1153043564893814872) (lf 12684894349)) (node (lf 109964384813188) (lf 1144040757645852748) (lf 109964384813188) (lf 109964384813188)) (node (lf 909355) (lf 140754334236734) (lf 909355) (lf 909355)) (node (lf 3506491) (lf 720660609754202138) (lf 3506491) (lf 3506491)))) (node (node (node (lf 172037) (lf 3391859) (lf 140748226625568) (lf 172037)) (node (lf 1384489) (lf 8043618184630142189620) (lf 1384489) (lf 1384489)) (node (lf 64327403610181) (lf 9372081016405773746266) (lf 64327403610181) (lf 64327403610181)) (node (lf 2023651) (lf 140752253452300) (lf 2023651) (lf 2023651))) (node (node (lf 1171471) (lf 1144013269854748679) (lf 140750106263600) (lf 1171471)) (node (lf 3959873587) (lf 131948912148534) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350227) (lf 124809334915092) (lf 122610379350227) (lf 122610379350227)) (node (lf 141304224653501) (lf 1153003977911222292) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 3825410069) (lf 15436144742) (lf 140752388063326) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 8412679170193105797178) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9445746397716005191840) (lf 140752723427366) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3326229) (lf 1153009475603660822) (lf 3326229) (lf 3326229))) (node (node (lf 14966595739) (lf 5100716076) (lf 14966595739) (lf 14966595739)) (node (lf 1035945575462789254) (lf 138552827412566) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 2056363) (lf 1022435876628267088) (lf 2056363) (lf 2056363)) (node (lf 3211591) (lf 936852086921494554) (lf 3211591) (lf 3211591)))) (node (node (node (lf 204807) (lf 3359103) (lf 828752498369429540) (lf 204807)) (node (lf 12416589993) (lf 123157382692916) (lf 12416589993) (lf 12416589993)) (node (lf 65427317907479) (lf 15235252347) (lf 65427317907479) (lf 65427317907479)) (node (lf 2007269) (lf 1153006176531857422) (lf 2007269) (lf 2007269))) (node (node (lf 5436219409) (lf 139646903238710) (lf 990910677089189936) (lf 5436219409)) (node (lf 101716973740197) (lf 138546787287094) (lf 101716973740197) (lf 101716973740197)) (node (lf 16980353243) (lf 124804636934166) (lf 16980353243) (lf 16980353243)) (node (lf 9445881521099734106334) (lf 1153009475469443092) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 50031738707979) (lf 1135024762768031830) (lf 990900782826569796) (lf 50031738707979)) (node (lf 17114325179) (lf 9298239979323086733370) (lf 17114325179) (lf 17114325179)) (node (lf 107598678076773038304280644) (lf 103366441852984) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359011) (lf 855787293360242710) (lf 3359011) (lf 3359011))) (node (node (lf 14966841487) (lf 5637767212) (lf 14966841487) (lf 14966841487)) (node (lf 14027399365) (lf 139653278580836) (lf 14027399365) (lf 14027399365)) (node (lf 16980484325) (lf 846754804666581004) (lf 16980484325) (lf 16980484325)) (node (lf 3473749) (lf 972862188887408666) (lf 3473749) (lf 3473749)))) (node (node (node (lf 1253509) (lf 119855827861548) (lf 1153035864822644772) (lf 1253509)) (node (lf 11879669927) (lf 9371909858729212428340) (lf 11879669927) (lf 11879669927)) (node (lf 122609976533143) (lf 1022431474018287628) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 855787292823371790) (lf 17114783959) (lf 17114783959))) (node (node (lf 3422773267) (lf 1135009369000722437) (lf 7674728341350577111096) (lf 3422773267)) (node (lf 9002857885867424645268) (lf 1035953265466703926) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1144037465621479638) (lf 1022421579755667488) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3187075) (lf 936852086518841364) (lf 3187075) (lf 3187075))) (node (node (lf 12550627467) (lf 1135030259721961477) (lf 999920076843630662) (lf 12550627467)) (node (lf 14161584323) (lf 1008923970718318668) (lf 14161584323) (lf 14161584323)) (node (lf 9076870067985174806694) (lf 118759873077336) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3522861) (lf 990906277297782806) (lf 3522861) (lf 3522861))) (node (node (lf 3422904355) (lf 119852807913516) (lf 3422904355) (lf 3422904355)) (node (lf 44535388872717) (lf 1144037459110920276) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992432) (lf 7231844329804901122060) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3539291) (lf 990888685782564896) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 1204359) (lf 3359083) (lf 7674728328156437577760) (lf 1204359)) (node (lf 8412526037914533249156) (lf 1144040757645852716) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1080987069898621072) (lf 9371981935014948159574) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 974931) (lf 7674701295563557027852) (lf 974931) (lf 974931))) (node (node (lf 11476770955) (lf 981883683873701940) (lf 1153043561538371622) (lf 11476770955)) (node (lf 7583703085) (lf 102260219002934) (lf 7583703085) (lf 7583703085)) (node (lf 15101272279) (lf 140752723230734) (lf 15101272279) (lf 15101272279)) (node (lf 2072827) (lf 120955809366030) (lf 2072827) (lf 2072827))) (node (node (lf 10256632912558071889926) (lf 139646433067015) (lf 140750777450566) (lf 10256632912558071889926)) (node (lf 12416622745) (lf 131953878499386) (lf 12416622745) (lf 12416622745)) (node (lf 123709890961617) (lf 140752723410980) (lf 123709890961617) (lf 123709890961617)) (node (lf 3326221) (lf 140747421319188) (lf 3326221) (lf 3326221))) (node (node (lf 14832279693) (lf 1144052852273938437) (lf 140752387375198) (lf 14832279693)) (node (lf 125357748953220) (lf 14630469716) (lf 125357748953220) (lf 125357748953220)) (node (lf 109412288176133264657432618) (lf 124809335308356) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3408193) (lf 7674584209669826576410) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1220741) (lf 3539315) (lf 747687705076613156) (lf 1220741)) (node (lf 7046766631) (lf 9371783757939645825076) (lf 7046766631) (lf 7046766631)) (node (lf 12544308436063486623764) (lf 8855473106447699329120) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056371) (lf 6789068429939049660430) (lf 2056371) (lf 2056371))) (node (node (lf 1187983) (lf 8926101558) (lf 990896383437815856) (lf 1187983)) (node (lf 12148170915) (lf 14630469686) (lf 12148170915) (lf 12148170915)) (node (lf 121510733439131) (lf 1022407285433204758) (lf 121510733439131) (lf 121510733439131)) (node (lf 9445872513900345131196) (lf 6789095454835348815892) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5973155865) (lf 16912539772) (lf 1153029269497610302) (lf 5973155865)) (node (lf 12685107381) (lf 8265123232001670463546) (lf 12685107381) (lf 12685107381)) (node (lf 827491) (lf 124807187660848) (lf 827491) (lf 827491)) (node (lf 3277079) (lf 7969732112650693017622) (lf 3277079) (lf 3277079))) (node (node (lf 12819112079) (lf 126450682740780) (lf 12819112079) (lf 12819112079)) (node (lf 5436416071) (lf 126458467762266) (lf 5436416071) (lf 5436416071)) (node (lf 7584194661) (lf 140752723771472) (lf 7584194661) (lf 7584194661)) (node (lf 3342663) (lf 140750106083354) (lf 3342663) (lf 3342663)))) (node (node (node (lf 204817) (lf 3473791) (lf 120958896865316) (lf 204817)) (node (lf 3959775267) (lf 139650057355316) (lf 3959775267) (lf 3959775267)) (node (lf 103367511405016791359471638) (lf 1022399588180606988) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16443547829) (lf 720654012684435470) (lf 16443547829) (lf 16443547829))) (node (node (lf 14026940559) (lf 12483354682) (lf 120958091067440) (lf 14026940559)) (node (lf 99517816152213) (lf 1035945568885194806) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690034775) (lf 1022424877887946778) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249067261) (lf 7231862348601457147924) (lf 17249067261) (lf 17249067261))) (node (node (lf 1270064576834265098) (lf 1026940570734198874) (lf 936856481612562500) (lf 1270064576834265098)) (node (lf 4228259873) (lf 14362001484) (lf 4228259873) (lf 4228259873)) (node (lf 1099008066820260004) (lf 1022425979412856888) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3195173) (lf 972880883672088598) (lf 3195173) (lf 3195173))) (node (node (lf 999903581619568782) (lf 131948912148524) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 1663051) (lf 138554572243056) (lf 1663051) (lf 1663051)) (node (lf 8523751535) (lf 6051198665889813790732) (lf 8523751535) (lf 8523751535)) (node (lf 3490135) (lf 1153043560733065242) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1384593) (lf 126452763508780) (lf 120957285761060) (lf 1384593)) (node (lf 11879637135) (lf 8855419039062914973748) (lf 11879637135) (lf 11879637135)) (node (lf 8191327264458147414166) (lf 124803965845516) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16577667257) (lf 103363623321614) (lf 16577667257) (lf 16577667257))) (node (node (lf 14161191059) (lf 1144016568860000314) (lf 999920075904106552) (lf 14161191059)) (node (lf 65425170178103) (lf 1144046255204073526) (lf 65425170178103) (lf 65425170178103)) (node (lf 53332689952801) (lf 1022435873407041568) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293443) (lf 103364025974804) (lf 3293443) (lf 3293443))) (node (node (lf 10805797005) (lf 1144037459580928096) (lf 990910679236673616) (lf 10805797005)) (node (lf 8338874188302428700867) (lf 1026940568519524428) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243881) (lf 122058407960670) (lf 62129454243881) (lf 62129454243881)) (node (lf 3375413) (lf 8191327228716233981974) (lf 3375413) (lf 3375413))) (node (node (lf 12013838499) (lf 138546787287084) (lf 12013838499) (lf 12013838499)) (node (lf 1712209) (lf 1135033558256894036) (lf 1712209) (lf 1712209)) (node (lf 141303419363505) (lf 1153009474932572172) (lf 141303419363505) (lf 141303419363505)) (node (lf 3408225) (lf 7674674284960909033504) (lf 3408225) (lf 3408225)))))))
set_option maxRecDepth 524288 in
private def p34144 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b06479870ca57f03c409052bda57a137c2708bb8a57b2f3c2728baea41b138c5d64719a41a1c6295dc41301114ae60278053051d4ade1a58b00945f0ac415b8a2ea56b0c2c42e878990861e22957c6511073210c41c86288fcb21043f24dd38e9a1c8642287209b6b1f946d3c8410ea134e61a6834f1551348612e9222932b1f2c479c8470e311a565e184e5176d18d60a7862d81ce022205cc0b9256a18f431a85ad0c5a1834305868b255e095c075869511e602248fd80550ae634e44ca46958d2a23ce02080431ba634842a98da68d2b03ac31686350d16095c14b92af011247ec2d6863d0c6a15cc02a86490b8e18b4345830f0d421a543528d3911e6265c1a6836323da1aaa69ccdd31a7215a46da52b58c6a16b4316860b25670f6c34452b181d2022205cc0b91b194abe31a862d0d12054434540b98c5a18d405c868aa54b1c64423873aa4270e0421e496192c2257c044439f80860e7a388c711022a209c3994d97893a01ac90987e68b6f1c3c42087cc81734a9431a85ad0c5a1834305868901d60f6c0a88dd30d42095c95686a5068e0b241708d21048a02e46cb85b7069a23ba2dbc5b70b5a47ec0448c83809e0a5205cc28104fa328469c81f50172320c0d18dce8173011c01a808d018a02e410887250ec321043b052ad931a264404452a58d4a4a941a352ab81be0222954d1af06c54a9e0a880888feb19942728427095e1fd4402879710c20ca42cb86cea54b18f431a86590d160b842af52a384ba0ca2950c5e7052147ae8d9864b23d54a7e214837b07614a4635184cf099a16bc94852558d4217b492a529d8f321e943fb529b8d3a0d4440151d78a0e475c3f6425f84ba097c10747dd90861f7294cc0eb01114a5e3d28798902720bc40952238d3a0d44911529590ae1e3c364c6990d9218841925293a3b62122948c6390db94a3e34e834b24454a3621384df09594a2e075841f010e0aaa944c84d0ffd4a1e33185e10d8d4a162d9864109a14a0e35291a7067646a416182c524951d164228744a503484c03551a78d4a16e4134826b234d49fe213845c8e131c243b8527d8bbe1b1a412c8250b3d49ee2f286d6a4f3179c14652778cee1b5a93ac6970cca1b2a924c6a50c8a0b0c162924909a549c63529271099949ce35284d502e2133c26685b924e3191419e47038e06212a91ac69b07c2173491a526f84ca16ea936c6a504ca0d542f686dd0c760cf2935c8590fd91b3634c86cca4d30d9c8f6c84b109a1e7a401c6670d951fbe34b885710b61c2438188490fde47b2382c7051005499e2ef86670d8d4996245845ca4af173c92b86c6a4c71a941ab86dca4c31a941a9833ca4bf1a940bd923ea4bb173435444858ee209ca23fc4850c7211fa354c6990d52489492dc6990cc61784364456b8a8215aa92cc5cd0d67192c3595257a44a1aba92ac3550db1494e126855e903f1c2440f859ea4a313ac29d524f8e0a1fd291bc6a5246d493642687eea4970fac924c3e90061491e363841b88361fba922c5c510ae1c244149243853e17da920c54b0a9a00c291fc42909e2134a91ec8510f8b20bc3e2523b9096213441546f78dee1c8405d5239a35a20a291bc3430d8548d642d87030fde215c38488490d52186425652338bbe48c634c86c8a45f0a7c2fc522d8d4a0d4c132921ca457151c32d85d70abd48a6352921ca44f09941485225a432215a911c2b706491b1e34c86c6a44312b41fd921f8fda21643e0521d82ce0cf290dc7ed2433216442452178bd608d290ac0f90235484e4138710a4230dcc1d942f7808209340fd821e85db0bb431982f6a41f1cbc906c8470e9d057e21484cc82bb057c005815c81ff03fc07e8646a41700140038158a4130af419a52078c76191423e520588c611ac3235203807e0524044520183f608727f7c65905e10e662a3854b07313f8e7f18fef04723faa7f1c23f048a3f8a8ffc03d016947f612482451fc947ee0298251011140de81b85f320513b4e76b86d51da547e619091f78cb20bd28fac191032e0bd23afc8470ebd47ce126805303f608d28f8c00f000a000403583a30e161ed642287b48d631c2442486b0a3df1a5c3c787970e121c1442487f523db12bc258861923d7163435851e98d3e175c32d86bea3cf479c35888490e121e3c41a83250b3618a28f3c58b0b1e18a419291e59072210c3c951e380fa12a28f0c4230916116a8efc673094211f28eec17502f200c28edc8590f1d47668e28502a3af21643fe441b8e06216a20ac4150102106a8d2d1a509a547568848e0f07ee44328dcc53f0ca2172c8dc51d3857a0bd2221c53f0b920e2c22182cd0ab547463f6842507161c243e9843ca39f077414081daa39b122c28151cb8a8e15728e4c73d10821c923d1c86306ce1c1e38387a2a38f0f6434451c5a35a1ff28e1c6af0b1e0c928e0c64d0b9e1aaa8ddc69923811e4634c91bb0e1221248db87910e06216c8e0c6cb0d9a18542c486aaa36f0c9c30d91b6a37f216c8dec84d0f2146ee34c878f10ae0c9c31086caa37308342ad51b78652163c35551b58d321fb43f787090e06212442d86a90b121b1a410c59f10b6213441051b38d36109425651b186e60f4432b839aa35f1e748d6c85910ad46ae2e786aea3531344322833aa34f13448d2c42f086200c28d1c3790771468603e80830555) (ReplayFast.packedGroup 6 0x124090411f8092047a08bc037022d02ee02380ba8457012c115422d809608b2114c04b04510e4e01d8392842700e4109422f809608ba08ac03702290e9602683a4874f01341d343a3809a0e8a1d4c04d07511b2e34c86ca900b2134404475790b21d5a389c8590e251bf641386fc8f5f209c3d7471d904e1c723bdc8270ef51c9e41387268f9f209c3e747bb904e1eea37dc8410df51ee642088188f5b21043d6476b90821daa39ec8410e791cc642087308f4b21043dc47858f4a1e123bbc7a50eed0dc640283708fbf20143ef47d9900a1f623e3c8050f8d206e4178824901720bc416471590861c523c0c8430f011f5642187d48f67210c405479b8f361eca3fdc79b10391fae3cd87ea8fa31e6c3e847bf8f361efa3fcc7fb10351df63fd877c8edb1fec3b647638ff61d8a37cc8470df11eae42387aa8e8f211c3a346f5908a1bd23d3c8450ff11d9e42287668c5320fc314475b907a18a23acc83b0c511d5e41a86288b3f208c2cf43718f4e0dc20fcc75b03f11c563ac81f88e271d5c0fc406b8e2a01aa386c71300d51c2e386806a8e031c2c03540178e02005a37ec6fd002d1bfe37f80168df71bec00b46f98df2005a192c69d06490c9e34e832686571a7419546af8d2e1aba367c6990d9d12c634d84b0896b1a6c25a44ad8d3612b2257c69b095d12ce34d84b28ab314fc2ac455b8a7e156a98ec05526394bce2a592f291771a8445d52dd8a924b7205cc69f01714a7e02a929ea4f71a8493d52778d4249da90bc053242d494e2a39252a42b00fc90a521180aa484291fc6a3247d057e351815ea4131a949045201849a4802997c0e523fd08d60298234876b01541da43b980aa0ee21d9c05507650ec602a83b0876f01541db51a380aa468a36dc6a10db51b6635086d88daf1a8436b46dd8d421b7210ec0410439133e35184ce899b1a8c266433d8d4a0cf2269c6a309a5132e35184ca89a31a8c26846c18d3e1b02102c54d04090dfe2a5837e8aef15242bb412980a204a208dc03f0235157e2a3855e8ac3151c2b045758a9215d22b9c5490ae515c62a485708437010410d42238082088a10fc041043d08860208220872f010c1cb439d80860e721cdc04307350cd63528334866f1a9419b43398d4a0ce219dc6a50675470634b91c08ac7151c2b146c38d3e1b0a35fc69f0d7d1af634f86bca6071a5c981528980824a22996c5d325a54a1635192848733010c1cc51b1808646c237ac6f5002d4cae28b84a8a65301ac089872f0e194c9e1da854b06f6191a992c64702164c82216c5b504d609a4323842b085a00c2991d011224e140489753218b6a4c82962c13900764b12990c5b3014e490298fd01121d60d8485b40b5835e06a404e80b4a63b0de41d9531b8c5e18dc34453198cae151c2af868b04aa4bc2988c6570d114c3e2e5820d04e14c0e34d8699186d4bee97d930180aa11fa883d10706c240d297fcbcd09c62eda2aec657238e1572349c69317993fa681085531fd14bee339847f09020dec1d9469389c22f0a348c6910c561a4a979c3d507b20dfa978c6890d160544190528980e2008410f47998f321e9497946b18d2e1ac290cd1ad100d212e944884a8f1f1a5c90c47098e121e3a96fc63108ce1a3296cc77f059e0c3c345521d8c92171c355c6970d5523c62a492fe917719bc96f485780864b4c498893d243a215c2e3864911e24b641a7834d11754b66020804325f641a2478c6970d56212442c878f00864b4c1a486a911e21524338931091e34c0443f92ed11e1487649e885701724b6434b804325a623fc4c6888d11ae171c32486b125d9215e8e9893d261e4c4c978804325a6229c2e3864910ae19c445693031125215e49e80b9261e4c4c97882650d2e010c96988a70c92171c355884910b2215c98c921d00ee01e431983210d154c661a4925b115a152498853138cde4952987c2c900ee01e4989834706424c3a98bc2cf04e24c563c18775905e1dd2989c0b904ca0d4c989863b24394c4e03b82c900f20c8413280b90d1618cc90e53118bce15cc13e92fca61f00fc020930da0c63c0416690eaa6171e244275309807e0104983ccaf1a220b346ac51d3867e00fc020865923a54c06465864926014bc601f8041116a196497851afa35e0d92982c74502b14c0e1a786a8a603232c46685c70d511ab634b86aca5ff19c496e52fd8bc6183294ac42709ca12ba90cc6ab24324a5297dd1530aa644fa97cc4e50d8d1ac6358878ea5ef21543838362a58b10e496252f5858e191a979c86324b54bc615e833f05e94bbe167880d901a20bc3c152ed84ba4a3a975c80b10861dca974c2af06220c228f2d1e50c514b9e1068d10a5cb08e469a52c1a58201aa971c27b05020cf2059c06b258202ca970c38b20dd4b7e2f286d8a5bb178c2b952db89ea49ea96cc66f0bca0d6436c52d7a3b61e723f6c7ed10b21ff4281521fa43e0fe296ac673093e1a22969c5470cae1572968c82f10191bde02386f6817b011c05e470f90821c3c03547558fa207ac3cd87548b6f16dc03552cf8c92171c29f82f3040e156435592cd9016210c42752cb828a0222964c46908de07826dacdb509354b1e3f08739908a1ce2316c14d0c5920de42688370c511c46388806a9b4f07ac6d3873ca58b4b1408a87e30e5f211c39752c5878e1272961c06b015e)) (q (ReplayFast.packedGroup 6 0x1314941516ba4be05ec2dc833c9e3b45ac78e9196a98b4a5c4319230a9871b8435f54c1869e48c2a5fc5790bba490a3bcc249019e02bc15288f30ef152f69188597064952ee14f8270a97319e42b852438b8a490aa5bc3f907fe182aa5ac5e30c1552ce40d8758a76b509c15793b4a9634b443f945578aae0fe4a57c7c7101d471e8e3839ea95b177c1a69432a9570d3412e942ea9530e041fc54a7a49e214c35754a5a5ae0d8aa51c29f06c5528612e8324a93f1384943549d8c760bba402c80510550bc6160811905e1526e31c868ea933052c25453d58d4a4f52a4bc129292b04140818646a927004c00580bb29230e8ca47c7bf0e55523613182330bd60a32a45d47f0e01522621c80f1022d1d5606a87550815521e15f8320a90b0b0c134833aa9070ef41b7811528d60e32a40c75103d51dbe2b4822b07521efc3b7547f8e72047aa3ec03501a21c02a3dc2e5023551e63df87428efb1c343be82a4a8ef14048cb475da8ae1d72a3ac38d0f361c7aa39c3db26cf021c0429366a8e303ac20f546f810e020c2544011823e0044114546d82d21332a35c79b0e6d51a60799436a8cf17cc8cf5465810e01fc20e546387861c3aa30c5c128bf1934355545d90161e82a2dc65d0d85516623484a8a8af1d9c115542181b25082a2ac1150e621c92083c1070c8d514e0788114a8a307fc10f544f8a3e12a2a26c6570abd512e0798114a89311dc1d854478e7651163978114a88703c408a872d0e7220ba39ac7630e69510618081f5045950e60469438a87f23cc391540582265014090543d811a02eaa1cc0bb28721c8aa1dc0f502b6048439e8748a87323cc0585437811e02bc0ad87450e2d1b268d691db0d9150d63cf879d237a46b436454338d3a50c440d879510be1b22a18c61d0c4a50be918942da37e0c92a15c253043d50a612a821ca84f0abc18882cea84b04bca0c80f528471c9439e8120a843026c8ff541f8b1248c2310c6210649507607a811ea83703240638ff2a833025405d4e5981aa032c72c4edf806e00ec01c8edea82f1d8c38654158e1a1fe42c354139fee435c28090d0a823042c018420f83ea083aa07c5012589503632486a8a817140407892c4a38b1b348e28506a813108c21f540782265016397873aa80719741a082bd0d7e16a419d5401855e4f029ebc26527ad4ffe1229280a7fb192c9a453fb8b924f6a9fcc26506794fde1f083fca7eb195434453f38b9a1aba9f8c61f0b2a12b29f7c311055e0c2a19ac26506694fb6430885323754fae2448688a7d30e042b153e7841a19442ac53e58ce61a229f1c64b0d594f8632a868ca7bf083416753c38b9a4f0a9eec425095d4f6e1c5855aa7b30cfc15e939ca7af0cfc9044337867e0cda9eac2bd085a48229e9c6ab244a1b2a9e8c42d06754f3e33c8646a79b197c8e553cb8b3212b219ac33d031e0cd29e4c09b00614f1e2e692bea78b0af419d53c38b9e277a9e0c5410cd620e219bc2bd066d4efe1f08b66a77b193435653bb8b161aaa9dcc70f0e494996211926497cf109c2128be6a76f0adc19353b58f0a18a29d9c5910d8d4ec67c293af88a245da9d6c2bd05e14eae33b86dca7531cbc38552d98c964b6490d91aaa74f05c494153a5884610f29d1c66509161b2c9d0d1c50a094e7e15e8646a73b099419d45b78b6e10329cdd24f10c21b2a9ccc7030d554e0e2129382a72f19c49be53898c96199424593890a094e56323939386ee0e5a9c8c6750bd21b5a8dad1b5095a16342ca938f8d564894363538d8ca620e29c1c64b108646d4256885b27054e2e3d287cca7131ffc3fe8703235a4e1e35585890d8d4e168d684ad270716543635381a49e12ba9bfd2250d554df62f58570a6f707fc10d53798fb2214a9bbc37307614dd62e4848b0c9e108c9b9c38b087a0fe49b8c7c50fad4dbe2f4867507aa15c29b6c14906413c7621c8f1ca6d74934256453389b214ca9b4c69126cf1a2432c8320a6cb0e343cd806aa6c7175c32d86bca6c30f54344535f906e216a9aed24f0eb54cfe2eb933ea6b70e2c9105359867e0cea9abd1a126ab095c19053538e1a4d463b68228a69f0a44149826304694d3611f870e9f2b0ac41934f939f2611447ca5107a20e438a8f5c5c923d5488691091aaa697216c92691aaa693173c3554843a49a1c0c42153478716122c211864f08794d1637c8722a687048c9a0c7390e014cfe32d91caa67b0d0c99dc4d90d814ce62d386bca66f17b499ac66f0dad4cce1f08822a663155c971c43d25bf1f6440752db89ae1af296cc5cd0d554b3e2e692a3257f486c35552a3884e4a561f084aca51b094c11152578caa1a2a910c43d0faa1fc28f5c38b0aad470e3ee845aa36f493c25651ab87c246ca8d4c65125b102ce01a80b2a34b1a5c96748598d364882426c69724ad211e34b91e6908b1a5c8e144438ca2110a3fac69d0fe9210e34b91ea90831a8c8d2483f8d2e46da2aec5470ab920f635291a8907718e496f48358d4a4b8a417c049257d20b635092da8c5b095c31648278d324a5212fc03904bd209634e92a290471a6c946481d8d2e46aa40cc1450641200e34c88029013038c15543298d3a0ca22abc53f0aad044e01b8112842300e4108420f8072083a1c7c03b071d0e3601d838c872300ec1c840af806a02ba058c0350161048e02481228243) (ReplayFast.packedGroup 6 0x55c62969570a6a34d443a055b586de560aad9c1f5045156c601d83c5250150960639424ab5f0f5404455ad8a0207aaad0c08f006a035409780490e021c2cad087390e8a23cc08f812102b60564a9680b1084e4bb4ad5d29d252956a633f868501fd1c6638c80b0ab4f4a043f3849aab4b1efc03555a38f6a0ea2ad0c0d509fe0124acfd2812b3b1d4c0f5559b8bde1052ac9c02d2b2556663929418a92b1a0433d9494a6570f540a784692655565e1ec8396ab2b023c06892c12b0d564e23783b0ab2351e41d35445893251143f154e5a9ca07aaac7c3d3076156361229044ab170dcc1e88396ab130f64254558781a20fdc0585585811e02c2abbc7cd0f961e9447995772b070efc1d15533825e369c0905447825a511ca99558184a20c82abfc0c507ee50e2abec08d018a02ea45dc6e5117555ee1ea83b0aaf311541d15577801e02c2a31c04d28c555d632c82bd2409006e00d801f01110b9e0ff82c68033006400e808885af0b9c16b8646aae70efc205557187b65382174c11b05b20ba4323544b826a512a050c09f014216eaab7c24d29b555b603f808723fe00a41cb4711806e1c42ab5c03702720f2c38855698a56107a364c34d04ba1b22ab3c667069e0c44954923086ef0ddc1ce428584f60a142dd556588a20482ab1c0e5014247faab0c0f3059a044aaafc04b078615a4386876d0459557601c813300920f3c9ff555b825e03d46d3811ea3c702048f15559847207d4108555784aa157aa21c12d2885000e3dd928100060e8a907c1eb241e04529bbc3d126ed555601d83c72501554e1eb8396aaa3135c0d5554f86ba35aaaa6c35f1a7d552e69f83611ab155260519240aa8f338c2808ce09b8701446e140a78182029aaa2d3212a870304920553f82c654fa6e1c6370c8201cc02a806d083e120c27b8dc3125d550602881012a7f0594920553d818e3262a9dc1bf1b1d54e6651813919fd54de3da83a4aa6b04b4a99c0f1023d54c61408c94aa47154c688551faa3e368c1e28dbca5cb548c9728d1caa5f04f409a8cb4aa5b0334a95c08f015d50ae2a3854d285554a60e08294aa4f35d42808d78aa4b0e2c6b75523848a08fc6845521807600e4689551f879a0f246cd551d819a035463b551b806e00ec658551985ca087aa8bc04b008e322aa8ad5151a9a08ec69a5515849208fc69154f787aa53da681cdc319fe340c27d8cfc9b87370c6db84fd1b75370e28084ff1b85544e65a85011965544639f8120aa1f03cc962550d9b7217cc6a5550b818a4a02a84c0cd011e02bc38cc71903d5087e2a3854d043d541e8ed877eaa0b154c67c5503825e0482a80c04d00923332a7fc6370c8215242a583b3090553f66808db90a023702998c5c907164cc2a7dccf9087233fa257c4df084e12baa7cc7f90e1953de2a4854b08d20ed2a7acdc71b7e140468354f39a3a32e41668d64a9e3151c2a48bfb180a15e460054ef9aca0d846a654ed9a1a154c6ae54eb9a02358c1b08d4aa9cf039420f54e381ca105a959c6370c5e4aca9b0c6370c5e4d820bcc7670e0105d60bc81752481087e12a821ea9bb19442a982ce9b5f1b1495e8bba99ab36bc6e1845119a94b5e370927a9153196c361489d86964bb496b836690cf13942708b348adf2ccc2718b3e80b7012402d8e528adb16842d482908207051c237812880b7040c0268e8d00b646c4745405ba9ba3904454804d1d1a15b42378e9b08ee3a8c222804b1cd610e4433805b113a538c2b7854f05ee399c2a98ea4a9c7014427e84fb1cc23a4c0a180e9011247ec1268e75059a399a02dc4391d461114003805700b60b2408b87370fd6125c27c84fd09f6398474994e181d2105aa6ec1030cb24852a6ac373073522a60268e8d0ada11bc74d84771d461114081804b1cd60eb41e983d123e63a947498e8b1cce13ec2a9856f087239047509215032a197c29d896c8adf002402b805b092e0e443d787e68adb040c0258e6b1d4a15bc74d88a9010a021c094802b01f215b411a48a98ade3a6c75288a929c604a2454c103009a3a3401680f9076a15b6720804d1d1a012c735856d0c5619648d8865729aa3a2c73384390aa6252a2b7c04d1d1a012c7358ea50206051c09480f90cb246c434286571c823a2c73a82f71cce0b342a988a88207012c735804d1d1a328464f8103028e11bc1ea8129005a52542b783b482075384730804b1cd6013474694dd009639ac0268e8d1942327ca73802d0056040c11a94e9010e0ed2a73c143009639ac0268e8d1942327c09494e9037608047438235049e0944738835b1ce953860268e8d1942327ca7394e929c20134746804b29ba39aaa74c47508f6191aa73c04b1cd6539c0268e8d0402537411a54e7849e094473883611ce953963a7872f022553860258e6b29c2538e0a28690a9c304a4015869129bf094411a54dd8ade1a2290ac1412429536e0fd821aa9b3093c2ba54d79c060c0c6f454d585ee15caa69c67d0d06191a300c6070c0216eaa68c051009e078aa67c17b249205ec135833ca4931914924426b8b7209a413588408aaf0e2c2ab54cd8cce48c2111c2550445532e393874a8c2708349da46118c26168430844c58c8a12dc26291a7067953269a4923b24854056157866d0ead3ffe7f9901506b63ffa924c4d307d64922a63c42908f94be633292f8a32f))) (q (q (ReplayFast.packedGroup 6 0x1374b1a85c10dce192c355884924d646ac2748bc4a4171b9c9058b22ad3b05a4267520ba41658d432586e70b821aac42a87072d4259941b1969d15de0c4454156a1853e284cb4ec35324e542fe09d829f10161dd42ce82732976033412190bea73b0f1cad3520b8dce482c588969d241658d432585c10d56215438386e706c65a849ce833f149d5a861888ab8ad3f28742bc8a1ead3b482c373829f13c54e760b3939d057a293a905d6350c961704355884f0faa1094b4488550e0e2124935885110161f1437384f92cba5a741b183672d2a04ec0f5874d0ea21d143dc920b2d3e17e4aea85fb0bba0e2c1c3824b0b055a7e200870f062a2b2ab4ec29f13e559f61c5967cad3718cc31d868ead330d8c1b383cd0496035409d959ead2f4a4c9a456758cda211a2bbc05300aa15daa51c74702b147b61f083faa17f0a7c2ce859507ce58ec92185f901620f349604995acea42fa205c99508150c2e9a491ed294505e6185830d0572012c0bc822aad2b101c06685f90b2a0feab49c0bb1ba7374c0f556918e9a07aa38cc08f019a1c62b47c35b06c24062b46d407023d5a2e0798112a9cb03cc09a94e4ad1300dc01d8440ad0f197c2b05685855a0cf2b41c2bd27f15a0609d83cd0ea959ae2a0966a8dff1db437f52f5805a00bc97a567f84ce098c01852dfa5be156ab3ec44127ee043405481a4ac6b1bb4b1a567b8d3a0adc976866d23c959e61c5864f0a7e0f842e192d10f8a206c8f585f107f159de33e82e8aceb0d747fb502b887240aaa57c34b276d1e9ea5793f689cf1e9c273475b887a1f643ad567382d213a426656718852191ab37c4b30b3a0ca2a52d4a5294159b6a1081a6acd719a441c566981f6046ab33c79f06c50fc61f885f8accb0d4c9eb566381c647fa1bac37507d9571e1aa95c684d709ac924833aacc30cf42d885b90dba18e426953f986aa4fe2b2cc64f07165964b2ec4252cb9597e1a98338acbb0f84259543f815e50fcabe565b8eae201ab2cd4b10ab5595e1ba839cacab19c42b95653835e038c05a5651842e00c2b1fd1cb2c7e0e5ab27c375072d48261a99208ac9b195c9cb958b0ac104261e68108ac97052c08d43af80aa0ebc01856498b5e134a851c2532c6d20162df8579297e20149f34ff5a1460d6c1ae8ff4a147428c1af9000ac8f1094259564580a2013c0f0564381d60aaa938d2710b72133a929d253046959060298c82ac7f021c10d855eac7b059c19c563b8b8a09cab1cc69b084a20dab1bc0dd055558d63738be2ac67081c2b050d7a1ae3b9c21c90c8ac630d3ca66526184ca49829b5d2f9084e13949b5885aa93b18aca4e562fac5e0d341a58ad8ac5f2cc41a78a9ea4130994904524b8cce46b48ed92310b2e4a3a2acc5c70c921562160c6450582492c269562d89d258ae26a9629ac4e477426684cf08620fac0185627885e0fa426556258b7e587c38494a0ac47177c14f9566ac431b9c33786d8ac3f083412e94baac3b1aac42491db069a199c947859726fd580642485972c01586e0b484d28eef1ddc42a56198d2214b4308537fa6fe48c295dc4112575528615894a0a7a31a949e848218d322082b02c5c12c0955ce0689572a88b04e4a22547f826251faaafc23f2abd0ba60a482e880070134001520f826a483a3b7c3c30edd4e8e27193a2885b1a94216532780aa4c9a42cc3e110b1531633394c4abc70f3caf15439819a50e29d2c64b274957462e095d0aaeb1a94aba553381ea54caad0c0f52b41219e09781ea8adf219c2b754938196524a8cbc4b7232d50c62c89430a4431094910535b8c9e4d6aa66c5df299957ce1e095f2a56301449585561826e5582b0bc0cb2831585606580baaacb04ccab25509825e5422b09c135022958460629438a91304cca4441f98a8a07e238ac5450e291c4e2a2871286e3150c1b8560f81c657f2afcc1472bf1083e11c820ea8f70524a3d560d8ba652d2a24c3d32891582e129821ca837032ca0d4e5981ae39629e1c5c1278520be096882e905b19dc416560984ae202202dc04700b553561e894d4ac0f0f641cc40b98b4a02e2908c3d1242148060209200a98b0d44a62922290431504410925aabb70b04aed5605a6fe5332ae9c66f2ba5580e0f781ed011158068ed832496df27e42e88b6ea85f16242c7942ea54f095c95355ff873600a48ff55fd84a60aaaafdc253043557e62388128abef20dc3c38308abeb0f4c1db55f388960e8aaf8c0870102087401391feabdf19e42ba53cd84364f3410e55ed810e02042f382aaabd70f4caf4c6710ae1579e1d1800f0175579624f847eabc7092c09f870eabc300ec3d6870f00120e3237bc74d00161bdaaefc673090d5776074841eabb70afc01855d986e6554aaebc0df082d57562e683e107f14ac60a192b0aba71b9493d539f8d4a4e7a0b6c5ed06b21b620b5c16d02d64902ae8c29f269248ee91d85f8907711fc339883b08f9573e2a585490c8218dc23e95cd87a60eca149c0c70e4a02f2145c2930b620a2aae5c5410bba207aae4c6550d81571e13283389153175c45455c590a2570e968855aab8313440db84caab7f056c3a2872ca88f03c4a235577878a0dbcabc5453825a514aab9d5772ae556f64799584ab77174c2af55b98e1e1c9405d547f863651fc3c54109a9f2160a083c109020d56de04680c50161) (ReplayFast.packedGroup 6 0x42bc1c6550d795e0686d8ee90872432a76bd023205a10e476b50f586be43d29d4c13901e64ea2053c265014d5dfe8f5838b0f4d4d7634d9333084e4d72bbec6fd0e960562b2fc26502ce597ab94d1c1041a5ca4427577b878e0f2caea5779840e48aa960d2c12a595dde0df828eaeeb03c43885697ad2e4bb2bb9d1bd25d95dc621391e68ebb08e43ae570f8c865c3a937c6a524dd4f6e32793daaedf0f24b535493877e524ab39c4d52ce54f3e35193cea7f7193c9fd456b8cc615aa36dc6770db547ae32791eaa7cf172c9f3575f89ae0d0c0b8833b0c665d7c41e52ef8b964f9c10692eeaedb04d4388459fa782167a1bac0a506e9133626c816909d21332bb5c3db082d5da62d086be8b1710949e586ab0b16163441c87f123655d76042975cad2b034cb4a5765868a5d92bb3c4d926c55d9626c865ca6e34dc41fe445f809a012422f56518bae5942bb1c70906495d8603e8416aebf169c361575d80fa1062badc09528755d661c0933ea80b04b4a02575782d2076aa02c0f128094cde2769336aeab135cb8557538f125b9aba8c1d7051d54a60e19528ae9f100c2e185f88beb177c2fa574d8b862782ba5c70507fe140aba4c4e127a51b063af88168cbb197436046c7856e1a7427084250d8d2d962018b64ae8f100c520534ba6961b3aba2c051009e076aba1c3cf0e1d5d0692d8bda896b4a5c4318797249e109c27286cf0b2a12d2b9fc5e7051d4ea69d48116ae7b138494a475d83ea1d741084a8da6c61af42ea8a8ca98b0974a62533987ee1c62266c4cd099e18c499c56eb856e0d44b7554c58bbe5312b9dc5a70b5e18322b8c6790bd615ca1d6c6790bc60eb42b8475b8a7e0e2c3ad573989aa5c2ab9bc1650182077ab9ac163024e077215cc54505721d5ab99c6790901197e0a081288abf197c2af5731a85e4dfab97c425283d4f3e2a493cea97317aca5c572d8cf25b92b92c01f2e491ac63588324a83f507c2c5859126fd5cae2d7828eae531e0416757278b821aaab92c06f0235480e12b9202ae47177c5e5572180a2013c0ec56e5a396562c9be53cf88524f3ab02c25d29893026212842318114f2e4278849107249ac9e5529b8bbe5812363d29b0d8e21742c88838a52709749fe9293064958f613283432c7936566ca96e4a2d705ec278924922d5507e34b88371072216c427941ea7ab19741a093d4addb177c97c46c78d361b1c42e96ed10b55c7e975930eaa0f0ac412e820d0656541c169545b868a516ab8ec5c50b86276ab8dc8392e331fc425654b38d3215042f094b2ae2f476c40357158cba0d1435f51c3a3862172a0fd41f0d5505be0b783eb09a515ae2f0856aae2748540d25711a4364f721eec39d07b95c3e317854724020bbab86c0c928315c2e0b4815eae13595c1bb84d2ae0f031c0f55705869a1e42b81c6770c8d5c06364877082bf13c40af50ef9fea43ba2afd6510abd5bfe16d86468997132c0c784d2a35f46bc92d44ef885213bc26956fd808200fc17a56fb8b9e5872b7cd1db29415bde2f08820a96f4d2c3655247a48e46aa96bc5c907160f842f285d525ae13748d587f30f8a52dab7ac39f07ae182ab79d24f23555bc678d9195087245a2b77c17b24c15bb641c924d279518a634c8628add750bcb0e56e98b8a48bab6bc69d237a5b5a9cdc4e52705209e272939b104d59fe942967f09a15b9e3c996e68c5350c43148839252e5b9e42e94bca863166ca1856e5ac72216ab71c721017949be2f3926eadc344bc88c84391e015b7e2e7937eadbb40cc881836121c15b6e063955a8db713d436d566189e60d5c0bd9660adb31b5419e56d78c4a20dab6ac67709ea498ab69c42323cd59fe21784312cfe16eab68c3d7073d5b3e1c58b48ad9b076436a81daad1b03c4096968ca6834d0409056cb87b20e7ab64c4f50db94eae2f683592755594602180410ac5157eb28855ead8f0d5c9eb56c58cee13d4b61c5ed06b21b729adc42526b525063788940ad831f5421e56bf8292046ab5ec17127b15aee356878510a95ae606982492b3d5abe14b860ea3cf1a5c1a582b70cda479ab56c5b30c8d59d615b864b2ce95aae1e795a6928325043738be0ac6b19cc32c82bd085a42fa160c3872d590afe15f82c0928358d432585c112821aac424884f0dce5aacb5756b78562297ab55d1db2d6a13540b484e902be0974b5556b5a3b64a3c56556afad5e1b9c5b556b386962ae2b57c6e7128258d432585c10d5621248ed96af10a21dd434b96b315de270412e96792976572c57c82072c9a2beab59c64b0b821aac42491db25da27cab58d5db0c8d5abe2ce83e1251e2bbab56c40107f159ae211966a8c4b166c3128324ad57192c34b89c114160adc94784230cda166c41c5675884659d2905c44d1071102e1e6840a928325043738b229283482c4a056a9932a4292b53c553071d482e1a4920b2d4b13a493956a1879a567a9acc4a7093e04a2905d6350c961704373834902ce0cdc355884f0f021a5c4f99261055a2f149ac8a5f15960b3c2128207041a4f045eb964d17b9102e068840b0161250690584e91281526e318949aa6b32b2c1888a5e92835a8490584dd2c6a1704373864b1706109442186ab0f3e214442788490faa49acb448941236542fe15e9358928317044f98941053e0c2c85f8366ad470f3438756a1a416)) (q (ReplayFast.packedGroup 6 0x368c6e283c70076151ca938cb908722fec500820d053a09bc9d48c7f0316339aa93c1a11b955496a9281492ff23612a92c54d0a8e087468e8dc51b46201465c843917f6254c4a78a01041a29ac18f8089055260caa78cdd126c31bac4024a1d8c6e18bc97848058a9a151ca1485a30c5e28749b088052a4a53c4c0486870de61b0cb4f829f30ae35bc2a381951a2234fc67a85532c86549c61e55259b0a201650e88050d72063c0d086f30d0e13e4c048da31b8a339ca878cb8900b287440286f33012372a402cdcb143a0d1434385470a925ff49b0969f053e549440298511a96590e12b9642aa4b58240ce9828a9f753ec6515361943a151c9b086f32a4a3474c299814aa4b151c626980d143a4d8437994f10a8e313435c9524a6c3604450e4d1f9ba236942a98d1e943b28742a4854d04ae08d42a3854b1ba2369468f8d370aa631242b48db326c20eca6a8d5051a0928762a38dd11b4a347c6a88553189a0a7c50e58579af235bc21c8caeb05360a46a45815989a605454b583b8b6a190cc1d5717a7ce5c5ca5058558b4616ac3065853868a3612c28cc7b1b720fdc6cf58338b56168c3078d4d0a8e153403f80e5043a60cac27c5ab0b46183ac26cc6f1ade0fdc6ba584b98c633bc1378ceaaf9f0d84be78ceab093190c317834703260bcac23cd4b1a3609bc63d58318a8e60c42a391c1109234448ed820d29422d52c22c6370c5e1a3a6afd21d10a61c142844d239a4a0d846a285691a45349669285691abd342e68585531a85610e2a4854b08de0ed2684cd090aa634aac20c347307f05ac19e54c789e2531ac1ed2f724390cd619a8346b07705ac19d5839834253aaa82d50519d560de0c8817d264160d6a938cf4b06360c4688535d8cd24d72c19cd1d04de31fac18cc4f041a288a942c54d0a964a12c17c5dd17b960b615882ceb0570ac43ab48058a8e15245cb8b93100a293ac14cca90872350ac13c4032c21609631b86410c8618f431781bb036a4c92c11c403143560864a08c06a50b4774942569f8a8e1524b4f54efa9de3412c0fc19d264160764a08baab0371a2c347849f0de56066aa58cf4b02f151c2a6960aaa1b54346e55815841a2882bb1c25d05620d841ae9763261d604e31b862f0d1560464a08c04aa4b54945cc580f8562194412e820d261e4c54167580d9a36154c6cf580b8a8e152c1ce52c199f231cc66f80cd026a4b02aa4c1012a9160264a094f099ef356c6a0836119ed601e4a086f2b00b0f6c20e53f5893e4fd2c01c5a90b621832955c3db25556006819918b09fe466abffd033232a14048c557fbaff64382bfeca6b18022804602880517f55fee8a7835f20655fe61718320abbf015402884292bbd5fde9438b1c8ceb01cc03784a88bd317a433a8576ab270f54ac98102afeb5fd427184e5184d5fd660984e118155fce333834f25d15fc60288055090d5fbe49d893900615fb6157941eafd72c7c0bd84dd2fd6534449c94ceafd70d4c58f5345a68a02eabe2c169247d59860bd96610c761914be25693811a5a4abf4c13328755f9e1af9114ab5f0154ad7475b8c9e1d6a77dd1171df610e489457e590b646f4bf1c34d294157de1578653062257da25ac665096920862f0825d0ba22082bf0c3d3083158f61a9963cafbf0f4c1da57dd8c361aaab58c6590d4616cc1f596b085eb065417a56ad8d465ab426957db8846199431457d98cc61b3a2afc42f0862169c2af465d868a19729c6c42527195f5e2e691ecafab496496693faafa7214496893e6ac3b1924b0e542d84ba0d343c7c78f2fa6186ca1657d3a46218543c754bd90c21e5c15b866729795f462ea9714af67493c43087f7252e5eca134c2c304d20cf279cc26f1e715f3e1378c62ae630274018540d8b8e5032b38c6a32ce15806313861f0c320d34a1797312c021aaabe6c659008200fc17957cb82ce42fabe4d2bd1789157e1f5855ea8bb51741b357c789be2f0abe2d6490db95e7e079979eaf775eec8f557c38c1618340758416af83138c58a57bf869a4dfabdec38b24b24de49d257bba59a4962bdcc275019e09c29c2d26b27095ede365834927ad49162ef9244af6b0d3c40157b3869a1882bd8d2250d995026245940884db167413657af869e496c58e46218d9a1b2c2cb86209deb10e477a57ad89e65b0a93dd21d109e1f5442887c5084a0e2c96c95d509f610f2374c6e909da49ea911c42324455eae212838b0881501e078812d280d488e245843c90370f8421285c907161a6429f979723564d6c3f987f125a21f1440d87d523d60ff41fc85e1088209141e680d1027253e23d3c38b0f4e4fea8f2c699056e479491157a98716459290fc5bf07160f848d58403243d1b1e33386c6a73719949cd57a7a44a4872bd2c5df0d995c46b8886b2acfb1094b3e56eb8cce5baabd1c5c10d655e86b2e921b24b115ae026804b0ad55abe1ff96aeaf3f07a4089872d0e661d14940800502b55e76982872caf370d34918922527c509b613683fca9f353e42c25799841a43849469080af2f46aca5893faaf2b0f541da57938ce61a3a9f6d23527da1b2c927861f2e795e4607382aaaecf1bb4bb3578f8bbe4daa96dc5d50dd6195496d578da3c65daabc5c4e30cca49f2bc4c4e1270520de1578653106d5e1e2709246a983199ca6057858cde1b72008c73d0ed6) (q (ReplayFast.packedGroup 6 0x27046c287651a3a08343fdc34514611d962a3854d302e35ac1104587841e15662a38af91b0a487442892d10ab2081ca93854715f2006c321862f29e646945184551a5ce28c2151c5490a9a093c11a42138b0e014c2a8420f841e084c00d8643067e1d9418888b905451d96109801b06a6356a2a8c5ab0b6a0d4c64185868427083c10985510036190c2a383470ff65f343b247fb9322269448188910c925a5a3b2d81718b1084e2a8820f003616ac2da82131b261d943fd828f037e53ba3fdc01b0a9247ccc2494ee8ecb26cc2da85ab2572190c00d82a3a822161a109c01b136632e42d58551041e18dc2a385a30c5e359c109868f091233b4379860f07fe0a8c19f8a911abe2a2a2c3c6432ff90a8e109835319ed084e10785511366190c00d9411068e35ac98482a3042616d42d592b9062e356c655819319e10a8e00d86370c5e4b04a9042138c86006ca088347261235ac6e2801b0c6e18bc34796070326151c8fe8d5119de33ac67c898f07920a8c109829f053a5052151c7650ebe1fec38582a30b0d5046be688b49b8b07946e283472613006c321862f1ad60bca960d6070d1d371600d98389957006c0978135198a32ac07c81c703a200fcc0f4cf783ca006c67b4d6b8b6a16ac95c86410c8615242a6854b1ad532e62a889b3153226842da85ab2572083c32086430a9215342a58cb91ad747cc175828f051a03040e881cb282132e6107855113662a644d085b50b564ae462cc01b0c8618bc179819d030e0464aa249b38aa2006c2a3854d059226cc62782211972288a4d9c9b300360c446b249b38c6e006c3178c590d1e0abc1888d5b13664874427878129ba581c6ae49b38a8e26ca6b3c01b302534a6be9921c814700fc2a6854b014603ec0184c5986463162676c6f1301131661648551068e083a358c25d0d6115461078345041e154400d8d6700361ae46b14a938dd618324d9c35316a9154610785490aa226cc1888a929367168c31786bd0a8e0c441a189b28aa3083c35c801b0c6e495a107cced1ad6083c2a88dc50c5e168c35f801b0b5616d4321854713660bbcb8798172eee60624d9ca3f13662a4497686eb0f2a2a5c40594be8aa3006c6ac8c590aa20c44694420f8036356462c820f25824c24c1d52c1803615446ac8c591a5322d4c1d45518c8616d419d8d5918b25f340b5420f9b8a1544664801b0a8e071c0dd81d119ba606467a8c93012a09f40638d2901761c943b092c115222a6451f942b0c923444b4b820ea583190c6e8c5470a9a18bcb0582ee8aa3371400d8d590c86151c2a4862f060234a48f982ef1a2236144d98a91153228fc2a896969b8b006c1888d5898b301440298c589a1b330466b8569199933b62a4801b0c86151c2a6862f1ab235ac1888a9305de47cc6948301199206ecb05981899730c4465ac20d1a19316666483011a513006042808706410bd632185a30c5e0d1417a945a902f205c6d44805900a33ea40bcdbd0ad234ba402cced0ad234122bdccb91ba1006ec05801a8573171c32495c52439006e00d82b90aab0b8410f42b98036201418785ab0a8e168c2bd8af9057204341718db31522095c157860d0dd6313c32696bb05a10ae615c86870572151c2bd8af90a9231244c78c5725ca548400d8555100a17bc5fd8941187a31446e292c118b232d421d84351b821ae462793e30b0e213c40b93c10ebe0abc60052c18872125465b941503d2066c6514dc598a232c46ce81391b3e50540f4819b19f131461e483cf1b3930066008dc52ab234c421c8ca69803344caac8d2a8af70ae42aa8c571a12006c6288db30af610dc2b483c3100a17bc6004db382925fe2600c54918ae34249728c010d0e1614a7888151a261d9c0fa822a98a30c74a89855518ae34246d984370ad215242d188050b56095c3068c010c9e2bec1e1804b25ca548400d830f15261bac34382af18a253c4658980d2e52068c0c7819b2581544e2aa801b26c30684c064db38b56168c40282570c1a021c2aa8c571a12006c2a4854b0d0e15ec1da82e3242a53fa62bc5490a9a537a2bdc80500360ae4343951b0aaa17bc2a4804b047e15ec60094f1128232c46ce8c41079e04e4c0685850ff6066c03581e92a0915ee40282b90de20ae4402801b0d0e15549b0857b047e0c3c2d585a318ae12acc06818f0336541468a8085010e0f4c190860f05920cfc14b8db3169e2bd4623834b307936cea97951b2a8e5e7ca894d158a92152c1d94c5789b66032360c3b31b3110de6cc85531a290ae62d188050b561834c0b860b01d6095c31b94730a8e4c6c0a88d1f2559006e31b862f00361a242aa95232a320ae46d944339ade344469483c90aa65564360858685732014375801b0aaa17bc2a385491ade0f2462b8d111af209142a98433086e312457c8c4f0b0e1ab43358817109e21243af93c105720abc10855238036155469b98571b6553c62a98dc59a3210e46524db38a8e2feca918d6e9a6f151c2a6942880371a1c0a88555100a18dc2d585a30a9215342a5862f0c16183435f947304ae03ac11a801b0032215c01895af132e32e669b85691b6515566e886871b46190c2a38dc52d3e53c4a92807300f602141908d852ff20b8465c8d1d08722fec56c8c070aaa2804b4b8b312ffb05ac930569f9b0a094469a804b04ae353412a8d1d046e) (ReplayFast.packedGroup 6 0x263c3b4872f0ff633e409a81130592087c68986c1106a09146d146c18a92152c1dd8da307861b024c7c04b18ae34aa41ac21d19be03cc3b4872f19f204d408982c9106a350c12b96090c12287241accf9026a337c01b80d30e1e1c94665803719f204d4069870f0ea200f408686410c8615342a5804f013600c408581d31b4207ac27e8da50d0e367210ec03718ae34ac025898f043a350c11d883519f204d46cd8d232a3e1c3c392877d195635bc639818b2842337c665d419192920d610e8d430ed2263c4798835195654ac66f8cb58306367a655c5470a9a09bca148d12843b08746558cf8843b087464a8cb518e6023462b8d2b131e012ca8f8037026a605c68982392b7132d610e8c9518ae34ac4c7804b2a3e00dc2a3854d2c16344c11c8d6f0316337c04a819719f204d4adc476581e61d9210ecc571a56263c10e951f195633e409a8cb49973063c6cf4cb59a2608e406e825705020aac6c78cb911760d3c00d421d84ae151c2a6821c995735bc0cd8d9e931f366c06880d5131d1da662b873b021a00dc695804b0ed2332c0968ceb19561c2c65a8d9b01a2356c6394cb58ed2332c0788cb50e760f6c1e98d3b1b39356e32185470a9a035c06a8d4319f2095cb058197029a47e265ac76919961cec07886370c8618f42a4862f196a3674a7f93271a7755946cc4cb58ed2332c39d8151105e111465a8da119ef144c2544cab999615242a583bb1b460f0c6cc83b51907111441747698e4632ac6c78d3b1a86320c1dd8257028a0c84695804b0ed200dc2a3854d2c16344c0fa82390456368c2b48d9907aa0f4c6ce8d9b027233dc3854d4d8e4655f2641cd4d04ae051402880890376074401e8cf9192a31cc641943c9a9b03740718c952afa31ca69dccab1b1e16ac2da829703a20a3a655c3490b5616d4655828c9a4717cc6d14cab9b4a095c0a28d2b009600dc6558da306421a1c11f8d9d02721c2c67b8d9b1a3b1824b214d0b8a92152cae64cf78c86151c2a6862f01aa034467c8c732c1647d2676c0d10e1533ae11f8da2996b11142a4854b089e11546ce97951b313146025823f0e1526ce35e878b83361afa107c78b136604ec0988cf91996014407c81b9041d26ce4d98cb518a208f4c0b8cb98096344ca9081f526a532d6628823d0096151c2a6830105f6332c6c78cb503a2071c67c8c9519be582c09d8c83283254849dc4c519b4a0eec6d1951f18a203ac30495689907031ca98478b990633e418798170f160c046658cb11a2607d431781372a3608f40258637136632ac38087670456368c2b48d9919720f543474cb98a92152c1da9843088a11dc6ce8da109fa569a655cda3077631441e198431b31320ec0b8cb50f1732c409b823d1a2607d416682290ece1e2c18d4c5981e24ca24d9c23d18b2344c0fa89b31a86320c6558cf90ece32d41144cab990633e46558c95018a20d265ac30105f6332c0dd8d8e9957320c67c878b18b2344c02f823d0502363c17d831b1ade0b340c98cb099070d7406395311b1d3166c0b8d431367034c067898f99f220d663987fb832e35ba3b2c1350225161e1b08d428afb08f418082288ab316ac2da829505460a422a8c7a324b5110e06380d3191910ceaa78d58841f00fcc1b401b841e10cc2a8801b069628fc18884428aa3083c1a485b50c8648a200dc20f069216ac2da8549003647ccc0b828c8037006c321862f05e65f3410783490b5616d42ac80530546154414845598036190c31782f32f9a083c1a485ab0b6a0a5402785518232550a221c9d30a8e2d5400d854d044232d451f44338aa2083c1a485ab0b6a10cc15182950a922bec46b88d90a8e2be400d86370c5e2704c0b868f0ab2110c2be835d1a4a4844a7644438a8e2be400d86430c5e110a2bed8170b6a190c317857d05e661022bed8170c86028cb038835309254122acc5510ab22c022a8c5510866605c4e0854715f2347410687fb1b0915462a48afb0a8e2be400d86370c5e15e457f86eb0d1510ce2a48afb0a8e2be4107801b1ace10cc2bc8aff0aa21bac58045518b56168c2a48afb0a8e2be400d820f086615e457f860f07fe359c31b862f243a214c382868f19da122457a85511a760d7428445518036083c2198d6719da2bd431b862f0d1e12242a38af90a9216ac90e88530e0a168c57d857915fe183c1ff835f0a1110ce6b2835b1a99083e10784330c5e151c57c801b0c6e1a34b038da515720e2c56c444385de1542219c549041e2bec2a38af90b0e15e457f86f10dd62bd4221820f11ae2364c1d820f1602151c57c85c70c921aac42a870710a61c1431b801b0c5e152457d868f091215e457f857d131e581caa582a3302e2704c1884328887083c2a48afb0a8e2be42c3857915fe1bac58086f115ea18dc00d862f0d1e12242a5921d10a621543828707131e110c8f998171a460f541d94443841e1d94518854915f6151c57c85870af22bfc31b801b0c5e1a3c24486f115ea1bac580921d10a61c1442a8707131e0794221860929d6581c0d189c129da5f3c6854443841e152457d854715f215e457f8637003618bc3478489243a213c3ea885125a216ac2d1860f052e60f455c844315b1263e2d585a30a125abc1b34765841e161c31b801b0c5e1a3cb03801b0c8618bc179854726c22be22c3c20f11ae151c57c85871602))))) (q (q (q (ReplayFast.packedGroup 6 0x37cbf0417382e60b14930451d806a011ca8544378e6a558217ac5c90aad017e02f809b05ea10dc0d18cf4886f026c68042f580be06640cb8d7c821700f42a6854b1929017e04d805f041e0e0408580cf05ea10dc24b85870a3a35146778cc31a9211446a58195195260a40789483015a27d2296c439288d147628e843705ea347498d451d85ea611224bc6370c82316c241443785ea042c06780c501a2026c67e8c991a8e09fc6978db7199e18dc2d586410b6a190c0df8d91038206cc1818dbb09021b7419e844f15420d3400d42f585ea042c06880cf1a8e031464c827f1a5e013c04d8cfd199e125c06186370b56190432185490c5e10dc03d83d5102e14740df953f1b220704b5683030d0e36ec24386d7257a2ba228ec10b01a2033c6a380c5193209fc6978ccf041e151c2a48d6106022bdc55a838b15a510de13f8d2f009e053c667820f0a8e15242a583b3086e4a9c0448d6104a60c0468b8dbd102e154c57b44379b52333c31b85ab0c8216d4a948dbb090e115449342f5892e042c06780c507b6147417a8c8d1a16053c31b86410382215a17ac10b018a030c24b851d05ea0f6c68a42f58a5a10dc17a827f1926066c64d42f587b6107430482f5100910de29682a31a1a10dc5bc8805993a325c2b48c8a886f0a8c321854700825f3440284371a4a229c18888ca900b190cbe6803f008234d4a798d650602224a296c3db0c86151c2a482a30a5a20145bc8041007e260cbe688cd115a53cc62ec20f0702154c68494ed060232fa5bcc04f07b618dc31786350d161824a324857890e12a2402c20f0a8e15246428c9d1916323c18088cf15ee23342a9863504a63222296c3db083a182464f82f5829e095c2d1804f254e605c19082f510ad14761ed84970216033c04d80c319de10743048d06892f042c04d84970a3a14b428f8d008a3b034404d8cfd0a5e36fa24bc10b01a2026c31b8641092e120c2408d0b0a3a33f224bc10b0136317c62e8805092e32f42938cd2900b33fc2938dc0892f13e406780c50136017c031820f0a8e15246308c8719de33ec13f836f08a220141d38b7918321ed41c587e1092d318629885271b99317608580d10136317262fc10b01a2026c2c38c5d83e233f262dc3d329fd042e63d809b18c6066c637409b80c6083c06680c70216026ca8e8c5b04fe31fc6338d0b18ea0dbc2b48c7118be367463080f518ba31ac1d394792a0531ae6858c75088a11542288c7d18f2144c1ed949898bb026c0668c7118be018ca8e80c718b6042c13f8c6718fe342c63a85691a56083c1b7804f0186190c2a4862f18ba34ec2288c7907b64a9cc0b8c6b05e631941668301145536761078d0b18ea0dbc05181cd18ba31f422a8d3bab2220ba638c0cd0136042ca8e8c7f018e316c13f8c671a1631d42b48d2b009e55246384d2b841e151c2a480411306154c6324c71819a026c08580c718b609fc633951d18fe342c63a8569041e18dc2d585b50c86151c2a4981718ca154c1408c71067a2c740e986dd1a562bda04dc09b284234ea4c2c44f0241026e04d810b0c6e18bcc228d1d0d11026e063809b1a16325c107810b193a15342a3960b1912154c01e80c30a920f6c6ce8c850546322c2b48985254e323c1808af69b3b0f6c10780c70136342c64b810b193a15342a3960b1912154c01e80c30a9201440a38089049e322c2b48bd09a83018c03087f90b0510de1078381086e15a4684409b8136030c8ff4c6986de0e8a221d351023d042e06986410c86110c634804f013600f49208d41023a352c0c6819f021535066618d4b034655340e88d409b370b242a3854d059a088468b4d99877e4a026c9c3c32501363e2a3854d2a2a582c9724d6fa39254d26b5d5bd0e15359e62b8d2c9abf03cc3884d5d8bde0aaa6adc00d045128760288a1c98d3034c0668c6899a304f40978cd09a5b01340258d2c9a87374ca0c4d3b81aa54f2695c3510035348e09697748e531db43944d1388461102107d80b041d33e68e4882e8a3b14746df4cd5a41a36ba666ccd519f2112c2278ccc99f336ac22a8cd099d70144080821c99bf0f54c214ccb82421d0c65cc7eb093532d60669532996318dc3208cab80a201542414c95809e4f22639c60928e1287607c92408d83074c241420f841e367a051c04f0145161e2a4854b2fbd083e1078cb1034235ba10fc8f32a5508762a6854b007a5cc2107c21d1aba04dc08686430c5e087c66f80f3041e0b241798113302e1cb46a187210b0e5c3464a4587843a0434321862f041e0bccc0b8d431aba0d841ad953b19f1083e10e8d5d041e33e42c3820f19f208746ae8a1d0d82325250ec35d0502363a360c20f19f2087c66f80f3043a357409b86c10226263e39687210ff7031ca0c420f843a35743fd820f054634aa3fdc98f1a26087c66f80f3043a357409b86c102261ccc38e8d430ff631cc1378768931f151c2a682208ed3023c06780ae8d8308746ae85470a9a0b341108d12843f087c65a8cf8843f08746ae835d06c2363c6a1827d041e34aa10ecd6f1972087c3608cf90ed2337c079821d0e5e32ac089421f8ed223cc66f821f18e628744c78d42995704e4ab88d9c943b033c655952a931f1b0467c82c9106b05349aa46c199be087c639821d0ed223cca968cab1a86095c07582ab0c12369210fccdf01e6) (ReplayFast.packedGroup 6 0x2a4a48acbfb0ca223fea138ad891f32fec2e58c0712a2517c12e82b1041a19442e58851109e212496887750f02476c8dc82712f7260b4169832b0792091c09b8d5e919b194412e88cd25de0d6cb8b48f591ea40741ad900691eb0d8487a438d878e0e32477c03927fd239e099812091bb100c58c48db8f2e4a5c9278855096623562c686ae91a3099414648c38066230a465c03301d6230e953868a914f064c0c381d8913317acb2a956f2c99224e2e9944c911b04e4227849b258e20ba443c03300a24b2a05ec0cb01790ed62378103005a0ed2440c2fd2a6921fe32592bf2c8d21ee01d83f7078a4d9243ac18f21c121bea50820d23b646a2435c65127bd21a632a86ed26750c366da81ea82f30d0c03dc5d50caa1bac35f40798bc657a203bc2af12fd01d693e8043a44a5c9a020c38b192500f642f880b0be900ce49180330c9e00f201fc30f00f500f647f8930806721bc0bc886b10de05e401e830d006601d4021807910d20aac43a829f114e00fc62d8077215a154c85a403f861a00f4446803f008201ec1878c8490eb00f4434888d10ea58144684875857a21a447a486b911a177c01e886b061921b637597d090d724e4434c63b0cb21bac2ea889324ad0c36019893c82f321bc019803d0cb2248c44696fd00ee199c1a791d3068a23e412e94312c0a0adc8f285e12fb610944c98957279e259203dc34f053e4aa4b184077807a0d1446a4033918600cc9a48849235a00f44468667069e5a5c36584dd00ee01ec15e88dc80f710a433986592dfa59c42d984ca80ef2234333834f2dbe1644b4b929b00664d2442491ad0d965fac2e786a900ee213c3c4803d02f222341a786670d9600f403d822511e25af458e41799246223434c82ad057a20e421188e680f722341a78667007a248cbe6830f061a5af447788e711b6113cbde4033925601dc019893080ef00f432c804100864cb464e40339186248c446939b084a4d2442a8707109249ac42787890faa173c01e82c90066199c1a7937f2e5e5e243548595055a12ccbe6830f06c60d9414e829929ca110421f8389027a05e402495a6807b248c4468699007a14fc327889900ee01ec434888710d6199c1a782af09ae21d421296392bee216c112963124b6322a03dc03d113248744278789109246b403d888d10f6220203dc88d0bde21a4435834f2fe650341128c8a80ef2264491803d00ee00fc021807900f621b4434838b2faa3c2c166832121f121eeb18886a883b177c2fb407b913221a443f8899119601ec4cc88d50ce217ac4468667069e48cc42e87892fe608942b9407b8caa21fc3388899119600f4491807700ea010c03c807b06424bc4376841d110221ac436887b06220e2c20190f690ff226443f889910d222644658899007a01dc03c8321110221ac2bc83112201232e44388bf8baa249a44cc03d1132245410689230c9e14fc03b80790642232c45f89230082010c1c597d520de1bac46a48cb9246223434c803f0082010c4654915913200f410688a71246193c29f888d0d3201dc01f8041008601e419088d11197199c18893b51db610d482948a7924622343628075007e010402180790bde0a7c1559051208e411476c8439209a412c43ec6b90a421bca01ec041008600f42b088a6807b00f447f887c807b01040218561111a00f441591bd2fc6232c4c4865511de24544b586ed267924564658989111a00f441591bd2fc623bc48a8c6112bd245601e882b249a248c44684252e7a245201ec8ff122a232c47f898913061954491888d00ee01d403c807b0ba200f437589270d7e0d0c26b88ef12c210944c384d912d5261e27097b32e79260e2de85d5122a00f64468075007a010c03c82ab130e177c14f85f9080625ac37690cb07ee382a465c0410086260c4658657193b32742b148cb930622344c396231195260e021932d1306232a64ec6a70082010c2b085d89933177c9214c958ca61a6433382af0eae10d41694c93a3824b348dc481b8c9e206a4c1c88d069e173c8e0864d109e1aa43c489832fe608944784c8f8092348a646c6710d11322e44088f110fd32261a7929a990f199c8f24c85868a0bb263ec43922c931d627292ce98e30f849b549a180924d0a4cdd4dd2371263630f927c92ff14fc957494fa3ae4cca48ec5c10d5d235e1fb95b6911b235c44649058c965b4a46bc66f02da5b0cbd686df09ba248c495893d25b2241245ad02120563b42449c2d50d7d22364d08893131a235c45a894f111a08344bf888d00ea010403c86eb0556266c48e8c6b853e41324bfc893131a22d41068c6a923b266c449898d00ea0104021807b09b2247420f897f0716100c8354c6b91262634020804325c22472630c2652ebd268646b88b51342223447f898d041a173c4a786530d56214496893db123923fe02080430ac3195c2b048d791ae253c6308c6b11fe2682635c6eb1336224c4c68075008601e41a2891d111a0aac1c5829f2159318603a807900f631844d0888d2eca5c544bf85d5123a266c155841f053e100c86a4c6191ae253c47fc64b111a5a5c8e988fe98bf192cbb84c5b9196224c46a46b18b9e1ac25bcc08d018a50fa57bc64f26612ad61d98486924f1bacbc148cdae3e4f9a456c38b2371224e32d965090af1e64a5048058dda4fd239ac053009e16e42d782948aaf)) (q (ReplayFast.packedGroup 6 0x51d62bc8b86a8cb0abc552499ba79a58fc1cb899aa8bf4464b689126a89b1224b6051d18c9e4744b2e543fa3b25e92a1ec1ff044121be158886ea86713945025431a86213842718a6ca86329e42728a6ea8532a2c54184df14ed5046327865315214ffea3b918c945b28f41a88a2c901b21ac40691b8a7ef154c4f653f584fe42529f8c44f19954fb658f88dd91ba2c0a7f0cfb11fa617cc7f04e1584de38529f5c20d273d23e65358a0111f22cc2811d0231bfe55fc73053e79d2655f4717518589fe13f48c253df838a06929edc5a90b4259029eac03b007200d470053d1844a0c263338308933707fc2b148b785625c5ca5087950f261a449688781061e266a457c8af0ad622da9e7c51f2ed5163e95e858ea79b00b401782c699ab13844f5458f99aa163c6154f079e0e0b3487953cb8aa60f24a0a461995560abc51f458d8b1a186425653c9884a57da9dcc2b1064947f61f491fc9097141c42586aea75b19bcbd6407d80fa0c82466c2b111994e9e510982313c517ee2e184030bf54e7e21283e107164fecbcb92e3101e13ec3e383f8a5c70e2c97193faa71b136450d43f18bbe097414f834d0d924b2ca19882907e14e261a78667056e33bca1788490d5d4e0632982b12fb54dc618782f2a6cb081c179522f8ba248ba9b0c5cd294e4cca0f1c1df03c607b4094404380865e2a9a9c667069e5fb29a8c2b112fd4d0e170821a999704cc665533d81a2561299dc5950b225c6a998d58707ee51d2994c0f502b54c9e2a386570c8d4c9631084e127014c8631084e12de54c5627086210d961b3492793f0a6134fac9ad4443806e04d40698700802308ec00887250176002c0068442a5e3052cac4498581ea2612977c0c52d251b3e3338621249e138434c8425095a16542cc86cf106e216a310c4e110c2188436552e78ce246ee32b868a8c43199c27088612f4a46ec3108ac6a377218442984e123754b861e995d68c43188443084e110062b22310c621117d4b3e32a92fd296a15dc34488cb87b6232a193c627064d1886430862109c25e9440192cea5af19c497e92bf25e1188627088610f2e18844018a9d09f212ac1a184daa59f13e425584db00f62b1a966c5e12fb14b2e12e85df053e5c04b1d52c7a9aa0ddcb65847ca583528c39151c9a39255f2050c0a123fd4afe12792dc8dff012c37f8d46a57719441069763301e60b41af96f90efd1ca63fd872904514ac62e9860ea55f19ec93d52abaeba14d2918c255064121161a6923110b646f438186ad0c362112714c03b1c52445a925c03500760f842e1937124954a9e26c88bea5330d3c92d52858cde05b2941c6e7266d49ee07f964a9e1709741588035007200dcbf1834d0f2a1e4c3ba878104ea0b4c30a942e9c5300d401d80371c520674785524b884a5a22924c2d3262a09d2920c64b084a5a243eb87c5006a00ec2e693f6a46f03d40ac4eb3826604e47594033806654fa50ec033143948a601992aaa44b00ccaa442138066084a0b5c03302d548460199824a41b00cc94251fd80665ac28fdc0332c0547e601995aea3eb00cc9d351e58066533a135c03304d545ae019916aa3bb00cc9ea51d7806659fa8e9c0332c6946d6019962a875f00cc1d751a98066594a8d3c0332c510afe01982bea34b00ccb16519780664aea8b2c0332561456601995daa1f300cc95350f78066477287ac0332a8105d60198174898b00cc26250c98066492285ac033232d42b601993d0885b00cc21640b5806602d2835c0332649414e01993208c6b00cc31a462d806618b2826c033234d41160199282908300cc420502b806647ea018c033006102260198088a043382486883f7219137b61fb8deca00f386c13790629db71a84b814dd3885e10a41dc4dc5af625c9a6ddc1fb2c164f342e9960e9b6b00cc1ed92989b5f04c408f4da58c9e49ea2c5c6970b15368e2e1969499530134654488d879622326d0c69b2719367ea78820e8b1f13e4be4426d8b1e09b26cec4e127d93666326972892cb01344b2492bac0e24aa6c8c5c72c3905de1a894bc814f05dc0534d6b8c9e5eaa6b2c5c92efd1e9e2e487a69abf1724b2c4d4989c64e2243dc12d10f531a61de8c68876b0f541da4d47847256ca6a2c3572cc134d632c93ac9a5719649cf42f18cb20bc2177c65905dd349637092d69a47192cb974d158d364f2a686c6632965342e32895069a131714a5d4cfb8d3659e24cad68f132933be1a7924a999f1bc4b0c476f847e1dba661c4e1236932feb0a84ff1ba521ee0788112801f0fdcaf0871b01620014007887a813b0274b314ca981aa3662300c0e52cc6558c155809f0c01327e1fb8922993b04b4078845512a25442446c4fb1119322e808835d21d5321601985b5307d31ce2ce859b0d3610949c6971898b7195491b46c38caa1b0a33cc6790aed2a4e036801d23fd26661c5915c890718ac3188482932737ec81283f7204126262eb945a930746aca5891ea85e71964179496b88aa54ca4b2c3c311dd258602586ff0455257e01a8d6a92af031c6a149518e4e1eecaf3493d86de0ef41c8493984a2052416c8320926300d4068870c9257052c1ec84a90cfe56a4174842b072d249e1ed8c7292470334ac24915878a0f348ac48f997f60ac4466825d17f608342e588f9122a1e0c3ba82712c3e0a5c60285d50bce) (q (ReplayFast.packedGroup 6 0x3fcead3959f21823fca982c32326095566aac90e48b17192c2c555e18c5e190c320906a9f173e2c7a885f31ef555668448569219d396672c95588dff07d437f401181920042aedc23d2125573634580ff05d1571626d90ccab633a84b088e36840756c41638203051d56f603888c2ab73038c46155af9c1638ec2f98e2e9e3f3ba478f85f31e2156562f69620aa27052cacb839f272600b499382dd02354336866918aa6f719549b7c34524f5433687085f3233941ce32a8a9381c62a4c4615037853e50da04fc66f013e05b2810d0732b723c3a80dce091cde4084b084ec981ba230a713c0e301411b4e81b8ffc85b70b6c9bd45159d92565204fc67b2d8614548f1809f036e17bca3782ab0daa1a1c36f85ef23c660140b4901a852312ec26d409f89e614548f1946f013e052c254936f052217bc15586df0d0e601436a901a852317bc15586d30daa07049a7409f8a2a1b7c36986d50522027ca1090cc813f145436f8e270a2a1b54369829123c617bca3782ab013e069a148d1e30bde51bc15594ef03824dbc9a7409fa3fe027c148515580923dd232fc0f90cbd43f60b484daa1db372c6dc980d16c9433671381a69c9b012472650c1ab4e43b4acf50a987b2593a702c03b006a3812850c3bf079a433282bc1472a8d410e8a2835d21f53b261b090fd1d9243ea812cfaf2b2a255c737501b89b61b4636886a09d9313fcad34e2789e6136a4cace2720ae410c12290a88da3265485090fa8d4356bc81243338666190c2d596ad065e5e12199c6a10c8e1b4419996492f092d965b28bc69d573aac7644ff99ff20d6c1b0901a9ff343041ae8ff8a0cf177cc174f079e0e419a879c3c32a2543b61e483c322a9387e5bc8e1e9dc704d409d8ee2a14343ccb544eef826a04ec7774fff9ffe43b485050f38be643ca876c36106be43b2adcc2cd21f5536e2e085c52e995146a15825326f6191a8b8c21b28a2536a6fcc251299d37666ec8df89fe745c41de915e9c9b01347264ec99fe63a9c0988ec8ab67528c4db556bae8e295a879c35f06c243ca713d0572ad538167138e049bb3034c6ec4df99bb2035c0678df89bbf00dc01c80351bbd56c610082c6a0ff3544c2589ec922b0efc48a5055a0aa090c125907ea5eb152c97a559d81aa012409795b12b3956be7fb85f32061391e0248e46ab4f03540f587510ea61c3c65489149e8b01247a24e5981a63962aacd5591cb13aae09a8eaa8da31a84368832d0c8d556606b9558a0af092412082472106415a715c29f16f1389e71585f31c4d55ae8418ef2a87b50f411094db8a9a191a841c23729b6420a779c2430496413a771cee30be63bca515c56914553d16026804b1e89391e02580471c8d51d6a3a8b84a0ab415412291009c8b012472253ff80a6093c0444f4d81e655aa7a5cf4b07ee3d328c2c403120d42ee8c293fe9c8b011c722503d848a08fc81e4e6d81aa39b27f9c137026a04b47974de3809e378a72dcfb11c16327c8654019803247fa703d82725dd0c6e180831a9beb37d48c783c322e537d61e683bf22f90bb6129825705d9101e204840716c537666ec80cd01aa381a6eccdf501a23fca6eacdd91cb603440658dd49cb737e40628e5a9bb3033406a80c71bb14286850835d2175441688287249d5704ec0978eaaab2b437427f90d0a837013c06c80889cdb031c7494e59a8363964736559184a6095c179523da47a5752ac4c2fd2d1955e68558ffd06ba430aaa4c0e52a9155a6a5189d48aef17ac2bb554b826a552aaacc0c91cb517662ec80a0aa9f01541e88088a9331404a4c554da31214048c94e4d808e39329fbc26f27ed048e0788122aa9704e40968f329d6304bc09e8eb0aa9300649974d93809a364aaa3c101025102ce14f80b2a863441438d5429a86250a2aa2c049006e1c04641c739190612a2467c5ef0de516b62b48301119d169635085ad0b4a1a7c30786f2aa872d1c1a58aeeaa830a9c31a553f878a5652a9ed617291e31a2a9dc0d10e02422e390957c85bf196416f8646a10754ec84182490476422a841d53b210608fc854553b847a092c1239086927b51ac49e5331828e47e2882c24b2d4543f685390fd0be64412992c4252649004e96284390016004c9984e73877e3272706ce0d16f239ca4d9d18b1c6e0fdc8b4478ba6c65b2a35ec6df0caa19bc35e86d90b4226ca35ec6df0caa19bc3c586bd0b42070c36b55318486091c828400f878a003a803d007216d1e2e36f865503864cd42d0878a8e13097497687091a1154aebb486d8aa4f0f5c20f5251893e4942a92c25d0b9e5f7419255238b861f14bac83f8a59f19c496755218c9a49723c7c25d0f1d547632c96feaa37199427186caa453013c9145513818a3272a88c3cf0496569aa85c3bf2af1541e07a83cb19953f9eb0b948f074937de6fb826f1fcd541607294ff87ae105a38fc7bf0e3d53c60789502a9df053c25454ed869a4e8a975c20d261e4bac9fd51d989165e2c27191d8a9bb13948d55483804e520aa67c201046952fe2d186bca8671b14a5d9432a97b46fc6905433a8662832a5dd4bb09c2138c50154bb9426137c50554b38cce198c3328adea96314047e9546585625192a51c40313d552661e5849c9d9b14047884de381ba02226eececd1bc603546ee4ecd81a203347665483804a0b1aa3bc7fd0a09) (ReplayFast.packedGroup 6 0x473c0d384670d76191c36dd2f504f2520c1f645d982ce06040c781c70db515ce2b98ab482bf3d2c05985ef02be013c06e82812d8a1bcc2ec918b229e373c1a693ed02ce4984b1b86330c76021c4614dcf9c762daa2ecd6c50bde1bcc059819b031e136c2788f4e82bf3d2c05985ef2d8a1bcc0af918b1d4217646e78e370316065c71a4dcf8bde55f47c5872327da4684479833f26aa56dcab5910308060c4456045d98bde1bcc6e7828306a623747c58e3701c6583c40483470bb255b4b434f8b96f255f439188f32b6e0fc471d415f8336063c26d8e3502be10a42788f5506a63e1ebf891fd068d3d3e0ee84710942230c19ac6330cb20cd236dc6db1e9d3d5621484ca9e9f60045e789eb163253145604f4b8bde02cc1ed947084f309e414185ba9e7319cc46544ef89de136a78fc051024e07448294eb98c6e1904321862f2d5a136a71dc403179d33e678893e719f23dea6fac3bf1a75379e1df8fe6919f025465f46d386de0ef41d3440789fe07aa197cf4b1bcd03b6417812101ea3ae2059c0ed0336233c2f784070bde1054467832f08da401423780ed0342128422281a31bea3c7c09a80372b5e37640598e3b0da6435486784ff009a07acacf874d0afe568a71dd18f22fa38ec27f839703d60db43a687b52b051b4e12485f322e6518c38d829f06be54b48a381c71fc102ce6fa8f1f026a56bc6ec86d30166435427f90a08da7463c8be84ff2ae502ce12485f322e60134059432f81da063c1974407882a1b4a197c8cf2b3603b419781a32b5d0cbe36984451fc2101c7c5812f01ea048439d88f3065e54b2203cf8b025e32d407a81210806101a467d6c5119d3bce07a9502919f03b435c88ce9dcf023ca1d400f81a2003a65fc0d5197d37162ef8dc49dc706fc9084edb826a4bba758c13d29311866b5b86189d5717549674985827a26121f8c5c307e13a7e11c9440824704b40914e83848e3bca737c1351d6138ae12a9342924f14ac4934c858c863212402c673100938a602792249a8b13cc6a24e1f8b9259f2706c0372751257e066895e922b1a8c8eb46b58e7220ba350c4e10cc64e0a235cf391bd50cbe14f90d485bb198c9234163afca527a076c0ed0d0e43342f781630bde0f6ca7380ed0d0e24520afc46b08e2076a076c15f033a057ca1080ec84034bd41cb40ed8402057c0cb80ed065e1a8477182dd20490cbe0af819d08da08040af819701da3aaca108e590d423ebc85282dd86c244042f990fa840317bcafb815f81da057c35a82012b365712100c2010326080435a959b0d423764a8685ef0b4a1bcc34084a10ce613d4957951305d60b7471490551db6119c232832f18b701348aa432f9eaa0cba35ac6730d6a08047028c5a8d6b1ad4100959b0ce6543434f936e9c0b18bca5f4c5b8d3e4dea491c4f524ed19de33b96c88403248c10080ed034e06fc85349238402245675090e11c5638da203d2a512450b9e8108e6e84b308641a342019dce08040e093ab1dce080406d81b9037e070402785ef1f0e16940a7868101da1bcc86f86b718b6128433d91fb046e420c99f8faf1d3e09647ed840701e6453448a82e71e9e2656096954485cf101c2f7962b053e4e9c66a943684b34514868835b21f5080677385ef1f0e169434080ed132a01440de847108ce049c82986472d861bcc86f86b718b6128417382c723f6080412c49959dce3fe42f78f87088a383470294a3053e2652702d18d0be63812706d0d1053e387c1ad8e0c9c3f387c7414ff98bde3fe41ac86f29ff33b9c0e193ab0d6e03b4773814f0bde3e1c0e181bb0b4a1a040af84a10cf6316c86f81ef21064cfc8a6901b2c563a7c8828ff91d1e3ddc8b7918921e63c3a8a6c46523f24bd4a1e83b304620962841d3932b16121a7c3c3db2bb93b9e07681a69d3f461c86e85f3233139be78794051eed38d60ec846d03bd03b60c080ec9c0b38d47c38e9f1e3244048a691c9110126567048f4f1dce265473740ed81da5b724cad1c9105d23d62d085a9051d1b464d994388a2b071c0ffc8f52af103b62f780ed0366072c368816381be6012076c181030e19cc340818b2b3603b425184a103fe16940e38eab039e39642f7816308ca4e4c35083590bde437c28a9083132914567028e4d065f14547f94163865e073cbf880330112191c0b193cd06b2437a0ffd59b0da1058e038816302ca00cc0188647040207fc12c52399bca09bc795518d9c123d3c7378ee72b6e4a944175105853e286c66a8a0ca1e3025499450df868a1bca850d0a10ea942968528e6f1dce434486f8047283200dc88250a7a20643841ad914ea00b4634a3390e29ff317ccc138e9e9ddf50cca5d8a1a9dc73b8c7774fcf9ff2429c878835f20091076919923908392dde5c68b7d09ca2dda7d7cfaf1f9d58ae71685f31c693f6e77385f31e313d5609d812f1ea93ebe7d785f31fb558a61a6834f15353bc609a8ef0ab6717bc9f68b652ad64aecad99567274d58862f793ed16ca55ac2bc962529462772b0fcaf506222a2a2dfc5bf0b8a27b28b6c3db22d9587632a86be98bf317c49456198196035c738516d81be106271dd16d07ee38ea820c243047a410291dc5c124765c9a811d0232051581e28f84149d6f04d40978eb6a60b1d349828346ac07054425455f787b6539aaf3c0c7019a376a860c5ed0db1)))) (q (q (ReplayFast.packedGroup 6 0x19541a288b92c7e248497592ac90631bac33986550942237c367c2a9118515462b88163094612842a886cf106222844f7c2a7128f0aa404448a191be251c2d2894c9063128425181630ae2154436782a70552022446f834d10624e242d288c69063259c99089188d9f058c2b884a309420a9c1548943011110ae214842b068d1196372882c885747f47aa4163ad8a058a12cc6632f0d058e215867302c60964278817b24be577c864883084b3058c12c846506862e845cf8abb09c25ed442d8703069e18849278ba90b1b1abc2c686ac88cb058c1a1842b09122284215816304b21b3c9f1884f10921e248d689ef0ce6235455f88f100f2089423297f31a5629524f7c4e125b25ed455648d58d9e4f8c42491ad11aa13845df9299157d2356bda928715891b3e5648bc3069e1b3c19f8a5c84b32eac0b18343179e058c21589610ba64cb4854926e82c70964baa816285071a64331935f250d058e215825911aa27bc14185d50dd64bf41a28b9f174a2c4c528816313c927be46a842b04b227bc141c6eb0caa19cc250834505062f1c58c8a5713d62a561a6886e93df235421582590baa1bac97e834505ba0d344df8bbf13d2215c52a49bf869a10944c3931514825f944ea42dd962e2c7458184e10bc20b7246ac42b04b219cc25088d513271bac1a2828311f123565e7842b04b21bac33984a1068a0a0c5b5941117ae2f1452f89f30ba24faa12cc2590aa223524becb1327122aea46acbab17422ea45898b9f0b4b58041a684e1262a5ecc42d84ad0e06235212cc5510856122412c85a511432eec2128bcd0c964f8c42787d5087a0e049968b6307162f1a421d6cf1611169624485a51086192c9f1884f0faa2c5cb00843d07024cb45b0838b1779210e5e185a589c2169442192d910b658a498a45a5884a2c844c38b6884b310ac24488a112fa10ac4b0932d070209644c98bc484b3224c12c84a10ce616940af499387fe2f8c5b5923d27c525f65e7842b0ce612841418961978a2f8c5b58da517ad22866238c2b0c9610945c685cd0d56213c3ea843d07020e2c9968c3c90670c740444831ace21a04b9d481789e2577c8b545d9a70a1ff2215c0a50ae20c8c1a1833f0de610acbf581710ce65c2c278819b2bbe432488386852ce115c605285712eaa13ba2e3d1bf262913be052834509dd16fe44c8bd88ae30ecc2a8c4290ce605a42788f87247d0ece1d98bde8a130294277cbe11796121e0528bc1163e0d3498a89ef2fca296a215c42b090e30145f98bed13fa299c56a85cf0c9a199c1a79748890f192c5f08487184e2a1c578842526a5121e5e0864b084a330c3338ac68857314c6218c0318662a5457e83ed869e1b3a1d9cba705b72f8416d834d163d0b6e5e082db17c22f2c42182e790b64c5216dcbe109c22f2a142cb0713962d040208a36850702e432b85d302be555c8dd41e18b8e27b20b2c25d1a19057e4498657265a0b6c9ca40b3afca4b32052c0a5016617bc0b2834502be468436f93553025057e052815f0d0e128405985ef02ca46841a283431e96083cc0b85ab0b6a15242a583b303c2038ca10819d27fe0a541a482831b7a34bc6b08d17102e32cc6cd85530eb90a0e2a385492ad65884a7941e1814a152c2a484a10766059400d85df01660d141a18f4b041e0e04c0b8547052e07840c981872c9603bc151828316ca56cc6a84283a5ca083c01d8ce11b5234bc63b8d17102e023c1b781f512c1080610783812a3e34146de8c7f19ce568466b41e1814a12840b2815f0d721a1c05983450686605c24481e1040207340e78558840318dc32097f1006507862f791a10a8e069c07393ff03c1057e05980a51e96605c0af416581660294c0b8f4b0b66083c1c081650a8e43b40c784ee82cb17bc379815f9b7e083c1c085471a3e2d92052c15f016605942ec86b70d3e0a14baa80a50ce619541a2834307da10ac97a41658bde02cc0af85d90dbe1a1c8d0869f0ce64dec2508345068612240b280e72bfa4ffc91581e18ae2419c2df81e5052e07841a482011b9e2374ab58b650aa2559cb1289be840351742fc41e192fa419c2df85f9105220c441991ad0e0a1c1c1b3836b0a12587c1a6963115490596059815f0bb21b7c34386b70d721a7c339937b0caa0d141a18f4b088a0594231846d08d25144a5c922b03c2073c4be82e683c333e471a41658166057c32a867309420d141a1869f02ca11bc23292c904fa0a0c97a857282cb02cc0af869f0ce64dec2ec86b90d6e381c0b2975504020784243827908560fb2100c0b302be176436f94b91e960d0c1a2869f0ce64dec35c86b70d0e381c0c586550942119c0e39451040248ac450897d9b9e2374ab5834d2c423c1a450ce3b2086264a43cc97d11d621e478588a09c7738b4b088e8e9c0f1a7c0ef8cf9834e0a0c7134ab5ab4e04ec09a8eeb1d7e38fca9e8eec8bb302cc0af86730caa12842ec878b809e3b222ecc5ef0166057c25086730caa1b6c839869f26f60d0c7a584452d8a1764231846d240a33e435d8dcf11ba063c0e7834d206638947438eb71c0d17662f780b302be128433986550db641cc34f937b068a0d0c7a58445156a063c2ec936330021e2c67c8a571366408c5b288dd2576276a36dc0e72b7a5e4235dd755068a0d0c34f8e35034e1aec36d4ab5aeaa0d141a1869f03be) (ReplayFast.packedGroup 6 0x5084ab18e7d119e448a491c34d222213740ea97051ec24e24899955b01aa034c89186092161230e8de87032a4920ce18f88328feb1fd4450d129201a140489147f58bb622843fa85da914305a40d5956309a220c631886390d11021604297608feb1a8c0b485fd03551e46a0c8603a99643c22fec5fd0c051e2e01c80470da309149e546cf8a0238b235dd033232a13f48cd469384924a022edd65f0bb5180e30180e501411836999924f0c41176e2ed9129201a13f427b91308bb744a4806813d0bb630545a68c29188e13941a6913122221fd40eb89571cf9176e2ed8b35169e2cfc2b7866527062ca22edd00d0bb6305c615842717ee192c30645db869a4e242c785da8c1b479c57a45dba22244c43c881d503ae3d84b6d8e7c8adf15bc5a745ad869a305a2a8d7072dc61d32232c5fd08c914261248241047640fa277c2cd04de269a243cb4b069a3112232c6030b75118e8bd919f0ad2427a215c3c30792455a1ccc5e70c190b7616e8ff7019e37ea16ec0d3019a38220b1c3db2bad057e10783c9077a36c2059c6730166190416e97f109e2057c0598343068a058c70288bf0dbe14220b1c0b302be1ae425085ab0b465f0c0b142dd82be02cc16e84d724190b76052815f01660b7445f8ba7041e151c1cc80b305ba057c70286df00360d141a188bf090d0e6661d838b17110b760d1818f02be1ae40cd81a1016616ac2d1862f0ce612840b182dd0f16183216ec6410c8618f43178e351e3e41aa0b1c15f0d7202cc2d58923068613ba0afc1630166083c2a3815f05b725244b7838b1225057e059842b02c6057c107803b09420e64320863d0a8e18bc339844500660b6c34386e519ca372c6b183c90496118c66f82dd1b5a0cfc642804d287a485478f81bb03a2603465b94e31a022ad46cd8a8488c7083c01d805f19a6012434942dd8a9215442ed42db816610ac90682db08d20b72215c15f016616ac2d986410c8618f42d1862f094619cc25081a1031e068c26d8f5508da118c8354163816616cc0b1842a88c7575c450860e885702cc109815f08ca02cc2a48445085611b423484630d0e136c35d80531a66334c6d68dcb0b5a358a35dd50100be083c01d803319a636b46e58d6319ca0ef412586938262179607a934088c702cc26d8dcc85b702cc107862f0ce61284222803305b61e2c79c8c9b1b723394a9e8dac885702cc00d84db1b92138434983b3962e4e2455f42dd8ce602cc32097f1041e18bc25084db05b61e2c79c95b9193636e4abf8c7a85b702ccc2a815f82be084c059415f8166057c2d9816389e23d520afc4a101660e64052815f2d8a605c2a3854900361bcc5ec8d1f0cc617845a88bf92f36312a0afc0b30b56190433980a50766248c27a86872fe25e140af94eb032e064c771415f80663ae2059c15f2eaa02ca0afc0b309e2577c3398571085502ce0af834305b6057c0598163052e179419f82dd17ee2dbc5fa8a6315a219341a7831125ee1aaa16ec0b317760b6c0af80b3067e122421284630c964f8c42787d50f0210f41c0932d05b919e6333834f055e348a16ecac113d6295c16e8bc688c710940b182db08c6057c059833f0bca4c0c14b8af31512199c1a783112ace0d8c2c888370f3d118e05982db02be179461584250bca02cc2448c4715ea286c32593fd109e1f543c0843d07024cb461e833f15160b76106942685b702cc0528bca82bf0b6c16e86eb0ce6057c23186550d3e058c45f81a326f612843c586470336063c35d42dd82be13d423482db00f202cc16e85db97ee2dbc5948bf517e21784a1689f885bb057c27a846905b601e4059855082bf0b6c0af88bf031e058c0cd867309421954375878b05ba076a0afc0b305b6574c0b1815f17ee2dbc5948bf5069a27e43c785db0bc219e45f8415f82c60b6c05995d302be17fc2a88679894619cc25092bf0cf2251a2a8cbcf16320d345e693e3109246b492d8bc882bf058c16d8551016624bc16d80b90ce6058c25083470cb21e2c79c95b9118601fc073815f2d9638dc81986d11d4115460cd818f2e8a19cc25083470cb21b3a16dc0a501662fcc5a58163052e0b6cb628345188a2a1c50b834d04ba5f8c3ca92970eea218c987925b0b7e30ea16dcc432d8a0b6a059c551068602ca2a8c0b3106215440b88673094213c492f95df2192169c2d796710d025f0a46ac35d229d20c62a880b3106217962f296d490631544059833f02c6059c41882692bf61284251899301ce4ffc47881e5091226fc26e896111aa4e8494397b515a525864498960937f059c25094d12a8125864b08baa932702cc0b384a10946058c2a883531c6a22861538de290630d4c059455181660d0c2a846db8dbe4c4a2b8c353102d1546b6281630de602cc1a986730942059c93086330db61e2c71a40b3ad8a1544baa81630ae2154441880b3162622fc0cd867309421954375878b0baa0d140c792d71c6a0d245cf8ba513ca2d741f088208167058c2b885510ce6128432a86eb01660b7602886ce8167058c2b88551117e066c33984a10caa1bac3c5818f1c6a0d241a285d525ae0b7441881db09ba26fc5df89e90166295216ec83102c615c42a886550dd6175446f8f39296a0b72418c5710aa219cc250899302c615c42a888310baa0a5c25184a1054e0aa4044889104ba022444880210046)) (q (ReplayFast.packedGroup 6 0x14d480b86f10c6e16ac2da85490a9a18bc75394df2ea20a32651c20f0702547c63284f90076068c651981718cf318c62b92e518ce012c6538cff2006365a006c20f0702547c972800d18cd3196a97953898c7083c04d8ddd19fe33f40098c62801b012c107803b0e161c34479876d0452351c0068d172b0e3192651c1a3041e0e04a8f803b0a9215346ec94df2a2a319c0258ca719fe328c801901e994f15242a694df18ce012c107803b2035319e1078c671a6234bc0098ca698f3083c01d870b273a23cc6db8ce3193e31e2811ccc12b3d40861078dc11b7232dc0098c7aa03f04e46cb501baa5e567a80bc53d034214f427c900d8346371a805c3c50025371e1078dc7078e083c6e38dbf1976004c6405003841e0e04a7d50018d72136a08bc439022d32f667f813319793306025804919813fe662b95149fef01cc036841e9feb1754a6143ad81120eb411a4cf18b5616d4ba84cc5998a33c40988cbc998b04bc09d8cc49fcf0d34bfb43998ada0e627f0c0f528fd3f7e39f88e69a5711e42398d2a9fb7174c9004fc78cb218eca4b4faf8ba6472a7c7c6a504ca18142dd4f8b877e0e949c5840e97ef2fdc7ec4dab87a6538a4fcc3bd078e36aa2b7d22b267e086c0178396827f04fc4fc856f20013e1e052809e9eeb08fc6c94f5b86a609949504f5583aa07fa7a9c24b2bb53bc647892fa9da33b4409d8ef09da3400c09b8ed09e9f12043158645215939be8638501218931fe7378c7e8c5718ac318848098fb3c5c63e91909e1f45fc787843922b93c6678c91930872459a360c6c108f93d2e1078cb719ca543c6e04f39a7da0d344504ea7ac121a3a63fd54b18fe04cc7534f339e723ccc8c183c922b53ce61e58f389dbb00dc01c8edc827f04f409f4f39878a0f348b1423b9e72436411d90989e7308fc12490849e670f1c1e7915e9e5f0924b5544a3894612840444e498092011c7244f0b869e199c95a94c09e0f3c1c765813920153c1e09e81351df13bbe7c785011f713bb628095069dd70f2c24d4ecfa25611447b14ec9aad6296a03ec07f00f93afe0a194969d7304e47564447888e482a755c20d0b9609d2109c17b0425253e26f8403129d3a569438bd89d1f4e14a3b45e38dd6178c75541f9a49e07e268ac42709be34522dbc3bf0b6d38b671786b91c593a262e9860a9d0f112c22a8f5e9cfb294cb118abc9cbb19a43368afa9ca319b403b4e3f89ba4a8a71dc81d27e6275a4dfc66509ca26fa71bc34f153938d61f889e69c2b19c4b7242838a820a0a704c34d27011bbe37798109c0f1994272934a9c0b34e495b4dbd8cb236f26fdc2312ca936f6419868c9b630514a4b48db869e2a8a193d601069a236c41f921b064d36be88e911b089e3d6a6d4cb1327362c5a595c64b0c922caa6d2c44f08963dd2193c3272cdd366e31d868c9ac3224c60186908427084c0b9835324de09a46a84ae7941a588c5734d5187d60fa439a80309a6705eca6891e49a2744bc7b2844f226d33861a78ce09a1b224c4f64d05856e5d4c1844cf9a43a1aac2e789ec99cf0ab49b24ce18c9a4a6a66fd29710aa247266bcc8b222905d632086370c8605d4b564cc38b4e16bc3054cb38c761a2a64dc58f2335321631886390d1531fe737954b1d9d31deaf380c51cc1314ea29908b0e59312e26284d0988700dc01a8de0982b091c12490e89807095410d4bf98c12549a5fad6430d1d2dbe5b78bf497ef52c47cc4b6fa1762dba5fad0bb20592fce7d6835f1f852fc67cc84fd1fbd2fb602480471ca12f262d385af0c1d2efe09981391d5d1ade35b86050de52e968778ff5202e0d8485e4b778b5216c43074b6fa06a13ec8144b6581e656fcb454b29acc6009cafd4afd8d4612e413d85ba95e35f9c85b40fdacee03f4a694ad38c121bca568c0f32b7e1d9255ac2fd1b5d299622583c10935298e50d89bd06a2273209fc133027e3cba4fcc13b025e3d4a4c9d05d1c2a42ba454c8a91d2925d68ca8f8908a245e24b9c0f52ac922a674785011cb900f601e97a49143373c5f046cf8d9e37ea421d54d20611b0e873909106023d7a2edcae309162b5a2b7c1311e6512d6a5986ca891f192c324864d14c907862e781e0867735f42ed88a1091e12d436185a90d3e059c19d81a90c76191416282e92d3512d6454807b096a305c5a78c2b188a2fdc61e8b8d1436097414f8cfb0c9e0e2c85887d71a2604348d444b5932615bc12e84b502a6210c0d580a92595210e613897312ea2e2461d8bf32fea206a2b7cb3f166a2c242b78b4b10862ca24dfc5df248d264e50b8a0d140a27e477789db1087177c3329246896b0d34412929710c612d41f88b772f4912d660984b5184d123e8fa88a10bb605a436185a7099e137445484d106ee108403d9551035202a4a10841513262cd459493ed1086456c744901f1f8e123c4ab49938cbe07641a48993182e2fdc61e8a1b137e2bd24c9d72313264b2cb028af0937f14fc327967a93271a7450b8a0513f227b44de97a50846199429f864f056e4d7a4b7c53f0d3a0ac4b2d91b8914322842ed496185625b5a4a4c69d26a1228603d88a0928f05a4268492388064762450c415114102d608d80b48bb7176c37991328feb17042ef942c8bb7176c8fa87f516321fd42ed9129201a04f40b481ab128e2f3c4918bcc928f05a47dd9131099e) (q (ReplayFast.packedGroup 6 0x5ae08c80b3001a249c34380130a92152c05197950066605c27c820f00760e046808db91da24154ad3411980260034059868729d502ce6e680138342004a051c49f0165004e00680130a3e02cc0d1818f07b6147c08c80198a3e058a009c0a3002618dc317868b001a148405986b90b6619040c7816b05b6068c0c7801882d7190cc0b82f30b6a0cf41a340198cea18dc31e81d50031004e00686370c5e028c34585210d7216cc3208547031e05ac0099201043a0b6e26984da843b16ac2da8954802718dc31780a30d1605ac00685210b46063c2d5860f0d72190432182f3068e004c19984da82d7168c2d5860f001a18dc31780a310fa1a2a08cc6370c7a12a433a81472bc1028e0c7800d0146147c1ed80b32c05028e00685550d0e15242a580a301665e546b381a318ae4b94107803b1a0e36fc65d8ce9190204d4a9f40a3801a1a1c2aa820f0702151c2a4854b093e5e5462b857b1a3e2f42019cc9704fe34b2006c00d3089004e2da8643068e5b64379400d802600340c380331af900360198119035600cc00680132a32052417192150236125c07785871ace028c65e805f1b82346c6e58cd31b5a23bc39f9564823300cc45380128067004c00681a1033e546498d8d1d12950036009800d030e35f40098189001b004c019800d29fa06ac1719215197a083c6808db919ca4ce463d400d802600340d09834801b4c6c01980132a3200340d08cf502d61b7c37584d71b8634bc18e811920a658dc4a5416b801a00cc00981a10c86083c31b86410a8e18bc697811909b60b6cb56905303a633fa019c16b006634020b5cca300265464006820f0076151c04d803329fa370468d8dcb027a09142a9896d2b3d00ce0cf80138ab234042ac821d002631940068033035e15646328013043a026c107803b0c6e190431e85470a9215343178ceb092e161c6b380a302d609548b8960b0592537ca8a894482d70034009821d0ab231940198ceb092e161c0518cc8806705ac45f8ff7006505ae2aa809b02d60d1c107803b0a92153416494df21ea4b9424b8cc10b0e028c4a2c70b0e5e083c6e08cb72912334a2acc21d002606342ac89450d721bac69b9643129734fc107854718de34449fb8d84928b0034009821d0a9a152c26d820121ed15664a2821d843a06a410e8dcd0026252c2ac8d00929718dc31786091d4e069a2acc21d0a9a38ac04d820f0702151c6e08cb719ca372c1e3843901e63fe4c06894b2ed9087610e8559002601ec00684148ab3087431b862f0d721a2210ec013001a087498d86090829087600686370c82190c31784db2d5a16ac2da85490a9a537c631420180e601b420b401b8dca105200cc1d72bc1004e0068ca3002653f400c9021041e151c16d821d01de33446e040199e96004e00c800d002653d468184bb200260d2009c01900360634009401b831e006600d9835003653d46818019001a1ae426d84ab034608040ea81d30ab10806c0b8c5725ca095c6518c65001a083c01d805f19820804385874713f20d1c1648a1d0bde1b44a0a8d19194a33646cf8e0c943b1bccb1b86d50ab127e602f9817041e00ec191833f26ae17bc368815d19b1006e63c801919463194107803b302e068c63340198032006a4aac6d50519006e0d285b518ae16ac00d401980320034c2785b30c821ae426d86f309e6132a00cd4f518f253d4806400db08a00642d585b5001a071c62b8e290529003698d800d0032146424b8587199a242c0194945831e3622485c20f0a8e242c4a2838b12a90066c22800d2636149400c89f903560b8c90a84970b0e057c6b38cbd00be13e450e823719e1287698d800d0a4a00644fc8db3035527e698d800d0a4a0064453c19d1af9042e17197248033611400686370c5e229c2a4854d0216537c18e831f001a18dc2d585b50c5e00643788ea70035006607292b30031042e00686370c5e042c453c1a70a4a1a22085d31b0de200340728c010831028e4fc820e801b611465184f90a92153465395190216003405181891baa14d4a6f8d3125ca545c68b400d801a329ca8c810b09f215242a681ab2636143ca6f8a1d197a229a50eca1d0cbe3c7cb9b48a7a5ca18dc32085490a96017c2408cc1114e0ee46664d2fa42a33fe65e820f070233d4c268c6f0e323372085cca7194613e42a4854d033e14d467f811929be042c6c795171a5e34c6275865e9a5f017c68bccbd19e133fe0a4811b19fb009403e91fe99c750840ec4ca7801a13e465380139946083c6bc8d7518de004c6574ca798ca328c27c85490a9a329c675805f29be363c660818d19e133469628cb69993017c10783811b0a32bc6888cc91df609146474ca7801a13e463cc20f1af232bca878cdc801b0034c2248a79946083c01d8c78801b329c0068ca309f2546417181a1242a338c668827f04fa229a668ccbd00be4b946608cf0997b334465e4cf1841e00ecacf8d0099c70b8c90a805f2a32328c107803b0702151c2a4854d20fe33446d994df046e408a653c19d001b0034c224c97809a011c64b4c79a73a31e467f4ca3841e0f141e38db698c733c4146401ba8420a3a006cc65041e0e0480b86e7003613e42a4854d061e547c651853509ba329c0d38c6329be338c14b9817001a5ed41a792a899c716ac2da92b9006505ae19f816b00e201bc1904ca79946) (ReplayFast.packedGroup 6 0x46b41a9817324c209a4b9b94c1157a2ab490383e1075e25b4562438782ce4f6452889e52c462aea04cc099070e13bc2accac70a474e2458f44ef96b2301457f864b06960adc3588a20870f02640b3926127b215649e193bf00fa300420c853b24a213745f394a70959026626a84d9260627e4291897d0c965c9c42491ad013258c455640998c965c9c428880b10261f14424884f2736177c2e084f909de5e8426e853b07fe5f5caea85f50bf20e1c1c582492ba21da438d87b90b0615ac04c4847955e4e24582452389b213544fc85c126062bf4212864b128a2c4455c834b0d5e479c15b8847109e2dec9e0866124a22e5c291975d26d1251632584250b824b64b9384dd10a214ec3e2877507fe57541c0838b128a2aac57c865713820a7c12e963304e12516b93884f175a18649e08944975b1964591834b056e211c330868895fb17045988ad9143b1abc42491db25da28024fcc16724c218cc4fbc63b0d11266e96c8b6a92df197c7f74945928a19c45ee4441957e2eb4b3a8b1683ef0cfc69a40f7903a27da04cc5df0faa49042e683e10c9610942a086632b9620e4bcd809903ee03dc0ac977d0e920e0c3f2843d08825dec09c849a92db46b42a0866324b6572c41c834904b65a124a5c94b2355255633893089297493c43097a4928b4c445eb490b996a382a465c20d01650876329834f055e109410e934a915752f49664215912635843488215180215ba453d2d1115922566d78e871d9d220e33986590d1a0b54320400d801a34aa43ec00d1f8d1e3e0068f8e8dff003475f46ef801a36c2371c00d1c4d1b760068afc85bf003416f4465801a1192368c00d29a503f600680fc8bfb00342fe4279801a09e235fc00d2b991ae600694968c8f0034a8e40a1801a0282321c00d24f5180600686008c830034b38463d801a49ba31bc00d2ae9041e00681068c5f0034a4a42d7801a0b5a174c00d05d1187e00695a88b770034a7440ff801a03fa2dac00d0b7516ce00686468b5719cc6de45a78b9e17344f14369861e0da22d1cbbd14aa2afc4f4853f041a3254649459386de0e9a2c3c029005e0fa4420457ba7125eba2b9cd91162915663198d9a8aab312c938454d8ca225ba2a5c6e30ddd15260548c768a8f03ac5fc411982620462297c6651cb9148e2f58dfa89df48d493e861507c2187c9e384ac892f011ca9d44338c9e387a199c63313350c3609e830c8637169cbe142db806e54fa151c0390da108762c9933a841f193c9cf4175849e36ea0afc5cf0f1d046611e831a81f718ac9f240b38c9e4b8a04dc0390dfd017e07583db21f100ce0478b648027097440d400d801a017c6be400d8066028c00980730136003202fc5b5001a00cc009852300a601cc31b85ab0c8253bca9497f08067004c02a8051001a32c44858ccd0b6a014c2d59528802702cc006803301d218dc317852700be004c46586093009004e07d800d032a004c2a686431fde151c0cc8221129503ee009811900bf00340198527002616ac3178183032a0664771805f2b9e5e140ba858f1b0100ce01980b3802635f2019c013001a00cc31b85ab0c8216d42a5862f0a46060c0ca819901663b8c02f817501f601ecbc88087049e51bc14a81b90ae503ee006852309b502ce0068199032a190c2a3854d02323fbc11080b2806700ccc2240b38c863fbc10783811a7e32bc6888c6f309a13bc6ac4033802635f400680130c5e00cc2948183032a0664059825700be05d426d807b2f2102ce0068199002634dc4a54033801a004c2d1862f0d7e00cc0c181950332017c0ba84da8067003427c81950332371a009c0130146003431b85ab0c5e00cc345852f032e066c0c08193241a3b8c02f86dd0b1e372202fc6370c7a017a019c0130d0e00cc6e6409b83e253ba009c00d041e0e0431b862f00261a3c98d85550a62065c0cd84151b9660343048547308e27b2009c00d0326004c006819b041e0e04c0b8547032e37046e58db918f632dcc0683f708722dc202fc1c1037a5782009c00d0326003431b862f0d1e168c2d5860f0aaa066c009820f030237046a58db92a1a339465b8c7b308e033c7fc888308723d32019c19b0019004e0cb800d8166057c32180131ba2004c059815f001a5c9402980510c86151cc0b82f3260e22544558c5d1b0900360098d7d0066057c0098189033e003417890530166004c0af828105b50036019800d242a02cc04d819f0312249c059815f05463304a1592e5198a017c0098cf5041e00ec1c0951f0e1e1c6c1078d7518de327c66e4033801a026c05989270166004c8d4815f0166605c00993070c860bcc07d803300f63b246ba403381f6136c059800d0c8618bc32086370a9a152c87b96ad29ee00cc009820f0702547c0af821d03aa0b6e2198cf4843b605c983820f0076017c66282a325ca4a0467a8caf19ba1ccc3b240fb801a026c0af80b3002614848d498170c860bbcb25802501f6598c0d5415f801a004c08cc6871b1102ce006809b00261a1cc0c409b9b12004e04d85490a9600340519795023200ccc0b8013033a02cc343892702be061c1078d011b72358c82a8c7b19ca04ec1fb895e82d751bc155409b802615242a5800d01465e5408c8033302e083c01d80b30d0e05ac8f1946f043a340468d8ed11b96026c36885ef1f0e1bca10ec8bf0555)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ddc8674b7185ca401a5b6cc830e992c9e4eb9050960b035406390d5245239c257ec28921112be61e583bf078a2ba686d90cf219611a49bb4ad7ac32506256acecd1e292b3e71c8dff09fa38ca434c65923ba42b41a48868959b17543709714958b174c3789318955f127c33986f125aa18c465581f109d6257a540c27d263d29a624786aa9213127c2758908949724fc462892d11be317c4924a4381aa5a8250ec0a32f2527e6a6f868e93ef018c0f549d98e421d9c6ad80ba93af47cc0fd92172bd1003e21c800e938303d4181811e892f00d424b499b860635bc05d497d8cde495a4b6d127226e13fc80849619cd60c04729495f805e14da0b6c6e502d91dde01785348b9f173c9a4877704e12426028930090ff0fc443f48db83420bca44bd2dd2ade56ea423c42923fa48fa3ccc29f13a918a61578628887f58f421f46298d3225fcb1189ec887f2c0c3cc8629108e2d7c44b88db068a01ec16486651702277c272825d0d96217442d87d50fba46f497683250c3610fc4a88b8891b7225c31484d728b626242ea89df16be108c5c8864f0a7e59ec55b48978c520d1403d8b748f332c0c4238b5f0cca48cc42f885b10c61dd440591bd0e0e1e6444b890910fe275a44bc629108e2d7c44b86652466218c383885b237a217c405877511b62546376976491b7276c488887e912f2d7c2118665108e48cc431870710b646f442e87dd10be202c3ba848b08be21fc4ea479996be1994423923310be202c64c89d48c53211c5af86650c521e64526923310be202c44b8c99134d225e3148b5f108e1e6452686652466218c383885b237a217c4058775112e269c43fc5df0b8a0974965829f104a34241b185f906ce090c1e6813b12bd1e66314884716be199445f85e309b2135c5258a43148e29142f0925b134e1884b02885b04ba1f643ef91bd087e186c1924629908e2d7c9c08665056221fc314842716da135c45f89d70f322dd4b128b7090ff4e043288b710f33275c44c97e30f322dca434c1532649211e1a6963d16051ba61a188688b130c44326956706c616249cc879e888345b4bae84408d631b7c94246a9884a1384747461989aa50840d5443f89be109c932848b2d1a10fa2d5cbc108062d822d3c12f054515ae33292f909ca109c8e14559a6920a7c934452381962542219c4330132142c291848102e64d62291d28309aa10cc04c849f0a4617042d385590ad62874598456b893e1564591834b056e192c3588905141515662ef856b0ab2211c63893891649169e565849f0bbe169c3259727109246b455e86652736168c91945a7955e2b3c6388acc8a47127c2d3852316b230144828c208a47148c2d3caff15aa2b8455b8aeb0c9631d22cfce1b1db63c02277d393264d12060b3835303b9110635c81da886700bc25384a513de00bc28f86f10c210cd669089e4843b178433185cd271d00be04c802f0cde1ba2017c4d9005e2f8c01784d9175200bc26c8ac909b2135404c802f08661bc419a86f10cce34e45908b69043a297432c8c8d17b617849a584dd0d2a27dc29d421d8de210943338653043a258426e86950f0e14ec9f792e9082204741128ef0886700bc26a84d917850a161a68e36805f10cc5d58433050a02644cd86f109b200bc220853b09ba120496c96b31621110637884408903137427592d913f100be32585a70de20d1c30c86ab10a221243e2926b12da14ec1ff8413082200bc24083492e6e47fc4e081532cba2daa240c64b0b4e120458886b113c5120632583e107f227cc1c586b116a910ce142899b12fa026437884d908661964646859f0a761106209841110661a42219c64b068e10cc96c89d88867192c37884dd0a762764209841107c2173492c802f10fe2144427884902a61f143ea91db086627b458d8d2115850a1604c85e71336135427780990de213542ac82850cb232342d184810a76104c20885ab088112062d184dd0901168e1a688da8903192c240428589aa156432586a901321bc4355884f10921e04142853b0826104401785a2850b1bc428684eb1d120a141a6844093f32c4455c967516f5167e26e84eb0b3d27de20984110b5527664ea8b032df62ab24e0d71303b90cd60b38334933702640b386f109b20cd61a9965f24c20cd44fb496d89ba266a4a2c3111b3100be9968893072e1a4401788331805120624086a98b9e17344ec4481a7a61aa4240459fa9664e0a240c66715d102669418098870f15042cf409989b202645ef84d901322da426c8099070e2f8c59083f113e10e1e04c84d509b20e1c61b8aed1866059c9ec8a112c462a021c3c09909b22f7c0b3809909aa13645f185df070e49849ec8481128a2da2240c6450c760ab42758481023a2b24785831114b9251634a91ab249e2184b7697b515c50e1e0b38ad727b227fcb118a68813302641c384d517810e1e04c83868ed358c45514559959e4e2459344ef968e2fbc577834b056e4a4c509438789aa03de5e280f70c960e1c6448ab0870f496442491ad2c622afa07bcacf2c62216c38180f68133135426c80990a1e0e1c2778559302113be26c84d50132143c1c384ef12fa17d62b58a9d0ad6177c1a6815f137115ae3258c8889df607404c438782ce0e1cc088ba727b22b1c33c8a5a870f059c98185c1303a177c1c384250c964e6cb93884f1092) (ReplayFast.packedGroup 6 0x435470583b50922436cbc084fd174112464b98ffd0106051c58242f985f202dc73889731ffa04d40e990e303a2020c0f581ff09fa13fc0a290db2452435217cc9731ffa04d408680b71ce2074c87181c51f621d3c3a8872f0fca512c17c90db2f0213f45328b7485f302dc73881c512e63ff4479808300c6051c91490d505f2028c25483d91cb6116e0d190e085f325cc7fe80b7121639c205bc0b71f6221d485b42f7830e2bc2145c9731ffa3ba409a80630e621cf4a25968b1de6265424582c90622111486d90ab02a2097e60084a8816f054c4b98ffd016e354c6a787fb0e4a1c8c398873d0e8e0a2c11282f71ea207640978ef3132a0d24336825f1dd2512cb4593c921e1097e5cb90ab12e63ff43fd8723051642dc183953120a20bdc7a887250e7a265417c8ef30cda054c05b81d90692076c26e80f5025e1d1c04a80c7008e255c87881590622109c12f430785d655ba12fc4450ec2018c01c825f0e1e0c94248879321b61f74978845b077a432a17bcbdd12e63ff43fd8ee9026a1c94398968b05920a2c04188192156558482882f725ce47ca145c9731ffa1fec39187470e4a1cc404a80b701064224145835917ba3ba409a80f32d16255c0ad82c9216e0c1c7a881d51032438c85584df09fa138418890db01462b92183c9731ffa3ba409a87250e625a2c391874701e6512c329815b084a1cf46a98d4f2a6a0c1c41b93b4972f2e5c17190b698670f041864bdd97ba42da5fcc30113292e5e0a48083064120de39187470e4a1cc44b98ffd1aa6353c774813501e6512cb45956102b2056c21288370696599a4cac12f2839060649590aa8107060404145159b4e53c20c0c5151f62060485b40838a2a3ec4041830f10ea4c7a38fc0a328dd145628a808300fe021c03189731ffa04ec5fc8e0b132a438c38f92e121aa13fc38c83f7172d1c7e7fe808f00c639c465f871e932b25cc7fe8bf91c16020c1878c33132a3d547a84c3380fe021c031841721aa0f348724bf9810625cc7fe8c3321c1145661b85151f62433c041830f046e01fc04381e51896382c62b8e7118ba43541df95a117f23d4262ec08700fe08dc04190cf1896382c62b8e7100c6575a62bc13b00c61c7c1df8496986707946194c4ba1c207940418c33861e068c98f4515a1c21454867818d186630de4b98ffc9867382c61b90e3039e30ca61bcf5108aa30cc0e58e712afa1c9439e94f103123ba2619c1e501060c3c0ff451581060c3c4b9851497f307440ff408381062fbe87081a3216d2ba60c28fb0876b018ca824083a15625cc7fe90e51c160ed404190e303aa073c7a88fb1132a0f3c1e483c315d1265611b807f010e018cad0871f882e4352041d0e501060f241e190cb219e0dcc0438396810708dc85590e500fe021c041902b2112012c12a9051007225cc7fe8e0b019a2eb486d83b50e3e0d2403192810e161ccc3a588f321c22fbc7d881c703123d444ca8ee897df382c047952d200e068477480f30eca52940ac471f9ffa019c097813d026a3d4486d8ee9038e03e47d8865f02061114867955917de1c7c1d44bad827a0f3c27e959e876b430c4b98ffd1c16033412a9051007201fc0438083205642240fa804b21ca08dc0318d55076a3d44097830304521d9c3b687010e820f3c1e4953521b6432c4958ee8876b08dc03f8087010640ac12a9051211207d401c89731ffa382c8618bad1ce207147d883b5027a04d486d8ee901f22fbc38d876b0456040caac4bef9c1654b48038bdd834243821dac23700fe021c041902b04aa414484481f5007225cc7fe90c3175a39c40e990e3019a439403183b50ea207ac27e84ff21b65dac86a43b580961dac387946304560f3c8678565076a436a5d6c0cd2112012c872808d01761c943b5822904560c0c2b295591ea20ed486d8b71827a5d0a41dc6730d1a46c441d4973a16e066c87048cf88ce0ba2031d0e100c607c47fe44578496364a031c4d900c63d4427c8457038a3ec44678ee9026a03cc4b981a31c16033404794e503d60b24982497380c63d4422b890b83a22bc2467c0631ea2115c0e8875583422bc222bc1e500c63d440288e7108ae3ec43aa88cf21aa147c01748cf833e382c0318f51242a068404a88cf0a16438c65f813b16f22dc485548cf87fe079430880988eab39c422b8fb1018e13e477481351a85115e0318f51031e071c5784453826a233a031c1f121c2114c86a851f21b61434871844f1ffa04bc27c84571dd203c4a7887390e9a07ac0318cca88af06240cf890b1f61114e22990e1033e382c22981f11ffa035409790e109f207ac3a6874f0e7223cc3aa95872196562c867897321c625ac22b4973a1c206242858fb112e6436a3aad0e1011e115e0c48fb088a707c47fe80d521c204bc27c8d531a9e3ba407884531c1607ac907874d0e9e1c8439c872f2a0654d443d84230cda0abc32987570fa655f4738804f005e122421e83c507ee1d52229cee901e207c47fe80d521c213e46a98d4f17ba436c28590e317de219ca72874d2a6625acaad920f0e42114c22b90cf055e194c1ea87570fa610f4ace8237062642ac0a8941b17592fbe5f790e097bb07c47fe90e109f22f745f7c18d1f612f762448ee901e20354a99920f088a11445b99780975b50647384b97ab16432a5bdc19d15e12dd6ac590ce96e7)) (q (ReplayFast.packedGroup 6 0x1bac49f44058086101428286ed0aee137427489670bc2198c48c9247129915de26e928710b61c0c35045058dce1e32202c577126d096636488291931010e02186e7009e24bc12c893f008601bc02880732d8a24a4432886711be14144968169124a12a4483848b23023a5c7ea8f7f080a1e42282c05500a220dc0a984af0fee493c935929710a61ff441f964503ca060c9d88504907f0d2441f4867803e013c1ab816703c5219649f84df125a351449288df120a231241bc35929a1010e12c804280eb013c02881f12ead010e00f801d0042008c4a1893f008624bc03a892d106e1bc4bf74837924a5ce449486650c96177c2e097bf11be49cc43883492dbd01d602a894300a201d4af2892880eb4e6c4924043927e250c021807512491a8640e887080eb013c028807512524e6c6a4892d03ca5d5a03ac05500f2577c49b86a11259010e49f89431276249432580750086138433ac9292bbe24b203ac64b00ea199c462425984b21b7c4a145778ce215da12cc6ed00aa0144492892f0dd624ec2ef825908fe20dc245892884b324bc492805500a619d4af795df126e24b412c8906906f0154028847f1252138c8c291808f1b25044a947658dbe25f23aac66f0dbe4f823a0c6050b691cf61a594a48bef19648ac85b28afb100c917454984ba337c19242ef91b60bba296c6532cd505fe80c817f1c45145621283e126e5124627087f310be2634256445b813214d21dac063251a3fb2183c247049617da17cc0a311050bde2f683552f090a2e2ef834d10fe490a091c3d50a16516208cc0f9025257e4467410b9d02042c0cd8ea082173a0408c8e7519423984145812302163902145c0712bce034c736860100c5048e0288e53025e00dc08c8e7500aa3a340298e6b00a2394c037807106420b2443d81230e6504c649e811482473dd4752411980a60144729896102320bdc09881231c8104c617c8ddb006a015474683070a9204c41e18ea48263046402980511cd6394c098828b01ea395c0c38e80860f065475042f9833a3a0208cc11905ef0b2401080712e4a3904166821b1ccd04660288e5300a639ac17b82f90f1a046217cc0551d1a3a4c1df805300a225844328e5308aa3a8c2288e9b1cd608f4098805b19524a0473085171192101446042f780aa3a340288e5308a23a6c039806f088a115467b8ea28247501c091428b847a0c044d041ff8146478a0f9c2e52add06061b7803b009a0914035879b2ede100c151411f80964d3205bd4912831020e3a187390fd61d344fb849a80c7018c05b8e7103024354970811f21b60be47a880b71ce2020c7d881cd21c6113c4b98ffd09fa2fbc70580cd1866433a041c0b71ce2060486a89731ffa2fbc70580cd006a020c3a3811f21b60be47a8812f0092018c07a808f02b24b8486783c108a2559465a873f09fa4a0487181d72bae2bc486183d706964394865852d11de08fc7749051060e42220c0cbef010623cc08f90db05f23d444b98ffd03023ec472d8eed088a11445b94181823e436c1e589731ffa14045f78e0b019a0be47a880b71ce20734871844f0619020e17c8f5112e63ff439d8083030220bc7798ae91dd1060617c8f510e9e047c86d89731ffa04bc05b8e7100c6114486792e121aa0354ad640838e9e25cc7fe8e0b019a020c08f90db12e63ff417c8f51025e02dc73881eb03fe13f40eb90e2810725cc7fe8e0b019a1cec3a7811f21b60be47a8812f016e39c404181eb09fa438c0e681d71f62430c5788995011e0d2c6d9828a823f25cc7fe82f91ea204bc05b8e7105ee07cc86a84ff21c2438c0e681d71f62430c07a81810e76047c1da8e0b011e2bc41a581a1051748dc14587488303438422d819f08b623cc05b8e7105ee25cc7fe81f321aa13fc87181d7218607340318d551cb60d740c0445b8e8e1cbc47982f91ea202dc73882f712e63ff40f990d509fe438c0e68fb101ea1224774944b0eca194c1da8e0b011e4cf464f922102b50ed64b98ffd016e39c417b81f321aa13fc87181d721c2068c57841f392e602dc73880832452052c0a890ab03fe3ba405b8e7100c6075c87192e105f23d4404190cf08aa20bca02874105920b343b690512ade086c84481f30af90bde17c8f51016e39c404182f721aa48a40a581511dd242ac1da88812a6a430c1808afc876b25cc7fe87390e9a42dc1da80cd08b6382a1dac2f91ea225cc4338ffc85ef25cc7fe82f91ea204bc06a82f71dd2145417c8f5105ee3ba44b98ffd01aa02dc73884910396430c1ae90ab02a20ed4871812f00c6115486781eb07aa2db2248c3b521c60be47a882f71dd225cc7fe80d500c63ec4a72955b12d654cc867844507aa580c18890aa876b0be47a889731ffa03540978049016e39c40418063039a075c57c8fb12186219c1ae955b2a661d4c8558303088a478c0a8908921ca47e44778b2685ef25cc7fe80d505f23d4409780b71ce2018c6aa82f721c607340eb90c306ba42ac49581eb0e9e23cc5bd8e5a85ef02dc73889731ffa0ed47d881cb05ed0ed60a589731ffa0be47a8812f00c60ed47058cb50e3211141fb92f121950ed617c8f51016e39c44b98ffd01060364a0d91f907b2433c86584552aee51e477942f9816e39c44b981d105f23ba487087551ff90be605b8e7103a6438c4b98ffd00c6043417c80d5019a) (ReplayFast.packedGroup 6 0x4dac270840326421884a1f91c5043e00f224cc4e1236e188210fd24f0f8e04f41e7849903d212c48f6821f0fc51f2627c97f5186a137c6104777887e2e6239ac1690aa1101619f84048d430d0490440738cb20af403997ca8ceb01e43388659191a1a2c234946f23c60c7c8fc42598bbe096231ac3e10c5b100ca9145f784ba173a2ecd3891375149630d8615295514860a3842c8a1f143c29285290a42116a2dbc0ff2d7d004600885f68b0f0044434455f80221dda2aac01112bd15460088846805f00440174433802210ca28dc0110b0d017e008805e8a2b00446de43ad80220eb2251c011094514360088f4e8a0b00442aa44c58022480a23fc01110650cee008833a88c700444f7442d802236d220fc01123f9106600891fa881b00442af4405802247d2135c01104d50fbe00891dc8737004448a43978022474a193c01123690afe00891a6843b004415f421b80224692100c011232d05fe00890f88217004487b40b580221312044c011219101d600890b480e700442164071802218d2037c0110c5901b6008904c80a70044822405180222102018c0110061013e0088088808b01440229405009d014656a8ed2809f3cdc2808f7a808b3c54a028f82808719b43504021a666100c3f6401f89c65e2c74a401d8bb2140a008c0111252242401040118042007400881f12e890076010801d0a1a144c28d8519008a0044021804f00a22494496939b03b224fc1a4976526c6007c0294045808a008202ac8bf033601ea029c8df113621c445b8932803f01bc036801f06865d9405a4011803a0044029850d0a32073c0b388df00860d348a7405382ce05a400884dd02a6010c029805511d25c144b3405589ba087447e87ef2f6a22f2029c01d1fee008e45f818f00f5004600881e502fa060c01181b500aa013c028817f1e0a452c7b691411d0a023406280f1025a1154a1180ba8047010c0b380228023059c46f964502d2054c00e8011031e014c26c807b1fed014e1a48043003a01540288053064e147c23f807500e1014e4b39389118d00460088053252e2154021821d12ce4fcc486405384360072008d6450692010c00e806d00a6013c02880730402042c19393b7072e0e6c84d8f851d3a40bc097801121ba182420f439b808613844974397a76e010c32e936325120e5c2708f9511490e5e02a8053009e014484d8f851d3a45dc817907d025e031c01c81f52abe4662193c349064e25ec992894c8403209443b410b89f208040278051021640cc7c480c7025e154210ec327127d0806021801d00aa0144295847f00ea209443940758cca209a038c32712b5010e02185050041010e01093370042010c26c976526c622e44c8928911220834953889100da01c44ce82ab18d5010e00e802100ea144c28684eb0086257203ac9a50402254c010804f00a201d40ed896902a65e84490421b80da01cc45f8418840307c401040978b921452021c05500a225d2010c201003b010c010801d00da01c41558063053e21c2022c4e900e9008610e80211176250c39a93db0c7a008e1a688de8043087445d8943043a17bc02180550046013c039810b228e450c1df80211e120fbc2028397227d008601082c9043a010c8a380552286013c08580cb00a6425c0288f6f006e04b443d87331eea454a010c21d0086451c02a9143009e042c0658053212e01447b780970bde0114010807107365834b928f09006e04b420685b70472086c834440d80aa450c0288f6f077e013c08580cb193a45442f7840d0e4a1f34a0c840f1f8a36748a784bb12c6548444f440d80a23dbc096803700a6425c08f915287df032c20687c90f961c8447994192b6e3f140c28e248737008c039928920d20fbc1cd913e87df014c84b8239007201548a1804f021601447b7804506de0fbcb928f08880b0fdc8a7819f1c490fbe1df80cb025a323c03585b70c961efc92e83a4812f08742f7804300de01540298045003e008c027805100e6042c49f85d52e2a22ec202811b25120e6c76f84631ede451c84b91431e1241a489f80cb077e03c409681f504720dbc388806b0e1616dc37c87bf07de0e2c1fa8097074a5bdc4c84463927e22ec2ea87350c7a237c1a68942843b087426e95d31286118c49784e109c619d2231c4dd2ba6250c557892909ca01d4496421d843a0d644a14405ae2a0084011865b2c7d0876021805500a601e410e8463126d08763628043043a101449f807b0caa22fc26b84f70bd319cc2bbc0a30d11101610e92a7127d0876362821c808710142bb86a70bd21bcc021821d8692015403c802300e60e5c9968943126e50344994043808610142bb85e90ffa1a9c37981e500aa01e426e883709e2250c492864b107e25c410e8912907f3524494483780aa01e426e89371286198c2f09287108a216c381921d103a20dc474938311c920de010807127ae086c68647fd80aa1a9c379807909ba5c840a9816902ce1ff44cb970516391ff60a984dd0ffa25a448191ef295e23623fed705250e1fbc47445e9808613cc02184050aee1b9427a88c50d4e17a449d892d125e24dc494866b0d42226cb638a4a8d43518432682af1a2915de2bb893f0d4200760118021003a007cbf746a1880a24bc36f91850d411e36414974e8d43010c26e8943120e21c42ef922f105246b493388c48aef))) (q (q (ReplayFast.packedGroup 6 0x15040a2825701ba221caa78d8307b235c40548cf30362336c6f380668153095c44383bb0a8a150c2a0853f015232b432f8445242a0e9c16482e50f6e343c3af8245042102a66bb8d730a0203540268257110e0eec02b85430a8200dc0548c6d074a3e2c3da85ef0e020914b078d0e815304346bb8d730a0207940548edb27be324206ecd7300ae039c06e80e319e6324463685831aee0f2c2bc84968b07023402b85430a8232fc6bf81c908da336c6f38581a6ee35c22bcc06901c631b406e8c91011a039c6798d730a0215e476d8cac8af331542a185410cbe111490a865905b216ec6b883a7291e58522b3c3d701d6221a2a6c3cf1b05152e2c18d828a670f1c1c8450d8a8a14fc166821089cf360c259c5410a7e092c1e785828723150c29f84390721116e1ed944e889b575c648424f849e01c2223c46f1ae2013402b838907865692203c35d1aad0ff606a80d31ae634f4127842c8713150c2a0844508de35c41e183a6825708fc6c1406586ba35a202ec0d5080d015e02b8cf3025e331c09a8cad0276355c09e8d770256315408c405780ae06c4663812d02fa32b202bccdb063232b40968cc701e6017402b85450a86019440a86f5012a019e0dc8c9080cb360c0338065070b150429f858286e3023c1adc19118d90cae0be8cda863306546bd43058a8a150411542abab220aaa17fcef522110bd62ef8be285a702445fd42d1a6c627b2165d791049e54a215ac31903ce0d92044c17b01110aceacf813d025e49fa14ec2bd0b0d09d6339981a845f127c22d4221a82e0842001c0d50005055607a93f08223095c40c410f886200c2056c29f17c1025e466825d0562109429f869b05320a74117880d10d60e241c287830efe043c3ba91db0eae044475592ed0656088405681550e361dac04b86fa845f0a7414c88cd0b960d6c18c94a1021e1e541c495c2841707c42aa41578ffa301a04bc22f0e2502461598a5f0ca2153c29f869b012223e42128097123e246c4f18b110b960834158825d0416055c98797b904ea092408780ad0162044438d82d31a161dac3c1877f02aa4b448ed87570ab652841c286fb0e260c1411741578562083421286510ee61dc43c0894923b60b3ca5082ff1571043e12e82b1041a172c21286510e1e1c0438d87670442043c15a82750ee61dc43d987811292476c167832b2942055c17f822f0ab61c541c286f4845f159c11742b5815a02c2110c25d056208342e586511a1649240ab80b0841710941e783c90f9502b604783e70965025e2a7809111f210941598a5f0ca214fc34d83e10b920e2c04b84f90416083402088ad0f4e5e5c0598807101e00d405684dd09121f1c3ec83f90fde0ffc11082cb056a0ffc480853304ba17c440f42cb8b0214ca15ac8ad101e1f646b5810f0ca21fbc2e483e107161f1c1fc8425041a02cc1e787a7015a357c047803528fa01ac3a287d1081e17cc41292ea84432d6c4d182b10a9a203422695108417153c04888f9071617241f082b314be1944445888f04160dc4511420b8122297c159854f11f2025c32886550dda13649538a2103e215e43f68a1f09ba255204bc9f30b9208341078797169d02465b58a5f0ca20244500963d180e08348e0884f0f0223fa048c2b314be0bd4445888f09ce288c04b888f11160e2c2e483e10ca2153cb2e8d5f23a21fcc3f8820b079e1f143ea83fd07f21fbc068870b11e602bc048817919f6605204bc2f514be0acc445888f09ce288c1a185c90a9e054ca428221012e083c9c6905e812f222c44784e714460d0c1c584250b920f84328854f0a7e1a6c04b83fd0f861f043ea926b1ad610f48d582cb09ba3684223866114164b1c40291171c22286c0cc84fd2011025e0a9888b111e139c5118343071617241f086510a9e14fc34d80a9056a025c1fc84890f861f043ea926b1ad646ac08682cb09ba06946d084470cc2282c28692c703722de473c42b5811e082c1918651079a0344057871b0e2e1c3c3a2831902221fbc3ed878505a20ad40ac44e7871617241f0865106e31aacbd08851109e4b443e287d527f60ff4aea87ef0416023c1e680d125850bd62e48a5f0ca2010410688ad041e357c3d3880f1022054c05487d90f0a35aca13810d16020d0c0d684d915e90ace5b5854b14be194429f869b07c22eac212924b071635944c191eb05ea2bdc403880f080649ac3ec965d1ad6023c08797bb09ce112c22683710eae0ac4159977d1302268c374890089cf2eac52f84e70a9508a6114876d1261139e212898315ee19441f082f508060f2c8f5880f0fb21fbc24d84e70fc1152e52f854b104e301c6948a00904f152c2a787fdac7a23e22a5c54b16d5015637588bf00f601540d08ed68a97109452f86510a7e1a6c1f08d65130647ac57b82f5100e203c1e584fb24d61f64b2e8d6b0fde023c08787fd0fce1d2c24d844d30560562299c54b0a65209612e81588ffb03443e7840e8fdf10941c58d6b027210f23f6c5370a7212241ff80968f2f0974158838b115a4bac406880706b65be2259c42504ba0ac41958797249e12ca01ec3e1007918d61f0863509211f3694286df0f9a2c823f1c4dd2d851f362f68359275a5e1426e87cd162d1446288850b005d1f3696c8b128f97193c96f843c8c4310fc5c644b180de069210fc0ff020e069201ec5c30bbe) (ReplayFast.packedGroup 6 0x33cc0328cdb00cf06246bd40658e720004663804900ae15142a180f5130a1bd46bf80951922075c6b489c11a4e09fc69e8d8301a6092403540178f5200ec03380171aee10e40328cac802f03743cd87a900760004663804900ae15142a180170186039c06d80e100d634f46488c6d0256091c120808d1a4e355c68786f503e603c46564017820235cc0a780dd0f521ed401d8001198e040c6b89577002e35fa081c79b0f620004663804900ae150429f91f9046e01ac6a08d828203053c3d880dd0ff2150429f80e907b6013c11b854a81bb0f246c140bd9a4e355c74f8d0e80cf1e6c39b8001198e019ca298cac80cf1ea401d80658002331c02485450a8606440be8c6d19b6023c07a86f4802f000466380490a8a150c0db81c119b6324407a822c80030004656831900c9000603281b119b6050c0008d6d007615142a180f30372324402380950dea1be43d487230a6635dc6bd801708b6585c6b94017800235b42a1803b00ca06c466d80f3037232440238545012a1bd43d485331aee005c3df8541088a11bc3698d7080cb00046b6803b0a8a150c6798067195a01946bf81d30392324466d8047018e025407986f90e465062032c0bd00ca33cc62a84fd1aee361c0a3862f025102f60338cad00ca33cc0008d6d0a82111409380bd1afe13fc27e8d731aee361c0818d71009a0ef42c987b5124e34f46c18249088502f60338cad000235b402b853f08da072423b8d7719b635c421c80f30261019e67980011ada150432f844500ce35fc23681d3039211dc6bb8c9119b635c41e380c70b261e94acc40678cbe111407c806519e600046b6803b00ae31542a084ff09fa35cc6bb8d7b020657e42338d7105d248540cf804d077a164c6ab82df18da1ed406e8e83019a1c02032c0bd19b6071c6b48065195a197c0a0844500ce35c2032c0bd19b6071464880011ada01946bb83c719e6015c1c887ab0e9e5c1a05ec0011ada01946bb83c719e602f46568439072251aca2540bd800235b40328d77078e015c2a0865f088a040464881d11ad202f40a0c65f19e6315490a86590b760b6420341018cbe11140008d6d00ca35dc1e38cf30076015c62a85450a8614fc02380c7242a0b2432c80b71ae211ec23a85bb05be0b646878d570486088205ec49b1ae21f843da859280cb33cc0008d6d0076015c0a380652a8e336c05e8d7f03a6324402380c7012a125a05ec14700ca33cc0008d6d017a564c6b840bd80ae150c2a083bd1af6116c6b9805d2a6e1d32032ccf3000235b42a0844508da11bc6bf8d71077a164c3da874d00ca35ea033c0011ada0ef42a085930f4a33cc0e282931921019602b81eb00ba030c9e78d728003019469e80011afe06f40ea822b19e5000610880011ae6019c6bb84fb0796015c2a195f308961ed43f0849a80cf019469e8c55028e019c67980bd19b605046568119096502f60008d730a86040482b81c5020611146488d712b06523c05e414180ce33cc0328d3d0282025421b414181e6019c6798037000235cc02b85450a86050464881d31afe01743a686f5009a0846ac58d70828300046b980651a7a114c2734067800235cc2a285430a8206c40dc8cdb1922379c02380951ae202f4081872301de03e437c8037195900060328d3d07ae00046bb806719e645940d8823719b606e464880c9012a02ec39287a50ec21dac1828d2704a209346ab8d0f1b0614341c4865f1959019e0008d77028e315410895d900ca34f406980011aee15042388d870d0e360c60a937d126a111a000c3d70002019c01b8035195a31b40a0954880cf360c1e780651a7a0924000806719e6034c1eb85211ae20dcca248d7f2b1e049402780df1922011c5d64521809a034c02b85430a821c043da83a70896139e6bf81d5045500060328d3d00ce33cc6c18237079e0004693825109670d846ab400181a6015c000843799220744115c35f1ad1000602585450a8208ac3b3876b0e021c9400080ba845b025437a406787ae45940d88cdb046e019469e85450a8206e464880c928321c943b587b90456349c12884e71aad01962a2854100ca0f5c07580a91aae019c679814322ca4ffc11b8d831a4e10dc6bb84b3102a1d9c11682fb037635a221bc14318aa0374108c1290c5e361a033c0650152355c033865f195a10dc6bb852120ae08dc1298cdb0422343a21bc065015207946bd8489005e151c348406780ca02a46ab80dd1aee019c27c85471b0d0376290823704a6360c06e8d0e8153095c2b34067888a019c2a680570935019e3f487f909cd0196054843700ca11146798d731aee14041e580d51aee0c34679406580ca3244023865f195a00dc0548cf31ae610dc6bb850101aa019c6ab80572902578c6c14065815233cc0338d570502019224bc5450a8604a407786f52d2110de0548cf300ce355c6b983d91b06051c06a80570a8a150c12583cd086e343c129804f1bc6038c6488c6d008e00d4a3e808d088e1bd40778128886f092c01c844720ae197c66d8cad042310dc28640a980ce355c2a0853f015235dc1ec8071049e360c7a982531a4e343c06e865f195a0b343ae40dd8072150429f8389088e35043de40a981ce050c0338d570a8a150405493ff009e349c11b8d830966515c40a40a98a860f446c18d71096620543da95f3037a35fa033cd730a86)) (q (ReplayFast.packedGroup 6 0x51120bac47908e6363407c82e90261058e83182df2429050606381d31d0104c60ea8cd682570f3c89c410981ea012406a948a8207026429b4101a8423a02070d0eb049644e206dc0db0a26449c06ec3cd2271036e0a884a908d2447c05ec3c3227101c6121959e8013002489c40679e0201960ca913280131ebc39391271c360344037800920c60194033912f1e0255747b2817d1f7e585c0dc8e808013386c893806f00e200241728c03005651ea038c71d224e386c068806f017a0f6488c83f700e102f688f8257017a3c04172936c817b44bc8938e1b01a200d409c8f75212a44cc05e81831f7d02f6393961704fe3a02038d5851f7e060c89940098f5e034478083bb07aa0f4489791192dc204e41fb8393071a153c0049555240208fc84a40678f5e034403783bb048a019489781390a3a23bc740804b27e901961dd83d507b2447c88c836f07ee5a9a030c139006e0f2c676405784a601c200bc24901a6323a000c06100ae35dc0988001198e019465680f1002e35b427c88e70e86562c0a083c11ae101860008cc700ca32b407880571aee04c4473873b0a8615140008cc700ca32b4078806100921be400b8d6d00ce0f5ca828c6d011a113202bc0dd00ca32b403380e119e602f463680cd01b635c40008cc700ae13e428981eb1afe1d3422a86b481bb019c06e816319210386ab8806681bb150c2a28001198e019465680f100c2012405e8c6d011a040a06dc067002e57646b640bd802e35b4033955300524cbc0334065802e35b403383d700ca052c05e8c6d01ca036a05ec0bd002e35b46c183c3042102f606e80610002331c024805701c21d9c05e8d3d019e1c343fc8d8301ba0e1205ec0650296005c6b6806707ae0004663854100be03ac21693ff04a602f2070c0dd0a8214fc40a854a81bb01940a58067046e10b4095406580ce005c6b68001198e35dc0988d7b2bb235c41e08065032a1efc67987431de6037206dd56d009d019e0338061806e00d40308cac80cf35cc06d8cf301aa005c6b68001198e015c2a180671afe13fc0f5874d0f6a542c108406780ce0734070406781c235cc0008cc71922019c65680f102ea0234636818d1af5038666d8185011e31b40f9872f0e8e036c6798001198e35cc00b8d6d01c235dc1ec85990c2e188c6bd819f2b1632b46b8944b077e040421e810908aa1f4c6bf926b23b6142c256960302ba355c1ae862483e7036c6798001198e03d46b980d501c235dc00b8d6d0092015c39d9503132a11149bb8d871ae21a1c1df8d57062a1c2a0c2c0db19e6000466380f5009215142a186f90dfa1d3c39d874b132a036c6798001198e03d46b980570b32188c2cd805d02b2056c947929d0959036e00b8d6d01c235dc1ec8d730002331c02480570a8a150c0a7818519b603d40f98c6d006a034404786f90442324406d804f046e1c2c1df82108443000466380f502e907ce0cc8d7a830b005c6b680e11aee0f640008cc7030a1114a7785171afe115410841858002331c00b8d6d02fa32b46b982110203150c2a08df481c303846798d73020232b40008cc7030a03d419541859ae603846798101195a04c40c2817d06e2336a0c2c001198e01242a2854311ce1cec37c803506b505d60658001198e01240c24101802e35b40008cc7020205d20c2c5450a864d120bac1751afe000466380f1006e01242a28543105e1cec37c8d7b033231b4046808f1922073466d417580022234663414180ae32e2098c0171ada00046638101888a11442c040e19ae6140406a83cb002e35b40008cc700ae07ac3a687b5042201962a1854108a20e9a00bc5430a7e005c0708d77078e14cc1c78cad00ca03846bb80171af614cc6568001198e15040c48cdb01ea06540808d71005e04c2080d56528f20402098c01701c235dc2998cad0a8635ec0008cc70312336c07a803b009215149708dab192231b404a81038df23532070c1031ae6038467980e9279e35ea070c0e11aae1a1c6c340e1820635cc1b080e11a7904260008cc701aa150c2a084451a7654cc6b884ff08d235fa081c5430a7e005c1e2838f07ee31b46bd8103033233ca081cd8301aa150c29f8017078a0e3c1fb8c6d00760e040008cc70092015c2a08109047e09241228d271a7a05d468740e1924e361a06ec18919b501966b983f700c331b40cf8d7a802f037400b8cf30f521ce40008cc700ca35dc0308cad0296040c06980d507fa038469e8d731a4e336c02f8bf91aad040e01d879b0002331c024805700d6040c095c12b1a79040e0008cc70092015c3cd803b00d608dc0328d7700c232b40a587ab085a35cc0818c911b063144098410380ca35dc0308cad02961eb438d87a90f6a00ec0a08d710206038c46b8c6c8283150c2a083a480c300ec3cd80651aee1ea439c87b50002331c02480570a8a150c2a080f10dea018403581410256324469e808d18da038c0c28d5702fe0f541d28d70830b0004663823d1102349c13e8d6880c3005c679879b0e6e1ec43b18001198e018406980cd01aa34f46368d7300be21ec6ab82c90a1a2ca468741418002331c024805700d604ac69e8141050235a20a0c001198e54d4181813184fe349a095c2491b05019600b8cf30f361cdc0008cc700ca32b407884392c25040622886d281c303340c28c6c80cb00ec3d4879b002e) (q (ReplayFast.packedGroup 6 0x4b401b8065088a0484a99873f09fe1c9c89b8469223e585c6548e81046e03642514065802a3c040018f652c060194b46931f05922ca4986406580063d9480890eb06ba01aa016c01507b600b403281e529c60692033d60321d50196ab89010805b00b487e9132805b572403d9606802b019400a4019a6ee446200ac019002a14448994015a022006426e8067002a3efc899819f1c3601c489793230256000c7b28d8d01061114228911f2bea0f4c33883b1005a0dec17486908107023c066803500063d9409780491de650ec39d873f095623cc940952d0532136c85b807b251501c604780cd006a000c7b280f5225e04bc0248ba10e32542465a955b03d6112424680710e9a567c88c874507e60e0c0ad81590dea12b412e82b7044e08240fc4071a25e000c7b2844508a24ddc88f40678032019c285913280cf052c0018f65202204bc03391330312067c7df8e1b019a32d40f584450e9e4bc422d88f32232327c8934067a266404402d814b0032000c7b2812f1b1a06240918fbf223e019c25492f108b60eec88c9127227200ec0c09063010643ac125836106ba042485b9115060209f484a4067a022000c7b281891f7e00640a58123223e04bc2228ef30e7e067c3dd8e1b011e50ec25584db23d25b2c6349118803340440018f65226e019c27c84ff09fa449c899912f07b606240a584a91f7e1114a1280191d01019e808913700ce44cc0018f65025e01240c48fbf033e386c01a80cd03d625ac3a88753223e01c438780031eca01246c69139049623bc87590630107187ca3d4071a2720f241e691192bb2449a035c301222a2a0484a40678006344c897901100063d9409780831de63efc00ac1892265000e033865f016e3c0400a901100e244bc09e806b000602f474097070dee483a05ec01528424f7a05bc0150153016c808407180d6000c03380152022051c32f905702523c047df80ef026a255c9078e8101aa034c0e89127216e445402f8c8a80d7019c00a9011015201ac89b400380ce005480880a9226e000c035c4ff09fa449c899912f028e116a001c067002a4044001912f028e01ac8f1946f09524cc41ec83db223e44648939139009a00ec82b81431f7e569c4ab8249047e0842035c003225e564c00a901100b6000c897814700ce447c026806b224e0efc32f812902863c0401681eb006e1d343a9959f0f6a1f3cacb840f22320dbc05e83a480d7000c897851f000644bc033865f20ae0402001c015202204f42448067015244dc32f96e126ee447c1e0844b14ca1f843f387b50f9e0ea41d1836d2aa6000c89340679b1a01ac033911f08f611d405b80712dc2485407c865905d21a32038c0a9226e0054808806b225e13f40388ba0816f02dc033c015202201ac897813d015244dc27e84450782126c3f087b518d20e8c88c836d00ce1114035912f07820054808813d015244dc27e849b0fc21ed41d487e70f9e000e06a8003081e02f62bf913880d711bc88f846708e2111400a9011015244dc0b18143018e13fc893805b017a44e41ed804d028e00548088d8d00d643ac08c805f1e02018c124844323e21c8457880bb03a23a02035c24b009a0054808806b06c21efc85b83a901d64ffc2b49094818f0054808805b030a449c0a3801520220714237911f08e2119c0b18fbf12ae031c74041c5802a40440e28e81226606240c6859e830b11142378185223d058e6c680370072058c7804071802a40440388f01026a02a40e4853b08de447c8938445030b005480880a9226e01743a687b52b6a0614ac140718392449c05480150a7611bc88f83bf009a119c238901101aa14e427c8d8d01f20ba490a819f21d60b7c70d814320c600d403841c9802a02a409885548287051c00a90111b1a04ec09a90eb02323c02098c51f2265040600a81a8818f48a40f582370ea6364c89c4067aaa6449a02dc0cd018e040470d401583623efc00a912f015244dc0dc805b1d0201947808037027244cc0f88067224e03a409b8f0101e644bc09c81150e6205040988e1a826f53fcb7041318e4a55f205bd58b223d019e27d83cb019650640cc87250e56386c38787d116f208dc207829b0bde5e4485b401583e207241ed916503623efc098847108de11140a181b9037644540338e8101d20f6c88f810d016e018c06480bd002902de88f825705da4ffc02b94d921d644e484a930d05f628aa00ac0371d02025411b804d017602dc39280150e1e04dc875825122721dbc84a41c983623efc098846f223e111489383bf03723a04065953d016e061688c836d2b2d05d60cc8e1a8263050c09481b11f7e050470d80f91e02050c6c681b900b63a0406294190e4a04c487586850cfe1bfa0a0c199226504c601b830f026e038438783bb095102a60de80a88227562cb7040a9a02205040ba8113225e4c8c0958131039207547df911503a604f402d8e8106be42dc12b80a901d6221c88c913907a600eca0c8725023e2dc484a824513ae418a089c1d303923efc0a390111d020614780813501e604c40ea911506be42dc02f91272c2e1c94398811305924d520bac175202207247df81d31d02255c09a865f1e01084674081f3a12a09fc85b41858cbe05d6236869102ea3c04236912f08ee447c1e09011088a05040e481d51f7e445418680f306be4c8c85b80a92dc2) (ReplayFast.packedGroup 6 0xeec164803683a7196416a85b2839f17ac9cb9655075608cc018414b830e052a0e4c07902b1071610680b6813b02744b741b595462a942708aaa83670fac01841af893e04220d5c12d006f012401b8c58831b064c0014185909e21749c341838fa61f548d6884f270d048e37881230d21060661a8091189905d6277839e82c73af47d684391f51056628786f28297062419d4149829259a20a1cbc109be2ed204cc0990a7905060488b92826f52a47874135847e07d4114413187720f72091c6f103e2048c2098411005e15542f388bf017211fc098825704a2600c14781d724f104c69b681310352069c300834728423d6a098c167039a073c1cc8347235104be37884a7094a147c23186108257321426941238a7a144429d411981ae033c717411786a222aa089ce6f1fe104260f884eb0205040628f8527013103e6158852c81d70d1c00140e1ada2184206fc60504f10376217837e81b718cc65940d98cb21a22007c139001d006e28c801a818f0c8c70240698cce01a2062caaf045d030e1a78588817b04e408b40b78b92083a054c06d1079027631f887c81074f8c71d407189461a42034c3511a09019e2d7831a80cb0bfc887405d834a0a440d7405b9a72608202bc5ef0aad006633980a30d1900560d382e3035500267a0907908a241c2001c0090152015c00180151a26019c00480c50282386a00ac0090186015c0018f65002a3c04a2191332dc2066470d80d1224e149ca7f400980ae44bc0018f65002a3c04078801900ba3a0402d93232266002424581991c364724473400980063d9400a8f0101e204b408a8057225e000c7b2805b224e0f2c00a8f01025a00dc0248733250203840018f65009200547808037025a015c897805b224e0f2c3999281003244cc991800900c6092489c405b803213e402b912f00063d9400a8f0100ca016c88f805d1d02006427c80031eca005478080f100d201c480896130e5a36ac05b4071803213e402d911f07a6538202dc05d1d02006427c8057225e000c7b280151e020f042288c9d226e016c034c3ff00ae44bc00a8f012dc210e41eb95052266105ca2f80e923d20a440d24065a26e344c27e901101d2019202ec057225e006402e913709f6449c06f84fd2022000c6898f65002a3c04078812d006e0124473873b0e7e1cbc034928100e25b8408a407187ae01c2034c057225e000c7b280151e0203c409684930229017600c805700ba447c03481c1264501c611b80e1029a013a034c057225e000c7b2845101be13e402b80151e02000c7b28065826e510a02ec01909f2015c0e092e12645006602b912f00ba447c1e080151e0200640018f6501e2332a02ec057002a0064089805b80063d9400a94431e01006602b912f00063d9400a8f0101e204b4024844508a2447c02d81150e660174aaa801880bb000c7b280151e0203c4096805b022a1cdc3f58057225e01a424e405b80ae44bc0018f6508a2447c222801526ee5b8202bc0031eca005478080f1025a362c000802d09f2015c808805b00ba483c0f5874d0e9e1ce4397882f2a6a21ec2118653055e0c4c80a877f059e091489c405d805a015c808805b09f2000c7b280151e0204b401b80492b3e0374098912680af07c4016c0031eca017489b80831f7e015c0169127002a3c04078812d00e2404408a9443288e1cb439984550e421ce488f83d500ca43ac55a8301222a42540df824f15ae3a02041c0151e02000c7b2802d224e015c02e913700e240440d98e81019639cc88f83d5036a4454078812d022a511c39982fd00ca43aa038c0f101aa13fc907405d80ae005478080031eca017403480712022020c89c8017047e07ca041c0712022015c00a8f011d02020c7df81cf013902de8458e1a813b404402b80151e02000c7b28af1013a314c70d4083931e512a038c07100ae000c7b280151e0203c409681c11d0206dc7df9455283101c6016912701aa01c4808405d80ba01c402b802d224e000c7b280151e0203c409680490e220efc995911e80e300b489380cb00cf0704740405d805a449c80880d500ae000c7b280151e0203c402480dd2ed9015e016912700063d9400a8f01025a012402b808707760f641ea9119223e44e421a843b2266019c417953508b2017403881831f7e066470d82db048a08fc83189d7212901c601690112272447c88c912700063d9400a8f01025a00dc0248d8b000201c484a89d720c609140c08ff280e304b401b8049047e31447f9872f03024ed443d4067a272449c0018f65002a3c0409680370e761cfc397805d1eea259422b909520c643ac0fd887b0592300a004c1990011017606a80d102ea404202bc02d224e000c7b280151e0203c4096805d29de1114090873f00ca015ca02406580063d9400a8f01025a00dc024806f00c644e406b83cd0d25015e0018f65002a3c040968037009243ac986805700c6035c12380dd2501017689980651f7e00b4893901101aa063470d805d00ce322c0e7911480d70efc2914067805a449c0018f65002a3c04078812d006e01240a8960301b6048c2229139223e048439f92810a4608dc1248e811bc642da02ec02d224e000c7b280151e0204b489b84ff00ba3b6c3a68e810e72072c4179535222a111417e806680cb00540a981a520220054780802d224e03540018f6501e2))))) (q (q (q (ReplayFast.packedGroup 6 0x11140568c2f087e0c1e9a38b9e822b11140568b9f124610fa009c0010cca138c34c80ad00260454158834d2dce1b2c42d91bd2fc627b44bf8427173d04560008013022a58f40568b9f049f0f84bc7936b0bc22c742f18b1e822b111421f40f993da00d45a8401d81e65e7408a4013888a10fc70484230916199427189230026194c9ad86a9244252dc923801d270a27b41af83f507ee165c2424013815a004c0bc8a0f119630ba009c0ad1396232c5a04001888a02b40ab8ba100021ac41838319061a17bc0bc824f0c42004c07c8a0d184a1e5c59f40f9888a055c5d080010d620c1c18c830d0bde05e412786eb0c42004c2f1869909ca537403b87f1169203e461c4013815a055c45189ad14f22a14a14801314710c36222830d088a02b40ab862106360c4c613431b82ae53744df87f3142e229c61d4319815a055c615809118790c1e358800102ae2e8413f8307088a055c545830d861a10fa183c157174209fc222862105fa0c1c18c83132c7a2d3a18cc1572c7a2d2a189c0ad02ae26fc573430d815a055c5438a79137e2a2a183c653088a055c0568c090d3a0ac47048a1b188209742a086690eb20c1c622430582ae2d3c4e68a391696588c552424f82ae21e2000c6b102ae0c1450d80ad049e11141a28ba118121a845a78001061a30f4327967b15e90c360ab8a1b015a30ac3108ba10d422d3c12e83070fe6163c8d5430782ae286c3ba97791a110c160ab84450c422e8412789bf015a28341f886a1167d093e0ab84450c420d1403d8ba1015a309c62284e50cca055c62280ad184e52dc1a493d7090d0886336816b8ca2184a026c04d00921182056c0ad02d60884baa8b5f18c238d458a422182d64b6cbaa8bb482d7135c63080ad0cca05ac271844525b610fc1828989049e0d34365885d0faa0884491934717a5088696d822101590c1622280ad087e318496d816b049e0c14110c9e504422e9a182c9231c12296a127cb1312462c7a0b5c4d72eaa055c45f816b015a27ac1108bca82d7055c6308b18815b1ac40ab8bcf2eaa135c127815717562ee424588bf082a2284056917f21a2478c0b542fd8ce20a42056c0ad13e50bb68c386d522890b6625e841e85a31b7c337952a857b45248a884fd203904ee0a386b881630224b7740938b46550a01ac29f0b8a177c15e834d04ba4b2c12c86c907e250d4a56836706c620a404980cd02765ba401a80b1122e50c215ec2d10bbe2b0cb18834f10be216c405924d2dd20b6415e81570bbe100c5a48ba118c23094703965d181e054c1cb42bd82ae10fc5858b8516ba5af433982bd0b0e2dfa16cd63110be202cb118157053e177c542974f14910b462ef82d105b22b0cb119605151e0d0c51d42d9958658c4431870710b646f442f880b0eea0b441a2833f13160a2c5a942d1958658c4119c85b0e0624720c7c6b10592055c168869d04ba0bb49b191e9031e068c0d082fd0b8a0a7c03182df11324a2c16c823316d6100c7498fd31c5a3c44abe809501e61c8c3a3815b07c22bec180c5dd2b961e32119c29f0caa0fc4119843f05ff0c3c00c42fd85922f841a697e3252e218c92d85be85f715049ae42ed85da018c14f8bd285db0b4414b8ac305bf0c4439e42d18d620b4414f800300c62c6c0ab928b26c6063c0d181a105b2055c9f68e2d1e223f4c9f3808f01e64b0216cd0a324550b461648b59161a2d449b184d7165a2d0c27091ab249e226443097f685371b7c164829a859f1f34585429b853e0a6603191a126aa1d9211bc23728790a462eb82912b164b4a149c6eb00f619542f442918aea55bc915427f82ae01ec375932d042a028ca3783d90add094e1a88d21237e200a127c4f302d2135c1ac9290849b1a648d693b30ead092eb1e8b3084670d34a5241578dda055c33784d92f06168427686d682af5d9c119895102ae050437692a7035e10fa11ecc730f264ee203bc4250caa1a6c8d593092f2e1fc4330820d00ee25244da415789b2055c402823312a25d9c11e809117ad08f6376895104665d9c11e89bf0dd207c412583f1053e28d4bcc8b36849726fc4f689c90c9e1fb41a684dd129508f6376895104665d9c37488bf0caa08f451e8a73135e2a3445988b104ba139440d423d847a109433294dd0fe61fc43fb92d1252e092c4568949139d092e16897e316a1055e3768157048f2abc0d7415792a25d9c11986a702ae58f41f0824709ba144445f824b049a0d341f8825d17ce299cad593b8849b2cb4bc78b24849727f4bc789f4848f2544bb386a702ae091c11989512c7a5d9c37684d92336139459289f517ca4aec53042478dda13640f89032847b306c59c8797140d08de1118c8484671bb426682330dd22d1cbb38c310dda5d940f88a131506083495d92a7186a0a7c1da42338dd21bb4bb28233254e5d9c37684cd0dda06bc21f8b9f069a08f41f88c2f046e29fa11ec34d13564e0450142378f2e58945c0423392a24a9c11986ed099908ce51b8b431396588c55140e1adea0e7caf680e0845f17842ef8e1517f908b614f85df10be218c40587072dd25a6464c422b8bf204ec1838a42844f096436483f1286a20a41b383632d025ba2110c3f1087d08461a68856804b00ac012810700a1083e1338030841319cc2a841fb8bda489a0fcc40d099d07ce2f3860f1fb623d2027c04f0642) (ReplayFast.packedGroup 6 0x28b2048c4252e7a1fc43ea87f310261f1427086c50c9e487c1c580b72d1209b440d88b30bc622ba03bc34f158500d601a8013000201dc0488a5b0cde1b7c692827f105a29c2048c31304fe2a5a03bc013003e071432984250d36024403b4097a5da1f32048c6b102f2178c13f8ac316aa312497694010f2501de01a86b117c100d601a8077053e02441898ac305be58f45aa4077853e17bc36f8298806b00d42eb85ef02ae0a7c36f961d00c63e1c8d093550ea900d600f8013006a28c4127963d147d00d614f865b0bae17441f084250d360bf431687830f421f5c3f99295006a2bec180825d2c7a2aaa01ac6530622509c1b5820709fa484c2b1401f802617440ab83e1084a1a6c0008655003e1ac404b867302d605d4329803506322bd42eb827f05220abc6228c410a821774a00866b070e4ed43e1820727d209b201ac013003e1ac40b58001012e01dc1a1803502ae19cc0ba94650ca617441f0842502ca055c5e3416582ae09fc148830502ca30fa03bc0132cbe01da0bac157150a2a2c13f8a8707e258f4182416b812258f429f84250d36055c0ba8a39154a199c0b541758c9e14fc3cb825d190e28a204bc157182e2b745379623182605e413f8b350f2e303a00fc34500261ac400f966500ef055c03d8bcb006b055c1f885df11d623b455294c1069e08b200fc157179d004e0ab8013003e00d45238b0910da2e2455992ed252e218cb188174806b00d45b5801f2c524c5442d91bd16064bb45564035802600045af86df105a1af4000815716be1b7c20a8035149a0d1427a896c806b1b7c3cc87650006018c1a29356803f0d0c0008b5f002600d436d8077003e293a03bc673053a290201ac00102ae2d7c0098a47003f059c1cb4013ac7a194c164800116be109458182b1003e01dc00986b10caa19cc03d86eb014608540a08035152a2e3a009c2b10ca610940098b95006a1ac45cc403589c20a0a009c25d0f321714009829b006a081c138877123b65f8c5b5403596d648ac01a4077803e2c0c32982c902ae109434d8b8700ee2e1413f8b892ef2025a0bac6b11719025e3cc81572e3a150412e82b1262e09c418787730eca20e43318b8c80ef055c48789110caa007c581825d0562194c0008b5f0a9e172c10688cd012e4c5ca3a830f1712287403d401f96060b2400f85e30d620bf45c980351721007e2f18b6700270b2414d9625069a0242000c0010026007c34d8427031e05d412582d10dc21954337817911760d2403b822110de1f3454d407782ea05e42f180010026007c0c7824b0ca201dc5ae89fb059e271a03bc1750002004c0c782d111760d240bc85e3003e092c370842709be01dc4ee89c30cd20ac44a4823c85a3092c1648091003d092e164824b0d6209fc5c942cf85620bea125c6b10bc6007c34d93330fe20b2413f8c4902f22d54158852d17f505d60c782c90002004c00f86b104960b3c0ba8c4d00421ff20bac00100260b3c358818f13e6007c34d93330fe2109c72887f315fe0a7c0ba42cf8002004c0c786b104960b240a0801e844314fc110424b849611143bb82cf2c7a2c42167c9e3053e0b7c55c424b803e175c26f824b0916194c910838125a5092e00f83e126661fcc3168c04831f092c0c780010026007c167827f05a10c4e0488a9085a3290424584df26b62962167c0010026063c125801f0d62293c0108a968497092c36f80010026007c32a818f04960c6c1a28ff509160b3c010879905a21d54031831d0502202474d96111c65008624584df00410b3e1a291e90916109c26f82cf13be2adc5c8853f0c9e59ec189431b868a3fd4222809f16ce0d1436f91e90916137c167d33326b61fdc4f68ac3252e4bb4b6382ce84970d1403d80010026055c0c788a1003e122c21384df088a140c40087ff1016493494a882313c61ddc2ca96e8831f0004009801f16ba4ccc3fb92972c7a063c18d92ed0f9a092a18dc6b11401063e0098a51031e1b7c56c4313ad8e2c320bac77510164c3c2cb974e803f05d400f80ad0dd61b7c61a8a13170630c42018b9f268e4dd43eb8595061b202cb7441758d62007c056818f02ea2a0a0c7c345000505d60568c311706284c0ab82c9041a05d461a8403053e018c945928d20ed05d60568a13059230c40bc8b470f2e23e200fc0ad0a9e007c191817505920c343588a1304fe063a0bac01f064605d4186c0ad0dd61b7c61a8a1315de093ebbc870882eb175c056869f2e2a2a0c337855d267e0ccc0ba422f811e2b4200fd63d015a2d1c3e68b0680270004009822f049e02b45cf8445087e248c211869904fe0bf41838a7f003e194c42e940115d50c1e13f82fd17b1093e222827f05fa10fc00f841b266508be0098001088a10fc1a2865b0bae02b403d824f173e08bc638424f888a10fc33284e30846248c18392952642493c1a688612f6e093a183c34500f602b4183965f16850c1e1a2807b015a283c1298aea822b1e8c3654013ac7a004c00084e3022a0c1cbc597b5250e2c742f18aa6860f1114056885d10b61f54926830d068a01ec21f80f926660c1a186c85b249a138c22280ad061a28da08ac013000219942718445069a1b2c42d924d022a0c362139295087d045633284e3069a1b2c42e87d5088a02b408a85d50dd65c5421f830714f5045608a866509c60d34365885d0faa)) (q (ReplayFast.packedGroup 6 0x140481e90d280e74a04385874b11e605745f985011be63e7c7d5826f015d01860008b5b161e2cbc4918b5680a73b2c77c85011ded001e9d680010d0619f435185b7000e0564379816903e206a2011d10f1eae442c88680231ced00f623183bb095657040b481992c36065436e8c431c8e00f403080531be237a46eb8de11c060254065899a80c33edc7ae8ef720b6423c73d809501e2026a029c0751c8e014c7d28f43212640ec8488e691dc243c4122874700c1014e039805280eb01d47af812d1df101d60998eb880e708fc11c906080a70344380822913b207d4732403da21a444c8878e0f20b242345df813480471144011402589f604cc2278fb71dce384a003c0730de21b94343802500a600f40b88bc916ee0c8c600807d015209aca42833903aa070c2f38006802f3e4c07640078bde12ac95891ff033e5084aff8c03011631fc72c8f3300ea005c0568f5900f639140038bec80f731fc1518f3f1e7a3cac03d8ea8815b390c791878b1e4d005e63f80490122005c7c682a31f21005e0248fb505463e8475d804908720a8c00b8f9a8123012476f80f502c21d243a5870f11de092476c9047209610e400e40759dbe3ccc72c8c7f00ea01dc04b80490121025e7638f971fa23f2ca058fd6812303d40b087490e8e1f94387874f201e07ac830824121b2434c2458eb080ef024479a407598fe01d403b80919e523de475a8f731f0201ee079940e80ef01dc7488e551dda3a6203bd75b1f79001e0248047000e38f4727940f1c9501d672f8f972eb63cd202ac24929f1014e60093550bfe1e3c0378145015a09ac25c8052807b00940b8807316ee00941358339038609ac03a86a300a9009660080730d4619f43418077007a33f403d8bc9004a087c20c81c304a249e203dc6a3180201bc10f403d80fa00f401391ff012200f42f3807718021bc437286a30d0e01ec9aa860500de025c0a285b5015b130426384c906765ccc97d407b8bce01cc958948d051a088c12894cf00f5025e600807d098a12c2048cc010de21b94351867d0d0e0244302806f04f209f408888f1263a531c19d84c10972473a048c03d004e01dc2f3807d00e62f2495891ff044601ec32282030396075c269407b8de21b94351867d0d061a1c3688641040a0944ac0936d029a0cec25f81a4807b01dc2f38c010d460b1c368842f007a00c42da860501824a7c147807929bd01de03d826300ed01ee0398b7726aa0514600806f0d4619f434181070b7216a413c827b03b101de35182c70da210bc10740738de23004035c07d082d015607e81a4808b000497f8c22807b0df421881b2806b13dc64d402380d6524c7ef401f800203aa009c6cb10b61c0c9f9881d13b500367778fb680031ac4009800d0002279a009c013001a02b44f440138ce6004c0068157006a2e84011807310da276c4e6834d19aa007a011c1570ce6195401e8023142d00f60ab8ba1135a10940ab8ba10ca6195434c89bd0cce58c442e94010c5202dc50a4035802600d45ae86730caa008c006963d13fa003401e834d138d00d60098035001a01141a68054808b00340228055a64226dc1f689a6808b00341a7963d136900d60098673001a00d4022834f069a26d2022d32113a900d61a0829c803f055c990894b142d004e4f9800d801a004c3588baa80270004006801f002600d40568b9f069a171c1a6825d015a2e7c1928627130e2d7201ad63d165a0a4c592402380f61bac2bb401f801a004c2ef80ad173e2d741f08403061a1242009c00d02ae2e82006c00d000258f400986eb015a1754b8a88bf04fe038403d81a10046178c00f8a45146e29f45368a7b0ba20e2c12e882d01462a0c1a696f700aa3f3478683e315a1007e32a801f006a1e5c2f48b5e806b02b43588c31042230b200fc655015a1a7c5838b3316820e2c339820d046e41ba009c00d002602b45e04013801a58f4009801f015a177c3588bc4803f02b42d58b172dd220acbb98abe802702b40ab8b7d167e309c1f886b118550036009801f006a174403b8091001a0114339886d17c20a7c04b8afb00e62c7412e92ed049e1e5467d8c48812f100c2e883e10d36177418085f904b60974415924d2cba054c5918341278901162e883e10d36000460f834500f6308414f830104b60974be58b3c801b024401a8659003e004c1f0842500021b7c3378acd2e2a16842eb933509ba12b498487f30fee2b0c4059297001a306460d85dd0af9003636f81572e2a168499a866f0db22b3420a809709ba1b7c32e86bd05920004a018637001a06240224091806a59942f180130ba2007c01a8077000202440b28b3d15ca308412e92ed0f2a093c67d8c1c82cb004c00f80350122178c2e880770cb202dc5eb8be1071617441f0840307f21f048ed8b2301f34bb456540b78bae5cb2048c6710cb20f8421286df2e2a4e442eb84dd095a4c243fb8ac3252e025a03bc00100ee02dc212973d249e21843f987c509c24c84048886d1d2902462f18671012102de212973d249e2184270921f24ce2b0a048c3e101220d3c570409186921b140ab83ef1e720fe41a6838b01f101de212973d249e218427086590bae18d4b8a92870dd638545ec4035803e004c212803509c25cf4927886100ee07141f68ac3250e18d41834077803e00d40099321012201dc13f86352c7a) (q (ReplayFast.packedGroup 6 0x15940e785850116092412280bb1cc5008e76f8e4d00f6435a005cf331dbe396463f9413108622a412480470e1e4a0402a87250e7e1594a0c80bb077202b4005803702423b142288ec2802f1a0c33e8001000a1a8c278816900221bbc6714015800e0b7c33e97ac800f00140008687005e13a40038535004e4cbc008c16900290026351810f0021001e27482be800b001c00285b9000205a40cd8195001208748fb81fd04ce0142004c6830cfa0004351816904121bbc0038199032a0c7420c819b000a16e42d885a9063e0b24255868709e612dc0e181c102b20b5c449800916ee09dcb2a813106da005c01e807529ae00941818e691f4a3b840468b64802f005cac58022808b2c541488033a7122af200bc06523aa2d72004c00109e605640e081c3063a106400285b10c1257ac9a74007800a16e42d885a902d20e6a002c005000e5a749d680010cfa001400396270d460afc01380110992103418f831d290e5c242d783df0d06190437784ab0d0e005c01983ff0a621054074841707a617bcbe595eb00120b8c1728191008a22545ce4045808a013c44a8b5f166a305c502882118210116022804f809e122c4c989ed26ea2752027d1291ec23eec70b84951dcd011644a85ad166900262d780e9082e57ac1dd83d307fe0f7c004956303590026be581e505920c3c170819727aa0164b178f19008a298c03981e1009e214442a87c50e0e2d8c1b583fb04de02ac7d18f4120f20024bf44073818e087a022cc5b21ae092463e80451c623df478980cf035501161248eb309162d7c02281e10d6621443e283fb07f2033c1c5941480b3079402c807303c21abc4248abb23b62c4c19a8baa80e7041c8d7823e80b307941b2879f0f3a46f438191ad009e0cac0d98b2325da088a027c64b19f100ce00b8bc903e20b7a00bc0010cfa001400396270d460afc0138011081a1a0c18f831d290e1904015868700de005c0e78130802f14c418c4007800219f4003800f8986107a003c4e909e60b7c0e081c30d46003c9504005800219f416c8017000a13cc0e181c125420562002c0010cfa0b6429480070cfa000416c8017000a586a00bc6a3275a0564007c5ff0e81001e351846508290016341867d0002066c351819508521bbc25f8687063a0c7c16484ab083207bc0cc83bb00ea0014003800f004a005c8968ef92242092406b804e804b3ab479280331bd1005e2278155280a3b02007d0af1f4e05547a44007801e13ec00390ae801f44840128f5c800f01d406b84fb225a3d7c77c8249009d00167b18e19226a3bf4859912501a209240d5400180fa00040b4864524c10006341867d00fa1a8c00386d1065a205c3778d4502d201b40ac80890336076400085ff0c0a1b72000c6a300fa351400381690da20cb403681590662022425c84650d0e1a0c60082c31c56224c1cf8f33034606846ef867d102e1bbc0cd8c7f0bde5a94162832309563764002802901160ec40008df91e8a003c00b80591fe614241228239210d005e7a28c7f1fc61c0439c874502ba005c79040599bb23ccc6ef8c7f00e5003e7a28dd91e66377c63f805900e6003a02ccc7f1fd63cac0488f8c801f3fcc0f585090ea240e408f904e800b37641cf8c7f095600c406e83b70aca003c5d08059000a07ac3a6874502ba3e7c7d08f9d1d76402c6f740059bb23ccc6ef8c7f1fd63f94002805480b337647998ddf18fe016403b809b01523fc202ccddf03d61d343a987450ef605740b18241054a567c1af804908d5003e6ec8f331bbe31fc05780b700ee032c070804900b23dac7b48eaf001e37aa03bcdd918fe001415180771ff6025c8138dfd1daa090416d40058092001403b8f2d1bca48e43bc4001800207220acc00102b10bd600082f484eb000413a405d8002017202dc00100b50cbe000980686570004ba0431b80025f1a063c001018d0c660008ad2861b00042ed43078002536a182c00125fd0c060008a2e85fb000469c42fb80021a5216fc0010de50b4600089a2859f000462742c78002267a158c00111a50abe0008aa8853b0004576429b80022b8a14cc00112b10a4e0008b20852300045db428d80022972141c001185109fe000897884f700044bb427980022cea138c00111f509b600088f6849f00045a2424b8002303211fc001180d08f60008af28477000454442378002311a114c0011591088e0008b00843f00045a6421580022e2a108c0011799083e0008bda840700045ad41f580022f7a0e5c00117c507160008b9a8367000451141a9800222220cfc0011109063e0008bc2831300041a3417980022a620bac00114e905ae00089b082cb000426d416180022da20abc00113c105360008a10828b00045044135800227c2096c0011431044e00089d0822300045ea410780022ffa078c00117d103b600089fe81d700045d440e19bb2032c024807706be154c197891681973ccc63f82a300ee025c0ae87490e1e0904869850121b102de05b80cb0092015482590490a023f92065cf3f1e7a140479540b79fd641d4280907a815f37647998ddf18fe026c08980a91e763e74700906d011e0242054c24106be37dc79880490ef9026e70e8f6720ca404c85c8fc122760904ad0407d80020d1c003407b81a63c641248ff280db01b41348505067a0fa41f582c5006101ce039823b0a12) (ReplayFast.packedGroup 6 0x1a94b3286450c6609a4067943d03e200bc557829121020224061c2cf036608340bc404180820344036965f2cca059c930835304d2033c156863304ca034c0658a5501862afa065cac3019629ea069c0d315862964065d7b50622032a069c0d32f4e5ed2069c9b9144a487442787810c9221ac1878aad18ea287455e404181a259940b3926106a609a406782ad04ca034c02084e109ca035c0618ac1155e2af2061c34f0622030c90e8297109e49e43c493d081af2b0c33c8ba28083059c1a9826900da599493080cf177a0d4c06980d100da099402080d724f20894bf9930b2439035e14b80c2808326e45588041173d034eb32806d14aa0344b3284e514a613845578a5681a359940b3926106a609a4067806d0c76179c06884dd24c62f1418980d10bce059c930863b09ba498c0368bc506a609a4b3282ad2cbe033c34b80e101a627cc06c884f0f0218cc06b886b17ad03862138acb13e6297c1108bd681b359940b3926106a609a406781e10d5d0346036966502ce49841a98269019e18ec06840d7861e2872069ca7714162b944a28c1c81a30d4c0688b9f11760b4a068c16d178a4b640a0406dacbe59940b3926106a609a40678645055a05cc6a28d3300da086c1098d510ae213740d185bd014e00c40688a6910a2213c42492d1235a034c5af80d714ee2fac50580411839035e5ce97b51372289c4568ac281a746b424780d30cca0934bda84231575034e3ee87810faa123c34b80d70846034c57a8a8b1ca230f206bcad9140229ac5fd831110d5034e911838106fe0e848f0866d159503462b88d450522072c044c445011208a2067c63b0c660d4c2f382651f5e225c2e99253042618f41ba829481130d3c0b39261055a59941a98265019e0344065880309ba022417d40d1862208ec37881f1005e453a067c34f02ce498415683532cca0994271880301960c4414640cb869e217443187890e0e0c241b18225052e49e205dc40302c102de30583d72f8500b609281dc802707c400980e9300a1a1c00983db01d2053c815805f300602da009c6870026028c01640138196004c34380bb029e51bc067802d0336453c79c918a819f4f5c1904013829e02ec343861101ce033c342825723f201e405c867f019607940688b5f16062d7409d852f01a6004c48281c480272d741a891431ede4e8c22a80130429034e55c94ed15650346343861101ce05fc1ec802d032e066c4d940cfa7ae4d52065c6870cfe430405dc687005a028c8f18687005a028c0cb81bf029e066c12f868708fe0f6c1ec89b32b6102de93c81bf2e7d00be097802e815f1354b3640ad8b725caa054c6f12206018c1b08ccf206502760b8806c813750ec9f7405180a20b9a04bd5530a36059204ac4e903f259ca048d28313e5022e32b803680fb1fdc42a858c80f707a4204850680ef4eb44f4407585da462a039c32f140101ae1ca92d280cb170c1604059a5a64ddc9cb40558c2e4eea029c65701724cb4449931107b21a2c562939305ad014692687030b19013e19b85b7034d011e33786e724a900f64058775053e16742ca83e72c765ba420592428077192c5ae40378d1e000434440278d4659cc0b486310c7210c40ee813b255604a2012c65f1fde02740a3969a80471bc40b2401b80363df46d28f848037006c8c8845522e9006e6d293ae800b028c0029194802f3ddc6f68f70802b17bc16f8002801b2c4c58f8b15162e26fc581400ba5e2052a002c4f90ce6001408e800b03ca5ffc34886890cb2120c1e9806a8017001408e8673088a1a443448659090618ac8d89033038206dc41a8133009246748b48ea11fba018c1e7803b019203d41249340800b002c0028f89024a049c819800d2206046c46a8f89088a07540e3883b000d00360029033232a04f40058f89024a1114918958126aa420484e8063233a00e402580d31e5e1aec0ea97fa801719cc06c40059f12049c09281bd036206e40028445232a466c7ee8ea1231613ecb0b8725031a1f9478d81391dd50016339844501d2001408d86890c62195c23e94d5000f46547ee8f1b01e645a4b7883c72889001632c851528e61a32000c00500021a8c33e8007001612ec25b81d301fa0694006801b0bfa0562006c00b09e600143518007001612dc07e86870cfa000425d81d3034a50843688159002a005c2f785e70c1e1a8c0e98f0705ae3b7472c82c9095615b414781d51bf239242788565272e4ddc799800d004a008c77f4025a9f20154ac640239f7a5394807400d9c923c1c76e8e5900a6003405b968b16ca1ccc04a88ef1cfd005e2ff86050dc500562d485b10dc62dda004c1dd0012076a008c33f04d5002e341867d00021a8c0b4821d0c821bbc002800b2842076a005c0010d0619f43518169043a1904377851b000a07740ed800b034a0b94004400b800a1a0c33e80010d4605a410e86410dde076c0ee851b05c200261438289018208140044007800e0014000867d0d061a1c00a86e50022002c0b482bf004e133c0d395632cc62f22005c6870d0619f40008005000e0054372800b00231a8c17180ff05d210a419d400b8d0e19f40008005000e005437285ef05921a8c00b81d503ae31fc278816900220cec2fe81d305c210c421784c31126037c1ce8e591e66002c5d088b51e3207ac3a687510e421ee4011929f1ba6)))) (q (q (ReplayFast.packedGroup 6 0x3f4c30187fa829f01941ac8073069203340b4820906b2019406780732b360a5c8028305039503b609481da819b0a7c0d9812d01da0534990815680cb053c14f814f04ba171427c807306b20d240aa82d1058e088c9768709113a1e548ed87c50eea202c3ce827306c6033418b8243038a567c200823f0bf216540324155829e13e41a481538bbe0974113414f80e604d20a5c145137e055a0a0c5df285e0d9c1b1822b083902960f8816909d218640ed407386920d640a080730bbe052a039c349053e196450089b900e60244b3a8003141619cc052868882830d641a48659029e050450080732f46000c42a870713720d8cb3a830f0032282a0a0c359029e0d24461825d0f3e054c031800304fa0a0440e85491092186c15d82b723b617dc194820706ce0d8c0a09041034242743948ea082a70d242a482b7024e2b620a7c5df0692052e0af89b9046653320a3c64b2f464de4a044143afe61e1c38193bc82832154383884923b60c941b182ad26e101a611280d0803b0894034401b8bde0072003c007003502de05b801a815302a400d400d8bde0032029c053003501ce2f7807280c317bc030413d83e6006a09cc5ef02b102662f780988247048c00d412f825e006a099c5ef04e904262f7810881bf037c00d41318bde0aaa080c5ef0201049e2f7832e824319d400d411f955e006a087c5ef2eb9041e661801a820717bc5fa40ff88c6006a07ec5ef22d903ceb9d801a81d3224c00d406780ce006a073d5bb003501e603c801a81c318f400d40dd8402006a06cd5d30035035e996801a81a722ec00d40d191e2006a05cc0b90035033e2f782de81970aa400d40c38dca006a060c6f1003502d6303801a816317fc00d40ab8bce006a053c5d30035028e2f791a08143182400d406d854e006a028c6110035011e2708050808708b4a66401da626099417b85ed003a468416596c502e6010c0b381292d99010e13282f7003a011c00d80a11f0e073485f80a6803b0d5c17b806d03820072010c6cf1c6100766a280a32b2a006c00e891d109249ac0218021053e1e644f4936113cd010e5dd8b63175e38fc17b402180362474424926b10a2202c18380a30142010cba780210b2a27a441189e68087006c48e884924d6028caca8b5f16c212bc0a993d9016a3b240218aac8043006c48e885110161dd43e284032e9e17ec2cb85951a120fe4103855307020cfc2b08ac314b22ec40218bbc803b006caca8415060e028c1918135031e05841088291053e17b4201831b0042109c4a7816710b2079c05893f91f5602ac7ff88d11272007477240b5ab2a10540b380b102ca4342058d595003602847c393d9014f4fe49ab969a814717b433b40a182ce571a005c17d00150226373981c802305c4008406d86aa07ea02dc3e901b9015637384ed0415013e373805a8037006c5d3404183e20312017c1850d2e093441c884900a9009e0b48208803700bc5e0801b0082009c0fa85a517c1010656381f5004e2414b628bb4805f4eb40138be103ea4e245634027804e4eb40204027963e0104013815303ea192c9fc926d2d0600bc15684dd0d5a162c427861d2d8a296c6d08bb50cda2b1a020c02702a607d400d84f90c960b7c3568003109e21240278b1f003601043e492610c6618ec00d84f905be15da020d1ad03ea192c34b93d9008230d457f8a9703021094a0085be809f07d432586ad109246b4bf5804f16b25ed4553404f83ea006c32584f90d5a214c3828571009e308445091cc809f07d432586ad109246b4020d7b5158d009e013801b09f24eb416f8003163e006c27c93ad05be5bbc0b98353058635440bd8fc5013a02c405a8571003613e40cd81a31f321054053835d17ee00c47d992f32c05009e0138bc0805f07d400d864b0d5a214c38296c51816050c2d591cc804f07d4bd0801b0c96009c356884924d64f7426e84e105ee2e62013c1f50036192c356884924d612bc9ee8b3909c25b145ac401b97964a0c0f8801b0d46135427481692e1659cc0138631084218e41a4802f1282040c2208538805f07d432593e3109246b45da81f50cca49d4a0f8ac7056e5faa00dc1f500362b1c017894116b224140d78c20805f07d432596eb163d006e563816703ea2f040f8835324c25994156802f12822a5c00d83110866440a017c34f0cce348a011c0e3034d006e930863b0c6607c435281af0dde07740ec85112842013a003c06d02ce498431d86a52cca1914319965f06a609a4067943d1176001c3788023005e163c27b801b0d0e04ec0ee819320fa452c78b90ff1f0a0b34ac4401b82ce0d4c1348173005e22ec00386f100da13dc0f180c10062508402082910d4a099493080230c7618cc00d927913f208c40e7868f0832013a00dc5e70d4a1e3c34783790dde006a017c0070de20d4c45d816724c2191431d863304d2597c2f3826502e61a94051802f0112030401883af06f227e42da86b724f10226b2f80a302ce4984352826506a609a40368007004618cc31d85e725420a5415482a70c0a0eb4050868f03da013a017c5e70d8201e44fc8294800f01b4017816506a622ec020816724c218ec35296650c66597c13480cf0196030c0448291014600648e385b7000d032eb32816724c20d4c13480cf0c761a943228633287a4202017c353117601040b392610c76) (ReplayFast.packedGroup 6 0xf402b847c807b00f437784e51f9d01ee0f896650bbe00fc01e8c71007500f673e89e6802b17043578849235a003400a80cf007a0cfc03089b92c6227ca01ec03d00f60034591407b8b821abc42491ad2c622a7203bcce1137100f6006803d179e1fd44f5403d801a17042d286af13e6212412e96b4801b008c00d800d007a01dc9418a5716321934b628baf2ee22b0203bd283177500f601d801b080613e40068023031201f2006c01b00460034aca803d02ca566c03b840300fa45143e68f87069619bc3f1959b02ca100c03e85c10d5e214440587c510960d741af80c32e9e0b8c2ca8137157501de2e0800d2b2a00f4357884924d6008c5d0866f2d8a5b0c60484dd252a2eea01ec00d0036008c2e085ed2d8a1abc42491db007a01ec03b8b1725da2afa03dc09f0bda003400d866f2f0a13742e086af1092476c32c808300f62c4c9768aba80f70a7c2e086af10a61c1403d88550e0e2124935884f0faa214440587750c961094b8891b30b3a16541f28d0904e6574492195850e361a3c3d6830f2ede0dac280843c810727144f289e70c965dc44dc403d8b825654357884924d621445d0978509ba2eec8d9803d13d501f60b2959b2245008e9d68083014a033c00a80a300fa008c07a8062804705a407e800d014a008c17181930202357438f869082035c2c0b480bf0cbe0762011c13103de008a07ec63b0c8a107c26840f5853e55a203ec0a3014a033c03e40a3814a033c0418015059205a4255819b03460684051959b1fa640a4717822f1e21028e01d80a5002a020c19f80a311ba4e246e740d997e23f6203ec0a500f9020e0528083003e4eb40674083814a05a4255801b019e00540308353013a066c0d181a10076020cacd956910a238bc8148f111fa61f144058da328d102ee00693d680eb072c02ad3ad00aa02ec14196c504960c6c01d8403053a01d412740bb80aa5b1405d829109be084203ac34b00e902ee114803b0f9a01541a580bb00e90156b62809f00a9030e0b290fa807700ec0b0407dab36462a01dc07d00762daa03ecaad00fa030c06980d901ea13d45af40f586922d74b3a9313160501f600d8b030b824a0c5b196c5275a2d7c5b084df0d5e01f4424929724d6208c2ce928f155900ee01d800701ea0d3c55640f596ba0584325929b155900be32586650846138c017403b9606058407a89b900765baa07acb03155a0d440b082b725262d72076d59b0176451a073c659042e039a06dc0bf03b50336be08b22817702ec10840c5820e04aa004c6590d461bbc17080088183595c1bb84d0814b13a40f880a4815f55eca4d40a5ae720c9c131802b09aa031435181692ce607740ed86310c8a18e41448205015e029408d86430a6a030429b40a585d60292057c169015d031635184d52ce618c431c80c5019a04ec29a40cd843600ac09480c1821e0302062c13b0a6d028e2018ac0813303ac245829080eb0594acd8074812b003400f407382d20592025c04b00923d1a030c29f00c6028c9aa801f02ce036c9304043803e003494181f1019a01cc0218061018e451c00f800d0086031c080914e80e7007c00680190c9601cc5919727109246b43b496ed2c622a82039c433229e01961a6834b15950186066801f001a07c41ff809909124a0c27c8043018e40740e580d5018e177c030819f035205144dc814d0cca13942b582b702ee33bc1df87df0f3a20a415982a102810186063829f02a5010e27c80418406044c1368271055e177c17e822d298100fe27580c4803313e400c89c711c62cc4470962f00862a7a00ccbab0fea1762006c06100ca0d641a4865906a60034067804100e6196400180950c962a7c4e3803f00310256001929b1b8a0be40da407393a62cc4001864b05fe0c2a020c35306b20034030869700ca0d24164804113a62cc45558b3d169e192c9fe866d08460c2c2ac8851109e21240a3830f062a1dd43ee810d00e6165c2c88d0919ce1d5a039c1e9028e192c14f94c924760f3427f81ab24c901062ef80f50c2a192c5d089c7164a138c426400d86a60184032835906920104006813900e603b40b48095165603d62ef85c126fe4a6c3328aa081db0d64032835300c20104076400d80ca0d64030804106a6033400640ed962a36a4591400d801a2c8a066c1f109d2135410d81690aaa14e4015810f01fa03b2020c04106a6127c08489c5019a192c58940cdaba2177c039c127166101061ff84eb0081018603283590692196403985df06a6044c157829f299a217c431880b0e0e5ba41ff8061019a033c27580c5026607941b440cd86a601cc2ef811306920abca66885f10165ba4123821f08062c0a030c06506a60d64039811306920abca66827104da09e403084f904590186030821e81931394127407386a6080a032c359069201cc03280c9019a03d411b8403038903d607a85df2c0a08a207ac12d0806055a066c1cb0bbe03344dc94cd10be202c18385f8819b177c2e285f90d9220a2064c35900ca033c0398349019a12ac0b4959b02aa3f4c064942103a204647178f7b01ea40da064c35900ca033c0398349019a05a4acd81551fa612ac0a781bb1d263dec064879082ab17cc6e782592ad1053e032835900e6033c1a480cd02d2566c17a84ab029e13740ea81550be655a46e792450d9905568148e931ef6)) (q (ReplayFast.packedGroup 6 0xa431c800301ae19c401d83e90cf6198431d838101d2029c1648001003e07dc7f784cb09ba00d401581a3128d00d600a848b006a216c94397b515bd00d624591bd0e06496418682791a420512015c00d09ba005410386a3003e000c015834901be075c25a813d2e962182015c00d003e05a400180010d4612ac5d28297016216d412d802b005a04547818e21045e3f0a015c0150c96060c2e7922313cd00a600680e901ae1a8c04591e307b24bc4a7793930c8e107cacb802923fe0174b0d401f8076006c02593f31092476c028804325da014a001c00d000e00ec006802b000613c400f812109ba00f4002d3f3109200148d68fe700a60d2c0284005909246b425a80530082015c482805080070054001803502ca0012027c015009e03aa00fc00d003d013e025828d07da08a200fc007003d01360068007005900f60068007007a007a01fc04b052604d46908228807b0034025802b0242137414981350452045c1074035809e00aa016c2fd00c60132015c00d002a00f401a8b6f005603ec092802d01fe00fa016c6730102021ca398070805700340038015007a00d45b7800d00ca01840b4851b010a00b4040807f017e032c07280db0762197c0948079034a00ac08284cb046a02b2016c015006a00f4032806f00c2004c15e802d02d22dbc04b808500b6105c4188691007e30040b791cf2cc60b2432f812901de074406c8acf011e056c3a4874b0e621c9cabe8e8b1d3602f47204065802a00f401a8b6f001a02e401f806d00ca18045678015007a00d47518b6f005a0234abe8723010a1d1c0b2807309565d5c09480ef02b62fc47ea4065806a005401e8b6f001a00fc05a80ab005a0a0415e80b700e6473c32f8f1d00bd004e009806480df004c066400b8026002a033c0130125018e00980c680c3004c2c7405f802658ba02dc0132579015e0098bb880a7004c565405180262c8a027c01309ed013600982028097004c0e54043802627ca020c013175500fe0068035005a03cc418803e806b00b4006803502d201049e7804300120312021c00d2f8a12840334041801a02048f180672f8900feb0d8164807b00b40cd8002806b0594016c015005a00f401a841703de1aec0ff8002806b004c1e983db1062477c01a403d802600b400680153002014401e919b0d22163c037867326cd00f600a9801001a07bc028802d007a01b4251403d802600d2016c00d02d25c2ca3684cf0c6218e4083978d0d11008e2109259109e5134a4d4015842200340038b190046004c5d0864b15ea5a5c00a4023a7122b02009c00d0045002634380410086004c0a8800d005a00fc0288041025e478c12b91f9007a19fc0b2804b00b6095c05c832103a60b5425b80088097003405c86850cfe004c0d286bf096e1bbc8e740438346000a020c00d007e014412b803d01ae02e4342867f02a2004c01d89b301c62a4caf891f90dde462c8ce9169206642047c48c5b01aa169a01fc03d001a02e4342867f02a2004c1ed845b00be12a403184f901ba0c741288255233a45a481986ef0c8600fa016c00d02a2004c01e802d07b6116c02f84a900c613e406e831d04a209548ce91692066415c0a4803f80963b7c1e48eb72d7100b601e800d005a04bc039403d8cfe00340a883d90952014cb65402d807626cc0c5800280470d64069401b801a001a00cc4a50245003600d8019001a00f409380cf014a07c4016803f0082006c01e80cf03e200b401f80a50032049c03b800d0086217c42e885b10c61dd440587dd237a1c1c03084dd00ea108c332804d0516015c027802280af02ec02b407585320a6c145962304f202ec0ba4061801a00f400d8019024e033c05281f1005a00fc02188630e0e216c8de885f10161dd42af86810cf601d414c828b00c209e4352813a80eb00f4016801b019e07c42af867b0d0212240068019024e029401f804310c61c1c42d91bd10ba1f7442f880b0eea108c332845f0516018408e813b08ba1a940644061801a00f400d8019024e033c05281f1005a00fc02188630e0e217c405877510b646f4145807700c20d3c240802280c3218c383885f10161dd442d91bd05160ac4157816703ba0d2411640438bbe58c4030402d803600f406780a50032049c2ef8139001a0ffc28c80432dd220a48d69631005a018614e92f9053500b61ff85df2dd220a48d696310d9200b41a982ae805b07c4b9a82af02ce02ec01681df023659b2021c00d026901060a5814c807b01dc0068075007a0c8c0219631008208f2021c34d00ee0034021827b04fe08b40964043864601061238042807b003403b801b0032010405d8353245a00f415680610ca604b44dc80a52c62199c1a78d95029901d6006801b036601d410180bb00c101d6006832300e901de0068077064601d403b834d0646006c27c80cf001a02540764077801a0a4c00d84f9019e003405d835300c206cc4dc834f01d9015621284988037003400d805480af0a341149623026900f6030816a804709c4136822d0225006600680ea802b024450d400d8046003407b8019007a00540448061012100f60068019007a21248ed80152cca2c8c07c8090807b17043598baa803300f400a800d0bea006201ed665007a018403b89a8807b48b4322863b0c66059c1a9801503e25994352807b0a56146408181df03ba) (q (ReplayFast.packedGroup 5 0x14255802d05260c04146800b10ba216c4318789237a1c1c7ca832504c20004222801f002a08a415a86670135002e006801f24b608a41078311003a0342002c01f000a00ec9c493f31092476c1a68a25294226e2002c00d003e00ec9f98849235a28cc54e814300d215ea001c01f002a0034003800280030014006803b0002007c00a800b049603c4990834d000e09e2005c0010076063c00f8015009a1832002c01b0002007c00a8003173e4f8c42491ad000a002c599938915b5001600080668007169471b8046800300ec00d800300024fcc42491ad003e017c0058b9c800703ac000c00d0036003c00180a70002007c02c803b002612d442d870324b20012007c00d0006029c00f8349050a34cc04e84b901c1000e000801f003600ec001800524b221248d6800b176215cc55e400baa360052002c293052238241464003850a007a000d6bd002a007c00084e3060a00ccbe040018d46003c01d8659003e000433885b3055a010c00a9259005e212455e8cef1629000601186a3001e002c01d8659003e1a64a5980050c9e17241c58011040e00042d982ad006e12243ad84230089000601d838b002a000c000863b0cf6527417982ef20aa064c0ce81870cbe134442180210182005c8d1842b1fd22664ad08fc880470034001800f002a002c01d86590002007c05096d12f1a00dcb4d86710026001432785c9071605a4008820700720bcca4e82ef20aa197c0c9819d05ba13448b391611f923dc409f91a30856122c02485e480230ae42ad802d24320caa007c011001a002c1bb842f0c7200ec00180010b72003c16c84c9217e02bc03c80132f520012008c00d001610bc01d80030002004426e84b7080a02bc03c8005002212dc20284dd0076000c000801f0c9e0e2c011802d096a216c8de803e8023003400583770076000c0008011004a00ac03c80290026193c1c58023005a44f2015c42f000600040574029801a01e40098005800a0442012c00d085e18e43228421001600ec32c80030002007c1a48169099e02bc34782ef00f2122410380b3022200ac5e8400b801a000c0738001005218e4005810b007600f401282f1006200d40b7403d801a00a401d86710cc2035c1c0801f067e00f400980410086192c0c193a480870a4c114825302690106148864b0b9a4e3c2f08bb28027007c00a84e300260c1201ec01f002a122c04c8013962a2ecc009802b8c964972005c00d01d20864053806b08320034014863901ae00ec1f480e90056002c32f82eb09a600d626e800d000603a4014867123e619ec1648001003e00f4b5e8034807b3ee487386c31ebe3d4c7f0402b801a) (ReplayFast.packedGroup 2 0x34000811f0002003400280190006002409780ff0151001600084a7000700340918001801a001c0008005004e002c00f83b30006002e00280010ce61cd40168293003e00540c7822901d6015436385950a4a04d2002c00b000a063c002804e8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34144 : (runProg 6 (evenMask 217) (s34144,get4 s34144 0) p34144).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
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
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2483 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3485 := (m.bitC 16 4 (by decide))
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
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4381 := (m.poolC true [28, 41] [1] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4475 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4485 := (m.poolC true [37, 47] [1] 0 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5915 := (m.poolC false [29] [48, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [48, 60] 1 0 (by decide))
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
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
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
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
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
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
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
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h39 h46 h64 h78 h79 h86 h87 h91 h96 h102 h103 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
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
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34144 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3761,Z7439,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),(R (R Z5156 u86 86) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2042,(R Z5782 u106 106),Z2042,Z2042⟩,⟨Z2895,Z6798,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z170 68),(R Z4174 u86 86),(R (R Z7563 u46 46) u64 64),(R u68 Z170 68)⟩,⟨(R u87 Z1163 87),Z5395,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z2238,(R Z6026 u64 64),Z2238,Z2238⟩,⟨(R u124 Z3090 124),(R (R Z7000 u30 30) u64 64),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u65 Z424 65),Z4419,(R (R Z7728 u46 46) u116 116),(R u65 Z424 65)⟩,⟨Z1349,(R Z5508 u91 91),Z1349,Z1349⟩,⟨Z2472,(R Z6334 u46 46),Z2472,Z2472⟩,⟨Z3327,(R (R Z7136 u30 30) u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u78 Z681 78),Z4671,Z7834,(R u78 Z681 78)⟩,⟨Z1712,(R Z5683 u102 102),Z1712,Z1712⟩,⟨Z2679,(R Z6558 u30 30),Z2679,Z2679⟩,⟨Z3566,(R Z7285 u116 116),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R Z7464 u46 46),(R u65 Z26 65)⟩,⟨(R Z915 u86 86),(R Z5189 u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z2083,Z5813,Z2083,Z2083⟩,⟨(R u57 Z2922 57),Z6851,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z208 65),Z4285,Z7637,(R u65 Z208 65)⟩,⟨(R u32 Z1200 32),(R Z5422 u91 91),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u124 Z2276 124),(R Z6100 u64 64),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7033 u46 46) u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4512 u102 102),(R Z7754 u30 30),(R Z515 u15 15)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5540 u39 39) u103 103),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2492,(R Z6400 u64 64),Z2492,Z2492⟩,⟨Z3382,Z7173,Z3382,Z3382⟩⟩,⟨⟨(R u78 Z697 78),Z4730,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1765,(R (R (R Z5710 u39 39) u103 103) u106 106),Z1765,Z1765⟩,⟨(R u117 Z2737 117),Z6618,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3617,Z7315,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3854,(R Z7500 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z982 4),(R (R (R Z5352 u39 39) u102 102) u103 103),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2161 u46 46),Z5846,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2942 121),(R Z6900 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),(R (R Z4324 u91 91) u102 102),Z7657,(R u87 (R u79 Z321 79) 87)⟩,⟨(R u121 Z1271 121),(R (R (R Z5457 u39 39) u91 91) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2330,Z6182,Z2330,Z2330⟩,⟨Z3207,(R Z7058 u30 30),Z3207,Z3207⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4551 u39 39) u103 103),(R Z7778 u46 46),(R u68 Z574 68)⟩,⟨Z1533,Z5560,Z1533,Z1533⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6458,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3428,(R Z7211 u46 46),Z3428,Z3428⟩⟩,⟨⟨(R u79 Z740 79),(R (R Z5101 u86 86) u91 91),(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R u4 Z1827 4),(R (R Z5728 u39 39) u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2755 53),(R Z6674 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3671,Z7362,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3885,(R (R Z7529 u30 30) u116 116),(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),(R Z5373 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2215,Z5966,Z2215,Z2215⟩,⟨Z2999,(R Z6945 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R u68 Z371 68),(R Z4381 u106 106),(R (R Z7684 u46 46) u64 64),(R u68 Z371 68)⟩,⟨Z1325,(R Z5477 u91 91),Z1325,Z1325⟩,⟨Z2404,Z6270,Z2404,Z2404⟩,⟨Z3292,(R Z7097 u30 30),Z3292,Z3292⟩⟩,⟨⟨(R Z624 u14 14),Z4628,(R Z7808 u46 46),(R Z624 u14 14)⟩,⟨(R u32 Z1623 32),(R (R (R Z5655 u39 39) u102 102) u103 103),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R Z2610 u116 116),Z6510,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3491,(R (R Z7253 u30 30) u46 46),Z3491,Z3491⟩⟩,⟨⟨(R u79 Z756 79),(R (R Z5136 u86 86) u102 102),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨(R u53 Z1879 53),(R (R Z5749 u39 39) u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2817 53),(R Z6738 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3725,(R (R Z7397 u64 64) u116 116),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R Z7445 u30 30),(R u1 Z11 1)⟩,⟨Z865,(R Z5163 u86 86),Z865,Z865⟩,⟨Z2050,Z5789,Z2050,Z2050⟩,⟨Z2905,(R Z6825 u46 46),Z2905,Z2905⟩⟩,⟨⟨(R u68 Z174 68),(R Z4183 u86 86),(R Z7577 u64 64),(R u68 Z174 68)⟩,⟨(R u87 Z1172 87),Z5401,(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z2242,Z6046,Z2242,Z2242⟩,⟨(R u124 (R Z3099 u116 116) 124),Z7010,(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4475 u102 102) u106 106),(R Z7733 u30 30),(R u65 Z431 65)⟩,⟨Z1363,(R Z5525 u102 102),Z1363,Z1363⟩,⟨(R (R Z2480 u46 46) u64 64),Z6350,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3341,(R Z7144 u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u78 Z685 78),Z4686,(R (R Z7838 u46 46) u116 116),(R u78 Z685 78)⟩,⟨Z1726,(R Z5689 u102 102),Z1726,Z1726⟩,⟨(R u53 Z2721 53),(R (R Z6566 u30 30) u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3575,(R (R Z7289 u46 46) u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3826,(R Z7478 u64 64),(R u65 Z30 65)⟩,⟨(R Z938 u23 23),(R Z5320 u91 91),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u121 Z2121 121),Z5821,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2929 57),(R Z6859 u46 46),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z228,Z4291,(R Z7641 u116 116),Z228⟩,⟨(R u87 Z1218 87),(R Z5429 u91 91),(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨(R Z2290 u106 106),Z6122,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R Z3179 u46 46) u64 64),Z7039,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4520 u39 39) u103 103),(R (R Z7759 u30 30) u46 46),(R Z543 u91 91)⟩,⟨(R Z1471 u30 30),(R Z5544 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2496,(R Z6410 u30 30),Z2496,Z2496⟩,⟨Z3388,(R Z7186 u116 116),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z701 78),(R (R (R Z5077 u39 39) u86 86) u103 103),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R Z1790 u39 39),(R (R (R Z5715 u39 39) u103 103) u106 106),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u117 Z2741 117),Z6630,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3632,Z7335,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3873,Z7506,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z989 4),(R Z5357 u102 102),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2193,Z5856,Z2193,Z2193⟩,⟨(R u57 Z2951 57),(R Z6907 u30 30),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4344 u91 91),(R Z7663 u46 46),(R u4 Z340 4)⟩,⟨Z1288,(R (R (R Z5462 u39 39) u91 91) u103 103),Z1288,Z1288⟩,⟨Z2339,(R Z6194 u30 30),Z2339,Z2339⟩,⟨(R Z3233 u64 64),Z7071,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4564 u106 106),(R Z7790 u64 64),(R u68 Z586 68)⟩,⟨Z1553,Z5566,Z1553,Z1553⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6474,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3445,(R Z7228 u30 30),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z744 79),(R Z5106 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u4 Z1834 4),(R (R Z5733 u39 39) u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2759 53),(R Z6690 u46 46),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3689,(R Z7373 u46 46),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4126 u86 86),(R Z7538 u64 64),(R u4 Z157 4)⟩,⟨(R u117 Z1067 117),(R Z5380 u106 106),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2220,Z5982,Z2220,Z2220⟩,⟨(R u57 Z3013 57),(R Z6961 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z378 68),Z4392,(R (R Z7695 u30 30) u116 116),(R u68 Z378 68)⟩,⟨Z1330,(R Z5483 u91 91),Z1330,Z1330⟩,⟨(R u79 Z2431 79),(R Z6290 u64 64),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3298,(R Z7117 u64 64),Z3298,Z3298⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),Z4648,(R (R Z7814 u46 46) u64 64),(R u79 (R u78 Z629 78) 79)⟩,⟨(R (R u32 Z1631 32) u64 64),(R (R (R Z5661 u39 39) u102 102) u103 103),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨Z2623,(R Z6533 u30 30),Z2623,Z2623⟩,⟨Z3500,Z7259,Z3500,Z3500⟩⟩,⟨⟨(R u32 Z778 32),(R (R (R Z5140 u39 39) u86 86) u103 103),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u117 Z1914 117),(R Z5759 u106 106),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),(R Z6754 u30 30),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3730,(R Z7407 u46 46),Z3730,Z3730⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R (R Z7452 u30 30) u64 64),(R u1 Z15 1)⟩,⟨Z888,(R Z5170 u86 86),Z888,Z888⟩,⟨Z2073,Z5797,Z2073,Z2073⟩,⟨(R Z2910 u116 116),(R Z6840 u30 30),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4188 u86 86),(R Z7592 u30 30),(R u1 Z181 1)⟩,⟨(R u87 Z1179 87),Z5407,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2247,(R Z6061 u30 30),Z2247,Z2247⟩,⟨(R u124 (R Z3103 u116 116) 124),(R Z7025 u116 116),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨Z456,(R Z4487 u102 102),(R (R Z7737 u30 30) u46 46),Z456⟩,⟨(R u32 Z1395 32),(R Z5531 u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2484,(R Z6362 u30 30),Z2484,Z2484⟩,⟨Z3355,(R Z7162 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u78 Z689 78),Z4692,(R Z7843 u46 46),(R u78 Z689 78)⟩,⟨Z1736,(R Z5694 u102 102),Z1736,Z1736⟩,⟨(R u53 Z2726 53),Z6578,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3591,Z7299,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R (R Z7484 u46 46) u116 116),(R u65 Z34 65)⟩,⟨(R u87 Z950 87),(R Z5326 u91 91),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u121 Z2128 121),Z5827,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2933 121),(R Z6874 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R Z250 u14 14),Z4297,(R (R Z7648 u30 30) u46 46),(R Z250 u14 14)⟩,⟨(R u57 Z1242 57),(R (R Z5446 u91 91) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2319 u46 46),Z6138,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R (R Z3183 u30 30) u46 46),Z7048,(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4530 u39 39) u103 103),(R (R Z7763 u30 30) u46 46),(R u4 Z554 4)⟩,⟨Z1478,(R Z5550 u106 106),Z1478,Z1478⟩,⟨Z2500,Z6430,Z2500,Z2500⟩,⟨Z3415,Z7194,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z732 79),(R Z5086 u86 86),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1813 u103 103),(R (R Z5719 u39 39) u103 103),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u117 Z2745 117),(R Z6646 u116 116),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3639,(R Z7342 u64 64),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3877,(R Z7511 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1004 68),(R (R (R Z5363 u39 39) u103 103) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2198,Z5868,Z2198,Z2198⟩,⟨(R u57 Z2955 57),Z6912,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4354 u91 91),(R Z7674 u46 46),(R u4 Z347 4)⟩,⟨(R Z1311 u30 30),(R (R Z5466 u91 91) u106 106),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2346,Z6214,Z2346,Z2346⟩,⟨Z3244,(R Z7078 u46 46),Z3244,Z3244⟩⟩,⟨⟨(R u68 Z592 68),(R Z4587 u106 106),(R Z7795 u64 64),(R u68 Z592 68)⟩,⟨Z1566,Z5573,Z1566,Z1566⟩,⟨Z2575,(R Z6490 u64 64),Z2575,Z2575⟩,⟨Z3471,(R Z7237 u64 64),Z3471,Z3471⟩⟩,⟨⟨(R u79 Z748 79),(R Z5113 u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u68 Z1848 68),(R (R Z5738 u39 39) u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2763 53),(R (R Z6710 u64 64) u116 116),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3696,(R Z7386 u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4148 u39 39) u86 86) u103 103),(R Z7548 u46 46),(R u68 Z162 68)⟩,⟨(R Z1098 u30 30),Z5384,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2225,Z5994,Z2225,Z2225⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z6981 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4402,Z7702,(R u1 Z389 1)⟩,⟨Z1337,(R Z5490 u91 91),Z1337,Z1337⟩,⟨(R u79 Z2440 79),Z6306,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨(R u124 Z3307 124),(R Z7124 u46 46),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u78 Z635 78),Z4656,(R Z7821 u116 116),(R u78 Z635 78)⟩,⟨Z1680,(R (R Z5666 u102 102) u106 106),Z1680,Z1680⟩,⟨(R Z2660 u116 116),(R Z6541 u30 30),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3527,(R Z7268 u46 46),Z3527,Z3527⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),(R (R (R Z5146 u39 39) u86 86) u103 103),(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨Z1928,(R Z5769 u106 106),Z1928,Z1928⟩,⟨Z2865,(R Z6769 u30 30),Z2865,Z2865⟩,⟨Z3737,Z7426,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3795,(R Z7457 u46 46),(R u65 Z20 65)⟩,⟨Z905,(R Z5176 u86 86),Z905,Z905⟩,⟨(R (R Z2079 u102 102) u103 103),Z5802,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R u57 Z2917 57),(R Z6845 u30 30),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z192 1),(R (R Z4270 u39 39) u103 103),(R Z7625 u116 116),(R u1 Z192 1)⟩,⟨(R u32 Z1193 32),Z5417,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2266 u60 60),Z6078,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7029 u116 116),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z472 78),(R Z4508 u102 102),(R (R Z7747 u30 30) u64 64),(R u78 Z472 78)⟩,⟨(R u32 Z1406 32),(R (R Z5535 u39 39) u103 103),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2488,Z6382,Z2488,Z2488⟩,⟨Z3373,(R (R Z7168 u46 46) u116 116),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z693 78),Z4714,(R (R Z7849 u46 46) u116 116),(R u78 Z693 78)⟩,⟨(R Z1761 u102 102),(R Z5704 u102 102),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u53 Z2731 53),Z6602,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3596,(R Z7306 u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3837,Z7489,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z973 4),Z5333,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2151,Z5838,Z2151,Z2151⟩,⟨(R u121 Z2937 121),(R Z6882 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z4312,Z7652,(R (R Z302 u15 15) u23 23)⟩,⟨(R u57 Z1250 57),(R (R Z5453 u91 91) u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2323,(R Z6162 u116 116),Z2323,Z2323⟩,⟨Z3200,Z7053,Z3200,Z3200⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4538 u39 39) u103 103),(R (R (R Z7768 u30 30) u64 64) u116 116),(R u4 Z561 4)⟩,⟨Z1497,Z5555,Z1497,Z1497⟩,⟨Z2504,(R Z6448 u64 64),Z2504,Z2504⟩,⟨Z3422,Z7206,Z3422,Z3422⟩⟩,⟨⟨(R u79 Z736 79),(R (R (R (R Z5091 u39 39) u86 86) u91 91) u103 103),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1817 u103 103),(R (R Z5724 u39 39) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u117 Z2751 117),(R Z6658 u46 46),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3645,(R Z7357 u30 30),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3881,(R Z7522 u30 30),(R u4 Z146 4)⟩,⟨(R Z1018 u116 116),(R (R Z5367 u39 39) u103 103),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨Z2209,Z5935,Z2209,Z2209⟩,⟨(R u124 (R u121 Z2976 121) 124),Z6934,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4368 u91 91),(R Z7680 u116 116),(R u68 Z361 68)⟩,⟨Z1317,(R (R Z5472 u91 91) u106 106),Z1317,Z1317⟩,⟨(R u78 Z2390 78),Z6238,(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3259,Z7083,Z3259,Z3259⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z4615,(R Z7801 u116 116),(R (R Z620 u14 14) u15 15)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5583,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2582,(R Z6494 u30 30),Z2582,Z2582⟩,⟨Z3481,(R Z7249 u30 30),Z3481,Z3481⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5130 u86 86) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u68 Z1859 68),(R (R Z5743 u39 39) u103 103),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6725,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3713,(R Z7391 u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4161 u86 86),(R Z7557 u46 46),(R u68 Z166 68)⟩,⟨(R u87 Z1157 87),Z5390,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2234,Z6010,Z2234,Z2234⟩,⟨(R u121 Z3039 121),(R Z6993 u30 30),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z415 65),Z4414,(R Z7708 u46 46),(R u65 Z415 65)⟩,⟨Z1344,(R Z5498 u91 91),Z1344,Z1344⟩,⟨Z2454,Z6318,Z2454,Z2454⟩,⟨Z3319,(R Z7132 u30 30),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z640 79),Z4667,(R (R Z7829 u46 46) u64 64),(R u79 Z640 79)⟩,⟨(R u65 Z1698 65),(R Z5675 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2667,(R Z6550 u30 30),Z2667,Z2667⟩,⟨Z3546,(R Z7281 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z833,(R (R Z5150 u86 86) u106 106),Z833,Z833⟩,⟨(R Z1945 u46 46),(R Z5775 u106 106),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2883 u64 64),Z6787,(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3750,Z7431,Z3750,Z3750⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3762,(R Z7440 u46 46),(R u1 Z7 1)⟩,⟨(R u65 Z854 65),(R Z5157 u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2044,(R Z5784 u106 106),Z2044,Z2044⟩,⟨Z2899,(R Z6808 u30 30),Z2899,Z2899⟩⟩,⟨⟨(R u68 Z171 68),(R Z4175 u86 86),Z7567,(R u68 Z171 68)⟩,⟨(R u87 Z1164 87),Z5396,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨Z2239,(R Z6028 u64 64),Z2239,Z2239⟩,⟨(R u124 Z3091 124),Z7003,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u65 Z427 65),Z4420,(R (R Z7729 u46 46) u64 64),(R u65 Z427 65)⟩,⟨Z1358,(R (R (R Z5521 u39 39) u102 102) u103 103),Z1358,Z1358⟩,⟨(R (R Z2475 u46 46) u64 64),Z6338,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3331,Z7140,Z3331,Z3331⟩⟩,⟨⟨(R u78 Z682 78),Z4674,(R Z7835 u116 116),(R u78 Z682 78)⟩,⟨Z1717,(R Z5686 u102 102),Z1717,Z1717⟩,⟨(R Z2690 u60 60),(R (R Z6561 u30 30) u116 116),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3568,(R Z7286 u64 64),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R Z7467 u64 64),(R u65 Z27 65)⟩,⟨(R Z916 u86 86),(R Z5192 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u57 Z2086 57),Z5816,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2926 57),(R Z6852 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z212 65),Z4287,Z7638,(R u65 Z212 65)⟩,⟨(R u32 Z1202 32),(R Z5423 u91 91),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u124 Z2278 124),Z6110,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7035 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z517,(R (R (R Z4514 u39 39) u103 103) u106 106),(R (R Z7755 u30 30) u46 46),Z517⟩,⟨Z1447,(R (R Z5541 u39 39) u103 103),Z1447,Z1447⟩,⟨Z2493,Z6402,Z2493,Z2493⟩,⟨Z3384,Z7174,Z3384,Z3384⟩⟩,⟨⟨(R u78 Z698 78),Z4731,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R Z1787 u39 39),(R (R (R Z5711 u39 39) u103 103) u106 106),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u117 Z2738 117),(R Z6622 u116 116),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3619,(R Z7316 u46 46),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3861,Z7501,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z984 4),(R (R Z5353 u102 102) u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z2162 u46 46),Z5848,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2943 121),Z6901,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z334,(R (R (R Z4326 u39 39) u91 91) u103 103),(R Z7659 u64 64),Z334⟩,⟨(R u121 Z1279 121),(R (R (R Z5458 u39 39) u91 91) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2332,Z6186,Z2332,Z2332⟩,⟨Z3209,Z7061,Z3209,Z3209⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4552 u39 39) u103 103),(R Z7781 u64 64),(R u68 Z577 68)⟩,⟨(R u78 Z1536 78),Z5562,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6462,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3430,(R Z7217 u30 30),Z3430,Z3430⟩⟩,⟨⟨(R u79 Z741 79),(R (R Z5103 u86 86) u102 102),(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R u4 Z1828 4),(R (R Z5730 u39 39) u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2756 53),Z6678,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3674,Z7365,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3886,(R (R Z7530 u30 30) u64 64),(R u4 Z154 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5375 u106 106),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2216,Z5970,Z2216,Z2216⟩,⟨(R u57 Z3010 57),Z6947,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4383 u106 106),(R Z7686 u64 64),(R u68 Z372 68)⟩,⟨Z1326,(R Z5479 u91 91),Z1326,Z1326⟩,⟨Z2407,Z6274,Z2407,Z2407⟩,⟨Z3293,Z7107,Z3293,Z3293⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),Z4632,(R Z7810 u116 116),(R u79 (R u78 Z626 78) 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R (R Z5656 u39 39) u102 102) u103 103),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2611,(R Z6518 u46 46),Z2611,Z2611⟩,⟨Z3495,(R Z7254 u30 30),Z3495,Z3495⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5137 u86 86) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u53 Z1881 53),(R (R Z5752 u39 39) u103 103),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2833 117),Z6742,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3726,Z7398,Z3726,Z3726⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R Z7448 u30 30),(R u1 Z12 1)⟩,⟨Z879,(R Z5164 u86 86),Z879,Z879⟩,⟨(R Z2052 u39 39),Z5792,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R Z2906 u116 116),(R Z6828 u64 64),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z175,(R Z4185 u86 86),(R Z7586 u116 116),Z175⟩,⟨(R u87 Z1176 87),Z5402,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2243,Z6050,Z2243,Z2243⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7015 u64 64),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨Z436,(R Z4480 u102 102),(R Z7734 u30 30),Z436⟩,⟨Z1364,(R Z5526 u102 102),Z1364,Z1364⟩,⟨Z2481,Z6354,Z2481,Z2481⟩,⟨Z3351,(R Z7148 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u78 Z686 78),Z4687,(R (R Z7839 u46 46) u64 64),(R u78 Z686 78)⟩,⟨Z1729,(R Z5691 u102 102),Z1729,Z1729⟩,⟨(R u53 Z2722 53),(R (R Z6567 u30 30) u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3581,(R (R Z7292 u64 64) u116 116),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3827,(R Z7479 u46 46),(R u65 Z31 65)⟩,⟨(R Z940 u23 23),(R Z5322 u91 91),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u121 Z2123 121),Z5822,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2930 121),(R Z6861 u116 116),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z238,Z4292,(R Z7642 u64 64),Z238⟩,⟨(R (R Z1234 u86 86) u96 96),(R Z5430 u91 91),(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2295,Z6126,Z2295,Z2295⟩,⟨(R (R Z3180 u30 30) u64 64),Z7042,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z546,(R (R Z4522 u39 39) u103 103),(R Z7760 u30 30),Z546⟩,⟨(R Z1472 u30 30),(R Z5545 u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2497,Z6418,Z2497,Z2497⟩,⟨Z3390,Z7188,Z3390,Z3390⟩⟩,⟨⟨(R u78 Z702 78),(R Z5080 u86 86),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1794,(R (R (R Z5716 u39 39) u103 103) u106 106),Z1794,Z1794⟩,⟨(R u117 Z2742 117),Z6634,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3633,Z7337,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3874,Z7507,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z990 4),(R Z5358 u102 102),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2194,Z5858,Z2194,Z2194⟩,⟨(R u57 Z2952 57),Z6909,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4346 u91 91),(R Z7666 u64 64),(R u4 Z341 4)⟩,⟨Z1296,(R (R (R Z5463 u39 39) u91 91) u103 103),Z1296,Z1296⟩,⟨Z2342,Z6202,Z2342,Z2342⟩,⟨(R Z3234 u64 64),(R Z7072 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4567 u106 106),(R Z7791 u46 46),(R u68 Z587 68)⟩,⟨(R u32 Z1554 32),Z5568,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6478 u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3446,Z7230,Z3446,Z3446⟩⟩,⟨⟨(R u79 Z745 79),(R Z5107 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u4 Z1836 4),(R (R Z5734 u39 39) u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2760 53),(R (R Z6694 u46 46) u116 116),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3690,(R Z7375 u116 116),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R Z4130 u86 86) u91 91),Z7540,(R u4 Z158 4)⟩,⟨(R u117 Z1069 117),(R Z5381 u106 106),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2221,Z5986,Z2221,Z2221⟩,⟨(R u57 Z3014 57),(R Z6970 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4393,(R (R Z7696 u30 30) u64 64),(R u68 Z379 68)⟩,⟨Z1331,(R Z5484 u91 91),Z1331,Z1331⟩,⟨(R u79 Z2434 79),Z6294,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨(R u124 Z3301 124),Z7120,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u78 Z631 78),Z4650,(R Z7816 u64 64),(R u78 Z631 78)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R (R Z5662 u39 39) u102 102) u103 103),(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2639,(R Z6534 u30 30),Z2639,Z2639⟩,⟨Z3501,Z7260,Z3501,Z3501⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R (R (R Z5141 u39 39) u86 86) u103 103),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨(R u117 Z1917 117),(R Z5760 u106 106),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 (R u87 Z2845 87) 117),Z6755,(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩,⟨Z3732,(R Z7409 u116 116),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3789,Z7453,(R u1 Z16 1)⟩,⟨Z890,(R Z5171 u86 86),Z890,Z890⟩,⟨Z2076,Z5798,Z2076,Z2076⟩,⟨(R Z2911 u116 116),(R Z6842 u30 30),(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4254 u91 91),(R (R Z7595 u30 30) u116 116),(R u1 Z182 1)⟩,⟨(R u87 Z1180 87),Z5411,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2253,(R Z6062 u30 30),Z2253,Z2253⟩,⟨(R u124 (R Z3104 u116 116) 124),(R Z7026 u64 64),(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4488 u102 102),(R (R Z7739 u30 30) u116 116),(R Z461 u14 14)⟩,⟨Z1396,(R (R (R Z5532 u39 39) u103 103) u106 106),Z1396,Z1396⟩,⟨Z2485,Z6370,Z2485,Z2485⟩,⟨Z3357,(R Z7163 u46 46),Z3357,Z3357⟩⟩,⟨⟨(R u78 Z690 78),Z4702,(R (R Z7844 u46 46) u116 116),(R u78 Z690 78)⟩,⟨Z1738,(R Z5697 u102 102),Z1738,Z1738⟩,⟨(R u53 Z2727 53),(R Z6594 u116 116),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3593,Z7300,Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z35,Z3832,(R (R Z7485 u46 46) u64 64),Z35⟩,⟨(R u87 Z956 87),(R (R Z5329 u39 39) u103 103),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨Z2138,Z5833,Z2138,Z2138⟩,⟨(R u121 Z2934 121),(R Z6877 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z254 u14 14),Z4299,(R Z7649 u30 30),(R Z254 u14 14)⟩,⟨(R u57 Z1244 57),(R (R Z5447 u91 91) u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2320 u46 46),Z6146,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7049 u46 46),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4532 u39 39) u103 103),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u4 Z555 4)⟩,⟨Z1479,Z5551,Z1479,Z1479⟩,⟨Z2501,(R Z6434 u46 46),Z2501,Z2501⟩,⟨Z3417,Z7197,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z733 79),(R Z5087 u86 86),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1814 u103 103),(R (R Z5720 u39 39) u103 103),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u117 Z2747 117),(R Z6650 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3641,(R Z7352 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3878,Z7514,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5364 u39 39) u103 103),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2202,Z5871,Z2202,Z2202⟩,⟨(R u57 Z2956 57),(R Z6916 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4361 u91 91),(R Z7676 u116 116),(R u4 Z351 4)⟩,⟨(R Z1313 u30 30),(R (R Z5468 u91 91) u106 106),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2347,(R Z6218 u46 46),Z2347,Z2347⟩,⟨Z3245,Z7079,Z3245,Z3245⟩⟩,⟨⟨Z599,(R Z4588 u106 106),(R (R Z7796 u64 64) u116 116),Z599⟩,⟨(R u87 (R u79 Z1593 79) 87),Z5575,(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2576,(R Z6491 u64 64),Z2576,Z2576⟩,⟨Z3472,Z7243,Z3472,Z3472⟩⟩,⟨⟨(R u79 Z749 79),(R Z5114 u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u68 Z1851 68),(R (R Z5739 u39 39) u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2780 117),(R (R Z6712 u64 64) u116 116),(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3707,(R Z7387 u64 64),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4156 u86 86),(R Z7553 u46 46),(R u68 Z163 68)⟩,⟨(R Z1100 u30 30),Z5386,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2228,Z5998,Z2228,Z2228⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6986,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R u1 Z392 1),Z4404,(R Z7703 u116 116),(R u1 Z392 1)⟩,⟨Z1338,(R Z5492 u91 91),Z1338,Z1338⟩,⟨(R u79 Z2443 79),(R Z6309 u30 30),(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨(R Z3314 u96 96),(R Z7126 u116 116),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u79 Z637 79),Z4657,(R Z7822 u64 64),(R u79 Z637 79)⟩,⟨(R u65 Z1689 65),(R (R Z5667 u102 102) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2661 u116 116),(R Z6545 u30 30),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3530,(R Z7270 u116 116),Z3530,Z3530⟩⟩,⟨⟨Z811,(R (R (R Z5147 u39 39) u86 86) u103 103),Z811,Z811⟩,⟨Z1931,(R Z5770 u106 106),Z1931,Z1931⟩,⟨Z2878,Z6773,Z2878,Z2878⟩,⟨Z3738,Z7428,Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3799,Z7458,(R u65 Z21 65)⟩,⟨(R Z911 u86 86),(R Z5177 u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R (R Z2080 u102 102) u103 103),Z5803,(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R u57 Z2918 57),(R (R Z6847 u30 30) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4272 u39 39) u103 103),(R Z7627 u46 46),(R u65 Z202 65)⟩,⟨Z1195,(R (R Z5419 u91 91) u102 102),Z1195,Z1195⟩,⟨(R Z2267 u60 60),(R Z6086 u46 46),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7030 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z490 u106 106),(R Z4509 u102 102),(R Z7749 u30 30),(R Z490 u106 106)⟩,⟨(R Z1418 u60 60),(R (R Z5536 u39 39) u103 103),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2489,(R Z6386 u46 46),Z2489,Z2489⟩,⟨Z3375,(R (R Z7169 u46 46) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z694 78),Z4718,(R (R Z7850 u46 46) u64 64),(R u78 Z694 78)⟩,⟨(R Z1762 u106 106),(R Z5707 u102 102),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u53 Z2732 53),Z6606,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3613,Z7308,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3839,(R Z7491 u30 30),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z976 4),Z5334,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2156,Z5839,Z2156,Z2156⟩,⟨(R u121 Z2938 121),(R (R Z6883 u64 64) u116 116),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z303 u15 15) u39 39),(R Z4314 u91 91),Z7654,(R (R Z303 u15 15) u39 39)⟩,⟨(R u57 Z1253 57),(R (R (R (R Z5454 u39 39) u91 91) u103 103) u106 106),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2325,(R Z6166 u64 64),Z2325,Z2325⟩,⟨Z3204,Z7054,Z3204,Z3204⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4540 u39 39) u103 103),Z7770,(R u4 Z563 4)⟩,⟨Z1498,Z5557,Z1498,Z1498⟩,⟨Z2505,Z6450,Z2505,Z2505⟩,⟨Z3424,Z7207,Z3424,Z3424⟩⟩,⟨⟨(R u79 Z737 79),(R (R (R Z5092 u86 86) u91 91) u106 106),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1818,(R (R Z5725 u39 39) u103 103),Z1818,Z1818⟩,⟨(R u117 Z2752 117),Z6662,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3647,(R (R Z7358 u30 30) u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3882,(R Z7525 u30 30),(R u4 Z147 4)⟩,⟨Z1023,(R (R Z5369 u39 39) u103 103),Z1023,Z1023⟩,⟨Z2210,Z5954,Z2210,Z2210⟩,⟨(R u121 Z2977 121),Z6940,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4374 u102 102),(R Z7681 u64 64),(R u68 Z365 68)⟩,⟨Z1319,(R Z5473 u91 91),Z1319,Z1319⟩,⟨(R (R Z2395 u102 102) u106 106),(R Z6253 u30 30),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨Z3260,Z7084,Z3260,Z3260⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z4616,Z7803,(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1611 32),Z5586,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2585,Z6498,Z2585,Z2585⟩,⟨Z3485,(R Z7250 u30 30),Z3485,Z3485⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5131 u86 86) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u68 Z1862 68),(R (R Z5745 u39 39) u103 103),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2806,(R Z6730 u64 64),Z2806,Z2806⟩,⟨Z3715,(R (R Z7393 u46 46) u116 116),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4162 u86 86),(R Z7559 u116 116),(R u68 Z167 68)⟩,⟨(R u87 Z1158 87),Z5391,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z2235,(R Z6014 u46 46),Z2235,Z2235⟩,⟨(R u124 Z3084 124),(R Z6995 u30 30),(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u65 Z418 65),Z4415,(R Z7719 u46 46),(R u65 Z418 65)⟩,⟨Z1346,(R Z5502 u91 91),Z1346,Z1346⟩,⟨Z2459,Z6322,Z2459,Z2459⟩,⟨Z3321,(R (R Z7133 u30 30) u46 46),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z641 79),Z4668,(R Z7831 u64 64),(R u79 Z641 79)⟩,⟨(R u65 Z1700 65),(R Z5679 u102 102),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2669,(R (R Z6553 u30 30) u46 46),Z2669,Z2669⟩,⟨Z3548,(R Z7282 u64 64),Z3548,Z3548⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5152 u86 86) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1948 u46 46),(R Z5778 u106 106),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2885 u64 64),(R Z6789 u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3756,(R Z7432 u116 116),Z3756,Z3756⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3763,Z7441,(R u1 Z8 1)⟩,⟨Z859,(R Z5158 u86 86),Z859,Z859⟩,⟨Z2045,(R Z5785 u106 106),Z2045,Z2045⟩,⟨Z2900,Z6821,Z2900,Z2900⟩⟩,⟨⟨(R u68 Z172 68),(R Z4181 u86 86),Z7573,(R u68 Z172 68)⟩,⟨(R u87 Z1165 87),Z5397,(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨Z2240,Z6034,Z2240,Z2240⟩,⟨(R u124 Z3094 124),(R Z7005 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4470 u39 39) u102 102) u103 103),(R Z7730 u116 116),(R u65 Z428 65)⟩,⟨Z1359,(R (R Z5522 u102 102) u106 106),Z1359,Z1359⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6342 u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3337,(R Z7141 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u78 Z683 78),Z4676,(R Z7836 u64 64),(R u78 Z683 78)⟩,⟨Z1720,(R Z5687 u102 102),Z1720,Z1720⟩,⟨(R Z2691 u60 60),(R (R Z6562 u30 30) u116 116),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3570,(R Z7287 u46 46),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R Z7475 u46 46),(R u65 Z28 65)⟩,⟨Z917,(R (R (R Z5316 u39 39) u91 91) u103 103),Z917,Z917⟩,⟨(R u57 Z2089 57),Z5817,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2927 57),(R Z6855 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z214 65),Z4288,(R Z7639 u46 46),(R u65 Z214 65)⟩,⟨(R Z1205 u23 23),(R Z5424 u91 91),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨(R u124 Z2285 124),Z6114,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7036 u64 64) u116 116),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u79 Z526 79),(R (R (R Z4516 u39 39) u103 103) u106 106),(R Z7756 u30 30),(R u79 Z526 79)⟩,⟨(R Z1469 u30 30),(R Z5542 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2494,Z6406,Z2494,Z2494⟩,⟨Z3385,(R Z7178 u30 30),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z699 78),Z4732,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R Z1788 u39 39),(R (R (R Z5712 u39 39) u103 103) u106 106),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u117 Z2739 117),(R Z6626 u64 64),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3620,(R Z7322 u30 30),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z88,Z3866,(R Z7502 u30 30),Z88⟩,⟨(R u4 Z986 4),(R Z5355 u102 102),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2189,Z5849,Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z6902,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4328 u39 39) u91 91) u103 103),Z7661,(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R (R (R Z5459 u39 39) u91 91) u103 103),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2334,Z6190,Z2334,Z2334⟩,⟨Z3211,Z7063,Z3211,Z3211⟩⟩,⟨⟨(R u68 Z580 68),(R Z4556 u106 106),(R Z7783 u46 46),(R u68 Z580 68)⟩,⟨(R u78 Z1545 78),Z5564,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6466,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3441,Z7220,Z3441,Z3441⟩⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5104 u39 39) u86 86) u103 103),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u4 Z1831 4),(R (R Z5731 u39 39) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2757 53),(R Z6682 u116 116),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3675,(R Z7369 u64 64),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z3914 u91 91),Z7531,(R u4 Z155 4)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5376 u106 106),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2217,Z5974,Z2217,Z2217⟩,⟨(R u57 Z3011 57),(R Z6949 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4384 u106 106),(R (R Z7687 u64 64) u116 116),(R u68 Z373 68)⟩,⟨Z1328,(R Z5480 u91 91),Z1328,Z1328⟩,⟨Z2413,(R Z6278 u46 46),Z2413,Z2413⟩,⟨(R u124 Z3295 124),Z7112,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),Z4642,(R Z7812 u46 46),(R u79 (R u78 Z627 78) 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R (R Z5657 u39 39) u102 102) u103 103),(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2613,(R Z6526 u116 116),Z2613,Z2613⟩,⟨Z3496,(R (R Z7256 u30 30) u64 64),Z3496,Z3496⟩⟩,⟨⟨Z758,(R (R (R (R Z5138 u39 39) u86 86) u103 103) u106 106),Z758,Z758⟩,⟨(R u53 Z1888 53),(R Z5755 u106 106),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2834 117),Z6749,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3727,Z7399,Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R (R Z7449 u30 30) u46 46),(R u1 Z13 1)⟩,⟨Z882,(R Z5165 u86 86),Z882,Z882⟩,⟨(R Z2053 u39 39),Z5794,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R Z2907 u116 116),Z6833,(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4186 u86 86),(R Z7588 u30 30),(R u1 Z176 1)⟩,⟨(R u87 Z1177 87),Z5404,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2244,Z6054,Z2244,Z2244⟩,⟨(R u124 Z3101 124),(R Z7021 u64 64),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z440,(R Z4484 u102 102),(R Z7735 u30 30),Z440⟩,⟨Z1366,(R Z5528 u102 102),Z1366,Z1366⟩,⟨Z2482,Z6358,Z2482,Z2482⟩,⟨Z3352,(R Z7151 u64 64),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z687 78),Z4690,(R Z7841 u64 64),(R u78 Z687 78)⟩,⟨Z1734,(R Z5692 u102 102),Z1734,Z1734⟩,⟨(R u53 Z2724 53),(R (R Z6568 u30 30) u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3585,Z7293,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3829,(R Z7482 u64 64),(R u65 Z32 65)⟩,⟨Z941,(R Z5323 u91 91),Z941,Z941⟩,⟨(R u121 Z2125 121),Z5823,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2931 121),(R Z6870 u46 46),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z244,Z4294,(R Z7644 u30 30),Z244⟩,⟨Z1235,(R (R (R (R Z5443 u39 39) u91 91) u102 102) u103 103),Z1235,Z1235⟩,⟨(R Z2316 u46 46),(R Z6129 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7043 u30 30),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4524 u39 39) u103 103),(R (R Z7761 u30 30) u116 116),(R u4 Z548 4)⟩,⟨Z1474,(R Z5547 u106 106),Z1474,Z1474⟩,⟨Z2498,Z6422,Z2498,Z2498⟩,⟨Z3412,Z7190,Z3412,Z3412⟩⟩,⟨⟨(R u78 Z703 78),(R Z5081 u86 86),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1799,(R (R Z5717 u39 39) u103 103),Z1799,Z1799⟩,⟨(R u117 Z2743 117),(R Z6638 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3635,Z7338,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3875,(R Z7508 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z999 68),(R Z5359 u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2195,Z5859,Z2195,Z2195⟩,⟨(R u57 Z2953 57),Z6910,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4350 u91 91),(R Z7671 u116 116),(R u4 Z345 4)⟩,⟨Z1302,(R (R Z5464 u91 91) u106 106),Z1302,Z1302⟩,⟨Z2344,Z6206,Z2344,Z2344⟩,⟨(R Z3235 u64 64),Z7076,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4584 u106 106),(R (R Z7792 u46 46) u116 116),(R u68 Z589 68)⟩,⟨(R u32 Z1557 32),Z5570,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6486 u116 116),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3469,Z7232,Z3469,Z3469⟩⟩,⟨⟨(R u79 Z746 79),(R Z5108 u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u4 Z1837 4),(R (R Z5736 u39 39) u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2761 53),(R (R Z6698 u46 46) u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3691,(R Z7376 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z4142 u86 86) u102 102),(R Z7544 u116 116),(R u68 Z160 68)⟩,⟨Z1082,Z5382,Z1082,Z1082⟩,⟨Z2222,(R Z5989 u30 30),Z2222,Z2222⟩,⟨(R u57 Z3015 57),Z6976,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z384,Z4395,Z7699,Z384⟩,⟨Z1335,(R Z5486 u91 91),Z1335,Z1335⟩,⟨(R u79 Z2437 79),Z6298,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨(R u124 Z3302 124),Z7121,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u78 Z633 78),Z4651,(R (R Z7817 u64 64) u116 116),(R u78 Z633 78)⟩,⟨Z1659,(R (R Z5664 u102 102) u106 106),Z1659,Z1659⟩,⟨Z2658,(R Z6537 u30 30),Z2658,Z2658⟩,⟨Z3505,(R Z7261 u46 46),Z3505,Z3505⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R (R (R Z5142 u39 39) u86 86) u103 103),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5764 u106 106),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u117 (R u87 Z2847 87) 117),(R Z6760 u46 46),(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩,⟨Z3733,(R Z7410 u64 64),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3793,Z7455,(R u1 Z17 1)⟩,⟨Z894,(R Z5173 u86 86),Z894,Z894⟩,⟨(R (R Z2077 u102 102) u103 103),Z5800,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R u57 Z2914 57),(R Z6843 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4256 u91 91),(R (R Z7596 u30 30) u64 64),(R u1 Z186 1)⟩,⟨(R u87 Z1181 87),Z5413,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2255,Z6070,Z2255,Z2255⟩,⟨Z3105,(R Z7027 u46 46),Z3105,Z3105⟩⟩,⟨⟨(R Z462 u14 14),(R Z4490 u102 102),(R (R Z7740 u30 30) u64 64),(R Z462 u14 14)⟩,⟨(R u32 Z1399 32),(R (R Z5533 u39 39) u103 103),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2486,Z6374,Z2486,Z2486⟩,⟨Z3359,(R Z7166 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u78 Z691 78),Z4704,(R (R Z7845 u46 46) u64 64),(R u78 Z691 78)⟩,⟨Z1741,(R Z5698 u102 102),Z1741,Z1741⟩,⟨(R u53 Z2728 53),(R Z6597 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3594,Z7302,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3833,(R Z7487 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z967 u91 91),Z5331,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2145,Z5834,Z2145,Z2145⟩,⟨(R u121 Z2935 121),(R (R Z6879 u46 46) u116 116),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),Z4310,(R (R Z7650 u30 30) u116 116),(R (R Z277 u86 86) u102 102)⟩,⟨(R u57 Z1245 57),(R (R Z5449 u91 91) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2321,Z6150,Z2321,Z2321⟩,⟨Z3197,(R Z7051 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4533 u39 39) u103 103),(R (R Z7766 u30 30) u116 116),(R u4 Z557 4)⟩,⟨Z1495,Z5552,Z1495,Z1495⟩,⟨Z2502,(R Z6442 u116 116),Z2502,Z2502⟩,⟨Z3418,(R Z7200 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u79 Z734 79),(R (R Z5088 u86 86) u91 91),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1815,(R (R Z5721 u39 39) u103 103),Z1815,Z1815⟩,⟨(R u117 Z2748 117),(R Z6652 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3642,(R Z7354 u30 30),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3879,(R Z7518 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z5365 u39 39) u103 103),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2207,(R Z5914 u30 30),Z2207,Z2207⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6930 u116 116),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4362 u91 91),(R Z7677 u64 64),(R u4 Z352 4)⟩,⟨Z1315,(R (R Z5469 u91 91) u106 106),Z1315,Z1315⟩,⟨(R u78 Z2378 78),Z6222,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3247,(R Z7080 u116 116),Z3247,Z3247⟩⟩,⟨⟨Z618,Z4600,Z7797,Z618⟩,⟨(R u87 Z1594 87),Z5576,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2580,(R Z6492 u64 64),Z2580,Z2580⟩,⟨Z3475,(R Z7244 u46 46),Z3475,Z3475⟩⟩,⟨⟨(R u79 Z750 79),(R (R (R (R Z5127 u39 39) u86 86) u102 102) u103 103),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u68 Z1853 68),(R (R Z5741 u39 39) u103 103),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2781 117),Z6716,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3710,Z7389,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4158 u86 86),(R Z7555 u116 116),(R u68 Z164 68)⟩,⟨(R Z1101 u30 30),Z5388,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2230,Z6002,Z2230,Z2230⟩,⟨(R u121 Z3036 121),(R Z6991 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4406,(R Z7704 u64 64),(R u1 Z398 1)⟩,⟨Z1339,(R Z5493 u91 91),Z1339,Z1339⟩,⟨(R u79 Z2446 79),(R Z6310 u30 30),(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3317,(R Z7128 u30 30),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z638 79),Z4659,(R Z7823 u46 46),(R u79 Z638 79)⟩,⟨(R u65 Z1692 65),(R (R Z5668 u102 102) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),(R Z6546 u30 30),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3531,(R Z7274 u46 46),Z3531,Z3531⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5148 u86 86) u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1936,(R Z5772 u106 106),Z1936,Z1936⟩,⟨(R Z2880 u64 64),Z6781,(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3739,Z7429,Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3800,(R Z7460 u64 64),(R u65 Z24 65)⟩,⟨(R Z913 u86 86),(R Z5182 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2081 u103 103),Z5806,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u57 Z2920 57),Z6848,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4275 u106 106),(R (R Z7629 u46 46) u64 64),(R u65 Z206 65)⟩,⟨(R u32 Z1196 32),(R (R (R Z5420 u39 39) u91 91) u103 103),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2268 u60 60),(R Z6094 u116 116),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7031 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z493,(R Z4510 u102 102),(R Z7751 u30 30),Z493⟩,⟨(R u124 Z1435 124),(R (R Z5537 u39 39) u103 103),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2490,(R Z6394 u116 116),Z2490,Z2490⟩,⟨Z3376,(R Z7171 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z695 78),Z4720,(R (R (R Z7851 u46 46) u64 64) u116 116),(R u78 Z695 78)⟩,⟨(R (R Z1763 u102 102) u106 106),(R (R (R Z5708 u39 39) u103 103) u106 106),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u53 Z2735 53),Z6610,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3614,Z7312,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3840,Z7495,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z978 4),Z5336,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z2157 u46 46),Z5842,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2939 121),Z6884,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R (R Z306 u15 15) u23 23) u39 39),(R Z4316 u91 91),Z7655,(R (R (R Z306 u15 15) u23 23) u39 39)⟩,⟨(R u121 Z1268 121),(R (R (R Z5455 u39 39) u91 91) u103 103),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2326,Z6174,Z2326,Z2326⟩,⟨Z3205,Z7056,Z3205,Z3205⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4546 u39 39) u103 103),Z7773,(R u4 Z564 4)⟩,⟨Z1499,Z5558,Z1499,Z1499⟩,⟨Z2506,(R Z6453 u30 30),Z2506,Z2506⟩,⟨Z3425,Z7209,Z3425,Z3425⟩⟩,⟨⟨(R u79 Z738 79),(R (R Z5095 u86 86) u91 91),(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u4 Z1822 4),(R (R Z5726 u39 39) u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2753,(R Z6666 u116 116),Z2753,Z2753⟩,⟨Z3649,(R (R Z7360 u30 30) u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3883,(R Z7526 u30 30),(R u4 Z149 4)⟩,⟨(R u53 Z1032 53),(R (R Z5371 u39 39) u103 103),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2212,Z5958,Z2212,Z2212⟩,⟨(R u121 Z2979 121),(R Z6942 u46 46),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4378 u39 39) u103 103),(R Z7682 u46 46),(R u68 Z366 68)⟩,⟨Z1320,(R Z5474 u91 91),Z1320,Z1320⟩,⟨Z2401,(R Z6254 u30 30),Z2401,Z2401⟩,⟨Z3263,(R Z7085 u30 30),Z3263,Z3263⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),Z4620,(R Z7804 u46 46),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1612 32),(R (R (R (R Z5653 u39 39) u102 102) u103 103) u106 106),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2607 u116 116),Z6502,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3488,(R Z7251 u30 30),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5133 u86 86) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1865 u116 116),(R (R Z5746 u39 39) u103 103),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2807 53),Z6733,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3719,(R (R Z7394 u46 46) u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4166 u86 86),(R Z7561 u46 46),(R u68 Z168 68)⟩,⟨(R u87 Z1160 87),Z5392,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z2236,Z6018,Z2236,Z2236⟩,⟨(R u124 Z3085 124),(R (R Z6997 u30 30) u46 46),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u65 Z421 65),Z4416,Z7720,(R u65 Z421 65)⟩,⟨Z1347,(R Z5504 u91 91),Z1347,Z1347⟩,⟨Z2461,Z6326,Z2461,Z2461⟩,⟨Z3323,(R Z7134 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R u78 Z679 78),Z4669,(R (R Z7832 u64 64) u116 116),(R u78 Z679 78)⟩,⟨(R u65 Z1703 65),(R Z5680 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2670,(R (R Z6554 u30 30) u46 46),Z2670,Z2670⟩,⟨Z3550,(R Z7283 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5153 u86 86) u106 106),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1949 u46 46),(R Z5779 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨Z2893,(R Z6791 u116 116),Z2893,Z2893⟩,⟨Z3758,(R Z7433 u64 64),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3775,(R Z7443 u64 64),(R u1 Z9 1)⟩,⟨Z864,(R Z5161 u86 86),Z864,Z864⟩,⟨Z2046,(R Z5788 u106 106),Z2046,Z2046⟩,⟨Z2901,Z6823,Z2901,Z2901⟩⟩,⟨⟨(R u68 Z173 68),(R Z4182 u86 86),(R Z7576 u116 116),(R u68 Z173 68)⟩,⟨(R u87 Z1169 87),Z5399,(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z2241,Z6042,Z2241,Z2241⟩,⟨(R u124 Z3097 124),(R Z7008 u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4472 u39 39) u102 102) u103 103),(R Z7731 u64 64),(R u65 Z430 65)⟩,⟨Z1361,(R Z5524 u102 102),Z1361,Z1361⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6346 u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3339,(R Z7143 u116 116),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z684 78),Z4678,(R Z7837 u46 46),(R u78 Z684 78)⟩,⟨Z1723,(R Z5688 u102 102),Z1723,Z1723⟩,⟨(R Z2692 u60 60),(R (R Z6565 u30 30) u64 64),(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3574,(R (R Z7288 u46 46) u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3823,(R Z7477 u116 116),(R u65 Z29 65)⟩,⟨Z919,(R Z5318 u91 91),Z919,Z919⟩,⟨(R u57 Z2095 57),Z5819,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2928 57),Z6857,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z225,Z4290,Z7640,Z225⟩,⟨(R u87 Z1215 87),(R Z5427 u91 91),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨(R u124 Z2287 124),Z6118,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3158,Z7038,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z532 79),(R (R Z4518 u39 39) u103 103),(R (R Z7758 u30 30) u64 64),(R u79 Z532 79)⟩,⟨(R Z1470 u30 30),(R Z5543 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2495,(R Z6409 u30 30),Z2495,Z2495⟩,⟨Z3386,Z7180,Z3386,Z3386⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z5076 u86 86) u102 102),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1789,(R (R (R Z5713 u39 39) u103 103) u106 106),Z1789,Z1789⟩,⟨(R u117 Z2740 117),(R Z6628 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3629,(R Z7333 u30 30),Z3629,Z3629⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3868,Z7504,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z987 4),(R Z5356 u102 102),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2190,Z5852,Z2190,Z2190⟩,⟨(R u121 Z2945 121),Z6904,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4340 u91 91),Z7662,(R u4 Z339 4)⟩,⟨(R Z1282 u91 91),(R (R (R Z5460 u39 39) u91 91) u103 103),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2336,(R Z6193 u30 30),Z2336,Z2336⟩,⟨(R Z3232 u64 64),(R Z7066 u116 116),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4560 u106 106),(R Z7786 u64 64),(R u68 Z581 68)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5565,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6470,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3443,(R Z7226 u64 64),Z3443,Z3443⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z5105 u86 86) u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u4 Z1833 4),(R (R Z5732 u39 39) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2758 53),(R Z6686 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3677,Z7371,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3935 u106 106),(R Z7537 u116 116),(R u4 Z156 4)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5378 u106 106),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2219,Z5978,Z2219,Z2219⟩,⟨(R u57 Z3012 57),(R Z6958 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z377 68),Z4386,(R Z7692 u30 30),(R u68 Z377 68)⟩,⟨Z1329,(R Z5481 u91 91),Z1329,Z1329⟩,⟨(R (R Z2426 u15 15) u39 39),(R Z6286 u116 116),(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨(R u124 Z3296 124),(R Z7114 u46 46),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),Z4644,(R (R Z7813 u46 46) u116 116),(R u79 (R u78 Z628 78) 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R (R Z5659 u39 39) u102 102) u103 103),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2622,(R Z6530 u64 64),Z2622,Z2622⟩,⟨Z3498,Z7257,Z3498,Z3498⟩⟩,⟨⟨(R u32 Z777 32),(R (R (R Z5139 u39 39) u86 86) u103 103),(R u32 Z777 32),(R u32 Z777 32)⟩,⟨(R u53 Z1891 53),(R Z5757 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 (R u87 Z2836 87) 117),Z6752,(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩,⟨Z3729,Z7403,Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R (R Z7451 u30 30) u116 116),(R u1 Z14 1)⟩,⟨Z885,(R Z5168 u86 86),Z885,Z885⟩,⟨(R Z2055 u39 39),Z5796,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R Z2908 u116 116),(R Z6839 u30 30),(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4187 u86 86),(R Z7591 u30 30),(R u1 Z180 1)⟩,⟨(R u87 Z1178 87),Z5406,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2246,Z6058,Z2246,Z2246⟩,⟨(R u124 (R Z3102 u116 116) 124),(R Z7023 u46 46),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨Z450,(R Z4485 u102 102),(R Z7736 u30 30),Z450⟩,⟨Z1394,(R Z5530 u102 102),Z1394,Z1394⟩,⟨Z2483,(R Z6361 u30 30),Z2483,Z2483⟩,⟨Z3353,(R Z7159 u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z688 78),Z4691,(R (R Z7842 u64 64) u116 116),(R u78 Z688 78)⟩,⟨Z1735,(R Z5693 u102 102),Z1735,Z1735⟩,⟨(R u53 Z2725 53),Z6570,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3589,(R Z7297 u30 30),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3830,(R Z7483 u46 46),(R u65 Z33 65)⟩,⟨(R Z942 u23 23),(R Z5325 u91 91),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u121 Z2126 121),Z5824,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2932 121),(R Z6873 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z249 u14 14),Z4295,(R Z7647 u30 30),(R Z249 u14 14)⟩,⟨(R u57 Z1239 57),(R (R (R Z5444 u91 91) u102 102) u106 106),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2318 u46 46),(R Z6130 u30 30),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7044,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4528 u39 39) u103 103),(R (R Z7762 u30 30) u64 64),(R u4 Z551 4)⟩,⟨Z1476,(R Z5549 u106 106),Z1476,Z1476⟩,⟨Z2499,Z6426,Z2499,Z2499⟩,⟨Z3413,Z7191,Z3413,Z3413⟩⟩,⟨⟨(R u78 Z704 78),(R Z5084 u86 86),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1805,(R (R Z5718 u39 39) u103 103),Z1805,Z1805⟩,⟨(R u117 Z2744 117),Z6642,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3637,(R Z7339 u46 46),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3876,(R Z7510 u116 116),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1002 68),(R Z5362 u102 102),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2196,Z5862,Z2196,Z2196⟩,⟨(R u57 Z2954 57),Z6911,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4352 u91 91),(R Z7672 u64 64),(R u4 Z346 4)⟩,⟨(R Z1310 u30 30),(R (R Z5465 u91 91) u106 106),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2345,Z6210,Z2345,Z2345⟩,⟨Z3237,Z7077,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z590 68),(R Z4586 u106 106),(R (R Z7793 u46 46) u64 64),(R u68 Z590 68)⟩,⟨(R u32 Z1560 32),Z5571,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2560,(R Z6489 u64 64),Z2560,Z2560⟩,⟨Z3470,(R Z7234 u46 46),Z3470,Z3470⟩⟩,⟨⟨(R u79 Z747 79),(R Z5111 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u4 Z1838 4),(R (R Z5737 u39 39) u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2762 53),(R (R Z6700 u46 46) u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3692,(R Z7384 u46 46),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4146 u39 39) u86 86) u103 103),(R Z7545 u64 64),(R u68 Z161 68)⟩,⟨Z1088,Z5383,Z1088,Z1088⟩,⟨Z2224,(R Z5990 u30 30),Z2224,Z2224⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6978 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z387,Z4398,Z7700,Z387⟩,⟨Z1336,(R Z5487 u91 91),Z1336,Z1336⟩,⟨Z2439,Z6302,Z2439,Z2439⟩,⟨Z3304,Z7122,Z3304,Z3304⟩⟩,⟨⟨(R u78 Z634 78),Z4652,(R Z7819 u46 46),(R u78 Z634 78)⟩,⟨(R u1 Z1663 1),(R (R Z5665 u102 102) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z6538 u30 30),Z2659,Z2659⟩,⟨Z3506,(R Z7264 u64 64),Z3506,Z3506⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R (R (R Z5144 u39 39) u86 86) u103 103),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨Z1925,(R Z5767 u106 106),Z1925,Z1925⟩,⟨Z2859,Z6765,Z2859,Z2859⟩,⟨Z3735,(R Z7421 u116 116),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3794,Z7456,(R u1 Z18 1)⟩,⟨Z899,(R Z5174 u86 86),Z899,Z899⟩,⟨(R (R Z2078 u102 102) u103 103),Z5801,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R u57 Z2916 57),(R (R Z6844 u30 30) u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4267 u102 102),(R Z7604 u64 64),(R u1 Z187 1)⟩,⟨Z1182,Z5414,Z1182,Z1182⟩,⟨Z2264,Z6074,Z2264,Z2264⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7028,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z464,(R Z4491 u102 102),(R (R Z7744 u30 30) u46 46),Z464⟩,⟨(R u32 Z1400 32),(R (R Z5534 u39 39) u103 103),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2487,Z6378,Z2487,Z2487⟩,⟨Z3372,(R Z7167 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u78 Z692 78),Z4708,(R Z7847 u64 64),(R u78 Z692 78)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5701 u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u53 Z2729 53),(R Z6600 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3595,(R Z7305 u116 116),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3835,(R (R Z7488 u64 64) u116 116),(R u4 (R u1 Z37 1) 4)⟩,⟨Z970,Z5332,Z970,Z970⟩,⟨Z2150,Z5837,Z2150,Z2150⟩,⟨(R u121 Z2936 121),(R (R Z6880 u46 46) u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z281,Z4311,(R (R Z7651 u30 30) u64 64),Z281⟩,⟨(R u57 Z1248 57),(R (R Z5450 u91 91) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2322,(R Z6154 u46 46),Z2322,Z2322⟩,⟨Z3199,(R Z7052 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4536 u39 39) u103 103),(R (R Z7767 u30 30) u64 64),(R u4 Z560 4)⟩,⟨Z1496,Z5553,Z1496,Z1496⟩,⟨Z2503,(R Z6446 u64 64),Z2503,Z2503⟩,⟨Z3420,(R Z7201 u64 64),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z735 79),(R (R (R Z5090 u86 86) u91 91) u102 102),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R Z1816 u103 103),(R (R Z5723 u39 39) u103 103),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2750 117),Z6654,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3644,(R Z7356 u30 30),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3880,(R Z7520 u116 116),(R u4 Z145 4)⟩,⟨(R u68 Z1013 68),(R (R Z5366 u39 39) u103 103),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2208,(R Z5915 u30 30),Z2208,Z2208⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6931 u64 64),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4366 u91 91),(R Z7678 u46 46),(R u4 Z353 4)⟩,⟨Z1316,(R (R Z5471 u91 91) u106 106),Z1316,Z1316⟩,⟨(R u78 Z2384 78),(R Z6226 u116 116),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3258,(R Z7081 u64 64),Z3258,Z3258⟩⟩,⟨⟨Z619,Z4614,(R Z7799 u46 46),Z619⟩,⟨(R u79 Z1595 79),Z5582,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2581,(R Z6493 u30 30),Z2581,Z2581⟩,⟨Z3477,(R Z7248 u30 30),Z3477,Z3477⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5128 u86 86) u102 102) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u68 Z1857 68),(R (R Z5742 u39 39) u103 103),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2784 117),(R Z6721 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3712,(R Z7390 u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4160 u86 86),(R Z7556 u64 64),(R u68 Z165 68)⟩,⟨(R u87 Z1156 87),Z5389,(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z2233,Z6006,Z2233,Z2233⟩,⟨(R u121 Z3037 121),(R Z6992 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z404 1),Z4413,Z7706,(R u1 Z404 1)⟩,⟨Z1340,(R Z5494 u91 91),Z1340,Z1340⟩,⟨(R Z2448 u103 103),Z6314,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3318,(R Z7131 u30 30),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z639 79),Z4665,(R Z7827 u46 46),(R u79 Z639 79)⟩,⟨(R u65 Z1694 65),(R Z5673 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2665,(R Z6549 u30 30),Z2665,Z2665⟩,⟨Z3534,(R Z7279 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z5149 u86 86) u106 106),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1937,(R Z5773 u106 106),Z1937,Z1937⟩,⟨(R Z2881 u64 64),Z6785,(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3741,(R Z7430 u46 46),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3801,Z7462,(R u65 Z25 65)⟩,⟨Z914,(R Z5186 u86 86),Z914,Z914⟩,⟨(R Z2082 u102 102),Z5810,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u57 Z2921 57),Z6850,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z207 65),Z4284,(R Z7631 u64 64),(R u65 Z207 65)⟩,⟨(R u32 Z1197 32),(R (R Z5421 u91 91) u106 106),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u124 Z2274 124),(R Z6098 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z7032 u46 46) u116 116),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4511 u102 102),(R (R Z7753 u30 30) u64 64),(R Z514 u15 15)⟩,⟨(R u124 Z1436 124),(R (R Z5538 u39 39) u103 103),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2491,(R Z6398 u64 64),Z2491,Z2491⟩,⟨Z3380,(R (R Z7172 u64 64) u116 116),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z696 78),Z4729,(R (R Z7852 u64 64) u116 116),(R u78 Z696 78)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R (R Z5709 u39 39) u103 103) u106 106),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R u53 Z2736 53),(R Z6614 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3615,Z7314,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3841,(R Z7499 u116 116),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z980 4),Z5339,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2159 u46 46),Z5843,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2941 121),Z6890,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),(R (R Z4322 u91 91) u102 102),(R Z7656 u46 46),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u121 Z1270 121),(R (R (R Z5456 u39 39) u91 91) u103 103),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2328,Z6178,Z2328,Z2328⟩,⟨Z3206,Z7057,Z3206,Z3206⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4548 u39 39) u103 103),(R Z7775 u64 64),(R u4 Z566 4)⟩,⟨(R u78 Z1532 78),Z5559,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6454 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3427,Z7210,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z5097 u86 86) u91 91),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R u4 Z1825 4),(R (R Z5727 u39 39) u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2754 53),(R Z6670 u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3651,(R (R Z7361 u30 30) u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3884,(R (R Z7527 u30 30) u46 46),(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),(R (R Z5372 u39 39) u103 103),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2213,Z5962,Z2213,Z2213⟩,⟨(R u121 Z2981 121),(R Z6944 u116 116),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4380 u39 39) u103 103),(R (R Z7683 u46 46) u116 116),(R u68 Z367 68)⟩,⟨Z1322,(R Z5476 u91 91),Z1322,Z1322⟩,⟨Z2402,Z6262,Z2402,Z2402⟩,⟨(R u124 Z3291 124),Z7087,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4626,(R Z7806 u116 116),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1614 32),(R (R (R Z5654 u39 39) u102 102) u103 103),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R Z2608 u116 116),Z6506,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3489,(R Z7252 u30 30),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5134 u86 86) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1871,(R (R Z5748 u39 39) u103 103),Z1871,Z1871⟩,⟨(R u53 Z2808 53),Z6734,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3722,(R Z7396 u64 64),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4170 u86 86),(R (R Z7562 u46 46) u116 116),(R u68 Z169 68)⟩,⟨(R u87 Z1161 87),Z5393,(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z2237,(R Z6022 u116 116),Z2237,Z2237⟩,⟨(R u124 Z3088 124),(R (R Z6999 u30 30) u116 116),(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u65 Z422 65),Z4418,(R Z7727 u46 46),(R u65 Z422 65)⟩,⟨Z1348,(R Z5505 u91 91),Z1348,Z1348⟩,⟨Z2463,Z6330,Z2463,Z2463⟩,⟨Z3325,(R (R Z7135 u30 30) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u78 Z680 78),Z4670,(R Z7833 u46 46),(R u78 Z680 78)⟩,⟨Z1706,(R Z5681 u102 102),Z1706,Z1706⟩,⟨Z2673,(R Z6557 u30 30),Z2673,Z2673⟩,⟨Z3563,Z7284,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5155 u86 86) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2030,(R Z5781 u106 106),Z2030,Z2030⟩,⟨Z2894,(R Z6792 u64 64),Z2894,Z2894⟩,⟨Z3759,Z7438,Z3759,Z3759⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34144 ok34144)
