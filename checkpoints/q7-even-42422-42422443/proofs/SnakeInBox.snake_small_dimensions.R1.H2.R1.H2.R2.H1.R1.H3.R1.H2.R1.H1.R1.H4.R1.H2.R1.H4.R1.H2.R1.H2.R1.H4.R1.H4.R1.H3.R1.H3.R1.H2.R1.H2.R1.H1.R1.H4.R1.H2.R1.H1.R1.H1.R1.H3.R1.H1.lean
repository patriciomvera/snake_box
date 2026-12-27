import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s36045 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440955) (lf 8191183127821809025072) (lf 90117)) (node (lf 24741763391523) (lf 963870381587218476) (lf 24741763391523) (lf 24741763391523)) (node (lf 1035945575395639430) (lf 1022405085873045518) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 893027) (lf 1153025967741452302) (lf 893027) (lf 893027))) (node (node (lf 7379454317793767374980) (lf 3457381) (lf 118759873118296) (lf 7379454317793767374980)) (node (lf 11068532857727317475340) (lf 8043744285419708792884) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 131956429430928) (lf 140752723378208) (lf 131956429430928) (lf 131956429430928)) (node (lf 1085498367919390896) (lf 8191246162823429537812) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 46732801155093) (lf 981883683873701940) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 9298122885732774887482) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332377) (lf 15235252328) (lf 53332287332377) (lf 53332287332377)) (node (lf 140753864687800) (lf 6051252716781923729434) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 12684845197) (lf 981902375437156438) (lf 12684845197) (lf 12684845197)) (node (lf 103916399648923) (lf 139654083772500) (lf 103916399648923) (lf 103916399648923)) (node (lf 123710025212065) (lf 846767998806310924) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326221) (lf 936836690403262496) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1335435) (lf 3293509) (lf 990899681972748336) (lf 1335435)) (node (lf 1368103) (lf 126450682921004) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 1022408384810631188) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 120955809366030) (lf 2056431) (lf 2056431))) (node (node (lf 9887652990688889487364) (lf 3539307) (lf 7674737355146901635140) (lf 9887652990688889487364)) (node (lf 1071961176731336846) (lf 1144016572147777590) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 64327403610181) (lf 1022418281623388198) (lf 64327403610181) (lf 64327403610181)) (node (lf 2056439) (lf 6051252714582900473878) (lf 2056439) (lf 2056439))) (node (node (lf 7896026202252887867526) (lf 1026920779524898870) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93694038668630720082395158) (lf 9298194943326812946490) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 12765696388194831515674) (lf 1022435875957178438) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 141304224522429) (lf 7969786158045244817434) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 990895282853200012) (lf 1080983766262743130) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 17114325179) (lf 1144052858179518550) (lf 17114325179) (lf 17114325179)) (node (lf 9445746397716005191888) (lf 990899679556829196) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3293463) (lf 7674638258362913259556) (lf 3293463) (lf 3293463)))) (node (node (node (lf 188423) (lf 3440975) (lf 7674701319752812838968) (lf 188423)) (node (lf 3825541159) (lf 1080983764853276716) (lf 3825541159) (lf 3825541159)) (node (lf 44535388872717) (lf 103364160151574) (lf 44535388872717) (lf 44535388872717)) (node (lf 8389500973) (lf 6493947549655459119124) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957261) (lf 3187075) (lf 1153035867104346182) (lf 5435957261)) (node (lf 3959873587) (lf 9298140897932261146678) (lf 3959873587) (lf 3959873587)) (node (lf 65427317907479) (lf 936845486160740400) (lf 65427317907479) (lf 65427317907479)) (node (lf 2072821) (lf 846773497035620374) (lf 2072821) (lf 2072821))) (node (node (lf 12416393365) (lf 139650459451399) (lf 12416393365) (lf 12416393365)) (node (lf 7010591510958326464662) (lf 1135024762163740748) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 124809066119256) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249067261) (lf 8191327230915257237530) (lf 17249067261) (lf 17249067261))) (node (node (lf 12819062927) (lf 139653010202720) (lf 12819062927) (lf 12819062927)) (node (lf 97322144410151951708749891) (lf 1144046261780742240) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 64328477483045) (lf 6124994650483552600078) (lf 64328477483045) (lf 64328477483045)) (node (lf 3227941) (lf 7231979450987862016036) (lf 3227941) (lf 3227941)))) (node (node (node (lf 598057) (lf 3342681) (lf 140750240579646) (lf 598057)) (node (lf 3020251171) (lf 8486322028001467220020) (lf 3020251171) (lf 3020251171)) (node (lf 6510223437) (lf 124804905369626) (lf 6510223437) (lf 6510223437)) (node (lf 1974385) (lf 846767999343181844) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 5637505029) (lf 1153043564356943952) (lf 1543675923)) (node (lf 29140480991253) (lf 1008908577555447866) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976533143) (lf 124806918635576) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783927) (lf 7969849206241004863510) (lf 17114783927) (lf 17114783927))) (node (node (lf 1794203) (lf 119855693643860) (lf 1794203) (lf 1794203)) (node (lf 12416639145) (lf 139654889177164) (lf 12416639145) (lf 12416639145)) (node (lf 14967070935) (lf 7674512144379207122956) (lf 14967070935) (lf 14967070935)) (node (lf 3326211) (lf 1153018272367902752) (lf 3326211) (lf 3326211))) (node (node (lf 1297089471455625232) (lf 139653412601861) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 97926681115943860034904068) (lf 1022405085738827788) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 108203214782563297027211302) (lf 846766899428884494) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260721) (lf 7969786164642314584102) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 155659) (lf 3350935) (lf 891816092124102704) (lf 155659)) (node (lf 55528894341157) (lf 1135007169977434156) (lf 55528894341157) (lf 55528894341157)) (node (lf 5973286983) (lf 1022418280012775438) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 1153029266276384782) (lf 909387) (lf 909387))) (node (node (lf 2885787659) (lf 3408231) (lf 122058408001630) (lf 2885787659)) (node (lf 11879669903) (lf 1144034164199866420) (lf 11879669903) (lf 11879669903)) (node (lf 5839167571) (lf 103365099675684) (lf 5839167571) (lf 5839167571)) (node (lf 958547) (lf 990910675210141716) (lf 958547) (lf 958547))) (node (node (lf 12147925139) (lf 1026919680147488820) (lf 12147925139) (lf 12147925139)) (node (lf 9002857885867424759956) (lf 8486484160886587736122) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691792317210304249880) (lf 17181925564) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 2072827) (lf 7969714100451206758426) (lf 2072827) (lf 2072827))) (node (node (lf 12684894357) (lf 1035945571099918422) (lf 12684894357) (lf 12684894357)) (node (lf 9224218816401005428890) (lf 9298140915524447191126) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345490641) (lf 1153018271025725452) (lf 141302345490641) (lf 141302345490641)) (node (lf 3260687) (lf 120957017325600) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597603) (lf 3227975) (lf 990906279042613296) (lf 1597603)) (node (lf 88859811120682653817520134) (lf 117653516222508) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 630859) (lf 124807187431444) (lf 630859) (lf 630859)) (node (lf 1859755) (lf 140747018665998) (lf 1859755) (lf 1859755))) (node (node (lf 1171471) (lf 3457393) (lf 990906280384790596) (lf 1171471)) (node (lf 3288702993) (lf 1026920777310109750) (lf 3288702993) (lf 3288702993)) (node (lf 12544308436063486623764) (lf 1022425978204897318) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2056419) (lf 7969714098252183502870) (lf 2056419) (lf 2056419))) (node (node (lf 3825410071) (lf 1080963975187660854) (lf 3825410071) (lf 3825410071)) (node (lf 101717107957927) (lf 1144052856300470330) (lf 101717107957927) (lf 101717107957927)) (node (lf 122610379350171) (lf 140752723689542) (lf 122610379350171) (lf 122610379350171)) (node (lf 9445872513900345000124) (lf 936852086921494554) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10805797007) (lf 139652607197189) (lf 10805797007) (lf 10805797007)) (node (lf 17114325175) (lf 1144039664308224090) (lf 17114325175) (lf 17114325175)) (node (lf 9445746397715736690848) (lf 1153035863212032012) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3244315) (lf 1153018272636338212) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1237127) (lf 3424597) (lf 8191291218610912624696) (lf 1237127)) (node (lf 7046766629) (lf 1080987063388209196) (lf 7046766629) (lf 7046766629)) (node (lf 12249124496039062568972) (lf 1022435872735952918) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484325) (lf 693635713455046676) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956877) (lf 3416479) (lf 140752253927494) (lf 9731956877)) (node (lf 3959840787) (lf 1144037462869016630) (lf 3959840787) (lf 3959840787)) (node (lf 103367511432038939215151126) (lf 124809335144496) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 1153018271696814102) (lf 16980549813) (lf 16980549813))) (node (node (lf 14564139161) (lf 117656804573260) (lf 14564139161) (lf 14564139161)) (node (lf 9076653869361651826838) (lf 1135026961187029068) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 138553499295962) (lf 17181728988) (lf 138553499295962) (lf 138553499295962)) (node (lf 17249067233) (lf 1153043560733065242) (lf 17249067233) (lf 17249067233))) (node (node (lf 14966513807) (lf 1035953267547095140) (lf 14966513807) (lf 14966513807)) (node (lf 13624729795) (lf 1144052859119042660) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 7674521152677973508110) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211559) (lf 1153029267752779812) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384583) (lf 3473755) (lf 140750643232836) (lf 1384583)) (node (lf 10994520700901422022666) (lf 8043618184630142189620) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 7583965201) (lf 1022413883174158368) (lf 7583965201) (lf 7583965201)) (node (lf 13577312605488510992432) (lf 7674674278363839266836) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10134659219) (lf 126450682658821) (lf 140752254074968) (lf 10134659219)) (node (lf 11363716797751741530132) (lf 1135009369000869946) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8191327264458147414166) (lf 107764756799556) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17249001689) (lf 8191246163922941165590) (lf 17249001689) (lf 17249001689))) (node (node (lf 14698373275) (lf 125351037140999) (lf 14698373275) (lf 14698373275)) (node (lf 833265998702641304) (lf 1008926169741606996) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1843297) (lf 7010438364923710062604) (lf 1843297) (lf 1843297)) (node (lf 3383707) (lf 882808891795603488) (lf 3383707) (lf 3383707))) (node (node (lf 1335331) (lf 1135039056553410672) (lf 1335331) (lf 1335331)) (node (lf 125357547602052) (lf 1022418279878557708) (lf 125357547602052) (lf 125357547602052)) (node (lf 1108016365720846502) (lf 1153012773601722382) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3424565) (lf 828753597881057318) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473729) (lf 999902483181191216) (lf 77978150488493595035746308)) (node (lf 88255274414894044227608580) (lf 963872580610506796) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7047028805) (lf 1022425976594284558) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 8191291195521168441358) (lf 614443) (lf 614443))) (node (node (lf 11476770955) (lf 3228009) (lf 1153030369009254462) (lf 11476770955)) (node (lf 16040583345) (lf 8855464075059188760628) (lf 16040583345) (lf 16040583345)) (node (lf 14698602707) (lf 1022425978070679588) (lf 14698602707) (lf 14698602707)) (node (lf 811091) (lf 140752253517844) (lf 811091) (lf 811091))) (node (node (lf 10256777027746147745798) (lf 139650056749061) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 31339772796951) (lf 8412724206189379584058) (lf 31339772796951) (lf 31339772796951)) (node (lf 14564384921) (lf 1022425980218163268) (lf 14564384921) (lf 14564384921)) (node (lf 2072701) (lf 7231862351899992031258) (lf 2072701) (lf 2072701))) (node (node (lf 14832607393) (lf 139652338728965) (lf 14832607393) (lf 14832607393)) (node (lf 16980091067) (lf 1144037465016500310) (lf 16980091067) (lf 16980091067)) (node (lf 123709890961569) (lf 936852085981970444) (lf 123709890961569) (lf 123709890961569)) (node (lf 3227925) (lf 6494001601647080685604) (lf 3227925) (lf 3227925)))) (node (node (node (lf 303109) (lf 3375437) (lf 972874283515314224) (lf 303109)) (node (lf 127005875314855) (lf 126450682986540) (lf 127005875314855) (lf 127005875314855)) (node (lf 614411) (lf 124809334915092) (lf 614411) (lf 614411)) (node (lf 7584194661) (lf 846759203250028564) (lf 7584194661) (lf 7584194661))) (node (node (lf 1171595) (lf 3359091) (lf 8191327254005001420868) (lf 1171595)) (node (lf 11216124826914660876304) (lf 1026920777310175286) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 52232775721043) (lf 140752723427366) (lf 52232775721043) (lf 52232775721043)) (node (lf 9224480056518695862450) (lf 7231862349700968775702) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5972893717) (lf 102263641767994) (lf 5972893717) (lf 5972893717)) (node (lf 135802505339063) (lf 125351037141068) (lf 135802505339063) (lf 135802505339063)) (node (lf 122610245066955) (lf 120960238510160) (lf 122610245066955) (lf 122610245066955)) (node (lf 141304358953151) (lf 140750106083354) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 12819112087) (lf 1026943867054456839) (lf 12819112087) (lf 12819112087)) (node (lf 4228259873) (lf 9298239996915272777818) (lf 4228259873) (lf 4228259873)) (node (lf 843875) (lf 140752253452300) (lf 843875) (lf 843875)) (node (lf 3211553) (lf 855787294299766820) (lf 3211553) (lf 3211553)))) (node (node (node (lf 335879) (lf 3424599) (lf 140752253812792) (lf 335879)) (node (lf 11342766245) (lf 1135032458745249836) (lf 11342766245) (lf 11342766245)) (node (lf 7449862225) (lf 1022407285701640218) (lf 7449862225) (lf 7449862225)) (node (lf 925807) (lf 7969714097152671875092) (lf 925807) (lf 925807))) (node (node (lf 10805715085) (lf 3539325) (lf 990910679236673616) (lf 10805715085)) (node (lf 12148170899) (lf 1144039661892304950) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 140749300523056) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798647) (lf 891816090379272214) (lf 7986798647) (lf 7986798647))) (node (node (lf 1270046982567772170) (lf 138547525812300) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 31339772813353) (lf 1135030259721961548) (lf 31339772813353) (lf 31339772813353)) (node (lf 6510338135) (lf 17181925480) (lf 6510338135) (lf 6510338135)) (node (lf 141304224686305) (lf 7231862355198526914592) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 999887088542466190) (lf 139653278367749) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 1613893) (lf 1144052859924349040) (lf 1613893) (lf 1613893)) (node (lf 1099008066820260004) (lf 693632414920163342) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3309867) (lf 1153035864822644772) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1384581) (lf 3375457) (lf 140750777450566) (lf 1384581)) (node (lf 12550758563) (lf 1035926877187440692) (lf 12550758563) (lf 12550758563)) (node (lf 62127843418129) (lf 1022421579755667488) (lf 62127843418129) (lf 62127843418129)) (node (lf 141303419363505) (lf 936852086518841364) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403111059) (lf 17046741036) (lf 140752388325470) (lf 10403111059)) (node (lf 101716973740197) (lf 1035930175722389562) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798001593970114710) (lf 124808529936464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17248985273) (lf 1153035863883120662) (lf 17248985273) (lf 17248985273))) (node (node (lf 14698111115) (lf 131950321729620) (lf 14698111115) (lf 14698111115)) (node (lf 32439015923739) (lf 1135026961187029076) (lf 32439015923739) (lf 32439015923739)) (node (lf 53332287299617) (lf 6493974566855176880140) (lf 53332287299617) (lf 53332287299617)) (node (lf 3260681) (lf 140750106132512) (lf 3260681) (lf 3260681))) (node (node (lf 87650737709102135901454371) (lf 139654889250940) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 98531217821732469624815622) (lf 1022425976460066828) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731273498697) (lf 1153018271159943182) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408183) (lf 103365233934374) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 990896383437815856) (lf 1204359)) (node (lf 1026913085091496068) (lf 5637767212) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 13490512069) (lf 140752723230734) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 8191327224318187470862) (lf 2056429) (lf 2056429))) (node (node (lf 7453250302387237781643) (lf 3391851) (lf 999920076306759742) (lf 7453250302387237781643)) (node (lf 855780697633505422) (lf 1144052855897817140) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 14698569875) (lf 124805576458276) (lf 14698569875) (lf 14698569875)) (node (lf 2056437) (lf 6051225692985136201750) (lf 2056437) (lf 2056437))) (node (node (lf 14429659287) (lf 100064618446902) (lf 14429659287) (lf 14429659287)) (node (lf 31339772698647) (lf 1144037463137452090) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 1022439174357893188) (lf 1794139) (lf 1794139)) (node (lf 1711436586065756268) (lf 846767999745835034) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14832607373) (lf 1026940570734198874) (lf 14832607373) (lf 14832607373)) (node (lf 4228341815) (lf 9298194958719975735382) (lf 4228341815) (lf 4228341815)) (node (lf 141302345441489) (lf 140750105968652) (lf 141302345441489) (lf 141302345441489)) (node (lf 3162391) (lf 1153012775078117412) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1351813) (lf 3490125) (lf 1153043562209460272) (lf 1351813)) (node (lf 8486322021408760414342) (lf 1026938369496236076) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698504331) (lf 1022407285433204758) (lf 14698504331) (lf 14698504331)) (node (lf 8389501029) (lf 675621314945531924) (lf 8389501029) (lf 8389501029))) (node (node (lf 3288473615) (lf 3506547) (lf 1153043563551637572) (lf 3288473615)) (node (lf 1466419) (lf 1144031965310795830) (lf 1466419) (lf 1466419)) (node (lf 52232775720983) (lf 124807187660848) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566517) (lf 846767999477399574) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893333) (lf 1026922978682372154) (lf 10268893333) (lf 10268893333)) (node (lf 105015642841255) (lf 981902372551442508) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029675210) (lf 124808529248336) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445881521099734106302) (lf 882790196339834906) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 14966841505) (lf 1080987064797626464) (lf 14966841505) (lf 14966841505)) (node (lf 175926021586976) (lf 1144039664710877280) (lf 175926021586976) (lf 175926021586976)) (node (lf 1892579) (lf 8191020979543525720078) (lf 1892579) (lf 1892579)) (node (lf 3424547) (lf 120958896865316) (lf 3424547) (lf 3424547)))) (node (node (node (lf 335889) (lf 3211609) (lf 891817192441036862) (lf 335889)) (node (lf 12416524453) (lf 139654083772460) (lf 12416524453) (lf 12416524453)) (node (lf 12322920481182422974478) (lf 1022424877887946778) (lf 12322920481182422974478) (lf 12322920481182422974478)) (node (lf 1974511) (lf 1153009475469443092) (lf 1974511) (lf 1974511))) (node (node (lf 14027071633) (lf 8926167047) (lf 999920077514719312) (lf 14027071633)) (node (lf 12550824099) (lf 1144046258962169910) (lf 12550824099) (lf 12550824099)) (node (lf 119311441649815) (lf 1022421581366280248) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023639) (lf 999902481436360726) (lf 2023639) (lf 2023639))) (node (node (lf 10404369013426299748362) (lf 17046757452) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 11511025036863824265240) (lf 1080990361923141708) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101321435) (lf 1152999579327774732) (lf 15101321435) (lf 15101321435)) (node (lf 3195139) (lf 7231916398394055458848) (lf 3195139) (lf 3195139))) (node (node (lf 999903581216882830) (lf 1080990361923141637) (lf 999903581216882830) (lf 999903581216882830)) (node (lf 55531042086981) (lf 1022395190134030348) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892455) (lf 990879888481452046) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 999920074561929252) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1646737) (lf 3514795) (lf 114361826607184) (lf 1646737)) (node (lf 26941055082509) (lf 1008905279020630068) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 1022435873407041568) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057660081) (lf 103364025974804) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14161240211) (lf 819754097288069172) (lf 14161240211) (lf 14161240211)) (node (lf 99517816152213) (lf 8043744288718243676218) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106603545) (lf 15235514556) (lf 48934106603545) (lf 48934106603545)) (node (lf 140753999134904) (lf 999920073622405142) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 14832378011) (lf 17046339589) (lf 14832378011) (lf 14832378011)) (node (lf 11585104749883086422042) (lf 139653009899604) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401054597152) (lf 720652913172807692) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195149) (lf 1153025968949411872) (lf 3195149) (lf 3195149))) (node (node (lf 12013854883) (lf 98961684070444) (lf 12013854883) (lf 12013854883)) (node (lf 963880284776317062) (lf 1022439170599796748) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454227497) (lf 936852086116188174) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277113) (lf 972868785957175334) (lf 3277113) (lf 3277113)))))) (node (node (node (node (node (lf 90119) (lf 3473723) (lf 828759095439196208) (lf 90119)) (node (lf 29140078370853) (lf 981884780365135916) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 1022407284896333838) (lf 1646665) (lf 1646665)) (node (lf 893003) (lf 7305793436785970806798) (lf 893003) (lf 893003))) (node (node (lf 1138699) (lf 3506533) (lf 140751985410136) (lf 1138699)) (node (lf 11068532859376786243596) (lf 8412679166894570913844) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1080987069898621072) (lf 1022408385884373028) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1153054011731607728) (lf 990906277163565076) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 10182836929063844724740) (lf 1008905281637974068) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 134702591025301) (lf 1144031965579231290) (lf 134702591025301) (lf 134702591025301)) (node (lf 103971162662587912732344344) (lf 17181409379) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1024123) (lf 846764701210902554) (lf 1024123) (lf 1024123))) (node (node (lf 14832328845) (lf 981902375571374166) (lf 14832328845) (lf 14832328845)) (node (lf 9224227824150620029098) (lf 139654889177172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025179345) (lf 7231916387398939181068) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162383) (lf 1153035864554209312) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1597579) (lf 3342661) (lf 1153029268558086192) (lf 1597579)) (node (lf 30239321546787) (lf 131948912148524) (lf 30239321546787) (lf 30239321546787)) (node (lf 14564335817) (lf 1022413882368851988) (lf 14564335817) (lf 14564335817)) (node (lf 1958091) (lf 140752253468686) (lf 1958091) (lf 1958091))) (node (node (lf 9887797105876965343236) (lf 3285391) (lf 8191246189211708604484) (lf 9887797105876965343236)) (node (lf 1071961176328683662) (lf 963870381587398710) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 48933972254741) (lf 103365233893414) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 6493974572352735019030) (lf 2023651) (lf 2023651))) (node (node (lf 1253401) (lf 1035927976698888197) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 1144040761672384570) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 104576584825607806998102042) (lf 124809335324742) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104127525053) (lf 990888685379911706) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 990895282450497676) (lf 1080983766396960858) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 17114325179) (lf 8855446081551400173658) (lf 17114325179) (lf 17114325179)) (node (lf 8302034753247350751392) (lf 882782499758440460) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3326231) (lf 7969786163542802956324) (lf 3326231) (lf 3326231)))) (node (node (node (lf 319495) (lf 3457359) (lf 855785091249979448) (lf 319495)) (node (lf 7046766631) (lf 1135026961187029036) (lf 7046766631) (lf 7046766631)) (node (lf 12249124497688531386436) (lf 124807187447830) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7315497005) (lf 846761402273316884) (lf 7315497005) (lf 7315497005))) (node (node (lf 3288604689) (lf 3219847) (lf 990910678565584966) (lf 3288604689)) (node (lf 3691405347) (lf 1144034164334084150) (lf 3691405347) (lf 3691405347)) (node (lf 65426780905495) (lf 1022431476434206768) (lf 65426780905495) (lf 65426780905495)) (node (lf 2007269) (lf 7231916392896497319958) (lf 2007269) (lf 2007269))) (node (node (lf 14563877013) (lf 139650460082234) (lf 14563877013) (lf 14563877013)) (node (lf 9076653869361651925158) (lf 139652338729036) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101305051) (lf 140752723837016) (lf 15101305051) (lf 15101305051)) (node (lf 141304359002353) (lf 972862188887408666) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 14966546575) (lf 139653009899527) (lf 14966546575) (lf 14966546575)) (node (lf 13356277955) (lf 1144052858850607200) (lf 13356277955) (lf 13356277955)) (node (lf 57731139018789) (lf 846759202847375374) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 990896382632509476) (lf 3309861) (lf 3309861)))) (node (node (node (lf 79791760605869320014184452) (lf 3359067) (lf 936856487249707076) (lf 79791760605869320014184452)) (node (lf 3959791659) (lf 8855256909476329340980) (lf 3959791659) (lf 3959791659)) (node (lf 7583965261) (lf 140752723329050) (lf 7583965261) (lf 7583965261)) (node (lf 62129856913489) (lf 6789194534027151147028) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1812111379) (lf 117653515894791) (lf 140751447851088) (lf 1812111379)) (node (lf 31339638464533) (lf 1026922976333365306) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068439) (lf 140752723574840) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 882787997316579350) (lf 16577781975) (lf 16577781975))) (node (node (lf 12550627475) (lf 119852807913479) (lf 12550627475) (lf 12550627475)) (node (lf 12416639129) (lf 1008923970718318676) (lf 12416639129) (lf 12416639129)) (node (lf 17114587355) (lf 5903633720499123699724) (lf 17114587355) (lf 17114587355)) (node (lf 3416479) (lf 7674674284960909033504) (lf 3416479) (lf 3416479))) (node (node (lf 1319065) (lf 139653412601863) (lf 1319065) (lf 1319065)) (node (lf 109964384813188) (lf 1022407284762116108) (lf 109964384813188) (lf 109964384813188)) (node (lf 131407143297191) (lf 1153011674090078222) (lf 131407143297191) (lf 131407143297191)) (node (lf 3309873) (lf 792724800862027814) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 286731) (lf 3375425) (lf 936852088397889584) (lf 286731)) (node (lf 88253503491431971867082756) (lf 139650190983212) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7047028807) (lf 103363623280654) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 990900779202691086) (lf 909355) (lf 909355))) (node (node (lf 1812062219) (lf 3457383) (lf 140752388063326) (lf 1812062219)) (node (lf 12819243175) (lf 8855446060660679245876) (lf 12819243175) (lf 12819243175)) (node (lf 6107603027) (lf 124807187562532) (lf 6107603027) (lf 6107603027)) (node (lf 958515) (lf 1153040261795479572) (lf 958515) (lf 958515))) (node (node (lf 810731505810817156) (lf 1035926877187244037) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 8855419042361449857082) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272279) (lf 1022424880303865918) (lf 15101272279) (lf 15101272279)) (node (lf 2089211) (lf 720660609754202138) (lf 2089211) (lf 2089211))) (node (node (lf 14832378005) (lf 1080981567373705302) (lf 14832378005) (lf 14832378005)) (node (lf 9224227823600260169882) (lf 1144034166481567830) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 141302345490593) (lf 7674674273965792755724) (lf 141302345490593) (lf 141302345490593)) (node (lf 3293455) (lf 140752253616160) (lf 3293455) (lf 3293455)))) (node (node (node (lf 7158066364012550996100) (lf 3260743) (lf 936845486496284720) (lf 7158066364012550996100)) (node (lf 10847144912192706764806) (lf 119852807913516) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 6107537483) (lf 1022424877485293588) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 5903633724897170210836) (lf 1663147) (lf 1663147))) (node (node (lf 1215980696489771014) (lf 3482023) (lf 8191291225207982391364) (lf 1215980696489771014)) (node (lf 7583703085) (lf 1080963973643862070) (lf 7583703085) (lf 7583703085)) (node (lf 12544308434414017740820) (lf 1022431475763118118) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1859795) (lf 720658410730946582) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 139650191630390) (lf 5972893719) (lf 5972893719)) (node (lf 101717107957911) (lf 117653516222540) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 140754334302278) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445872513899808129212) (lf 972880883940524058) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12819112091) (lf 139652607549530) (lf 12819112091) (lf 12819112091)) (node (lf 2089151) (lf 8855473103149164445786) (lf 2089151) (lf 2089151)) (node (lf 9445746396616225063072) (lf 990910674673270796) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3277083) (lf 990893084097576996) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1368199) (lf 3473749) (lf 1153035866164822072) (lf 1368199)) (node (lf 3825606697) (lf 1135030259721961516) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531337228) (lf 124809334931478) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 138554573168868) (lf 6789122476433113088020) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 10805715087) (lf 3441021) (lf 999907975907491910) (lf 10805715087)) (node (lf 12282405043) (lf 8486529194683838267446) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038389123694614) (lf 124806381764656) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16443547829) (lf 7674674279463350894614) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 123154362794060) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 139652607197260) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1826911) (lf 17181925596) (lf 1826911) (lf 1826911)) (node (lf 141304358904033) (lf 140747823972378) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 14966841495) (lf 1035953267681312868) (lf 14966841495) (lf 14966841495)) (node (lf 14161600707) (lf 9298240003512342544486) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 7969669057857863204878) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227943) (lf 990900780679086116) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1646727) (lf 3490139) (lf 972886383780364358) (lf 1646727)) (node (lf 1400995) (lf 1144016572013559860) (lf 1400995) (lf 1400995)) (node (lf 62127843418185) (lf 1022418281220735008) (lf 62127843418185) (lf 62127843418185)) (node (lf 13577312605488510795824) (lf 990893083023835156) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10403094675) (lf 131948911886341) (lf 999917871512141912) (lf 10403094675)) (node (lf 11363716796102272647188) (lf 139650459598906) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9076798002144061571222) (lf 124807724630084) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249001657) (lf 990906277297782806) (lf 17249001657) (lf 17249001657))) (node (node (lf 12550627475) (lf 125353386082388) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 1026940568519524436) (lf 1531963) (lf 1531963)) (node (lf 53332690018385) (lf 6051225687487578062860) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178761) (lf 972880884343177248) (lf 3178761) (lf 3178761))) (node (node (lf 2617548835) (lf 139654083944560) (lf 2617548835) (lf 2617548835)) (node (lf 125357748953220) (lf 103363489062924) (lf 125357748953220) (lf 125357748953220)) (node (lf 1108012517094375590) (lf 846773496498749454) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3473717) (lf 855787294433984550) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1138821) (lf 3522881) (lf 140750106263600) (lf 1138821)) (node (lf 125905424130211) (lf 981886979388424236) (lf 125905424130211) (lf 125905424130211)) (node (lf 5973352521) (lf 1022431474152505358) (lf 5973352521) (lf 5973352521)) (node (lf 109412288176133264657432618) (lf 936826794798612494) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 13624254603) (lf 3309929) (lf 990906279982137406) (lf 13624254603)) (node (lf 16040468623) (lf 1144039661758087220) (lf 16040468623) (lf 16040468623)) (node (lf 14430134467) (lf 1022431475628900388) (lf 14430134467) (lf 14430134467)) (node (lf 811059) (lf 1153043560330412052) (lf 811059) (lf 811059))) (node (node (lf 84023517546404981246148614) (lf 139650057412660) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 34638441930791) (lf 8486511182484352008250) (lf 34638441930791) (lf 34638441930791)) (node (lf 15101272265) (lf 1022431477776384068) (lf 15101272265) (lf 15101272265)) (node (lf 1711436586065756268) (lf 7674584209669826576410) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 12684796045) (lf 139652339130454) (lf 12684796045) (lf 12684796045)) (node (lf 16980091061) (lf 8486529212276024311894) (lf 16980091061) (lf 16980091061)) (node (lf 141302345474257) (lf 972880883000999948) (lf 141302345474257) (lf 141302345474257)) (node (lf 3277077) (lf 846768000416923684) (lf 3277077) (lf 3277077)))) (node (node (node (lf 565253) (lf 3391821) (lf 1153040263674527792) (lf 565253)) (node (lf 12282290339) (lf 17046339628) (lf 12282290339) (lf 12282290339)) (node (lf 6107521091) (lf 124804502716436) (lf 6107521091) (lf 6107521091)) (node (lf 8389533805) (lf 7010438369321756573716) (lf 8389533805) (lf 8389533805))) (node (node (lf 1187857) (lf 3391859) (lf 972885278631592004) (lf 1187857)) (node (lf 16174686377) (lf 139650191228982) (lf 16174686377) (lf 16174686377)) (node (lf 48934106587159) (lf 140754334040102) (lf 48934106587159) (lf 48934106587159)) (node (lf 2007157) (lf 7674584207470803320854) (lf 2007157) (lf 2007157))) (node (node (lf 3825475609) (lf 963872583899070522) (lf 3825475609) (lf 3825475609)) (node (lf 101717107859607) (lf 131948912214092) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066907) (lf 124809335406672) (lf 122610245066907) (lf 122610245066907)) (node (lf 141304358887647) (lf 7231979445490303877146) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14966595735) (lf 1026943869403299936) (lf 14966595735) (lf 14966595735)) (node (lf 3825606689) (lf 1144046261378089050) (lf 3825606689) (lf 3825606689)) (node (lf 811075) (lf 1153043559793541132) (lf 811075) (lf 811075)) (node (lf 3244321) (lf 882808892064038948) (lf 3244321) (lf 3244321)))) (node (node (node (lf 598023) (lf 3473751) (lf 999900279326097464) (lf 598023)) (node (lf 11879653543) (lf 139653278367788) (lf 11879653543) (lf 11879653543)) (node (lf 6376005647) (lf 1022413882771505178) (lf 6376005647) (lf 6376005647)) (node (lf 909415) (lf 990879888884105236) (lf 909415) (lf 909415))) (node (node (lf 11879456909) (lf 3383707) (lf 8191327260602071187536) (lf 11879456909)) (node (lf 12550856883) (lf 9298194941127789690934) (lf 12550856883) (lf 12550856883)) (node (lf 122610110881991) (lf 140754334122032) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986667575) (lf 936852086653059094) (lf 7986667575) (lf 7986667575))) (node (node (lf 1270064574753816586) (lf 17046274053) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 3825655849) (lf 139653009899596) (lf 3825655849) (lf 3825655849)) (node (lf 6376087639) (lf 5903597691702104670220) (lf 6376087639) (lf 6376087639)) (node (lf 17248952545) (lf 738678306798600224) (lf 17248952545) (lf 17248952545))) (node (node (lf 999903581619568790) (lf 139653278638180) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 46734412128323) (lf 16845865059) (lf 46734412128323) (lf 46734412128323)) (node (lf 1062975421309026468) (lf 1153006176531857422) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375405) (lf 990910676283883556) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1646725) (lf 3408225) (lf 972891881338503248) (lf 1646725)) (node (lf 12550758539) (lf 1080962874132234292) (lf 12550758539) (lf 12550758539)) (node (lf 62128917192777) (lf 1022424878290599968) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507191877809) (lf 972880883537870868) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12013723795) (lf 17046011911) (lf 17181671528) (lf 12013723795)) (node (lf 101716973740181) (lf 1080966172667183162) (lf 101716973740181) (lf 101716973740181)) (node (lf 1777753) (lf 118759873077336) (lf 1777753) (lf 1777753)) (node (lf 16443449529) (lf 990910675344359446) (lf 16443449529) (lf 16443449529))) (node (node (lf 14698373275) (lf 131950455947348) (lf 14698373275) (lf 14698373275)) (node (lf 11585104751532957909034) (lf 139652607197268) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1585320401457315920) (lf 7231844329804901122060) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293449) (lf 7231979448788838760480) (lf 3293449) (lf 3293449))) (node (node (lf 11208532131) (lf 139654889177095) (lf 11208532131) (lf 11208532131)) (node (lf 127007083520195) (lf 1022431474018287628) (lf 127007083520195) (lf 127007083520195)) (node (lf 57731273498665) (lf 7674674275065304383502) (lf 57731273498665) (lf 57731273498665)) (node (lf 3424567) (lf 140750106181670) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1153025970023153712) (lf 1335431)) (node (lf 8412526037914533249156) (lf 117653516156972) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14027399367) (lf 140754333843470) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 972855591817641998) (lf 1941707) (lf 1941707))) (node (node (lf 1155085) (lf 3441003) (lf 120959030591550) (lf 1155085)) (node (lf 1071961176731369638) (lf 837769591349788726) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 981902380672499858) (lf 140752723410980) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2007267) (lf 846761402407534614) (lf 2007267) (lf 2007267))) (node (node (lf 12282159251) (lf 963870384875814966) (lf 12282159251) (lf 12282159251)) (node (lf 34638307581975) (lf 8486529196882861523002) (lf 34638307581975) (lf 34638307581975)) (node (lf 12765696389844703002698) (lf 124807723941956) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 208915598835820) (lf 846773497304055834) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 846764701211852940) (lf 1026940570868416602) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 12819325111) (lf 1144040763551432790) (lf 12819325111) (lf 12819325111)) (node (lf 123709622460577) (lf 7231979437793722482700) (lf 123709622460577) (lf 123709622460577)) (node (lf 3211543) (lf 6789194542823244169252) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1613957) (lf 3539277) (lf 140749300367408) (lf 1613957)) (node (lf 1384489) (lf 1135024762163740716) (lf 1384489) (lf 1384489)) (node (lf 119860392116362) (lf 1022408384944848918) (lf 119860392116362) (lf 119860392116362)) (node (lf 7315693645) (lf 1153003977911222292) (lf 7315693645) (lf 7315693645))) (node (node (lf 5435957263) (lf 3539315) (lf 990906280519008326) (lf 5435957263)) (node (lf 3691421747) (lf 8265123229802647207990) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 1022421580829409328) (lf 48934106488855) (lf 48934106488855)) (node (lf 7852564565) (lf 7305658333195195957270) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780631) (lf 1080966174210916410) (lf 10805780631) (lf 10805780631)) (node (lf 100617327796375) (lf 1008923970718318668) (lf 100617327796375) (lf 100617327796375)) (node (lf 9224371956933029675162) (lf 140752723771472) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9445881521099733975230) (lf 8191291202118238208026) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 10403111055) (lf 1080987064931844192) (lf 10403111055) (lf 10403111055)) (node (lf 175925618933792) (lf 9298194964217533874272) (lf 175925618933792) (lf 175925618933792)) (node (lf 1859779) (lf 1153002877996924942) (lf 1859779) (lf 1859779)) (node (lf 3506467) (lf 999902482375884836) (lf 3506467) (lf 3506467)))) (node (node (node (lf 598033) (lf 3227993) (lf 936853188714823742) (lf 598033)) (node (lf 12416589993) (lf 139654889177132) (lf 12416589993) (lf 12416589993)) (node (lf 12322920488879407054862) (lf 1022431474957811738) (lf 12322920488879407054862) (lf 12322920488879407054862)) (node (lf 17114718439) (lf 6493992585651732906004) (lf 17114718439) (lf 17114718439))) (node (node (lf 14027202705) (lf 126452897726469) (lf 120960238551120) (lf 14027202705)) (node (lf 12550824083) (lf 1144052856032034870) (lf 12550824083) (lf 12550824083)) (node (lf 135804250415255) (lf 1022424879901212728) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023607) (lf 140750106050582) (lf 2023607) (lf 2023607))) (node (node (lf 1269907) (lf 117656670355540) (lf 1269907) (lf 1269907)) (node (lf 101717107974313) (lf 139653412601932) (lf 101717107974313) (lf 101717107974313)) (node (lf 15101321431) (lf 5903624713299868942348) (lf 15101321431) (lf 15101321431)) (node (lf 3227907) (lf 7674638256163890004000) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 1080990363466727526) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1022398488668962828) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 65427989127207) (lf 720654012684435470) (lf 65427989127207) (lf 65427989127207)) (node (lf 3506477) (lf 120957285761060) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1384601) (lf 3375461) (lf 140751448539216) (lf 1384601)) (node (lf 11068262641749675245580) (lf 1026919677798547508) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 131956429430984) (lf 124809335013408) (lf 131956429430984) (lf 131956429430984)) (node (lf 141303419117745) (lf 140750106034196) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 7748434236364146507923) (lf 837768495663366196) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447589) (lf 8265105217603160948794) (lf 103916265447589) (lf 103916265447589)) (node (lf 53332287348809) (lf 122058407960670) (lf 53332287348809) (lf 53332287348809)) (node (lf 1153056760913395896) (lf 120956346236950) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 10403094669) (lf 17046741076) (lf 10403094669) (lf 10403094669)) (node (lf 105016045559987) (lf 139653278367828) (lf 105016045559987) (lf 105016045559987)) (node (lf 123710025212121) (lf 1153009474932572172) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244301) (lf 7674728328156437577760) (lf 3244301) (lf 3244301))) (node (node (lf 12013887651) (lf 139650056749100) (lf 12013887651) (lf 12013887651)) (node (lf 1035937878814244998) (lf 124803965845516) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 13282128667113555558440) (lf 103363623321614) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3326265) (lf 140752253665318) (lf 3326265) (lf 3326265)))))) (node (node (node (node (node (lf 155655) (lf 3506491) (lf 1153022671488221232) (lf 155655)) (node (lf 55528357437477) (lf 1008906378532012076) (lf 55528357437477) (lf 55528357437477)) (node (lf 4899528773) (lf 1022408384407977998) (lf 4899528773) (lf 4899528773)) (node (lf 892971) (lf 7674728318260832927758) (lf 892971) (lf 892971))) (node (node (lf 1006739467) (lf 3539301) (lf 122060556173406) (lf 1006739467)) (node (lf 11879669927) (lf 1144031965176578100) (lf 11879669927) (lf 11879669927)) (node (lf 1080987069898621072) (lf 1022413883442593828) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1153054011597390000) (lf 8191291198819703324692) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 10182981044251920580612) (lf 1026919680013271092) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 103915996881045) (lf 8265123232001670463546) (lf 103915996881045) (lf 103915996881045)) (node (lf 12691760790363645214744) (lf 17181728956) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 1007707) (lf 7231844337501482516506) (lf 1007707) (lf 1007707))) (node (node (lf 14832607387) (lf 1008923973335646294) (lf 14832607387) (lf 14832607387)) (node (lf 9224227824150620029082) (lf 8265123247394833252438) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 141302345490649) (lf 7674638245168773726220) (lf 141302345490649) (lf 141302345490649)) (node (lf 3211535) (lf 990910676015448096) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1335443) (lf 3162439) (lf 990900781484392496) (lf 1335443)) (node (lf 10846928731713944436742) (lf 138546787221548) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 972891882211819716) (lf 1022418280415428628) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 1958059) (lf 999877189581914126) (lf 1958059) (lf 1958059))) (node (node (lf 9887797121270329483268) (lf 3375473) (lf 891820485338775620) (lf 9887797121270329483268)) (node (lf 1450033) (lf 981884780365316150) (lf 1450033) (lf 1450033)) (node (lf 64327135043605) (lf 124807187578918) (lf 64327135043605) (lf 64327135043605)) (node (lf 2023635) (lf 6789122477532624715798) (lf 2023635) (lf 2023635))) (node (node (lf 1677910037) (lf 1035927978779656246) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730989123407855638) (lf 9298239979323086733370) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 122610379350227) (lf 1022439174492110918) (lf 122610379350227) (lf 122610379350227)) (node (lf 9445872513900345131228) (lf 1153018271965249562) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 990895282853150860) (lf 1135026961791287386) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1564855) (lf 9298167939321234718810) (lf 1564855) (lf 1564855)) (node (lf 9445746397716005191840) (lf 1153030365653811212) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162395) (lf 990888686051000356) (lf 3162395) (lf 3162395)))) (node (node (node (lf 581639) (lf 3260753) (lf 1153025970560024632) (lf 581639)) (node (lf 3288670245) (lf 139652607197228) (lf 3288670245) (lf 3288670245)) (node (lf 12248998395249496195084) (lf 1022424877619511318) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 16175177957) (lf 7305604288900155785236) (lf 16175177957) (lf 16175177957))) (node (node (lf 5436088337) (lf 3375485) (lf 8191327255104513048646) (lf 5436088337)) (node (lf 3691405331) (lf 8412724203990356328502) (lf 3691405331) (lf 3691405331)) (node (lf 103367511432038939215151174) (lf 1022435874480783408) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007221) (lf 7674638250666331865110) (lf 2007221) (lf 2007221))) (node (node (lf 12416458905) (lf 117653516156933) (lf 12416458905) (lf 12416458905)) (node (lf 9076653869361651925142) (lf 1008926169741606988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16980353243) (lf 124809469722718) (lf 16980353243) (lf 16980353243)) (node (lf 141304359002337) (lf 1153040262198132762) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 14966841499) (lf 139653010219104) (lf 14966841499) (lf 14966841499)) (node (lf 13624713411) (lf 1144040764490956900) (lf 13624713411) (lf 13624713411)) (node (lf 64328208785445) (lf 7231799294908138962958) (lf 64328208785445) (lf 64328208785445)) (node (lf 3326245) (lf 7674728330355460833316) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1187975) (lf 3391835) (lf 120959433932868) (lf 1187975)) (node (lf 3959775267) (lf 1144014372990271540) (lf 3959775267) (lf 3959775267)) (node (lf 7584096337) (lf 1022407286104293408) (lf 7584096337) (lf 7584096337)) (node (lf 62129454063665) (lf 990888684977258516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5570207763) (lf 117656804573228) (lf 999920078051590232) (lf 5570207763)) (node (lf 11363446580124630417428) (lf 1035930175722324026) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 135804116066455) (lf 104466221916222) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577781943) (lf 7674737329858134196246) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627467) (lf 123154228576340) (lf 12550627467) (lf 12550627467)) (node (lf 12416622761) (lf 1080981565829988436) (lf 12416622761) (lf 12416622761)) (node (lf 17114587351) (lf 6493929530858903093260) (lf 17114587351) (lf 17114587351)) (node (lf 3514795) (lf 990893083829141536) (lf 3514795) (lf 3514795))) (node (node (lf 1319057) (lf 139653412872294) (lf 1319057) (lf 1319057)) (node (lf 1026930679425286276) (lf 1022408384273760268) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805189808295) (lf 846767998940528654) (lf 135805189808295) (lf 135805189808295)) (node (lf 3375413) (lf 1153018272770555942) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 548875) (lf 3408193) (lf 972880885416919088) (lf 548875)) (node (lf 88255274378863047984037892) (lf 102259682132012) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5436416069) (lf 124807187382286) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 1153030365788028942) (lf 811083) (lf 811083))) (node (node (lf 9597722763) (lf 3178857) (lf 17181409384) (lf 9597722763)) (node (lf 11879637135) (lf 1144037462734798900) (lf 11879637135) (lf 11879637135)) (node (lf 6107619411) (lf 1022421580024102948) (lf 6107619411) (lf 6107619411)) (node (lf 974947) (lf 999920073488187412) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 1035926879268028468) (lf 1237015) (lf 1237015)) (node (lf 9002857884217955877012) (lf 9298140900131284402234) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123709622509721) (lf 138003474792510) (lf 123709622509721) (lf 123709622509721)) (node (lf 2056411) (lf 1153009475872096282) (lf 2056411) (lf 2056411))) (node (node (lf 12684894349) (lf 1135024762768031830) (lf 12684894349) (lf 12684894349)) (node (lf 12685107381) (lf 8855446079352376918102) (lf 12685107381) (lf 12685107381)) (node (lf 123709890961617) (lf 855787292689154060) (lf 123709890961617) (lf 123709890961617)) (node (lf 3178773) (lf 1153043561135718432) (lf 3178773) (lf 3178773)))) (node (node (node (lf 106501) (lf 3293511) (lf 1153035865627951152) (lf 106501)) (node (lf 12282306727) (lf 123151745450028) (lf 12282306727) (lf 12282306727)) (node (lf 614467) (lf 1022431474555158548) (lf 614467) (lf 614467)) (node (lf 9224444023323630321834) (lf 6051207677487115059220) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 9731956875) (lf 3506545) (lf 936856481612562500) (lf 9731956875)) (node (lf 7583703081) (lf 139650191163446) (lf 7583703081) (lf 7583703081)) (node (lf 12544308436063486509076) (lf 1022435873809694758) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1859763) (lf 1153009475603660822) (lf 1859763) (lf 1859763))) (node (node (lf 2214797333) (lf 139650191646774) (lf 2214797333) (lf 2214797333)) (node (lf 105015777091751) (lf 119852807913548) (lf 105015777091751) (lf 105015777091751)) (node (lf 121510733439131) (lf 972891875365814352) (lf 121510733439131) (lf 121510733439131)) (node (lf 9335178535360133824700) (lf 120958896783386) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14966595739) (lf 139652607197191) (lf 14966595739) (lf 14966595739)) (node (lf 4228325425) (lf 9298194960918998990938) (lf 4228325425) (lf 4228325425)) (node (lf 1859683) (lf 1153040261258608652) (lf 1859683) (lf 1859683)) (node (lf 3293467) (lf 828752498369429540) (lf 3293467) (lf 3293467)))) (node (node (node (lf 1630343) (lf 3490133) (lf 999920075904106552) (lf 1630343)) (node (lf 7046832169) (lf 139653009899564) (lf 7046832169) (lf 7046832169)) (node (lf 6376005703) (lf 1022439171270885398) (lf 6376005703) (lf 6376005703)) (node (lf 1957999) (lf 846764700808249364) (lf 1957999) (lf 1957999))) (node (node (lf 11879456911) (lf 3473789) (lf 1153043563685855302) (lf 11879456911)) (node (lf 12550840499) (lf 8855464076158700388406) (lf 12550840499) (lf 12550840499)) (node (lf 122610110882003) (lf 140749300326448) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023543) (lf 990893083158052886) (lf 2023543) (lf 2023543))) (node (node (lf 50031738707987) (lf 125351037075463) (lf 50031738707987) (lf 50031738707987)) (node (lf 1515577) (lf 1026943867054456908) (lf 1515577) (lf 1515577)) (node (lf 53332690034775) (lf 124809468772446) (lf 53332690034775) (lf 53332690034775)) (node (lf 17249050865) (lf 6125057710773940551712) (lf 17249050865) (lf 17249050865))) (node (node (lf 14966841487) (lf 1080989263820882020) (lf 14966841487) (lf 14966841487)) (node (lf 14161633475) (lf 1144046262183395430) (lf 14161633475) (lf 14161633475)) (node (lf 134705543946405) (lf 8191029986742780477454) (lf 134705543946405) (lf 134705543946405)) (node (lf 3309863) (lf 990906278237306916) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1187973) (lf 3539291) (lf 120959568150598) (lf 1187973)) (node (lf 1532075) (lf 963869282075770932) (lf 1532075) (lf 1532075)) (node (lf 62128917192781) (lf 103364831240224) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577312604388730732592) (lf 828743702276407316) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12013707411) (lf 131948911886343) (lf 1153043564893814872) (lf 12013707411)) (node (lf 11363716797751741415444) (lf 981886979388637242) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9076770979996205891734) (lf 108864268427334) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577667257) (lf 8191291199919214952470) (lf 16577667257) (lf 16577667257))) (node (node (lf 14698111123) (lf 126450682986501) (lf 14698111123) (lf 14698111123)) (node (lf 34638576115755) (lf 1035947767908483156) (lf 34638576115755) (lf 34638576115755)) (node (lf 53332690018337) (lf 846761401736445964) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211529) (lf 120958896832544) (lf 3211529) (lf 3211529))) (node (node (lf 2885984291) (lf 139654083960944) (lf 2885984291) (lf 2885984291)) (node (lf 1630279) (lf 124807187365900) (lf 1630279) (lf 1630279)) (node (lf 9076870067985174806694) (lf 7674638246268285353998) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506485) (lf 936852087726800934) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 1204357) (lf 3547567) (lf 7231979457584931782704) (lf 1204357)) (node (lf 125906229436579) (lf 1035930175722176556) (lf 125906229436579) (lf 125906229436579)) (node (lf 7047094345) (lf 124809334865934) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 1153035863346249742) (lf 1958125) (lf 1958125))) (node (node (lf 10403045515) (lf 3342697) (lf 1153035866567475262) (lf 10403045515)) (node (lf 12819193999) (lf 1144040761269731380) (lf 12819193999) (lf 12819193999)) (node (lf 14430134419) (lf 1022435873675477028) (lf 14430134419) (lf 14430134419)) (node (lf 111830139851395718072385586) (lf 140747421319188) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10256777044238889312262) (lf 139650056749063) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 34638441930775) (lf 8855446063959214129210) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272217) (lf 1022435875822960708) (lf 15101272217) (lf 15101272217)) (node (lf 208915598884980) (lf 7969732114849716273178) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 14832279693) (lf 1008926172224684122) (lf 14832279693) (lf 14832279693)) (node (lf 138551150198964) (lf 8855464093750886432854) (lf 138551150198964) (lf 138551150198964)) (node (lf 123709890896033) (lf 120958896668684) (lf 123709890896033) (lf 123709890896033)) (node (lf 3293461) (lf 7674593222366639472676) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1155205) (lf 3440973) (lf 999920075367235632) (lf 1155205)) (node (lf 15503515811) (lf 981902372551442476) (lf 15503515811) (lf 15503515811)) (node (lf 6107521035) (lf 140752723279892) (lf 6107521035) (lf 6107521035)) (node (lf 7584194637) (lf 7969669061156398088212) (lf 7584194637) (lf 7584194637))) (node (node (lf 1140973581) (lf 3424627) (lf 120959433244740) (lf 1140973581)) (node (lf 16174686353) (lf 8412679167994082541622) (lf 16174686353) (lf 16174686353)) (node (lf 52232775721031) (lf 1022418282294476848) (lf 52232775721031) (lf 52232775721031)) (node (lf 8389566565) (lf 7969732112650693017622) (lf 8389566565) (lf 8389566565))) (node (node (lf 5972959257) (lf 981886982408585274) (lf 5972959257) (lf 5972959257)) (node (lf 135802102669479) (lf 138546787287116) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245001371) (lf 120960238706768) (lf 122610245001371) (lf 122610245001371)) (node (lf 141304358756543) (lf 7969849208440028119066) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 12819112079) (lf 1035951066443415557) (lf 12819112079) (lf 12819112079)) (node (lf 175926021652528) (lf 1144052858447954010) (lf 175926021652528) (lf 175926021652528)) (node (lf 811043) (lf 140746884448268) (lf 811043) (lf 811043)) (node (lf 3277089) (lf 936852087592583204) (lf 3277089) (lf 3277089)))) (node (node (node (lf 204805) (lf 3490135) (lf 1153043562746331192) (lf 204805)) (node (lf 12416524455) (lf 1135033558256893996) (lf 12416524455) (lf 12416524455)) (node (lf 6375923727) (lf 103364428587034) (lf 6375923727) (lf 6375923727)) (node (lf 16175194343) (lf 8191075026037589147668) (lf 16175194343) (lf 16175194343))) (node (node (lf 14026940557) (lf 98965106622469) (lf 972891875701358672) (lf 14026940557)) (node (lf 12282388643) (lf 1144040761403949110) (lf 12282388643) (lf 12282388643)) (node (lf 135804653084887) (lf 103366441852984) (lf 135804653084887) (lf 135804653084887)) (node (lf 2089207) (lf 972880883672088598) (lf 2089207) (lf 2089207))) (node (node (lf 1270064576834265106) (lf 17046741068) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 3825655833) (lf 1080989262411497548) (lf 3825655833) (lf 3825655833)) (node (lf 123710025195735) (lf 846754804666581004) (lf 123710025195735) (lf 123710025195735)) (node (lf 1157564759124345056) (lf 1153011675298037792) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 999903581619568782) (lf 139653278367751) (lf 999903581619568782) (lf 999903581619568782)) (node (lf 55531042021443) (lf 15235252347) (lf 55531042021443) (lf 55531042021443)) (node (lf 1099004218327990436) (lf 6493974567954688507918) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391789) (lf 8191327236412815376420) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1253521) (lf 3473761) (lf 120960239239248) (lf 1253521)) (node (lf 26941055131661) (lf 139650056945716) (lf 26941055131661) (lf 26941055131661)) (node (lf 101553901350691461164236816) (lf 1022425977802244128) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 141303419347153) (lf 120958896734228) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14161207443) (lf 17046757420) (lf 140752387375198) (lf 14161207443)) (node (lf 103915996995749) (lf 1135009369000935482) (lf 103915996995749) (lf 103915996995749)) (node (lf 53332287348821) (lf 124809066807384) (lf 53332287348821) (lf 53332287348821)) (node (lf 17248755897) (lf 972859989864153110) (lf 17248755897) (lf 17248755897))) (node (node (lf 10805797013) (lf 138547391594580) (lf 10805797013) (lf 10805797013)) (node (lf 11585104751532957909018) (lf 1080987063388209236) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1585320401457315872) (lf 7674566187574735667212) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326217) (lf 7674701306558673305632) (lf 3326217) (lf 3326217))) (node (node (lf 11476967587) (lf 139654889267324) (lf 11476967587) (lf 11476967587)) (node (lf 127008023060679) (lf 1022435872064864268) (lf 127008023060679) (lf 127008023060679)) (node (lf 62129454243913) (lf 1153022669206519822) (lf 62129454243913) (lf 62129454243913)) (node (lf 3178809) (lf 7674701309857208188966) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597575) (lf 3227973) (lf 7674728336952530599984) (lf 1597575)) (node (lf 1026919682161262724) (lf 119852807847980) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14564270279) (lf 1022405086275698708) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 1153040261392826382) (lf 1941675) (lf 1941675))) (node (node (lf 42334217674763) (lf 3457387) (lf 140752253861950) (lf 42334217674763)) (node (lf 1071953479747289230) (lf 837769591886659638) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 48933972369477) (lf 140754334023716) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007251) (lf 7231817313704694988822) (lf 2007251) (lf 2007251))) (node (node (lf 14429642899) (lf 981884783385329718) (lf 14429642899) (lf 14429642899)) (node (lf 65425170161703) (lf 1144039662160740410) (lf 65425170161703) (lf 65425170161703)) (node (lf 12765696389844703002650) (lf 140752723673156) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 141304224719037) (lf 7231916395095520575514) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 990879889287708812) (lf 1035947767908483077) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 12819325111) (lf 9298239994716249522262) (lf 12819325111) (lf 12819325111)) (node (lf 141302345441441) (lf 7674701295563557027852) (lf 141302345441441) (lf 141302345441441)) (node (lf 3227927) (lf 846773497975144484) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1105927) (lf 3359055) (lf 103366441893944) (lf 1105927)) (node (lf 2751782949) (lf 139652338729004) (lf 2751782949) (lf 2751782949)) (node (lf 44535388921869) (lf 1022413882503069718) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315693613) (lf 5903651739295679725588) (lf 7315693613) (lf 7315693613))) (node (node (lf 2214731789) (lf 3252619) (lf 8191291226307494019142) (lf 2214731789)) (node (lf 3959857203) (lf 8412697182392592056374) (lf 3959857203) (lf 3959857203)) (node (lf 52232641470487) (lf 1022424879364341808) (lf 52232641470487) (lf 52232641470487)) (node (lf 7852564533) (lf 7674593214670058078230) (lf 7852564533) (lf 7852564533))) (node (node (lf 12416393367) (lf 1135009369739460666) (lf 12416393367) (lf 12416393367)) (node (lf 105015642742935) (lf 1035945568885194828) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956933029609626) (lf 124809335472216) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445881521099197104318) (lf 936833391868379162) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 12819062935) (lf 1135030260326170720) (lf 12819062935) (lf 12819062935)) (node (lf 1597507) (lf 1144040764222521440) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 5682272792713718054926) (lf 1859747) (lf 1859747)) (node (lf 3178789) (lf 103365099716644) (lf 3178789) (lf 3178789)))) (node (node (node (lf 335897) (lf 3277145) (lf 972881985733853246) (lf 335897)) (node (lf 828759099802173604) (lf 819754093865517108) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 12322920488879004368910) (lf 1022435873004388378) (lf 12322920488879004368910) (lf 12322920488879004368910)) (node (lf 1958119) (lf 846766899831537684) (lf 1958119) (lf 1958119))) (node (node (lf 7674638256168252850316) (lf 131950455947269) (lf 140752254009424) (lf 7674638256168252850316)) (node (lf 6863008549520194945170) (lf 963872580610654266) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 122609976631447) (lf 1022425979412856888) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114783975) (lf 7231979443291280621590) (lf 17114783975) (lf 17114783975))) (node (node (lf 1269899) (lf 117653516222471) (lf 1269899) (lf 1269899)) (node (lf 101717107974297) (lf 1135039055815114828) (lf 101717107974297) (lf 101717107974297)) (node (lf 17114603743) (lf 6051198665889813790732) (lf 17114603743) (lf 17114603743)) (node (lf 3260675) (lf 990888685782564896) (lf 3260675) (lf 3260675))) (node (node (lf 6509830169) (lf 1135033558256893957) (lf 6509830169) (lf 6509830169)) (node (lf 97926681079912863791333380) (lf 1022399588180606988) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 1153009475066789902) (lf 57731273252903) (lf 57731273252903)) (node (lf 3522861) (lf 140752253648932) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1646745) (lf 3391845) (lf 120960776110168) (lf 1646745)) (node (lf 11068532859376786292772) (lf 1035926877187506228) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 123159329702032) (lf 1022439171941974048) (lf 123159329702032) (lf 123159329702032)) (node (lf 1153054011731837136) (lf 990896381558767636) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1220629) (lf 98961684070407) (lf 1220629) (lf 1220629)) (node (lf 103916265447573) (lf 8486466146488078221370) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287348761) (lf 124809469460574) (lf 53332287348761) (lf 53332287348761)) (node (lf 135256306548920) (lf 140752253534230) (lf 135256306548920) (lf 135256306548920))) (node (node (lf 12684845205) (lf 17046339591) (lf 12684845205) (lf 12684845205)) (node (lf 105016045559963) (lf 139653412601940) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212113) (lf 846766899294666764) (lf 123710025212113) (lf 123710025212113)) (node (lf 3260685) (lf 990899680899006496) (lf 3260685) (lf 3260685))) (node (node (lf 8338730055520019054755) (lf 837769590141796396) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486466154191170060422) (lf 140752723214348) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282160193960348811304) (lf 140750105985038) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3359035) (lf 7674674293757002055728) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 548871) (lf 3522875) (lf 882808892869345328) (lf 548871)) (node (lf 55528894308389) (lf 1080963973643681836) (lf 55528894308389) (lf 55528894308389)) (node (lf 5436416071) (lf 1022413881966198798) (lf 5436416071) (lf 5436416071)) (node (lf 909411) (lf 8191237152325639897102) (lf 909411) (lf 909411))) (node (node (lf 1812045835) (lf 3359079) (lf 17181671612) (lf 1812045835)) (node (lf 12819243179) (lf 8265123228703135580212) (lf 12819243179) (lf 12819243179)) (node (lf 1728595) (lf 1022418281489170468) (lf 1728595) (lf 1728595)) (node (lf 958563) (lf 1153035863748902932) (lf 958563) (lf 958563))) (node (node (lf 83418980840614172431630340) (lf 1026919677798285319) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002857885867424759972) (lf 8412697184591615311930) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691792317210438467608) (lf 17181409403) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1007675) (lf 7305631313796454940698) (lf 1007675) (lf 1007675))) (node (node (lf 10805747853) (lf 1026938371845161046) (lf 10805747853) (lf 10805747853)) (node (lf 9224227824150619963546) (lf 8855419057754612645974) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 123710025179297) (lf 990888684440387596) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244303) (lf 1153040262600785952) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1597587) (lf 3211591) (lf 1153030368069730352) (lf 1597587)) (node (lf 10847144904496058220550) (lf 17046274092) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1663051) (lf 103364025933844) (lf 1663051) (lf 1663051)) (node (lf 1859787) (lf 1153043559927758862) (lf 1859787) (lf 1859787))) (node (node (lf 79174300680324) (lf 3408241) (lf 7969930296323065118788) (lf 79174300680324)) (node (lf 3288703017) (lf 1008906378532192310) (lf 3288703017) (lf 3288703017)) (node (lf 12544308436063486623812) (lf 1022424878693253158) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 2023603) (lf 7231844335302459260950) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 1035927978913873974) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091763) (lf 1144046259230605370) (lf 105015777091763) (lf 105015777091763)) (node (lf 122610379350219) (lf 124807858159686) (lf 122610379350219) (lf 122610379350219)) (node (lf 9445872513900345131196) (lf 882808891392950298) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 10805797015) (lf 1135026961925505114) (lf 10805797015) (lf 10805797015)) (node (lf 17114325175) (lf 1144037465284935770) (lf 17114325175) (lf 17114325175)) (node (lf 9445746397716005126304) (lf 990906276626694156) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3195163) (lf 792723701350400036) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1171591) (lf 3375445) (lf 990906279579484216) (lf 1171591)) (node (lf 3825541157) (lf 1026943867054456876) (lf 3825541157) (lf 3825541157)) (node (lf 12249124497688531386380) (lf 1022425977131155478) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 16980517101) (lf 7969687075554907602964) (lf 16980517101) (lf 16980517101))) (node (node (lf 5436219409) (lf 3391869) (lf 999920076843630662) (lf 5436219409)) (node (lf 3959840803) (lf 9298167919530025418806) (lf 3959840803) (lf 3959840803)) (node (lf 103366625961301253300994070) (lf 120958091026480) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 16980549861) (lf 990888685111476246) (lf 16980549861) (lf 16980549861))) (node (node (lf 14563942553) (lf 117653516156935) (lf 14563942553) (lf 14563942553)) (node (lf 9076626847213796245654) (lf 1080983764853276748) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 16980386013) (lf 15235514472) (lf 16980386013) (lf 16980386013)) (node (lf 17249067249) (lf 140752253567002) (lf 17249067249) (lf 17249067249))) (node (node (lf 12819030159) (lf 1035953265466703877) (lf 12819030159) (lf 12819030159)) (node (lf 14161584323) (lf 1144046262049177700) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 7305586271203111387150) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3162407) (lf 882795693897973796) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1253511) (lf 3440987) (lf 999906882033008708) (lf 1253511)) (node (lf 3959775243) (lf 837768492375031860) (lf 3959775243) (lf 3959775243)) (node (lf 6510223377) (lf 1022408385615937568) (lf 6510223377) (lf 6510223377)) (node (lf 13577312605488510992464) (lf 1153018271562596372) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1812127763) (lf 123151745122309) (lf 120960775422040) (lf 1812127763)) (node (lf 11363716797751741530148) (lf 1080966172667117626) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9076798002144061571270) (lf 124807321976894) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577650871) (lf 990900779739562006) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111115) (lf 123154362794068) (lf 14698111115) (lf 14698111115)) (node (lf 12416622745) (lf 139652338729044) (lf 12416622745) (lf 12416622745)) (node (lf 1144037465621479638) (lf 846759202713157644) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3547567) (lf 1153022670414479392) (lf 3547567) (lf 3547567))) (node (node (lf 1843361) (lf 1135039056419192944) (lf 1843361) (lf 1843361)) (node (lf 1026930679425286276) (lf 1022413881831981068) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1108016365720846534) (lf 8191102044336818536462) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391797) (lf 7674674288259443916838) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548883) (lf 3440961) (lf 120958896963632) (lf 548883)) (node (lf 88255274414891845003001860) (lf 102260219002924) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5973286981) (lf 1022424877082640398) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 990906276760911886) (lf 811051) (lf 811051))) (node (node (lf 10403029131) (lf 3211625) (lf 7674728344649111994430) (lf 10403029131)) (node (lf 12819243151) (lf 8486529193584326639668) (lf 12819243151) (lf 12819243151)) (node (lf 6107586627) (lf 1022424878559035428) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 120956212019220) (lf 974931) (lf 974931))) (node (node (lf 10256632912558071889926) (lf 1035926879402246196) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1499191) (lf 1144034164602519610) (lf 1499191) (lf 1499191)) (node (lf 14564384969) (lf 124807321288766) (lf 14564384969) (lf 14564384969)) (node (lf 2056379) (lf 6493992588950267789338) (lf 2056379) (lf 2056379))) (node (node (lf 14832377997) (lf 1135024762902249558) (lf 14832377997) (lf 14832377997)) (node (lf 139100906021045) (lf 9298167937122211463254) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345474265) (lf 882808890453426188) (lf 141302345474265) (lf 141302345474265)) (node (lf 3195157) (lf 140748226625568) (lf 3195157) (lf 3195157)))) (node (node (node (lf 172037) (lf 3342663) (lf 990910677089189936) (lf 172037)) (node (lf 15503532199) (lf 125351037141036) (lf 15503532199) (lf 15503532199)) (node (lf 745547) (lf 1022435872601735188) (lf 745547) (lf 745547)) (node (lf 1941613) (lf 6789077440436839301140) (lf 1941613) (lf 1941613))) (node (node (lf 1187983) (lf 3539313) (lf 1153035866970128452) (lf 1187983)) (node (lf 7583703057) (lf 981884780365381686) (lf 7583703057) (lf 7583703057)) (node (lf 1761367) (lf 124805710676006) (lf 1761367) (lf 1761367)) (node (lf 1728691) (lf 7010501420816051503126) (lf 1728691) (lf 1728691))) (node (node (lf 3825410069) (lf 102263641702458) (lf 3825410069) (lf 3825410069)) (node (lf 105015777091735) (lf 123151745450060) (lf 105015777091735) (lf 105015777091735)) (node (lf 121510733373595) (lf 1022435876628267088) (lf 121510733373595) (lf 121510733373595)) (node (lf 141304358953183) (lf 103364428627994) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 10805764239) (lf 139652607565914) (lf 10805764239) (lf 10805764239)) (node (lf 4228325409) (lf 1144040763819868250) (lf 4228325409) (lf 4228325409)) (node (lf 827491) (lf 120955675148300) (lf 827491) (lf 827491)) (node (lf 3178785) (lf 1153022670682914852) (lf 3178785) (lf 3178785)))) (node (node (node (lf 204807) (lf 3539285) (lf 120958627938360) (lf 204807)) (node (lf 7046897705) (lf 1080989262411497516) (lf 7046897705) (lf 7046897705)) (node (lf 5436399631) (lf 124804636934166) (lf 5436399631) (lf 5436399631)) (node (lf 7584211047) (lf 7674566191972782178324) (lf 7584211047) (lf 7584211047))) (node (node (lf 14026940559) (lf 3506557) (lf 140750776762438) (lf 14026940559)) (node (lf 12148170915) (lf 9298185933928534933558) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 140752723509296) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986798679) (lf 882808891124514838) (lf 7986798679) (lf 7986798679))) (node (node (lf 50031738707979) (lf 126450682920965) (lf 50031738707979) (lf 50031738707979)) (node (lf 3825655861) (lf 1080987063388209228) (lf 3825655861) (lf 3825655861)) (node (lf 6510338139) (lf 17181728872) (lf 6510338139) (lf 6510338139)) (node (lf 17249050849) (lf 6493992592248802672672) (lf 17249050849) (lf 17249050849))) (node (node (lf 855771900466610318) (lf 1080989263955099748) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 8338874188302428700867) (lf 1144052859253260390) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099008066820260036) (lf 1153003977508569102) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3326247) (lf 936838889426518052) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1253509) (lf 3318163) (lf 999907981544636486) (lf 1253509)) (node (lf 1400971) (lf 1008905279020564532) (lf 1400971) (lf 1400971)) (node (lf 53331750395921) (lf 124807187529760) (lf 53331750395921) (lf 53331750395921)) (node (lf 141303419363537) (lf 855787293226024980) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14161191059) (lf 17046011909) (lf 122060555485278) (lf 14161191059)) (node (lf 103916265447603) (lf 1008908577555513402) (lf 103916265447603) (lf 103916265447603)) (node (lf 9076798002144061472918) (lf 114361826566224) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17248985305) (lf 936831192845123606) (lf 17248985305) (lf 17248985305))) (node (node (lf 12550627467) (lf 126452897726548) (lf 12550627467) (lf 12550627467)) (node (lf 34638576050203) (lf 1080983764853276756) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332689952801) (lf 7674539165976971395084) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227913) (lf 103364831281184) (lf 3227913) (lf 3227913))) (node (node (lf 3422904355) (lf 139654889177093) (lf 3422904355) (lf 3422904355)) (node (lf 6912925767) (lf 1022424876948422668) (lf 6912925767) (lf 6912925767)) (node (lf 62129454243941) (lf 990888684574605326) (lf 62129454243941) (lf 62129454243941)) (node (lf 3522869) (lf 972880884745830438) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 1138823) (lf 3490115) (lf 7674701315354766327856) (lf 1138823)) (node (lf 810740302977712260) (lf 139650459451436) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047159881) (lf 124804100063246) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 990910674807488526) (lf 1941731) (lf 1941731))) (node (node (lf 13624270987) (lf 3359083) (lf 1153040264614051902) (lf 13624270987)) (node (lf 12819161231) (lf 1144046258827952180) (lf 12819161231) (lf 12819161231)) (node (lf 14698569923) (lf 124809335046180) (lf 14698569923) (lf 14698569923)) (node (lf 2023669) (lf 5903651740395191353366) (lf 2023669) (lf 2023669))) (node (node (lf 12282175639) (lf 139650057429044) (lf 12282175639) (lf 12282175639)) (node (lf 65425170178103) (lf 9298167921729048674362) (lf 65425170178103) (lf 65425170178103)) (node (lf 1008925627905540248) (lf 124809335308356) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 208915598884972) (lf 990882088310046746) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 14832607381) (lf 1008926172358901850) (lf 14832607381) (lf 14832607381)) (node (lf 1564735) (lf 1144039664039788630) (lf 1564735) (lf 1564735)) (node (lf 141302345474209) (lf 999902480765272076) (lf 141302345474209) (lf 141302345474209)) (node (lf 3326229) (lf 747687705076613156) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1220741) (lf 3457357) (lf 140752253747248) (lf 1220741)) (node (lf 15503646887) (lf 1008923970718318636) (lf 15503646887) (lf 15503646887)) (node (lf 14698504387) (lf 1022405086409916438) (lf 14698504387) (lf 14698504387)) (node (lf 7584194605) (lf 990874391325884436) (lf 7584194605) (lf 7584194605))) (node (node (lf 2214731791) (lf 3473779) (lf 140752253911108) (lf 2214731791)) (node (lf 131953274978448) (lf 9298122883533751631926) (lf 131953274978448) (lf 131953274978448)) (node (lf 65427317923927) (lf 103365904982064) (lf 65427317923927) (lf 65427317923927)) (node (lf 8389566549) (lf 990882088041611286) (lf 8389566549) (lf 8389566549))) (node (node (lf 5973155865) (lf 1008908580172857402) (lf 5973155865) (lf 5973155865)) (node (lf 135802102669463) (lf 17046339660) (lf 135802102669463) (lf 135802102669463)) (node (lf 120410684874907) (lf 1022439175163199568) (lf 120410684874907) (lf 120410684874907)) (node (lf 9445881521099734106334) (lf 7674728324857902694426) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 14966595727) (lf 1035951068658057312) (lf 14966595727) (lf 14966595727)) (node (lf 175926021652512) (lf 8855464099248444571744) (lf 175926021652512) (lf 175926021652512)) (node (lf 1876195) (lf 5534689832924518449166) (lf 1876195) (lf 1876195)) (node (lf 3359011) (lf 972880884611612708) (lf 3359011) (lf 3359011)))) (node (node (node (lf 204817) (lf 3178841) (lf 882809993186279486) (lf 204817)) (node (lf 11879653541) (lf 139653412601900) (lf 11879653541) (lf 11879653541)) (node (lf 12322920488879407054918) (lf 124807187480602) (lf 12322920488879407054918) (lf 12322920488879407054918)) (node (lf 17114734831) (lf 720657311219318804) (lf 17114734831) (lf 17114734831))) (node (node (lf 11879587985) (lf 100064618266629) (lf 1153040265822011472) (lf 11879587985)) (node (lf 12282388627) (lf 9298239977124063477814) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 124807187726392) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023655) (lf 120958896750614) (lf 2023655) (lf 2023655))) (node (node (lf 1270064576834265098) (lf 17046274055) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 3825639449) (lf 139653278367820) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862875) (lf 7674485122781442850828) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162371) (lf 747685506053357600) (lf 3162371) (lf 3162371))) (node (node (lf 999903581619536014) (lf 139653278654564) (lf 999903581619536014) (lf 999903581619536014)) (node (lf 46734412161093) (lf 124809066274904) (lf 46734412161093) (lf 46734412161093)) (node (lf 9003074083391570215076) (lf 7674566188674247294990) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440941) (lf 972867686445547556) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1384593) (lf 3490145) (lf 999913479102775376) (lf 1384593)) (node (lf 24741897609229) (lf 981883680853753908) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353737) (lf 1022431475360464928) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347121) (lf 999902481302142996) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 12013756563) (lf 819754097153851444) (lf 12013756563) (lf 12013756563)) (node (lf 103915996995733) (lf 139650459664442) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106603593) (lf 14765490275) (lf 48934106603593) (lf 48934106603593)) (node (lf 140753999134936) (lf 1153040261929697302) (lf 140753999134936) (lf 140753999134936))) (node (node (lf 12684894363) (lf 138547525812308) (lf 12684894363) (lf 12684894363)) (node (lf 11585104751532957843482) (lf 1135030259721961556) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1585320401457250336) (lf 990879888347234316) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3178765) (lf 990896382364074016) (lf 3178765) (lf 3178765))) (node (node (lf 12013838499) (lf 98961147199532) (lf 12013838499) (lf 12013838499)) (node (lf 127008023044291) (lf 124809334849548) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227529) (lf 855787292823371790) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227961) (lf 8191291208715307974694) (lf 3227961) (lf 3227961))))) (node (node (node (node (lf 1204363) (lf 3260741) (lf 7969876242132420296752) (lf 1204363)) (node (lf 1026919682362613892) (lf 123151745384492) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14027399365) (lf 1022407285298987028) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 999920073085534222) (lf 1958115) (lf 1958115))) (node (node (lf 42334217707533) (lf 3506539) (lf 1153043563148984382) (lf 42334217707533)) (node (lf 1071961176731369614) (lf 8412553067204515938358) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 46734814781461) (lf 1022413883576811558) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 693636812966674454) (lf 2007219) (lf 2007219))) (node (node (lf 14429905047) (lf 1008906381149601846) (lf 14429905047) (lf 14429905047)) (node (lf 65424633159703) (lf 8855473085556978401338) (lf 65424633159703) (lf 65424633159703)) (node (lf 12765696389844702937114) (lf 140754334285892) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 141304224653501) (lf 7674638252865355120666) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 990895282853200020) (lf 1035947770123173978) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 1564859) (lf 1144046261109653590) (lf 1564859) (lf 1564859)) (node (lf 141302345375905) (lf 7674728317161321299980) (lf 141302345375905) (lf 141302345375905)) (node (lf 3277079) (lf 7231916400593078714404) (lf 3277079) (lf 3277079)))) (node (node (node (lf 122887) (lf 3408207) (lf 140750106329144) (lf 122887)) (node (lf 3288670247) (lf 1008926169741606956) (lf 3288670247) (lf 3288670247)) (node (lf 42336231399437) (lf 1022418280549646358) (lf 42336231399437) (lf 42336231399437)) (node (lf 8389501005) (lf 6051225691885624573972) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473613) (lf 3449251) (lf 936857581124190278) (lf 3288473613)) (node (lf 3557187603) (lf 8855419040162426601526) (lf 3557187603) (lf 3557187603)) (node (lf 52232641372183) (lf 1022425978875985968) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852433461) (lf 1153012774138593302) (lf 7852433461) (lf 7852433461))) (node (node (lf 14563877015) (lf 139650460065850) (lf 14563877015) (lf 14563877015)) (node (lf 135801968320663) (lf 1080981565829988428) (lf 135801968320663) (lf 135801968320663)) (node (lf 9224362949183415074970) (lf 1022439175700070488) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9408965512754617893054) (lf 1153035864151556122) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14966546583) (lf 1135030260460388448) (lf 14966546583) (lf 14966546583)) (node (lf 4765294659) (lf 9298240000213807661152) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 5903633721598635327502) (lf 1876069) (lf 1876069)) (node (lf 3195173) (lf 140750106165284) (lf 3195173) (lf 3195173)))) (node (node (node (lf 598041) (lf 3293529) (lf 104466221957182) (lf 598041)) (node (lf 1400875) (lf 8412535051706494795828) (lf 1400875) (lf 1400875)) (node (lf 1712209) (lf 124809334964250) (lf 1712209) (lf 1712209)) (node (lf 2089199) (lf 7231862348601457147924) (lf 2089199) (lf 2089199))) (node (node (lf 1204243) (lf 98964972404780) (lf 999913473465630800) (lf 1204243)) (node (lf 1482805) (lf 981886979388571706) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 124809335210040) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783959) (lf 7674701301061115166742) (lf 17114783959) (lf 17114783959))) (node (node (lf 1532059) (lf 117656804573268) (lf 1532059) (lf 1532059)) (node (lf 12416639157) (lf 139654083772492) (lf 12416639157) (lf 12416639157)) (node (lf 140202699612375) (lf 846758103201513484) (lf 140202699612375) (lf 140202699612375)) (node (lf 3293443) (lf 792721502327144480) (lf 3293443) (lf 3293443))) (node (node (lf 6509830161) (lf 1135033558995271782) (lf 6509830161) (lf 6509830161)) (node (lf 97926681115941660810297348) (lf 1022401787203895308) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563847118798918) (lf 6493992582353198022670) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3211569) (lf 6789194543922755797030) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1646761) (lf 3424613) (lf 999917877149286488) (lf 1646761)) (node (lf 11068532859376786292748) (lf 139650057011252) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 131955422724240) (lf 124805308022816) (lf 131955422724240) (lf 131955422724240)) (node (lf 1153054011731837104) (lf 990899680093700116) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 46732801122323) (lf 963869285364187188) (lf 46732801122323) (lf 46732801122323)) (node (lf 101716973625493) (lf 8855401027962940342330) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287332425) (lf 12617318499) (lf 53332287332425) (lf 53332287332425)) (node (lf 140753998905528) (lf 140747555536918) (lf 140753998905528) (lf 140753998905528))) (node (node (lf 14832328853) (lf 17046757460) (lf 14832328853) (lf 14832328853)) (node (lf 103916399648939) (lf 1135039055815114836) (lf 103916399648939) (lf 103916399648939)) (node (lf 141302345490653) (lf 7231862344203410636812) (lf 141302345490653) (lf 141302345490653)) (node (lf 3293453) (lf 990906277968871456) (lf 3293453) (lf 3293453))) (node (node (lf 1351717) (lf 100061195714604) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789254) (lf 1022399588314824718) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 13282160193960214593576) (lf 7674701296663068655630) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3391803) (lf 990893084902883376) (lf 3391803) (lf 3391803)))))))
set_option maxRecDepth 524288 in
private def p36045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48f601b803912261b1491e524b8f4a054238ac7030e29492636b9226a48f08247df52458caa19fa421c8ab10851c6638c87fca4872344920c7670769481e2519206a47f0b7435852338d8a48ca91ec2cd071a0c3291dc2e71103220445587eaa4730b4c1cd916aa46f098c8ba523590fe22fc3eb5139a2721a52919c03700720b2c1af830aa4630824645522f847a32ba901d20300c548b6144828f071548ae1ec8fc8a453195c39c52278caa17a2912c5652375488e34c89f124431b5432b83ab0e71487e895880a90c7218c46988710ae5487636c850b0ded486e2db86c30b9d486645588808edf22f43b78062a42f1ad431c85af061607fc2e48713242b21fc45f88caa42704f4040521189a613640eb520f9a56141a906c8570f3323043cc520b8a2a0202904c88b10d11a860a286a09167232445986948ee31dc40314d1f83c2347c3ce5207a40e041442c878f91861e3a903c40f0a11481603180a1240732cc3b6520181c204428ffc3ef177947f62a78553172145662a88b8a8ef345643bc51fb88f202028fcc04700960a728fbc39915b547c63688ada8fe722fc3f951e58d7a22d645f88b50d291f9e46487e690b722f442d4d518f5e1e0e46087829a57216c68fc8bd0f6532ce4618778993b051c350c0d701011a668f291f70c4219fc33e8699007200ec6a88c9d0b86347a34cc0db0d321a8437c825b23e202047c786210d521a842f4804d0e1627946a88cb30bba34aa8fbc6a10c421a6433e91f588461bda8f9c0d9010147968f28d08a3e31a8434c86f702921be28f2c6990d42479437c51ef8ef2230c3cd499b87a2129a4ccc99b133202021f5c03b07d51dc63b8810511461e4a8f2d1e50d42188434c867f0cfa1bdc06d842302921c2c12d91eaa3db011c15147c1917a1f028f5c9d313ae02028f2c70f23ca0e528f4c0cf0101479e0a48080a3cb1aa435086c50df20bec2e851e384c60dda8f0c659053d477e24883cb07f1473e386853d0a76188c8e7519b8e16197c8cd4807900e205443651dd8e161b7432d87388903120443151db84c609941054851917e214244cc65108c6184c44c8456a3b322ac327889ca3af052412d91d581b602028e9c815100d222e455888aa3a344ac46251cf8d4a1cfa8bac707073245d28e6c48d0a9a146a8e5c0db090a01fc15b51c987de34a28e3c8c910e54716462883d91a620f28bcc5b122f1470e31386ab0a7d177e1f785dea3831c3c880838922060b6416d91928f4b23043d251bf8f6a458e8b18062a2031c3c315827104e644023fbc1e106b21ecc45e87f691332264464883ea37b045c04047698ed21f4a44ec89d0c2546ee32b8736a373196414d51918e1e1abc16c82db232215028dac70f236a14ea8dbc70f0a8605a429e853b0c5646d6357838a8ec71d8c46351b388c619aa8d8c26d0c5946be0af91a6a35b234c431473d8cae1cf28d5c3b92353231c464880c90ef120441e47658eca21da264c4f50991469e38782d3073a0e128d2c70f07461cfa8d1c70f073e0e2a8d0c70f02e6462a8cfc6e7023e0d2a277c8a50cd513a627786a509d117862d885e0a33b18fc38dc6b70e35466e1d08738a3330e9c39c519784a2174244bc769112e184a8cac55b0b5121ae3b2886aa30f1c3c8c34865919221928c9c439232310dc015518f855619a28c6c5bb0b7a00aa8c5c4910ac2150241bc8ab106d462646388c9114d461e1c8872ca30b0aac33551838b6e1b1c32485d0a3031c3c8b5517f84da0a7a8bec6e7023e0d128bdc6af09e1442e8858612a2f30fbc2f051778c2621a4455889ca2eb0b041b95173891213128b8c4910dce158408f84f0a2df146c223916d90c6234c418516b82be0e2a8b4c86311a623128b3c65d04714596074810aa2c7228c3b8516187860fea8afc03904a207cc10d515d865e0da28adc78f22b3230c3d84157892214ea0aac15700120552077c0ef01da1ac28abc2cd070545561658344a1fb1b9487e51538d4e1abc2735151899a1354358514f806e0504040514d83e6086410b86cb0611452e0f982189eaf1b1418443e58b6e16ec1f24f4d9e9a3d5c11e8f529e9b090c1248f4ca29300d40535147849a09247a74f8f809609540404e599f1e19947c14e559cb21cd472a514586d2450e362830ca283061c0c6830c8f7f230c3df513f84a2012c0f98238904b230441247198ed2231438c513d8e1219243638726a27744ec38c88c50ed21ff445883730c1e1a5289dc6010c0a1a541b99139916a22fc400513780ea145a89ac8390c261d9444f5133891213d426251318db2143c273512f82da05c4015512d89221c342a0843707f544ae46987fc8903234c438447b88f601e42405129823e0762893c4610852111a87fd0ff0a81449682b8d8d0882416a887c5af0d7a18f48875123869e0eda890c11f09d5447e166830c895b16bc31d83d9095a0b8c2e5511d90c6122c1ec8769108e129a88dc1d3051e074288cc4f50ae5445e2db85ce90271e7445e87868ecf1d9c409511588421bda889c7170c0a0dca888c6b90c821c4a3ffc8c90ffd443e10485caa21b11842b9510b91922262884c7050916146a883c3c308321b0c1f351058c821c5a881c53f0d5e0e22880c53f21ff125c24c802aa1fb16e432e82370bd943ee370873ea1f3154421483ef08ad43de03a807b056d) (ReplayFast.packedGroup 6 0x3c1e78384bb1e114a661049102a0ab415481c51138c76444a94bd12d22094a563208712a5270f6427a84890d76129a948c113251f1e643b0528d8d8e445a945c5470e514a2630d8724a50f197c942c6d50e6d4a0e215889c890312042ba52578b8e48b62539225909a220a911c63f0e2548868b487149177118445d52178c7e4734900d1690e25478e4218868a3b71d942b951cd891a4666215851aa2df095c10f515d8d821be28a6c42f0a3544b6253884910cd444e1ec85c69083210442884c4a20b10ac88451038d7a488287fc703242d22662148898a1f31c148b748d38e0644ea464c703222512b635e84ac91871c3487f48c1807245322e7c5b70b9d177e36785de917f013489648bd8e1e440a45dc65321f122e63739256916f1a9491148b18e164662455c70f245922a6020920091471c2c91246a184b61a82450c03123b5227e38391e2913b1c148e6489b8e064412448c13d22b9221e06982b686ef1c1c1bb45c78b5e171a081c02f02050836018820c841f00c4107420b8062082a1eec03307b90f6e01983da87bf00cc1ef40a1805a0282051c02d0145029601680a48227010408941118082044208ac0410229043e020810e820f00bc08340ab807e02aa113c043044d08a60218228844b010c11243e180660f82108c031042108ae021822a820b00bc08243f1808a0fc23eac8c90fa920ce464883290fb232443e47bb91a61eea3b9c8d30ee521e646988868ebb228c3ae481f9146207a3bec8a30ef91f8645187e08f13228c3c4484591462112415c8a310551d6e45e875a905322f4448481d917a20723e5c8bd0f951e7645e879c8f2322f43c84815917a20a23f7c8150fdd1f7640a87dc878321e41e0485590f22152426c879109920e643c8838912b22ac44e487f915622a23bac8bf0ee91fa645f87e8909322fc4244823917e21fa404c809104521be404889490c32024430482f901220ba134c86f04d1224e43788928fc721bc3f147cd90de1f323e1c86f0f851d6646187589037230c40d47a791861e9a3abc8c10ead1f1e46087c68d2b22ec34a481791721a523e8c8b70d291eee45886948c27228430947b9913e184a3dbc89b0c250f0640b83c084d31f4413441f18f7607c23bac7b903e11dce3db81f080c71dd4031476d8ee6018a3b5c76d00c51d863b5806280231d84008475d8eba00423afc75f00211d6e3ad80108eb31d6400843738e0e0dca1bac70706e90de638383788e2f1c0c38b451f8e0a147a291c7050a45146e382851a8a3b1c1428e45218e0a14822e4c5af0b91172e2d785caa4d7013493548df8e16237a914c70b2451489e2dc92268d331c2434c51df809a477a39ec70b0e7946ee38591baa2cf012c8b351978b6e465a8b2c03722c945860269160a3171c348c541578e1a055a8abc70f22ad452e128914aa50303548a44239809608e21fec04d07f91006026840087f701341fd43f9809a0fe21ffc04d07fd1cee385873a8e731c2c39c47378e161cda39fc70b0e7d43ee38590fa843300e410c453d8e1a14f229dc70d0a750e2e387838a8a831c342a045398e1a14e229fc70d0a7d1ca6384872883fb16f40fe43cf8b760f3a2f6c5b90bd904860248120821700dc08545d18b6e17422eac5b70ba917ae2dc85ea8bd316e42f445e78b72179a10bc039042d087e01c821e843700e410d421d807208721f1c03b07c50fa601d83e887cf00ec1f343838e1e0e0a1c2c70f07090e1e387838687131c3c1c451118e0644422e9c5b70ba5175e2db85d68e5b1c24396472b8e121caa393c7090e4d1c963848724a4cb1c0c932525d8e064972740c0391d0149fe322921aa3871c348e143e580760f92883c03b220d1d5e3ab8010a4fb161c28b527b80c6040c3c7876ca4f30ff42dd83cb0d6149de35880fb24e149d6314827304e21ac424ac493092a00aa939cf7120f615c484152718c5249c2903c1310066481a938c62701324632937c34303960d1a936cf71207e0ecc80940a7834a067c04780a6a4d70f241fd52698d361a8c37b526784da0e6c14f52498b7208dc92452658e0a1c1c58652638d8616dc2e886f904b2491a930c6c30ded497e31e820904f949763828bb48e031c0492dc04d09d14966214846108b5415682a83b31f19495e2ad9120a47b0d8c91e45cf8d8644542e747018db213a427583cb07f51bfe37f86970e01482e289920aa48f1bdc37c814906d148f61b080809d0b1b6c1b086f89d0301a400d821a9b733a146dc844f1d01471e024804b06951c663818718918f0d3417347fda38e231a3b4c7690ff9488e34e84d10df548863f282e7069a1be28b5c6b50c721c4e381871291f716e492448df8daa48a2037d22322d601bc01d921b0d32237c91992210e0600ec90d893f13a623c449586390d6a48f246fc6590e06241447d88df122618e435a86d5233223dc91ec719246d45ae037923d1f5f1b548cd406f85be01bc03886991f5e0e548b5836924ad45ae32c803b24361b6c8cc916aa4731fac3ecc8ab0fb145ae4e98039248e23c27d7c69904da48e41cf8faf0d4e45aa7d7c03b2436466c4e9919b00de0b7c03883691f5d495e01b803924ab3efc73d82e3207d3ebe01c892b11e20d3c1048faea47309b434c9238a4a710bc8845251806e00e4927cc2919160b8c66b524d871a00dc01c86c5223d)) (q (ReplayFast.packedGroup 6 0x37a42f186970d8a441c36194151c12378c25185c312d117960228e0d008637a471480f3027e048407486c5220e1bcc3618dbb1c1237d48af833f9bc60b8c2e1890681e7010c6f480451c1a306c60c80f3027e136420e833f0242009c9e285e507f90cfe19f83330df103cea0f8ddd008637a40228e0d284a506c0218de9008a383460d8c191c02009c01280f30472509c03f83fc9c0304ec0218de9008a383460d8c190242509c0d881f91c0208e412982551be20eb46fa5425808637a40228e0d1836306419f833b0d62509c1e58401008608dc6f4541f808a383460d8c19284a509ca0f80451c1a010ca0d8de8a84f137c27286b0a84b010c6f49425008a383419d81f9283608e2a12c25304aa37c41d98df4a8431ec43c78102a83f010c6f49421283e508e09e86fea8430cfc19986faa83f048401286ff283b095411c541b8bca1bda8b2c13922c950660f98216a82f360418d8d66a82b457c2f454139b2e3eec13c9010a8231bac37886b08ce719e4339862ca81f012402381d8a81b05cca05d19102e609cc1c551918d5e4642139c62b04e209cc4614523891a148a9f0c3d927c1087e12c821ea813009410d540784121a52342c48d28051a0e34286150d05177e2d885de8a671abc292853322020e2aa02d1690a41500e3899401a2d245329ffc86322994ff694a9189231d3dd615d86d30f753d8e7ad8f75075a3d8a43cc879118946462a0843923214fee24884e6a7f314cc8e053f78db64ca2876d1a102e618ac1c54e93a1723a4c87653298e1e4ca29fac55502ad4fce3a18726a7e317bc327918e8fbf093405f80a1056232cc3ef53ef8c160dca9f6c2ab04f9463e31b918ea7d7110c22f867ca7d3195433e53e7912a1f4234ad36d05761a529f2d2d307c60f0c27353e3a43221a29f0c5c708864f7e41c8882a22b44541f553dda29a4f6e43588cf0e2d4f6690f83b4a7af0b2c35853d585560ed29e9c26306e521f643e88a6a7a31f7445753cf85a2042418453cd8d4a1bf29e5c6db06be45529e4c1430a2d4f1e09093c581ea03cc35853c384d608d432e829aa76f4edc3b053c18946038408353bf859e0b541b453bd85b209c41c453bb880a0efc08293a307b54ee63d981e0a76f1e6408753b5805a03043b053b385fe042a9d8c82f0f454ebe3b687e305614eb62b890ec8f7b4e4c3de478187b620243c053ab88464ace03f807d25654ea606d8484a74f01fc03d8516a74b058429d53a390121e5a9bac0e326e943d633290f4a74301fc03b8482a73f102c3b7539d8c664e6e35c8712a7330b2c9b5517b8dce047c8bd919ea72f1b9432e82370bd10d26364872c86830d243538340a72b134c28b53938f8e089a9b4c0c926d14e4608287910f0d03de07b86b0a71f0384082538d83ee086a9c5c58d0a2d0cde36185d086570cdc19586b0a7131f043bd80a0a70f038c082538589c20fe29c1c79b27031e3c082537f81c204143c6879911514df611487c70f791e563e18794a6f70c640f58228a6f332cc3c2534f82064d3c088537781ce054c088879d0f514dd604380a102a61e943bb53738d5a1a8c1a3537184ae086a9b7c25904314db615d834f05cd4dae36d8342a6d302348a4536781ce043a9b2c0b9016e3d6a6eac0c50176375272fc02f006600c472f53638f861db29b0c76d112617fa9afc48d09122dca9aecf5d205e15c4814535b81f600aa9acc1eb04154d5e2b89206a6ab15c40709206a67b0b4c99e5353891212a29a8c103269f1e3c3cd534d8fd20ba29a5c6c9071e0b34393861d07114d2615d92f4a68f118459f534584da4c1a9a1c24922c54d0635b9294a67f18ec985533d87364cee136838aa67310ac2245337a2c6217428253358d821bda98bc6db262d4cce169839b07054cc611b834aa65f18fc38b4325869e0aec192438384da0e0a996c35f26414cae2308ae6a6530b4c358532789e61bda98bc6c5262d4c961e885d6a647082435e85c8a6430b2c7ab531f90d64c76467931b8d6e1c52458c6e10cbe22c298cc6c10df54c5e1af86faa62b1814389531385960d7c18353118d961ac2987c20905cd4bde31f92f6a61b122c28e530b87b2172a984c38d059a4b62983c38d22ad4c162308a72870b0e341c25303a4ea0e22980c6e30d614bfe3659116a5fb183428d4383871606141c152fb811a00aa97cc2bb0d724bd297bc64114454bd62d886d111690e161668384a5e71eec46252f18ede1e1a264c48909914bbe246848b16c90dd616083748d2b1fbc34a52ed8976431a975c07509094ba61668308a5cf1b7c39f52e58f1e1daa971c6b7244645a488252e182d2470296fc489094d4b7616686b0a5b71adc27a87150ffa15d296cc26d07114b5e36b92caa5ab1ac4969c3c707c54b4636e865b0e6d4b3e35f88b4a59b0fb42f352cb8cba179a964c1f7042d4b1e42688cea58b0f0c1fc51dba44611848ed88cea58747441ba52c18c7613d435d8489257f0f642538443257b20dc42552bb8dba1bdc95cc65b0dba10742f352b782820da2749c4a31d2516862a385a0a56b1bfc959c6f70d8a0da2958c3db1012018a957c6490d8e1c92956c41d0ded4aae4358816a51b192494652a987b24a5a953c38d07114a9687b92a384b60da2950c76d0f9a089294fc29f054209ac11c529d898a2144433529b84861dba784c2bd06e9) (q (ReplayFast.packedGroup 6 0xf9c0119148aa6b095c15b553384ae085aa98c4db02410c8e45987f1064554be20d83feaa5b01fc03c82190042452297fc21725fe0862a95c07f00f2196415b55298836549e36b85e6826f093c09b876eaa4b00cc40e876f000e0f6aa91c6d909e1548606c8484aa3f0b3c015551d80520862a8dc3c329255466067847caa2f18fc2158442a3e704ec8f955158dbe48a2a89c74723754b7638792dcaa23197c1d58738aa1f05940b1c163231954362148442aa170aac94a9189a31219aa45bc4e90db222dc27355098b7616e435586a309ce0a8620d83fa85330a843128298aa0f0e741c255058b62193c44b5503979e54069cb8adaa9ff1b0439454fd84da0e1a2f2c6490bc953ee30e872ca9f3463488383c30d620b640154e199c32434c22790c4a9ef19542f354f58a7e06b429c54f382a61e943c6538381c24e0a9c7c125271d53c665994bca9df19142e854ed8ede1e1c05554eb8f0e524207cd4370bf503de07c80f6a9d3021405a80a29113166c44454e783d60892a72c033081a458aa71c08b016e049c9bb854f28dd538620e8080a9bf15c40f054d7810e00b4062812700821d843b594d70f321e94659810f0222054c0a894650146123491b88072331537637686f301dd1de63bc80a2a9b7458c42e8506a9b320bc03154d7818a15bc02094d5a2c6534e3da81e0a9a3198423d54cb804e532a9e2c6ef0dd24f126f5c44f1bd549f620e814709a649f2a67c42107c5533604380c1240652faa65c4d907f153269d883f0a70314149c08858a84350840f054c788360fe27cec2491f39531604280aaa6230b2c98854c3878610641f154c18842145aa5fc0c10882028aa5ec087014551be0938d1f02214e0e092938328dd52ee19994b984aa0da2a5bc6450cfd237e3a388dea96b10741fc433186620c9c35854b38dc21cea9cfc045273d52c636282cd22a1005600a801901010c060fb82dc8027004c00b808085e30c0417886b09113108ca0d45e1916622242f0430382160bcc18186b0a70f04b49c340938122024c31654af884604fc26b8516a95b0944a0c54ab80ee01fc8a4802307c51dc60178770a95300bc09884130ee1529e2cc8484a94b0f1c1f4429385120a4c31654a389760442a50c0d501264522141c0e305c6040a13dc27b0c0a0a0a695c1e11a56140aa4fc043081617743b687cd04515276018812b0082105c9a1549b824e039c68f810ea26f01e489b5499847a07ac107549784b217429bfc12526fd456e0f0915b02094b1620c92c4a92b00cc2079162a927107c1f15491811602aaa47c545034152361d78ce6a9170ec465c548999720ecc66b5487812a463262dcc5d0ae2316aa42c35f043534de0248d36a90701240259372a7ff122c9ff548181620262a3fd27128fb02c48c6547982b651e269bc6a30d5601ac0268065090a13b42b38d37138951ee02480f128f305748c65477816e304aa3ac1b51a1551ce60e813118f1029622080c1014951c6092946f81c2043aa36c6a30d5a0d2c8e3811b24e151ae35186ad036a06bc1a55469851e303aa2dc5c31915515ea2b8d1b081a34e2917d45b245e3262a33c135025a30baa32c0bd28c7021c05053718b6e16f49b85461836e0a8aa2fccf10ae233d2a2ec3d919d5516e1248243190551660198031191d515e20a84111a252fce05e80c517e5515601780331855514e17f821aa8a3010c01f8c04a86b50d4665823f195d50d61268243193d34fe20e943498fb34dc63c8c7d0ad631da69bcd3f1a5e15b469b4d3f8ae215bc69f4c2d985e15c4616544f81c6481aa26c89510060de2a25cd330cca3322a24c0b522c5511e05e808701421de63bc81e0843716dc2de821aa88b44ac3f254438b8631caa20c127022150fe0228041188d50f635186ab0b7216ec1fd84eca87731eca1ccd330ae234f292bc63b07b2495a28ec54d091a1472a19d43318cd50de449876ca86b16e42dd84d307f950ce2ee8c74a8631ffc1b9542f99660282a16cd431a7615c4640542b8bde353aa14c6a30d5a0e941a25425993230cc1718ce0a84716dc2dc8b7b170217bc5be541f835e0d12a0acce10766332a956cc870b86336a90fcc7b19be0ecc66451f581aa1212692c0d508f93136351869b23e905c6351869b255905b60b8816d2319086e12c821a920f1af42e182e691fb349469f84bb189923663a191ba8bcb1b1c39645e3873248dc90f83b880a701040298dce867f185430e829e81e704fc26c812080a703cc36280431bd2014c1998df501e6011470691651b76441c3618e0922be0cfc714405381e601147068053220e3822029d4151b76241c0228e0d0bc6136470e84e11c4e12bc0218de90946236402988fd283e17942df915f1bc6170c714541f809215b42b58ddd1c2a04ec06c80811f1e09446fa82e31bc5014e2518e27095e0014027805305be041c3cb88610a0615a42b6856b1bba3854a0dc0d908f9505607986c522c938061e183e6920f011470685e309b238742708e27095e03cc0218de907ea106c20c913f1c5238547048de30ad6170c2f284a31b76388c8b2818b0d9616a44d845e5800e013c029850307be207c42e45e381e6010c6f48e290bca3874483807d00fe048401280e90bc608e2483c5e51c3a38a448394230241241e07980451c1a009c07483fd0bc736ec0228e0d0086) (ReplayFast.packedGroup 6 0x18d42d7865108c610a4ab3866a9a1b17843a495cf14b6098c31a8707176a10ac686839707322b6c9cc8237179e193ca8288a5236534363a48bb508561784ae78a5b04c618d436287072bbe2f242db95e1076a0d348ec830f0db60b2c1d2950322aa34348be950502361ac43e9849b04fa0f1cab651d984c61c1c56d923710061f6413e81ff2b1a2f3c2d891d8abc3098c383880d10161ffca8292372a05577e3a485e12b9e098c38386bb07b2576c4018811109621a491b95bf076a2b6c2cc834d2bbb1b6c37e55db87b21aec2d7842b0c6a486441b88952226198c22153138d8a4c4aaecc6eb0605575e3a795d58e92574e1558a5aaba308ccab052bd8916052c0f381a1033e026c07e9339257a12aaae7c74f16514cc61d29330ab9b0ebc7ae4f8589463e121bac39906e946f60ea81d3015e46f2ae5d3df2671572652d93d9072e56daadfc48b220a129c2a595be902f213440b55c782c2156429d55c58b62194c44a55c389221ac2ae0c653112d56fe27981e70b4556f62ad9431823e074a9f7c3b527de20343029430ab770b5c01553ef876a2044406887f0ffe4fbc33455b98ca2118c33355b783ce15640b095b6a7b34f64aa655b783a607548b295b5a6d20672ad9c6cf116956c6075810a8b8f0f6431886bb0b5e122c215852110d2219c90c8837109222d42e38443094e12ac36985f9082a11c409894daab5f10bc29055a38856568a87dc65f074f0e9c87d55ad901a0ed221ed40b087a19aaad5c1ff0cd6117c2ea83e30842168a2f0c7530bc156a61cf9344ab4f10a422455a581a64522ad1d1772ae1568632188948bc31d242f043c5878a10eaacfc651236553f61d094fcab3b09cc8c88388ab370e2c312862b0e7e1a942a0533b87424cea41dc34f0d7e18d42d783d91076112415782ad106a208c42488b50b8e12ac25386d3082e490608094da90770f6422492411075215635d83d910aa55c62459570ab330e7c1c355958db213aaab8c42b0a4121f643e8668aa031eec43d4855a7c6172a2f0c8550e9e2f442f095711792296ca809594aae31d3c52d8bd110aa2f242f09501071a2a62a80c2ab0d7656041048bcf2a021f9e1a7936d0fce0ed2a7dc3c507d1469ea7d838890ab178442a9571234e2f42acbc6d70bd1029e0d280d3014d564e10a802aa34f296c15589f513e255540af925d176a469c24595932b2b455c54c55938d7e563aab7d1172ade0f8aac8c3c507c5455e1cf915690ab0e3442a558f95b60d3c15d83b5101e1fa497a936d179e07fcac6c6c325ae55aea6185d48fcf1f9c40648558b7e17841c889f313de27c44fa8bd114b62a6415586370d7e40bc56d834f05760ed4408880f073e21fc3f4885526da0ba492e8bb50ca2080c080848b0cd619a497a846901f3105407c45e1872e1784ab5558b8286042aac4c04d07ee00aa2f0c7490bc1561e3118540a18b0fbc8625585a2960a6c151957384ae47c22f0c39117a217841c68a5b17922a64ab98adb2b02560e9cb8bceab0318c42f793f110fa4c8aab9cbc9041218c435d936d0fd648642e583d916c14cc637293308bc355cc2f0557f89161482abec049008e075aabdc0db056d46d68da862b0a7955e65d995778aa62e7aabacbaf0aa62e6aab9c3912ae3151c2f25197a32e08e2ab7c07f042e17422f0c5e1072e55ae13694f982be0e1aa05c63704fd47c606682b6a2a7057cab445e1872e1d244f889f50bc221560b98559281517863a48bd124ba2ed4817865115b609b424586c3072e0e3454c815f03ce1afc15d838b0d4e454c2a5855b174217845e792d70cba17a4a6194ad0ba9178636985b107de178440b831b09972154265515384da0e2c16d82d90d5e1a9c56d834f17a2296c15589f513e21b0c38781d503a602c4015956b0a16454ca7c83f7179e16c48f886952adb07fc2ea556b974204842a9813d21ee4002817c15f267940868178e6509464082ab4c2d3073a0e2a8d1c26d2345559e44b88a4aacb2bdc1cc8ab2a2af09b48ab556383ce06828c9c26b046607f22e4c6390d6a1722168c6af05a2464c2a055618ab2557e2a1955daab644bc29d853d093210e4015555b892e10dc29c544d8e0e5132aacc7490daa1ce2aabc20904c64fb2aaac54325c1554e0b08540aaa31f74468554f8dfe166c34151fb88ee47eaaa6c2bd27a517862d885e0a6071c3c981538182624e02a4fc243293d0c0e0a08302a2b704b48ad53dd8a9e4f7293ac70f24e949e60269278913318d444c50f9885643e209bc417026d4b7e35b92deaa1718cca8554b18e1e52c2a71c0e729c551be073946ea9af039ca6b554b824e07829fcc52527f14a5e2459296a5531aec95448c184a223028f9c04923e50a0e0978282a62316dc98854a38256528aa23c127288d55260968104a78304ac9e041f18b6a07c23bac5b50ee91dce2da8772878316cc1e0554781a654d2a98c13f2a6152be2c194aea6b308f49ac53b382824eca9ccc35f2731177e32985deaa8b19149f4538588364e12aa1c25704314d9605d93649bab031c6ea52f78c664bda454c1251151228e36f88a2aa83096c4434053807e014a700c4191c0154fe21083e48d33186434c5161883245828a5c0392295547e168951eaa271b54a89553d83ca078c040553ba986179aa9cca2d0c862cbaa9bc6e50bd9479e12d91e687cf)))) (q (q (ReplayFast.packedGroup 6 0x1d9c466887f0fb220dc13182ab1eee4fb41dc84710266091c3fb55f183de10f435b86330e262314af791ad119a21fc41b87490e0657c41328267148a23bc47995d72ae157c6a82939714ad57860a695e0abdf1d240f7843d0d6e18cc38988c5225657c446687d90e0657bc5618a0b04c6576c9f6950515a207fcac68ad4abdf1adc3198713118a44acaf891ad2bde233443f883722ea48dc1328267148a23bc47995d6abe7547c35855d7829a575aaf8c611085645d456155ef86ea55c456155ed88d6110aaf5c6b70e06579aaf4c27f077204cc3bc55e789121782af2c60f0d260dcaaf1c6110c16011401f846308b1578648889152baf118cacf82af2bad577e35b8703141628f4160917509121b4c30788b4ab1f1224ac755d78886111c1e980a12bab1d5c3bb55d38ab255842a1816103ce00949fa81d503a602bca1881210b4601f423f55cf896e22d28c7c55324a507be21e86b70c661c4c466887f03de1d2450b86330556567c57541efa31e07ba988c6db0d8a4c427ffd0191ffd57262e183dca31f0e5c8c791b78ab246da9eac035006e06728c7c15f267a10f435b86330e920e5c0af83850e2623443b388cb0fd2233443f856927aa289c15591a30572255c53a8aad069e4db432883bb05d2080c8c7950b025a03144a9841529a950c628a850b02414f5621e86b70c661d2438988cd10fe4b6435b8633072e057c38988cb0fd2233443f8703148a282cae4848b26da0aec0ff92f514ae5634acf93d514a507be0f7855928614f3634e93cca86350c40f7854b087a18cc3a486b7169656fe38988c5235a494a953c2cd254d50c60f7854b087a18cc3a486b70e2623148d691050ab218cc38988cd10fe4b6452241ef887a18cc3a486b70e26233443f81ef15d6285c96cc2ab2b3d3f0e0b0853c9cfb0f64a86466d89e6266a0f7c1ef087a1adc3a4866d25b20b4c36d86330e2623443b3933d235e0e6cadf9333071a05f473e83b515120b8c1a68fc3295a0d0a96cc2ab2b7e2912336c43d0d6e1d24319871311a21d9c96c95a9076a19b4561834f15114b661558a450cdb0e7c8db41ef8e9219b457587490cda10f435b86330e2623148d681ef25b2052c88285531606079c1d29430a7ab20dc90c86b722260f643329516a5b355c4575466d83de10f49ea86b70c661c4c46291ad27dd09a620794da83df1d240f78aeb0cda07bc21e86b70c661c4c46887670e920ed496c8269071a29d296cc34f15591dfe52985ef14ad19b60f787490556289a134c15f25b20b3453a41ef887a1adc319871311a21d9c466887f106e1d242b481ef076a0ee4238813303c21ecc41484630cd6545c336864f07b20f5c12785fa83df1adc3198713118a232c466887f106e0aac15682af2b7210ac8d69571091618cc35b87030cca545c22383d907ae021ca31877b0efe20a42fd950504d207bc97a8a0aa2730f6489c55cd8d3e1a9c37e55c9870a27eaadfc39b236d56cead48a88ab5f43ec55f55a3a3a24a52ac7c6d311a5560e1a782e88bdb012c02685eca89b052cade54218f4e05429f7c48b2b5d4f9e2158446a7ab052c99e5019ab9a406295ec14b0a4149060f98346a353197c39f4f77a52a46a49ea447188e202f43358609088d35466a881e090fb1ebc0f04779810e02f43bc480f875a0ecc7bb47eda6a2043a3f3c0e302051ee6071812d284119a601780330955171e36585d4887b1d4c3a4843d0b8d184e328866889971b3c2d8842f0aa60fbc26587b88bc316c4ad945c78e9e2f4221ec74f0c2617843a495cf15320af435f8b610c6a1c1c21e858f0b2e150c5da848b0856171c18786db2baa1fb45e495030d8616c432786fd069a296c13193d92b464f9c1cb814b0d9e56f45d0475f8f9a1d7a2e3c74916c2150c5da842b09161784ae782bd0d7e18d44f789f30e0e15a456d8399069e574c3f3958f076a4fbc1248bc91022203c2fb85af07b220dc42488b50886129c25586d308e2490221ec74916c210f45da85c72baa1fb45e486c30db617843a495cf153227d44f895c9069a1bf42c2955d05aa08cc1d2936a8fdb1fb4328887ca3270b548c945c78e9210f45da8a990bc2573c56d834f14b60aacae4443d8bc21d24ae78b6115320af435f86350e0e10ac2e38bc914b60e5413182ab087a33dc18795030c9e5414a2687d3114a4af4a0584410cd548fe0138029247d171e21586bf0c6a0f642e38adb0fda444c43d8883235a20e442695bf1077117c22147ed8bde560a2e3c3d90856122c15e86bf13de27cc38385690732171c1a7883b0296026c0f3819d01fa0ba4255884d0fd94896137826b0055184e2f087492b9e575c309858f0a86151c5da8b610d8a296c9128bc9087a56ae36d931186be1bf2912ca5b04c61b1424587070b7e1aec1ec95db1006212c91b84ab15b603f41af82cb074a0c2c8a59398a3b348942e5487d8d7618d443e9112a27312ac99c80fd0136066a309c74f0c25343638382c1246e1b4c89c4613abae17843a495cf13e227d45b08d0d0c260e5c1cc8adb236755843eec2332731184eaeb874916c2343438685e12b9e296c13186350d8a1c1c8d98bc9087a0c3c36d835f2622540c24b85b10c9e10a45e482630e0e184c44b95e10fba22941dc86fd04fa076c2c295aa887b098c31a8adb23b248dc30488030fb221fc21e51b396c2) (ReplayFast.packedGroup 6 0x98cad0c4292b4143b60b98561232243b2b19d23524bd58c615e82eaa88b0af4131820906f25114175434987260d22b17c8670a3558b605482a2ac5744ac43d56298d920e4c39356278c8a445ab12c6af2b7610dc2a0562391962124254562182ce10e42a055c18b625702b0fd16503354bce15e92f3273558761f48424ac371a6c2db914b060d2a2e5a88463177d29be5458a6eac331b9c248811f0ac213aab0bc0b9292156ee16a95baac2b05840ab54fba9f652942a05613816e0782545c4631515584636f86b082af15840ab560f8e864abaabcd57d2af1442e3ff95e52215583629c81850a81582e248855f0a815826895954caa770e2c353873ea7d719549f55129874a44a29f5d53b222d236631d83d90856195c32388d90a964414434883727d5581e1f5841f0cf9581674890e9094642dab01c637230948968e192250a7d58063729226abff05a499e5155874a45528d8c659236157f68419069094639eaa83c15f2a0d57ee27584e909260feaafccf8b20a20ecc81b55f78b6210bcae055f58ac60e9aaf8c169220148a637083a92451566e2b183a302e6566aaf7c735071557b636f8565234957a6244913aa44b125c24c92250c59578e20f83ea96230f6458855df839e1cd40e844818a9e1204ab447ed81c204943f655d7a7ea2802947d28f022128d69fa8a34aba70e448d755d1a0e61c8486855b788420faa89ad1352a19564e2b2873ea5cf197c1d592e6ab1f11842a78863220955f601d80390bad05962db8164aaf3564c2e8530387464d120b2d2dd059a4c0c2e88165042a1252ab4c54f24a54fd636f856527ab197c1d5873ea553122c95441ef8ea607ba8dfc5430ab214ec35286af03ce4f541d2940f2ba20d0a8d9c14102153c260b493088fef16c4329842f1129155638a87ef11a1058e35182d3073a55a40b791c702c510f60f08043237d0dc6061824d29a90dbe152868083df15541b781ef072e1fda0f7c1ef0e9210f41b78371164e155454b86b70e2a232c462912b23662b6415e8f090296150c9fa8b9f272e57ac5e651b387320dd496c814b0a864fd45cf4555887a07bc3a483710aaa0dba89dc70307320b04369913a8aab2c9c35b8b5f0e2a2334462912b0aaa2b644f589ed14b255e41cb91b2aaf3098c31f87032bca10a444a86532aeb4e5c5e645558d8a1c344f589ed06ea0e640a592d9173e1b642aa84910a820b3caaac6270d614b6616086b72b1d0dc61b7874903de0dc421e47dd882e536a1b8c9eb13da1adc381955502d2150c1c6910127ea296454b8b9f252a1224465956925b10dbe0f7874916be10f43a481ef17661adc2b4863f0e2623148d691052ae2052c1b78a972aea2c9c0f3837115b20e643ee5575887a07bc3a4836f152e2ecc35b863f0e2623148d695710296232c245870314b24cf496cc7e915b20aec9b692f503fe08245e6958d178d1f7635b863f0e2623148d6957111a21d9c46587e9119a20dc215848b0e062b6489182bb069e4db497a83b505d207fc5e680c3020256340f08bc70f620f641048cb328ca11221b7c1ef0e9210f45d986b70c7e1c4c46291ad2ae2052c0f3910506de0dc61d295bd2af10dbe0f78749087a1adc5d9863f0e2623148d6957102964c24593912b15b248dc52c436d8db21b141669275254d0b461eb95ec859f0b3c16841ef887a1adc31981ef0e26231446588cd0e920db41b887f7072e0e9435b86330e26232c2a181610ab2055c38188cd118a44ac29e842706de1f723fbc5432b6d1f76af295e086e3150c0b0855903ce4f541b883972afa55843ee95d286e31c0c319912b0a8605842ac853d084e5794af0854302c2156429d86af03ce4f540ab836f06be0e949b5957d2ba10dbe13195de86db0dbc217874906da2d2a1b7c1ef06e20db421e86b70c661c4c46291ad0e921fdc1b7957f16951fde0f78371072e1fdc0f3843d0d6e18cc38988c5225646b43a487032a0a4b64165835f273245f4aeb9109046e55d2aebc237175d0dc62b4843d0c6607bc35b871306da0dc4462912b0c220ddcaeb8749085e29121b8c7f7087a1adc0f787492bc6098c0f386b70c661c4c46291ad11962914245852102960dc41d295bd272e28f4af58a56abc718cc38988c52256579446687032bc3194444a55d78c661c4c4688767119a1f6415595e91eed26ae1cc8aac932303f40ce47f783de10f43a486b70c661c4c462912b06da1fdc3a481ef04c6289a3fbd17515590db621481ef087a1d24af787f713220e5c0f386b70c661c4c46288cb2bae0e5c0f391ad06de55c44d789ab272e2ebc1b6850b2b7a22e40ae86af092a08cc8cf55d7a25646b431987032a0a4b6696c82bd06f2052cade95d722124e5c5d755d7a72e55d24c8c6b70c661c4c462912b2bae57c41318990abaf18442158373057a2a224c8c1e70d6e18cc38988c5225646b4466887f108620dc46595f104ca099caf082bd1e12052c1d295bd272e578c4c895eb2aea44245d7499197162644aeb55e195125784ab855f1a25618cc38183732a0a0af496cd39715291fdeaf7843d03de1d243fb842905960d7c1cb917d27321adc3198713119a21fc46288cb06da4b64af8436da35a18cc381950506de0db4ab895eb171557c611b8a568fef57bc16f830f087a1adc0f787490ad21fdcaf8842b14891fde319871311a2)) (q (ReplayFast.packedGroup 6 0x5bfc35b893092731c2449c86c30b6e5b7449b854b00ce01ac2798517126213548a897010ae621cc43295690ac224d2b80c6c30036117c232893b0e9a460c37c8683227a0bbca9956ffadba24dc2a584f323b624ba49cc9392dba152c033806b09e6145c4988561126a4aa449746dd8cb61b742f656dd8aba250aa65c41d299603cab62c049009a13c239dd6c50e76152c1cf96fead8b2c9c39dc3ab0e752bce0b0918a8e77152c39d86d52d8921e643c91788e77152cacd86a509221cec57f8af30aa207bc58a559b82e6566c35386af2db95bfe59389ed13d65032b7ec12b26ed5bee1d89060a9c30134a7056cf84c65b3ab7cc5690aa2118423d90d2ac5b0884b165209885e227490491789ceb419473a84a320f90c8e15d86bf069e0c8ab7bc41b08fd58de1cf9636adeb0d0c0de8346ade710bcb5091e308b9264604d8990a60322fc980918b08725892b78c41b07f957ce3458712a2f31b3c8bc55558d8a1c3431384392be50c360c5830ca59f1c34aaa85408d97125c24c861b0d951a4e1c986c88d1b122c9674603823e4cc2225c6910d0e1a3434988d2888b112c3018444addf18fc9f356ed919a5bae90c9322add3191cb14427185b209c41c54eaf84f23abab73c27917c145e632991788ba31c7c2e856e58fd24db2b71c08f0055570e38695c2adc31b1401c803706155b7e0af92a6a23f1b149e7810926de447a8acd1fd22b11b2e21c86caa3771d2c8dd56cf8b5e5b3ab6ed5870e7d5ade07196b6adb718e4adf51718cfa19fc06d847c8a1b156c34e86970a1a046427548bfac3245c420e88beadb30a0405f827ca6a713d49a942778c2209da737c4a31cdd44d61ec9134adaf158c9ea56cf87b218ecb6756d58e9615748dd56d189125b42b69c48b07b212aa9a8c0e1024a4d42b68c4f5094d5b3e2309134ab970f64ae5933eacd759ac25356cd88ca1c6c3fe9118ad97036c23f5663acc6444ab35c1e72cd55b262ae93d4ad8f122c2a79402a273122c89c56c58e7e0584ac356c38c661c6ab60d57122d246721b7c45f06dd5ade0ef81030f1a1e4c3d291630006054ab59d24b0f1950de2ae94b2a1731b0c85c427784ee11228ebc46108524b0285cc6570daa2bf2591d4370bf92c6e88293e3267d2c4e20e83fc96131b6437e4afd8c8a52dc93085cf0cfa2bc68eb86f895cb035c15b4a1595e22b94b5b8b13142a1d3cb608b092d865b1458d83d916462854b5b8b130e9e1b04b598afd0daa44542a990b8ad8b2854b5b8b132d171d3cb4556c3ad6e2c4c2ae8b22ad835adc589853b14295afe2b19512ad6f2b94b598afd2d6e2c2494191ad10e25afab5bd6b70ac62c8ab5fd6bb15e15af6155959ead7711842a89118ad6f2b9423096b315fa15442b48a1516461d04a89847b21c12c8689b9108942b28545914b1f88ca18cc2b987fd0e25285659096bb163e544cb5b864114295aee31996b723530eac36a91a8ad6f5acc57e854b0ac62c2424696b7280552ce1d494b2ad731d4c93048b385761afc45956b78d6e2bc2b5ac6890e255ace9fa8b22ad631b5439f56afa9ba042ab56c6c10e495aae8198e670946408a822c3b120894b9609880e325c952061369480ad53444c1ec95caacd713cc251966aa5571c14941848d255557c6b3c85452be15a9e085819aad4b1d743d58150ab3309b40af9598ad47232c3895641a2220824b2088caad4312342a9914cad3f57dc462569d881e104ca8b569b90ea15cab4cc1ff2305480e9019464ad2f06d414e56958aa6485ab49c0e10ee1568ead19236ad2310ac44a53158ffe1d8c98a91748f7b08f43de561b8d5a586aafbc7052bed46c638791b0a6171aec985568f88225722ae3c5432b8d4c063869300a67f1aec99f41638c52058a889c6bb22254c8e31e9322acf315141c8816907121a7cb3c88bca47718f4991820924755a360968770ad0b18ecb4252fda5ea1eda1e2c097078914ee2a381610ab214ea884c42308f922d630a87268c03122c97e87130c02180c45a8867221159de03e967688e3030c238568987265a22b45c547255d5a262a386c8ad0f122c2448b8aaafb1924abe568587b259eab41c8cd2d0320dcb3d567f8ed20dcab3ec07508f944d62149134acf71184a8656798c361cb2b3bc07508fd59d64398572ace719442328666ace3022c9bb566f87a24a32b36d1ad2ad159ae221845f0b514d3e092934eacd305840e8534f81c24d3ab33c55d250d567e31a959ea5874b0c38a472b8a8e1caab32c5452c29598e90a8712acc3073414e546183725182b2fc4650cd5597623686350cd5596e31a8a24acb311945ae47298f7e223a364c6c90e51595e024804703a1595620b876eaca7196414e52e5a5ca041a3dec1eb0f7a083ab28c15b00554a2622087788a7714ec29e869d2511593e30d86230cfd179e371865d0bd10fd6371865507ea179ab26c61b0a79592e2a19614ac93057405881d4ac8f16d416187baac8b1b8c275557982720482365c6cb2af14c062dc9300a22f1b8c88b563d803258f238cc71906e5590e311829cac831fa4173563f8c661c4ab1ec0670215453e12d914eac77012402381cea69b4d344655117a22e530c965530189224c025c2c48b09122e12b1cc429259b4b3422b52fd9196231445a91ad25f94746131934123a20dcab1bc26d29f30e44a7c56358e0e) (q (ReplayFast.packedGroup 6 0x5c748c6941f243e05748a5819906860d1c0e38098a83f189c314941f031a05dc04c571d95320d7c356869b061616dc08d971cae6f0624b9ac197243d4dce4fa89f10d365c1c54c973106be1ab4b8a830b068a03a40c99734868b1a8c356834505164dcab9ac69b2e0e2a644fa89f12e620d7c3569715061605f4b99d71f24e1510ea218c64ae630d7c34d86ad0b6e16f418395430d5a1a6c1849719283e4f3cb85c18702ea49c2b83c5b705be5c2cb83821b23915cbea2f8c6eae0f1a6c35186fd2e0e0b7c9b885b723934724645570793e227d429c861f0c2e1a042119719028e507c06c970701015cb60d88346ae571b3c955570bae1627c40b1570b85be0e52a15cc9904f22fea8e4cbc90412296a8e1c5bd0b76470a29cc53906be50ac351869b23925c2c37b81ef0b6e16e449d570b8dea5cac6a751c98d461ab435485b70b721a6c5e28b7b03de49a4289850b24f247245cb5651857a0b9aa36c2bd0f7550ae29c835f2e1616dc2dc972d0a7250ac1af87552e16187c31485bd0b7651b403680652e625cbc06683a505460ccc0e7815d2ca15cc6032806d00f21a8406c973108da289cac0c5b70b722d6c5ab958114e95cbeb97970aa8db5c2c29c942b0eaa0d8415b836306be0d342db85b90b7a16ecae9946d23d6005400997352e6600acb9b85ef13c951b6b85942b0eaa51b4b97d7372e5e1dfab9ccc23094632f2b9bcccb18fe0ec41d28d0eae5f0aac65c8721199151b6b85942b0eaa14e437a972f2e6e51b2b97cd412e5e3312b9bc6170d3606340c7872cae6b16dc2dc91eb2e6654f448b88f52b022792b99c93f11e2244c1559710a8db14e4a1586f506be0d84b8580732e660ccc44881a7035e51b2b99c6a30d5616dc2dc84652e62106c276893b09ea28f45cd8b972b022a12b98cd3919865cbe155877eae5b2ee45de8a8d2b022932a15d70b0b6e16e4b968bb928562ef2b96c5392e16353c1b0877f0556333c15b80db08ca34eab95d4851936170ca9f8d1c83571a8c35586ad0d521a6c0d881ab24ed5c9e2368a4cadeb193c9fe542983de2e0a29cc6a30d3614e437c517d855628ca29cc5390d461a6c37e874f2852076c8be94890e42487a8e1d12f238545f635186ad074a45f41a1913704a60adaa14d70b0d461a6c37e96f50a721d3cb95953f0d5a16dca14972f18ca31cc2e18bb9074a0d0c12982b701b65c9c63b5429ae165cac3bf82ab28511dfe2db85b90efd50a630f8629285231a2b95d72b2e5a31fcb97861f0c520e9414f572f8d461ab406b82b7074a08b41a1572d99c25bd464c8247061e1a8c3568133282a0ebc687828b068e32bc0f582250f8e1fd41ac82df22ca5092b95d71f2e52507e35186ad036a507ab94d41518fd5c9e2368b56ae43064c9384d4d8cca333a29cc6a30c4e1aac34d86f90dfa5c843aa858f0b0a14e4b9397091a995c9e0f7972596ce154c5b956f58b7a16dcb7a821cae431a8c34d86f90dfa142c3aa56f58b6e16f4aa196f4ae3f1a8c356828f051a0d0ab7ac5b70b7a086435696f50d4609441a1834703625c66a448c6eadeb5c2c2db85b92dea5c546a78ccf05561dfab8ac5b70b7a550ab89c61f0c5250a61d29429035e0a7a265c48d09955bd61c996f4a897512c6a356f58d461a6c37e86ad0b6e1d542ce858f2e26452cb7a5713860a16dc2de819d0432551c9b49706ae175c2c5939715152e5c4cb8d86290d5a185c34d9719071e0e24974817f0e595c4eb89971585be5c5410d971f2e415c8e1048a58ae4316dc5e38a590412326ab8fc2df2e2a086c2db8bc72e162c9c52c820919160e44b8c5715ae162c9cb8d971905be16dc5e385bd14b20874104839119155c2eb85971b2e2a5c6416f85b7178e16f452c821d0412322c3908c96acff098c15e83b3075e59fc92f5715ae162a5cb8a971b07265c62b8ed14b26e55c6e351869b0df15c663aa971783de2e02b8ac5b7178e1a6cb8586a30dfa2e04a9f945da8ba2d7ab85d70b2e270d7c54b570b8b6e2f1c1a6970b054a2964b88c2bd0d7a098c104925f24720b9ab87cc970b86345ab86c5b70b760fa2901cc7317de316405e812d24055c2eb85834d0b6e2f1c4f689eb0c3e1aac31486ad0b7a16ec1af9485152e1af415e8a5904c6082464282e70fca44acaa68379072e0ec40a5829b053e319419980b103124d6ab85c35f0b6e2f1c10d8a9724622962a43c0f1290d5c260f7942298e3336465d83b318e15c1e30f8629045a0a72b82c1ef0ea95c0e2118482a66b142c99a57018c3a189433f52678cb2499a8f4c42323d1431e7c590dd0ade43c270fcf8b21d215c486e4933926640da49dca7f16fa28cc5c0958116f524ce84e83b11f1524c617e8368925f436470f844f218d1d2e4a1874b127624bc499893700ca01ac498847f08c61d2402680472dbb385422a90c092631d2c49d892f126624dc498806500d6118c23f874921c11d2e49989371262250c3a596dca19b4384866844f1c4d5b761d5873c926724c427989432a2624cc49a893b125e11b42a796dd0ae5548e02680490922548a499c56912620194026806b0dba544c50a893b09061194b7f89330aa20fbc85e56ff8dbe1244b6256dd885e0134024887310ca453444e84871266250c36f84f0a2a3153c2309675127b21943b191990d12488a49cc06b00ce145a498c939127a) (ReplayFast.packedGroup 6 0x346c6a0840f006616dc9338c3309462dec5198209055209e49728bfb03023182933c1971a8d086604c8219028224c468042198b7a16dc10c8c991a82346c0b88c3309462dec4bf897b1466082453f836701020ad493353079a9e491e3a681708eff1a8c34d924682e316f42db936f0c2e1a6c0b8945d260e527ca1197090dea1d54396877f0556543467585b70316322c65c8c6f0b8658aca2f8bb8a93f3404983c171260e1c840c281970eaa1bd42b497091a363504630944f18654c1e0b893070eaa5c246a353079a8e05c41c986f50b6e16e449d945d0efe0aaca4f9581260e3324b15c25b2af5527eaa08193283d51760b885b72c561d54a2e8c99293e4dcaa2ec5b7178e5c3c0b8962b0eaa508c2db8bc70e425172b15d71702e1333e6a78d1d0b86326a0b8cccf0b7202642de825b047216dc2dd8d4f1a3a326c65885c3178a1774694817107f557aea218c7e999f16dc6a78d1d1936333c2e18bc70556294aa86ccf519d6128c614541fae7233129b9cbc72e462a5a4f1c6290d5a507a29cd3232c56553204cc0990a721a6c3a686a30df2543404c85390d361d3430b872707220d8c29c80990e9a185c30f867d189a16dc34d8e8501b647acaf5835f069a0a944f19373127e5c4448949e393c6245aaf5c53901321d3447888f526e5543604c85390e9a185c30f867ea93f0e4c680542b8c2e1a6c39381990e494c1e5fb8d330882345a649cc9317c6110464752678c3e185c3408ccb0b6e16f403b80d5043250aa66ec61f0c2e1a02176c18105d9278eb88894282c72fb4675844119e1026604c816313c60d7c1ca8d0093c71a8c356839b267a471c4f188f12a1d278e35186ad0736471c99e81630c5216dc99993072a1e086c48989d30412325a1cecbe118d209e4632416399ba499cb8c81630332487a176d33d0729058e17686ad0d363374933949f06165c641ca816313c6505463483af073a31c20b1c8f102c5527eb9a9718a82b0eccb738c6498a73144629827917bd499e04c8d0105da520c356869b24ce0e54b70830b02fa04240c99732a4cf520c04c86290b6e0e6c99e93072a1e27c448989d312aa1ae431c966312f533761768cdd239205dc99e51c98d5a1a6c1ca81890615337604c8d00991b332464b827917ed278e65a8c8704f22fa21a1c5b7239216dc88888c5191644ac104954d16390bb617685390c3e185cb8a868085db16b41a182ec8b5b1a8c34d86fc85db14e404c8c7f0d461a6c37c867b2829026629c86a30b721a6c04c82ed0dfa1be427987530b5a323422f926713c633745de9433a2d6233c3b28578868700e421194830d461ab406c814701020944b96834299bb1a6c35186fd13c6108c35186ad0b6e452c1a18347287206c4a1949e383fe1a8c34d86fd084614e437c867b0d6a18e43a9916b119a48642e58033082214e433086a30d5a16dc2dc85bd0432452c11d83472872327c4f185fd177a21bc0ef81dd00c5327e65083b3197e177464f4ca19942177466e52678a721a8c34d82ed0df2323433d971324cd08b6116825ca4cf14e4351869b05da1be4646867b0b5a1bf4a9f92ad28860ecc642cc850b8632f2646c5ad0a721a8c34d82ed0df21d4c37e861f0c2e1a041a2813f191a50e4b8a953f0c3e185c29c868129061984356926704a60ad404096e112262704478820912aa11846495267a55a515c1a2830f0d461ab41a181b124cd50e62dc85bb09b20ff2646c6a305da1a6c37e861f0c2e14e434083450b5a1984187807f0806108420e8c8d051606c4b8a92ad24cf093ca2c94430266320c02192671926324406285dd1645499e2e181eb1a263444062949e9907320c2e18ca6991b16dc2de8219255a32342e18d171a16499c6754c8d9916323464b926783220ebca2143e5872a543c1c542ed8c2e14e430f94390cfe1bd41af9485013216b435a86390d020d348b588cd119648643f483e524ce244c478897b041232542e584a305d9499ea1c92670c3e18a48fc5267aa1a185c29c861f287219fc3a9835f0b5a1a0422f834d013248f4067970724ce57aab83c8cd106e185c29c861f287219fc3a9835f290a16b404c8b3716f2058cb83550d8b5a02648b588cd106e14e430f861728721a0420f867f0ea60d7ca4280990b5a117c1a681632bd6543459b97078c7259ec2e183951915543646587e9119a20dc31c8a8d16322d4c15e89072a1957ae46688370c7257ac73e8b52abd723148d688cb0fd2189c35585b92c6a29d45758b5b057a55a4af5890716962d0c67585612c1958d6b9888cc8b5b02642db8b7b263616b446653fb8ac24fea2d6c5b90b6e2f144e985ad14a62d5c32996352e0d0f9620f83e4a8730a941a680990a7216dc30b971d287201bc4e9875322d62704466897b12aa5cc641b9684ae3b1a8c35685b713ae471c1cb9243a48645aaa1cc35f290a14e404c93730ea61bd433d82a5069a5c748b586ad11a21d9cb988a8d076a0eec1cb9438ae6323443b386b50c721ab41da83bb072e5cc45269439a8be50e41c1c38307295cc646587e9119a48641048c951926172c17382ed0ae20afc903571d8b6e2ee45498a530d724a5446887670776517c0b18394ae0f058c58e541faa1e0e229b9c61f0c2e19f462680db2479026634d85b713e227d435186270c521ab4b838a9906be5cc49b997370616))))) (q (q (q (ReplayFast.packedGroup 6 0x34042ff8c990412223e1c98a648bff16dc2de971517ae08722e4c099042216dc5688d0122d6233490c85c903fe499c2e0c0990b6e2b4400a86ad0d36509487f8a648aab48c453243898b7216f41298238855317fc025855484230e2410880150d5a0e342e0834f122e0aa22e0c211002a0e7c66c45558c3e18a41cf91ed0bfd08461c482110aaa005435685b7072a223cb7085c0911f275c4fa894311ea1f1635a95a28b835c5444742118aaa0e2400a861f0c52084468785c10f8a0a740da97288f8b026400a85b9227e4724b9445c18b8218a430f91f90d5a0054154d2470bfd084600a85c1120e187c2aa83890d4616dc30b869b194a084437e84f318b61d54340845f05520e345499433151917fe356945c855308441cf8c7084230e242aa85c101321ab400a9247072a2f5c90182a9042218a430f91f906aa3364612818918d50aa600a86a30d36339ca2c42118d5a00549238395240602645eb8ce3002a1a8c34d86fd2a7e06242db91472bd631a46328c7313aa10442ff821105560aa49b045ff8f8a1efc437876b055e17fa923d6e11225338e0ed8ce3072a480e00a80990d5a1a6c5eb830a99cf54fc37e4ce3802a5cd2612c015024e04b461f8c2501d206f40e380372e4131c60ed801518e12f5e314861f23f21aac35685b90b7a16ec5eb49078aaa170454c89f10c52187c8fc838901321aac35685b90b7a16ec4838bd7a27e0c1414e829b0162071c0e0935a920f0e242aa85c1153227c4314861f23f2223e00a86ad0d360c2c0c9817d021251fa2e0c555002a16dc2de82df0b822f2410e888f14b517062e08015069e33822e0c6a3002a1a6c5eb86fd05760d3c66c85c122d6232c3f489072a7e336a2e0c5b70b81329600a971a990f5bb48b54095806e16f42dd809501d600aa5ebc36b17ad316e3a9970897af0b7c2aa839507111c6613187188aab0e241c983890aaa005467180150e42337a54ac74d0cfd17061cf8b1c8aab0e242dc85c10aaa0d3c54a45558c2e1a6c39285b7069e0e442aa45c187121c8400a86a322b90e265eb8ce70b820e2462d869b0c2e1c9c00a861f0c521ab42db8555060e586cb8a96972e31155653589fb152648dc3a68803152e21fc9f84389802a335c2aa8389069e321a2e0c01519ae15542e08ca524a2278a652c0150712335c2aa8c879226278a1c4c6ad0c520e2466b85552dc2543a2e0cc5b0b82310c00a85b7037a06c40e38c572e3231bc606808b051602dc65280ab0f0e1f046438a93153229ac9b886b51916568c9ac4c878d5a319e2db85bd0d36550c18345c198b6005466b80990d5a16dc2dc869b0632329489f8307191634044fd8a93153229ac2e095a298b700541a78cd68aab01240258554985f30ec62785dd188d2f5e2dc801501321ab42db85bd0d36335c673834f152a0c1c89f8ca50632310c0d895432e31223e1a785f18412321a2aacc430632329224ec07d00fe0da2186c6ad0c2e1a6c1c9830d069105c663a8c670bba31fa00ad70d002a05c410cc2fb043505c600a8171069a026430f85b70c2e17c4568821901fa0bf44988a9304b60aec33f874d17921ae42aa82e88433127437a849d013216dc2f88ad10b722f144ea8c2d245e516400a821902e219845bd81ef177234a4901924717ae30bc252849f1a7a1c845e4931b0bfe232c44792f50f7e0aec62d524789461404618936103be064460e52039a5230ac68a81311a2e4d840ef819118e534a620884171a29316e62d8d29293232b42518c2098b7323ca4c8ca68be3127410c8099185a320c00a8c5b126217c439485dd081605c433092029263050449852038b7202646168c83245e2df437a85fd1a82223464787c703d6089a62dc365248e086404c8c2d1906316c39485dd0b72185c0b8861f04b619fc5be86bb15aa102c021922f28b200541a68a950e9a1bd415d8bcf1a8230acb879641033206140c89202a48f086400a8c91832e5c3a62dc61f0c2e05c412d867f00fe086404c8c2d190600542dc85bb0dea17c41fe82fd22ca50f2616c5b90b7a50722f8c171002a127437a9455043219842dc8043048617c45be8d4103de30ac68a8bbd082e04c4b8785fd10de064403181df288517c60b8849d0ea6127404c8171002a1bd410c92470be2090c1a6861f0c2e324428c970f030a0644a218cb100fa01fc20d83690d020b7c1c682a5185a2c645648bc30732490a616d46728aa316cb5b8c2c996316e42dd83fa99231524b874bd587f63442394cd110b86324224ec61702e2187c33f97150cfa036c12d80990d464eac2db92690292333c8f540158d461a6c00a86f704324c1ca29849d196112866758c8b194a10442e194990e5217fa24ec1710e9a005410c8661013216dc2dc8ceb08222f546458cf50492170c24e84a1178a2b445e485ff0e2a1b4444788cb118a1efc97a96470576083a983c01504321714a868cb09a83170c694cc950946307a658c5b716f6516c67545c58b6e16f49b740158dea052410c817101321a8c30f86170b7216f42dd869b0cfa19fc39393ab04b6036c11c8015002601bc01594e113ca32c42ee8d288433353c37a8d1b01321ab42db8d4128464c1c10c806b00e601f41b48d0112620bec6198c9909462dec5598b830b8a28ccad18af728bb543c8d154239a020954657804304b6332c12c8c990476) (ReplayFast.packedGroup 6 0x8fc2e08c73025a344c65294570ede1e1c9d78c7119d62fbc0c0936918b2339ea488c0e8b83319465e87f50b9232cc2e08c7128c63164671c1791a2d31c62db85bd04f24dbc6474c6598e231946394c7198e2303c6718bef0fea309465385c90086515c6898cb3005e04b4b8a8c8f29d208f43b787b308c20782671cc71181e309465385c90086515c01785b70b7a550c647823d19d6060462c808b031a31cc09694ec895b038c2564c91830a345a638c0cd04b60a3c15b88df0029319667581911a2d172668980c1018a1722612d4571a26309406380bb197a0a346074c25984a30b41998c45024a22ac187802f22c61e7ca384c258b6e16f46128cbd2a86323c62dc2491a3530962db8245191e457c17d8cea8feb1e6c3fa8c2518591fd63cd80fd005e329c0218c650fea31140928c7119221dac62d8d130182339c5f74c5b8fea31140708c5b0f36108c20d8ce31a29339e35685b70b7a031c0628cbd18e6096caa1818d028a451262dc7f5188a1e6c07086a30d5a1aa42dc869b18b63454a1e927919c7528c6884c5b8fea31143cd8149115212bc62d8d19196b160c28b4c91988a16e42dd84031a36102c68883fd120f12bc45447f58f0a241c6858cb5197a1fd4201825b027a31941b48ca700861f2401785b70b7a550c64781eb047a089c68d85dd1a22107420d8d151a2604c4648876a99b31e14665c0b529891fd6665825b027a012404081b1038e00d46398c0f17de1fd4a624ccb8b7216ec03c80cd01b6303c689844f17a932d64838d0b0c3e18a415281c70539241e1cb861f0c52241c14d4ca58cca346a483cd1d04b604f46328ca7008600bc4838d1b06d21bd41218d1502621dac6488d13193f19ecb1542a18b7216ec1504c918d5a16dc2de869b018a03046398bef2a864502632cc65194d3216060876a98cb3194638c2431a35319618787c9290a539c6474c5b895e16e42dd84b9097e34545898d10984b0ccc18794711889278e02182430ed522ae0218041194e0ccc62245ff8e4a17c60c88726813317fc2f88133025231cc622804901d206bc04c45f18be222ac4f182412e2a010c647945903d64a82455c9e30482010c2db85bd06320c4c6228d0b1156071c0de8c73181e3164aa181330fea5244a2c92f093c734742018d1b28ae34a406d867b294d1fd605b94688bff1fd4639834d2e2a17fc18c8c451856323c0f5869b025e515412080430d4617c448387610f8e089c68d85dd1a22278c5ebc41d0df9278e2dc85bb07fa50e425784e11a2a34642b694da920f346c2018d290816223ea1c8d108feb5c5445585ff985604bc1208c8f03d60b8c11287c70fea0d622f9c0e124f517c612085f3191e07ac2f88cbd0bfe223c63987c711560892447c5ff18e6223c60780b50b8122ae18c8313188a06c4685488f8bfe31cc3fa85f3191e015c120828f1a160c4c1ac8ceb05c6062461545ff875e02dca348d0a8be75c5465e85f1818602fc2e4cc730b832fbc2aac18d19d512b6096810289430ecc65e43e584820c64112436f8c3e18a41518389053d0d0e05b80c3180d0846a468cd6813300dcb85401584220d0c04c8015073229ac1a7836e813308441cb86290d5a460200ac211072e026430f86290b72005489f97150535005600a86ad0d360c2cb708211072e026430f86290942012c1c483e5053d128600a86ad0d360c2cb708211072e187c31482a3008e0f96084947c86df285c2db8b1d002a16f410e85f114d50d0e04c84a104220e5c30f862906860e2415185b915aa24ac49685b715a20054351869b14165c5437e84ad06de0f941d78ca122c24ab21b7c0990b6e2b4400a86ad0d360dba1f2d7150c521ab434d855506160f922aad7150d5a0254a9f88ab2392510a256c4a101322b6c1a197150b82499c68044a189420d0cb8a8099141616dc5688c990412223c68044a1813216e456a85b715a20054351869b0bde2b643a686f8868702642dc8ad50b6e2b441088015194a0d0c2f78ad909421d3456d44a18c3e185c04c85b915aa16dc568801504220d0c2f78ad90d02117c65286a30d3645ac46787650dfa316c2798ac9094232d41d785788943026400a82110686329462d8ac90d461a6c37e84f30b6e2b442dc861f22d6233c3b2861715aa17bc56c868108be0ec42bc434399c20eb46654211813208441a1869b0b6e2b4400a86a30df654fc68e8aad07b22aca1b7c3070aa90d0e04c85b904222b542db8ad10b9217bc56c87530e9a2b242568099042224ac49689e30132084456d85b715a218e435a871311a21d9c46787650d46005434d85b915aa1bf427985ef15b217cc1b7953f29120e24b8a8a0b06861282256c099042216e456a85b715a217242f78ad90e9a2b6c3a98ac90d46005434d86fd09e616ec8b588cf11a21d943b3836f095a44fcb8a8c9f083a0fea256c099042217fc53285b915aa16dc56885c90bde2b6435180150d361bf4279875315921d3456d916b119e1d94468876706de076c256867b243e54fc0cc8a0b255a505464244ad813208442dc8ad50b6e2b442f78ad90d46005434d86fd09e645ac4658849119a486430f86170d020a949218aad095a2aca1b7c61f0c2e15e41b783b88bff08442e486a3002a1a6c37e953f002a1ab434d830b013216dc6488ad08b930264108892b0b6e2b442e48adb1416)) (q (ReplayFast.packedGroup 6 0x2d405981710a0600dc2118cb0806f0c3401b806f051a30340c88c1480df108c241867b00de162a01bc30d068a0e24617803717b2162e60b8c110bba301201bc3890d5a16dc01c96e1006e1ca46508905069e248201bc6ad2dc200dc01c8caf284a338418c88f6861b108c35685b70b720c342c583450b362f6401c803713925b84492890d284a2f6e04c83d10b86320c956831918712f6602384230d461a6c64e86f90cf64e8259ec4f10a2d166e1a280990b6e16e45ff8c17180a302418c8927159624942e18c9d04ae300a186c0990b6e16e41468cbb182e00e4186458b8846120c33d806f18310c364e485c3180501be0a3825b0c2e011ca3591e72e2a0da4186806e8a07108c0b889cb017e0d0c0598c69090619ec640417193960d0c0b885030b36163463d450381820d0c63b859d1a7505c64e580c106861a8c355817109da13ac150858b18ed05c64e5834317b62f642818171186e1654625450398f2165469e41718ad202fc05a834300ae016c04c85b70b722f746008c6918ea0a341df84bb02e20fc459e8b93104a0f6442b850297bb167c2ca8d4897b3272c060834317b12f6e4e580c10686086c5ecc1e718ed298620d943c93972fdc1a18be103222fb21a1c05b013202f405b834313962fcc5ec828d17f62f941508bf1077e17746328bdd1a1e2f7c0738a6117b60fc49d8944097b70a845f884af097e12ec5fc8bf50b06108c9e44a61939602f46328bdd00b62fcc05b8bd906860a345f28bfb05422fc42ee8ceb01320efc02380b30d5a16e434d8bdb1a1612ec5fa842323ce5c545f4830b068a2f8c171831914c1343e04c82a117e20efc04a81c317b62fe425f8d0ba99222a2675c0990b6e16e401c89c90b862f8a632c0bd13960d0c05b8bd90d46187c14781c90e7e00524e5c9cb26d231925f3c4b90221272e4e583430d461a6c2d68c9f0ded272e05b8be70542304404c8343182e16f42db95431806170c01a80b30b72108c6758bff197630142ee89cb23ce0d146048319159533ae21180b30d46349423f94af23760052673c05b00b2224c2fd4cbb80960e248f383448e5302641e887290bba320a5f3c08d016645221a1c0c30d561ab41a18be7008e023401a918d197604346648183032a03ea65dcc3d19920664a4581c71975338e071915a99b7101c8b14cbd8816458a654c5b70b7a50d4aa1922e9027204ca384ca7a9e21daa652cc73188e50fa648c0e30ee1323e33082b68017002c11244a1809212825f3c0c3017a2f9a624c135024e3122639c045008632a2638cd5129213196062947698b718a414f4c59824a5a4a3c5c7cd0f15311e1998c2c988b12242554099ae1a0262615cd4f1a9a34ea612c8131151162e2c58d3a91fb23f461284b50972311a612cd21097e3122607c04901e21dfa5f7d37901412f5e08887a317ab218428348ab817a51ba447c6a30d561fd6024804d09d9172602392fa8b8319ec9d444a181d24632184c1c909d9026604c8d16812b011c04a421b8b7216ecb784099813230ac0cb8cea8133026410d8cdb0496091c65e9715191d026604c821b19b604bc1848c4501c2170408185c90941170610d8cdb0b6e16f416f87f48943010410d8cdb025e00bc3c9945722c50c2610d8cdb09421e4c1848c8f0506170462c477f8b7a16ec01a96e28613086c66d812f09421e4c07e86ad0d36309416f83090206038c6488c58894302642e480991a26128410d8cdb025e00bc351869b22c601146888bd7005e026468984a10436336c0979163008a32c468844a18806104c203888f1a29026610d8cdb025e03f4356869b0efe3164071809905be0c2c08197150f1a32f43c184a12c2e303a250c21b01fa1ab434d809906165c5465e8cdb07660eb4a3a8c728133086c66d809918e6128404c8c730436336c5ea88ab181d2f561d7828f1a1522ae04c8c730efe3164071821b19b604bc45581030aab1e343c182ed816e524204cc77f18b2038c10d8cdb025e22ac081878d0f4a187c2aa8099194e0e241a282ed2e3e303c0d9811f074e022c0a991fd1a3115566128c8f0efe3164071821b19b604bc45581030f261df465e855517de09e45ea4c258b6e16f410e4bd5810e02fc05048ab8436336c2db85bd0feb0b8c10e8c8e8eff1dfc6718c728eff086c66d83af0766342c65e828b0132329a2e0cc9119d50bb62cf8d1c843733ac64882ed0436346a176cbd518e61fd462c80e30b821e3c455810284371fd46598c5905da2fbc3bf8cbd17aa31cc2e0821b115704c44448d148eff02fc638946284372f5463982df0436323c45585c1028a31641768bef0efe1fd4659802f04b60da461280b5181e0a34a354c258492518c104962b0cc24d82455c5c117aa31cc06c8c5905da2fbc3fa8cb300b6518c6388cbd04b622aa5eacc5905da2fbc2e087f5196651946388cbd04b6036c455c2b70cf63472176cc5901c61dfc3fa878f0aaa31cc096810305be086c64788ab18b60bb2455c5b90b76100c68d840b17a91dfe02188ab185a329a176c5c118b2038c3fa878f18e604b408182df19d6309465e825b2a8219ec3bf942b05d93096639812d18b200bc061876f0f0e339c0178c73025a030c3b787b3006a03f435586ad0b7a16ec023808d005603ec0e48d1903c215b468e86f51a2917060178c25194e010c2e48c65197a) (q (ReplayFast.packedGroup 6 0x46f601c91bca3db00e4aae42cf80720b3a8f3c0392ac1479601c91faa3ab00e48f951c98072547a8e0c03923cd09ce01c8272a25f00e489751bf807251ea0b6c03902d914ce01c8532a32300e48c851bb80724fe224ac0390929463601c9274a30f00e493b5181807249c28b9c0392479458601c920a993b00e464e46a180721a82880c0392201402e01c91c0a01300e48c648c38072230a7c7c0391f1d00ae01c802a810300e4040497192e22d9a6f5d00b1bd640228accd9904f23efa8a3c70b2c21451624b8491080145060f9954325fe1914aa3511f8072108c8ea51038252043a342c54d0d09180638186008997194c26544718c6a11c266dc04519b52fe62098bf88d1b1c143464d419a82026287fc5532de539f631d8e7ca18b15a48ac50ab8d765b6a13bc60504ed4296012911ea1471ae4b2050458d6e56fa80cc6b72d8d401e31e9556994301146504c39aa7e30e254ac46315290a8601f82a09f8b1ae4b2848bf8ac222fa0b7c16f29013e9635d96d29f0b18ecb544f7d8c76572a42ac63b10a9040e092810287fb10741fe4f67847a539a776c3a32b353ba636292e89c0f1b1496e4e038d8a4f3a183c6c5060d35de2af96fe91b31d0c46c4d518d7a51126a6c64527d534a60b091be9a3b18dc9f64d1b8e0a576a407c80f203134663a9954e820703840814be9888254943bd80a3000600345f4408f811e569266dc0c519b5345e06a95a529420adc04886729a2b110460c4bf98ad62fe2689cf71075e40fa688c2bd273618141b94d0f8c22183c382848b0d1a58ba675c6c1230d1cb6360872c8dc71b8c2f64ce3a4fe27b2670c065002e4522276c6970d3a13b2662cd771efe11047be4cc38c920d2265fc4bb1c3132ee774844f1dd932c688293e3222532be94191e311750c2e362830a994f12fca374ca188163022641c02d194d31d605b8ce298e302dc6384c65877e10141ef4c59805a03043b64c3d84b20bfca0493b29873050c21085170dda5374181849307c530be1b0936a98471b9c08f84ec8b83108c2e04c19817a52f260bc40d082a429260ac6511086118cb1c4a958852194422b493b96f60af429c826316f6082431e8c1512761fac3ec827d2aae0a945c086470cb22a5249dc2bd16f61af416f82e726da0d3455986c10db64e5c37c874d127530565bd863d170625f49cd890584c60af410486bd0c7a233446588c524321f643f4912b221e09f4b6c965105d60de4208824b025e324229cc6bd04c6241491d83ad0a71304e6098f79075a3d9a609c3b320890f6e20783da981300c49a14c0782560442602c26d0535300e01c8c0295e300e45784c03a3ce1be25ffc65d2b2e52b4ac643378c8a0cda5fcc1310972141c90688a897e700e4024921287fb1364079802707f92fc618a947097df1adc900957e97d300cc220840d25612f8e466871697bf061481b4bdd891a14825ecd54d041244ac8814a618d7a4c3a4f5d68513cf45b4ab4405780ae3814703844d1c05274e21791772ad12736360874f251526f690781e093730e444d2c6470d821d3439349a18caa549a4cac2bb12a926361ec897493031d34b7449218c8e24824bdc7210b1e1d524bad111242a443a4b8c6b5242d25960208c5892c31b5c37b44ab85c212aa4adc041252125562d791e4927f12349ee492b8c661c5a489c44129d101b62bd858f0e6d00e601c806c91e31adcaf440398daa4fd41d5951127aa1574b6b88df0e82152c4788039132a26e44de803b8d6e18ccadf4039807200ec48989a113ce1adcb6d96c7139a18bc2e9491388ca244c4d2898d2ad213d443149138d6e18ccadf8a61130123c64ad896512c225c44ba8795891a18cc9ee40738c662982038cf7d1f0a394a036c93f0f2a274c495891312f623c4104895511e201b401c80710e9a0adc4f5807313830aac7d249558f2a274c489820917b101ce4f5879513a601b401c803b00e6151c4aa848513820f642368fc497b31e544e98039007648ac4aa49f184da59e249fc92b122627c4478893f13a60824320897b0d7e1c4c46692192616255249fc03900761b0c2ea492ba46624ac4bd8bd917ba24fc4f84bdd8e9a27ac3ca89d300da00ec038839312aa23c415b83d90556401a5ecc06d00e201cc5ec89f111e25a24b1489c10c8e25544f582b7090a0aac236902c97b348cc495897b127f1adc47895a3249a24fa59ec551218929862a896cc94530fbc8b947198c821c624e5c085016a2fbca6249c98d76495a492c3fb09e124863a696ac921b1b9c08f84eb2bf61abc9984905ac664c8a47bc3d9221d1e56363957c8e531d3c99a45c98096012435786a50695166e02580470c56188c151458b819e5bda0b5c16b05b6468a281c02d007e5122241c79505050a8605d94e480df18ec9f0405780ae42ac22790a280af115422990a0806f00dc1a1805700de0664637406f868631ea02bc037031e063467c4035806a16f42dd85c8806f0d0c02b809907a2272c05f803700de05c410d82a1197e31a461e8cc5097633240c58c23283e03849dd809f14510c36251938285430a840378037193e49a2150c0370b5905c635186ab14c213b201bc03700df272c06080bf198602d4609834318ee0a34351861f0c5251849ea8014806f05c44e580bf016a108c2818037180e0a840a386a30d5606dc59e40379396) (ReplayFast.packedGroup 6 0x96c185547f862a1fb2a3ed0051ec20ebc80d547b9be23d847338c751e4951a606a9468a8f3118c2328a1e8bdb19742f64ea9825a3aa2a3bc0b91bad192e3258092a8eb013420c8080a7e315c49f850dba1b615c48734dc7807e371aa35c27927bd044e07081129d5304c40928ea89c6b049c09a8e34a8d3004c9404cbd808a32f2a2fc0f10241517609f8516a8b701040178761120f1e6448385168c4319843aa46198e16188430c87090d021d52829cb0f07322b0a824c40d2999400620e85169fd303043b7877b08c2028a17cc6c505f21ac27efd0011fbe093411f8fe89fbf40047ef824320054006120824f04963f8a632d3a318c937ce09f92248f034004824866520a5003e90384a30012003c3c04d8b9b16272c6f95459a1ba36c422090b6a8ab37c422790269b4b4334229844d1c1917fe95795b68be31d0436086d50be21ce430a85fe8e4b35642278da48be31d0436086d50be21c9430a81b90e6d5126123824b1f512fa62068be8a2b3456480945f18e821b040dc92850c2a17c23b4c263246e1da468e48b5916a1ce28e2c4650ca210bc22b91c52c7d511620f8484a53b123494e96a0a32b142c8ca544384c61904af9837295fb1b0c57e543f8c6a20dcb378442a1731d1c85c543d8d8a16e437293d6a41f1b5c9075439875a497a8f4c04723d150ce20b824f29b550ae0fa82169ea3039c2098bd69ae735cc13c8f50a84b0354a11c41f08f934ae09a8d2aa8430384a20541f897603849c05415828e145a979c70325e548d6104925f246a4cfaa06c529039d4fae01093eaa81307e411c54058c2e1c929fcc2bd058229929f8c4130a11393e2b88e869ac303340404d5b9c9e35840628d5a9c9f030405e8e4ea7db01240258340a7d7007c16e5331a60255bc1f19330a7d341a4af1907aa23b1aec88e9570a7c707dc10e4bd9857a2f62933d68507b2499a9f0c6bb0d7e2a4a9d6d3ad21c122065308881221d4f7e2e18a2ea79f0a347f953c989722f5a995d3bb26562c529ddc46308ca2b827a5cf251e7e19947a54d9384f2364a9d0ca7f146624ec57b536f8db21bda9b5c4531bb94d6e70a8ccb1b514d662b7856d21ad4d0e0dd819aa66b00cc018802d1afd4cc60fb85d6a61f163488450c5a3fa4312980c02700520b728d3c54f149943168628ba694a7170c208936094a32a8415d8a6a949f1b14166838f234d291e9cc914b260128e62a585a8945f294c4858a2f261e291a517c90b0e821d1c5288a4f27ea28e40398a2e8647122c19153278d8a0d7c37c530f83de28ba985c2bd06e548c621b92308ffb15dc3fe8716a60f1b54b6b407580ea0da2980c2cb06be0c2a29cc2bd0a714bee52c9727144d4bc6245842b07b24cfc58d922d110615ac41c8442a45b0f64916933ea5d7151c52652e980fa4baa970c34d06154b760ff830aa30b190c8c252b18c7e4f6c94141d983aa07640f1812092ab0af44aa52ad974a46645a852a185f6085a5ebc12b17ad4a4606094bc913316c41f788988f0352fc2208780a517039c0a9527b8b6e1b0c3585279a64e4aa293bc2cb060d49d6017812d24e3030c3b05257828653025f3c0e717cd494636b924d8d861be2911c41b2a31483e360924527d217b437b8af188462bc27b3ce01294a56dc2734e7fa8421e126d0c42b280a488a049c093229108c6118960093cf094c913475f80861d7c7b349e18d7a0824b3f97112ca20ec4b0487e48f170bb43c5822491d7191434048e78e0a5a42308c6e90d9111160168031006618fc38b88cd106e1f6422486110502239c22288ea8cd31ae43344445805a00cc22249dd8db2142cb5c49d98d6e4944963963e938f09641b448c98e2a1a2c46449b591964c6a2abc557250d25b6019896d20c926762a389209247191432c867c84f70aac016803104f5242e36a951091d31d24a1b48db8e92599a364c0ef2b1519a6018802f2c611116236844485cb2784334890b12460b92334d24d13ba19a44ce8545136a1d0436442e5a49a2774334899d0a8a26d42f289c711b6483c50a8031006600bc15e82e50fd6486488788e8936b236c334899d249a27749078a150a8a00c4019802f0726242c47482bd04c6278449182e50fd648643ec910f1a3a271cb0789d8924749344ee834f1246253e3a088b08cd319a44a7496d805a00cc0178da1032639fa334c9b5121600b4019842b13ce112441a884924ae19a435f896c8cd319a44b65257891625b24f3c64311d126d692689dd005a00cc1c9894f24ae271c2f28547136a279c222846d134a27624f3d24d13ba0e4c92b89c712da17942a389e71369495e4a7802d0062495a933d3df221d495e7be896ca4a3122c334523985d648e41405169a2d25a82926c94f0c7e493441b88cd0e3625b2926c02d0066569a923c6b7091619a44258837005a00cc31f9338a487039c0a8523d8d9e0fbc3298553085e123442084569c6f04ac0988e36807300e4a3c44a1807212828f4c03923d148ee01c9486855300e415452338072543a0d5c0390355470e01c91c2a46300e4aaa522b807254f2912c03929c1485601c9300a42700e497050b9807242e257ec03915f9483e01c95f0a41b00e4a06520b80725672901c0392b7543b601c90eca40300e4b1251fb807248920b2c03902c90db601c836ca3f300e4aaf51f380725622053c039014d)))) (q (q (ReplayFast.packedGroup 6 0x305c12e8ec706030494a2d425d8cc20aac97d41f9a12640a41d6904683ef367c3308daf0c321bbc06e81f7009206cc08f84db09a204748c086b127aa1d54a73871f19d6143c18082dd245607e412e41f79b3e0ce43308daf095e360c2318d870cca07da6c1d0290556360c1d68d8a9b0736746ff43398cc20ce41d587548673367c0dc92e70e3e03746cf81470cc236bc0dc81b10c321bbc28786e919d6539c0f28dd7251a0ce47348d8329e2119485d4339809a133c91291870d624d6412e833907f7133c912923f26b20fec117825c9baf4b4ca6184f09b5f108ca904d9f81ba06726c1d0d9206a19948774c139d064d3c775480f839e135c0ea40dd82ee03720fbcdaf1df63884747904f213653b45f840dd81ba57e20d4cc1328f9037633080dd03520704407815b819e5c0a06ec17702fa1b64377818129a20374288850f03ee18640de8dd7038a3754330815b099e4b4c39883ab0cc2539c6c18fdf1b3d360e6c18dc70b0b1614725415b837a0df40e296c51cca00e404086b102b64c041d4833905961d5412e928d27c54c0698083ab29cd3996b6284f101020f0c0ad41f7a9a2203a0adc06902b6057401c802b0d6207e40fb825c9bdf358c13c8ea09b0f361c7638def1cca53a48f788a8a9e30aac52654ed8f3e1e24665528b81164a2aa73c3930ea9539681694e1889a409a87ad051206e0eb484e5025a1c243d481c4e69a04a37bc22790289cc7398c73454db9cca19947474ecd8266049c7664e6b825a39aaa69cac9069e2a32a67c6310c6e28baa62c423299d42eea6290baa19b1b043934da59b4a5b7486654cf819e11fa7ccc24704823e62a66c633231258fa9b5cf8326d63e32a64c58d08f538ee09681271c75492e3d7924b0729531622a8e0ea98322c495154af8292145aa54c42323e9529e05b80bd1ab1527e36a8ffd8cbe1ce2725d47729aa3ff472543c7878e126a925c36b24955066a0c903a8c031adc30051878d361ab435591869dff3bfc76486651de150667f285dd204d37566ea94188ebf07ac3af549984823fc2a46c6f901de0c0a7d5c549200507ee7d582dd03f60a72a45c0691805521e12c92c89b6b36246da86651b513a567338e950cca3a1a9d6c65f2ab14e360a194cf07d64b4c013927b05ee042a801d00321b94bfe36092b987261b22801d0370cca43ca7e6c6c119c3034c6708c0281231b5404895109eff3f3497f8e829cb303346014e2f81a6024a3c0ce591ec10bd617a92c88b0b1e04a4340918dd24f542c29137012206b433093a7056e1cd437a87410cc244dcb8181611efd1cce29485488123158c2c29137274e02440a1851725721ccc33082b70e821bd4b8187351efd1cce33082b70dde1614b8187330e6a1c2c0c581b3036e512c9c68610812316143a087330e6a4eb40489369200502462c287411c5e161439a87330e824eb489b8661274e0adc048819ca75b44dc33093a7056e50540d981b72572158c2a493ad01234524048829ea75b068c8bf8395271b4f2c94f50a180823b9a804c6ad0d56402283cc0e92af1418e0b08548a083351c699970f1699400e717819c9b8f01046e34ffda8ee3ff4a6a4fdb884256426c1c033005a360a7d6c42125a53e6e09f945e9ebb424c1d790468f030ecc3c08f5d208d3c8e791948718e237ba7bfc549101f203c3984f5d8ade51da717c5630a91367e6cf8fad1f360924801480f901e3f6c82347319eba3dfa1c0c3810d5a187c967837d2d610e0638586b10e620e04ac396b0969b11942318b4c9baf38bc6eb422d868252b49f6822d01013ffe7da90790b86418a7fec411081642826cec9cb1b39398e09681331cc53f6e7ed8ffe9cd304b40998e689ec73d8c8208ffc9fb719947ed504187660ec4820427584ea272a97fc2e3208d42fe31986372cb532460968c90a0874dc412b92c90d613fd610b938d25fd316e1948c5b0d6135d612a83292811355e6ab8d749c9742fc20290ac9b8f01146e34dd79bae38ac0948e4a9fcf19842328a6e9fb70ec41d990429b3f3eb49d64d839b3e360a6abc0c31aad35d66ab80c7017e35d26aec02f006200b46ae4fab83f20ce416e439dabd60e745174c17880e305a765cfab048e093c7ed4ebd9d7a410476f83191fe93af67f38ecb06263af27f3c31506363f9a804c0fb201148fe2dd923ea9130314020812729ca534a7aecf5d0cca3e226e0c0411b8151de06281e10f661ed43b78cdb182d3aee0208eba9bab030c6ea5419a8323752717c12d1c5d1cc6385873106f61ac2a0cc0c728ed3eb6126824504963f7c7d64da38556272a6cfcda30cca367a9d6cfdf1cd94d669f1821d25ff16f43584fdf847650647ef4e6d848e093c7d34e639cc619947364ebb808a010c75d4dc1808600fc6e04fab9f5609248274dbf808236fa825c04b04a60202762c0e329513b0e76184411d89405e9ac93ac9f2b187413592fe9b7f00fc6df4f5b8492090c7ca4ea5a0960ebc84a4ded818a37b26ebc12f025a04947524d61808e35826c2cf251b1234548114013802645226b8c31906b1355e6ab80bd018a36126abcd7101823d6a6a9cd571bae030405d8d529baf35d405a8dd69aaf02f406280b71aad3ff67fe83af202d4c9e36d93269c5f04cc0938e2ea90f40d42b79028a6cb011c06480809bdb02dc70a4dd5a6ca37546f6548184ae) (ReplayFast.packedGroup 6 0x2c3c57589eb1639309617a8c250af22de4630cb7317062bdc51982630c82226c9ee88cd0d121fdcad18b7d24922aca612c57914d12fee6128bfa96232c445704a6985ea13cc53482f509e630945da8b4b17f6313e98d863f24fe23341e89680984b55a4ac7886b263a2d825fdcbb517522d2cb1a931a94d32f0c5d386b709162d4c31f87131196212425383d107b249fc5dc4a1386ca0202482c48b225a55a2456d31f2ad118e6ae186ef2c9d17a62b0952321d9133e08f84ce85eb025c2f3836b07221d5417a873b02d21b64b0a85610322548c8c890550de6570a2f3c0970bce599404b84f317022ecc5af958f1781179e17a857989221b640b085611d9a462a17acbd117020bd45d944cf874a4f2a17ac2f50877122ca00931a85eb153c5e0429395be284c583898d14d1055e34c86c30c8a055ca4b924c852318e451741f9919a2414b754157866e1b0c93f82f525a903762a786412089025e04b80dd0cc2055c1c981f921ee1d04a60971a83f3005404b41f781320f44a2b8c7f1a722fec63094d7189d055e06e80972e2a3abc313809907a2055c2db9041030a39a20abc6610eaa34ec04c83d10b6e333c5a640978cc203740ab85e90e821c7c384850f07260a9427981f7051e55cc14682932306179c935809703b606dc8bd81f8812f055c0fb85e90e121c8436c92ff012e070cada409782ae03740fb85e90e3e1c2414996650a1e0a342f3926b012e0a3c36c86c107260e448bd843b092648fa0fbc66101ba055c2f487410dea43dc2878393054a13cc0fb81db01ae05dca9a904b23060a4426b81b9068207e2148c1db054a44a40fcc4d50ca2533c33588ad115e1d943b383bb0af2534a0fbc0dd02ae17a43a086f50e421c2436c92ff0d820e4c75784af03ee133426b904309aa07e20fbc0dd02ae1b0436c850f07260e4438481f709b2133c908828b05220e9491f85c683ef03740ab87090db24bfc2f487210e3e30940ae966503ee075c2788287092610ea0fbc0dd02ae17a43a08eaf07220e4c38486d925fe1c8438f86f5184a0604360850f09a2047c0de81f709aa36c47ae8cc49b63369c7078d4ba9d24de46654c258e1207540ce82911c5d17a606e81570db21b0428785e90bff011c72c45e981ba055c28786d91f9a1c2497f8eaf095e4fd42f484d709aa30922f4c66101ba055c28786d90d8224947e6870925fe0e4c1c88eaf095e352c0c285e9255e431c2ff8c2514de51649b58b4d2776278450f492581ae522c5724723acca0e4c1c88709101e06741d287231249352eb32839307221c240ea911b033a44a426887230d62249691f828727d610ea325cea51f0517a626c8da48b8f17a449241579d5e03743308157008e033414793f50eaa171c86e84d588ca13522e3d3f50cc21d5406e8191030a15242b08ec682af3abc06e866127ea1d540ab90dd1c46171c3258db103020634407464b99961e14659846329d1171e33087551a960a441cf8e631b62034caa38887072a192ca5585c69cc7332c3c28cb31cc653a20abc191030a1524407815709221584761839f1d9b5b1491883949d8f074c26d850f18060e0e34f86c507053b0e248960c9d5f198406e842327510a1e14382910c593a5636c8af09cdb18cc8c4892a9cd3582c2a44e65809204740e391809cc711b426a4c259d0e4d6c6128ef09c7b101c6854db5877e10141f84d658f06332a332c56f03c118867618d64845b22a408880e71c79056e2a793fe81bb03740c886210cc208b4330847b0c42056c26b902509b203740cb81991d2a04b40178db51aae398ca72824d0cca43049cf877b05560ec4a329095037a3d2a731d0e3089a433a3c0c5f907b9056e06e818502b508b623d878082b71884a6880dd02b606646da415b8f0212bc7a5822d1dfe049c07381110f3632cc0ad9464845b3bfc09388ab01ce0444236822c8c434fd43104e3581ce5102710d6212401188606e87210c4137fe043937697d303045f441ab836a06aa6d7c5612429132e38284ca8fef1c143fb4da3826a4fc2528d3f914a1367e323920e97cf04d45f34d9d8c6659ca6c5c23d26f5361e1c690a4822704940894d83849639b2675c12d1c69320e12c92a08b8316642e047298db21ca260bc0472475304e2b18eec92db18ec89c4165871a05922e8c6c70ba11cc603e96ae8dbf00bc9724619874a46f2308c0bd1905161638691fa89ab118c5a942f78f3222a212eceaf1ad1056e155902c81bb037437a90030cc2056c330842323ea037437a825c82af135426d81d081bb055c0c9815726d203720fbd23f07c503760fb8157031a03742c287311cc60bdc791458589a607dc0ab818d26d21cc473482f78766413c332904683ef1984a54815781ba055c36f81f729a23eaa0fbc1f7031207dc36f94d10e62355ca2586610c321d54377850f0db21594308938d060a0bdc4b68ecb228e134426785850e3b011485045859d9a161236fc6d90e3a07dc60986de8e3b1c740fb94d10db2512c38492b898271a6ca0246df8e124bfa1fdc7170d6e588a19cc6df2b2507de19c81f701ba06740da90f4867307dc12ece23206e368c6d8422da3de30620fccf7f182507de6cf81f7036e4b9c6cf81f7019606bc0da81b7008e19846d78619028e1bbc3aa94e70e3e33ac28786e9245608ec6eb928d03f2536c234822d07f6)) (q (ReplayFast.packedGroup 6 0x486a842c6a70df541b6827927f00520f8c24e86fea0ab10bc8bb96a0a09f0cdc7b686fe85530aa40b5839f236209c42cdc439086e166c015504782e6503c9065043a1063b6c25c908aa08308848bc503da2d61c4c3208a2ea06b1ae49794c7f8d6e31fa812c2b925b9405e1d88f82a01f21ac467892aa007474c468892a9fbf075444881d09fab344c830416d8d561a8c0b64fb3a18a422a6becd7d08823eca0b6c6ad02da4b3a7e6c61b0c4619f27dbc6a70df13eae86290f09f2f1a7435286f89ca333ac7548e509f1b529c05a8ddc9f1343dc1ca933d25453e1e9c78d650f1914ce299853e9eff00bc0168d5e9ef7092c126903c9edb096410b4f5d8cf65112776cf5d202e3bb27aed0171f0d3d2e0fa95429e6b3c841d88f348b9317248b94f49883e5642786cf0d0ada3d226e5c041007e372a79bc61b0c461a02791c6db12cd3bfe09581311c651c7e38f86770ea93bee30e86250d013bb67c6856b1f053b3607194f30fcd3b1ead280212a653a563868527051218b272cd6fb202503b6aec80ed2821385e33d87549c1f038ca7984ac9c0b0c548814dd9896a10242834d93943e118c5244c45a16243ac2e18fd496233edc6c9900c924b249470b4afba1d23bf425d90c894f7039ca5149259c1e15c46ec44d589aa2492527c6b90d6e29fa4b3c6c527ad1cb686d8f888bcb1adc35a86b914f50a46320829089f333e44b38e5909f21cb44d285e5174e2f045bc8bb916a6293415583d915f6293c0a5957110aa21a441b82771a352bee5268bb91d2a2a32396c5e5134a2e4458c8ba717822de45dc8b53149a098c1558d1b0d760f64807884b188a03f405344f9a42639644b38ec702c21cb430d853d0bca14fca5286a50d5e121c4d2948f26d211ec7758ecd15f62bbc9958b11214e38147bd8f3709f231c2775c35f2626452c9374ecd97222de45dc8a4d159216bc35d8d0c9d8f259c396861b02c214fc0cf8499021605049e64ec38b5e1c1c15e9501221d3abe36093f69cb339644b34e958412403c8b78fb892ab1c1c4aa4e59934a3962734c1610a7d396623d8e5892cf259c3aa90869a4f13545e0496792ce484c6938b191a4e259c67b81610342026c5c88bc3149a2de43208263268239a435b8489119a4b1468687d924fe2b241408bb903fe08249898a8c9cd341b44d091fe9cc71ffc3b1944294270d9c5094d279a4e396683e8f6d0ae241d2693c9671cb2349c4b34e5982c20684a50853f1b631a7435286f69a7301f4b3e4d278e1a05840d089f78cde27da667c03118c300fc529c24914a530967c590e90ada43c2534c24d22c5259eacc896693ef19d406a809293cf13d470c49b38db649824b3c96720fa3db42b685672109259e5e18b1912ce2e445d3848d16f21adc89d93111591259e58c925d210e1d545e18ba717222a3424682bd0d7244ec38a8ac9119617844a5d249177917fe33785fe924b11845af4723849a091411f8f968cff0b8c13c89f68caf52842ffc6750c59179e32c867e8af3108ca8c44cd813210442028d2685eb1b9c8aa415792ce26cc1ec894a81bb03749fa801481bb055cb3280dc82af03742b095230db21d2c53440dd82ae0e442f3815701ba195c5bc80dd0bce055c32b8ba70916195c81780dd09e62f0c5648a4d0d6e4d0446588490fd2129c1e8927f17720e34546820926d9055e2f385790e9a1b640ab84cd0d821c2417a892103324bfc28785ff0d6206440c287228af3055c2b280dd16f2055c2b284d30bce268406e892482af179c2bc8921030a0bd40c886d90a1e1b043a685ff02ae07422bcc0dd0bce544c5bc82f50bce0374a8985790ce2249428886d90a1e279c3718c608af30bd42f3857901ba179ca8989c50db20bd428783950d8a17fc74a8c03a1ba43c42298e228af306440c296570db2143c1ca86c50af1249658c8ba717862ef452682630c825a7c9a045e7812e03749fa8bc081bb179c1c880dc8bcf037449285e702d21b6428785612342548c8c8861b0c46570c377917097f70ebc84e49258bce037449286578cae57b2492c5e701ba40bc279838d17f62e0c6128b728bcf03741c885e6901f1d047d7474b873e17a22f3d3f505ea1d5406e839f0db2143c0af91a30d3e24942ff880e81bb4fd406e4157809215e206ec5e701ba1b64287815705ea179c06e874b0c8e0a94288850f05660ad404088f504c6020447a801b003a1b041c989172ade256491a91ea8e971d3436c86c10a1e1d2c2bcc2b5180503762bc80dc998b0acc630c2b5010103762f38c6105ea179c288850f05660ad404089af13ea037447a4a6989220e549188ec285eb4fd417a46398c7e11843fe44819cfa2ee217ac2f50db21204534856102e64684a9191910c7131fe35c8a7894d312045348b7916e631fc1c88b8298ff13cc612c54f146619049ee8b370d12476a534c481072229a25fdcbfb066e49fc0ff83d1184a1adc98d890511962b0cb728a88984b2ed454c86bf12091206612966505ea309436c850f0902055e3a6839302ae4e82240c2f5184a191c3a692450a1e120458c8ba7177a1b6421787070e9a1b041c98a8d149a055c5a982bd04c62ee432195c12531120617a8c250a1e13cc36c86470e9a49141c9815718fe333c662958f0902289c4f08b56999f1c1c5d78a4516962ea432996ce998b29d44f58a9298ff) (q (ReplayFast.packedGroup 6 0xe541af81cb03920dba07dc6290d5a0e34448838a815b5c54655922f04b634bc62e8013013200cc01b8c3b03ee1dac3d380ad072a0b7c1af80fb0cc2294c9b08c95183e31446a086de81f71d548f8873506dd02b601b9715013200cc1b5838d1f121984529815518a1025662d80351a5e317404c80332e2a06646108be119562f94917843c806b02540568c110336305c05686ab0d5a03ec04a8c11033600d463e85b90b7a073c1d2941d18d5304663e8cdd0026187c31486ad0b7216f439087550e6a0e2c1ca835f283a0a6a056c0ad182231da63cc735053531de0cd8c178c52311c30f9178982302540098cdd0c4e1aac39085490eaa158cb0640ad98b6025466e801301320f4435186270d5618a435686a90b6e16e42dd81990e42055c2a487552012461cb06855f0e6a10041c58425072a02b45094987868631dc0638c68812b50b462d942d21a1004e2d680130c3e18a404a81bd188e305c1514095a4d20254009858902e2086c47e894900710df61be8d5a92bf06146824949813216dc4a4895f07b2261a009c5ad012a49a42c9801318f2068417e916502e2086c2668ca5183a00dc3a78569072a32b411d8c10995b18a4356838b24d202542c9801318f2068417e916502e2086c2668ca528a615a4498832d245e468263cd269012a164c0098c4d832633e261bc2fd2c79004e00985ac894301dc23f4013812a1a8c34d8c370b7216f4250835f283a0d941b380950d46187c314869b00261d4c728917880270354626801289430254351869b094230de0ce85930ded1286934874f0ea602542c9819f012a035423f8cad093909a66908098812b16b469785690b7216f463c814128a630dc13480eb012a05fc6a985a302160d7ca0e91bd245e51448c94269a1aa31e4a298c370ad216e42de81a124d215fc8e2835f283a128460e82688943128483c8e652c9109a691786a30d5616e42dd803709d630ec134840111f947168b28ca9983a02641e88c6f02c62fb43bc8c56986f31e469785690b7216f40ca817b0b4630dc1af8109283a00d46549451234246f62ad9078a34300dc8c9cc1d182130de0a091650216007c61b918980ea452261bcc37065a33d69b481ce986f307401b8ca9186d31e686a856918f2003e697809919ea33c45f6800f185131e662e8d2f0ad216e42de8c79181e00dc8c49485283a32a461d81831821462663c8c0f21aa34bc0c18c429ceb481c6184c43806e02641e88d011852322c6218e750492259263cd0d50ad2316e04c8cf51852513c62b4c49865a316a134cd2f013200cc1344c379876304260ecc49186d304604c803329aa31ea5f0cd2f013231e463b8be118392fd6022803f182109a61348bf518f134be04c840d081e34ba8bdcc6b053545e69b4829ca1ab43543a480149ab70e34919806900ce0da21bec6a30d5a48cc1be91c6995b0e54314915299571a8c354804b051a311c8c34c5da8ce51ca610c0990686356c63c8c7717c3003c5f04be581322f946568cab001e30825fac09900661dac1348cb31a5e317468a8bf4a1cf026469e8d331862003c5fb50d58b56065c2d5856921a306646a150bb881a003a6a1c0991a86103c04c8d431a7630d40078bfc980302e46004c998e421522083c4a3020d30de63c812b186d30ee0218041187530b6a1a824d048a30b4a428c98890b01ac0328484a16b191c9f943f581020fd411c4c6b8c3e18a4b304c3f987e31ac0948c36987f049c0998c3e8bcf0cfc2f34e0789c6137470350b38e1e09b433b862ca15b106c6924d21880a103c69050a9a3064a3410b802907c5429e04b8090a0cf090c65e501faaf601fcb65501d873e09b48f04f65839606a2735d09f212e15ac84a4e53849e5262097c12f026639aa097cf65025e394a7ddd0891f76419ca0993de9c57407c2b8901c99d733ac71546978d2e1a742754e83a1a23a0c25190a89d1f3a3c87384a321690c2618484e69fc302646188c5f289e34f2754c11f02320da2728d5410df9382e85d844d08a6382a715cea91ca204ac7154f6b9fc23dac86a8411214d3fe6070895a9fc3104c7f04e5d805e00c472e4fe1881a1054859423f9fc240c411f8ff89fc3090c1268fe09ed7103c20b90ac8fbb09343ee45118a22143c0404dc3808200fc6e14f5183de29fa795cf2b1c9a04c47b54f2b826a04b47394f039e0615c47954d278ae23d4226ac4d51a4d3f9e2a791c494df3f9c537507fa0fe12ec76c4fe78ad23f9c982407580ee01d28bbc1311c612d1e2308b46896312c4ae74fb38ace3eca8b0d6bb10ee22ea154c173055128a63678a28a2ab574486b514788ca4d1a89cc2630e0e57026cfc74d0caa367a0f8c86b03e144d623096589b4f36a43908da6a25b191433e510f866e2ea2881c4b5097e3b5287fd27f145d43d60f78b72a1df0e7c8db50ed8da6265222ec3ef1086222c22e962d22f1286644d932f143141062a987050ca64102875c1ef166d438e6868aac842b188c31583a5042a56141d291930b3508561d282150b351d463a89716a1b750fc43450cf8b5e44d2860c6c5218143261179596a183284c37d50b1827a4f1a852d1610ded41061f785b1091a453487f905510d202a412f888b20820a8a837c2bd0bc141ae2318e6c9da341bc83584b91da1085610a9192a14330544344ee7897212d4773509b87a2) (ReplayFast.packedGroup 6 0x2b9204ac00f031e004c2e2843c806f003c00986170d361c9c01b81790316063c01c816d0a9100de00785690316063c6a14013802600d400786a30c3e1a6c01b86f90b3a06340c881770312470c0d580390e7e43146a240398d461aa401c403780261bd401b8d4880db079ca0a4013801e02641e886a30d36004c37e92690432167c0c6819108f6351cb87867b0b6e32345174013801e0624009800f032202641e897150b6e063469e8d471a662fdc618970f0882128c5984039836e06cc8c34013801e062400786a30d361bf430b861f0d0208640c88013013205dc69e8cc91a66512c62f8c3117ee323405f8c2d11da128c76240378322003a009c18d001f02540b886ad0026319c009809502e2003cb1e94830096012435685b72e2a0c2c92788f912122f6c680400f802633e401c8171002605fc0ca800f1c06460404a801302e20a3c0fb400f8072003c8b2809500da06540bf85c1012a05c41a2838918764dc49178c3f006e004c637809900660f44a2b876f0ef602646788bed1a2a315a01cc00f00da02542e080950026029c0b880952e2a004c92786ad061603ac01c89a514de33c201cc0eb0a92025400786ad0d361aac35185bd0b7644bc9678d3f0072004c04c83d128ae05c40d281cb03ef084463741a5ae2a493c04c8033006e30fc1a28389245e458c6378c2918ae1e4c25640eb801e01b40b880950026163c05397150d5a0c1cac5801f01d656940d04171801e004c06ec6f51a090256007806d00261bd4b8c406d9a0a004e06e85b90b76003c01a8b13012a00e4b8a8013032601b437a85c1099a05f404c8c7b1a66337c7658bf718be04cc2208610825f4e9c15b40dd802616e42dd800f006a2c4c04a80392e2a0264019806d0dea037489b93a702e231ec64b812f1a8e0d0c5298661214e1d520b8c921056d037604a806d001e170437a80130b7216ec01a8b1300725c542b4809900660f4463d8d33025e3b2ca3b40958026003c03686f5243d01b66a48013832e004a01ac50b01b9004e00780130b1a03740cc81850846163403680158b1a15e2009c01500261a8c34d86f9001e163c06e87210c4e1aac0c28095034a06640c28034812b1ab4b8a830b0c520e2c1ca403592721a8c35481cb0069004e00786a30d36005437c858f0e42189c35585b7030a0254009914b02e206962a0854882e3187c3148c7880271a8c34d80150df20254007858f0c2e061430f86810e421aac356830b072a004c1c08548812b185c30f8681001e1a8c34d801512f61be2036c6a30d52145c49c813f230d00560c2800f002a163421180dd295d005600782190dea16e42dd801501ba2c4c652819900da32ac917809482af44dc15b4095813200cc6408d3b186a318c5fe812d209101b6652800f0dea187c30b867d013200cc1e885b7130e30ac1ce806d1936353c0ee8a5280db02641e894570b6e29245a78bb718a6324c1ec85c3040a32446194015801e187c351806d002900e65fa828d18e5003e00785ac802718a435683952bde1d52007c00f002605f401c8cf8802700e404a81a10072004c007945302820bf48b2810b02e2037c10d8ca504d2307401b8d3d192e351c6258d2318121e7ca514095807231340074039801e004c0cb819528a649a464f843c8027003c009817d19f2003c0bf8013801e00e4009943b03420bf48b28c1d013231ec6998c5f25122fda009c00f0026065cb974013a4d200e400794530026065c63780950e821d342a28d37238a0d94084918123e210f204ac0130072003c0cb86ad01321a8c35585b70d364714084854902ae4b3c8c081c9195100e604a803918f50256697800f28a6004c04c80330b6e0d0c01c943b1a7a325c6a381350492170c4d894d480730654007c1f718f607dc04a800f18ba004c01c81a503ee317400780950686026401986a30d561aa42db85b90b7a1a6c607817104363294134837d04b23fd4a42954305be5074a1a836e86fb004c007809503ee317401c8c0f02e2086c1348c4280730df4490848500710df610c834306fa0e5404c80330b7216f416f835f283a46fc91781711876086c134836f8ed61e3c04c8d3d18624f0462541f7812a003c0c181f706de1c843a685c52c5610f665c80990b6e2fb4645946b1a010dbe009800f012a16f42dd854901f644ba0fbc95f012b02540cf80951a92003c1b781f718f50dbe351869b0cf639440ce41f7812a16f4641834301320f442db8d3d1862317c6648d47081e128c0718c2d2e1e25a4b464095812a07dc00789a5002611ea0fbc0950d461a6c39086f6812b003c0098095033615240fb9269015a385a0fbc6ad0d361aac35192cf001e004c68280ad0eaa19840fb8037068607246008c6883ef18a430f85b90b7a0dbca4281f686df317404c803326d2322c6068c611a0102560078013012a49a433d847a812b003c00981990d461aac356869b0a924b3c30f86290b7216f404a839506be07dea0e917a812b025407dc06b00ca11f2056c74708f5025630f86290d5a0e2c04a8c4701f601fca8c829c812b1a8c3548035839a461a007c0131a5e003ca1d803521ce02642db81570efe037c73a8d3c806b3f84007c0350026003ca168c7d0a523264b97400f806a02540c1800e812b061401ac0952e5e0254a168c7d006a096c00987210a9214640cc80ad01f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x86449c8bc888ff21b48e988b88707151c0148b8315321afc2a18bb509162d8492e82690ea60e0c41a8867220a5a842a58ba10b52277422f8e7d17910e0e3a98a9915b64d245e788fb0dae258437f94b924c214345e490ed174100a61c1826912d216b40148af7166e24244b3847e805325a413483830ea6151c01489670b52152c4af92e313562baa4b3c75308f211dc50986fe92bf152c2ad92e312cd00a635b85ad0ea60e545288713119a231441b91ad07ae16a422f847908ee00a44af83972c924524413814b27dd257e35b85ad12be2bac38c8a2692bf1adc215844312be0f6438c8b1c92d30e0c2a1874492cf2bac55692d9168524e63a9927f1272107c23c8028904f587c0e9438384d2057c3a98547073e56648d18383104d257e5178e7d106e23348ce4939a25a1a0c312952b0dfe5b7c03a802892470d3c851447f8ea616a48ca854b124611fa014d27f066e0f8c37f802914263db22c5c6410c7e287223fc97116f509a646d8268853f16c497e426984d20a7c2a1854717690a7e134854717a211fc14f82690a86151c92e8b29170650a422c8ba109160c3c98b8a990d7e0af4b5088670bc2540a23fc547053e09a45948b8316c250a456d847f1742162c40188b9a46e296a2c5c463106e39f45e486c3243911fe23186510c6a10ac24596a10aa621a487c884310fe116cb5e89ca853f09a42a18547176a09a42a38bd1266609a42a3815f17062d84a14842b23464c243538463053e162c03a849d235a11fc51c91048b1718d4418844307b249845e442698a8609a42c58bb288b3156c45c86af0dce047c1d2964908b1162e134858a8e8b2c3c5b98ac307320b048e88a448b17150c5a58b73233a233443f96bd148909a6134874517022d7c215863f2e2e4b8c5f7854b029616a44698b9f023e162a469c6b72d291d1613488d3166e43ac49588c5235a0f5c2d487452d422d0a3a2c3a5023e1d12469c2690a86234c1d296c1029656f48ce88c5235a233443f96a12d7a28f2469c42b074a24ac46291ad11a62d9c45c95bd090e4af2469c4af2e4a473222cc49504660d2a1ebc54b24a509a6134971703de43ac51982ab0ca241aa134c26907ae2c9c5c08ad90d6e0e64160871914b10f5e134815f23464c2414f92f7085e01d424e847f0b5246542a592ef27b6146a162c2c52d4909a62a38543127218cc92e895f09161adc1eb8aeb155a0e6438b913b0582234c4658b4325ea1b348ca8b5b04d259dc95a43d78d6e122c319924725c658fcb60854b119a16a441b87d908be545c1e883d707b20f4c22c8aa115a21b0c50582ab04c655b413e445988be58fc46688372dde021c465896714a24bd44b495a3029a272c22c4969963a2ffc50a4967ac7e233443f86c512ce0e6416088d30d9a1bda4b3d6bd142d257e3198af71566252638b88c5225648dc519493982be468c34f88278d4e1bda22cc42b108618cc328969508b201141f888270eb216d4132889492134e845198a7f17fe098c888969f16f923f6458857f21f523e62a9904491db226c515488f8dae49e23bfc8ab1b111d7e31a864314b1162e0e8858b09d1084e19b904f24c21bfc10986db093a42a23a8ced1220641fa3a2c4e90b16075a007c00f1c0d1cfe00790b28e63003c8584727801e38ba390c00f1d290be600782f88dbf003c79145ff801e17fa364c00f12cd1ac6007941081db003c07646ad801e3aba355c00f13ed0a1e00782868caf003c32b46a9801e5232351c00f278d024e00780928d37003c364467f801e345a195c00f065519ce00795c28c5b003c3984629801e46c2313c00f296103de00780f68c3f003c9e242f1801e0bc2198c00f06610c0e00783028c2f003ca6e4611801e19ca2e3c00f284d171600793288b7b003c9fb40ef801e03ba2ddc00f0c5916e600786b08b6f0ec4a6645ad8c8218fc513459d877e0fc2299c61d0c4a19f2266d48123e112160118029086e230a21ece21259d0e762318b4a871310a489c4381801e0b34a088ee8853f1a7c84241fb853e0e940fd437d8a6646d21b7c6bd1d850d163a287508687026c7c6430b81b63d7217ac11f05e903ae09480ea860f143c04c42698cba432210dc03f1fd1086635d896c84231a7c99841658d8a0592102c135137907de30d9170835700bc82441a58062294a0b8c6bb25e105b6129914082c7154c94e40eb848235c206ec409283d026634b936e812b1aec916406d80621d7a01cc0db0846470201bc0871d99004e2518c74801f003c01c8cf8801f00dc01a801300d601b400740398c52003c01b80130b22012c03586a30c3e1aaca0a94612d8900de009804d0092003c447894911fa18a4025861f28c1004e04a800f006e0364351869b0b2a00e40098af10cf65c0a009c099001e062c00985bd0d5a3d5c2db818f043a10f204cc01301ba00e600780370b2a004c30f869b02f2062c0c781ab00725424b58816d218a33f201bc037012b004c67c40378026003c01b86a30c3e1aac31485bb0d3616440bc818b031e02540d5803902da02644d28ae500fe094c9d382a3035e171a04cc00f0b22152204ac00f031e062c35685b70b7a03747ab821d012900de01b85ac812b1ab47ab809907a232e46148c8b17da058c33f8cd6806f004c67c800f00261a6c01b859702f2062c0c7809504b600e40b68549134a) (ReplayFast.packedGroup 6 0x408ca619027097a40e465380a4897b40dc0bf857b1e4a29ec8194475a06e021c052c17f1e4900360f38f61018a40dc093856919a2333473380e1097a36240f0915b0f5e1ec43da87830f3232cc3c7881b108a5104a38810309120c3c36982bb11661afc3dd88a7108e332c6f88047005213cc253840d08825224a5f80a508ea003431b87810c2512f673380e103ce3d8406290370ad233446668b63206615ec81c8b690f7251bc653949b22b612f4260902705761afc20e87bb108e129ca44823b06a240140a49365169d2da65b4903696c7079c7b090370ad22d8c5b4c1831e492d8e2798e6701c20314a37915b095e12ec59f96aa969f114c6f84b47a986408a5a1c1931cb12d06a619026967f4b148134907920e1eba59dca531f512ce606280b7205a47a46f84b31852e3f92597c413080e1034589d033204e408c26992c495fb32ec6e64af19c9e3a2a577cdb31af615b46d645ad8c8e1d0cb1444ab89562bbc4a286db24fe0f4410c848b0d6e1d4c2d6906d09e6129c42496a2928b191419b86c30ea61a6493189451d0a4b22577c2190fea2bbc2478b5722d245aa577c2190d6e1fd43a9863f25c6467446688cb106e2bbcb4a8b9695df21242a5842b09160f64b358fa48957086435b87030fea1d4c34c8b8b2d0e2d2c544863f0e262334465921910922bbc5d793490bc22b0c15c894517520f64255933e95df2d2c4d78a890caa1b5c57e8ba9131a29123fac50b0db21d4c90e869d0fea1bfc0f38aef0d0611dc23c91730ab62872577c50b0ea6487436286ff04b63aa43a9921d0d3a142c36c855b09d52b76145926c95471794389405780ae36e42518e1894f300d45844a6fa83a1bf2536c05b03c1002e3c187c7001602aa529d13f03e6459ca934a4989462fa251cc0e70636043a10dc085007e02f4016821b29a9204e18d8813015528b636a915c944b41ec845856f1ee1287e6f483191b9d287601485a494371b544fbc7472a21277632092952aa209f24dec04924b526c6a61897b9bae143c27445d5a4f61b0c2ea95cd05e2521a4a5cb7912f6252c577826d0742197c60993f516d22d8ca7c815f16ee54ec63f854b242e2cba4bdc94b2b522bba4a5cb79137a2dd44d88a790d8a54e44ee86d50dee1d045bb897b0e265b5c4a58b6893bb26f45ba89cda7ea02424decb790e8e242c5bc49b196f22524a9c8b77273625ee983897b16d126ae36c867292f723145bc91ad27ea5a845b1494b945a098c34387072a721944217889517c512062ad85610aca152c5d3897b0902252c5bc89ab17722d4c26a925322da39f21ebc7d907ad26ae5e0842f16a6135486d910492971b0436c874d134a00d45bc8b53042649e45dc44818aca156c4bd8a8d0a9615845e1848115922e9c4a58bc10c6641145bc494b974e29343208263222223343fb894a92f7156c2b2854b0ac212042678ac889032e9c4d58bc316f21204217925310d220dc1c98b53134a2f0426a8e7d12f512065bc848b05821c1c54686bf24a62d4c4348867106e1fa497a936d177a07fc6cf958d09aa12024d5cb79130f494c822886d0c0a474c8ba497ba87e2ee24b8d227295a53ba4b6d397117d25a61558a270cbe0eacaac82ab143e289c9fa848f12d2289485f893f260e28724b4c2ab1292289a22cc50b03ce11624b3c4912462462a4afc74f2d11251e1c889cc928b1b6c3a9927f24f63eb4930448f874e236c5a143a796862cec2478add12922d041d386b71655123e9818b3b14da257c5a086b91686123c50d83a311be2cfc8a386512a15123e5368b410d722b741d3c3ab074e2a8c46f848f2c7e2cfa1d3c3ab0cbe251c4a295f5074e2ce42a5842f0e2a237c48488cd167e451c245887f0c661944b398b1f1cda1ff420b813501860ab499b495f968625263a0890a891f1b5424796c91675123e9838b39118a44ac8ba826704ca182c3028375119e1d948d688cd10fe1b544a38945029a4f54a88854b0e8e453459f9147091e59cc2b98e6d0ffa1d5c20b8135049a49c249cc54326d20682484d2210a35234e232815a917318cc342474588ca2d1a38cc127034916de15e85b68ba31ae49a691108b6f1ae49a6939c8a1b194444b43d79a3a07fc2e8439da52a0aac8d54293852609a42c7857b0b1a0f5c2a1850b286e0e94286839d0b6e2cdcb92846321c116de1d286b72c7e2334462887f235a5a845a184632b3e162e80b9094873b0e745b990951f06194435b85b68a1b2ecc5c08b9f11a62d7a1ebc29304d215ec28683d702d650c2286c8db0a860a4c134850d0c66162c38c894915ed1c6628587450d6e1c64575969516051c661cc82c10d6e1c644788a3c8b17142c5598aad1572234c561450d8a162b645938b8111e22e7a149c29324921d4c014858d0a261454662868288ff4b4c93d43d782be0e7c0e9438387de058a149c2930a2a144c66282930b1a1d4c34142938ea600a4458875300520a4c2d4847908ee45cc37f42938a96150c36d931724c217941498b73166e485c2ad8b6685274c5c36d92610bca0a4c1488713118a46b41eb4293a62e1b6c93085e50a86151c92e855b2666162c149871311965a1c5c58a8920de2eba014c2690052086636a96d48053151c2a18029176a09a41c186c50ea60864b50921d174108665c18adb16c221a44338837109211fc594815f071a)) (q (ReplayFast.packedGroup 6 0x3b242608f61018a049c02080a91be201ec00681c3039a2cbc792901b2a960ebca4d946f0f6a4014187831b095e44dc0a48fe5207648946048b3a85db13047b080c5014a3b2409380a91be2003466982ed2072070c0e6901b075e401461c81e10f6232cc5a18d8485db02a46f884c11ec20c4479281c105d90c460a184c11ec202947648127001a0c446c488ab0ef212bc220925720450c460548df100f6032491294e0814b02a46f884c1038e0c447339037014a3d82191c4b504090c460548df1039240e42608f61001a03f418880c5017a40b46c483fd064640ccb55856d12950c8e2608f6100f604fc59c4311862202a46f884c11ec204b40e49039038e01ec0f081a90ada15bc09e903323d240b2188c4c11ec204b407e80a91be2072481c81bb1e4a1ec43d9878f10b64e1c18890332d5615b46ec8b40862302a46f881bb09823d84659807b001a04fc8f4902d062200d428b84211b0a0c7e0cc9036862313047b080a9097a37c2054c0a91e4a2f7c80942ed82fa3962141c4c11ec2399c096800d0f221e749c387e71c6a22dc27a82df069e12bc1879033200a052424e85168153052c2608f610152334466682ed0f0e1e143c8879d0f4e0c7c11082831d92073c0938e35116e0e5c36983111cce4e1c3f3832325150c46422900509823d841768785063e404c45994491f520a0c76487870f3a22dc1888e350da6052c05481cf072e07442a580e7024e1e9c04580b7007e31c49458151069e123445048b3860a52b2450c4af0f82003401888a10ede0dcc27d88012066214492b84c5080a408a422c4c11ec20bb43c3879d05063b2445b830f168d0a0e422831f09823d8417687870f22399c09687e705be0a0c0d4813d29750a0e2608f6105da399c09687870f221f9c16f831f00f60cf4448900505063ea48af9251227d0c7e2608f6105da1e143d387870f22022c054807b1fca0a641d583a5108a399c09680e30fce31c40a982df20260c7c76481cb112240e4802854d0ada0d3c819803515710c7e2608f611cce04b43c387910fce1e143d380e3270e1afc0a9848b0f3a33446669471063e22cc34a4b47968e0bf48094b6388120812422c84520252d3e18c88b6968f050403d836891671e143d387870f2213047b08cd1199a399c09680e3270e1f9c141815102a6122c45983992b5922de093936682ef30e4802407b82ee01ea10dcd1f284105de10d8f2502ee404a03dc21b1e4a01ec1a68bdf24d90c0601a93a68437086c03d807700fe00342608f6102662d3c6c488b720720c04911902d0ade1de42208b46860300346f88453060122de2608f61169e362403d834d16c622dc7b28ec896c701dc03f800d08fa40b420a903a969f01ec2608f6116ea40da10dcb6916c63c94813807b069a08ec03b807f03b62ddc6c4821b1be22de4816840729ae2d3c7644b7980fe01dc11d807b204e2ddc6c4821b1be20034a8c421b82660034180840704352dd60ed8b7496ef40dc0ed807b16eb0d340cc926c96c7409c5b18b6989823d825b1cb69207207145b14b6996c6070422a8df096c7076c03d834d03512d3e0e381a880f701ec589d0370332404a53dc17b1e490ff6006942480f740142608f61207636241fe807b2072072c0e28ec91e4a22dc20b841108162c4a45bc23b00ee01fc00694d7060311f4816407ba07601ec208840b2046409c1e1807f07c501ee11d9005207601dc03f807b1f1e3f9402182591f5200c42608f611b1202f43c0903307fa22dc1cb800d22c61dac3c987ab196640dc53d8f25037a05fc76483011ccd29ee6c4808728ca45640cb8e6701c612b49ec8150916f3d840938135025a3b248198e6703960cbc0e380e9207203cc6f88455204d1e0609a84170ada53521fed01b09823d846c480bd04b23ea4018807700fe01ec7c78fe503d6010c81d823b001a334c1fe8ec9024e0c6c11287c70f9a1d843d08417082251c481990231872399a1fec23b00ee01fc03d8f8f04b23ea47f281eb006213047b08d8920361e046f881bb1e4a0ff409a812d2066399c07488b70ef61f2c1128227061e03cca0c48b79b1251948ac8845832e40da1fec23b00ee01fc03d8f8f04b23ea47f281eb006213047b0901b0f0237c40e49039017a40ec00683fd0f6607842b6856f2066442481643fd80861f2c3b7939f044a089c20b9027061e17641fe90328f0302f47f280432076021405587870f960894113830f06361764a0c8ec907fa40cc3bfc1352ca9184e36c86fb220e22da260d013032240da23ac4d10605003681b800d03ce3d8202dc24f197900362a3800d1d9215a402d81bb1e4a11d4733812d01c613040cc8d89017a021c3dc81e105be492a260c00d1d92016c25ec1c71cb111d60068ec900b6071c052c1971cb1016e0ed800d1d9201246f8805b014a065c23a902d0afa16340ea8029065e49b223ac4750af6114c81c447588be076c0068ec900921a0c13440a59be2016c0ed856928f60294816845328aa40e4a61857b2d5502960068ec9009215f42c6903900525aac22a811f167d016e0068ec9030a06f472c400d83ce40dc006902d0b1a40cc2be903909723d840938569014a399c07094210f321ebc0f0805b17ad02960bf81950efe3c92006c00d206e06546c4800d03ce3d840628127206e15a40f087af0f621e646598475297e) (q (ReplayFast.packedGroup 6 0x266206ec7491165015e02b874900ae013402480dd098a13bc2a885dd09d2056c4c145dd898a1544a8989cd11ad13be02b80dd098a13bc2ee84650bda429c83b45ed809a42f40238e1100922bf42748e19025612ec4c1967102c23cea2eec067009a011c03589a31aee145c46a8e1889df1d1c02b44c5932e056e0b0892e81bb015c06e854f0aa64fd44c240dd80ae1b742f6804d126203742628465217a056c4b785dd120d1316a8989e912e61adc82290ab120a18bc84d89ce81bb17b402b84c51262013402484f309d203743a3898a81bb013402385ed009213cc274898f09de2bf42328633217a411406e8db9032e41da262c931008e01340248afd095e13142328091197e42f2262c931091a12bc36e96a110ce21443a389db07de1b3c46a84c4926326fca89803b929600ec4dd492f8756503a02bc057116624bc2a989c5095e019c026804700d6145c4f3897e925f22cc2f6805713ea27144c9854f137a13cc4bf86b72156241458f89d707a2338a02bc97f009a011c49784ef135e007403583e32a46015c2a8899280af01ac03385690a2e0134023804900ae062c0bf81d0925f27144d78919808e01240f396688bdb1d3c3a685ec8bbb012c02385dd1bce113c7fb4907809a011c8658e25089e437a2f6c04d00961d044e289ed08ca17b44f289071fee42f42ee90de920f15442a789932cca26ba2f6c6d70bd9235e4c58d77134523564c584f512e522ce0f7897e8cab013402586552a6d228631f96830e352116328965e8ff3153c8a647a18e8228b2395c6d50e824c62277ce0b125d130633b85ba897b3304ab344ad87324f6223ac6c5239216e2237c46d23090ff6131900306e50f9635f95e6868f210c60a88bb14290d0e27a8af486835aec57a431f8ca210a4231845a8623122c21592be85db0e4439542838c9e1194afb84ee843709a42d141e9801a45bc7aa41938cbe0e84b5841298db61d344d2864724c2173c8ae803506c6145a089c41d0af64e52087c0e9024254c423a40eb9bfa03ac0c88e2281d737f40758df518363774089810f186e36ea089c069294e030c6f6867f0019043e0248dcf01c200bc0938113061e043c094879e822700bc0758df5009a38340258de90092373c033806906d20b7c08181130f2505f66328104825301246e78125009a38340258de90227419c71440eb809601246e78a1f01d6086c09481131b7504a60c98d59005a01347068283068604a42058e28825303ac02580491bd2373c09481e901ce374c0be8dfc8507062c7114193832637f2075c0eb04370b7c00d80692c7a36ec17182171bc503ae10d82830092373c0258de904360bb43fc80ea85db01347068e15080e012c0248a1f11ae373c25f8e27097638746f482410252014c66d91631bba161c48f846f12310a0e70a804d1c1a0124025834d0682373c25f8e271bd2090409486db01d60d1c3fc82cb11aa336c0dc8ddc8437013470680491b9e12ec70e806b00ce12bc25f8cb51c4d044e9a8811283d3090418c895a835300d489b417785fe52b2054c3bf00660114124806310125a3c23681a4814b010c94d407b8f461e6443087af14da141a006c00d015237c40d4902d244605dc81980a51d9202a46f8807b1e4a070c81c84b909823d842b68b131b1202f45b1902680f702a46f881a9205a13047b08b131b1202f4016807b0f4e05dc81980a51d92049c020800d01ce021c0a89223204e102425d94a311561e7c2b6916320720734a8c8e592036107c1cc903b20460c3460482431cce3ea44598fe483532c4c03d8cb302ee40cc0528ec909823d840d48f251b0a349c25784bb167d06a60bb9033082613047b085711626362405e80a51d9202a46f881c3207212e4102407b814a3b242608f610f3601ec0d488a91c6a29ec73341a9814a3b243d88177206613047b08127015237c400684bb204e488c81680c529bd01ee3d884c11ec2362405e807b02ee40cc2608f61014a3b2409380a91be207840d4856d039a40e203dc4c11ec2362405e879b0f6205dc81980a51d92049c0548df100f607842b6903903860734792901b1cb222dc043830f073224c4141417789823d840528ec9024e02a46f8821b03d240b42b790372072070c0e68f252036039c0bb879b021e0bb46c480871cb20e640cb8283a4860a0c3d44177a06e0c440ca8311196602a46f8821b09823d840f4902d0ade40e40e6901b038600346698d85075e05da188c7a70f1e32cc0528ec9015237c410d84c11ec207a4816856f2072070c79280e709e6399c9c384ad0d7e0bb46c480872522345494b815285db13047b080a91be2086c0f4902d0ade40e40e69037033239620f4c4c1015237c403d91e90286052480281a91cce02a46f8800d039a40e491180a51d9201ec81384bf11524d3c3d082df05c61f347d494ad042e3f940f483e48437029476480a91be201ec10d902d23d2050c0a48e67200a0bb45f8947120360c6459842ed89823d843cc87af20260bb405e831f1b110bb60528ec90982552c7b0421b89823d840528ec9024e03141768e670436029476482ed1cce13047b080c5015237c41fe81c120360ebc8028149062240e4093800d097e409c0f0841d120d0ff61889039014a3b241768e6709823d84062800d1e4a1ee4a4d8ca728de409c257841d295e0d3c8024311814a) (ReplayFast.packedGroup 6 0x2be449e88a72c06284245fc8bf1216197c1d586d50e8e4c1cb58854b25624cbc5858347119922fe46d890b0e8e2c5436a863f0cbe0eac98393d5160a152c82096a1214228522c0c5810af600a243bc461117621dc2b9445d8ca6571412f845c9173346c4258fa491671aec8ec84a69117012c0cd47c5a61a147c21586ca8f2b252c5dc885516a51c963f5887f10891c2e1d28ab28dc703bc07b819a8dbb03bc08546cb966e1b2c4a48b348d97236c4a593f5071e18cc595893f260e07e2350c1610ba919560b088be871f2cdc50d8b32859b0e3c8ab40658d8a0b3403296de8ba3268436b86c512c21be426993a7226e0d9c912446984c627720fccb7308d207e4072839508d22dc40728aed0caa2dbc51586a10d161744557839907f9174632a81f90ba22dbc85393108d4319542348b7103f217440728aed16de28ac85386c52b4656ac557465588d22dc40728aed0e8e12545b586b51456568c4588aae8ba3236c5b9446992922dca0fcc1f916e211a45b9874129fd07e65b988db145617445b788ed16e61d1c0fc45d18e22174445387630ca917462e882ab145517464a58633108911a65b98469129617445b886a10e8e2dbc4958633119a21fc51582ab10891a864a585d116e21a8424a8b6b22d628ac0fcc94b0ba22dc424a8b6b0d6a0394576896303f2568c53b9327155d1a860728aed16de24ac46288b122562abc91b8a2a8ba326943a08b6f165a28ac155846d0f42404cb15907a88d311a43a482930b024a1a234c54716e10396acc826d22a60e441c68a7714562abc15d834f16e21ae43818963252a174446588d10fd21d9c9b68a6103fe080c5b583372b1a2dbc5b682ab0c9e5bd49a494cd077617d407284692d1919564768b708b2704fc27e458f83fe347210dc57f0b26165c2c7821a8c33160414945ed81de46ca23ac135266d005e00b84748437005c10d45df802e287222cc01708b1175600b896684d3005c1344029802e00a2149c017052510f600b843c890b005c2424039802e00e22e4c01721810fd600b83f48a23005c28845c5802e42921bec01706f916de00b914e8b0b005c50944f9802e13e22bec017198913f600b911e89f7005c91844e9802e48aa262c0170d9512f600b8dae892b005c85c4467802e482a21dc01724050f8e00b858482cb005c0b2436d802e0db2188c01723f10b3e00b861884e7005c8f6415b802e0b3a07dc01723cd03ae00b91e481bb005c8e04081802e09ca035c017232101a600b91ba80cf005c24a4065802e463202bc01722e5013600b8c9c8097005c3504049802e4402023c017201500f600b88c28057005c015403b802e020200dc03d00364d3c01d403d95e2395201dcead0ae23bc200dce8b269e3bda00cd28308da218a00bc01701ba006200bc0192cce006400b85472d124abc48b89d71d0223d4104899d11ea019403489ed056e270200bc017003200ec2c1857d0ab6006c4c9403b93ea00ec4bf8019008e012448c81d1135e052cb6089588077079c00c401d8c760c4200dc04d00922bea00cc0fb002f006400d801d13da011c0758065002e01a415b9149001a0aac4e5804d008e1c946d4401d8032006c00e804d008e03ac1d5803a803b0e5c032804b008e01a415b8298803700f400e88df003500f600e8019007a237c02380eb009a00ec6d2854b00ae079c2ac963b0296057c262825f12861c0c4c989af11ea0e6421785230c8224b443495c50caa279202bc54b0ace01240238161039e076c4bf899325b6271201ed515008e01346d285610cb21314371825f135e23d44f286412d3e226a01dd095089e424200ec01d0756006e00c804d13ea191c00d897f134226e44ce89d713ca25644a189c50c76194c47a870704c61184867401d8756006432c83a5073e44b447a892d12861f144eb401bac52006c00e86c72add006602b80dd097a1c4400c87550076007403583e324fe27142b0899312fe25648eb89d68077152c4d7843b12fd006602b85630e8e015c39787350dba1c2c25e80dd0a96019c034856509d21bc437a8467061e0da401d80191376276c4d1803d1315006600c801d00d618cc24d85b905e20bbc1f185d51ffe056a233c0570a96037425e87350e8e159427486f1069a1cbc36e8065009a01240358467132e268c48e899f130617b403993cb0b9217141f78901126a3b949c185b688cf1b74024846713b626244db892711724f2c35c890e88cf012432984671316261448d8465279623fc35c950b11c9119e2d88065009201ac367848d007a26ec48f8633279617242e28903206a24da01ec3ef0d9e194c217803d24125a840b1886910d613f427d88431116233c22b85df22d61194233824311ba4d82274d3ed09d224a448d891f0f2a2472274c6dd0096012475e803b89d217b401d898b08ca26122f6c99708ca268a274c9db08ca26da01dc4e900751776822894a89d30fbc369846511aa058a262c04b008e196415144bd898a13a43a089ed01ba1d044e2874108ca12f2277c8a52cb912f6032804d008e01a44ac82b711ea12f41558943072237aa25ec707085218d4328806500d20adc47a96bd04c60aac25e44e9898a037402b89e9137e13a436e89df0ac6269c2778565131e48f427a897689df11b44a844e981ba1d52262c74d0e8e27d20adc06700ca01a4035896b208a)))) (q (q (ReplayFast.packedGroup 6 0x274a04fc705085e143204ac3ad04f902260f385de80df0bb45c1401d80de07b435e85bf0b5e1c1404493a1091600744ab8953144e2bac31e8209057a098c04f820724be5b64140824d01fe025405181010ef60bac6a887cb0fd61f940a6921922561eec2e5954d07aa1d6c3b9831d0455081e15e82090c7a122c35e87d70fb61f6441187e912aa1d9446685cb05d60b9c36684a3069a44445b0915d03de27845a9854f0ae903fe13182bd041218f424586bd0ede1d843bd87c7040e03fc10e82810fae1f4c41187e912aa44ac17383792a9a053c18b822b0b961dd41ea87568457176c115421d812a028a103c263057a082431e86bd1aa248e40a780a2813f122c20b8411116502560438435068500762df80892742122c03781ed0d7a16bc382842b0c760f641038569003a08244c688f71efa2c6c04a887b110600b404f854b09e620e442684430c9a117c10e82bf04c2117c4a085a104c6198c44b42bf8bf21682130c8f7110621347d280ff0d7a193431d842b07b220e4221848b0412025420b8f7d10aa021c43d8b1b0b5e4ed43d28260843b2ca44f982bd06de220425b9432803b16fc04493a107b218ec215806f03da1af447788f3003a0d1452d401d811207b403785bf2742081c35e86c10e9e151c4ce8a5903ce17bc00e8a570a96223a103c20705d1082e01a86f6840f18ec1048171068e2c62044c08903da289c104863d0d7a081c5b08391128e2d4c4dc8b5f055646bc556872526d9081e51381ed04121af488888cb0fd24db41369153155902260f686bd011228ccb1b8b830412444446587e926da40bc559408980de07b410588ef11e60f0452d821d11e623bc1ec863b08561af42df957110aa44744348867040e105c41b88490892110c32680c10ed632cc05080891372346c9b9421d841607b403788ef11e60f0452d83910c7616fc0a593bd043a0afc0b892eb1f710afe47788f30782296c1c883d9091618ec21586bd0b7e16bc38282bf089220d44188849235a3e94253910505c2152c34684b10d9a28f47b3872920ca363c526818f0ada3da215fc14b11de23cc1e08a5b07220f6431d842b01360afc221883510923e9407e81a30a8e0ba64f58a4c857f021c103836b0d7a105406080a10ef61ddc3b787a506ae0404326884f0fde0ba415f815087830f6431d842b0d7a0d1638996c1119a232c90c883710924cfc22495170c9a081c043841501824812105c3d90c7610ac0f686bd0b7e263410488f702e221547be8883110a052c04d8839109a1fbc2218fa526da03f4105933d15b5082e1c893bd034608742a38d7d15925294356406f80de07b4105887b2646289a105c06f03da10bc8d68b3709160d14575820b16c2251c5a9854f0a350d1629c8a268417321c513406f868a07b4037820a844b08943e68c5880df1af4215846300dd0d1610581ed0b7e0bb45c186310d7a1c4c466887f2b71082e0f6820b068a2e0c6438a32868b082c2df82edac6e4e82105c3c104162d7c0f6851905da12ac5b042ed96be191c1a282ed144e14e457543c184162d4c0f68a27264659b443d420b891607b435e85af0e0a10ac1ec863b1f0a32c488989c900de21ec44184130ad646b442695711f4a193404380ff0782270c105885d0f56141c25b946d02a10f060f69113110621347d280ff1f0a21ec8d69571010e0f6424586bd1046232c65889c9085601bc22f84f30a9618ec2d787050782114488885a113e614822d0c3450b4111468898883109a3e1443d91ad2ae2122c35e864d139210ac0378413018200b4a31877b11e61dba1e0c1ed2226220c4268fa501fe3e1443d91ad2ae2021c1ec848b196210ac35e806f018200b431d85af0e0a014410587ab0e5e518c3bd8451089a054444b83c104ca1d6a397c7050b5e122c21583d90c763e1465881ed0d7a01bc889887b110621348d69571010e3e9407f80510a43082c3d58261a35a55c421587050a41082e060802d0efa0284228844d112e0f04130875c83db16fc2d7870514ea29fc215863b27c21cbc10581ed1f0a444c03780c110f6220c8d6884d2ae23e94326808701c61f9c3c687930f4a1df4050852188a20544131889683db29d43978a7f03da16fc9f088cd0c7646742908a9883db29fc31d83d90856486441b933f08864ce412480c10f7e022413b938903d91efe53f83d90c7620dc2158443041616bc22888e68c9b122c1ec8fa50262129a105c63b14fe0f642158911122a16bc8828cb125522c6c434886710d6092420b88371092233c22193391f4a117c06081310ed61efc0f688e71a36193454b820b22d62a62105c3450c8e19f20f6c1ed04ee082a397ca7514fe27ac546452194fe0f6421585471ea2079c00e854b220a4aa443484f3106e20ec2d5401d8b4a169c279845f00390d1e13182bd07b223dc91a888110f60eb4b0443438916098c15e8379100a21ac2904341917e230c1a0894927ea2c041a38343164a0244b7c8b00868f242c45f8661068d0d0645f890b06820d1e3a3874116490d06485872f0a96230c45f865f11aa157c4a48b01068e21d41a048d592161d0445f8b0d11aa4fd458048d5918618d448587350e5e152c32f928310d230548208a14918722fc46d890b0e822c5a45fc90b0e8e1b5445f854b27a922fe46d932b117e230c9fa8afe91874fd445f8651260e) (ReplayFast.packedGroup 6 0x2f4c2da85af007e02dc8b282df0d8a115467684e509be171c17c82f319123354123821c8027000467480cd19e6103c636805f009e16c40e48c0b0026309c83c84af09c209462838ced10ae20942ce40cd98da0004674803300be013c09f80cd28be31541288cfb0392302c01f80b701161142128c13f00be033412894cb19d9094667b83d504a10336636800119d216c425784d709b233ec67684050b3a20943d780cd19ed089e0dd84551815033602781e100ba02cc9878cee8003033465b800119f606cc0e5822718d90006091800104a311346774123a98633b2000c0cd196e017c20f800119e6048c63691d5034e08ec62a81af181602e404580ab0f0e20543e087cb057e328c12a825119aa322467f820f065e41e46134123800233cc09f805f17a60c2ca8d80cd196e030c0008cf30b62136c68186f519fe3dec96582e507ed000620f8001024600bc0168c2717d604e4a34412399fe105c0668cb7049a00040918c6d0186107c1898ced07864e1467d94c7023200ec0678c0b007e1e02189c0450186013c2d985b10ec220941f884b519f6072c1134001819a32dc0918c6d19fe08ec20b8001194609541d98cd48003030c02780011816071c113c3b119c9000602185b50b62089c3e387cb0ec21e1c00080aa8453022c3ab4123883e47540d38c550476033465b85b50b6206bc60580b929221e1c3e58829044e328c12a83df19a903362da85b1019a107c06d813719aa048c636813b23aa412c11d8cff19460cec679833d111a1f1c11483130362339219dc13b00be2f4c191830b8242187c6814123819a04dc66a805f024641e4613830b19e6164c7cd823b04ae31541a28c888617033409b805f03b633dc279802906161bfa091c0cd026e33541918cf3024615a41858d028647164c11d825719fe0cec644413784b612da091c4af0246143402785068247217c44983de819b0c8c22480cd095e31b46778cf30ae2104c0628cf3040a31b2066c123181600fc02f9079184e00bc1918c6d19de11246798571018a033466a804f277204dc67f4123864631b40668cd5051e048a228c5b50b66048406f875710f911261918c6d019a3354677842119fe04fc062805f009e16d42d9824f082a11246448257007635840698c0b17d600fc01693b5010a0fdc3ab80df02411126127805f00620fdc7cd907918aa309c1a2c483041d0c8e0668cd500be16c42d7832319e61084026844919fe394c12b8ca319120cec83c8c2705c61ef219dc0310b6216bc19783f719ce20b2191c0d70276033466a8cef0b6a16c4191904b0076328c11d8cff067a4e4c446432388320cec67640cd99de04f412d80cd17e651d42108ced064631b419dc44f06890c8e677825b17e6100c2288cf319de15c406281c9064633ea066ccef019a302c29c833b19e514e62298cfb09ae113c290d2c519d90cee0668c0b01ae31b4059813d19de017c2b8833b184e114c67d92a305be06fc3dc8c548677017c5e9907922ca1b1417985c70265017e19d8ca305d2017a25bc41f01b62fca02fc05f19e612dc286c41719fd12de18785b50b620cec65182290b5e1f3c43784b18bf633fa255c40f04a5083e2da85af05c6083a1efc33d19fd0d6605e8bea867b16c42d7824f082e17ea19dc33319aa0cec02f8cf3061e013c2d885af19fe093c20b85fb10de1fec1ac82df22ca309c17188c11911094e2d985af09460f7a02fc05f04a60cf4651833319aa4c8412394ad19110cf6174825380be309c017813f061e013c2da85b104a6328c02182290f8e1ebc19e8c6d023e12ac60580b70ec2100c28b8569009e584a255c11f067a31b418785b50b62094c65182290f8e1ebc3e4804300be309c017813f009e16cc0dd8c5501c61d640438beb0192071c0e48ce519f6017467784230a2e015c2cc8d1287ab108c9c54357aa32302a19ec30f0b6a16c41298ca304521f24021805f184e00bc2d981a718aa038c1ab875884a70ccc19e8cd519ca0f54636813f075a32dc06b8253244a13f40d78ced19de11462278c0a8893094c02643f789b233b4022804f065e102ca6c43d5867a339419983c1875e33521b7c0c5018633bc65b825309f90cbe2d985b1095e1364676840b07e10ba61218cfe80bf0ba402f82e118d90ba602a8cd5049e33fa099c44f19d9017e8b2805519aa0c3c2da85b100be1f1c1148ca3067a048e1d78ce480bf015493b8cd5027e013c3d783b3075e32dc672825709fa072c6778cfb00bb03143324055865e0ccc9cc9164809f16d42d8805d009e31b40968133024e309c66a8c4100aa0c3c199916519464df41744055809e31b40938c41025a309c0998cd5026a33cc0918bd3021d013e02781a7188204940ba8c26809f31541708c27024a31040718055009e16d42d9805f111a1d5c1abc08b068b06bc605405f99fe017c02e83438b6216bc2fd42e98b6a16bc16f82ff05d10c760438317830e2faa175c17518a90ba61078c8885c3062c67b42bf8b6a16c411342b7a9020ada140ce6f20ad09d603986ca84c300745bd42378852194431a8837108621fc44a844724b209d442241dd95ca094ca30417386ae07741db406b82e601aa115c65d046e43f430182a307ee02c421d421da6c6083a103c0e7279107b612d8890829b12640154101908a027c45240ff963a4abc59440a38e0a)) (q (ReplayFast.packedGroup 6 0x83c3c787a7019631b40008c4119de0044674806319e6108430686870d2233dc0ca94c3184e33b49c3840701f2129c07984bf108e33ec8d6912b0af6146ca57815519aa0ebcaf2420f819631b40008c4101ce33bc062806319e600446748041009e1e6ca2088b7095e4b146818ced0dea101c66a83530ed505f60658c6d0002310407380410b6a16cc3ac875d0f621e6c3d588b7019631b40008c4101ce33bc027860d0d22183c02e815102a645d4403851a81970044674806319e6108467780011882010402785b50b66051c0be8c5501ce083c5f5802d0182021c3ac821d1816032c01d823b0ed6101c091421d80023104073817a841f063c67b417d802233a40318cf308420004620817d095e50542c38cfb097e048a0bec001188200446748175184e33bc09180f98b6616c471e406380c631b467780f9184e0004620817d01ce0baa0beccef00c631b407c8c27026605f40ba831d18a905f60008c41008216d42d98c070f361d64016831682f7004467480011882010402785b50b661d643cd844f022233b425792c481f300446748001188203e40bd8cfb00023104070802f008216d42d988a90f361d6467b818f17d602140438c0b038631520bdc00117f231020b6c04f17a904ce0088ce90002310407cc4af09761482031ccef0ae20314209801119d20004620804f03c21ebc4128123008b16cc2d884bb07e100462d985af0022018c679840f09560f74613804500c633cc0088cf70956309c0008c410b6205fc62a80e7031631b40998ced01f215a4014830f032a0d64a4d4133a9464ec409940f98022018c67984ab184e16cc67b8001188205fc62a80e7006601042da9223215a302c5f5808b01a31d6466c406381a233bc0318c6d01b24c3c67b406380c6335437a8d0280c7034467783b300c632da079c001188203142d985b1095e342ca378ced0ade134c67d40d18b6616bc008840d07ba11045f58cf701a2063c63640d199fe03142d985af002210341ee844117d600cc1e880011882010402785b101f2090c1268249194632dc0b68c8880c71704681405982fe3152022ccef0882004e5f5819519ed0046079801118da20643cc80011882004c6798045184e050c02c80c3018a0dbc0688cb719de328c62a8039169e335202cc033101200046208041009e018c02c817782ee32da02cc0011882010402788090066018c11d801319e601146138143103613f46778059181633fc4f1817a80b3004c6798045184e050c40e877b0066113c676817d01a6244c5f54045806620240098cf310321e640008c410082013c2da85b301c21d5c02c8063043a05dc6058cb7010a2fac069820f19aa00e402280dc841f0004620824117e2328c1458ce480b3004463688090f2e20843e180011882016406180bd018a32dc5f58cef0072040c66a82df041e3b1c644421d80023104020804f00c605dc65b821d051e339210ec001188251c418d817b851a328a0bbc24d19fd004e0088c6d10121e5c0008c410026309c07084a32a9104ce25d8db481a302f40bd8bea802700cc40c8809002231b40098c5500bf05fc67b40138f3200046208041009e16d42d980e717ce1d5c67d808b181607346728a3919460a3465b8cff018609340314011903200cc02f801119e6128c0098c26802303cc4048819006600046208041009e16d42d980110166035c06580d100c632dc6058beb05d2092c122808519463354644875702ee03846134011826633bc0a380f3103200cc0be8ced089a004467d417d901220840008c410082013c2d885af244a08ec0318ce719fd04ce0a3882101e6224c2d885af01b2108c01d823b096103ce2088cfe819b328c66a8d8b1911017e40487970002310402f938f184d017e40c80330027000462080410b6a16cc0c3817517d6315404380e70ead00460008c41008216d42d981ad036e315460580e7045100060008c2705c2004a000c013034e315409d800119d200cc2da85b301c606bc605803f01161d5c40c84ab19e633dc2c88011282a0f54022c41d026633ba008c00119d216cc0198013034e315407181af181600fc2da808b0eae20642558cf3002220bc2d884af09b236d46764013800233a401985b50b6631b40668c27002633ec0e481bf1816315401f80b70116038c3ac87852921004e022801318da017c5e9856d19e6340c09f861f024101160668c27002631b40008ce900be16c4257811d02fa33ec2b7856d19de33cc68180f319da0114202859d104a170465b8cff049a49d20bec0cd184e0004674804f0b5e135c0df84e119e6315467684a301c605f2066cc6d000233a402f85b120f212bc0668cfb09ae07240df84e119e6302c62a8ced081e02dc2ce881529d5033602f9079095e03a40098c6d000233a4019804f17a616c42b7856d19de33cc67b80f32a621344676830322ca065402284050b3a335417c8beb104a0c8c6c180bd0ec1004e0098c55037a06fc6728cfb019a309c10e822719d903360098c550376302c0008ce9019a33cc2078c6d009e094c40d87b12c25004e0008ce9019a33cc2078c6d0026309c251825327464e1a009c00119d20334679840f00be013c2d89079095e004c60581c719ca094410ec05f20f231b45e991650d8a171c17983c08027017c83c801319f6000467480cd19e6103c6368033009e) (q (ReplayFast.packedGroup 6 0x3efc08b903f049e0ecc1d780d12026418418c828b1fe501ee7b8804f1db605fc79880e7002a050c089907109e6152c09384af1c6a1e6c3cf819519661e9c4158d99010e3064a32937702a2190c28c82630a9244f4adb90691b6a34543fb969a802b3dc40278edb211601ec2b4856f0ada41ec8439083084605fc0a185171e6212bca7180151bf901ee7b8908b00f6421c0278edb024e01040bf8f31032a366401680bd03c2329c3d987b520e2043c3b7804f1db60104684908d049e302481f8fbf022f185c9d9410fa11a104420a90692a3641ea078c31920c22b747f9407b809e410c8418f71009e3b6c093807b1c6a3cc4065c17f210d015605b8f70809f0154845810f019603c408b804f09b2163483884551bfa06ec08d404f809e3dc408b80b7021e03c425780cb0ad2015484185df0b4a09a4373847727ca41a4afe840f1a55045e07880cb009e0154845907b0b52113426c907081e3032c0278055211603c40dd8dfd08a6115483d907108360ffc08b81238b1a421a08bc5df0b4a09a408b823101d503c60658569009e3dc40878e7b00aa422c79880e301e202dc8ad811b0b1a57f40cd92c526d204ec838411b809e067a078c04f019601548458d0920f616a4226845320e237f4a5a94cb038e0f2c830811b1a25032e0878e7b009e3dc402a908b0196048c0788f310336038c09c907b018a1134229915b20e237f496280c92bfa4e9c6f941399cf602dca128d2522b6108cafe40f18196015484581bd01e206ec0b08dfd1f66114ca59873d20f64ba409041238196013c7b88055211615bc2b6907b2106108ca2e40cb821e013c7b880552116047c065856f0ada41ec84184231a4a048c9a18dfc8197047c08c804f1ee2043c73d812d005e0154845894b0196136409190711bfa113483d80b723d2078411d87b5197a4232065c6d92bfa032c88386f68197422c83884e7089a124ca49907a816f02f405b80cb1b31043e8b286c5021e4c5c9b79078821f459409c804f00aa422c684816d20e2113422a907b1bfa071c8f48fd506b6043a0b6c4d9296a532c1e586de809f069c798804f00aa422c0d78dfd009a079c229907b01b205dc73d80e3210604c4082879101f236640ba816c82ef508cafe417581161ea42a7815282db02d473d80e329d6420c73d81310f22216c08295fd1bb2530c838404f83ce013c26c907100aa422c0d7813b88aa37f209bc18f1b31046e379832a809f04ec02a81a7023604840d7804f01f203f4a5981e503463ecc242930f296a369208dc1af023637f4091c05521161154a65907081f3063c843405583660152074d4c32bf901567b8812300aa03a4841927301e603e40df81cb1e6241840e4813500a637f41d8901304b604dc06d8bf320d2423420d803329221e1c052877f1fe609241998a531f7d03a60e48f711bfa03a483880f9039641841d890130072113c83d40e9827e01542b480e9200101560748f7101f206fc79881c91bfa31c40968e7b00aa41e2099cff3051a404a074c4d70dfe03a473d84d72106138483884091ee212bc09181bf03963cc4830820501c60ec49399013026e57f49c040e989c6137468480e9060603e2091c0b7039237f207cc1cb1fa903ce20b908c81a3039c02080c5276d033613485a481974da46fe4063a07e093c846405980b2160c83d805f882a423202cc1490a2e134c838840b2119001e003908c809f39ec026c18b210d001e40f907b1b32030402580071f7e013402790831cf6527476d81751e62021c02c9069083241c422781af1bf901663be94be800f366483d804b00b2001c17f8f6d004a4eca02cc77d20f63664060804b00be1084834844100b1017e8388d090096096c212805f1cf60bfc95b8db10db61aa42e68c3c80bf420c83d8d99018200b409890671fe6113c1468dfc80b352f47988179210d001e40f80c11cf6100c20e8419210641a4afe813108820f841ed85bf000e52548a582431fe5013e40f80c10096100c124804d210604c42818c091bfa010c9e7404d88061074210907120d20efc22095c8808b04c401784131909004e12b804c8023093406189648003004c0278cf3026600046208045184e03840088ce90ad2301c3d194c302da10246764013800231040228c2701c2013c6798133180e1e6c2d985b5000231040228c2701c2004c0208759002233a402f841f284a2fac0428356809f032c0228c2700be0334636805917d602f40318ced0002310402785690b06078467d87af097e0bda065c05f019615e460540cd9112017a065c5b30b6a00046208045184e0384009804100b22fac04280d080c7017c008951b19d101660088ce900be524c011928100bd01160088ce900be107c022814300b22fac06a806280b301640088ce919fe102c091405980b2004c0008c410082013c06587c7019a32dc05f876d112633fc02c8342819b01140a1801119d2017c20f8001188216c401c80db09fa412c12b80cc819701642d885af111a12c202cc0450286017c11d84fd02ed011602f801119d200046208cf3026633dca8d8ced081201140c5882f18da1e8c71a805880c752ac01d405f80be004e017802d0026309a02fccef002233a402f8cfb089a048a02fc05f0386018a02fc06319de00046208c0b00be309c070817b010a2fac0c18cf680c731540be808717d6) (ReplayFast.packedGroup 6 0x125c1e740e98d3e3eda068c6c50ded032e0988a4881931b644d840b78e1e0e02056c589015902d6337865681670e9411540a98262041a047c63b02e1018e02488bc80c34c6c50c405f8db63baa02ec3351891016e28886fe80b31c1482a40558c4607da027c28120b901365e4801d176900b636c80350df5009e0ce82fd0341005675b8fd309763f2a003c00700aa00b402780152086016c00380b501f2366200ac007016600b40278edb002a39ec9bf90872bfa063c6cc80c120f61654a114007805a420c0278edb002a39ec0708027009a41ec9399087000e13d40bc818f1e623664603879b196611849484007809e3b6c00a8e7b01c20494082802d2106013c76d804d20f6104c00a8e7b024a00bc020879322c6018c0278edb0082005473d802f024a00b4841804d20f6104c3c99163004e421c9398007001a0934846404d804e15a40169083009e3b6c00a8e7b00ba013483880591bfa009c2b4804f1db6005473d80e100be01847b895490f1a42b40544061804e15a402690710836506a026c0591bfa009c2b4802d2106013c76d84bb08aa422c026805f88be00b484180151cf657f4251841f284a421c23e93e901b244f4399819a80bb422c821856d1ee2036402e4059805a420c0138059211615ac83d80cf0ada3dc402790431db6005473d80e1024a00bc0208c070f361e7c3c7805f22c60184afe810480c3107c030405f805a420c0278edb002a39ec070812509fe041202cc027005a0164838805f036e49ca030c23b00c6051401d405f805a420c0278edb0976033c2b4802d002a39ec0278edb00bb05dc9bf4059804e15a401681b7244649ca013c02d210601648388409002a39ec013804f1db603845eb4059805a005401380e9009b013c76d801526fe39ea013c02d2106013c76d80151cf603840928041095e12ec838804d020a1e4c02c9495004d01660278edb002a39ec0708125009a04143cb8861005a420c0308508809b00b4841804f1db612ec83884af002a4b14afe402d809e3b6c00a8e7b01c204946838001002615a40168f71016e01348ad81e10f5e1ec43cc878f115251c408184890d7e0aec1a88f750fca0b9c124908c809b004c0168f71016e15a40278edb002a39ec092802f0082535402f812320f500b60f38013809e3b6c026908b002600b483d80151cf60384092805d1ee204149bf878d0f2612fc3cc9071083a016481f8e0520c206d42298dfc80bb0384062856f22b5013600980151cf6013c76d804d00c201747b8808f211a00441218132811f01747b88013002a39ec6fe807b1e62071404740a99aca3662047cf710026005473d804f1db639640478f871b3101ee2aa938680bb0174009804f1db6005473d80e1024a06dc6fe81ad1e624e44a48405d805a41ec062805d1ee10136026805d002600b483d804f1db6005473d80e1024a01043b8840724fa41c202ec02d20f602ec02dc1b71bf90136016907b1ee20314009804f1db6005473d80e10082017cb464013805a41ec0278edb002a39ec0928041002601fc2018421083a41a4838908d093e1294843805b115251c4261830f009a01740bc8f31031e36640d5824904863efc5298ff280bb00b47b8830f211a41c4834907b009e3b6c00a8e7b024a00bc0208d07000201747f98a531f7e09240548e4a80bb049401780410486278c725878f01521a54081405ba11a41ec0278edb002a39ec092802f0f361e7c3c7804d20ce328402d8ff31f7e40fc0f9810305be3db2003c18f000d013606280c1026e3dc2009c02d20f6013c76d80151cf60384092804d282a12bc088879f00b2004c9a74059809e3b6c00a8e7b024a00bc020804b001a4234063841514d1004e0278edb002a39ec092802f008240fc92a8013001a031c125805f22c50136843804d1e6200b483d8f71018a017402c8d13038a418202cc02d20f6013c76d80151cf60384092802f00820524a578059022612bc846907102221e7c8b1844f047609346fe8d6120250176016907b009e3b6c00a8e7b024a422c02e84530f5e37f43cc81c1115251c483084af062a01ea026c0150296066c7b880151cf600b483d80c5009e3b6c0708125005e0134257811128de1e7c2b7908b09a641c42278cdb1bfa08ec0648510809b005473d804f1db652bc02687ed24da0b7c7639254809b013c76d8f71207e0ebc078402d802a108c016804d03b634940cd407ba95e40fa026c8891ee100b60169063210d00b6a7f89a5299100560268014804f4b148344015802a013c76d8f7101963cc40138569016e526c1878581210d009e7b880150a9601ec0658f31210e06546cc80d1210649cc079804f1db6342401684af097641c4a97841b0dae0fe401383cb06061bfa016c087017a00b40278edb024e010471a93770f361e7c28c8cb322c651941538549202626948e540d1810e02f4016804f1db6039c84181270082252c3bc94471156526c0f084b309ee03443d794d520d21e9421f83d302a605443ab851b04c60b04111820103e10346841804f1db612bc25d92c520e101ee00a807b0af6421a03dc143009e3b6c7b8812700f6421c0bf81951e62366405e88ab03c212bc3d8925707aa32cc8348d1520f501ee8438f71016e050c00a804f1db6049c684817f02263cc4838807b0a2e495c1ea840320d241ec84680330152))))) (q (q (q (ReplayFast.packedGroup 6 0xb8419e82d72c6e2c6216bc6bf095e016402f8b850e0e0af45268bbd04c616c436787d1066a2f02166c94900b2293402f8ba705ae12bc5a9839312962e141668b1904c6000419d8bb90d7622e468680fd265a2b2219dc059149a017c5d38b5312960b3458c8263066a21a48629104866b016452687d9065f5a6468e42d780b20e4c4d28bc084a31b4c35e9406825f0164097405f92920b5c4f8805916321c1c02c82d70a8a59945268b9104c60cbc02f8a8d057a24845e0894b0ca218dc9cb8bbd16a616c41f284290f6d017e2a2839304a2330c165805e865f01645268ac9246e24844018bc110fe5af45a942538e0e19441318252825f44dc09742d7acca15144f882d700b20cbc51e8b03074e098c321870708c210a4490847b173e34c43288342865f15144f882d700b20cbc19a833b124211ec26a834516be2bac5138a7516ae401c9e8822a868b10a4960875f1a6a34c45e38a2f163a19441318343aace08aa19dc335065e59942a282d71242016426a833b067b1b5c172433b8676210c43f833d04560c8c513433d96be22ec5e6433b89ea1544429887514525aec5ad4335865e15444f882d712fa25e43658af714664e84383826305c22e0416488992aca0cce9cb8b7c865f15144f882d7072609441a48cc3134a186c73484870d5e017c197833312fa25e45c08af71466559416443338b5e1aec8eb8aeb21c6289a197cbc703e228bc4e88b1d13aa0e641644323946628f48b08a56863b436439a9092862f364c230846514450c4e29584fa8593098c383865108ca0aacb018637114e22bc3ff87d522161d9c44f8373281610a4216843107720b2416395d518310bde3a086d511690bce84b909f0ada3de20abc13f0d4501ee4a482df00b20bdc383826302ae1924957913d0a8a06440c28199032e0c4c31b82ab001a08d45ff91cb05e60c5c2368f831c2a3cfc6d38e871996022c071807b0f0e1e143ce87a7116e054c778842b06322b541d286db1d4a173c08f8059173613d4a5791548633193ca8284ee862f2ffc5a5828385062d6a18ac34d00590c4e13182df17022d7c5d98bff0c860c2e0518bcc85f316c4b9541579292055c00682ab178d055e4a48bc705ee0a9411a81f1000e25240ab4235869e12b20abc0590db60e945a682df00b2472c36090dd0322065c9d091150c9608d412d803502ad0bde4a48b270556001c0068b1d00b2472c95781850332065c17980592656369c7438f3f26b6021c0718e7e85e755cc8c142e98e820b7c17442eb86822b8a174c2ab001a22c4173d0f725461e82051c5b10ca6028a134c26926b10b9632482e52986486a172c5eb295a460a170c059134a1d3493f8213006a4e9c21090a885af158c0b085450756473a15fd63715ed07a615583ba80b31d3c02c86d50a8e5ab430a855d0e6d0166b4581e912be01640a842a79a1e200498540ff89161b04382910524f22c6c43386cd0db608244ca895513f901662a3872903d2257c28c968b0e9e1c44b5689210c5e08140bd801d0556251c07f8b9704c6194423180591a62407c663428d8fea06fa140c07f094109a610f8f9683d31d3c29d8947161e5a2c5d4874f2d12079c5228a89041227844ce8bb3055607a207cd60707d654ac07c4257978a07c40598b9684a75af488588a684a30d240b0964c849f009400f80f70079092e3678382827355a409c424184de00aa11dc42b09161adc5f787130296233446588371092111c4c884a8846b3a1c85784a321ad08c636c85d484571944b0142298cbe45fa113c1ef0d9502360469280844700ec1b4840305be060a10ec6c505de16e210dc65d25ae565c1f982350055083e4d08174840b28bc00e8a4484034a0c2a68862811f0824047402f805e3fe20fbc54f161d07ce21c802a83e32b440f893f5156907c655881f3159e1adc0f884f503ee476c55441f78aa207c20f9c1c5159a367c56586cf0b6224843a6864703e258a42a289b91562297c55e8aa9153e1afc15e92aa83e32b140e28acd04322b420e2cad1038a252456741c5838a2b442b28ab50aba2b140398ab0838b46a456841bf8a16045a0ddc1250305068601485aa8307010401785f2816702cc30190fd04d609bc16b91f2827318cc21786510a9e367423288452d42116c22b85730aee093405c840b08e904de32286590ea604dca5b81390cf905f624488bb07de13d442040a78ea6029c37f417b976600745e3417988fe0faa0bbce411e42128c78e417584361d520b8c10b034505060a095b082db15442a78b8682a300745ab4143848607ac112413b88025872093d2a707364a8a053c75303ce049c23c847700ae00a405385de827311dc3a9857d0a2a1bfa053c65912421a642c280a704b60954b80829d039a46e2053d2b7014e067c0ce867f072a4da480e40a782be070c0e285e7072a029a09bc33704b249fc3a98699296e44b406d84771e9218442c2942a826726742c882930af6544c2c684f30ea61fd40998543176a2e0c5b08ba109164664954886717922144aa28a29179d04ce2c882930af6544c3fa8ba10a86154c5da41319f2e1502093c5ab021e16a2091ce2b1eb1046e19b88eb03ea54ca08bc1e70ab60332089c58d0b2a09a2087c58111fa041e30c85470afe15ec2c08543262e26cc0264103872a001a07cd5e30d0503ce33b828681e3) (ReplayFast.packedGroup 6 0x122c00c87410daa16b4b1486150c924a142a5851b24f221a443681f110fe474c0078b93172a193c237400f8e820164b148615250a1b5439c85ad08f6084c2a587410d2617c416f80192696189c007817f0035059604795a91b3e01ec047801902ca05ec5818ab9173e098c91b88030422346c5cb417b80f6042404781651b3e190c362842b02f627ac0f88b1d178e0e64129417b8c92445a0b2c6d70d8a10ac24587412c524b44324854b0a3649e443681f123a6084a047c165021201ec00c808f02f61d040e28a630a9e27ac9298a9110da44f48e983910425071636a874111b20b844518a8282f70d241708a96811f01ec084808f0d7e122c38281c502f5084e91b8340838b25244dc8d9f05c207c458e8bc5246e4d24400417b82121afc0b2848b0e0a017c4a48ad902f60d149a488672ad105960b28213055600741a481c5046a58dc58e4213855619843a082e7001905960b286490cc201641558741219a003485390f725461caa0b2c10900f6059453282112c6e29aa0b2c2ab0d8e1924321842b09161c1419e82eb0fd6204442588692332059456a831904c658dc55041658d7e0d3c9b683bb03fe15b44cd85d6821301ec32180590856122c38280190d8204244a4812f0db20cd435f833b1592192417082e505762f045de85b10c9e4d24368829f0d2a20d40ff932504ed04be02c8b90821301ec00c894900b20e4c4d2864308561c145e08b911592042458c8263246e0004af088028213016436c8393134a2f041b6814b2ae221a441b810917721e5468d83d904ed0426324816480f70164084812f00f6006402c83a70e82228c2f8801900b20e9c3a0847b02f229cc1c98565144905e63a089690f4222c4003800d07264a92097c12f00f62bac53a8263072626040008b5f12d218dc080412f803201641d3807b101e29d407fc15f06d901eeb1b82df003201641d3807b01fe04bc0bc8949134a1d3401a821302a105e60bc894916bd05e617489690c6e098c141412f80b204264a48b5281ff006402c83a705be03fc4a4833d16ad03fe16f93f5003901ee4a48aea80330b340848705091a04bc00c807b05da1d0c36086d51372237c1cb80ff04a22f641a09229153503fe00c89b91b3e0b34084812f00f61af407f86cb146205e450740ff80320b3409782ed11be0e5c4dc8d9f021201ec3a1848d0a9a03fc5108a0d0d9e0af44aa82a685db01ec16f801d021101ee16f807b12920b845ab4179857a0be203dc9491b3e0424382928310ce0b7c1708bc513722c7415e83e516f5006609782df059a04244a4807b065e05e45e3801905d905e61668109065e4a0c4348949025e153438280590b5e05e452c92fb046d05e608487052506219c24690ed10d201ec0bc82f72ba62b620bcc2ab02f10cbe166812f129201ec16f8151021109462d7825085ef29645938bc7057a098c2d786bd1a1a2b649cb8bcd0d9e17843dd87d710021f9492f954d075a298203dc2f700f62d7c197963715d50cbe16f8109091a1c1415e832f00021b2c19e928d0d7e2d6c1e886cf102e5b42197ca27055608d455682bd04c604242468705272e2d6c2d886cf07ae1f4435f86ca80f716fc89e8a27072201ea17bc1090c92153417b84f50d7e426c94b42f7821210ac941886917020bae236943e825f04bc19782cd02120bac6cf82e105ed0d2600e8a9285ef13d417b824b14e10bde27a854d255232bc54742eb859a0cbc0978109129229d400c8a96825f0d5c3a082cd02121b041978357025e0e4c85a84f505d600644b482f70e5600341b2828f110e38746a58dac803313d42a6801885d70e4c89e84f5091a153498b82eb14462aac5aa85af0d7634341a4412f872642d427a84af00b2024409787410be249b41af94af25760d645558b590da60e0a1acc4af072617c4097874124da0d7c89e84f50a9a0bae94192a910da28bc0f891d3246e4c0c1754357872626941668059065e135408484f5091a15342b9887510e621fc4329199113a289c5af86092c050cbe16681090d964a0c43691d32c6e0cbc1ab923706820afa1abc94914650cbe16681090d960d6c1ab84f306de0cbc519835913fd0dbeb1b82bf153a0d663a09316865f0b3408486cb06b60e4c94188690fb20cbc3a0826306b10d6e941886d23a621a4421963714fe27e45338741246e29741d488bb23ba29f21abc1090d964a0c8d6887102120d5c3654359934a2acc5c0858f26250d5e2a6910c86934c0c57341798fb221fc92f860b2cb904260bc810900be1d343a08bb3148a2d2c5d4846d03f24a4c960884b0c1221fcb0141799292042402f832f02f22a22197c393000d05e602f8ba91696291402c82df041205e45d9846d055600348e5916f1fa105e602f8a4505be2ea44dc8b0f068e4e82084c05f0b7e0d241b5810905be05e44a48a4505c201ea0bcc741057a1c1c02f8a4504c61d345d98211065e2b0c9cb8baf07ca07e2084c4af06920dac0bc805f0e121d343a08bb3148a2a241c9821115864cb436f8109078e4a32108d6990ed105e6324805f0e1258a454486d50b9e4a34458821102f10d460438e0e865f1f5c1974349ac6e017c587834115bd0d16170833d17990d0e23985f70ccd0b5e07196b302090b36166894905ae0cee02f8059174e00745dc42d792920b3416b833580b22a3216bc0591296)) (q (ReplayFast.packedGroup 6 0x19c41b187530e8e1c3437586f100ba10ec35886dd00c616ec29b852b09f2035c8a481a280c7001400f805d0e1a10ec358849904d600aa02ec6770ce21c3421c826f0b75007e00f80050dea058402b8efb00ba06e40db91e080bb0d842749619090a1964924808e808f15ac09584b91e5237fc6c8401f800a1bd4b0c81610de21d1c3a980571df60d841b186eb09f2007c21e8fdf26d2020200fc7530dea58643a384f90e1a1bc429286b106620ca48dc400580ae1d4c3a386f5003e011c02e81691e6e3bec1b5849d00ea018c23393bd070e072c0dc865900090046783822c800b198428c88eb229206549b483e71eda020c6758dd51ed601f400881011d9e02d46df80051b9502d667581a51d6a3acc75080b51c5904066de8e99199e3a72008cceb008203dc0088f01034a3c12008c0411e4e069478a8e3f0082128c0d280111e1d03de0208e5f01ce05643d487ab0ede30241268e5b1f3e3e8c25182d680fb397c7b58dd519d601f405180f9008203da07cce491e163cf479c93551e8503de07381590f521e9c42d876f0f623dbc0f08fbd048a40c481584f51b45028e07b8eaa80fb33ac03e80a301ef3a7c7778e391dc63bd405ac0e326ad028e0518e131ba2349c70d40a3ace23cba002c041007e00146db8dc926ae371203ecddb1e1659c4755407b849a2c8a023c49d254619c439f804b027a03e42338527008d017600f816900ae3bec00f8467070e06e423380690e1a017200fc49d00ae1c3437586f100fa01ec00f80a31e6e093c37184e9037209548dc40a38e1a127402586e2803f007c8c4407b80ea01ec0109149016a01ec32c807d093a1d4c3a3870d0dea028c9518677009603dc09e85bb01f314bc29a853709f2591438040a38cb2015c47593c30536087c12a9409014503de24e80750b6e222a05ac49d0ea61d1c38686eb0dea02d433b804b050e0a2c0f688fb24d64fec27c852f0a4e446a05ac07b004201f432c807500ae3cdc4759149043e028c35781fb038207342a040a38ea61d1c38686eb0de21bd4358867303fa0954a5c92b7028a13e4296819a80f701f432c849d0e1a0b74358849700f600ac2dd86770162477c14e89a1283901f6051826b00f9028e02b8efb254604f424e804b0e1a1bac37880f70c5618741438289039d01f638682dd0d62125c12040578ea601f402b807508f90176076819a80af01f433d86f100ae033c02e89ab06520c9c14c405d80fa015c06c80cf01aa0d8c337867b0ea61d1c38686f10dea13e4040833100ba0a62040c4990a5a5a9a03ec70d093a01f431580b501f101f603e841f0ea61d1c20d80810e1a12740b086750cde16ec07880a30d6209bc21d40a38e1a1264292810b0d56068a040c00f0eaa107c93f821f0e1a1aac03e808100fe0da407c8fc30836107c37586f527f601f403f8369010203e4078870d0cea19bc2dd810101461502084c5511605040e0078ba082031c340b3852d08761ac207cc70d00fa10dc21c843b0d62126429b852b02e10206007807d00fe0da438686f1072a411c0b482d30b7a020419685ff03fa01ea051c00f083e49fc03f867b0ea61d1c136826f04d61aac7ca8395005612642b390c51f75023e475813a80f70f3424c81f280df159c7d5405f85aa490202cca0b00b2236c502405994164fd402f8059140d017e0078a011412125414881f10d6a1a14b5f8a0280b3003c50489ff00e6575a00dc00f020500667818f28801f2524007805f0032260417082048033003c00c8a3d14b2016400d8a5680b3003c52c85b1001e0164526805f148a28cc382956908ca153c4348237144d006e02c8a4d0db228cc02f8a450cba55a42a78869182a289a007c00f1292006c15f83930002017c02c894b03f21b2c0378981170101be32182630556040200dc019001e252415f82630e0e1c445b3806f0db20b845c086370556017c0fc805912961b2c172842b06322df2007c00f003258dc00d874d00be191cb1482e101f2269403d8a8111462a2203dc6c100b201ec0478347074e1b64105408f80be25245d4407b8d82017c3848adf15f22c1c1ec86d9041209a47e4401b801e006c02f89491765006e155800f2c6e006c00c805f00f605e45a5407b80be18dc03d8845114a2c3c214863700be094c89c8b8b20a602cc5d7407b86821d0436a8ffd072e10a431b82528037017c02c8949174d003e00d95d3001d006e00d8109003a023c007807b00b210ac245805f01462c740948b2705d621a409740a3801e006c084801d011e01ec321801900b2098c0ae81291b3e028c5e2415d84c60074187815d0bb20cf412b415d803a190c245830b0c8610ac38282ab0632153c5e2851b05d621a2084c07b001e023c00d842b09160e4c0848263038a153c28d88690fb2260498981ff1a3a55d2033c3a5233e08cc033815d016244a2084c07b001e023c00d8109272e2852097c1f7233104260848981164d0426155817a811f003c00d8019025e023c02c8b18811f133c08f848101924a3419d401b929e003e03d8109011e0594007801b0db226040bf8bcd038a56a459341c58c86098c051417f855605ec56a8065142a098c91b82111006346c5e2417b88da190c327866b114e2194ab4401b8c8610ac382801917360e4c4d28b9f05560c6412f82632dbe2c0a007c165011e1b14084807b0856) (q (ReplayFast.packedGroup 6 0x2e37886eb00060d7c386816104621cc4008818f03160d942748191001e18ac312861d06ce0b7c28c86f50ac614940dc81b702ea0bc419b80151df60a14acb813b077a007c0058081282e00dc18d8de51e3239840428ecc803f008ca61801e8047013c89286ca802b000c2b18175036e06e41af836509d2003c312867b2a524a7a008c00f0c56189430e816107c5003e00780111f864c1c00186eb001e0044aad870d04e6008400b8537098a0d9c1b293bf29f61bc41af86730e62076c28c86f50046011c2cf847b01b211f420d8661002a0bf417f818700ba014402b84f5162228bc2a88c4480af41f476b8f2d1b2a14046ff40518ea22e4200ac62301b211f4a9484030836117c21380152942068a00ad6df03b60b7c1a682fb031a4cd402b95651d1e01ac526806d0522014446688d1106e1d9c5a983bb088e09e404e8f171d6e3f4c00a96fc80db0b34105406b8e3a4084126806b1b563bcc74480bf037501ae1268e3709ea123c08182910e36233441b8447088602fc1ec936080af076c02b805d8d96252c11686390aa22d9a02bc1db076e20343ff876300a2065402e92370421014635b903c808f008c79b81e70511008e00186eb001e0044aad870d04e6008400b84c50de20d9c1b293bf0ce6009437a804b0046086c09d40238b3e0a9a008c0030dd6004429884fa802315642b18289036e06e4386802323c1003e00186eb0626011c0078563037206dc8f08174801f000c37583130b2e004437580030626011c0079552808f1c349838175004719c426040118e1a17fc23d400f8de21bac00181910e1a062c1af84910e6214b437a836506ce0d7c16f851909d207940c784030102003c0088023006e011c8408e7320e609340638222806f38c474d80371acd011e25c8207269e390a011d00d1e36081c7604011804615ac008900c804741cc0238ed280230204063856b21023b54739824d0445003e76c8d97211239dc8089077018209340dd400380da000c0b086af2345001638192f880071bc4375806d0b7a1c3400286b106f617a43988c1302c201240ba806b0322073c00186710cee1c82001c70d00da304c00281610d620dec024817506fe01ac29385ff0dea1bc42de849d05b2320c19b83eb1ed606640cb8d5d0dd617a4398819119d619848db82db06d614646ab80030046020c1fc800f1aea3aec028801100ae392c3918249047a3f8a008cebb19d63d343b087990f4a05540088e9680af355c7b58d5d19d6015a028cebb1aae3dac6ae8ceb00fa015c028407d99d63d4c75080f71e01014672581e10e461ecc7c880a51f4d000e6ab83eb19d6146401580f107fe1764028894b00fa000c0f087af0f4a05547898f151e2238fc85d8d6a8007355c7b58d5d19d63d4c7a7800300f501f66ab8f6b1aba33ac05080a300fa023c7ac40a19aba07843d787b50f4a1f840aa8177048a0ac4a6a83b100820972028cd571ed6357467580a1016a028c05d80e1008201447708edf1c66032c6b440a39aae33ac00181a501463d7c07c8f811af2395c12281aa8007010400180a31d46358c6f787de801f003c1074175801e05d2026c00f00990b76007970485af003c89a42d5801e50a2166c00f23ed0afe0078f88854f003c70b429f801e2a2a14dc00f25590a6600792648513003c3aa4287801e27ca141c00f179109de00789ee84d3003c569425f801e2b0212bc00f156d09460078bbe849f003c5d24243801e2c02120c00f161908fe0078b88846b003c5d6422d801e2e0a112c00f158d087e0078bba8427003c5e14211801e2b6a105c00f162d08160078b8e83f7003c5a841f7801e2e620f9c00f165107b60078bce83d7003c5ce41c5801e2b5a0e0c00f16c1067e0078bd0832b003c52d417f801e2ed20bdc00f176105e60078bca82e3003c1ca4167801e2a620b2c00f0a9105760078b5c82b3003c5a44143801e2ba209ec00f148504be0078a3a8253003c5254123801e295208dc00f16fd03866ab80bb0082028c1d885c30c42253205dcf6b19d6069405180f902aa1ea43b78245205615c481840b5816a02ec020807b1f463e842b88f4e81773ad475985711d4102d67a98fcf0ae23f5a050cd571ed63574675807d0246023c7588f111afe3f1c04380f6811f09141d88d731d4e01049d7407d9b363b747e08f73202a3ccc847824529ad01b600783950009017650a8b1900ba2c0a031c0c31d1e09347254049809209c41be838b086e10e416d802a80bb13d459e405780ae08fc39185711eb640aa02bd1630ed61eac65981551e6a15c46b78f131e3e09e405040459c9a39cc2b88e70800b4c1c00786f10dd61c342f6800502ea1d540b081e7033d007e82c905b089e37da002c70d0de21bd43a3875300ae00141878363003e19c433b961900ba125c21b832b0d620cc42dd832902363d2c38684370b76125c1de800b09f20a24a0681d6801715f4201851929ea05840c7955303161c847bf8dc100c601140058d6d1ace35546af8d81011602ec40940459e523b4c7388fb51fda37e404580e100d9002e0408dc100163c6475c8ff11f263fbc6f28e61251609243d38044801701f4005408181023b540928e72810304ac8bb407d848608f47de400b81821d84112800b03d63782031d05b20be41746c68fb11fd63bfc0a1405d800a1bd4b0c801f0cee) (ReplayFast.packedGroup 6 0x164556926715a102fe0af839f04e203ec8d18c132b5202ec14181950426059c0e09267045902ee353869f073e1964136962712e219148cb82a90c520f1415140b98d86013201dc67d083e45c2009c1e700260364b8186f50026108c06c81471f1e00e4b8080b880271bd401d8035002500ee05d803b0dea004c0c884d521b900ee0a3803b0dea1a0c05f80bb0182123c02286cb00360d7c55688f10381030637a868301ae03742108013031a0644a2c40bfa05e4d1495140bb8dea1bb47fe803b8dea004c01a91370dea004c01a81b5028e06e49d3803b244a108c6d240b9a37206d4b294029826600a205ac5432b6902b6315964281571d4c828800d076634647c540a582d20122051d4c30dce25ea050d493090a059204ec09511b601ec04a88db14b2027487795a9002a27ec9ce88c5235a06fc51e918f1465027646d8095142e006c51986b7037e28f4244913b264e016204dc7530db601aa04ac2190fea28cc5138a3d233a232c42480a709e64b7c1e883d921fd023e361803081174c1c040c8db147e242c3a38a4103f201cc51a400b9dd20d94005407d863a437203dc2dd146501d643287632d6a1fe2038c51902c901b631a82d0808f444446688cb118a1f643f4912b008e5532035c6c30d3249fc19b926108421be44a292d305e101a611b887480c70e142f6819c80bb1b543a4919a80af10ac8078bdc80a31bbc25e4045808a2baa027d31b0d9501169fa848f009e2b7c0a196bf15ce01143a486cb00e62b82027c14327ea123c24680510aba2b843fc886b119e013c573849522d62b8a028c04f2a262b9a022c143008a2b7c027c8db15c2050c31990190d950116022855715c10116943855f007f09d424740318dfa000c37b4015806200fc587801515860b04829817f148a47440fc4015802a4c9c544403fab66005600a8a44806f1b0caee401582fe00fc46688cb118a1f643f4912b006e2c3caa680451752005402381ff066d011e1318641012a3f1200ac03f118a44ac01b8b0f057a00540a5826305be05c446687d917660aaca05801b01360a240ba9562806f00fc46587e9205e2b0c15d834f14c22ea401b817f17664e744688767119a21fc52282ab0d720b7c4d489ad15860d3c9b6803303d2080c0968bff175e193cb7a94cd0bea0314a6a965d169500de5228037205e2b0a022c20904c65534a1c8fc4807f44440bf403d8ea6059201bc17f0d720aec1a7936d14c207fc88740338576560a018c1f921ea0b745d3817f03f24c6c4668837169600c4b428ba880632d2c0bf8c4f03f1009e0138ef31dce3be2013c02721ca12fc86140279dce4bb2011c0350033006487440218cc20a24003401f82da2e8c2a98b8c803315a436c8019021a12bc00f81db1c3e1bfc37b86c509da441c20d847d216e033c06d807500420c3c0a0830d1d21007e00c810d0db212bc37f86f70d3e1b1427686970d86441c7c581b7035a06e400f80218256010487990b71c463d1c0068417006602e4073824d251d007e0a2812b021a012c951840308360c3c1a5811522be1e7c3d188610a0a007c87990b71c463f7412482a0803f3a0c0c490748033008400c8efd023204747c5802320a2042c5fd8efd095e072c0de8613003d008e00c8f8b21d204d40108efd023e046425789c729724a8c7ee8ffb001a43cc018804301861f7461281cb1265008636c80d080333bf408e8119023e06cc0d381af18061b6425780d90032042c37b869d0d86139c700801fa1d23d1c74880e3216e5814207938080331b142e493ab0df5005e27a88d2802b098c1bc400b8d5e126ca8e9142801309440bd815d03d632bc0bc40038016000c38686eb001200542948525043a03b40cd8017015a1aac0ba4017802a158c005870d0012005429280ed0dea1bac0018529043a066c9b486b102ea005c00f86610cb21a04386821d1e560bc472e8dd505be146419f829d039635d46e185610bb24b5c9628f6b0032008c0108e7880472c8c03d8f9c80433cbc3dc8f6e8033370c7958e5d1baa011400c80b50fce3b343c9808b181237ea00fc6710cee1c9a00bc61d0c4a1c9c77d401183a600440e840158de21bac001835f0e1a05840ad86730e62002c00a936903a1005600186f10dd60d7c386816102b619cc39884850016074c0e8801503360bfc008401580161bc4375800306be1c340b0815b0ce61cc40e881d3090a0bec008c295052e02c40fe80148013004400580030dd61bc437a801f0e8e005c004816104e6008429e819d2942569479b40098dea1bc437580030016004400f87470012005e38682fd01de0c0c24884f880131bd437580030016004400f87470cc20b7c386802303960734675856102c2005c27c86ab043a0bec24c84970a620cdc07983e91baa3dac004894b00e23a3c0f087af0f661e0c414802723be45142ec821b0bfa020c12682490156377a013ce5f1b8e018c81040099ed6397c6ea8ceb26ba1cb4492824d007e1dbc8b1807b0f0e1e7c2ec94910156100408080090306044472384bb1c89008e37886eb0006002c1af870d0ac2058400b873119e9007e00882890dd65b5a008c00b00060d7c37a80290ab200442d180212502005e0b08026802b1c340a6801680231564139400f816e01a4233400b8022003c315800302c206440c5800b02b6450c0fa826f0079)))) (q (q (ReplayFast.packedGroup 6 0x182c3029315114e20343f882c107321c0c1a7912302e600cc9b68669076a030c071824502a61ea43d687ab0f221f043f18105041a0ac4031834326ee458c021832080bb23443b388c522560dcc1da82b925c1009e330805c8013009c004403b80760022055c0ab0011026e04d8008812b0254004406b80d6002203dc66100f50556330901e819b198406641518cc205d2053c0a7001104de09b8008826704cc00441178cc2045a0a6c5330011051e33082b68227198408941458cc20b720a1c5d1001104ee3fa8008825b1984b3b412b8cc21332094c66104290496a7b8008823b3f34004411b8cc20a7a08ac57d0011044633094c4820f589c0044101ac9e002207cc337001103deb00800880ab015400440f393420022078cd4d001103ae075800881df544c00440edaa8a0022073d2490011039693f800881c3237c00440dd8d32002206dc6610511036615a800881af1d1c00440d18ea60022067c6790011032e32c8008818f191400440c18cc243da058c2b300110226340800881031a0c004405d9f5e09b40c9865f010243dc0ee93f502d601740af933d0242577a02ec26d0326020402e80090162429c0e192a7018102061d18193011206dc04040bb8c6611942a787fc8103304c9d6847b293e02ec00480b1214e1b5406580c7054a0aac4b48f630de202040af813d025204bc32f8c0504e24cf42a79283214229ba040c009010224ac22288cd118a233c421887f235a1d94b5088e3027228da065c009062e1194231829f168a123c8b4889a818f4eb423d815f018e059481440c7a75a002405890a72612030699d82bf2b9902ee32f83388163057ca7e402f824a00ba049c74905a9009e817802681130e841144067886e03c2024d3ad07521d242ae8088803f154443b40098012007c024874917010126004801f2cce2e02004c049001100d637391208013007c5b28067001200d4958801f071d019e00f894a80934fd400f8b80806b00d400f81f8806b007c9838b8080574c9caff801a803f00d40158bb30916007c00486b70e2a23148d687f8805700ac1878035003e002498d88cb10a20124ad793f50a962e1c27a8a29272e2eaa024c009091600ac37086b727aa152c2178908805700d4004801f263623148d6802b2ad22afa015c009006a00ac47886d527aa4fd42a58987170d00d698380090d6e007c38a8035173e233c3b296bb16bd00d600f85690512001c2b080350046064423d8eec805700ac98380488057012400486b700561c5446291ad2ad2007a031c4891ee9012600486b70e2a231402491ad003e55a45d940498e762c9c004801f0d6e15a438a88cf0eca1d2c5cf84d5223100ae004801f0d6e1c54467876527ea2e1c0b687452231007e00f81ef11b600ac0f38063074a0122031c1e70a8615640b085a50b4e108c14082ce805700240158ad903de2c9c47881bf173d00ae56c815f0012079c1cf95a903de2a5c015834f05264142024c0090d6e2ecc5af848b25c63684a269576807b034c0ce401f80122f0498d88c5260e46b45e08ba327ea007c92940298ab6079c1d28028801300249fa819e801300f40e2819f001223a41284009801205e408d81eb0aa21b3c0be815c801300240bd803d038a067c32d95f4801300f40e285690a324e5c004403d833e236c12881eb007a13d408d403d807a07ac0bd86d30496058c0bc83ed25ad00f60f582510aa21b4c0b08563023612140ae82d708f613d40be90d302f252d496b402ba3461a9c34f81e70e1e06fc9d6873103a6073c083936900c500a616582f5023e1b9c8cf806704aa0d740eb84f109d602bc91240278092057c8d186a70e1e56a4357869f2b320e7c13880bb26b2237c0148753007a024c8628567004e1bd40ab81d303123f6484c8e8d209a3be4171947e804f057c1cf827102d6024c46f80290ea601242b381d9016200ac9b4809502061c3c13691a3007a1a9c34f8027237229bc117821b0dfa13a403140278cb21c3c39f86fd07921cc4013409380521d4c1cf88df02be468c35786a70d3e09c4acc865904da05ac38780350182024c058802b23e60f2453785bb0e3e46e2049d599006a057c8d1870f04da0e7c1388049005200f434f86a70cb2478415182b5056619dc1fa80930dfa078c03140c18cb20c244d08a6f054500a6024802902ca0e7c46f809502be468cad48271017602fcad4815f23460e7c13880bb0d4e1c3c357869f26b23f72014c39f11be02540af91a30d4e1c3cad486af0d3e09c405d935903ce00a47ee80bf850606541048166812b56a40af91a3073e09c405d80490d4e196405f854b234a00541a480bf0cb2057c8d186a70a9646940248015073e09c4ad482b92b3202ec2a980c1012a032c46587e90d3e031c530854f0fea2ee204ac095234d032ead4815f23460e7c13880bb05221c5a05fc0492b52057c8d1839f04e202ec35380be818f0d3453c40c1950a28f455c8923172d02fe1cf80bf01ca237c13040bf93ee0054971815080935664ad4815f23460e7c13880bb0d5e0ae40b58c13208e012407d82a90b361d2c2a581990c5e05bc01580bf1546232c060848f150a2d9c51e898d172d030642887e91092179438180c7091203045648a8d21da2ee2063cab3146629fc5bd834f14c1030624496d109ea4d4c1e883cf07da44cc26386d30fda) (q (ReplayFast.packedGroup 6 0x5864a6882cd1dda56540d88e6a803300fc022856901b601242b48165003101260248045007e15a406d4049809201142b48097000d012601f80450ad2036c024404f802e08040bf4049807e01142b4819505564e9c89b8c8f00190116328803f042601140f982cd04220b0402c817f002e18d40248103091a118c2a9822d002e10ac88290f910d221b442191d308b64f4c4e5404981260a32022c017007e084c02c817f0092052c22c8103085601142a98a9523c6148a024c3a5042601640bf81e72b7a040c0228553152a20fc4329105045901161f683ef21fa07b201fc045007e4fd41d490fb0a96158c14c8049049e0814246801708521b8432f804f10d20a6a027c63508ba305410f4049802e4fd401f8045018243ec2b184290a960d040248017272e158c060822b027a04bc6578122809318d445388a510ca20cc41e8a95063e0fb487e804903ee08fc89c80c280934a0c45d8234808b4c1c01f8045049e4fd411f8551002e11b412f80490481011601f93f5008a154c2a78204808b4fd4022824304ae00fc00b820508da01261cc807c808b005c215803f0c6a011411292830cbe21a436a83ab2082027c1344045802e0d0401f8399018201f201fd3f50122012200bc03f0382005c9fa848e802f00fc02281fb0382013c038856302b2005c3654071807e01140fd81c1009e1544a6880c1095e024486984f50d95013e01f81c101ae00fc48581c0808b00fc46d81c0807f013c02c8071008a013c0b4933d012a00fc05980db00f502ce03880451e12013a03dc03f00a6289a027c0ef007e01c4022804f072e01ec9a28a27012a036c029404f807e013c556807b80e20412027c03f16a6013c46291ad11961fcc3f48b4b00f6123c0598a750d7200cc3fc95690d1e4dfc19240b380e203fc022407b807e2d4c5a5807112a6255c46291ad0a3a2274219843500f60b0c162407b8da600fc5a98b4b0a9a18043654073a9a24372038c03f00e62ab4085807080e701c4257803f01de2d4c365931b09ea232c42880bd00e628a403d407181de123c0868071016619540b24071809e2314895803f155a0e64225848f0db203bc5a988c906ea48dc46588c502961fa40388b4b0baa1b2c53a86b700c501c608680ef00e10436247803f01de2d4cb0a8b4b115a1b2a077c2270d960a3424780ef0c6600fc02c88f9169503be01f8059169604ec24786cb263e463a03dc0e716b500fe36586b7007e236c03d8715118a46b407080ef07522a94ab48aa681df00fc06b80e101de04342b2848e821b0e5c36592d91f5e0112085c8f10d9500fe9fa848f260e236c319803f168a23e4365403fa7ea00fa082d02f008900c636b803081f702bc0e840e9955a2b5445d8ab88183119408d40bd8aa2123a05ac11d02610046362870d06be1cc417d801080b315640f3964b062209ac0128543017a1c340b095c703a6074434e86af0d4a0a5c0fe80b500b2042c34d85a301d2169202cc30500b102d60b080b4817b1c3407d854302c2571c34e86af0d4a02f408285a30182055a082c0fb004a030409080e9825a0342060c0031a5102f62d385a50846055c1d282cf046630ba03ec16529a201f204fc4650ca2210c96640758c6601d42a784652ce901ee2b180ee80bb56940ce404382c20592020c04300823afa02bc213151a29344ba8bb880a7006c81782ab001a0304951801b02be03a48d1402995ee00b4029956500522d9c02e81f900f6052c02b86ca80f701740fc802916ce079c51982630c66027c03d81c9279501ee03d81ce813f074c03dc10d09960cca02ec5590a86571c0b0853d093204a2029ca33055600b4731880d0772076c029800d000e0ff484e82b9021e06140cb812b03a9014e0a882630c6605ac0fc844b0e2e027c462402d80a600b41d583970d8a0e7c02e80db00f6285c57b80070d6e0c547bb407b873e0eac02e83a500a61c0c016839705be285c57b8aa116062c6435b93410da612247bb839d119a232c4628105069a0d4c3ec885101fa01ec30586071a3a40943dd407b83be041435b82ab27fa533420a856f0376132202ec39f005a0eac02e802d075601ec1d280bd022e0e7c2318044817b079c2ac854301f605842ef85a7004a04b408880bc822f00b41cf83ab00a6285c08b82ab02aa003208bc39f008a0e7c0f383a5034213cc149863315ee08ec587407b873e142c08b805d828a2bda029c02d07560e7c0f9402d87560e5c016805d01b601ec006828f00a6065413b82c9042501ee1d5802d00f502f609081d080f70aac0ca405d80ba0aac02e82630c6e15a401683ab072e0a1c13b83a5042248dc3b485e3100644ac41b87d910fe202c13f83b5017a0d5412381c129aa11ac116866b0c1201b202ec02d0756065202cc1e702c2156449c81d0805b0eac0168397074a0aac3628a3300b201ec04e92d9000e28f436c80970ded00b61d583970d8a0174519807b2d86001c46883a50ece01641da92d9069a00b451e405d87560e5c7318263101a058c006800705160a3c44d83fd118a1a2c16382c1225611a41bb81ff07720ed402e8f99032e3fec3c58e2282d705842ac853d0d96109c1294163872e0ff416081450e15057613d89d911c1056e3198845114e1d8c03a96c303f1041635b96c3258e4d4a071c3d101c9030e4e593e680c744ac8ba826504ce) (ReplayFast.packedGroup 6 0x9c07440a5804e02fa00ac0270029028e0138322809b009c026401d804e007204fc02714a1027601390c4812f009c9d04091804e24ea045c0272ac9020e01391fc8103009c141407d804e2aca03dc027160501d60138a8480e7009c2b3406f804e2ae2036c027045901ae013821080d3009c0814067804e07ca030c02703d9017e013819480bb009c0bf4057804e059a02ac02714d5014e0138a3c8097009c58e4049804e2e5a023c02714fd01160138a328083009c57b403f804e2d9a01ec02716f900e60008033002604046d880388067004c000803302c200f4987803f001a02d201fc00115e6143c02a403d800201e489b805515e500e6aa98164806b004c0c8800680670594009c02d0066004c01a847d03ca30940d48006806b009c20d84231b6244c40374013804e00cc000802d218e0204009803921e21bfc862804b0db200d49594039805a431c00081e5010200cc01c80b10a2100e6013806e80273e5c0098db0806700040b09615274a14f434e86a5023a2c8437b403187b2005a017c0f903fe011a016c0270426009c00080091632009c4a586b7005e00b42678ac92b460112017c027005a252c0008033005e0e940739399044200c45de804510f24d02018c027172100be013800100122c640178032805b009c109802d006100be013894b159223c45c8402d804e1c0c01780011296039c01c8a8d172200b45de4039804e00040048b18805f009c000800916320004018811f090200bc05180e48067009c1094031804e0004004821316322b245468a4f073200bc07c81ff26da1f943f4912b11963442017c02712962ee400b83d900ad00b615e83e5136900a608392c50249009e00080268023017c10b400d8dea00bc018801302920004014800d029a02040178133226e00e412d9225005a1bb40b28011006500e6ad4812707160b4c951401180ce096c06e801106be006a008c369043a0bbc29280108067000409994af01ba1bcc3768013033618b4354835f0a4a1cc488d40318332001a017c001001a0204013825b005a039406e86f30dda00a40a48013002e51640698ce12a5a1714912802f0c5a0d7c39890dd21e642dc7c58fdd1dfa1c740628718805f096c02e808300de146401583690e620b7c7c58f471d2238ec766400d805a000406e86f30dda0524009842307aa00e428b800d0ad203ac1b0836504aa096487990b71f161cc434d802e805300040a48013005a00a421183d50072145c006856901d60d841b2825504b243cc85b8f8b1f360504017c0411cbe104471d8370805300b400080290266010a016c6ed00020524210851700d656da014c01728b2060400340278756038200cc0010011001628980a68003009c00281450002009c0ca801903e600c4029401980020dac00c40278002009c01f40218206154c00a40058002006400080270459000601e963f119a21fc00080210c6600540029019008a5af400b400580020014018803d2c7e233443f86330052252c8be8844800b00f400080210c660054002802d005e252c9ee8075127e3f9c24384f316ce0fb4611402f8002008400a802d000a00f4b1f88c5235a5a8422c8b66805b001418780210002005401e963f119a21fc41b8633028a4114003854b00a600bc8fe8097005900be31990450a9623e4245842f03ce033427983fb002e118cacf96ef00da08ec15782ad1396044c0178e150b16071c77840058002008400a8633000a051480c8053008900160108001002a10bc01e963f118a46b446587e9119a21fc3198a7f12fa2acc0198005129621146ce854f00ea02ec15782ad0a3e105c6484005807a58fc46587e9000229fc559936d03fe008400a801d16f61b0cac68b7d000a121c9af8b670ab61b64285956b09cd011604e8a4c807b000431986890d6e1ae401e93dd008a29fc014894a808b00c435c86b7000229fa01ec6b7004207e2016c11f060e2432000c03d005a00840228651004e1c0c00d817101161d240008a87160a444413188cd2b42005a022c03d005a009c00d87490c661b549ea854b0bb900f600b802708da15a4016802102e200f2016c02d0042197c9fa80450092022c155815a809318cc38b88cd0fb205744678765118a46b443f8843203224fc4ae8138808b18cc9d6809112962e1435b96b10a96500c31980270e2e23148958b05011648dc9888aba807b0594a68907480434c1c022805901b600840308049007a01a4006403d82c201cc0168059007a0bf40c4807b191e0c0437f407bac2a058405781cf264e41e201ec14703ca00f2039c6a70d5e13ec29f4069855651e2024c06100b2036c024406180b2036c022802105be058428c81910332065c03094d11e7e3e0c6d483511d0d01862318016809f3c347a2404980b201ca022c059008a006c98380da808b01640b08519004e036c0108053073e02940c88199032e005c03094d128f223346d48f831d0e3cfc41b887f08e24dd2018c02d2689007e2b480311642005c081803109e60064022822d003e475c0f680ed0505011627980190dd21bbc00b822d003e475c0f680f1050500c6081801708c208b427a91d7009e007c14181ed0d8600c200cc03f03e61c1c02285690092006408194d10aa2005c236822d09ea5aec696806880e31b1405c40198092011401f8019092215a406d81f30ac2))) (q (ReplayFast.packedGroup 5 0x10200dc019003e00b400d8015095e005c31f932f119a231441b91ad2256153c8a88021224e18e43e281352d3a141403e804103be053c42c9237285d0086456802c8037000436c81610baa2bcc00b8019003603947ed808e8037007c99788c52256233441b802d012e006cb42804b246e07c200dc01f0c7e0094b3d401380de014c91b807a800f000400480010042004c003801b0286158400f802d002e4cbc46688c5119e210c8958765014602cc91b807b2d760102010d3270035001e0168007004e0594011401b8002002400d401f800200a406380e5003e008401d8001026d008600080ca803f000402f802100d60064033923710021fa401480f903fe007c02b936d0d7e01b200fc0010052031c00c805f004201ac033923710061f6407c81ff04c6005c321827d054a032c044845f003e1b6441b80e507a21a84221842b00b9007e000801901a2007c01640298102017c2d7802100d600ac034806d0d7612246868001005100ae36c802b00be00cc0328066806701b436c802100d648dc402886b00661a8402e4033800204ecab4802c8057000404080570d7a008403580a500be4db43f2912b246e00a60048066804f01cc009402180da008401380590059009e000802700d2005c010870d23ae0204063916100c21b94078869d01ee0494a6185d3287a52b2013c02102c225b2010c02700020174010806900e2122c0148057009a1afc15e80e501f20f440ff811f002e03242a59199252e219c27987e9118e2c22014c021099e01a2013d02f00cd0086013802d095e0084000809300ba026c36d8071002e49e4040402780ba009c00084f5095e1acc35d80810db600a41258060804f000402e854d09ea005c954929701c60202012ca2f07b20112009c001005a00d40198eed0026026408f8119004a045401c40258db201e403f93ab00b5004e0008009005a00d40198eed0002009c04e8161090a34e4015801300f201dc05780d901aa03ec1fc9079024203cc0cd802501ea583411c80ac802700b40198035004e02d404e802b00860bcc00981611dda028469c808308fa36c437f8039093a588488d95a505be41e409080df038e013c577808702a61ea43d587910f12332c7048e1d015236ea021c3990aa201ba013c02d006a00cc77680130002037401c80b1011619fc5778043074a009a021c02d006a00cc7138eed0026021466587851a721e9c0b280430a3259a409080df02a63c347a0408b806600b401a8eed000200e406780cb00260a3c04682f30076009c021911b20f23a4c0454027a62205c402188268043009c010401f804e007a038c02700e102d601381088167) (q (ReplayFast.packedGroup 4 0x2436d800b0d6e4c6c4658849001e004c386800300221b24243801501ca19b401b4015803e00b498d88cd106e00540249685002d005600f802d2636232c42486b726a603f41d28a468023007c005931b119e1d94008802d2d76005a008c0090db6002c00780130022012400f802d0062228400b40118002001c00180e501f200dc21093a70a2e04fc0084013802a002c010801e801f002c00f800f00420052007c007001258640b0805080170114005803f0012003c2678046801f0024007902f0081003e000801f005e0242005c01f0016011488888cd108600240168017000222ec073803c8017002402280472a0e010400f889b118a005c000801f0c82039c1c4803c8013000400d801f005a008c35b931b11962124004806f2da20f44072802503e1002600080230036002c0048001003e00b498d88cb0fd2212446286b70e06027c00788f109125b4402a90ed07a20394025400f8002007c016807500f64db41cc844b2b464b0c0ff806301f20074024400b803e008c98d88c52256006c00580190025002e0008007003e00b498d88cb10921adc47893532da203f41e880e5004e057c1c68d87016e003c0054027800200b400f931b1196212435b96d107a203940258025a526005a011c01f1432011400088c5225601f400f9237012a) (ReplayFast.packedGroup 1 0x1000604ec001800100120014003800d02660454055400980061454003c001014e000e0008007003e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36045 : (runProg 6 (evenMask 217) (s36045,get4 s36045 0) p36045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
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
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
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
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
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
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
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
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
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
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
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
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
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
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6659 := (m.poolC false [39, 45] [60] 0 0 (by decide))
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
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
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
  have Z6765 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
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
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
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
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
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
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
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
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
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
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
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
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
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
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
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
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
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
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h32 h39 h46 h63 h64 h78 h79 h86 h87 h96 h102 h103 h106 h116 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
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
  have good : Claims4 f s36045 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,Z7640,(R u1 Z4 1)⟩,⟨Z865,(R Z5093 u86 86),Z865,Z865⟩,⟨(R Z1817 u103 103),Z6042,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2722 53),(R Z7008 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z174 68),Z3780,(R (R Z7761 u30 30) u116 116),(R u68 Z174 68)⟩,⟨(R Z1101 u30 30),Z5382,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z2080 u102 102) u103 103),(R Z6346 u64 64),(R (R Z2080 u102 102) u103 103),(R (R Z2080 u102 102) u103 103)⟩,⟨(R Z2908 u116 116),Z7155,(R Z2908 u116 116),(R Z2908 u116 116)⟩⟩,⟨⟨Z456,Z4284,Z456,Z456⟩,⟨Z1329,Z5557,Z1329,Z1329⟩,⟨Z2255,(R (R Z6562 u30 30) u116 116),Z2255,Z2255⟩,⟨(R u124 (R Z3104 u116 116) 124),Z7293,(R u124 (R Z3104 u116 116) 124),(R u124 (R Z3104 u116 116) 124)⟩⟩,⟨⟨(R u78 Z686 78),Z4590,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1479,(R (R Z5785 u63 63) u106 106),Z1479,Z1479⟩,⟨Z2484,(R Z6808 u30 30),Z2484,Z2484⟩,⟨Z3380,(R Z7477 u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3639,(R Z7663 u46 46),(R u65 Z29 65)⟩,⟨Z917,(R (R Z5133 u86 86) u102 102),Z917,Z917⟩,⟨(R u68 Z1859 68),Z6118,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),(R (R Z7032 u46 46) u116 116),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z249 u14 14),Z3809,Z7797,(R Z249 u14 14)⟩,⟨(R u87 Z1180 87),(R Z5430 u63 63),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2150,Z6406,Z2150,Z2150⟩,⟨(R u121 Z2935 121),Z7188,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z543,Z4346,Z543,Z543⟩,⟨Z1362,Z5579,Z1362,Z1362⟩,⟨(R Z2320 u46 46),Z6634,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3200,Z7338,Z3200,Z3200⟩⟩,⟨⟨(R u78 Z702 78),Z4634,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u87 Z1594 87),(R Z5816 u63 63),(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2501,(R Z6859 u46 46),Z2501,Z2501⟩,⟨Z3428,Z7506,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3683,Z7699,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z978 4),(R Z5168 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1937,(R Z6193 u30 30),Z1937,Z1937⟩,⟨(R u53 Z2762 53),Z7056,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z347 4),Z3866,(R Z7822 u64 64),(R u4 Z347 4)⟩,⟨(R u57 Z1248 57),Z5486,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2208,Z6469,Z2208,Z2208⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z7228 u30 30),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4419 u63 63),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1388,(R Z5678 u102 102),Z1388,Z1388⟩,⟨Z2347,(R Z6682 u116 116),Z2347,Z2347⟩,⟨(R u124 Z3291 124),Z7389,(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4670 u63 63),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1680,(R Z5849 u63 63),Z1680,Z1680⟩,⟨Z2575,Z6904,Z2575,Z2575⟩,⟨Z3491,Z7531,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3732,(R (R Z7740 u30 30) u64 64),(R u4 Z157 4)⟩,⟨(R u53 Z1030 53),Z5322,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u39 Z2032 39),(R Z6286 u116 116),(R u39 Z2032 39),(R u39 Z2032 39)⟩,⟨Z2859,(R Z7097 u30 30),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4149 u86 86) u106 106),(R Z7841 u64 64),(R u1 Z389 1)⟩,⟨Z1296,(R Z5525 u102 102),Z1296,Z1296⟩,⟨Z2233,(R Z6526 u116 116),Z2233,Z2233⟩,⟨(R u121 Z3038 121),Z7260,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u79 (R u78 Z629 78) 79),(R Z4558 u106 106),(R u79 (R u78 Z629 78) 79),(R u79 (R u78 Z629 78) 79)⟩,⟨(R u124 Z1429 124),(R (R Z5707 u63 63) u102 102),(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R u79 Z2440 79),Z6742,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3327,(R Z7433 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4705 u63 63),(R (R Z780 u14 14) u15 15),(R (R Z780 u14 14) u15 15)⟩,⟨Z1738,Z5970,Z1738,Z1738⟩,⟨Z2639,(R Z6949 u30 30),Z2639,Z2639⟩,⟨Z3548,Z7573,Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3613,(R Z7645 u30 30),(R u1 Z12 1)⟩,⟨Z882,(R Z5100 u86 86),Z882,Z882⟩,⟨(R u4 Z1827 4),Z6058,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),(R Z7015 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z181 1),Z3786,(R (R Z7766 u30 30) u116 116),(R u1 Z181 1)⟩,⟨(R u87 Z1158 87),(R Z5396 u63 63),(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨(R u57 Z2086 57),(R Z6361 u30 30),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2917 57),(R Z7163 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z472 78),Z4292,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1337,Z5561,Z1337,Z1337⟩,⟨(R Z2268 u60 60),(R (R Z6568 u30 30) u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7302,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z690 78),Z4604,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1498,Z5794,Z1498,Z1498⟩,⟨Z2488,(R Z6828 u64 64),Z2488,Z2488⟩,⟨Z3386,(R (R Z7484 u46 46) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3645,(R Z7674 u46 46),(R u65 Z33 65)⟩,⟨Z941,(R (R Z5148 u86 86) u106 106),Z941,Z941⟩,⟨(R u53 (R u39 Z1874 39) 53),(R Z6130 u30 30),(R u53 (R u39 Z1874 39) 53),(R u53 (R u39 Z1874 39) 53)⟩,⟨(R u117 Z2748 117),(R (R Z7036 u64 64) u116 116),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z281,Z3829,(R Z7804 u46 46),Z281⟩,⟨(R u32 Z1196 32),(R Z5448 u102 102),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R Z2159 u46 46),Z6422,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2939 121),Z7197,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4356,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1369,(R Z5586 u63 63),Z1369,Z1369⟩,⟨Z2325,(R Z6650 u64 64),Z2325,Z2325⟩,⟨Z3207,(R Z7356 u30 30),Z3207,Z3207⟩⟩,⟨⟨(R u79 Z733 79),(R Z4645 u63 63),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u79 Z1598 79),(R Z5827 u63 63),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2505,(R Z6873 u64 64),Z2505,Z2505⟩,⟨Z3445,(R Z7511 u64 64),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3710,Z7720,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z986 4),(R Z5174 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z1949 u46 46),Z6214,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2784 117),(R Z7066 u116 116),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3875,(R (R Z7829 u46 46) u64 64),(R u68 Z361 68)⟩,⟨(R u57 Z1254 57),(R Z5493 u63 63),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2212,(R Z6478 u46 46),Z2212,Z2212⟩,⟨(R u121 Z2979 121),(R Z7237 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4480 u102 102),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1392,(R Z5685 u102 102),Z1392,Z1392⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6698 u46 46) u64 64),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u124 Z3296 124),(R Z7396 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u79 Z749 79),Z4674,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u65 Z1698 65),(R Z5862 u63 63),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,Z6911,Z2582,Z2582⟩,⟨Z3500,(R Z7545 u64 64),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3738,(R (R Z7747 u30 30) u64 64),(R u68 Z162 68)⟩,⟨(R Z1044 u23 23),Z5332,(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u39 Z2040 39),Z6302,(R u39 Z2040 39),(R u39 Z2040 39)⟩,⟨(R Z2881 u64 64),Z7122,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4169 u86 86),(R (R Z7845 u46 46) u64 64),(R u65 Z415 65)⟩,⟨(R Z1311 u30 30),(R Z5530 u102 102),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2237,(R Z6537 u30 30),Z2237,Z2237⟩,⟨(R u124 Z3084 124),Z7275,(R u124 Z3084 124),(R u124 Z3084 124)⟩⟩,⟨⟨(R u78 Z635 78),(R Z4567 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1441 u96 96),(R Z5761 u106 106),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2454,Z6755,Z2454,Z2454⟩,⟨Z3341,(R Z7445 u30 30),Z3341,Z3341⟩⟩,⟨⟨Z811,Z4716,Z811,Z811⟩,⟨(R (R Z1763 u102 102) u106 106),Z5986,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R Z2661 u116 116),(R Z6970 u64 64),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3566,(R Z7586 u116 116),Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3617,(R Z7649 u30 30),(R u1 Z18 1)⟩,⟨Z890,(R Z5106 u86 86),Z890,Z890⟩,⟨(R u4 Z1834 4),Z6074,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),Z7024,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3795,(R Z7781 u64 64),(R u65 Z207 65)⟩,⟨(R u87 Z1164 87),Z5404,(R u87 Z1164 87),(R u87 Z1164 87)⟩,⟨(R u121 Z2121 121),Z6374,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2926 57),(R (R Z7169 u46 46) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4309 u63 63),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1344,Z5566,Z1344,Z1344⟩,⟨(R u124 Z2278 124),Z6602,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3158,Z7312,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z694 78),(R Z4617 u63 63),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u78 Z1536 78),(R Z5801 u63 63),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2493,(R Z6842 u30 30),Z2493,Z2493⟩,⟨Z3415,Z7489,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3671,(R Z7680 u116 116),(R u4 (R u1 Z38 1) 4)⟩,⟨Z952,(R (R Z5152 u86 86) u106 106),Z952,Z952⟩,⟨(R u53 (R u39 Z1887 39) 53),(R Z6154 u46 46),(R u53 (R u39 Z1887 39) 53),(R u53 (R u39 Z1887 39) 53)⟩,⟨(R u53 Z2754 53),(R Z7043 u30 30),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u87 (R u79 Z321 79) 87),Z3833,Z7809,(R u87 (R u79 Z321 79) 87)⟩,⟨(R Z1205 u23 23),(R Z5467 u106 106),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2190,(R Z6446 u64 64),Z2190,Z2190⟩,⟨(R u121 Z2945 121),Z7207,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4384 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1374,(R (R Z5666 u102 102) u106 106),Z1374,Z1374⟩,⟨Z2332,(R Z6657 u46 46),Z2332,Z2332⟩,⟨Z3244,(R (R Z7361 u30 30) u64 64),Z3244,Z3244⟩⟩,⟨⟨(R u79 Z737 79),Z4651,(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R u32 Z1614 32),Z5833,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6880 u46 46) u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3470,(R Z7522 u30 30),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3719,(R (R Z7729 u46 46) u64 64),(R u4 Z146 4)⟩,⟨(R u68 Z999 68),(R Z5181 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u39 Z1985 39),Z6238,(R u39 Z1985 39),(R u39 Z1985 39)⟩,⟨(R u53 (R u39 Z2809 39) 53),Z7077,(R u53 (R u39 Z2809 39) 53),(R u53 (R u39 Z2809 39) 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3879,(R Z7833 u46 46),(R u68 Z371 68)⟩,⟨(R u121 Z1271 121),(R Z5498 u63 63),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,(R Z6491 u64 64),Z2219,Z2219⟩,⟨(R u57 Z3014 57),(R Z7250 u30 30),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4508 u102 102),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1396,(R Z5691 u102 102),Z1396,Z1396⟩,⟨(R u39 Z2406 39),(R (R Z6712 u64 64) u116 116),(R u39 Z2406 39),(R u39 Z2406 39)⟩,⟨Z3304,Z7403,Z3304,Z3304⟩⟩,⟨⟨(R u79 Z753 79),(R Z4689 u63 63),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1712,(R Z5871 u63 63),Z1712,Z1712⟩,⟨(R Z2608 u116 116),(R Z6930 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3524,(R Z7556 u64 64),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3758,(R (R Z7753 u30 30) u64 64),(R u68 Z166 68)⟩,⟨(R u117 Z1067 117),(R Z5358 u102 102),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2046,Z6314,Z2046,Z2046⟩,⟨Z2894,(R Z7131 u30 30),Z2894,Z2894⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4186 u63 63) u86 86),(R (R Z7850 u46 46) u64 64),(R u65 Z424 65)⟩,⟨Z1316,(R Z5546 u106 106),Z1316,Z1316⟩,⟨Z2241,(R Z6546 u30 30),Z2241,Z2241⟩,⟨(R u124 Z3091 124),(R Z7282 u64 64),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u79 Z640 79),(R Z4574 u106 106),(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1464,(R Z5766 u106 106),Z1464,Z1464⟩,⟨Z2472,Z6781,Z2472,Z2472⟩,⟨Z3355,(R (R Z7452 u30 30) u64 64),Z3355,Z3355⟩⟩,⟨⟨Z833,(R Z4730 u63 63),Z833,Z833⟩,⟨Z1789,Z6002,Z1789,Z1789⟩,⟨Z2669,(R Z6981 u64 64),Z2669,Z2669⟩,⟨Z3574,(R (R Z7595 u30 30) u116 116),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R Z7656 u46 46),(R u65 Z25 65)⟩,⟨(R Z913 u86 86),(R (R (R Z5128 u86 86) u102 102) u106 106),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u68 Z1848 68),(R Z6098 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),Z7028,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z225,Z3803,(R Z7791 u46 46),Z225⟩,⟨(R u87 Z1176 87),(R Z5417 u63 63),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u121 Z2128 121),(R Z6394 u116 116),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2931 121),Z7174,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4324 u102 102),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨Z1349,(R Z5571 u63 63),Z1349,Z1349⟩,⟨Z2295,Z6618,Z2295,Z2295⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z7322 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u78 Z698 78),Z4626,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u32 Z1554 32),Z5809,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2497,(R (R Z6847 u30 30) u64 64),Z2497,Z2497⟩,⟨Z3422,(R Z7500 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3677,(R Z7686 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨Z967,(R Z5159 u86 86),Z967,Z967⟩,⟨(R u117 Z1917 117),Z6178,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2758 53),(R Z7051 u116 116),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z340 4),Z3840,(R Z7816 u64 64),(R u4 Z340 4)⟩,⟨Z1235,(R Z5480 u63 63),Z1235,Z1235⟩,⟨Z2196,(R Z6454 u30 30),Z2196,Z2196⟩,⟨(R u57 Z2953 57),(R Z7217 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4400,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1378,(R Z5672 u102 102),Z1378,Z1378⟩,⟨Z2342,(R Z6666 u116 116),Z2342,Z2342⟩,⟨Z3259,(R Z7375 u116 116),Z3259,Z3259⟩⟩,⟨⟨(R u79 Z741 79),Z4658,(R u79 Z741 79),(R u79 Z741 79)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),(R Z5842 u63 63),(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6898,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3481,(R (R Z7527 u30 30) u46 46),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3726,(R Z7734 u30 30),(R u4 Z153 4)⟩,⟨(R u68 Z1010 68),(R (R Z5189 u63 63) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u39 Z2000 39),Z6262,(R u39 Z2000 39),(R u39 Z2000 39)⟩,⟨(R u117 (R u87 Z2836 87) 117),(R Z7081 u64 64),(R u117 (R u87 Z2836 87) 117),(R u117 (R u87 Z2836 87) 117)⟩⟩,⟨⟨(R u68 Z378 68),(R Z3935 u106 106),(R Z7837 u46 46),(R u68 Z378 68)⟩,⟨(R u121 Z1279 121),(R Z5505 u63 63),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2224,Z6498,Z2224,Z2224⟩,⟨(R u124 (R u121 Z3028 121) 124),(R Z7254 u30 30),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨(R Z624 u14 14),(R (R Z4512 u63 63) u102 102),(R Z624 u14 14),(R Z624 u14 14)⟩,⟨(R Z1418 u60 60),(R Z5698 u102 102),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u79 Z2431 79),(R Z6730 u64 64),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3319,Z7426,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z757 79),Z4693,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1729,Z5954,Z1729,Z1729⟩,⟨Z2613,(R Z6942 u46 46),Z2613,Z2613⟩,⟨Z3531,(R Z7561 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3763,(R (R Z7757 u30 30) u116 116),(R u68 Z170 68)⟩,⟨Z1088,(R Z5375 u106 106),Z1088,Z1088⟩,⟨Z2076,Z6330,Z2076,Z2076⟩,⟨Z2901,(R (R Z7135 u30 30) u116 116),Z2901,Z2901⟩⟩,⟨⟨(R u65 Z431 65),Z4256,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1322,Z5551,Z1322,Z1322⟩,⟨Z2246,(R (R Z6554 u30 30) u46 46),Z2246,Z2246⟩,⟨(R u124 (R Z3100 u116 116) 124),(R Z7287 u46 46),(R u124 (R Z3100 u116 116) 124),(R u124 (R Z3100 u116 116) 124)⟩⟩,⟨⟨(R u78 Z682 78),(R (R Z4585 u63 63) u106 106),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R Z1472 u30 30),(R (R Z5773 u63 63) u106 106),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6791 u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3373,(R Z7460 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5078 u86 86) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1813 u103 103),Z6018,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2679,(R Z6995 u30 30),Z2679,Z2679⟩,⟨Z3585,(R Z7625 u116 116),Z3585,Z3585⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3594,(R Z7641 u116 116),(R u1 Z8 1)⟩,⟨Z875,(R Z5094 u86 86),Z875,Z875⟩,⟨Z1818,Z6046,Z1818,Z1818⟩,⟨(R u53 Z2724 53),Z7009,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z175,Z3782,(R (R Z7762 u30 30) u64 64),Z175⟩,⟨(R Z1102 u30 30),Z5384,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2081 u103 103),Z6350,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2910 u116 116),(R Z7159 u46 46),(R Z2910 u116 116),(R Z2910 u116 116)⟩⟩,⟨⟨(R Z461 u14 14),Z4288,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1330,(R Z5558 u63 63),Z1330,Z1330⟩,⟨Z2264,(R (R Z6565 u30 30) u64 64),Z2264,Z2264⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7297 u30 30),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z687 78),Z4592,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1495,(R (R Z5788 u63 63) u106 106),Z1495,Z1495⟩,⟨Z2485,Z6821,Z2485,Z2485⟩,⟨Z3382,(R Z7478 u64 64),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3641,(R Z7666 u64 64),(R u65 Z30 65)⟩,⟨Z919,(R (R Z5134 u86 86) u102 102),Z919,Z919⟩,⟨(R u68 Z1862 68),Z6122,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2744 117),(R (R Z7033 u46 46) u64 64),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z250 u14 14),Z3823,Z7800,(R Z250 u14 14)⟩,⟨(R u87 Z1181 87),(R Z5445 u102 102),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2151,(R Z6409 u30 30),Z2151,Z2151⟩,⟨(R u121 Z2936 121),Z7190,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z546,Z4349,Z546,Z546⟩,⟨Z1363,(R Z5580 u63 63),Z1363,Z1363⟩,⟨Z2321,(R Z6638 u46 46),Z2321,Z2321⟩,⟨Z3204,(R Z7339 u46 46),Z3204,Z3204⟩⟩,⟨⟨(R u78 Z703 78),Z4636,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u79 Z1595 79),Z5819,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2502,(R Z6861 u116 116),Z2502,Z2502⟩,⟨Z3430,Z7507,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,(R Z7703 u116 116),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z980 4),(R Z5170 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1945 u46 46),(R Z6194 u30 30),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2763 53),(R Z7058 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z351 4),Z3868,(R Z7823 u46 46),(R u4 Z351 4)⟩,⟨(R u57 Z1250 57),(R Z5487 u63 63),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2209,Z6470,Z2209,Z2209⟩,⟨(R u124 (R u121 Z2974 121) 124),Z7230,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u68 Z587 68),(R Z4420 u63 63),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1389,(R (R Z5679 u63 63) u102 102),Z1389,Z1389⟩,⟨(R u78 Z2378 78),(R Z6686 u64 64),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3292,(R Z7390 u116 116),Z3292,Z3292⟩⟩,⟨⟨(R u79 Z746 79),(R Z4671 u63 63),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u65 Z1689 65),(R Z5852 u63 63),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2576,(R Z6907 u30 30),Z2576,Z2576⟩,⟨Z3495,(R Z7535 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3733,(R Z7742 u30 30),(R u4 Z158 4)⟩,⟨(R u53 Z1032 53),Z5323,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u39 Z2033 39),(R Z6290 u64 64),(R u39 Z2033 39),(R u39 Z2033 39)⟩,⟨Z2865,Z7107,Z2865,Z2865⟩⟩,⟨⟨(R u1 Z392 1),(R Z4155 u86 86),(R (R Z7842 u64 64) u116 116),(R u1 Z392 1)⟩,⟨Z1302,(R Z5526 u102 102),Z1302,Z1302⟩,⟨Z2234,(R Z6530 u64 64),Z2234,Z2234⟩,⟨(R u121 Z3039 121),(R Z7270 u116 116),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4559 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u124 Z1430 124),(R Z5754 u106 106),(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R u79 Z2443 79),Z6749,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3331,Z7438,Z3331,Z3331⟩⟩,⟨⟨(R u79 (R u78 Z785 78) 79),(R Z4707 u63 63),(R u79 (R u78 Z785 78) 79),(R u79 (R u78 Z785 78) 79)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5974,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2658,(R Z6958 u64 64),Z2658,Z2658⟩,⟨Z3550,(R Z7576 u116 116),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3614,(R Z7646 u30 30),(R u1 Z13 1)⟩,⟨Z885,(R (R Z5101 u63 63) u86 86),Z885,Z885⟩,⟨(R u4 Z1828 4),(R Z6061 u30 30),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),(R Z7018 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3789,(R (R Z7767 u30 30) u64 64),(R u1 Z186 1)⟩,⟨(R u87 Z1160 87),Z5399,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨(R u57 Z2089 57),(R Z6362 u30 30),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2918 57),(R Z7166 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4293,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1338,Z5562,Z1338,Z1338⟩,⟨(R u124 Z2274 124),Z6570,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7305 u116 116),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z691 78),Z4608,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1499,(R Z5795 u63 63),Z1499,Z1499⟩,⟨Z2490,Z6833,Z2490,Z2490⟩,⟨Z3388,(R (R Z7485 u46 46) u64 64),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3647,(R Z7676 u116 116),(R u65 Z34 65)⟩,⟨(R Z942 u23 23),(R (R Z5149 u86 86) u106 106),(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u53 Z1879 53),Z6138,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),Z7038,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R Z302 u15 15) u23 23),Z3830,Z7805,(R (R Z302 u15 15) u23 23)⟩,⟨(R u32 Z1197 32),(R Z5450 u102 102),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R Z2161 u46 46),Z6426,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 Z2942 121),(R Z7200 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4366 u63 63),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1370,(R (R Z5663 u102 102) u106 106),Z1370,Z1370⟩,⟨Z2326,(R Z6652 u64 64),Z2326,Z2326⟩,⟨Z3208,(R Z7357 u30 30),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z734 79),(R Z4646 u63 63),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R u87 (R u79 Z1599 79) 87),Z5828,(R u87 (R u79 Z1599 79) 87),(R u87 (R u79 Z1599 79) 87)⟩,⟨Z2506,(R Z6874 u46 46),Z2506,Z2506⟩,⟨Z3446,(R Z7518 u46 46),Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3712,(R Z7722 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z987 4),(R Z5176 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1950 u46 46),(R Z6218 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7071,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u68 Z365 68),Z3876,(R Z7830 u116 116),(R u68 Z365 68)⟩,⟨(R u121 Z1265 121),Z5494,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2215,(R Z6486 u116 116),Z2215,Z2215⟩,⟨(R u121 Z2981 121),Z7242,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z599,(R Z4488 u102 102),Z599,Z599⟩,⟨Z1393,(R (R Z5686 u63 63) u102 102),Z1393,Z1393⟩,⟨Z2401,(R (R Z6700 u46 46) u64 64),Z2401,Z2401⟩,⟨Z3298,(R (R Z7397 u64 64) u116 116),Z3298,Z3298⟩⟩,⟨⟨(R u79 Z750 79),Z4676,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u65 Z1700 65),Z5864,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,Z6912,Z2585,Z2585⟩,⟨Z3501,(R Z7548 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3739,(R Z7749 u30 30),(R u68 Z163 68)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R Z5339 u63 63),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨Z2042,Z6306,Z2042,Z2042⟩,⟨(R Z2883 u64 64),(R Z7124 u46 46),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4173 u86 86),(R Z7846 u116 116),(R u65 Z418 65)⟩,⟨(R Z1313 u30 30),(R (R Z5531 u63 63) u102 102),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2238,(R Z6538 u30 30),Z2238,Z2238⟩,⟨(R u124 Z3085 124),(R Z7279 u46 46),(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4568 u106 106),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1447,(R Z5762 u106 106),Z1447,Z1447⟩,⟨Z2459,Z6765,Z2459,Z2459⟩,⟨Z3351,(R Z7448 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R u1 Z814 1),(R Z4718 u63 63),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5989 u30 30),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R Z2663 u116 116),(R Z6972 u30 30),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3568,(R Z7588 u30 30),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3619,(R (R Z7651 u30 30) u64 64),(R u65 Z20 65)⟩,⟨Z894,(R Z5107 u86 86),Z894,Z894⟩,⟨(R u4 Z1836 4),Z6078,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2736 53),(R Z7025 u116 116),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3799,(R Z7783 u46 46),(R u65 Z208 65)⟩,⟨(R u87 Z1165 87),(R Z5407 u63 63),(R u87 Z1165 87),(R u87 Z1165 87)⟩,⟨(R u121 Z2123 121),Z6378,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2927 57),(R Z7171 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z517,(R Z4310 u63 63),Z517,Z517⟩,⟨Z1346,Z5567,Z1346,Z1346⟩,⟨(R u124 Z2285 124),Z6606,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7314,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u78 Z695 78),(R Z4620 u63 63),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1545 78),Z5802,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2494,(R Z6843 u30 30),Z2494,Z2494⟩,⟨Z3417,(R Z7491 u30 30),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3672,(R Z7681 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u87 Z954 87),(R (R (R Z5156 u63 63) u86 86) u106 106),(R u87 Z954 87),(R u87 Z954 87)⟩,⟨(R u53 Z1888 53),(R Z6162 u116 116),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2755 53),Z7044,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨Z334,Z3835,(R Z7810 u116 116),Z334⟩,⟨(R u87 Z1215 87),(R (R Z5472 u63 63) u106 106),(R u87 Z1215 87),(R u87 Z1215 87)⟩,⟨Z2193,(R Z6448 u64 64),Z2193,Z2193⟩,⟨Z2946,Z7209,Z2946,Z2946⟩⟩,⟨⟨(R u4 Z563 4),Z4388,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1375,(R (R Z5668 u102 102) u106 106),Z1375,Z1375⟩,⟨Z2334,(R Z6658 u46 46),Z2334,Z2334⟩,⟨Z3245,Z7362,Z3245,Z3245⟩⟩,⟨⟨(R u79 Z738 79),Z4652,(R u79 Z738 79),(R u79 Z738 79)⟩,⟨(R u32 Z1623 32),(R Z5834 u63 63),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6882 u64 64),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3471,(R Z7523 u30 30),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3721,(R Z7730 u116 116),(R u4 Z147 4)⟩,⟨(R u68 Z1002 68),(R (R Z5182 u63 63) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u39 Z1986 39),Z6246,(R u39 Z1986 39),(R u39 Z1986 39)⟩,⟨(R u53 (R u39 Z2818 39) 53),(R Z7078 u46 46),(R u53 (R u39 Z2818 39) 53),(R u53 (R u39 Z2818 39) 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3881,Z7834,(R u68 Z372 68)⟩,⟨(R u121 Z1274 121),Z5501,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2220,(R Z6492 u64 64),Z2220,Z2220⟩,⟨(R u57 Z3015 57),(R Z7251 u30 30),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R (R Z4509 u63 63) u102 102),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u32 Z1399 32),(R (R Z5692 u63 63) u102 102),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u39 Z2412 39),Z6716,(R u39 Z2412 39),(R u39 Z2412 39)⟩,⟨(R u124 Z3307 124),(R Z7409 u116 116),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4690 u63 63),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1717,(R Z5914 u30 30),Z1717,Z1717⟩,⟨(R Z2609 u116 116),(R Z6931 u64 64),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3527,(R Z7557 u46 46),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3759,(R Z7754 u30 30),(R u68 Z167 68)⟩,⟨(R u117 Z1069 117),(R Z5359 u102 102),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2047,Z6318,Z2047,Z2047⟩,⟨Z2895,(R Z7132 u30 30),Z2895,Z2895⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4187 u63 63) u86 86),(R (R (R Z7851 u46 46) u64 64) u116 116),(R u65 Z427 65)⟩,⟨Z1317,(R Z5547 u106 106),Z1317,Z1317⟩,⟨Z2242,(R Z6549 u30 30),Z2242,Z2242⟩,⟨(R u124 Z3094 124),(R Z7283 u46 46),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u79 Z641 79),(R Z4576 u106 106),(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R Z1469 u30 30),(R (R Z5767 u63 63) u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R (R Z2475 u46 46) u64 64),Z6785,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3357,Z7453,Z3357,Z3357⟩⟩,⟨⟨(R u65 Z840 65),(R Z4731 u63 63),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1794,Z6006,Z1794,Z1794⟩,⟨Z2670,Z6986,Z2670,Z2670⟩,⟨Z3575,(R (R Z7596 u30 30) u64 64),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R Z7659 u64 64),(R u65 Z26 65)⟩,⟨Z914,(R (R Z5129 u86 86) u102 102),Z914,Z914⟩,⟨(R u68 Z1851 68),(R Z6100 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),(R Z7029 u116 116),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z228,Z3805,(R (R Z7792 u46 46) u116 116),Z228⟩,⟨(R u87 Z1177 87),(R Z5419 u102 102),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R Z2131 u106 106),(R Z6398 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2932 121),(R Z7178 u30 30),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4336,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1358,Z5572,Z1358,Z1358⟩,⟨(R Z2316 u46 46),(R Z6622 u116 116),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7333 u30 30),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z699 78),Z4628,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u87 Z1590 87),(R Z5810 u63 63),(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2498,Z6848,Z2498,Z2498⟩,⟨Z3424,Z7501,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3679,(R (R Z7687 u64 64) u116 116),(R u68 (R u65 Z65 65) 68)⟩,⟨Z970,(R Z5163 u86 86),Z970,Z970⟩,⟨(R (R Z1919 u102 102) u103 103),Z6182,(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2759 53),(R Z7052 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z341 4),Z3841,(R Z7819 u46 46),(R u4 Z341 4)⟩,⟨(R u57 Z1239 57),Z5481,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z6458,Z2198,Z2198⟩,⟨(R u57 Z2954 57),Z7220,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u68 Z577 68),Z4408,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1381,(R Z5673 u102 102),Z1381,Z1381⟩,⟨Z2344,(R Z6670 u64 64),Z2344,Z2344⟩,⟨Z3260,Z7385,Z3260,Z3260⟩⟩,⟨⟨(R u79 Z742 79),Z4660,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5845,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6900 u64 64),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3485,(R Z7528 u30 30),Z3485,Z3485⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3727,(R Z7735 u30 30),(R u4 Z154 4)⟩,⟨(R u68 Z1013 68),(R (R Z5192 u63 63) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u39 Z2001 39),Z6270,(R u39 Z2001 39),(R u39 Z2001 39)⟩,⟨(R u117 Z2843 117),Z7083,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z379 68),Z3954,(R (R Z7838 u46 46) u116 116),(R u68 Z379 68)⟩,⟨(R u121 Z1280 121),(R Z5508 u63 63),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2225,Z6502,Z2225,Z2225⟩,⟨(R u124 (R u121 Z3029 121) 124),(R (R Z7256 u30 30) u64 64),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R u79 (R u78 Z626 78) 79),(R Z4554 u106 106),(R u79 (R u78 Z626 78) 79),(R u79 (R u78 Z626 78) 79)⟩,⟨Z1422,(R (R Z5701 u63 63) u102 102),Z1422,Z1422⟩,⟨(R u79 Z2434 79),Z6733,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3321,Z7428,Z3321,Z3321⟩⟩,⟨⟨Z758,Z4696,Z758,Z758⟩,⟨Z1734,Z5958,Z1734,Z1734⟩,⟨Z2622,(R Z6944 u116 116),Z2622,Z2622⟩,⟨Z3533,(R (R Z7562 u46 46) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3775,(R (R Z7758 u30 30) u64 64),(R u68 Z171 68)⟩,⟨(R Z1097 u30 30),(R Z5376 u106 106),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R Z2077 u102 102) u103 103),(R Z6334 u46 46),(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨Z2905,(R (R Z7136 u30 30) u64 64),Z2905,Z2905⟩⟩,⟨⟨Z436,Z4258,Z436,Z436⟩,⟨Z1325,Z5552,Z1325,Z1325⟩,⟨Z2247,(R Z6557 u30 30),Z2247,Z2247⟩,⟨(R u124 Z3101 124),(R (R Z7288 u46 46) u116 116),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4586 u63 63) u106 106),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1474,(R (R Z5778 u63 63) u106 106),Z1474,Z1474⟩,⟨Z2481,(R Z6792 u64 64),Z2481,Z2481⟩,⟨Z3375,Z7462,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5087 u63 63) u86 86),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1814 u103 103),(R Z6022 u116 116),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R Z2690 u60 60),(R (R Z6999 u30 30) u116 116),(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3587,(R (R Z7629 u46 46) u64 64),Z3587,Z3587⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3595,(R Z7642 u64 64),(R u1 Z9 1)⟩,⟨Z877,(R Z5095 u86 86),Z877,Z877⟩,⟨(R u4 Z1822 4),Z6050,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2725 53),Z7010,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z176 1),Z3783,(R (R Z7763 u30 30) u46 46),(R u1 Z176 1)⟩,⟨(R u87 Z1156 87),(R Z5389 u63 63),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨(R Z2082 u102 102),Z6354,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R Z2911 u116 116),Z7160,(R Z2911 u116 116),(R Z2911 u116 116)⟩⟩,⟨⟨(R Z462 u14 14),Z4290,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1331,Z5559,Z1331,Z1331⟩,⟨(R Z2266 u60 60),(R (R Z6566 u30 30) u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7299,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4596,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1496,Z5789,Z1496,Z1496⟩,⟨Z2486,Z6823,Z2486,Z2486⟩,⟨Z3384,(R Z7479 u46 46),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3642,(R Z7669 u46 46),(R u65 Z31 65)⟩,⟨(R Z938 u23 23),(R (R Z5136 u86 86) u102 102),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R Z1865 u116 116),Z6126,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2745 117),(R Z7034 u116 116),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z254 u14 14),Z3826,(R Z7801 u116 116),(R Z254 u14 14)⟩,⟨Z1182,(R Z5446 u102 102),Z1182,Z1182⟩,⟨Z2156,(R Z6410 u30 30),Z2156,Z2156⟩,⟨(R u121 Z2937 121),Z7191,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u4 Z548 4),Z4350,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1364,Z5582,Z1364,Z1364⟩,⟨Z2322,Z6642,Z2322,Z2322⟩,⟨Z3205,(R Z7342 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u78 Z704 78),Z4642,(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u87 (R u79 Z1596 79) 87),Z5821,(R u87 (R u79 Z1596 79) 87),(R u87 (R u79 Z1596 79) 87)⟩,⟨Z2503,(R Z6868 u64 64),Z2503,Z2503⟩,⟨Z3441,(R Z7508 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3692,(R Z7704 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5171 u63 63) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1946 u46 46),Z6202,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u117 Z2780 117),Z7061,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3873,Z7824,(R u4 Z352 4)⟩,⟨(R u57 Z1251 57),Z5488,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2210,Z6474,Z2210,Z2210⟩,⟨(R u124 (R u121 Z2976 121) 124),Z7232,(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u68 Z589 68),(R Z4477 u102 102),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1390,(R Z5680 u102 102),Z1390,Z1390⟩,⟨(R u78 Z2384 78),(R Z6690 u46 46),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3293,(R Z7391 u64 64),Z3293,Z3293⟩⟩,⟨⟨(R u79 Z747 79),(R Z4672 u63 63),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u65 Z1692 65),(R Z5856 u63 63),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2580,Z6909,Z2580,Z2580⟩,⟨Z3496,Z7540,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3735,(R (R Z7744 u30 30) u46 46),(R u68 Z160 68)⟩,⟨(R u53 Z1041 53),(R Z5326 u63 63),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u39 Z2038 39),Z6294,(R u39 Z2038 39),(R u39 Z2038 39)⟩,⟨Z2878,(R Z7114 u46 46),Z2878,Z2878⟩⟩,⟨⟨(R u1 Z396 1),(R Z4156 u86 86),(R Z7843 u46 46),(R u1 Z396 1)⟩,⟨(R Z1309 u30 30),(R Z5527 u102 102),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨Z2235,(R Z6533 u30 30),Z2235,Z2235⟩,⟨(R u121 Z3040 121),Z7272,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4562 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u124 Z1435 124),(R Z5757 u106 106),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R u79 Z2446 79),Z6752,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3337,(R Z7440 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u79 (R u78 Z786 78) 79),(R Z4708 u63 63),(R u79 (R u78 Z786 78) 79),(R u79 (R u78 Z786 78) 79)⟩,⟨(R Z1761 u102 102),Z5978,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2659,(R Z6961 u30 30),Z2659,Z2659⟩,⟨Z3563,(R Z7577 u64 64),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3615,(R Z7647 u30 30),(R u1 Z14 1)⟩,⟨Z887,(R (R Z5103 u86 86) u102 102),Z887,Z887⟩,⟨(R u4 Z1831 4),(R Z6062 u30 30),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),(R Z7021 u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3793,(R (R (R Z7768 u30 30) u64 64) u116 116),(R u65 Z202 65)⟩,⟨(R u87 Z1161 87),(R Z5402 u63 63),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨(R u57 Z2095 57),Z6366,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2920 57),(R Z7167 u46 46),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,Z4294,Z493,Z493⟩,⟨Z1339,Z5564,Z1339,Z1339⟩,⟨Z2275,(R Z6588 u46 46),Z2275,Z2275⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7306 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z692 78),Z4614,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u78 Z1532 78),Z5798,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2491,(R Z6839 u30 30),Z2491,Z2491⟩,⟨Z3412,(R Z7487 u64 64),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3649,(R Z7677 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u87 Z948 87),(R (R Z5150 u86 86) u106 106),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R u53 (R u39 Z1883 39) 53),Z6146,(R u53 (R u39 Z1883 39) 53),(R u53 (R u39 Z1883 39) 53)⟩,⟨(R u117 Z2752 117),Z7039,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u87 Z310 87),Z3831,(R Z7806 u116 116),(R u87 Z310 87)⟩,⟨(R u32 Z1200 32),(R (R Z5453 u63 63) u102 102),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R Z2162 u46 46),Z6430,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R u121 Z2943 121),(R Z7201 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4368 u63 63),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1372,(R (R Z5664 u102 102) u106 106),Z1372,Z1372⟩,⟨Z2328,Z6653,Z2328,Z2328⟩,⟨Z3209,(R (R Z7358 u30 30) u46 46),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z735 79),(R Z4647 u63 63),(R u79 Z735 79),(R u79 Z735 79)⟩,⟨(R u32 Z1611 32),Z5830,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2507,(R Z6877 u64 64),Z2507,Z2507⟩,⟨Z3447,(R Z7520 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3713,(R Z7727 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z5177 u63 63) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u39 Z1982 39),Z6222,(R u39 Z1982 39),(R u39 Z1982 39)⟩,⟨Z2806,(R Z7072 u30 30),Z2806,Z2806⟩⟩,⟨⟨(R u68 Z366 68),Z3877,(R Z7831 u64 64),(R u68 Z366 68)⟩,⟨(R u121 Z1268 121),Z5495,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2216,(R Z6489 u64 64),Z2216,Z2216⟩,⟨Z2999,(R Z7244 u46 46),Z2999,Z2999⟩⟩,⟨⟨Z618,(R Z4491 u102 102),Z618,Z618⟩,⟨Z1394,(R Z5687 u102 102),Z1394,Z1394⟩,⟨Z2402,(R Z6702 u116 116),Z2402,Z2402⟩,⟨(R u124 Z3301 124),Z7398,(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩,⟨⟨(R u79 Z751 79),Z4678,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u65 Z1703 65),(R Z5865 u63 63),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2606,Z6914,Z2606,Z2606⟩,⟨Z3505,(R Z7553 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3741,(R (R Z7750 u30 30) u46 46),(R u68 Z164 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R Z5354 u102 102),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨Z2044,(R Z6309 u30 30),Z2044,Z2044⟩,⟨(R Z2885 u64 64),(R Z7126 u116 116),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4175 u86 86),(R Z7847 u64 64),(R u65 Z421 65)⟩,⟨(R Z1314 u30 30),(R Z5543 u106 106),(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2239,(R Z6541 u30 30),Z2239,Z2239⟩,⟨(R u124 Z3088 124),Z7280,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4569 u106 106),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1458,(R Z5763 u106 106),Z1458,Z1458⟩,⟨Z2461,(R Z6769 u30 30),Z2461,Z2461⟩,⟨Z3352,(R (R Z7449 u30 30) u46 46),Z3352,Z3352⟩⟩,⟨⟨(R u1 Z817 1),(R Z4720 u63 63),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1765,(R Z5990 u30 30),Z1765,Z1765⟩,⟨Z2665,Z6976,Z2665,Z2665⟩,⟨Z3569,(R Z7591 u30 30),Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3620,Z7652,(R u65 Z21 65)⟩,⟨Z899,(R Z5110 u86 86),Z899,Z899⟩,⟨(R u4 Z1837 4),(R Z6086 u46 46),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),(R Z7026 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z212 65),Z3800,(R Z7786 u64 64),(R u65 Z212 65)⟩,⟨(R u87 Z1169 87),(R Z5411 u63 63),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨(R u121 Z2125 121),Z6382,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2929 57),(R (R Z7172 u64 64) u116 116),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4311 u63 63),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1347,Z5568,Z1347,Z1347⟩,⟨(R u124 Z2287 124),Z6610,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),Z7315,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z696 78),Z4622,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5803,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2495,(R (R Z6844 u30 30) u46 46),Z2495,Z2495⟩,⟨Z3418,Z7495,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3674,(R Z7682 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u87 Z956 87),(R Z5157 u86 86),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u53 Z1891 53),(R Z6166 u64 64),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2756 53),Z7048,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3837,(R (R Z7813 u46 46) u116 116),(R u4 Z335 4)⟩,⟨(R u87 Z1218 87),Z5475,(R u87 Z1218 87),(R u87 Z1218 87)⟩,⟨Z2194,Z6450,Z2194,Z2194⟩,⟨(R u57 Z2951 57),Z7210,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4392,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1376,(R (R Z5670 u102 102) u106 106),Z1376,Z1376⟩,⟨Z2336,(R Z6659 u46 46),Z2336,Z2336⟩,⟨Z3247,Z7365,Z3247,Z3247⟩⟩,⟨⟨(R u79 Z739 79),Z4653,(R u79 Z739 79),(R u79 Z739 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5837 u63 63),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6883 u64 64) u116 116),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3472,(R Z7525 u30 30),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3722,(R Z7731 u64 64),(R u4 Z149 4)⟩,⟨(R u68 Z1004 68),(R Z5185 u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u39 Z1995 39),(R Z6253 u30 30),(R u39 Z1995 39),(R u39 Z1995 39)⟩,⟨(R u117 Z2833 117),Z7079,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3910,(R Z7835 u116 116),(R u68 Z373 68)⟩,⟨(R u121 Z1276 121),(R Z5502 u63 63),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2221,(R Z6493 u30 30),Z2221,Z2221⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7252 u30 30),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R (R Z4510 u63 63) u102 102),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨(R u32 Z1400 32),(R Z5694 u102 102),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2428,(R Z6721 u30 30),Z2428,Z2428⟩,⟨(R Z3314 u96 96),(R Z7410 u64 64),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u79 Z755 79),(R Z4691 u63 63),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1720,(R Z5915 u30 30),Z1720,Z1720⟩,⟨(R Z2610 u116 116),Z6934,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3528,Z7558,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3761,(R (R Z7755 u30 30) u46 46),(R u68 Z168 68)⟩,⟨Z1079,(R (R Z5362 u63 63) u102 102),Z1079,Z1079⟩,⟨Z2056,Z6322,Z2056,Z2056⟩,⟨Z2899,(R (R Z7133 u30 30) u46 46),Z2899,Z2899⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4188 u63 63) u86 86),(R (R Z7852 u64 64) u116 116),(R u65 Z428 65)⟩,⟨Z1319,(R Z5549 u106 106),Z1319,Z1319⟩,⟨Z2243,(R Z6550 u30 30),Z2243,Z2243⟩,⟨(R u124 Z3097 124),(R Z7285 u116 116),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u78 Z679 78),(R Z4582 u106 106),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1470 u30 30),(R Z5770 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),Z6787,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3359,Z7455,Z3359,Z3359⟩⟩,⟨⟨(R u65 Z843 65),(R Z4732 u63 63),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1799,Z6010,Z1799,Z1799⟩,⟨Z2672,(R Z6991 u64 64),Z2672,Z2672⟩,⟨Z3581,Z7599,Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3635,Z7661,(R u65 Z27 65)⟩,⟨(R Z915 u86 86),(R (R Z5130 u86 86) u102 102),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u68 Z1853 68),Z6110,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R Z7030 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z238,Z3806,(R (R Z7793 u46 46) u64 64),Z238⟩,⟨(R u87 Z1178 87),(R Z5421 u106 106),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2138,(R Z6400 u64 64),Z2138,Z2138⟩,⟨(R u121 Z2933 121),Z7180,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u79 Z532 79),Z4340,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1359,(R Z5576 u63 63),Z1359,Z1359⟩,⟨(R Z2318 u46 46),(R Z6626 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3197,Z7335,Z3197,Z3197⟩⟩,⟨⟨(R u78 Z700 78),Z4629,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u79 Z1591 79),Z5812,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2499,Z6850,Z2499,Z2499⟩,⟨Z3425,(R Z7502 u30 30),Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z88,Z3680,(R (R Z7695 u30 30) u116 116),Z88⟩,⟨(R u4 Z973 4),(R (R Z5164 u63 63) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1928,Z6186,Z1928,Z1928⟩,⟨(R u53 Z2760 53),Z7053,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z345 4),Z3854,Z7820,(R u4 Z345 4)⟩,⟨(R u57 Z1242 57),Z5482,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2202,Z6462,Z2202,Z2202⟩,⟨(R u57 Z2955 57),Z7221,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u68 Z580 68),Z4416,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1384,(R Z5675 u102 102),Z1384,Z1384⟩,⟨Z2345,(R Z6674 u46 46),Z2345,Z2345⟩,⟨Z3261,(R Z7386 u116 116),Z3261,Z3261⟩⟩,⟨⟨(R u79 Z743 79),Z4666,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1659,(R Z5846 u63 63),Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6901,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3488,(R (R Z7529 u30 30) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3729,(R Z7736 u30 30),(R u4 Z155 4)⟩,⟨(R Z1018 u116 116),(R Z5317 u106 106),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u39 Z2003 39),Z6274,(R u39 Z2003 39),(R u39 Z2003 39)⟩,⟨(R u117 (R u87 Z2845 87) 117),(R Z7085 u30 30),(R u117 (R u87 Z2845 87) 117),(R u117 (R u87 Z2845 87) 117)⟩⟩,⟨⟨Z384,Z3958,(R (R Z7839 u46 46) u64 64),Z384⟩,⟨Z1282,(R Z5523 u102 102),Z1282,Z1282⟩,⟨Z2228,Z6506,Z2228,Z2228⟩,⟨(R u121 Z3036 121),Z7257,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u79 (R u78 Z627 78) 79),(R Z4555 u106 106),(R u79 (R u78 Z627 78) 79),(R u79 (R u78 Z627 78) 79)⟩,⟨Z1423,(R Z5703 u102 102),Z1423,Z1423⟩,⟨(R u79 Z2437 79),Z6734,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3323,(R Z7430 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u32 Z777 32),Z4701,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1735,Z5962,Z1735,Z1735⟩,⟨Z2623,(R Z6945 u64 64),Z2623,Z2623⟩,⟨Z3534,(R (R Z7563 u46 46) u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3776,(R (R Z7759 u30 30) u46 46),(R u68 Z172 68)⟩,⟨(R Z1098 u30 30),(R Z5377 u106 106),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R Z2078 u102 102) u103 103),Z6338,(R (R Z2078 u102 102) u103 103),(R (R Z2078 u102 102) u103 103)⟩,⟨(R Z2906 u116 116),(R Z7141 u46 46),(R Z2906 u116 116),(R Z2906 u116 116)⟩⟩,⟨⟨Z440,(R Z4275 u106 106),Z440,Z440⟩,⟨Z1326,Z5554,Z1326,Z1326⟩,⟨Z2249,(R Z6558 u30 30),Z2249,Z2249⟩,⟨(R u124 (R Z3102 u116 116) 124),(R (R Z7289 u46 46) u64 64),(R u124 (R Z3102 u116 116) 124),(R u124 (R Z3102 u116 116) 124)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4587 u63 63) u106 106),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1476,(R (R Z5782 u63 63) u106 106),Z1476,Z1476⟩,⟨Z2482,(R Z6796 u30 30),Z2482,Z2482⟩,⟨Z3376,(R Z7464 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z859,(R Z5088 u86 86),Z859,Z859⟩,⟨Z1815,(R Z6026 u64 64),Z1815,Z1815⟩,⟨(R Z2691 u60 60),(R (R Z7000 u30 30) u64 64),(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3589,Z7637,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3596,(R Z7644 u30 30),(R u1 Z11 1)⟩,⟨Z879,(R Z5098 u86 86),Z879,Z879⟩,⟨(R u4 Z1825 4),Z6054,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2726 53),Z7013,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u1 Z180 1),Z3784,(R (R (R Z7765 u30 30) u46 46) u64 64),(R u1 Z180 1)⟩,⟨(R u87 Z1157 87),Z5390,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z2083,Z6358,Z2083,Z2083⟩,⟨(R u57 Z2916 57),(R Z7162 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z464,Z4291,Z464,Z464⟩,⟨Z1336,Z5560,Z1336,Z1336⟩,⟨(R Z2267 u60 60),(R (R Z6567 u30 30) u64 64),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7300,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4600,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1497,Z5792,Z1497,Z1497⟩,⟨Z2487,(R Z6825 u46 46),Z2487,Z2487⟩,⟨Z3385,(R Z7482 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3644,(R Z7672 u64 64),(R u65 Z32 65)⟩,⟨(R Z940 u23 23),(R (R (R Z5137 u63 63) u86 86) u102 102),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨Z1871,(R Z6129 u30 30),Z1871,Z1871⟩,⟨(R u117 Z2747 117),(R Z7035 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z277 u86 86) u102 102),Z3827,Z7803,(R (R Z277 u86 86) u102 102)⟩,⟨(R u32 Z1193 32),(R Z5447 u102 102),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R Z2157 u46 46),Z6418,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2938 121),Z7194,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4352,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1368,(R Z5583 u63 63),Z1368,Z1368⟩,⟨Z2323,(R Z6646 u116 116),Z2323,Z2323⟩,⟨Z3206,(R Z7354 u30 30),Z3206,Z3206⟩⟩,⟨⟨(R u79 Z732 79),Z4644,(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u87 Z1597 87),(R Z5822 u63 63),(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨Z2504,(R Z6870 u46 46),Z2504,Z2504⟩,⟨Z3443,(R Z7510 u116 116),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3707,(R Z7719 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z984 4),(R Z5172 u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1948 u46 46),Z6206,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u117 Z2781 117),Z7063,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3874,(R Z7827 u46 46),(R u4 Z353 4)⟩,⟨(R u57 Z1253 57),Z5492,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2211,(R Z6477 u46 46),Z2211,Z2211⟩,⟨(R u121 Z2977 121),(R Z7234 u46 46),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u68 Z590 68),(R Z4479 u102 102),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1391,(R Z5683 u102 102),Z1391,Z1391⟩,⟨(R u78 Z2390 78),(R (R Z6694 u46 46) u116 116),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨(R u124 Z3295 124),(R (R Z7394 u46 46) u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩,⟨⟨(R u79 Z748 79),Z4673,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u65 Z1694 65),(R Z5859 u63 63),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,Z6910,Z2581,Z2581⟩,⟨Z3498,(R Z7544 u116 116),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3737,(R Z7745 u30 30),(R u68 Z161 68)⟩,⟨(R u53 Z1043 53),(R Z5330 u106 106),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u39 Z2039 39),Z6298,(R u39 Z2039 39),(R u39 Z2039 39)⟩,⟨(R Z2880 u64 64),(R Z7117 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4161 u86 86),(R (R Z7844 u46 46) u116 116),(R u1 Z398 1)⟩,⟨(R Z1310 u30 30),(R Z5528 u102 102),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2236,(R Z6534 u30 30),Z2236,Z2236⟩,⟨(R u121 Z3041 121),(R Z7274 u46 46),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u78 Z634 78),(R Z4564 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u124 Z1436 124),(R (R Z5760 u63 63) u106 106),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2448 u103 103),(R Z6754 u30 30),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3339,(R Z7443 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u79 (R u78 Z788 78) 79),Z4714,(R u79 (R u78 Z788 78) 79),(R u79 (R u78 Z788 78) 79)⟩,⟨(R Z1762 u106 106),Z5982,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2660 u116 116),Z6968,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3564,Z7582,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3616,(R (R Z7648 u30 30) u46 46),(R u1 Z16 1)⟩,⟨Z888,(R (R Z5105 u86 86) u106 106),Z888,Z888⟩,⟨(R u4 Z1833 4),Z6070,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),(R Z7023 u46 46),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3794,Z7770,(R u65 Z206 65)⟩,⟨(R u87 Z1163 87),Z5403,(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨(R u57 Z2100 57),Z6370,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2921 57),(R (R Z7168 u46 46) u116 116),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R Z514 u15 15),Z4296,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1341,(R Z5565 u63 63),Z1341,Z1341⟩,⟨(R u124 Z2276 124),(R Z6594 u116 116),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7308,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u78 Z693 78),Z4616,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1533,Z5800,Z1533,Z1533⟩,⟨Z2492,(R Z6840 u30 30),Z2492,Z2492⟩,⟨Z3413,(R (R Z7488 u64 64) u116 116),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3651,(R Z7678 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u87 Z950 87),(R (R Z5151 u86 86) u106 106),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u53 (R u39 Z1885 39) 53),Z6150,(R u53 (R u39 Z1885 39) 53),(R u53 (R u39 Z1885 39) 53)⟩,⟨Z2753,Z7042,Z2753,Z2753⟩⟩,⟨⟨(R u87 (R u79 Z315 79) 87),Z3832,(R Z7807 u64 64),(R u87 (R u79 Z315 79) 87)⟩,⟨(R u32 Z1202 32),(R Z5465 u106 106),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2189,(R Z6442 u116 116),Z2189,Z2189⟩,⟨(R u121 Z2944 121),Z7206,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4376 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1373,(R (R Z5665 u102 102) u106 106),Z1373,Z1373⟩,⟨Z2330,Z6654,Z2330,Z2330⟩,⟨Z3243,(R (R Z7360 u30 30) u116 116),Z3243,Z3243⟩⟩,⟨⟨(R u79 Z736 79),(R Z4648 u63 63),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R u32 Z1612 32),(R Z5831 u63 63),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6879 u46 46) u116 116),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3469,(R Z7521 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3715,(R (R Z7728 u46 46) u116 116),(R u4 Z145 4)⟩,⟨(R u4 Z990 4),(R Z5179 u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u39 Z1984 39),(R Z6226 u116 116),(R u39 Z1984 39),(R u39 Z1984 39)⟩,⟨(R u53 Z2807 53),Z7076,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3878,(R (R Z7832 u64 64) u116 116),(R u68 Z367 68)⟩,⟨(R u121 Z1270 121),Z5497,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,(R Z6490 u64 64),Z2217,Z2217⟩,⟨(R u57 Z3013 57),(R Z7249 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z619,(R Z4493 u102 102),Z619,Z619⟩,⟨(R u32 Z1395 32),(R Z5689 u102 102),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u39 Z2403 39),(R (R Z6710 u64 64) u116 116),(R u39 Z2403 39),(R u39 Z2403 39)⟩,⟨(R u124 Z3302 124),Z7399,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u79 Z752 79),Z4680,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1706,(R Z5868 u63 63),Z1706,Z1706⟩,⟨(R Z2607 u116 116),(R Z6916 u64 64),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3506,(R Z7555 u116 116),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3756,(R Z7751 u30 30),(R u68 Z165 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R Z5356 u102 102),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨Z2045,(R Z6310 u30 30),Z2045,Z2045⟩,⟨Z2893,(R Z7128 u30 30),Z2893,Z2893⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4185 u63 63) u86 86),(R (R Z7849 u46 46) u116 116),(R u65 Z422 65)⟩,⟨Z1315,(R Z5544 u106 106),Z1315,Z1315⟩,⟨Z2240,(R Z6545 u30 30),Z2240,Z2240⟩,⟨(R u124 Z3090 124),(R Z7281 u116 116),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4572 u106 106),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1461,(R Z5764 u106 106),Z1461,Z1461⟩,⟨Z2463,Z6773,Z2463,Z2463⟩,⟨Z3353,(R (R Z7451 u30 30) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u1 Z828 1),(R Z4729 u63 63),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u39 Z1782 39),Z5998,(R u39 Z1782 39),(R u39 Z1782 39)⟩,⟨Z2667,(R Z6978 u46 46),Z2667,Z2667⟩,⟨Z3570,(R Z7592 u30 30),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3629,Z7654,(R u65 Z24 65)⟩,⟨(R Z911 u86 86),(R (R Z5114 u63 63) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1838 4),(R Z6094 u116 116),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),(R Z7027 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z214 65),Z3801,(R Z7790 u64 64),(R u65 Z214 65)⟩,⟨(R u87 Z1172 87),(R Z5414 u63 63),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨(R u121 Z2126 121),(R Z6386 u46 46),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2930 121),Z7173,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u79 Z525 79),(R Z4312 u63 63),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨Z1348,Z5570,Z1348,Z1348⟩,⟨(R Z2290 u106 106),(R Z6614 u46 46),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z7316 u46 46),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z697 78),Z4624,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1553,(R Z5806 u63 63),Z1553,Z1553⟩,⟨Z2496,(R Z6845 u30 30),Z2496,Z2496⟩,⟨Z3420,(R Z7499 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3675,(R (R Z7684 u46 46) u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u87 Z961 87),(R Z5158 u86 86),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u117 Z1914 117),Z6174,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2757 53),(R Z7049 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z339 4),Z3839,(R (R Z7814 u46 46) u64 64),(R u4 Z339 4)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5479,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2195,(R Z6453 u30 30),Z2195,Z2195⟩,⟨(R u57 Z2952 57),(R Z7211 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4396,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1377,(R (R (R Z5671 u63 63) u102 102) u106 106),Z1377,Z1377⟩,⟨Z2339,Z6662,Z2339,Z2339⟩,⟨Z3258,Z7371,Z3258,Z3258⟩⟩,⟨⟨(R u79 Z740 79),Z4656,(R u79 Z740 79),(R u79 Z740 79)⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5839,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6884,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3477,(R Z7526 u30 30),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3725,(R Z7733 u30 30),(R u4 Z152 4)⟩,⟨(R u68 Z1008 68),(R (R Z5186 u63 63) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u39 Z1998 39),(R Z6254 u30 30),(R u39 Z1998 39),(R u39 Z1998 39)⟩,⟨(R u117 Z2834 117),(R Z7080 u116 116),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z377 68),Z3914,(R Z7836 u64 64),(R u68 Z377 68)⟩,⟨(R u121 Z1277 121),Z5504,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,(R Z6494 u30 30),Z2222,Z2222⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7253 u30 30) u46 46),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R (R Z4511 u63 63) u102 102),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨(R u32 Z1406 32),(R (R Z5697 u63 63) u102 102),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2430,Z6725,Z2430,Z2430⟩,⟨Z3317,(R Z7421 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z756 79),(R Z4692 u63 63),(R u79 Z756 79),(R u79 Z756 79)⟩,⟨Z1723,Z5935,Z1723,Z1723⟩,⟨Z2611,Z6940,Z2611,Z2611⟩,⟨Z3530,(R Z7559 u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3762,(R Z7756 u30 30),(R u68 Z169 68)⟩,⟨Z1082,(R Z5374 u106 106),Z1082,Z1082⟩,⟨Z2073,Z6326,Z2073,Z2073⟩,⟨Z2900,(R Z7134 u30 30),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z430 65),Z4254,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1320,(R (R Z5550 u63 63) u106 106),Z1320,Z1320⟩,⟨Z2244,(R (R Z6553 u30 30) u46 46),Z2244,Z2244⟩,⟨(R u124 (R Z3099 u116 116) 124),(R Z7286 u64 64),(R u124 (R Z3099 u116 116) 124),(R u124 (R Z3099 u116 116) 124)⟩⟩,⟨⟨(R u78 Z681 78),(R Z4584 u106 106),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1471 u30 30),(R Z5772 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6789 u46 46),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3372,(R Z7457 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5076 u86 86) u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1805,(R Z6014 u46 46),Z1805,Z1805⟩,⟨Z2678,(R Z6992 u30 30),Z2678,Z2678⟩,⟨Z3583,Z7620,Z3583,Z3583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3637,Z7662,(R u65 Z28 65)⟩,⟨(R Z916 u86 86),(R (R Z5131 u86 86) u102 102),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1857 68),Z6114,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),(R Z7031 u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z244,Z3808,(R Z7795 u64 64),Z244⟩,⟨(R u87 Z1179 87),Z5425,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2145,Z6402,Z2145,Z2145⟩,⟨(R u121 Z2934 121),(R Z7186 u116 116),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u79 Z538 79),Z4344,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1361,Z5577,Z1361,Z1361⟩,⟨(R Z2319 u46 46),(R Z6628 u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3199,Z7337,Z3199,Z3199⟩⟩,⟨⟨(R u78 Z701 78),Z4632,(R u78 Z701 78),(R u78 Z701 78)⟩,⟨(R u87 (R u79 Z1593 79) 87),(R Z5813 u63 63),(R u87 (R u79 Z1593 79) 87),(R u87 (R u79 Z1593 79) 87)⟩,⟨Z2500,Z6857,Z2500,Z2500⟩,⟨Z3427,Z7504,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3682,(R (R Z7696 u30 30) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z976 4),(R Z5165 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1931,Z6190,Z1931,Z1931⟩,⟨(R u53 Z2761 53),Z7054,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z346 4),Z3861,(R Z7821 u116 116),(R u4 Z346 4)⟩,⟨(R u57 Z1245 57),Z5484,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2207,Z6466,Z2207,Z2207⟩,⟨(R u57 Z2956 57),(R Z7226 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4418 u63 63),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1387,(R Z5676 u102 102),Z1387,Z1387⟩,⟨Z2346,Z6678,Z2346,Z2346⟩,⟨Z3263,(R Z7387 u64 64),Z3263,Z3263⟩⟩,⟨⟨(R u79 Z744 79),Z4668,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u1 Z1663 1),Z5848,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,Z6902,Z2560,Z2560⟩,⟨Z3489,(R (R Z7530 u30 30) u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3730,(R (R Z7739 u30 30) u116 116),(R u4 Z156 4)⟩,⟨Z1023,Z5321,Z1023,Z1023⟩,⟨Z2030,(R Z6278 u46 46),Z2030,Z2030⟩,⟨(R u117 (R u87 Z2847 87) 117),Z7087,(R u117 (R u87 Z2847 87) 117),(R u117 (R u87 Z2847 87) 117)⟩⟩,⟨⟨Z387,(R Z4126 u86 86),(R Z7840 u116 116),Z387⟩,⟨Z1288,(R Z5524 u102 102),Z1288,Z1288⟩,⟨Z2230,(R Z6518 u46 46),Z2230,Z2230⟩,⟨(R u121 Z3037 121),Z7259,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u79 (R u78 Z628 78) 79),(R Z4556 u106 106),(R u79 (R u78 Z628 78) 79),(R u79 (R u78 Z628 78) 79)⟩,⟨(R u124 Z1424 124),(R (R Z5704 u63 63) u102 102),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨Z2439,(R Z6738 u30 30),Z2439,Z2439⟩,⟨Z3325,(R Z7432 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u32 Z778 32),Z4704,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1736,Z5966,Z1736,Z1736⟩,⟨Z2634,Z6947,Z2634,Z2634⟩,⟨Z3546,Z7567,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3778,(R Z7760 u30 30),(R u68 Z173 68)⟩,⟨(R Z1100 u30 30),(R (R Z5381 u63 63) u106 106),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R (R Z2079 u102 102) u103 103),(R Z6342 u116 116),(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R Z2907 u116 116),(R Z7148 u46 46),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨Z450,Z4280,Z450,Z450⟩,⟨Z1328,Z5555,Z1328,Z1328⟩,⟨Z2253,(R (R Z6561 u30 30) u116 116),Z2253,Z2253⟩,⟨(R u124 (R Z3103 u116 116) 124),(R (R Z7292 u64 64) u116 116),(R u124 (R Z3103 u116 116) 124),(R u124 (R Z3103 u116 116) 124)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4588 u63 63) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1478,(R Z5784 u106 106),Z1478,Z1478⟩,⟨Z2483,Z6798,Z2483,Z2483⟩,⟨Z3378,(R Z7475 u46 46),Z3378,Z3378⟩⟩,⟨⟨Z864,(R (R Z5092 u86 86) u106 106),Z864,Z864⟩,⟨(R Z1816 u103 103),Z6034,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R Z2692 u60 60),Z7003,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3591,(R Z7639 u46 46),Z3591,Z3591⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36045 ok36045)
