import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1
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
private def s28358 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 12483354682) (lf 155653) (lf 155653)) (node (lf 88859811120682653817520134) (lf 1035945568885194796) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 100949364581849158054887438) (lf 114355853721662) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1657385142991847472) (lf 7674674287159932289060) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 1138699) (lf 112155286732805) (lf 1138699) (lf 1138699)) (node (lf 131403519221927) (lf 1008908577555300406) (lf 131403519221927) (lf 131403519221927)) (node (lf 120960776175764) (lf 103363488743436) (lf 120960776175764) (lf 120960776175764)) (node (lf 210015244697662) (lf 990906279579484216) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 1812111379) (lf 139648580960286) (lf 1812111379) (lf 1812111379)) (node (lf 33539064504365) (lf 9372081023002843512934) (lf 33539064504365) (lf 33539064504365)) (node (lf 1843297) (lf 118756785979406) (lf 1843297) (lf 1843297)) (lf 3391797)) (node (node (lf 1302559) (lf 123159664394326) (lf 1302559) (lf 1302559)) (node (lf 8486466157489772093574) (lf 1022431474957811738) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638241449) (lf 7674737329858134196246) (lf 15638241449) (lf 15638241449)) (lf 3408225))) (node (node (node (lf 1204363) (lf 16912449541) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 1008901980485500974) (lf 7046766629) (lf 7046766629)) (node (lf 131406606491791) (lf 1044959922079203408) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056419) (lf 6936768496512700645414) (lf 2056419) (lf 2056419))) (node (node (lf 1155085) (lf 117653515976709) (lf 1155085) (lf 1155085)) (node (lf 1466419) (lf 1026943867054456886) (lf 1466419) (lf 1466419)) (node (lf 135804116066455) (lf 81373390077966) (lf 135804116066455) (lf 135804116066455)) (node (lf 3227913) (lf 14899707964) (lf 3227913) (lf 3227913))) (node (node (lf 83572884127876) (lf 112161863598126) (lf 83572884127876) (lf 83572884127876)) (node (lf 11732412989545260630046) (lf 1044959917515800588) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1013431976714764496) (lf 87970862596116) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3440955)) (node (node (lf 122606352326799) (lf 837756396002181150) (lf 122606352326799) (lf 122606352326799)) (node (lf 15638012103) (lf 124809335013408) (lf 15638012103) (lf 15638012103)) (node (lf 1958115) (lf 91269800181786) (lf 1958115) (lf 1958115)) (lf 3391851))) (node (node (node (lf 188423) (lf 1035914784640122910) (lf 188423) (lf 188423)) (node (lf 3959791659) (lf 8412724199592309817390) (lf 3959791659) (lf 3959791659)) (node (lf 114912858316945) (lf 6051171644292049518604) (lf 114912858316945) (lf 114912858316945)) (node (lf 2089207) (lf 990906278371524646) (lf 2089207) (lf 2089207))) (node (node (lf 113811198713999) (lf 1135019265209892940) (lf 113811198713999) (lf 113811198713999)) (node (lf 34638441930791) (lf 9371909862027747311674) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564384969) (lf 6936714440123032567822) (lf 14564384969) (lf 14564384969)) (node (lf 3195157) (lf 118760409858116) (lf 3195157) (lf 3195157))) (node (node (lf 1677910037) (lf 16912449588) (lf 1677910037) (lf 1677910037)) (node (lf 13624729795) (lf 1022405086275698708) (lf 13624729795) (lf 13624729795)) (node (lf 107598382910851810972958756) (lf 9932619796) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (lf 3227975)) (node (node (lf 10805829785) (lf 837765192095219756) (lf 10805829785) (lf 10805829785)) (node (lf 927853687049044106) (lf 1022413883576811558) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315693613) (lf 127553684439066) (lf 7315693613) (lf 7315693613)) (lf 3449251))) (node (node (node (lf 79791760605869320014184452) (lf 139647037456428) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 90673421184014633310388236) (lf 963882476215304244) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1761491) (lf 84671790792716) (lf 1761491) (lf 1761491)) (node (lf 2089211) (lf 7674728336952530599984) (lf 2089211) (lf 2089211))) (node (node (lf 3288604689) (lf 1135032458745249797) (lf 3288604689) (lf 3288604689)) (node (lf 34638710399019) (lf 9371954909019137376334) (lf 34638710399019) (lf 34638710399019)) (node (lf 138553499295948) (lf 96766553096206) (lf 138553499295948) (lf 138553499295948)) (lf 3244321)) (node (node (lf 14563877013) (lf 126456320278586) (lf 14563877013) (lf 14563877013)) (node (lf 8412634141899923931268) (lf 1022407285433204758) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407277777063) (lf 7674593214670058078230) (lf 131407277777063) (lf 131407277777063)) (lf 3424599)) (node (node (lf 1351717) (lf 117653515976748) (lf 1351717) (lf 1351717)) (node (lf 114912724033677) (lf 124809469362224) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523735119) (lf 7969885240535582031904) (lf 8523735119) (lf 8523735119)) (lf 3539327)))) (node (node (node (node (lf 286731) (lf 13825064965) (lf 286731) (lf 286731)) (node (lf 783718705347707014) (lf 1144037459110920236) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 122609573945547) (lf 14898978878) (lf 122609573945547) (lf 122609573945547)) (node (lf 958547) (lf 103365099356196) (lf 958547) (lf 958547))) (node (node (lf 5033271307) (lf 117656670355508) (lf 5033271307) (lf 5033271307)) (node (lf 8781442908838841073806) (lf 927853678659469366) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 12618104419557713788950) (lf 107761535320076) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 140204511772910) (lf 14765457464) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 12013707411) (lf 12482723884) (lf 12013707411) (lf 12013707411)) (node (lf 16980091067) (lf 1022401787203895308) (lf 16980091067) (lf 16980091067)) (node (lf 193520556703776) (lf 5903633724897170210836) (lf 193520556703776) (lf 193520556703776)) (lf 3522869)) (node (node (lf 18144022421519) (lf 139652339056726) (lf 18144022421519) (lf 18144022421519)) (node (lf 5436416071) (lf 1044959918455324698) (lf 5436416071) (lf 5436416071)) (node (lf 892971) (lf 114359276273686) (lf 892971) (lf 892971)) (lf 3375461))) (node (node (node (lf 1597587) (lf 17046683653) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 7600896323561772761134) (lf 11342766245) (lf 11342766245)) (node (lf 8781650092566125297806) (lf 124809469689944) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1728691) (lf 96768163708966) (lf 1728691) (lf 1728691))) (node (node (lf 918813498284261508) (lf 138546787041285) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550824099) (lf 1135032458745249846) (lf 12550824099) (lf 12550824099)) (node (lf 9076770979996205891734) (lf 7305586271203111387150) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3178765) (lf 936857579513495614) (lf 3178765) (lf 3178765))) (node (node (lf 84023517438318590189256710) (lf 125356003328046) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12685025441) (lf 1022405085873045518) (lf 12685025441) (lf 12685025441)) (node (lf 1013431976446263456) (lf 7674593213570546450452) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3162431)) (node (node (lf 720663361889681550) (lf 9371729702649489375262) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 14564335817) (lf 16845635616) (lf 14564335817) (lf 14564335817)) (node (lf 1859787) (lf 999900282681229338) (lf 1859787) (lf 1859787)) (lf 3375473))) (node (node (node (lf 1237127) (lf 8925904940) (lf 1237127) (lf 1237127)) (node (lf 12550791339) (lf 102258474139700) (lf 12550791339) (lf 12550791339)) (node (lf 123709085556881) (lf 7674485122781442850828) (lf 123709085556881) (lf 123709085556881)) (node (lf 17114783959) (lf 118758396592166) (lf 17114783959) (lf 17114783959))) (node (node (lf 7600770206283894702214) (lf 1026933973664432206) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 34638307581975) (lf 9371972912422530613306) (lf 34638307581975) (lf 34638307581975)) (node (lf 1777817) (lf 8560027918612425900046) (lf 1777817) (lf 1777817)) (node (lf 3326229) (lf 14899789894) (lf 3326229) (lf 3326229))) (node (node (lf 2214797333) (lf 13825065014) (lf 2214797333) (lf 2214797333)) (node (lf 11953832472922519257092) (lf 1022413882368851988) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 128108474179749) (lf 14899380244) (lf 128108474179749) (lf 128108474179749)) (lf 3375437)) (node (node (lf 15100813465) (lf 1008901980485435436) (lf 15100813465) (lf 15100813465)) (node (lf 44535388872717) (lf 936839988602601510) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484325) (lf 999890387479085088) (lf 16980484325) (lf 16980484325)) (lf 3391869))) (node (node (node (lf 1646727) (lf 95666571755566) (lf 1646727) (lf 1646727)) (node (lf 1433647) (lf 1144026463994478644) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 7231862344203410636812) (lf 14430134419) (lf 14430134419)) (node (lf 1711436585663037500) (lf 114361021104176) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10805715087) (lf 10603560990) (lf 10805715087) (lf 10805715087)) (node (lf 11584834534455803985946) (lf 8412724221582542372950) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 140202833862863) (lf 8560117990604973473806) (lf 140202833862863) (lf 140202833862863)) (lf 3227943)) (node (node (lf 7969822190145161576596) (lf 117661435084876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 98531217785703672605851654) (lf 1022418280549646358) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870068535266394310) (lf 7674638250666331865110) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3211609)) (node (node (lf 55528894341157) (lf 139646432886828) (lf 55528894341157) (lf 55528894341157)) (node (lf 130306960629957) (lf 1022420481854636088) (lf 130306960629957) (lf 130306960629957)) (node (lf 16040911055) (lf 114359947362336) (lf 16040911055) (lf 16040911055)) (lf 360453)))) (node (node (node (node (lf 77978150488493595035746308) (lf 14362402902) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1035923583015338118) (lf 837765192095268910) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912858267791) (lf 1022435875957178438) (lf 114912858267791) (lf 114912858267791)) (node (lf 974899) (lf 107763145932836) (lf 974899) (lf 974899))) (node (node (lf 11476770955) (lf 126452763508788) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 1035940071326974006) (lf 1450033) (lf 1450033)) (node (lf 122610110881943) (lf 14765096972) (lf 122610110881943) (lf 122610110881943)) (node (lf 3195139) (lf 122058407657532) (lf 3195139) (lf 3195139))) (node (node (lf 14161207443) (lf 15033172012) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705591) (lf 1022413881831981068) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025212065) (lf 7674539170375017906196) (lf 123710025212065) (lf 123710025212065)) (lf 3506487)) (node (node (lf 34636696870935) (lf 139653010145376) (lf 34636696870935) (lf 34636696870935)) (node (lf 5973286981) (lf 1022408385615937568) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 127553416003606) (lf 811051) (lf 811051)) (lf 3539301))) (node (node (node (lf 172037) (lf 783713199668314117) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 9371783754641110941742) (lf 11879653541) (lf 11879653541)) (node (lf 53331750412365) (lf 127558584336488) (lf 53331750412365) (lf 53331750412365)) (node (lf 7852564533) (lf 103365233573926) (lf 7852564533) (lf 7852564533))) (node (node (lf 43433863667727) (lf 1135009369000722437) (lf 43433863667727) (lf 43433863667727)) (node (lf 33538930286613) (lf 7600977394952135344186) (lf 33538930286613) (lf 33538930286613)) (node (lf 53332287348761) (lf 6051225688587089690638) (lf 53332287348761) (lf 53332287348761)) (node (lf 3293453) (lf 122059749982270) (lf 3293453) (lf 3293453))) (node (node (lf 118208171548823) (lf 442420) (lf 118208171548823) (lf 118208171548823)) (node (lf 12617908384) (lf 936826794463068174) (lf 12617908384) (lf 12617908384)) (node (lf 1876195) (lf 96766955749396) (lf 1876195) (lf 1876195)) (lf 3178821)) (node (node (lf 999886538786652302) (lf 837756396002263070) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 5302231115) (lf 1022420480512458788) (lf 5302231115) (lf 5302231115)) (node (lf 9224444023323630321834) (lf 10335272986) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3482023))) (node (node (node (lf 204805) (lf 112159112134700) (lf 204805) (lf 204805)) (node (lf 837765199679471754) (lf 123151745204276) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1008921229322190992) (lf 6789068428839538032652) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 16577667257) (lf 7674674293757002055728) (lf 16577667257) (lf 16577667257))) (node (node (lf 1187857) (lf 1144027563506122757) (lf 1187857) (lf 1187857)) (node (lf 1515577) (lf 9371873843126332932172) (lf 1515577) (lf 1515577)) (node (lf 23220338762) (lf 999890386271125518) (lf 23220338762) (lf 23220338762)) (node (lf 3277079) (lf 14899871824) (lf 3277079) (lf 3277079))) (node (node (lf 5972959257) (lf 15435874358) (lf 5972959257) (lf 5972959257)) (node (lf 13490495683) (lf 1022425976996937748) (lf 13490495683) (lf 13490495683)) (node (lf 1044961022799544484) (lf 720658407912374294) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3490125)) (node (node (lf 2617548835) (lf 102258474123308) (lf 2617548835) (lf 2617548835)) (node (lf 12249124497688531386380) (lf 15235072038) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1957999) (lf 828750296527601696) (lf 1957999) (lf 1957999)) (lf 3506557))) (node (node (node (lf 1646725) (lf 927837185984806917) (lf 1646725) (lf 1646725)) (node (lf 26941189316623) (lf 1135030259721961524) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832836805) (lf 6936723446222775697420) (lf 14832836805) (lf 14832836805)) (node (lf 139104127525053) (lf 127555160834096) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 11879456909) (lf 102265185058846) (lf 11879456909) (lf 11879456909)) (node (lf 103916399648923) (lf 9371981935014948159574) (lf 103916399648923) (lf 103916399648923)) (node (lf 122609976598687) (lf 120955809021966) (lf 122609976598687) (lf 122609976598687)) (lf 3391789)) (node (node (lf 10404224882845061103626) (lf 138552156323916) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 127007486189767) (lf 124809334931478) (lf 127007486189767) (lf 127007486189767)) (node (lf 1908841) (lf 990893083158052886) (lf 1908841) (lf 1908841)) (lf 3359067)) (node (node (lf 1026913085091496068) (lf 1008908577555300396) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8117504253868195217548) (lf 1022431476971077688) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040714415) (lf 127554087092256) (lf 16040714415) (lf 16040714415)) (lf 11678031918)))) (node (node (node (node (lf 1597573) (lf 15301640197) (lf 1597573) (lf 1597573)) (node (lf 3825541159) (lf 1144009971319865390) (lf 3825541159) (lf 3825541159)) (node (lf 122609439695047) (lf 1022435876628267088) (lf 122609439695047) (lf 122609439695047)) (node (lf 2056439) (lf 118758262374436) (lf 2056439) (lf 2056439))) (node (node (lf 13624270987) (lf 139646903238708) (lf 13624270987) (lf 13624270987)) (node (lf 11215841098488869093392) (lf 1144027563506122806) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 122609976631447) (lf 7305577264003856629774) (lf 122609976631447) (lf 122609976631447)) (node (lf 3514795) (lf 108864268189756) (lf 3514795) (lf 3514795))) (node (node (lf 1220629) (lf 17046683692) (lf 1220629) (lf 1220629)) (node (lf 34638307647519) (lf 1022425976460066828) (lf 34638307647519) (lf 34638307647519)) (node (lf 123709890961617) (lf 6789122476433113088020) (lf 123709890961617) (lf 123709890961617)) (lf 3277113)) (node (node (lf 88521357615247) (lf 138553901154406) (lf 88521357615247) (lf 88521357615247)) (node (lf 7047159881) (lf 124805307678752) (lf 7047159881) (lf 7047159881)) (node (lf 1941731) (lf 999887088541499418) (lf 1941731) (lf 1941731)) (lf 3457383))) (node (node (node (lf 1220741) (lf 86870478733342) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 9371864819434403758126) (lf 15637815465) (lf 15637815465)) (node (lf 6510223437) (lf 1859806) (lf 6510223437) (lf 6510223437)) (node (lf 8523800631) (lf 11140579366) (lf 8523800631) (lf 8523800631))) (node (node (lf 81605370723245044590043142) (lf 1026932871938015237) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 93089501971846011145191444) (lf 9371864826031473524794) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1549291054346862616) (lf 720654009865863182) (lf 1549291054346862616) (lf 1549291054346862616)) (node (lf 3244303) (lf 1802302) (lf 3244303) (lf 3244303))) (node (node (lf 963853893275631750) (lf 14362001460) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 4765294659) (lf 15234875406) (lf 4765294659) (lf 4765294659)) (node (lf 1876069) (lf 891794094777942036) (lf 1876069) (lf 1876069)) (lf 3293509)) (node (node (lf 1297089471455674392) (lf 8265060166213724373022) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 13758980291) (lf 1022435873675477028) (lf 13758980291) (lf 13758980291)) (node (lf 893005) (lf 114359544709146) (lf 893005) (lf 893005)) (lf 3424627))) (node (node (node (lf 598033) (lf 123151745122309) (lf 598033) (lf 598033)) (node (lf 33538393350157) (lf 918836583665713204) (lf 33538393350157) (lf 33538393350157)) (node (lf 712787) (lf 999881590043754508) (lf 712787) (lf 712787)) (node (lf 16510550200) (lf 103365904662576) (lf 16510550200) (lf 16510550200))) (node (node (lf 5435957263) (lf 1135024762163740677) (lf 5435957263) (lf 5435957263)) (node (lf 1405154423310975000) (lf 9371954907919625748556) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15101305037) (lf 7674638246268285353998) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 1818844) (lf 3195163) (lf 3195163))) (node (node (lf 12416393367) (lf 113262180548666) (lf 12416393367) (lf 12416393367)) (node (lf 13758963909) (lf 1044959918052671508) (lf 13758963909) (lf 13758963909)) (node (lf 108203214782563847118798918) (lf 6936714444521079078934) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3457359)) (node (node (lf 11476983971) (lf 139646432870444) (lf 11476983971) (lf 11476983971)) (node (lf 114912724082829) (lf 936845486160740400) (lf 114912724082829) (lf 114912724082829)) (node (lf 909359) (lf 103364830920736) (lf 909359) (lf 909359)) (lf 3408255))) (node (node (node (lf 1384601) (lf 1026916381478387758) (lf 1384601) (lf 1384601)) (node (lf 91277957943850287122169870) (lf 1144052852273938484) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120960776290500) (lf 7674674273965792755724) (lf 120960776290500) (lf 120960776290500)) (node (lf 1139548160517701820) (lf 12348538936) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 14027202705) (lf 123155906297886) (lf 14027202705) (lf 14027202705)) (node (lf 1126003273486385306) (lf 9371981940512506298464) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 1008928926440472734) (lf 7674728318260832927758) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3522861)) (node (node (lf 86871821664394) (lf 125358150811726) (lf 86871821664394) (lf 86871821664394)) (node (lf 127008023109831) (lf 16845553686) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257893) (lf 122055857520662) (lf 15638257893) (lf 15638257893)) (lf 3490139)) (node (node (lf 1368103) (lf 1144026463994478636) (lf 1368103) (lf 1368103)) (node (lf 8707854109071898083468) (lf 1130522266342981692) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1657385143260479568) (lf 91270471270436) (lf 1657385143260479568) (lf 1657385143260479568)) (lf 1105974))))) (node (node (node (node (node (lf 548869) (lf 13690830853) (lf 548869) (lf 548869)) (node (lf 96218610196643) (lf 1144031961552699436) (lf 96218610196643) (lf 96218610196643)) (node (lf 12322920481182758551566) (lf 124808529051710) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 1657384043480219696) (lf 101166076067876) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1006739467) (lf 113254932578309) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221903) (lf 1026922976333217846) (lf 131403519221903) (lf 131403519221903)) (node (lf 1761367) (lf 936825693676224524) (lf 1761367) (lf 1761367)) (node (lf 210015244632126) (lf 999913478834225208) (lf 210015244632126) (lf 210015244632126))) (node (node (lf 1812127763) (lf 11677319212) (lf 1812127763) (lf 1812127763)) (node (lf 68723570860085) (lf 1022395190134030348) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332287299617) (lf 14765113358) (lf 53332287299617) (lf 53332287299617)) (lf 3424565)) (node (node (lf 18144022454295) (lf 125358687682646) (lf 18144022454295) (lf 18144022454295)) (node (lf 8486466157489704943750) (lf 1130517866014703642) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1049465172316979368) (lf 108861718052886) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3473761))) (node (node (node (lf 1335435) (lf 16912523388) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 1026916379263418414) (lf 3825606697) (lf 3825606697)) (node (lf 8781650092566125297862) (lf 15235416144) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056403) (lf 7674638259462424887334) (lf 2056403) (lf 2056403))) (node (node (lf 9887652990688889487364) (lf 117656670355510) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3691421747) (lf 1035951066443415606) (lf 3691421747) (lf 3691421747)) (node (lf 9076798002144061571270) (lf 5682272792713718054926) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 3260681) (lf 127555966140476) (lf 3260681) (lf 3260681))) (node (node (lf 1237015) (lf 113261375242286) (lf 1237015) (lf 1237015)) (node (lf 11732696719070832476190) (lf 15234859020) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 8302034753247350751392) (lf 738671706910261268) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3473723)) (node (node (lf 122606218076311) (lf 1144001175226777630) (lf 122606218076311) (lf 122606218076311)) (node (lf 14027399365) (lf 124809469231136) (lf 14027399365) (lf 14027399365)) (node (lf 2056431) (lf 96767358402586) (lf 2056431) (lf 2056431)) (lf 3457387))) (node (node (node (lf 319495) (lf 1134993975837704197) (lf 319495) (lf 319495)) (node (lf 3959808043) (lf 9371954891426951331886) (lf 3959808043) (lf 3959808043)) (node (lf 123709085573321) (lf 6493893502061884063756) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023655) (lf 999913477626265638) (lf 2023655) (lf 2023655))) (node (node (lf 113810124955787) (lf 1144026463994478597) (lf 113810124955787) (lf 113810124955787)) (node (lf 34638441930775) (lf 8412724206189379584058) (lf 34638441930775) (lf 34638441930775)) (node (lf 14564384921) (lf 738668408375377934) (lf 14564384921) (lf 14564384921)) (node (lf 3227925) (lf 127556503011396) (lf 3227925) (lf 3227925))) (node (node (lf 2214797335) (lf 17046683700) (lf 2214797335) (lf 2214797335)) (node (lf 14161600707) (lf 1022407285298987028) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076771388835266596) (lf 990906277163565076) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3260743)) (node (node (lf 10805829777) (lf 918829986595848236) (lf 10805829777) (lf 10805829777)) (node (lf 1679437) (lf 1130506871703568422) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 7969732118148251156512) (lf 8389501005) (lf 8389501005)) (lf 3187075))) (node (node (node (lf 1187975) (lf 95666437521454) (lf 1187975) (lf 1187975)) (node (lf 90673421238059478307651596) (lf 1008918473160097844) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1728707) (lf 6493974566855176880140) (lf 1728707) (lf 1728707)) (node (lf 2056379) (lf 107763951239216) (lf 2056379) (lf 2056379))) (node (node (lf 5436088337) (lf 1135032459349426276) (lf 5436088337) (lf 5436088337)) (node (lf 34638710399003) (lf 9371972923417646891086) (lf 34638710399003) (lf 34638710399003)) (node (lf 123710025162959) (lf 828740400922951694) (lf 123710025162959) (lf 123710025162959)) (lf 3277089)) (node (node (lf 12416458905) (lf 138550948364346) (lf 12416458905) (lf 12416458905)) (node (lf 1630279) (lf 1022408384944848918) (lf 1630279) (lf 1630279)) (node (lf 135805324288167) (lf 990883187553255446) (lf 135805324288167) (lf 135805324288167)) (lf 3490135)) (node (node (lf 29140078370853) (lf 123151745204268) (lf 29140078370853) (lf 29140078370853)) (node (lf 130306960662733) (lf 11811971120) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735087) (lf 999907979665391648) (lf 8523735087) (lf 8523735087)) (lf 138547525812229)))) (node (node (node (node (lf 548875) (lf 13825531982) (lf 548875) (lf 548875)) (node (lf 8486285992611741450374) (lf 1144040757645852716) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912858300559) (lf 1859646) (lf 114912858300559) (lf 114912858300559)) (node (lf 958515) (lf 936838887815757860) (lf 958515) (lf 958515))) (node (node (lf 1812062219) (lf 123154228576308) (lf 1812062219) (lf 1812062219)) (node (lf 1071953480082866318) (lf 963882476215304246) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 12618104419557713690646) (lf 108861046964236) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 140204511772894) (lf 14899675192) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 14161191059) (lf 13690830892) (lf 14161191059) (lf 14161191059)) (node (lf 16912982202) (lf 1022405085738827788) (lf 16912982202) (lf 16912982202)) (node (lf 1585320401054597152) (lf 7674521155976508391444) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3408183)) (node (node (lf 34636831121431) (lf 125359358771296) (lf 34636831121431) (lf 34636831121431)) (node (lf 5973286983) (lf 15234973722) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 118757322850326) (lf 909387) (lf 909387)) (lf 3391845))) (node (node (node (lf 1597603) (lf 17046741118) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 7896044228741662457902) (lf 11879653543) (lf 11879653543)) (node (lf 8781650092566125265038) (lf 1044959922616074328) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1126035161941164210) (lf 7674674288259443916838) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 112159649513604) (lf 138547391594550) (lf 112159649513604) (lf 112159649513604)) (node (lf 12550824083) (lf 1144039658134208566) (lf 12550824083) (lf 12550824083)) (node (lf 9076798002144061472918) (lf 7674521152677973508110) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 3195149) (lf 13288128574) (lf 3195149) (lf 3195149))) (node (node (lf 84023517546404981246148614) (lf 126455514972206) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416589985) (lf 1022408384407977998) (lf 12416589985) (lf 12416589985)) (node (lf 1013430876934635680) (lf 91269397528596) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3309887)) (node (node (lf 999887088878043286) (lf 86865042898974) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 15638077641) (lf 1022408385884373028) (lf 15638077641) (lf 15638077641)) (node (lf 1859755) (lf 103364428267546) (lf 1859755) (lf 1859755)) (lf 3408241))) (node (node (node (lf 1368199) (lf 8925921324) (lf 1368199) (lf 1368199)) (node (lf 11745452171) (lf 112155286749236) (lf 11745452171) (lf 11745452171)) (node (lf 1008921229322191048) (lf 5903624713299868942348) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16577781975) (lf 14765309990) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842263877932630150) (lf 1035941172919189582) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 93696104730989123407855654) (lf 8265069198701746569292) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 15101272265) (lf 90169483231246) (lf 15101272265) (lf 15101272265)) (node (lf 3162391) (lf 127556637229126) (lf 3162391) (lf 3162391))) (node (node (lf 3825410069) (lf 14362001462) (lf 3825410069) (lf 3825410069)) (node (lf 97926681079912863791333380) (lf 1022418280415428628) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 130307497435301) (lf 127553281785876) (lf 130307497435301) (lf 130307497435301)) (lf 3391821)) (node (node (lf 15100813457) (lf 1035923578652311596) (lf 15100813457) (lf 15100813457)) (node (lf 59928551661581) (lf 1022431475763118118) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676941) (lf 91270202834976) (lf 15906676941) (lf 15906676941)) (lf 3416479))) (node (node (node (lf 1187973) (lf 837765192095219717) (lf 1187973) (lf 1187973)) (node (lf 26941189349415) (lf 1008919572671742004) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832836819) (lf 7305649320498383061004) (lf 14832836819) (lf 14832836819)) (node (lf 208915598835772) (lf 118759067680816) (lf 208915598835772) (lf 208915598835772))) (node (node (lf 11879456911) (lf 95668115193886) (lf 11879456911) (lf 11879456911)) (node (lf 11584825526706189451290) (lf 9298167937122211463254) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 123710025097375) (lf 101164599672846) (lf 123710025097375) (lf 123710025097375)) (lf 3260711)) (node (node (lf 1269787) (lf 123158993305676) (lf 1269787) (lf 1269787)) (node (lf 98531217821732469624815622) (lf 1022424877619511318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9076870068535266394278) (lf 999895884366217238) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227993)) (node (node (lf 88253503491431971867082756) (lf 918836583665713196) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 121509793800333) (lf 1130506872911527992) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 118757993938976) (lf 16040911023) (lf 16040911023)) (lf 1089580)))) (node (node (node (node (lf 1138821) (lf 15033171973) (lf 1138821) (lf 1138821)) (node (lf 1384489) (lf 918829986595897390) (lf 1384489) (lf 1384489)) (node (lf 131406606508239) (lf 124809469542470) (lf 131406606508239) (lf 131406606508239)) (node (lf 811091) (lf 108862657576996) (lf 811091) (lf 811091))) (node (node (lf 13624254603) (lf 138546787024901) (lf 13624254603) (lf 13624254603)) (node (lf 3288719405) (lf 1144026463994478646) (lf 3288719405) (lf 3288719405)) (node (lf 119311441649815) (lf 14899314700) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260675) (lf 12616974396) (lf 3260675) (lf 3260675))) (node (node (lf 12013756563) (lf 15301640236) (lf 12013756563) (lf 12013756563)) (node (lf 34638576082975) (lf 1022418279878557708) (lf 34638576082975) (lf 34638576082975)) (node (lf 123710025179345) (lf 999883789603913748) (lf 123710025179345) (lf 123710025179345)) (lf 3522871)) (node (node (lf 34636696870927) (lf 126459138850916) (lf 34636696870927) (lf 34636696870927)) (node (lf 7047028805) (lf 1022413883174158368) (lf 7047028805) (lf 7047028805)) (node (lf 614443) (lf 6051252716781923729434) (lf 614443) (lf 614443)) (lf 3359079))) (node (node (node (lf 303109) (lf 86864908500997) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 7600977388355065577518) (lf 12416524453) (lf 12416524453)) (node (lf 5436465229) (lf 1859804) (lf 5436465229) (lf 5436465229)) (node (lf 2023543) (lf 936839987327385638) (lf 2023543) (lf 2023543))) (node (node (lf 81604190059559036492267526) (lf 1144016568389681157) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339638464533) (lf 7896125300132025040954) (lf 31339638464533) (lf 31339638464533)) (node (lf 12691792317210438467608) (lf 693632412101591054) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3326221) (lf 1044949469739221054) (lf 3326221) (lf 3326221))) (node (node (lf 118208171532435) (lf 12482723892) (lf 118208171532435) (lf 118208171532435)) (node (lf 12349472928) (lf 1022431474152505358) (lf 12349472928) (lf 12349472928)) (node (lf 1892579) (lf 828743699457835028) (lf 1892579) (lf 1892579)) (lf 3195205)) (node (node (lf 1318945) (lf 1144001175226859550) (lf 1318945) (lf 1318945)) (node (lf 630859) (lf 124805576114212) (lf 630859) (lf 630859)) (node (lf 1941613) (lf 107762474844186) (lf 1941613) (lf 1941613)) (lf 3506545))) (node (node (node (lf 598021) (lf 112155286667271) (lf 598021) (lf 598021)) (node (lf 26941055131661) (lf 126450682740788) (lf 26941055131661) (lf 26941055131661)) (node (lf 1008921229322158224) (lf 7674512144379207122956) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 15638143161) (lf 999900284157624368) (lf 15638143161) (lf 15638143161))) (node (node (lf 1140973581) (lf 1008923973201428566) (lf 1140973581) (lf 1140973581)) (node (lf 11511025036863824265240) (lf 8265105227498765598796) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 23220338714) (lf 8560036925811680657422) (lf 23220338714) (lf 23220338714)) (node (lf 3293463) (lf 127557308317776) (lf 3293463) (lf 3293463))) (node (node (lf 5973155865) (lf 16912449590) (lf 5973155865) (lf 5973155865)) (node (lf 13758931139) (lf 1022431474555158548) (lf 13758931139) (lf 13758931139)) (node (lf 1062975421309026468) (lf 7969714098252183502870) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3359055)) (node (node (lf 11208532131) (lf 112155286732844) (lf 11208532131) (lf 11208532131)) (node (lf 12249124496039062568972) (lf 1022418282294476848) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 909415) (lf 7969822190140798730272) (lf 909415) (lf 909415)) (lf 3539325))) (node (node (node (lf 1253521) (lf 927837189676056622) (lf 1253521) (lf 1253521)) (node (lf 34637904994319) (lf 1144037459110920244) (lf 34637904994319) (lf 34637904994319)) (node (lf 14832836757) (lf 7674593209172499939340) (lf 14832836757) (lf 14832836757)) (node (lf 139105000063196) (lf 103366441533496) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 14026940557) (lf 112160789856286) (lf 14026940557) (lf 14026940557)) (node (lf 103916399583387) (lf 9372081014206750490710) (lf 103916399583387) (lf 103916399583387)) (node (lf 140202699579551) (lf 122055320649742) (lf 140202699579551) (lf 140202699579551)) (lf 3440941)) (node (node (lf 102815008776339) (lf 139651667968076) (lf 102815008776339) (lf 102815008776339)) (node (lf 118211393151171) (lf 124809469149206) (lf 118211393151171) (lf 118211393151171)) (node (lf 7047274597) (lf 101165136543766) (lf 7047274597) (lf 7047274597)) (lf 3391835)) (node (node (lf 1026913085091496068) (lf 1144016568389681196) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8707800064226900869260) (lf 1044959920468590648) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1144045712428351662) (lf 6936723459416915230756) (lf 1144045712428351662) (lf 1144045712428351662)) (lf 11678048302)))) (node (node (node (node (lf 1138823) (lf 15301910628) (lf 1138823) (lf 1138823)) (node (lf 7046766631) (lf 837765192095285294) (lf 7046766631) (lf 7046766631)) (node (lf 122609439694991) (lf 124809335406672) (lf 122609439694991) (lf 122609439694991)) (node (lf 2023651) (lf 14765293604) (lf 2023651) (lf 2023651))) (node (node (lf 11476885643) (lf 112155286749189) (lf 11476885643) (lf 11476885643)) (node (lf 11879702697) (lf 1008923970718318646) (lf 11879702697) (lf 11879702697)) (node (lf 118211661586583) (lf 7674512145478718750734) (lf 118211661586583) (lf 118211661586583)) (node (lf 3383707) (lf 114361826410556) (lf 3383707) (lf 3383707))) (node (node (lf 1243006692703223812) (lf 11677368366) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 69823216672815) (lf 1022431474018287628) (lf 69823216672815) (lf 69823216672815)) (node (lf 123709890961569) (lf 7305631310497920057364) (lf 123709890961569) (lf 123709890961569)) (lf 3309881)) (node (node (lf 122606352326811) (lf 139653412798566) (lf 122606352326811) (lf 122606352326811)) (node (lf 13490512069) (lf 1022425977802244128) (lf 13490512069) (lf 13490512069)) (node (lf 2056429) (lf 87971265249306) (lf 2056429) (lf 2056429)) (lf 3506535))) (node (node (node (lf 1351813) (lf 927828389891653637) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 8486430111093989425198) (lf 15637881001) (lf 15637881001)) (node (lf 6510223433) (lf 2056414) (lf 6510223433) (lf 6510223433)) (node (lf 7986798679) (lf 7674728331454972461094) (lf 7986798679) (lf 7986798679))) (node (node (lf 96216999387275) (lf 1026932874152804428) (lf 96216999387275) (lf 96216999387275)) (node (lf 93091568025198314593337380) (lf 8265069188806141919290) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15101272279) (lf 7674566188674247294990) (lf 15101272279) (lf 15101272279)) (node (lf 3260687) (lf 1818686) (lf 3260687) (lf 3260687))) (node (node (lf 963857191877664902) (lf 15033172020) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 5570601027) (lf 16845488142) (lf 5570601027) (lf 5570601027)) (node (lf 57731139018789) (lf 936830091722735636) (lf 57731139018789) (lf 57731139018789)) (lf 3342661)) (node (node (lf 1297089471455674384) (lf 8486529181489698734110) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 13758980235) (lf 124809469263908) (lf 13758980235) (lf 13758980235)) (node (lf 892973) (lf 118757591285786) (lf 892973) (lf 892973)) (lf 3473779))) (node (node (node (lf 335897) (lf 125353251864620) (lf 335897) (lf 335897)) (node (lf 33538124849165) (lf 927843783054671924) (lf 33538124849165) (lf 33538124849165)) (node (lf 5839151171) (lf 82472767504396) (lf 5839151171) (lf 5839151171)) (node (lf 135255501242552) (lf 936845484885524528) (lf 135255501242552) (lf 135255501242552))) (node (node (lf 2214731789) (lf 1135024762768031830) (lf 2214731789) (lf 2214731789)) (node (lf 1515689) (lf 9371972922318135263308) (lf 1515689) (lf 1515689)) (node (lf 16980386013) (lf 990888684574605326) (lf 16980386013) (lf 16980386013)) (node (lf 3277083) (lf 15571058792) (lf 3277083) (lf 3277083))) (node (node (lf 14563877015) (lf 117660227125306) (lf 14563877015) (lf 14563877015)) (node (lf 125907840344261) (lf 15234924564) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 7674584207470803320854) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3490127)) (node (node (lf 12013854883) (lf 102258474139692) (lf 12013854883) (lf 12013854883)) (node (lf 121509793849485) (lf 1022431476434206768) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 10737926176) (lf 8523735143) (lf 8523735143)) (lf 3441023))) (node (node (node (lf 1646745) (lf 1135002771930857477) (lf 1646745) (lf 1646745)) (node (lf 97318524510375) (lf 918836583665713206) (lf 97318524510375) (lf 97318524510375)) (node (lf 120960776290452) (lf 101164465455116) (lf 120960776290452) (lf 120960776290452)) (node (lf 2089087) (lf 7674728341350577111096) (lf 2089087) (lf 2089087))) (node (node (lf 7674638256168252850316) (lf 125354929586206) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9224218816401005428890) (lf 9372081019704308629600) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1144037465621446814) (lf 108861181181966) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3457327)) (node (node (lf 102265185853586) (lf 126457662455886) (lf 102265185853586) (lf 102265185853586)) (node (lf 7896134315035445444742) (lf 1022405086678351898) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638257865) (lf 10066837526) (lf 15638257865) (lf 15638257865)) (lf 3539291)) (node (node (lf 56628540203047) (lf 1008919572671741996) (lf 56628540203047) (lf 56628540203047)) (node (lf 1695823) (lf 15235252284) (lf 1695823) (lf 1695823)) (node (lf 1657385143260479536) (lf 7674638258362913259556) (lf 1657385143260479536) (lf 1657385143260479536)) (lf 12482723845))))) (node (node (node (node (node (lf 548871) (lf 13691297868) (lf 548871) (lf 548871)) (node (lf 127005338443943) (lf 1035951066443415596) (lf 127005338443943) (lf 127005338443943)) (node (lf 12322920480632667160590) (lf 124809065988158) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974965) (lf 846766894060372004) (lf 974965) (lf 974965))) (node (node (lf 1812045835) (lf 113258623778868) (lf 1812045835) (lf 1812045835)) (node (lf 792729753094504590) (lf 1135009369000722486) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 48934106488855) (lf 122055186432012) (lf 48934106488855) (lf 48934106488855)) (node (lf 1720444884563640382) (lf 114361557975096) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10134659219) (lf 426028) (lf 10134659219) (lf 10134659219)) (node (lf 68723570860077) (lf 1022398488668962828) (lf 68723570860077) (lf 68723570860077)) (node (lf 193520556769360) (lf 14899331086) (lf 193520556769360) (lf 193520556769360)) (lf 3473717)) (node (node (lf 18144022454287) (lf 126458199326806) (lf 18144022454287) (lf 18144022454287)) (node (lf 1646665) (lf 1022435873004388378) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 990906277297782806) (lf 909421) (lf 909421)) (lf 3490145))) (node (node (node (lf 1597579) (lf 16912449543) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 1144009971319881774) (lf 7046832169) (lf 7046832169)) (node (lf 8191291231262545068174) (lf 16846028880) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859795) (lf 990888686185218086) (lf 1859795) (lf 1859795))) (node (node (lf 9887797105876965343236) (lf 125351036895237) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959857203) (lf 1135030259721961526) (lf 3959857203) (lf 3959857203)) (node (lf 8191327264458147414166) (lf 5903633721598635327502) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 3293449) (lf 936856480001851454) (lf 3293449) (lf 3293449))) (node (node (lf 47832447049751) (lf 117659421818926) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685090993) (lf 1022398488803180558) (lf 12685090993) (lf 12685090993)) (node (lf 1013431976714764448) (lf 90169885884436) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3506491)) (node (node (lf 122606218076303) (lf 783713200071098398) (lf 122606218076303) (lf 122606218076303)) (node (lf 14564270277) (lf 1044959918857977888) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 828746997992718362) (lf 1958091) (lf 1958091)) (lf 3506539))) (node (node (node (lf 581639) (lf 95666437472300) (lf 581639) (lf 581639)) (node (lf 3959775243) (lf 9371972905825460846638) (lf 3959775243) (lf 3959775243)) (node (lf 123709085573265) (lf 6789041407241773760524) (lf 123709085573265) (lf 123709085573265)) (node (lf 2023639) (lf 8560226090190170095654) (lf 2023639) (lf 2023639))) (node (node (lf 113811198828687) (lf 1008919575154917454) (lf 113811198828687) (lf 113811198828687)) (node (lf 31339772698647) (lf 9298167921729048674362) (lf 31339772698647) (lf 31339772698647)) (node (lf 1843417) (lf 7674584203072756809742) (lf 1843417) (lf 1843417)) (node (lf 3277077) (lf 114362497499206) (lf 3277077) (lf 3277077))) (node (node (lf 3825410071) (lf 12482723894) (lf 3825410071) (lf 3825410071)) (node (lf 8338874188302428700867) (lf 1130493676355878932) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132933) (lf 114359142055956) (lf 130307766132933) (lf 130307766132933)) (lf 3293511)) (node (node (lf 123705863954577) (lf 927837185984806956) (lf 123705863954577) (lf 123705863954577)) (node (lf 44535388921869) (lf 124805710331942) (lf 44535388921869) (lf 44535388921869)) (node (lf 8389500973) (lf 999889287967440928) (lf 8389500973) (lf 8389500973)) (lf 3219847))) (node (node (node (lf 1253511) (lf 95661135872005) (lf 1253511) (lf 1253511)) (node (lf 90673421238057828838834188) (lf 1026932871938015284) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1728659) (lf 7674566187574735667212) (lf 1728659) (lf 1728659)) (node (lf 2072701) (lf 108863462883376) (lf 2072701) (lf 2072701))) (node (node (lf 5436219409) (lf 1144039658134208517) (lf 5436219409) (lf 5436219409)) (node (lf 34638576050203) (lf 9371981930616901648462) (lf 34638576050203) (lf 34638576050203)) (node (lf 140202833862871) (lf 7674674275065304383502) (lf 140202833862871) (lf 140202833862871)) (lf 3195173)) (node (node (lf 14563942553) (lf 139650460008506) (lf 14563942553) (lf 14563942553)) (node (lf 56630687948871) (lf 1130494776001740822) (lf 56630687948871) (lf 56630687948871)) (node (lf 128108608413863) (lf 91269531746326) (lf 128108608413863) (lf 128108608413863)) (lf 3539287)) (node (node (lf 55528357437477) (lf 126450682740780) (lf 55528357437477) (lf 55528357437477)) (node (lf 121510062301325) (lf 15235153968) (lf 121510062301325) (lf 121510062301325)) (node (lf 7449731119) (lf 108862389141536) (lf 7449731119) (lf 7449731119)) (lf 139647037456389)))) (node (node (node (node (lf 286739) (lf 14362001413) (lf 286739) (lf 286739)) (node (lf 1035920284480454790) (lf 1144052852273938476) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 122609573945543) (lf 15235317828) (lf 122609573945543) (lf 122609573945543)) (node (lf 974947) (lf 122056797044772) (lf 974947) (lf 974947))) (node (node (lf 9597722763) (lf 125351036878853) (lf 9597722763) (lf 9597722763)) (node (lf 1071953480082833550) (lf 1008918473160097846) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 12618104419007622332438) (lf 114358605185036) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 140204511707358) (lf 882808885621538876) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 10403111059) (lf 13825065004) (lf 10403111059) (lf 10403111059)) (node (lf 34638576148527) (lf 1022407284762116108) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212121) (lf 7969669061156398088212) (lf 123710025212121) (lf 123710025212121)) (lf 3424567)) (node (node (lf 34636831121423) (lf 126458870415456) (lf 34636831121423) (lf 34636831121423)) (node (lf 7047028807) (lf 16845586458) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 14765178902) (lf 909355) (lf 909355)) (lf 3424613))) (node (node (node (lf 7158066364012550996100) (lf 17046683655) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 8264979110216524578862) (lf 12416524455) (lf 12416524455)) (node (lf 8781650092016033906830) (lf 15235481688) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566565) (lf 990893084231794726) (lf 8389566565) (lf 8389566565))) (node (node (lf 112159850864772) (lf 139646432886789) (lf 112159850864772) (lf 112159850864772)) (node (lf 102266595197074) (lf 1135033558256894006) (lf 102266595197074) (lf 102266595197074)) (node (lf 9076798001593970114710) (lf 999881590177972238) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 972891874627551294) (lf 3244301) (lf 3244301))) (node (node (lf 84023517546408279848181766) (lf 138550143057966) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12617973936) (lf 1022413881966198798) (lf 12617973936) (lf 12617973936)) (node (lf 827491) (lf 7674638249566820237332) (lf 827491) (lf 827491)) (lf 3350935)) (node (node (lf 999887088878043278) (lf 837756396002246686) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 15638143177) (lf 1022413883442593828) (lf 15638143177) (lf 15638143177)) (node (lf 2056363) (lf 882790193923866650) (lf 2056363) (lf 2056363)) (lf 3441009))) (node (node (node (lf 1630343) (lf 102263507337260) (lf 1630343) (lf 1630343)) (node (lf 12550758563) (lf 113254932594740) (lf 12550758563) (lf 12550758563)) (node (lf 8265082710607389065360) (lf 6051198665889813790732) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16577798361) (lf 14899527718) (lf 16577798361) (lf 16577798361))) (node (node (lf 7600842271574581174406) (lf 1135020364117164037) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 93696104730989123407855638) (lf 8412643151291691417676) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272217) (lf 7674593210272011567118) (lf 15101272217) (lf 15101272217)) (node (lf 3211543) (lf 118761215164496) (lf 3211543) (lf 3211543))) (node (node (lf 5972893717) (lf 15033172022) (lf 5972893717) (lf 5972893717)) (node (lf 11953940559313576148996) (lf 1022420479438716948) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1062977070778040516) (lf 693636810148102166) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3440973)) (node (node (lf 1008894837821472912) (lf 1144009971319816236) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12249124497688531386436) (lf 1022435873809694758) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484301) (lf 7674638256163890004000) (lf 16980484301) (lf 16980484301)) (lf 3441021))) (node (node (node (lf 1253509) (lf 837765192095219719) (lf 1253509) (lf 1253509)) (node (lf 26941189349391) (lf 1008923970718318644) (lf 26941189349391) (lf 26941189349391)) (node (lf 14564352197) (lf 7674584201973245181964) (lf 14564352197) (lf 14564352197)) (node (lf 208915598770236) (lf 14765391920) (lf 208915598770236) (lf 208915598770236))) (node (node (lf 14026940559) (lf 10603626526) (lf 14026940559) (lf 14026940559)) (node (lf 11584834533905444192282) (lf 9371954913417183887446) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 140202833862815) (lf 8560136005003482988558) (lf 140202833862815) (lf 140202833862815)) (lf 3309863)) (node (node (lf 32437673615371) (lf 125358016593996) (lf 32437673615371) (lf 32437673615371)) (node (lf 98531217821735768226848774) (lf 1022431474689376278) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 9076843046387410583718) (lf 96767089967126) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277145)) (node (node (lf 88255274414891845003001860) (lf 927843783054671916) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 130306960629901) (lf 124806918291512) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718415) (lf 14765260832) (lf 17114718415) (lf 17114718415)) (lf 1105964)))) (node (node (node (node (lf 1204357) (lf 15033171975) (lf 1204357) (lf 1204357)) (node (lf 2751782949) (lf 963865983540690990) (lf 2751782949) (lf 2751782949)) (node (lf 122609573945487) (lf 1044959921408114758) (lf 122609573945487) (lf 122609573945487)) (node (lf 679987) (lf 999913477492047908) (lf 679987) (lf 679987))) (node (node (lf 10403045515) (lf 138547391594548) (lf 10403045515) (lf 10403045515)) (node (lf 3288703017) (lf 1008919572671742006) (lf 3288703017) (lf 3288703017)) (node (lf 135804250415255) (lf 127552744914956) (lf 135804250415255) (lf 135804250415255)) (node (lf 3293443) (lf 107764756545596) (lf 3293443) (lf 3293443))) (node (node (lf 14161240211) (lf 15435874348) (lf 14161240211) (lf 14161240211)) (node (lf 69823216705583) (lf 1130506869958737932) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179297) (lf 84672327663636) (lf 123710025179297) (lf 123710025179297)) (lf 3178809)) (node (node (lf 34636696838159) (lf 138553766936676) (lf 34636696838159) (lf 34636696838159)) (node (lf 5973352521) (lf 1022418281220735008) (lf 5973352521) (lf 5973352521)) (node (lf 13355938164704931299370) (lf 6789122479731647971354) (lf 13355938164704931299370) (lf 13355938164704931299370)) (lf 3408231))) (node (node (node (lf 565253) (lf 86870344499230) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 8265060175009817395246) (lf 15637749925) (lf 15637749925)) (node (lf 53331750412361) (lf 2056412) (lf 53331750412361) (lf 53331750412361)) (node (lf 8523800679) (lf 120957419634726) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370651179753903570950) (lf 927853678659469317) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 33538661720085) (lf 8265060181606887161914) (lf 33538661720085) (lf 33538661720085)) (node (lf 1549287205854838808) (lf 84671925010446) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 3162383) (lf 13959299134) (lf 3162383) (lf 3162383))) (node (node (lf 711652314142883974) (lf 13690830900) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103366442483872) (lf 124809334865934) (lf 103366442483872) (lf 103366442483872)) (node (lf 1859779) (lf 101165002326036) (lf 1859779) (lf 1859779)) (lf 3227973)) (node (node (lf 1297054836638023696) (lf 8412553054010376405022) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 647243) (lf 1022424878559035428) (lf 647243) (lf 647243)) (node (lf 893029) (lf 999907979262738458) (lf 893029) (lf 893029)) (lf 3359091))) (node (node (node (lf 204817) (lf 113258623778860) (lf 204817) (lf 204817)) (node (lf 33538393350181) (lf 138546787041332) (lf 33538393350181) (lf 33538393350181)) (node (lf 1008921229187940496) (lf 6051207673089068548108) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16510681304) (lf 101166881374256) (lf 16510681304) (lf 16510681304))) (node (node (lf 2214731791) (lf 1026938369496236037) (lf 2214731791) (lf 2214731791)) (node (lf 11511025036863824265240) (lf 9371909871923351961676) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 23220273178) (lf 91268994875406) (lf 23220273178) (lf 23220273178)) (node (lf 3326231) (lf 14765719640) (lf 3326231) (lf 3326231))) (node (node (lf 10268893333) (lf 17046683702) (lf 10268893333) (lf 10268893333)) (node (lf 125907840311491) (lf 1022435872601735188) (lf 125907840311491) (lf 125907840311491)) (node (lf 1892455) (lf 999887088273063958) (lf 1892455) (lf 1892455)) (lf 3408207)) (node (node (lf 11476967587) (lf 123151745187884) (lf 11476967587) (lf 11476967587)) (node (lf 12249124497688531337228) (lf 124806381420592) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 1040495) (lf 999900283083882528) (lf 1040495) (lf 1040495)) (lf 3359103))) (node (node (node (lf 1384593) (lf 963865983540641797) (lf 1384593) (lf 1384593)) (node (lf 34637770711055) (lf 1144039658134208564) (lf 34637770711055) (lf 34637770711055)) (node (lf 14564237461) (lf 7674638245168773726220) (lf 14564237461) (lf 14564237461)) (node (lf 139105000063164) (lf 936849882932035640) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 11879587985) (lf 113260301500446) (lf 11879587985) (lf 11879587985)) (node (lf 1126003273486450858) (lf 8486529217773582450784) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 140202699514015) (lf 1044913185855356942) (lf 140202699514015) (lf 140202699514015)) (lf 3457325)) (node (node (lf 102815008776331) (lf 117661569302606) (lf 102815008776331) (lf 102815008776331)) (node (lf 127007486173379) (lf 1044959918186889238) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273498665) (lf 103364159832086) (lf 57731273498665) (lf 57731273498665)) (lf 3440987)) (node (node (lf 125355399856260) (lf 1008918473160097836) (lf 125355399856260) (lf 125355399856260)) (node (lf 8707854109071898132620) (lf 15235219512) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7449944145) (lf 7674593222366639472676) (lf 7449944145) (lf 7449944145)) (lf 1089588)))) (node (node (node (node (lf 1204359) (lf 15435874309) (lf 1204359) (lf 1204359)) (node (lf 3288670245) (lf 918829986595913774) (lf 3288670245) (lf 3288670245)) (node (lf 131406606491847) (lf 122059750137936) (lf 131406606491847) (lf 131406606491847)) (node (lf 2023635) (lf 14899511332) (lf 2023635) (lf 2023635))) (node (node (lf 13624369291) (lf 112159112134710) (lf 13624369291) (lf 13624369291)) (node (lf 11879702673) (lf 1035945568885194806) (lf 11879702673) (lf 11879702673)) (node (lf 122609976533143) (lf 999880490666328078) (lf 122609976533143) (lf 122609976533143)) (node (lf 3178761) (lf 118759872987196) (lf 3178761) (lf 3178761))) (node (node (lf 10182836929063844724740) (lf 11677384750) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 69823216672799) (lf 1022435872064864268) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709890896033) (lf 7674566191972782178324) (lf 123709890896033) (lf 123709890896033)) (lf 3359035)) (node (node (lf 88521357582479) (lf 139654889193596) (lf 88521357582479) (lf 88521357582479)) (node (lf 14027399367) (lf 1022431475360464928) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 999889287564787738) (lf 1941707) (lf 1941707)) (lf 3211625))) (node (node (node (lf 1613957) (lf 963857187447488517) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 9371873826633658515502) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 15571116136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986798647) (lf 7674737338654227218470) (lf 7986798647) (lf 7986798647))) (node (node (lf 96217938927759) (lf 1035940073407561804) (lf 96217938927759) (lf 96217938927759)) (node (lf 93091568007182266614972436) (lf 8412643141396086767674) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 1777879) (lf 999887087736193038) (lf 1777879) (lf 1777879)) (node (lf 3326223) (lf 15570108478) (lf 3326223) (lf 3326223))) (node (node (lf 963857191810515078) (lf 15301640244) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 13356277955) (lf 1022399588717477908) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076773038304280644) (lf 972858889278570516) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162439)) (node (node (lf 10625756950164884619280) (lf 95661001654316) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13893198019) (lf 1044959919126413348) (lf 13893198019) (lf 13893198019)) (node (lf 8389501029) (lf 14765211674) (lf 8389501029) (lf 8389501029)) (lf 3506547))) (node (node (node (lf 598041) (lf 138546786959365) (lf 598041) (lf 598041)) (node (lf 90671650296583557193433100) (lf 1008908577555300404) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 5839151123) (lf 6789095450437302304780) (lf 5839151123) (lf 5839151123)) (node (lf 15571026104) (lf 120958090723376) (lf 15571026104) (lf 15571026104))) (node (node (lf 3288473613) (lf 1144031961552699397) (lf 3288473613) (lf 3288473613)) (node (lf 1515673) (lf 9371981929517390020684) (lf 1515673) (lf 1515673)) (node (lf 139103322218701) (lf 999895883829346318) (lf 139103322218701) (lf 139103322218701)) (node (lf 3178785) (lf 15571075176) (lf 3178785) (lf 3178785))) (node (node (lf 10805780629) (lf 123157785346106) (lf 10805780629) (lf 10805780629)) (node (lf 15369576645) (lf 1022401787874983958) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563297027211302) (lf 999889287296352278) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3244369)) (node (node (lf 12013887651) (lf 112155286749228) (lf 12013887651) (lf 12013887651)) (node (lf 121510062301381) (lf 1022435874480783408) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 999906880153747488) (lf 7449927759) (lf 7449927759)) (lf 3473791))) (node (node (node (lf 1646761) (lf 1144009971319816199) (lf 1646761) (lf 1646761)) (node (lf 97318524510351) (lf 927843783054671926) (lf 97318524510351) (lf 97318524510351)) (node (lf 118761350267028) (lf 846753699920838668) (lf 118761350267028) (lf 118761350267028)) (node (lf 210015244697710) (lf 7674737348549831868472) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 1204243) (lf 126454441230366) (lf 1204243) (lf 1204243)) (node (lf 1126002723126591642) (lf 9371981942711529554020) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1144037465621381278) (lf 990906276760911886) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3309873)) (node (node (lf 102265185853578) (lf 138552290541646) (lf 102265185853578) (lf 102265185853578)) (node (lf 8486430125394151096454) (lf 1130506870898262042) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257833) (lf 7305793441184017317910) (lf 15638257833) (lf 15638257833)) (lf 3318163)) (node (node (lf 88858040197222780681601030) (lf 1035941170838618156) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 44535523106831) (lf 16845865020) (lf 44535523106831) (lf 44535523106831)) (node (lf 13577299093589848621104) (lf 999895885305741348) (lf 13577299093589848621104) (lf 13577299093589848621104)) (lf 12483338298))))) (node (node (node (node (node (lf 155659) (lf 13691314252) (lf 155659) (lf 155659)) (node (lf 127005338427555) (lf 1135030259721961516) (lf 127005338427555) (lf 127005338427555)) (node (lf 114912858300615) (lf 16846127166) (lf 114912858300615) (lf 114912858300615)) (node (lf 958563) (lf 999902482375606308) (lf 958563) (lf 958563))) (node (node (lf 2885787659) (lf 117653515960325) (lf 2885787659) (lf 2885787659)) (node (lf 1071953480082866342) (lf 1144016568389681206) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 12618104419557713788998) (lf 9395748876) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1148555360443678942) (lf 118759604551736) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10403094675) (lf 442412) (lf 10403094675) (lf 10403094675)) (node (lf 68723570810925) (lf 1022399588180606988) (lf 68723570810925) (lf 68723570810925)) (node (lf 193520556769312) (lf 127552879132686) (lf 193520556769312) (lf 193520556769312)) (lf 3506485)) (node (node (lf 34636831121435) (lf 138552827412566) (lf 34636831121435) (lf 34636831121435)) (node (lf 4899528773) (lf 138003474497562) (lf 4899528773) (lf 4899528773)) (node (lf 893003) (lf 999913476552523798) (lf 893003) (lf 893003)) (lf 3514795))) (node (node (node (lf 1335443) (lf 16912539772) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 7527109347266800336942) (lf 7046897705) (lf 7046897705)) (node (lf 8781587041621250719886) (lf 124809335472216) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859763) (lf 999895885439959078) (lf 1859763) (lf 1859763))) (node (node (lf 79174300680324) (lf 125353251864630) (lf 79174300680324) (lf 79174300680324)) (node (lf 3959873587) (lf 1144037459110920246) (lf 3959873587) (lf 3959873587)) (node (lf 9076798002144061571222) (lf 675618013592076302) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 3326217) (lf 13153894462) (lf 3326217) (lf 3326217))) (node (node (lf 84022336846697872777953286) (lf 123156980039726) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12685090977) (lf 1022401787338113038) (lf 12685090977) (lf 12685090977)) (node (lf 1013431976714698912) (lf 747678906165018644) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3522875)) (node (node (lf 122606218043535) (lf 6862972508620426952734) (lf 122606218043535) (lf 122606218043535)) (node (lf 15638012101) (lf 15235022880) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 7674674281662374150170) (lf 1958059) (lf 1958059)) (lf 3285391))) (node (node (node (lf 1171591) (lf 95666571690028) (lf 1171591) (lf 1171591)) (node (lf 11745452195) (lf 9371981913024715604014) (lf 11745452195) (lf 11745452195)) (node (lf 123709085556937) (lf 6936615359831718608908) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114783975) (lf 114360350015526) (lf 17114783975) (lf 17114783975))) (node (node (lf 6420178585566483398790) (lf 1026933971449659397) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 34638307680295) (lf 9371954898024021098554) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777865) (lf 999889286759481358) (lf 1777865) (lf 1777865)) (node (lf 3293461) (lf 14765572166) (lf 3293461) (lf 3293461))) (node (node (lf 5972893719) (lf 13690830902) (lf 5972893719) (lf 5972893719)) (node (lf 1613893) (lf 1022408384810631188) (lf 1613893) (lf 1613893)) (node (lf 130307766132901) (lf 118757188632596) (lf 130307766132901) (lf 130307766132901)) (lf 3342663)) (node (node (lf 15100813471) (lf 963865983540641836) (lf 15100813471) (lf 15100813471)) (node (lf 42336231399437) (lf 1022425978204897318) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315497005) (lf 90170691190816) (lf 7315497005) (lf 7315497005)) (lf 3375485))) (node (node (node (lf 1384583) (lf 95661135872007) (lf 1384583) (lf 1384583)) (node (lf 90673421238059478307602444) (lf 1035940071326974004) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14430134467) (lf 738667308863750156) (lf 14430134467) (lf 14430134467)) (node (lf 208915598835820) (lf 990906279042613296) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 9731956877) (lf 1144052852273938437) (lf 9731956877) (lf 9731956877)) (node (lf 11584834534455804051498) (lf 9372081009808703979598) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 123710025162911) (lf 999900281875922958) (lf 123710025162911) (lf 123710025162911)) (lf 3309861)) (node (node (lf 14564139161) (lf 113263388508236) (lf 14564139161) (lf 14564139161)) (node (lf 98530627489893313900199942) (lf 1022413882503069718) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805189808295) (lf 6936768487716607623190) (lf 135805189808295) (lf 135805189808295)) (lf 3178841)) (node (node (lf 55528894308389) (lf 138546787041324) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323533) (lf 16845766704) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 7969930276531855818784) (lf 17114718439) (lf 17114718439)) (lf 10604306462)))) (node (node (node (node (lf 548883) (lf 14362386518) (lf 548883) (lf 548883)) (node (lf 1035923583082487942) (lf 95661135921198) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 131405666967751) (lf 1022431477910601798) (lf 131405666967751) (lf 131405666967751)) (node (lf 974931) (lf 11006361636) (lf 974931) (lf 974931))) (node (node (lf 10403029131) (lf 125353251864628) (lf 10403029131) (lf 10403029131)) (node (lf 1071952929991475342) (lf 1026932871938015286) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 122610110881991) (lf 118756651761676) (lf 122610110881991) (lf 122610110881991)) (node (lf 1148555360443678942) (lf 936852081955291196) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12013723795) (lf 14362001452) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148511) (lf 1022408384273760268) (lf 34638576148511) (lf 34638576148511)) (node (lf 123710025212113) (lf 82473304375316) (lf 123710025212113) (lf 123710025212113)) (lf 3473719)) (node (node (lf 17044242358287) (lf 138553498501216) (lf 17044242358287) (lf 17044242358287)) (node (lf 5436416069) (lf 1022407286104293408) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 14899396630) (lf 811083) (lf 811083)) (lf 3457381))) (node (node (node (lf 106501) (lf 17046757502) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 8412553062806469427246) (lf 15637749927) (lf 15637749927)) (node (lf 1712209) (lf 15235530972) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 101166210285606) (lf 8389566517) (lf 8389566517))) (node (node (lf 1171471) (lf 1035930177802911802) (lf 1171471) (lf 1171471)) (node (lf 33538930286629) (lf 1144040757645852726) (lf 33538930286629) (lf 33538930286629)) (node (lf 1777753) (lf 82472901722126) (lf 1777753) (lf 1777753)) (node (lf 3260685) (lf 120960238354494) (lf 3260685) (lf 3260685))) (node (node (lf 118207768879251) (lf 139649654702126) (lf 118207768879251) (lf 118207768879251)) (node (lf 12617973920) (lf 1022425976594284558) (lf 12617973920) (lf 12617973920)) (node (lf 843875) (lf 999895884231999508) (lf 843875) (lf 843875)) (lf 3547567)) (node (node (lf 999887088878010510) (lf 1144001175226843166) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1663051) (lf 1022418281489170468) (lf 1663051) (lf 1663051)) (node (lf 1663147) (lf 936833390257618970) (lf 1663147) (lf 1663147)) (lf 3457393))) (node (node (node (lf 139269) (lf 112155286667269) (lf 139269) (lf 139269)) (node (lf 12550758539) (lf 117653515976756) (lf 12550758539) (lf 12550758539)) (node (lf 941365585509941392) (lf 6493920523659648335884) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16577798329) (lf 127554489745446) (lf 16577798329) (lf 16577798329))) (node (node (lf 7600842271574514024582) (lf 1135020364721520718) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 93696104730988573316399126) (lf 8486430127586663841868) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5570650139) (lf 990883187016384526) (lf 5570650139) (lf 5570650139)) (node (lf 3227927) (lf 14765654096) (lf 3227927) (lf 3227927))) (node (node (lf 3825475609) (lf 15301640246) (lf 3825475609) (lf 3825475609)) (node (lf 11953940561512800755716) (lf 124804502372372) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1062977070778040484) (lf 84672461881366) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3457357)) (node (node (lf 1335331) (lf 3624304684) (lf 1335331) (lf 1335331)) (node (lf 12248998395249496195084) (lf 1044959919260631078) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 138554371768524) (lf 96767761055776) (lf 138554371768524) (lf 138554371768524)) (lf 3473789))) (node (node (node (lf 1384581) (lf 918829990421299246) (lf 1384581) (lf 1384581)) (node (lf 34637904994343) (lf 1035951066443415604) (lf 34637904994343) (lf 34637904994343)) (node (lf 14832787653) (lf 90169349013516) (lf 14832787653) (lf 14832787653)) (node (lf 1711436585663037500) (lf 14899609648) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10805715085) (lf 10603642910) (lf 10805715085) (lf 10805715085)) (node (lf 103916399648939) (lf 9371972927815693402198) (lf 103916399648939) (lf 103916399648939)) (node (lf 140202699579599) (lf 103363622961166) (lf 140202699579599) (lf 140202699579599)) (lf 3375405)) (node (node (lf 3959676955) (lf 126457528238156) (lf 3959676955) (lf 3959676955)) (node (lf 118211393167559) (lf 1022435872735952918) (lf 118211393167559) (lf 118211393167559)) (node (lf 9076870067985174806694) (lf 7674674279463350894614) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342681)) (node (node (lf 92370051022980) (lf 963872580610506796) (lf 92370051022980) (lf 92370051022980)) (node (lf 8707854109071898132676) (lf 1022424879901212728) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 14899478560) (lf 17114718383) (lf 17114718383)) (lf 11677319173)))) (node (node (node (node (lf 1335429) (lf 15033491552) (lf 1335429) (lf 1335429)) (node (lf 3288670247) (lf 1026916379263402030) (lf 3288670247) (lf 3288670247)) (node (lf 131405666967695) (lf 15235334214) (lf 131405666967695) (lf 131405666967695)) (node (lf 13651122103079349665842) (lf 114360215797796) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11476787339) (lf 139646432870405) (lf 11476787339) (lf 11476787339)) (node (lf 3288702993) (lf 1135020364117164086) (lf 3288702993) (lf 3288702993)) (node (lf 122609976631495) (lf 6789068429939049660430) (lf 122609976631495) (lf 122609976631495)) (node (lf 3416479) (lf 999907981544439868) (lf 3416479) (lf 3416479))) (node (node (lf 7748434236364146507923) (lf 16912449580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705567) (lf 124803965501452) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025113761) (lf 6051252713483388846100) (lf 123710025113761) (lf 123710025113761)) (lf 3211577)) (node (node (lf 88521357615255) (lf 139653278580836) (lf 88521357615255) (lf 88521357615255)) (node (lf 7047094345) (lf 1130506871300915232) (lf 7047094345) (lf 7047094345)) (node (lf 1958125) (lf 720660606935629850) (lf 1958125) (lf 1958125)) (lf 3424615))) (node (node (node (lf 1155205) (lf 86865042718725) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 8412634127599762243630) (lf 12416589993) (lf 12416589993)) (node (lf 6510223439) (lf 1818723) (lf 6510223439) (lf 6510223439)) (node (lf 8523800663) (lf 122056931262502) (lf 8523800663) (lf 8523800663))) (node (node (lf 81605370723237347941498886) (lf 963882476215304197) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 64324987297813) (lf 8412634134196832010298) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691792317210438467608) (lf 6493974567954688507918) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3211535) (lf 14496235582) (lf 3211535) (lf 3211535))) (node (node (lf 7895918115861830975622) (lf 13825065012) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1597507) (lf 1044959917650018318) (lf 1597507) (lf 1597507)) (node (lf 1859747) (lf 103364025614356) (lf 1859747) (lf 1859747)) (lf 3260741)) (node (node (lf 10625756950164884619280) (lf 9371783745845017919518) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 13893214411) (lf 1022431475628900388) (lf 13893214411) (lf 13893214411)) (node (lf 1024109) (lf 108861986488346) (lf 1024109) (lf 1024109)) (lf 3391859))) (node (node (node (lf 335889) (lf 117656670355500) (lf 335889) (lf 335889)) (node (lf 26941055082509) (lf 139646432886836) (lf 26941055082509) (lf 26941055082509)) (node (lf 1728595) (lf 6936651388628737638412) (lf 1728595) (lf 1728595)) (node (lf 16510681272) (lf 999902483180912688) (lf 16510681272) (lf 16510681272))) (node (node (lf 3288473615) (lf 1026938371710943318) (lf 3288473615) (lf 3288473615)) (node (lf 1405154423445192728) (lf 8412724216084984234060) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 190221015138330) (lf 6936768483318561112078) (lf 190221015138330) (lf 190221015138330)) (node (lf 3162395) (lf 14899937368) (lf 3162395) (lf 3162395))) (node (node (lf 10805780631) (lf 112162668904506) (lf 10805780631) (lf 10805780631)) (node (lf 15369543875) (lf 124809469132820) (lf 15369543875) (lf 15369543875)) (node (lf 57731273252903) (lf 87970996813846) (lf 57731273252903) (lf 57731273252903)) (lf 3440975)) (node (node (lf 12013838499) (lf 126450682724396) (lf 12013838499) (lf 12013838499)) (node (lf 121510062301387) (lf 1022425978875985968) (lf 121510062301387) (lf 121510062301387)) (node (lf 909391) (lf 101165807632416) (lf 909391) (lf 909391)) (lf 3383707))) (node (node (node (lf 1646737) (lf 963865986695086126) (lf 1646737) (lf 1646737)) (node (lf 91277957943850287122169894) (lf 1144040757645852724) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14832672917) (lf 96766418878476) (lf 14832672917) (lf 14832672917)) (node (lf 139104999932092) (lf 122058139222072) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 14027071633) (lf 117658348077086) (lf 14027071633) (lf 14027071633)) (node (lf 1126003273486450842) (lf 9371972933313251541088) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1144037465621446862) (lf 9529966606) (lf 1144037465621446862) (lf 1144037465621446862)) (lf 3506477)) (node (node (lf 837756402512576650) (lf 123159127523406) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 127008023044291) (lf 15234940950) (lf 127008023044291) (lf 127008023044291)) (node (lf 13282128667113555558440) (lf 936831191234363414) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3473755)) (node (node (lf 125355601207428) (lf 1035940071326973996) (lf 125355601207428) (lf 125355601207428)) (node (lf 8707854107422429315212) (lf 1130511271226540092) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7047094321) (lf 7969741127546529169444) (lf 7047094321) (lf 7047094321)) (lf 1105972)))) (node (node (node (node (lf 1335431) (lf 15436144742) (lf 1335431) (lf 1335431)) (node (lf 3825541157) (lf 963865983540707374) (lf 3825541157) (lf 3825541157)) (node (lf 122609439662223) (lf 124809469624400) (lf 122609439662223) (lf 122609439662223)) (node (lf 2023603) (lf 127554355527716) (lf 2023603) (lf 2023603))) (node (node (lf 7453250302387237781643) (lf 113254932594693) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318457376912) (lf 1144031961552699446) (lf 97318457376912) (lf 97318457376912)) (node (lf 135804653068439) (lf 8559955861018387841038) (lf 135804653068439) (lf 135804653068439)) (node (lf 3211529) (lf 14765490236) (lf 3211529) (lf 3211529))) (node (node (lf 1243022086067363844) (lf 102266258800686) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 69823216607263) (lf 124809469067276) (lf 69823216607263) (lf 69823216607263)) (node (lf 123709622460577) (lf 7969714097152671875092) (lf 123709622460577) (lf 123709622460577)) (lf 3391803)) (node (node (lf 122606352326807) (lf 86864908615710) (lf 122606352326807) (lf 122606352326807)) (node (lf 14564270279) (lf 1022435873407041568) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 90170288537626) (lf 1941675) (lf 1941675)) (lf 3359083))) (node (node (node (lf 122887) (lf 1026907583170199557) (lf 122887) (lf 122887)) (node (lf 3154485291) (lf 8265105211006091182126) (lf 3154485291) (lf 3154485291)) (node (lf 123709085573325) (lf 5903597691702104670220) (lf 123709085573325) (lf 123709085573325)) (node (lf 7986667575) (lf 108862791794726) (lf 7986667575) (lf 7986667575))) (node (node (lf 113810124972175) (lf 1135019264605519877) (lf 113810124972175) (lf 113810124972175)) (node (lf 93091568025196665124454420) (lf 8412679170193105797178) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 15101272279) (lf 87970459942926) (lf 15101272279) (lf 15101272279)) (node (lf 3178773) (lf 114362363281476) (lf 3178773) (lf 3178773))) (node (node (lf 1253401) (lf 15435874356) (lf 1253401) (lf 1253401)) (node (lf 13624713411) (lf 1022401787740766228) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076773038304280612) (lf 122055723302932) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3211591)) (node (node (lf 1297089471455625232) (lf 95661135872044) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13893197963) (lf 15235055652) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 14899429402) (lf 7315693645) (lf 7315693645)) (lf 3252619))) (node (node (node (lf 598057) (lf 138547391594540) (lf 598057) (lf 598057)) (node (lf 90673421238059478307651620) (lf 1144016568389681204) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 680003) (lf 693631312589963276) (lf 680003) (lf 680003)) (node (lf 2072827) (lf 11811668016) (lf 2072827) (lf 2072827))) (node (node (lf 5435957261) (lf 1035953267547095140) (lf 5435957261) (lf 5435957261)) (node (lf 1531963) (lf 9372081008709192351820) (lf 1531963) (lf 1531963)) (node (lf 16980353229) (lf 8560081961807954444302) (lf 16980353229) (lf 16980353229)) (lf 3211553)) (node (node (lf 12416393365) (lf 125356808634426) (lf 12416393365) (lf 12416393365)) (node (lf 15369609413) (lf 1022405086409916438) (lf 15369609413) (lf 15369609413)) (node (lf 131407277777095) (lf 90170020102166) (lf 131407277777095) (lf 131407277777095)) (lf 3408215)) (node (node (lf 8338730055520019054755) (lf 113254932594732) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 130306155323589) (lf 124809335144496) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927727) (lf 7674737335355692335136) (lf 7449927727) (lf 7449927727)) (lf 3506559))) (node (node (node (lf 7379454317793767374980) (lf 8925921332) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 97318524477583) (lf 963872580610506806) (lf 97318524477583) (lf 97318524477583)) (node (lf 120960373522580) (lf 999902480764993548) (lf 120960373522580) (lf 120960373522580)) (node (lf 1720444884563640382) (lf 108863999754296) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1543675923) (lf 138549069316126) (lf 1543675923) (lf 1543675923)) (node (lf 1548349) (lf 9372081021903331885156) (lf 1548349) (lf 1548349)) (node (lf 1144036915261587614) (lf 114358739402766) (lf 1144036915261587614) (lf 1144036915261587614)) (lf 3375413)) (node (node (lf 102264984453258) (lf 139651802185806) (lf 102264984453258) (lf 102264984453258)) (node (lf 8486466154191170060422) (lf 1022425977399590938) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 7674728322658879438870) (lf 15638241481) (lf 15638241481)) (lf 3375457)) (node (node (lf 88859811084653856798556166) (lf 1008923970718318636) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12322920481182758551622) (lf 124807857881150) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 1657385143260282928) (lf 96768029491236) (lf 1657385143260282928) (lf 1657385143260282928)) (lf 12482723847))))))
set_option maxRecDepth 524288 in
private def p28358 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40fa821c52d0f121bfc29f82bb0ae20b4432b50418c5a16f433446f58f621bd281fc4c5090140f636b81709def090c77b4f4d83d237fa78fc45909a51f563348f4d0fa91d663d887588e3b0b9c78f871c9e173f441888f0aa0770ab4315503984860c34173503785761e3e3c787b10e091bce3c687c10de540d637d87229e273c4c30b5033842a2f3a818c645097e19523cbc7970f821d5a817c4bd094540b63d8878ea057131423e50298bb61562350c7bf0d420182813c78d0f821f323b5c7bf0ed612e2800c15900fd12de80084b6a04b3fe47fb8658a0471d9c365c7c30d951336266807ea0431e643bb4ff782c63fda3dbc7cb0f6e185a80fc1b71fff3ffc367501da02a046c80dc7690d831f143605019860627c280bc9d9060627ca80ac3910971404e3b587bf20231b840df500f81fe04a26f3c15b02691aae6f386aaa01b0dfc216500b81ee0cca804c2cd0fb61c363e0870ca00f18c43dcc7c10f72185a380c7cb0e0140163df876aa0071b7435ac7c30d6940063b58fff8f7e1b82342c6350bb61a142544ffd8c6a176c213868586c61a147c385589ff71f143554ff982ca3fde07a807e9feb0ea432a4ff381ee01fa7f8c4c90cb13fbe3cc87049fdb1c7c3854feb89721a8e03086a30ed93fa63b587bf0eb93f9e076807e9fcb059c03f4fe3897a129a0bec58d0d0905ee0be802102f53c6e3308f1a9fc30a9c0b78f0109a61c9e393872f0ef53f7e33086470bce1a227eec3110f093f0e31f8fc29ea7197c7a94fdb8b3e166c2cb8fad9f5a1a223b0c7c10ec13f6629d8e168f43175c21985950f420ffa3adc7870eb53e662ea86371f313f5e07c807e9fab1cbc3934fd38e1e1e663d887989eb716547ad87229fa30c447ac47d58faa1c747e7c67f0c220b9a7e6cf0d0f8d3f2e0b784d49f931f2c3c04fc78f8e1d4e3eb87529ebf14bc7af4fc58c6a176c33e4fc3824a0b3a7e0c3650ab13e163b98f849f7f15cc2fd4fbd834a02540bc4fbb876e0fba7dcc3a700fd3ede1da8fb588b2134236bc7c30dad3ece3718fb18d4601823d0c7a10f961d5238dc77d0e353ebe22c84889f5b187c17a4fab8baa19f23d1c7a30b291a1e32486869f530d9476446978d2e1f227bac3b30b863dd27cbc66304920be23b8c35f07dd1a6e3b98f850ee219f434d86051f2d3e9e3eb87709f0b1354269858b1f093e9603b807b039933ce0588cf28f0b18e434047738faa1f6434d86970f8e1dcc7d246998d321e127d2c4d509a6161c30486669f47043409e4f7f8baa3dfa7b6c5c51ed912ae231846500590bf633182fc894b12ac30e84a49f43178c31c831b0cfd0ef61df83bd00593e7e3338f650c6a176c33f455d8a5e15727cec22f0452153a7cdc5330a6e082a7ccceeb0cf91e7e34d879f0b2919be33785950f8e1f5c3cf46f78ea21e1c37b47798d321de27cbc7c70ccd3e562e18f939f22199c782c7c70d361dc43ea8f049f230ed42f086050c1219f47c7c45109a13e363e587729eef16dc2ea8f770cf9114622887729f1700a40bc4f898ae6156a7c3cf630fb53e16307867c9f0714d429b802c9f0318dc33e474f8f621d3a7bfc6390cf93df62fd87c90f961eaa7bdcee30f513de631686669eef0ecc7bac7d90d2e1dcc3ea869b0f8e199c30484d09ee7175433f4f718b9616c27b7c5310b92153a7b6c66d1ed71f1c34d87d50cf93da6124828a9ecf0a4c2ff4f659e9a1f527b1c7c10f2d3d8611f829304ed3ba677485949ebf0d942ae4f5d8b2a1ddc7adc7b10f453d6615382e69eaf16242c985ff04da100a7aac2a705d93d4e26d86729ea313441e887710fae1d227a7c7711e9b1f5c3e346fb8f621bea7a5c0cf019a008403981369e9308242f5820c9e8f012c10485eb1e513d1616b80610e321a8e3d386a29e870cf41be456180961584140820a9e831b046f3c7c50dbd378606d81b48217042c084862a9bbf377c6f083891bcd377e1c583951bbd3cfe01c815f00fd3cf62b283a11e6907c60e981f09dc310647704f3580963cd279dc04b045a01fa79cc10702413cde083815f02413cd6106802b06fd3cce1ce840d08a53cc602683a100fd3cbe2bc81f29be337c42fb8de89e5b14cc33086470c55029e01b80a69e570cac72f46e58f8a1b92793c04b1e4d3ca6114804b03a60832793c20d002e01fa792c04b0456083a39ec7c30e793c8e33086411e353c86223807e9e3f1a6c3e3866e9e3b1c74392869b0d321f1c3bc84d309aa18242c3866e9e3717bc34446758cbe172433a4f1985b60b7403f4f178c720c743424f15875601fa789c7b90f821c82788c4c50a493c3e2f8842c9e1b1f5c38e4f0b9df219fa747ceff0a09114634b87d88897112c03b84509d1b10c41d883d086e70dcc0164c7d9d1a31f41e48e8e9de314b431885c11de13bce33183091de619d2784c5310a993c1e36787bf0d713c162f083b50cfa183c2684f03874a1952780c16f05d93bfe771877e8cef197c33b4efd8a620d7c2a94efb8c5e171418386689df31f6438fc7cb0e3d3bde15282e69deb197c33a4ef38b3e0bd2778c1e90a853bbe3b887730d361a5c3e387d90cce161433e4eed82de090c77684d28cf3173432f84df0cf13bb630a82ec9dd716543ec8ee98f961e82346c6610d193b9e154820c9dcb05bc1744ee38fae1f52770c34107053b7e1d8836507fd) (q (ReplayFast.packedGroup 6 0x199a87ec1db041143ee84a836108fa43e60af90c2a1ef0d243968060a1eb172433950f3873e0e8432a50f18132109a877cdeb1bca12146ab454d8afe1532872c645098201f403d807708c2213479883a721c90d6e2e5835b1e1143b63bc8616a1d7172478450e9812a031a873c4c70cb1439623e84a9020a04d2871d0d50ca9438621f84d90a41437e08690dd82b204d286dc4450a51414e322905302b204d4234802906f943662188ed0a1af072c78c50d58476160a869d0c909f1434626286548f370ed422c87950f363e343ad876309ae10140c7848ca19f0a2c146824704191bf637e869ea19b057c09050cb84920bd2864c5ed20ed431e0f487c4a18b025406750c382160482860cd7b090a3ada85fcf4f0cd142f62e28668a1770d7c23c50b98d221ada85bc12b0d961a4a261c6450986196285ac4d906be118425d84788ee310fc1db85cb09b21dc2859c5cb0ee142c62e68672a15f025406450ad898a1972854c63b0fba42a43ed50ab853a0a6c03f50a98f321d843d284870ae2429e257865ca14b17bc34650a38b86199a7fbc5cb1fed42863248f1a881310c4204509f8b923d4a84ec5c3211e426e7a78666a13303b406650978eb21dda343c5ed0d0d42562e684df0ce5424e07b81cca1230614284508f88b242361d984d0a11717b4274868ea1131d6420150879b7e060c6c75085997e062c657508383660cca840c23103ed41fe11c8582a087165c3445029876a1342807c10f0269403608681349fef0d7c7844469894a128c23481349fc3090c1764fc1846207ba7d6c1891bdd3d863208f578bda1a3a3abc7570ec2121a7a5c0eb01993cbe11f878c884b16942124eed867a0dfa772cee90f293b7e2f686888faf0ecc3c647cb89f63aea3e2c63120851e861d887a08f8717947ab47c184663cba3dfc3131dd91ef61208ee48133011c04c47bb803640323dac30f1fc11536298854c8f6318ec7e047af8cc23eb2204c5dd1dbd0f5e1eb8408880f14bc20347a78082403a3d2c52f20511e8e11b8ff68f2717647b0478b80923d2a29ec52d0a791566297855883db00cc0f641eb806607aa1a5c03506950d2601a8348869b00d41a640a3805e028a052c02f014904ae020812a82530104094412d808204b2093c041024d0476018811c816700fc05940b7807e02da05ac03f016902e601f80b883ff010c0ff4201808608020fec04303f9047e018811e869f00d41a7411b8062046a1b4c04506d10dae022836a86cf01141b3436d808a0db22adc52f0ab51bc63e586f08e971f2c3a547878f961e2a352c7d70d491d0e3eb879280231e9c00847378f4e1cda375c7a70dd51abe3d386ae8d771e9c35d47418f4e1d0a39ac7bf0e691ba63df86e88d9f1efc36746c38f7e1b0a397c7bf0e811c4e39787128e131cbc38446f98e5e1be23b1c7870ec51d463c387508f1b1ec43d1477d8f621eba381c7c10e051cee3e0878c8e5b1cb439d476f8e5a1dba3a3c72d0e8d1cae3be872a8dfb1df437e46ed8efa1bb2373c77d0dcd1a463e286908e671f1439946d98f8a1b62394c7c30e51185e3de86168d4f1eec30b46a58f6a185a2cac7a50b29018635380608d3f1a94030469d8d3e0182349c69d00c1004634980108d2b1a5400846918d2200427c4c5d30a5e3e2229fc52d0a7d150629685408a8714b42a14341809a0d02830c04720c1379e0248de68d0f19843434561845615827a3c2291e8d3d260258f48a0fb03c40534f9d8a623e727a1c04d1e853e8e0248fa2a0f717847c04ee1809a3b820f8c22903e13cde01c8f369e7b08bc79e4f3980723ce283ac08f014d082602582088417012c105420d80960832108c04b04210dfe026837e870701341c1437d809a0df21bdc04d06f50e0602683808d17198434546898cc21a22347c6610d1d083e025820e9dcf012c77340ab806e02aa0efc53703bd0d1629a8344824300e409040cb808e032a067c047019d15be299856e826f012409b4139809204e209ec049027904ee024813a819b011c06640c7808e031a064c047019102a601b80a8815b00dc0564135809204d22a7c5310a9d154629885508adb14cc2b6456b8a6615aa2b4c5330ad107be01d81ee83ef00ec0fb41f3807607ca0fac03b03e90d8601e836085eb198c17a42f78cc60bda17cc66305f10bee33182fa8aa714c42a946738cbe19ca826c03b20993e6e0258f9a8b37166c2cb90749dcb0c140b78f1d1dc941e612c825518dd3e7e2de862d1f3d41de33090758c821a22839c2ff066902660638097013216c23e4c7cb0f9219a2838c7cb0f92199a837c37f0a6a0d0c315506d8c56045c833506b88ce11a401650699bb23a6c2818e9ca0cf16ac833501d829a00d480e50678b52027c7c15065805200841e044098812143c22644078bb6156a1a0c40706820df2831c61b0ca9418604c80c8a0bf011c0258288a0bb17040f4825ea0a7414c02684a4a0b70ec421884029e0733dc1388e388a9b3c0c2a650598c8a196282bc64520ab12f432c500d804a0efc80650538c8a1294253834306f91336230847c8997132c266505182b6056432c504f88de18aa826c067003e07ca825c01b003a05e2426c4c70ca9212e4258845061a2132822c52f0bbe18f48224fc99f921f22824c1c70665411e120871ca08b07ec2ad4f4582963d1281fc039007a) (ReplayFast.packedGroup 6 0x1f743ec87df0efa1a5c34c8a17125a0c2477a86750b6617344948921087214142fc84af0ae215cc32a8643125548ee21b83b507fd48e633f858d05cd48de32585688d4f1e3435344e989d23d820e2c1c521b548d611a81f6a45f137426d84c51ea619dc2d985c905fe240c494891b03d248bc919c479090218742329231a19a1962917c929243e0d1c231854308f61e4408c8709057e0a8c48e521fa43e24a4318891a88c71874231865524530e9c1b0521fa45224b42e4921f1ea6249a916c36520f61f743ac83fea45740a43bc87d10cd9487e90f892d245318bc48d521fa43e24bc320868b243e24bc91489230c1248ac47584f3124a0ed426887770eb2246c90f892f0c8218c4494909522322484204892aa457487c497922912461904304922b076a13443bb877d123618c44949095097a44644908655125610c42b885dd0b7217e2915c1810a0213e2914d21f219224ba90fd21f0c0a182484687790fbe3eaa913c3b3079948962ea85b9087217e2911c24105cd487e490921f0fb2488c496862d125244947e2892aa4474254490521fa43e2482910c2411205487e34b8a17212a24b290ec5711fed3e661d98f98868b0d4c1a2521b8b6e19b290cd2130fb9485e17f866ca42b152423e4a17942e480e85186051eed285e90185b70baa19b417f86670c5a18bc50b8a1306be3fdc2e585810aa61a6c0b591f503dd484e3be85faa42305ac34d520f8c722472906c5b70ccd482e31783030cd148262db92078c5e199a902c5571db5480e2db866d123e43f61828902822315f487e856e821f043c088919b8c9a18aa097c027004204bc8cd520184ea07f20f5c2b303d547fe0ac865123fb04e48fdc111021e18aa8fcc08d01ce029a8fbc00f000e0ff405a83670d7b1d1c35e515d81fe04721fcc5970b4a0fca1f8d15d0b050fb61fc859d07e10f6e1f683db0b6147d6154824d05f51b1e38d86c6a3e7155c0ff51f1805e037c34943df8a8a0f7c1b051ef81b600bc02080ff23db1a74360811aa3d7009c011817ea027058c0748fb890fb0eac22a434f8e660d3c29c81f690db017c02d8057202612ca36ac7470da910ae19c8348884b1094215486790fa21b418888668e5b140c76b46b386921cb435951e981f211528f3c3e508a947960798452a3c7474c22a51e1824e00340fe51df87420e028eec61d08f5476e2cb85a507e947660868de6a34f16dc8d351d7871a1a828eac1252326362a8e9c3d907ce16c28e8c21f006601040a28fb0a39f190c31551cd88da18aa8e5c41101954726089808f05e205fa8e3c7990d4d4716089862a8dcf03fc08d46b18452082202ec05d00b2017c0f586e70d8e1ac48e1c11d000e028a8e0c493027146fe080811aa37b103424e837aa377023c05451b98dce1b1a8dbc083016a02947fd86b6a36b192434451b3810602da8d8c08d01ce03227e7cee31e1a3f3a8d7c78d0e461f747e751ad8cfe46ae77c82e686e741ac8cd84a302660dca8d4c23103e5469e7be86669f7300f47dc51a59f62018436887470256003c1b34b45806200cc5a24b65808601045b251a3a04e14f28d0c0d701aa37328cfc08b016932de07180d9196d46761ca8c20a33741ac2534eed87363bb28ccc5c50cd9465e7b2866ca32b03bc056519382ae04ea8c8c0e90199463e36086cca31b023c0bc518b81ce02b265cc18f1971462617e82ab0279461e1108fb0a30b0bdc17c861f0b4e1a228c1c6af0d89460612482fca2ff0ecc1e9517b9f6245ea8bed023096945ee3b684b4a2f3043409b46818ef61de47ea87df0d0145de2f4864b06f215a28bac1e90c6214fa3c2c31d0f091a0618b86830d02163430882eca2e70c0c77b4fdb86123f6c77a517181ea07328b7c16f05d545b6230862aa2d707a415d50d18c8243428b4c2f10c55403e25e84610c8a415c253862b05ba403a89cc68b0d1a187c89c51678b1e1342829d057097a43948295165811a00b28b1c5c50ccd4586324868aa2bf1904345515d8c8615ba8adc5db229e45663ed8f16a2af42ac145515588c212a285fc5c3217d454e0aa8134a2a318f40fd90451fa73f4c165514f8a5e18f43dc514d8ee61a02872c07121c93cbe2f28f2ea29715c42b551498162179413c459182de0a9c2c851478d4a1f1a858c6130f193ece7d981b49f870a9c7e14489a16212222c8c7b509a616448765145876a02c42f28402a287056c09d514181de0fca89fc45904861ed289ec22d041d44ee03a8079039944e62d382f48f5f17bc12487aea26f01dc1b0513588c211ea899c07308a944c60ab8134a25f17c42d85071a0e21f627bcc5bd1ef144b604b80cea257093412784aaa2530244053512782c601fa2b6c6430ad944962bc8ff6a247191c2f3868e9ddf3bbc26885870b163dae7b58666a2433b8c268858b0cf9447e32a8569095e0d8c243511d8ae2195288dc023055944662e485790ce6445e32a911588e23c22886c57106c615a22b6c5790ad93e763bc84d29cff39fc2428d728adb15a42b685970bd63e748868208a2273d94334511183ae07ba887c6430af2195432b84af05b6121c1b185690ada165c7a4910d83a6153a885c33d06f544267d384d0a1631d8c30b44dd89ba42c2883c46108f1092e0c18d7a8177092c05d828aa20b136c33b51039bd237941fe8cbea20308bc10450ff8fa2))) (q (q (ReplayFast.packedGroup 6 0x54c350535181e241d29a7c0eb21d137862d385af08591aae3558de0823f0acc08f534d81e60f948dd4f15830a499a04ec2391e29026e04e809b0b614d2e07c934984720a7a207c55f081e0df29a3c48f09f11ac60e986b0a68b1054913c0ed08993fce2e192269fdb055c7f942cf854e0b3c7f682e6a60b4c141a443cd87620f329a1c61d0cb14c2e1ce837c851b4b2c081930a850b0a342d38284a68314bc2e9879ea67f18bc9214eff8f9e40b42a1450b9f563bfc285533d81d242ba99dc4851d314cde21b9336a67303bc83a5337816233fa99ac5b724154cce05383eca663187432a52a381fe4a8a373c1410dcd4cbe24e813685ab0b549588126a65b0dec96b837ea38b04548e2532b81064caa77ec5cb1df94cae06980a4a65307440fe5327806a0e3c7d85287a50e0292992c50303794c8e1cf807ea643022c967531f805e038c970c14325c14c76328810aa637064c9675319833e073293cc1a724f14c5e1ce841106f54c5620f81a123614c4e08d901b09694c467d886e3036d4a660799298a61f021497c530d82561b541b5530b9e0e049a90ac653242a07ca984c55504194c1e01080a6a60b496c25953038aca0832980c3a106fd4bfe1f580a8a50b4a140da52fd81de02a297dcf4103694be606f83c901494bde04280a4a03f050c0c1901f02514bd611d807ea5e70514113812725e30b5c958c71b0da54a8e0a092b1254545e60cb9178a5df020c06980b4a5db1b7c0df52eb821a04e2974c105214d475e02291d6a5cf005400e807ea5cb075c15652e38026006c03f52c583464b12363c6c7023d4b8602081831f654b7e19f8360a5bb1edc3ca855ca5b71914321837ea5b3011419c90f6a5af17a42b552d5829246fa049c11502fd024604880930b614b1624892c4a5a709d40594c71845231c2968c6e103694b3e1fe80b4a59b063c13880b2a597063c8cf51ed806247b2964c031029a0e548f652c78672155c1b452c582b645e220bc03701de01fa205c40b082e16c239fc38706720d9c399c3490e661cfa343c4ef0d0d09f613e82830b614b0e0d19178a5831214094426782020acc08e425d84ba162413344b7896e06da95fc51103994af60ad8491026d1a7e021838d0aae1a7c100c6ed0401461e019814700820e648c352bb8236406c25952b98836418295bc41f06f54ad620f90aea567118425e847ca563463c08d40038e823ec40018366a55f06dc7a0811aa55b0e6c20f910a9e2b03e478a52ab84fe082c01180caa55300d41c88fb0a4cf022c0594f83890a2dd23c3c53f0f0e1e525f4c0951f052ebe933898a96872d0c5d78be9056a2d2a953c0d516654a960a092a381fe049a819c77d0eed2eae5d5903317794a860a8814916a94a7e073808d018d46a6298853723514a7607280d716652ec61d28b4d89be0d825a1cbb1169a0abc5a14bb185620acc5d8529b81da023494cc3e501512eae110821b17554a5e06d80e31635470e350869d0d5a1b048e152958036018c05452939842140c6154b2b808600fc5955291811a032a93bc39f24ed4a3e60f850318514a365aa850316a54a2e080901c966f09c459b50238252408c259528981a63ec292ec15524b94a1e35581b6a50b1b74365812697e314c429b926297df2fc45f783c916254a0e0a18128a503186c31285330a6a12a4253840d06f949fe2c984d6a4fb14c429b927b846a07ca93cc415236149de2998535091e0dfa93ac7f50fee01fa3f8c7f10fe601fa939cc2d1846140c5d3527187ba49be1d18360a4db15cc4af526b874603cc1f08454a4d314c4299806900ce160a933c5731319479e07991e69feb186c1d58ff4a1e7186c8795265873e1952931c23303e54986318853b05752dce6098c29090a2dca92fc5310a6647fe03d80790b0547061d58f3581f2114a24dc041093632ba351c6a309652cee2cb859f0515159e25a87410ed9126e59d8b39008a010c67d8cd5093615942b386550cae124c8ff4d0183b60ab224dc04319aa011467d8b3b16723404106802703b6126c79a8138a14f056c8e04d01808a33ec03e8079214e3404249837f005204e2853c04319aa08b411790a6a4bb0414090525b8e6e1db224dc49b094218aa79ac07b00f23cd292cc22d0419495e0828155027149562b285670ca931c60e981ee98af31c41648c56a2030aa412682f49caf05740904e058ade44042b44df38aa608d47844d599c0a37cc1648d589c0f03dc07c833098ff31fc70382571cad450607b9140a4a703bc1fa525181d243a2927c049008e06c2926c4bb0a51492e31c867ea48f11f41f5847a9ddf18dc22c8eeea17f42fc8475243a22619f291fc45924911ec629787b08b9b490c22b85cd125e487c9238923247e16dc924c6671e9e40a2923d2430c3a173476f892ea48b0a8c31f86a4a487173449786410d12490c49284590b9a24bc90f85a10bda179c491892b0a5e18ec92282a10f721dd481452458c82198c31552438b9a24bc90f924309ca13bc2798927124623ac91f9091886e0ed42eb85b70cce1f3c3e387d10eb23e9c34c840321221352921c5cd22c224ba920c027041148fe7ed892ca47b056409d522f88963b42907c3790c96128a808c6a1202117362e68927142f48bc49685b70baa285a7b5c42f0ae217e250bd22f125a487c48e86391ed5173690785d50cfa) (ReplayFast.packedGroup 6 0x89c9bc531b81164c6a966c0d7259947de1c491f6825f019409754498c6e50322aec6350ab945d62e09174a027011c809526383ae498a87dc61f21f540de2e0917503d240da9ffc2a727fe40e27adc2431eb640e24d4c30f135148861219220a793191c9e4544786062412a22c30f05d9510e2e493c49e1f031478754418bae10dc2fc543f8ba617e2a1ec30d14314f3e32493cea0730a9c81c543b867a0d8293fc71f1f1a49faa1cc6c30dcd50de218844b1d6950d6309908ca86710dc2ff5431887216e42ff542f8baa17e2212c99912fa109447f5023828e408aa16c5a507ed50ae278920e899f184c2679429848216ec3c65427895e11e2a12c43708722b32a11c3a508fd4f4e9e9940ca8430d1c23f4425884a261aa0fc3990d414e2e0e3938aa83b3f543f087250ef2116433f858b09ad506e253864b1e8550667a1847ca82f12ec29254158c26135aa09c241282550362f0867ea8170a9c18885890cd2502ca0654138baa3c2a8e3c52f238e4112a08c5ad0515503e149890ea81b1624889540b8f8e16347868fd0a46f17ac91b53138baa4c4aa04c2371e7d501e039829ea28f14b48a38f78a80b058c0e654038092011c0d4540184823c2a9ffc1fb0e421c34165442589e20314212510d876217e488683fea7fb3e3481441bb80ea02f486741b9837201540dd46178bba185a6f0d1fb027910962f8917706f23c3c6f08425076e0a2c9fdc3ab23d14fe6142822f219d4fde0ac8138a4ff49fc17651678f9a1f1c3dc8fa722cd4fd612083c187620f029f9c5ed09ea1a329f8cf1f08a311447c053ef8baa3e0204dc09b02fd4f5e33e87db27ae1f629f6c5b5052645d4379c6f320b94fae04792fc8f1f07a48ba878f057d46b618a85e3048646b29f4c2930bf54f9e7868788a7cb17941d8879ea7770ed49dd53e38d121a2c2f684f8a7c33ffc096455d8bb615729efc5b50f194aae11592aaa7bb03a406447658c9218aa389c7130ec94e060aa9380a7b70de432585e91c094f660fd855ca7af1ee47c69166a7ab37ac6c581831b754f4e228902888db11b476453d187421292233c4a7094a119c1be53ab8a5e0ed49d553cf89e61a2a9e6c3b707e53d5e27a8f56a797026c9d4437786ee38129e4c5e70ad14f1e32485ef09e61a3a9e2c03d0076154a9e1c64909454f0629785dd076a1e329dfc6430ad14ef630f865aa77717943c653b9809601342b753b783fa1bac36843d187660f423c9c1fb0f254ed605a93b3a00606da943c08501b64a1a9d1c52f27451a563768694a07700a4015903aa76310cc1e653af817a03ea9d6c52f0bba1e329d5c5dd0f3d0d56015835527114e962eb93a48e0f1d4438353a9a38a05fa9d3c72b0da54e9621985f8a74718ec3dc53a18df61df413b85fb03f2452a9cfc5e70c8e15aa3cdc3650f361ec21e2c3c50bfd4e7621f83b707e94e6e1d883d28783171c3c6433f867e0f029ccc0f101594e5e2cb85a507dd4e562ec85faa72715e49c8c6430ad53e2e0128f8a86ef01341bb802ca71f15cc58050af850e0a142f890aea1e3169c2d585af21e1077e2f5820703be48d42b5538d85524dfc17e46178c7e14bc1b292dd0c2e0b243b1848ca71713ac06281aca713154c6f981ee9f1f3e0422c8f8ea70f023c05553859c1e096c64353838ae217ea9c0c105026d3c862248f20a3eb47d49bfc023004e05e29b7c30126dd1e1e2da85730f0e4df2905c307047e0a4c77d905d22e71be43e95113a22619fa7e9c63d03f63f4c9be4fcda4163f348b9537d8ae641129bdc1c70661488e152830124454dbe152824105ce1c8c39086f50e0618c40f4905d05760a44168832ca5bb14bc96e5215847648528eac18123a9478e07991e2a39f14cc8e7437389e20dca342c52f0d093ff62978ffca0e316dc83853138b6e4dba000c38b00014c161c89304a55f052495752d9829a4c4a34fc38725b10b560a282d488db086c34f4003808a000a231c46d08c5044630f8110a0df013483747a18b721e827a8c3b31ea11f0601d87c09e1718e4785434d87160d329bcc15305ad4d561cc9354851b063c146501f8206407a98dc0d926354b3604592cca3ef03648fb412f80da04ba8f7c14323dd454e0829152a45b17849165371854e4dc2925c5e7249546960ac91a4823f052c08f4fed80923fb2133c14b04cd4c8606c9320a59f036496752c787264b1a960c14725814dde0cd92bea55703ac95553758292046a8dbc0d3236d404e11d901288570e2c21551f3843647ca0f5c21f03d5071627581c4a6bf0e849af43df87560f7a207c3a1081d4c0e1179302a56b069495a47b18bba1ec28dec39d237946ce06991b2a34303648d04cb781ca32da203c635080d1e9e0a087a68f4b18d43d2491f8b9a247a24dc03f09354a460739290a2170e6c8854341873a0d027a3c1d31e8d3d0e1cd8f4283e300ec0f853738be20314147537184820c44173524b8c8e3812838d07124954dbe889924aa577053495d536d88a219fa2c4c5850b1246b27f2c2371fc90d360a38339090a0d3492dd25b09694dae07980aca6d30e742068380a34b191409c4001808a12148d2800300021b44095536780fa01ec104802702714d9602081470d414d8e78481f2a6c3136427e535f8aca0df29aec0ed082a4d6e0d290aea6b312fc25253578be2109a9aac22726a7)) (q (ReplayFast.packedGroup 6 0x4bc0e6813306e611d4836412f82ca04baa76c0ef29da30caa79c48516ed53c630d85a129df1a2427b43598c4a0d6423d815d25ce0482a76c3eb015953ae16192f2a97b14c429a83a3297953a660f83fd1825468e31691a2a2f3055c8bc51378a6214d404783eb226e4bfaa3fc049021a51faa73c513033603dc0b281cca9cb03bc0e654e381ea186c11c902500ca0734195946aa48f18942988535074e491aa70c15d0336424aa6fc1970399537686a946a90d30b244345165808e459238cc327297d1bae2cc867283fb051416281fd05ae1bac38c54db8c36189427e84f7034e12a2a6cc0f307ca02b291cc5330a6a48e2a6bc0e9039951fe29b8535006e51fa7cdc22b04fe3e6aa6ac0c7004204d2a0ec08d20f907f610c82c503f9302e2d085ab14eb011c025828e948b29145fa94d518160b04299853714ea2914a0e8c3d24fb16842d5927d29460a1aa6ad4d50a6614dca6b8211148e2892a6bca450c3616842d5828724fa195aa6aca452947186c29885332946195aa69c5330a6e08ac10654c782de2402a0eca450c3615c432b527d8a6614dc5e8c22f04192bee36e81b494eb08445e84a4595f630f453a85310b32291477a927d0b56189c29982f5298e0c0ca0e8ac8a98f2fec522cafb187a52e4a688325148a291e5e894c7181529162988533148e15cc52254d18b4216ac1928286a99f131483154cd89ce454aa61d4c3173546768ce8399072e30628ced19d185549c6298853524e1532661085571795530e5c8855717495186a308c3c9dff16f43168eff1ef152e6299853724b1529e24286a2a8c32f442ab8c16a4fb14c4299938ea4d330f4606853b177d497e5ad928b17152bee57d927d24d252bc11d925f1f7218942d5862728c20c2c17e8f372055518657d85991ea549f693e9269295e08ec92f8fb915f6166477a946117f614c4a5c54618c4a16ac31382fb1e7240aaa1ed43d14bd2bee2d094a70b5614cc29b823b041a0a1ca308aa70a622bdc2b882d10c4e16641928a731dea0bd450482a30c622beca619036a8c314cc29894612991531e1378be4a94f49f4a53927d0a6614dc11d820d0a6253345e88bbf03f6531c52254cd8a622aac93e8a57177e07a44f454a78a6214cc57e8a77294e282aa65c5310a664352a64d27d0ca616ac31385310b3249cc1938ef505ea2feca5cd4b9177d531e50c81e91399405ea6390171419531e4b2830513394f9e8ba93e724452ede97180a6976b2edc58683c9176953162d485310b3214d45a683f506c152e6a6194b914f1530e80b8307060a297a923d24706c15306117820aa97f186c32c54bd87c20d82a5dc63b21d94e3e9c78afea9732bfc0f48a0c94eb14c42998a748ab718ec2ad4a7594ea15cc53b54b78ba6175c5724b6b960e2db41e48b6aa96b2efc5f28257164552ce5df8bf505662d6aa58c22f1f3552be2988533295b01dc03a8582a95710e4504547b8a6614d4a3d54a98bee2f92a53c1e9177d52960039374a94719641d6907e97d304345f454a18cb22f3e1d68582966f2cdc5e7549f8752114a9f6c23f27d95276272868aa937036ca4cc14903693f9e1d48fe6a92f16dc7c9455d9f8a3e1c2ae549583363b62a49c23f0ae64fb276acded1daa140c76754919cd2385c12b8c8ca91f12f432a548d88121e5c3d853af83864ebaa45c4371da148b61d8922ca8eb3e347db541d8ae625829ffc5e70c8e4ee2639c39f214e124c38bc02906f51b966398c7903db08b4104411d82960b6438b86c10dca047400681eca7bf09f404c53b581064ed2991c04d264540861da8fb5204210b29ddc15925853f463ec871f0fb61c0c3ee86f5205a170412082a5060218c40f491751fa2097c15d9475057e150c1c982251e8949fe30993ba84ef177c13b47d58bc61f527e1c309220910161878fc285db0ed47db9097080905f622c941d24fe0bb43ec817ca4730e741bf4f5f854a18bc38e442d8c763d7a1dfc63d27fd030e1df80c3085946ae29693de87ab1f1c33643cf87aa161c1e743d18b860f423eac7d52472182c8d552398cfe18143ea50358c7248e213bc30d207207ec81a8276a91316dc7e654878552093417e54859aea062467754839f4e3b8c26a84d30b165206307867e9ebf17747af547f811e00b2a3ec1ab012a06ba30ac16f22de1854269547b87420df28d1c5bd23463de2a3cce630a7637fa99ec199267951de1b193c8a8eb099406e825ea2433e9c8905473863e0c6c477547184864eea8d7c5e1076246ba789c2a71e263f42341c5d50d05122615381250c7e12223cdc63b0f35502e31c940a8f7f3e9c78687bea8df0c6c541503da07a1afa9b6d36d1e3d51b6276868a947b175c2ec8a3ca8d7131432c5427873e0dfa8a6c6450cb543fea138504a137170c3078605213642327c2c6051f551dce3b98f85229a1a0c3bc86050b0a43fa97ac3ab25e951a61d98f8e9f9310dc2db85051f92199aa33c4ed22bd51961da85e11f1d518e3e38ee31f5551861d590d4a8bf1a5c336545da3b611c41fc4fe388c23f8aa2dc423084e031427d54598456076413d8208a3c31b3c37491e0a8af020c0595455827604d432291faa8a7057479c545185560bf2a27c6c502393b967729044a89b00840398120a1db423c22c90eca25f0924897544b81fe47b21aac5cb06a94e36126938ca6f3) (ReplayFast.packedGroup 6 0x66c17e82290c4a186c0cf84a9015e00f431086a920da01a4033881f1002302c40887f10ff20d941868bfe8d531894114847b0c3614c429a83eb248e21341b042298a660fec7a194e90a2a12f4a78405b981a016c3129271045211ea347cb430fed08a61d180f707f6147c229405b981a52f429983fb1e8602bc01e815d00b601240828b0520cd016e60685310a6a0e8c1b083c3297a03dc1fd805b0d5a4cac1148b1e80b7303423a853307f63d0c1d194bd007a1a3c6098b1f00b630a2347c3a301ee08a628b8452823f145ca70405b81a600bc802815d01ee00fc05785a10b560e2c02d9365174a2da45f88f3b16c22d8c0e8811f175a08ec1448b6700fe095c1388846823f2d8c3748b7523e609c413a8b3680b7016c1c594f3096902de29983fb1e8600f4298853517360ff45ce8ba3074649c4a5e836116160f0c99586ad0d86401405b8475173e0e2c08f8b5f090a051c25a411f815e012408290670346454a05bc61b0b4218945a0847b0dce144c5af849129dd027e60680b7013e2e6c08f85310a6a0e6c1b085331dda3d0c05785a10b5210a424e8b5f04520fac5d04229878616a42cc8b0b07ea4cac23b86ad28722d0208fcb9b0a663d0c2068ba2813f303429885990a6614d408f83a324e203dca5e83610786027c58c91b703022f4c9ce8bc512f625e42b98c14813f14c429a83a306c214cc7a1843f1dda52f407b9271015e2f4c04f8197097a4a0208fcc0d0a66047c1d382291dda532c82b4229815e16842d48531084e25e42d485a1015e109c606811f074e186c11494cb1fe230341d3880b0ae2105ca6294b4845302bc2d085ab047208bc5eb8bc7051209c4491411f815e16842d4811f084e3054298853312f615cc4bc41e58d5e028a08fc5a10b5214cc7a1842924ee418a05bcc0d03ca1cbc05b8c230a6214d41d1836107861adc99591b70d5a1aa436186b5236608a43478b11166e2f545a78bed2352047c5d94b118c36168418f868914891a3e35b85310a6a0e8c1b083c326561aa435a91b3236e060407b92710c361684588831f148a1a3c28b8bd2962308a45888bed166f0cac5ea4b1188ea1adc298853507460d841e1932b236e060435680d3005e0d8c01e8b111fda2d2a588c03f04262e9460242298d6e14c429a83a306c20f0c99586a90d6a46cc13486ad0d8646dc0c08ffb01a600bc01f80af0a6614dc1388b11166e082c116822904262fcc5de8ba5023e30ac23a8b58962303dc93883630c4a0e34112869d1622046423d851f17a52c46a5e803d0a6614dc59e8b110092419c0828211168d2c46588847516970e8c94085310a6a0d84a5e80f724e216645e9939d0a2e2f7259ec13f0a6214d41d18361297a03dc9388599201a2c4423a8bd3273a145c6184b118a6614dc5a38b3d041608b40a28b4a960b45e407b861b0c4a11d4251851729bd04be0a0944a816f0d8c1d380b701a6035c09794bd175a2c4205bc5310a6a0e9c1b083c306c602dc35686b9265604bc93880f7297a2eb45e28b11160a02e40c08bd2960b09a413894b1161d04be2988535074e0d8405785a10b5204ba05bc5310a6a0e9c1b083c306c602bc2d085a9016e06048db86b7025f109c58d83eb025e202c20b8239045e2f045ed827117951adea5e8b22816f0e9c1b180af172a2eec05b8083178249c407b8bc517a502de057836317762e542988535074e0d841e1803f016e1adc7fd80a5178252f43618531074e14cc2c190d5042608d45898b0d0066047c5d28b0508ea2c725e9c12f03992f1630d85310a66147c86a8658978314c429a83a706c216842d485ab084e2c6c1f5880b025e248ca54841697770e9c01e94e2972b0e9c5ca8bad8a6214cc83f4b95972a09a4a588bc104e62f125cac6c304e22e525d2c38b26a52e5629883a70c3614cc2c190d520fe08d45e98bad023e2d2423a86588e5f14c42998535173a0e8c93894bd06c22c2c1e1802f0106034c05291b70d5a1aa40c086b5016e09a439794b1172209c483f8b928e5f1b0c397803f174a0e345dd8b9f08ea2d043738b5f29da2e540a582270d4153b6a5c8ba5071a0d8ca61836d090648f25ddc38d007e1894257935508f62e545f88b8f04424d948a98b5e83cb0d8c05785a10b5210bc21381e5181a2e84298853512f22eec2b883a7169a52d68d1897c977714cc4bd853112f215cc5d241e5981a53b460685a906c61684057842f084e186c0f28bbb08e230c40cd85110d1213f2618c61b0c4a128c8bc8bdd96e625d25ddc53312f614c44bc85a90b3214d41fa8361074e15cc61841e58b520d8c2d080af085e109c606880b007a166483394fb03ca0fd4a7b41e5981a0d8c2d485a1015e10bc213880b007a419ca7d861b0c4a189c310906d121a03f406c803f08e2079458e8c2902ae14c429b819f06b2144489d80f503e62f7412b8bb883cb055c48685310a6e07940cf83590a2244ec07a81f329690796486853112f214dc5ab92c9042607940f98bbaa9f70d8c30d862508ea0414254897508ee309c2428b70a9f30c1433454f78c4a14c429a8361074a11eaa54c22f051130f661e94a9184553d630d83738b421a221acc511263104be298853500f601e4039816506b20d8204fc5ab0b52027c01e861b0c4a189c31085310b3214cc29b8535009a0e6c776906706c20fd421f8441081a)))) (q (q (q (ReplayFast.packedGroup 6 0x1d14006820096332c3c289832b16bd2c3e2598b090c362d1c32d4b038c36189458184a8896712cc5914b099646037c61184a701a20ea45848452961b06840e64b0996122c8c06e80d3165a10545f04b098a3e0cac583cb470c36195a28fc513174d129e5918513094e12cc28f8519174112ce06f8c22894f2c8c06f861b0c4a12cc25484a709c62d2c61144b39646144c5838b09161a12cc5af851d16e12c365cf851d184d12ce28080dd01a6144c02a805900062c345948b9317362d1c7cd8339090a530c1b5873d0ece12ca586c51d18652c2659180df0a262e7460d8511183d2c1e59180d301be14cc29a923907062ccc20f8c1e96070e7494049bb82ba073246fc15d257d144e02c80d10006036c06a8b3d16724a5c5818b471f362c845878b5116320ce42ab88df160e26ec58481030306144c1b586d52505144e5a88b19090a2c7c58e84150a26527a4ddd35d163d237e06d8b39167a4a5c5a38b2101aa2c0c7cd8b0f16a22c642ab88df008e2fa44dd48df800614c4299803b11be14ec58649bb81b62ce45848b3d23522ce406d8b3d01aa2c0c7cd8b0f161a000c94b8b47164214ec5a88b190aae14c42998b17030e26ec0d38b1e96930b8c4a24b3981aa2d2459c4b5188222d2a0bec639054e05f25a5c5330a6a4c2a5a4d41d16792d1e1d58bac96830ce41b34b3fa76e049a59ec0e117c9000e606800308e230ca592cffb0d822c9258dc0db25aa2c4e8c192f6962304040c292ae83e707cc373462187123ec21b0c38d1f6107ce36092ec8007303400183a70a6214cc86a94be80b73c1c95240038006084c5a085310a6e07cca5c8baa80073034619847700062d5402d92a116820d845888c0d186649c460c80e3233a2d0c5c28621226e2c72310c00300b630346199271233a4a845aa8c1901c62d041b08b1100621a743608c2b1822475c370862123de4dd40db8b6f01fa1db60c090dc86c3188402d8c0d186649c40018c1901c62d04168919d0a6214cc29a8f4307360fec1b0847709b20f0c1f592a1087a2c4c3ae88150d4118866068c3324e2016c0d9927280073034619927100b61db402d80030a062d046068c3324e2467458d8b1102a2188401880610ede2cf425a4b25a94a0292310c05b00063034619927108ee4a321fac69d1ff64bda001cb41181a30cc938919d1636016c00183c307ea18845924b27830248f2592cb1102a20b445898fea8c4330cc6069271233a2d0458d85350a62000c1e1847707ea18841b0807b00ee2c4402d8151226e462c054802101022c940188b430d421a8c5bf8b270d72120c24292cf16ba060409b4b2582a22d4459f8b25160a1dac35c46219622016c0a88c0d24e22cf45a980310d450fd6606927100b618848c5929680073034619927100b61db46198c0d24e246745a083f51636000c588805b02a20b445a38b4b16262c8c34e8ffb25ee2d2423b8b50969349c423b83fb16a62cfc1fe85f7164a2d5c5a48b4f81d64d6a5a5cc0d24e211dc1f58b5316a20ff48c58b24968f30cc6069271233a2d0458d8b1100b605440188fea962700cc0178b12962352e4361400380b60544606927100062c4459e843d0ed61d7259ec48300b605446069271181e01142428c1f16da05649618b81168611dc5a94b11981a49c402d876d81a2188494b808d25fd000e0a884b30ece1cf400180e301c218846078bdb06da3e6ca64400389661db45888003181d2c6e6068c3324e2016c29885330a6a3d0c1cd8eed07f60d8424183c307d6136458d9297168d2c6e6198c0d0a6214d41cd836107d611dc938805b251e140c9468b3d16352d1e0a884b316221dbc58d802f102a01821fac05b02a2303461992710a6214cc29a8c212526038c1fa8f4307363bb41fd836109060f0c58843f580b605446068c3324e24a4c5a38b211842038c8ce8c15008a00bc35086e1036e060434e86c1168211dc3518b5909060fd49ba815901fa04da5a3cc15008a016c6068c3324e23084071929302a2467423b8b5900621a8c34e83f50d8251fc96a8b88968704048f64b418c36196a59ec05b181a14cc776849d23de2db259bc23b1f712c4e5868bf116251e3e318878e96230e5421e8fe909652c160c29320908f060c04f472f82a2050c5b746c3808a010c5e346b7830a4ecc78a462181c64a9a1facc2b1f06305204fc1032045016e02d809f174d08a611d8f3e813f30341fa82290c3616843128b3901d230e40d0809f039a107c0ab84a90d1213ea1facc330a2230e2114c47508e253dc1fa82290a3e2cd45e981a1185d0fd62d4859901ee494a05bc5370a6a011c04680b6845311c423a94f7007a16842d485990a6614dc29a83f50452145425d8eed08462ce4023808d236202de05b802c845303bc0b285370a6a2ce4023808d005a073405bc6250c4e06740cc8116813f0684074861b0a663d0c0668f1b29b5016e606809f016e14cc60683fb1e86186c2d085a90c4a14c42cc853500b653a4114847502ba11dc310836107ea03bc35b9319095253ba35bc6210c3614c429994dd299d18861d3861b109908a629983fb1e8653a4312822908f6144431094f509f91aa617a817a8c4314cc1fd8f4329d202bc01e861b0c4a189c310819f03361b0c35486b700ca41b2361c61b0c4a189c310806301de41b235bc5ab0c4e14cc1fd8f4329d2) (ReplayFast.packedGroup 6 0xec4038882b0786113c00c8039007600f4219826d080209ac11f86e51cc234b46fd8bd9056a0f043e782b684d70054135885e856f00ec035807110560f0c2278dfb003200e469682b717b2005401e83cb0d523ba43d5866911c62c242fe46e5807609cc12b8e0a88030a5401c8037002e00ec6298c6d18ea0acc13886e484db01ac14a806f053e17941d8807110560f0c22780130196006400a8039006e00ec01e8cf91892331464d8cd908060f2c12b82b5056e1d543e4885e84d716e400c862f0cce10cc2dc85e5076201ac038882b0786113c3f58013052a032c00b806f0f9e1f1c3ac877d0bfe17e42b8826d08022cc41b193e5279209ac1058ccc84db10cc2dc8295002e01bc136827127ca08245e4482ba1921faa40dc5b700db0c347e6401980da2264035801900e2206c415888b1092222441a8f571fbe114c442837b112210dc1b28ec4906b20ac40d806d11323b7c41a8013052a01ac063888b10c601c442048499056222c14a886300da2264035801300e24f3c34380c7106a21062299337110920ae40d829510c601b444c806b0026005c037908b28da032c44284bb106a082c44880b110fe07ec66a481b80da190444c44bb852a005c00c807109751f1691181e91e1a1f123fece5918ee096c6ff47f5848609da3f8c63122d500563f586411fb6510c32f8015002e01bc0388fdf0d12160c2cb85a10caa19cc156846b0c551fae036882a8c8f07ec21644bb8bce191c89184e506f63812036c7eb00da1fd440d84bb0ffa08fc2e081e910ee1fc240dc29310911fd63fa806b052a01bc14f84bb007200ec40d8dff1a620ad472c83091096397a40dc4bb0ffa01ac14a806f053e00ec7a647fda886206a25dc4bb0ffa0a54035803b00de0a7c6ff44bb8976210403647fd897601b43fe88418526217a3fec4bb112a12ec42f84bb00da178c14a806b006e00f4037823f0b7607a414f88e31cc631dc5f187fd10821eac46083c71dd11ff601d803d278a15442d993828fe300ec7048309288601b42f1881b0ffa0c541528fcf0fe218cc3e24877806e00ec83c485184b231ba3f8c2a5235901b614a806d00d601bc03887f08fab0c543ea44bb90a212ec3e38ee311b63eaa428c4bb0f8e3b8c9f78fa1114600e401e92b2897712ec2db85d5007648347bc862f10b61f743be88511dfa223a428c295007600f443788bb0aa215c49f4885090b73e1490644bb8976175442d93ef052a00e401e92b310ed216e21c85b7052a00ec01e87dd0fb21df434b85f90bfe2cd42b8855110f20a4c42d44bb8976175401c803d256651a4469480588723b3a25dd03f0976136440244bb96321754a3484bb214618bc4444b198f8e3b8c25d85d5052a51a443bc8771f42228a46dc295007200f431b92b310ed235e31b92428fab090c3ea48af85462c3a455cfab114f3d9490648578baa0c748384841807600f42e58552904717542fd480f9df6409c77842978c6243b214ac039007a203c9598297052a510c46b9095165a22ea14bc03d00724acc58c803b114e228c77e8822852b01b401e80392566203c58c806b007601bc038829511b6238c2a885530ae215e42cb859f0b663c9c2ea8287052217ec3d48ee31f010a56407829510b62c642ea803d00724acc01d8efd10ae51a442842958b8a01b400a803d00724acc09c880f1632006401d80710baa22ac457888f0aa215e42b8837f052a17ec3d48ee310810a5601c8037007600f414a829704aa09646348c55189a31ac1c3812f808204ba457cb190baa1714036806b007600f40378071111e15442bc85530ae23c9c2cb859f115e17ec1488286915f517c3d548ab963217542e28639113b0c1c99f480f915e203c58c803d00724acc4518f7911564254411cb291139203e5a587d91f1a3de44119095007a00e49598805211e203a5a5cf7f16312cd631690a2915f2c6459a863928c52106036806b00de01c47938b190c7219f47e288410bc2232a420cb191fba1e147e28841115e2cf61249372967312bc32a4b35807a00e495987c71dc62c649f788a2966718e478944bb807200f423084bb08f92cb658c8b298baa51a2590c041216d2c7e01b803d192a3b0c1e48ed2963b49847784b199e4620aa587c52d200d2c262b88550960f11649154b0388b216dc915479f890a1cfa30acfcb0b2618523a2c18f1aa91bce6cb8cb91aa11bbe2e290468d5314b43cf86ef20b9147e8ba83010de5144e1cd943a896700bc01f928883d707ac8dc8266853309c414c44a78306050c94242019ffe06d205bc6391289016631e91c680af3e4c4ac400d80ae00348fc936b07ca016402b8b07001a015c9b583e523f2147c195805997be035c59a40578a3e003425384b300b2080401b86250b56189c02b80b7022e0c9c35444b380060d1c2d4859907de462c60d80d916690166253851f001a00dc0688003068e189423e81650a36073405b94a300b1129e28f800d01a24c1c72b42018656016694e8b2d01b22f6a02bc0370a6e14d48b2400d9646129c584800d01ba034c59685131726034402a815d039a06845f0405580060d1c312847c801b144c587800d29a60cac5af8b9105922e62006cb0f1646034c289800d1f360cac594400d961e12cc5a38b09160648e4289805500b2015c0018b1906562e7c5c894c317360ce4242836b261a)) (q (ReplayFast.packedGroup 6 0x229c1b1874309c613ac46a883f08b2456c151888c8e87131441588d5211e438445c4617858e20743a18616914f176c31a803300621c0c7b185590ae219741688bd31119185e45388a5111a18bc1518b4511aa11648a786170fb651225a2c5db0c6a00cc018905709760b442b882bd1fde1562453c03500060d8c1b288d5097e191482b8461097620ac16e84a909ce04d4a2a9153004e48545a24743903a176c31a802f006a1d0c1b2907b0fba1d3c3cc85590ae2229c7fb889b0b864e6a453c81d0e860d942ed863520f61f743cc85590ae21f6c38187590d5200cc01884c51fee197416888810c5e2f4a406c62f217d096618d82588f230a448394743901a12fc32286550ae216dc2ed8fc50fba229c3be862f0bf210cc85a88808e13170c1d98459178a1506017803522fd0b1e40e84dd179222a45ea8f2311ce16d42a087890e8618d47c487910e123b8c2ed867f006600c416382c1112618c415e4bd590f616d42a087890e864df44544bd385460af25e5c2dd05b62e6c5d5852a979300cc01a8efe89bb137426d90f51031137626e8bc90b7e17044274bc9805e00d45e4917f0e9a1cec2a04bc989ba200a2a0c033006a15cc2a04bc788720f3a5e2d1090e91150e2de9041204e00cc01a862d0a85006600c8264978346940ac916d02712ef6081819102e12c7e1398b1e977703842534bb3841e084403e802b06f91d5e31d83650bba0ed422c875707fd004e0098fe6975b004c991437780260dda5d5c0131e412e960098fe4813b004c04e4ba3802644aa5d0c01321552e6e00990d68997004c2654b99802640925cac0131ff11e8e00987a28957004c2554b9380263cea5c4c0131e6100b6009802c80ff004c03f4b858cc605ea5c0c147294d10b648689150f3623a212cc1fb0859095612c825518812dfe64082571c112dd6312942100051d963308764885b10b47c3944896e3083c89e822f0cb92dbe312861d0c4637825b6c01307523f5a5b4d085032a06346ab4b67828a049a5b0c19b1f151886022862091130b244444b2581b62c92253c103094d2d760228ba483fb08640fe4b5986063d7a5abc63726d92d5631691468f1f17043c74aa98b5a2aa2061c4f101851aa621986a896a7198c897451f8482147a5a8c5c529f12d2e0ab931886b3055c1ac4b41853a4eba3cdc5dd0f350efe18683be966b05048ae40c981da0322598c387168101be1cf806e965b08549944b1f81aa3c5258cc649293928f62ea8a3c962f034ca2b4b098082363a55dc19924a1077e12381de9553167c87848e38906475246dc631206d234e18f8cf28003051c000469f806a1a7a467c5b92761232e00983ad04723fe2083c1071f791886071862091930f243f548c1918219d44af893303d2383c462c1f7046608c419648c19d2619d488081f51c1e4e1412a8e5f26a222f617c859f1de922ee1838942912b118444a48a39b1a063c681468182de1a047e5489988c212f423d46fd8b2e16742134299842e1bf414c4895809a012425e8645095122466828fad1b1d223e8479097081107ae0e881ea9117108420d85b0911309bc10b91e0910b12448a1487f806203840c38fb2893f056409a813b093e47ea43cc003162e0f246014877811a4bf2439c0131e3121be00992f490c7010c34a81fe87eb00bc1fa46b7830604a21b3c0d50d6d002e35d8741016a002c1b3485f802608b40ac94b928aa012c0d6885f041208347a4864323f604e424e84990c5648dc156857b0492455a42fd4b902b2009c0ed91a50272126431548558b6a16dc554484b82960acc1694849871e00d4071814f0d39032620880c8908b049c9d383209083107c8d848358ce241a2415c4610c8a40ba3cbc559095b1e5c1ff43bd8026187432a93430476449a061c0130be2192c1bc856f1e1e030c10383bd20d604cc25647eb81b64bda372c5d70efa1d64219910c8d530ec42eb83fe825b086416282d7256204b2337c27304e238d2334ccdb199e09bc678455183f638ca25dc645291d124e2dd823f0526097a200c025005205fa1fcc0ed23950f2e1c883488783051c09442b7887210cc55d42958ae215cc32a864312c109ae009807f1fca08e432b40cb802603e404e8fe50cad01c60098049200101be24990a700520dfa035c2c3254900f667e82751c8100ee8ca9399066100e601780db25c100de182866c80331bd43e7866c802f3f7c2c140158072341a009c015052a01ac00b8019002600dc4374017807600f42a8401380d6005c03782950fd63f7c1058039002501ae3f58fdf002e00f403780710782160a01ccebd04ea393a00cc7eb1fbe005400c8037806e1faa00cc8bd0ae622ea009c01300d60a5441580cb19ea005c03782950fd63f7c105801300d620ac0658019007200ec6698cc9193e09bc15a82b319be33b41928ce8806f20ac0358037007a01c48af90770b2e16941fc83f70a1e114a00ac82b04d6005421c88c50fd612ec15b87eb002e00f41e0c64120864e2215bc82b04d6232c03580710786113c0378583119215cc58f4015905609ac42a882b052a09ac43985d9002a233c2e180190c5e01ac03883c3089e00dc01e806f047e0c1c149829f18ea39845ec83c70cdd09ae035807110560f0c2278295006e00ec037826b08660a7ca48884484db170c903426b80d60a54037829f0bca) (ReplayFast.packedGroup 6 0x25543f183091dea167c2cb86791fb60a8c88283f110c227e4504843922020bd417c84670c3e18a415589cd0f0e153c866861702ea00b41a888730386381c19887e9141641fc0fd85731c891fa6702856b0a26194c23e461785a218a430f8a450cbe268c7c583191fa6282c2ac856b0ca643ea1f8c3091dea167c88082f50c3e119c3c382ab0c521f8c2cb86771fb60fc4012801b0a9e185c5d88b4d074e19523c3c7e904110fc67ed882f08ce0c2477a859f05ea0aac314861f22021f8c2cb86790cee3f6c01683f10a9f153c19643f185b643341a886170a2611c41f886548c2f43340f4863108fa194c2b585cd0f0e266a233c3091dea167c17a82ab0c52187c17c91010b2e200c0ba8467050e0a3c023802d0a9e158c866835186a2131c23e446786123bd42cf82f50c3e012c23387e91dcd119e1848ef50b3e0bd430f85590c2e158c233887290073bd42cf8597209605e404a828b051e0a6c2b1855904191f96321902d22ea452c3f287e9845a08bc32b47e5a20208223f1cfdb132d1ece2dd823f0bb20a4c2ff87ab1f1a505477447a180f644ca3aec5b9087250fa3a8d42308f51d36a1e831106362842253c0db094d1c2644492d08e0f00bc06e8fb08e0b03a495a43c58b721df41e2878c8e0314bc1b287a08d674be41e486b285d30904a14872305d11bfe298862a8def3e742a046f1842e478435c80b3000e002459f46a5833e4e0234ac0d327662c5a342c6390c8a12f482b846109760b442b882cd02461a1230bc6430cae0cbc196857d0af62e622c6c64305a20b7416d82cb03f215bc2b5828f050e03ac5c4457f8c8615e432b4411873a10449134563853a21cc2a745598c8615ec426454f8cae1964465832e8a87321412d8e0c8a831f7c34144dd83860cca234c643223d119e0e18330887b010c34a8b2c880f158c79443d38386070403f42c785264e52132c121004e07ba00cc051058e0bfc00c826510410f3e2e5948706b70d7c9c442658a8609942e287e884cb099440188191026172c90e8035000600cc33687cf0dea1df4a2087e91012124c1db8b530b99006640e82c705fe208400c87e8857b16dc8cb93ee803300642c68241047e21ac79188b30c6a3db200cc5c5005e00cc00c4265805e00cc01a85c30cda1f3c3a786f507a6164c13282bd10b10b1e184909505fe1fec0178033006a200c3f483b30b8e090413286f707a50af60178035178d097626282598c82196205ec3a3089d014640e84dd00a202f44738f230c82519c43d8843098a195432c88930ae20b4445483190ab102f6262881d09ba014416388e1057a23642ed863504ba197445482d111260a8c233881d09ba014416388e104ba197416e88a9057a23643f18843038a233412c887b06b621cc5d080bd16760a14794854e86b7238401a835b117e0ae67db82618eee1d3c46741c5838e13ac0e2843d0a51097615e88d90bb600bc01985710afe160415c86590c3e22a41308843038e0f3c46687b10f2a1bc48248291065e217417f825c879f071c017803509d614a4217843f117e0f3c2dc875108d109862ed87e3005e00cc18e8f170fba1bd43cc84070f6241140fc88cd10f615040e48333052221742dd825d04c20bfc8658241116115062f8807f1742111406082890b5e3ff215cc5db0c6a1f8c16882dd10e6224c45482a30572210c233c31d024a402478b42b985461f8c0198031038a23343d882590f2a21ec3808ba105710af62ed87e3097e19148188659112615c42bf858105a20b744398b9b11520af4421831d22b20a8c31a870d059a048c2308684857b0a8c3f18033006a00c427381c50a5223345d5809d117e233c3a6870305730ae417f937a80a30b1c40e803500a2119c0e3946711ca1f9415e85810a82237425f864509ce196444b80530a520b7446888ad17560a8c46187090e0e233a2a0c2bd0ae2519c2a088d10f6251d43ca4541a8ce0af426285b70ae215fc3f281c70ba613ac2a081c50a521d44439842f08d31ecc2fe829120910af6a33852f115a18f481888dd215a519c019803105a2225c31782a3057a1bfc22c86a488cf207423390d111ca11a481888dc88d316dc4568617098a3fdc32e88c30e121c143a787590a8223441b286a888cf20742b8846711ca20fc27488c7163211a2233c46710511c26019803105a2225c31782bc8a831dc42a088c28c2f0a8c44b44678afe15c440e85d3006a000c27484670c2e20ec2628f2310e2190432c82d1113e0c6438446178c823c8c2b884c50cb2185c41e8837106220cc31d836503f611643a1c62f05464b7230bc2d10e861e6c45083190c2d1d0e3cd88748e13227c2ac88828c2f2284443855985464542233c64109d2198425f84e508ce4144a2a44698f36235221ec44310e5014e25f86450caa19642bf858105ba014c02688811711014e32284bf26b211a40e2807080a3207416386170e8618d4280804f00a2014c01a85591eee22d42db8fab0fba1df43848571285e10f43ae9005097213141af8ec08e1318d47bb8ff71169156640e82c70c2e1d0c31a87710e12156425d8f77116d15663b887090ae21562440cb9b21b515662ed86351f561f747ba8799116e1564271836310551c2622c87090c6a226c440862f05464e8c3ed8faa8e87231c3a1862f11191d0e31a88a5098a3eac3ec8f8d0fb6))) (q (q (ReplayFast.packedGroup 6 0x3ce412a82db06623bd42cf85990cee197ca2a817b22020bd430f82ab10a2146c28881cb02f2195404a92e30af62cec105883e90a33bd42cf859720ee0cc419682dd04aa15ac0bd82f52202166432f94551e720b6c0e680e916760824428883f9a0a39bc7268d8f107e3522428cfa50c523bd42cc86750cbe13ec5b084bd21f520fe13982c901fe05040ca88448ad7095419682dd0662231433c8ef50b2e41dc2cf867505f215ac4289105039a03a459d88531b3d15ae2cf82f9066200ec2cb9077038e23644b283310386071c2cf82f9065a0b7416d859729220adc47287e50ad625844d386fd06c63f142ae87dd107e220481687b2934f06844d0cc7f20f239ba15bc2b7156a10dc55848d993d627cc41d89f1167610e40d08ed090a3095477a859720ee21444d089f3063a276a428cef50b32197c19682dd28aa095419888c50cf200ec2cb90770cea19dc46c81cd01d22cec4298dff10a2382246cc51111e206446b58d5d04ae316212ad10504a922a66d18db90bee37021bbce0708a9095619682dd06623bd42cc85970cea19dc32f82550c8a12ec25e8461218611f41d38b4d20264354012802900562cec1bb42558cf20cb419888c500763bd42cb90770cea2364454832d05ba0b6c198859720ee13ec0cf81a103862cec41b87e51172095466b8d671c4200fc13a82c910c9095612a8273007e21946ac825718ad21964328a25141e288c50f8fd127dd22e616f88b884ab09546608257188d22a645489a9280a23960628b3a91b30b7c19682db066200ec2cb90770b3e13dc4549405134e15644d482871676083499e88e500560e0c46c48e589ee112c472948b134526a616f883718fe22e645c874d1261269e16e82db10e64b9c971817f249d22a616f81c301d2213c59d8837115231fa462c6751189268e4bf88e786222522472c8dd11c20d9454d831115d9238654a831115c12376551831115f1236674b82e31b690bb61b282ec91ab29fc53e8a81291a29ea468c43b1571231e32288c6919b33fc58b8c8c918f4f4432a48c39c863a0c70a885d1b0d23062cf859714e922fe45f8a0f063e26aa45fc31b063a269245cc301106d20ee4e0831b13b520de41b883a916f00d4019802f18d122ce4598ac7154e0c3452148b3916628b418d8a8091670c541888a208a3f19d433c833b14c62ad428f8ad690a722cc4278853116b213c543831f136122ce456889b141e26fc0f48a22915b28c44d3831d143522a6454889b14620c744d348a9941e26fc1808a1a91370c444d4485386360c644db484f862a0c3418989b28ad7190c9dc856f0ad60e8443947e5841e2e4c321857b24ca15a221dc43b0d0b09dc1888946887709dc21d831b128d17e6298889e8877247c233895686770b2c4f589dd06a20c6c23389c285972774188830d113509de13b87d905961c7c911890a859709dc3ee82cb05420a8c4ee8a7b205a0c248658ef50cea165c54787e50f662a42165c2770fba1e643ed868513ea27ac1a883090cea277448986390c622c3c165861f0c86432c4fb937d13850b2e1a889dd0c720c2477a85b30b2e19d448985d50fb61c343ee877d205a22a416882cd059607e419d856b13ee15cc75e433b9226213c42985710ca614f42fd85f90676085c072843b1d6e051c87b48a986123bd42d983510baa1f7c34c87dd0efa196432b84af0ae217ec14883350366141a342c8a90d0a22b44b04685915a09dc3ee87d91f1a1f6c38686fb14f61e4c45388b30d0a2aca459c45910e122a645488b18c864462454c8a9156e22b618488c09153190c13b87dd205a07a48ba85710cae0b6c0fb8e0e859718e416548a786a22ae47918a26914b12bc816829522e909de3418277219225ca450c57327cd227e87a85c90cbe196432b846b08e2466c9c481d70aa5124e2e090c684ef242c13b8acb09262a3431c940c89270d4456c8ab51e4609049118a350e461c9414986fb0ef245244dc93cf1f6e2b4a13bc44b1216227c15283010482488c3918f0d0dea22842dd88a515a23c8c3208a33218e0a4c2498acd03c23dbc2bc8acf04ee2a22452c5d528022a22450c90b0896227c3418973086e175c79189210b76488c391877d1ecd227e44f84371d69227e558868306a1226e4fc8f231385225e3eb87dc91270a949f392230ae21c8c390865d205a1c0c1688b1c911b087c7a24889820203fc6a64497892e0df4a3d903a910f00a401582ac9107171c3eb4881950607ec517487b8766134422c895a90eb29ec1518a5890e313441d9895690d72a1c1518a5e90c3383471b8e771af221760e881fc90b30a8c4ed484393b645444e0483f942207ec524483d93da296c8ba8abc907727a418689cc906f0c5418889be85cb1f647c687db0e1a1f7448289151212242c2ed82a50766423c3eb84d5121e0b94342890690670d1c22b8478906318bc181940a903b0c242a74773862e05bc3b948199b12464c6f44757886e1d5a09ac1fb20410336134855503f644f466a90c5019e03346d0802100e603a409a8dcb03063592409c22320211ece2b9917486a33f0c40983511fb60c2453983b313b23bd421c859f05f205ac23387b31431204e18483511fb619e45344809855605cc17b48038bbe4f621a8c3090cea0d423f1d1e900d20fc230bd4ab13f10fc63d0809d23d20d7487543519fb6) (ReplayFast.packedGroup 6 0x2462233c905080200ec77a859703ae1d1c2ea83b30a821a0c3bc87dd211a1354267893283af075c45e4401807619e4882827712690a5616d865c83af075c28f816b007619e414a85410dee1de422c84d5076612f453043518b363bd214ac1d70efd07d6747868283af44140eb851f0cf205ac01d867504ee12f41d984d50eee1dd43bd902d0ec23f54488922303ea2b0c57483510baa2d5a0fac03b244645d42b88ef50b2e19d44c0895d175e253422c83510c7211a20ebc51f00763bd42cc86750cf219dc32f8295080211cc9c3846b0c5601840eb81f488030a5401d86790cee147c23993870cea1944030908106590dde18087c4852b1cb433d803b0cf2140413b851f06ee0a5425e84fa852b140433b851f0cea19e4238938702d600ec77984bd0336119c197833124c6173414a85e318fa4e145ab890e86ef1cb433d85010a3e3bd42cc86790cee197c26384bd08d605ec20084f7034a066c19783770ca6194437e91c50c563404996472d86a200ec77a85970cea1cb23c1d11b02fd1cb683b891912ca4dbc4cb451f8cf205ac01d8ef50b2e441428f8277076613543bd87791faa15041a8907712aa246439689648a3f147c79b816b00763bd42d986750cf21dfca4187890a821bdc3bc84570c12116426a847d07660d1c5328a610a7a15c425d477f9dea165c3a3d07712851cb61208f548beb09dc4e945db8bb2175c2e98a3a86df19141bc836f21c51676222844300fd150e32284a5118e19541bc90d480c334fc7488e0d0a8601822b1c979126e24344ac83011125153e3968ed08a3f19d432e86590c8647fc9a18f390f0619d432e86590c8641fc196412d890a04b2260c96b086625da0fecd551b9207f46ea43c7854e090478042e18c7e43b2165c8e108662a32147c43313f500ee882803a82f3276418e899e80c30ad4482403b918a19e401d8ef50b2e41dc33a84c1051e01842a78179078e15cc2b182cb0a3e0b847ec45638602250c18889308a3f19e477a859720ee19dc16582e11d7e11c432a864312290f1e70f8ed3192a096c16582e18c2e10e418889e282f305e477a859720ee0a3c260806111720a7414d88c105c20a444628679007616cc33a842f0f4247a41d483a30bb61874321851f1c3e3254761860304b61ea41658915078e4d0228fc54f05c615cc28f8c891c22096c48a451f8a76147a2a7c913060224f228fcd9f1e7211f2030c28f02f2231433c803b1c12320475180330442147c8f4844b052a0ea41ce83a3070a0fec134865d1d3a3a6474a832b008a376406d815123ae018435c874723664b1c677827f1c61147e1478ea30cf200ec64088c51c1213040bc8ef50b2e41dc33a86771d36153c74a84710caa147c32188dd0ae617d44898af728022a822a7c3c90a762b6c1888a8e8a3f3bd433b865d065620d2147c4c105be05e477a859720ee19d433c8239051e47a42c186432772158c5cc854f0ca622e483488b2851f15c40bc88c50cf200ec03b807b070a09541d683ab07420e9c45b828f0c9e0cbc7d2851f1ce6382474d8c811d2a3a6474e821f01be0f24022833902a643da28fc4c11dea167433b877f03324ddc9ab8ed11dea165c83b851f087210cc470451f85be05e414886790676147c1808437126d0a3e0bc8255074e15ec1d583ad00d208e42b884c105be3bd42cf85990b2e197c2a7832b0fd21dfc9d48023012a0834147477f85c6231433c803b0efe31846d98db904b60f2416547e989820b7c0bc82910cf200ec8348e9b19023a541e4851e8eff38241718d9e898305e477a859f0efe230426082f50c3e18a41558563103a433442686530f070e9c23e45db90fa2db432a44c182f21dfc14e829b1dea23044628679007619d43c182dd10e6130443e8b6d0746195432189610bb649b470f45db8cea1fa464485db19291fa633a890904b63a5475185db8a76257a260c8c50cf200ec2608c8d1c2e3a6c12d8908898305e43bf829d1dea23043c1887305ba0a6c33c859720ee167415b85db09822eb4a2d45db9dea165c83b817905221e0c3bf829d118221cc3f486750caa2594319864312c2257c2ed817905223bd42d9867d0fba15cc90947e99dea16cc2b8857b12ca25842ed8635243219f23c1c1790efe0a7414d8ef51182231433c803b0b2e41dc2ce8675065e153c32286430f06197483f887d07421fa4a2d82b68fd3323470b8e9b1d0a096c15789d08f07131c5ca477f8cf205e414a88c51dea165c83b859f0cea1dfc17a861f0f06019c16d881c8f0719e433a8ef50b2e41dc4628179052a1dfc1a887e90f06247c18d894e8fd319e433a8ef50b2e41dc4628179052a1dfc1a889070fcb0c6c48f478382f20a7c0398ef50b3e0be479c9101041203d419780eb02d60bd4314861f06a2095446285970cea19e43c187e921aa175425d93f112711e0e0f48ccb1bf209d42e6477f916615ac4b2883b0e9a07a470b843912ad1d36a378a2e8ad71d34524425580ee095214ace0723d2095603e829e82f33bd42cb90770b3e19e433b832d06620b740d9825502f210bc703851d10fa0ddc0e6844b0752239432a861f0c860bd445989610cea19e428487830efe1df47718fc515722b2414a875c82f3095419682dd05b60cc477a85970ad63ce40bc81c30332066c0cb8b3b0fca20fa428c6451fc505e619682dd0ad6)) (q (ReplayFast.packedGroup 6 0x9a414281a1018a230c15b899106220b2a128c333007619c4184865f103a09443f485b10ba20ba240ec269050a068443047e9807619c418482ff0cbe09442d885d10f8a1fa43fac67f0fba1df491247e9925e24649f689968f8b00ec184841885cb00ec18482ff05c91e0e4768943126e234c48d43afa12a043c231803b0612197c320875c825b0a4c3fa410fa12a22c484f803b0612043c09683af1e4641dc89e85ed12ba15464a68927061a112c260894d124e15444c64775951a0c3451a46ff93c60c344e446f78e461c943bc943509bb090444143af8cbe00ec1848347000643d4096864f209e077419382dd021e160484f80b9074e06b440b8b37026e02fe37b81a9017e13da09bc4fb026e36fa096c10f21ea11c423b8581213e42544588539017200ec24b8347000615c40d68309113e18cc320881702d20ebc342812d02f613ec09b86fe825b0e9c0968fb903861372342c8b30baa0ba21d7d09f13210ba64c8895d0cfe1f6438f841924460dda0b4c03b0612298c56c8685156904b60e08168823b0e5425c410fa1ea11c401d9095116206b477684770b92160484f85390172125c1a38003074e0c2432f810f075e227c32084fb09ee06041fd811d270e066c19991e90fd20ba407e877502fe026c0118f49025a34842818d44823b047419481a902d2500c3bfc0eb00fd04763bf80d1015a11543c1811d01c6037c06c80e518c60684621411d8f1237ec08e8e508f13037407080d718ca068462447838f06314c06e8d2c8f07037c0728c4e8eff060419991950382070c0d08f270efe04b47018c7b1d0e395473f8257121d04b608e814b1abe37e4709812d1c311dfe69a8d411a2a34ac6a38ca11a1e0b040a9828c8eeb362c07f8d46875f3bb423b8471092e0d1c00183a705ba0c94193864f209e07741f881a92806462c9a28b371682034489e83ae87e3434c27d43af83524d141d78d8b1b763adc6478deb1c920b2425343af875e373c6ef8dc71a42355c10e812e875f140c0a88e691b1236e470b8ec51a8a0874020838b168507768e28782821f1dec19283270c9e043c8e2817b28fa05fa087cb091dae352470e8ec91b7e3aec6f78e6f029a0e2c10e887e817300ec24b8347000642540d683090cbe497405c810f23263e8c0ee87890276227c29c909f0f42190427d86ff026e153c3f487751b8904de47c816f12b9043e264810f026d02e684a81ad00760c2432f87890efe069c0cf81a3030200ec92e8049092e0d1c00183a7212a06b418482ff0cbe14e487a88b1213e16042388eed00320774199889f07e24e6432084f707f602e409c8fb9174203f40688b71075e1fa44598da519c634cc5888dd0875f0ba445983af023a052c41a8cc3276a319a1d7cd3d1a46349c69c838b02a6087c0218fea85d3207408e8c6f1b8e526c7a0937481730fec039813f053e09a49ab83af05d21f146378d251b8e036ca4d86dd0dbe1ad436080b9237e32c241acd931bbe345c41a8dc285d31fa41748dd31b2a377c68c88358972406c8df42e985d2314434a8c9685d30ba463c8c5d188a038c58842e981b62534957898d132224444ae81010a5e174c18882e88fd3375c74385031d091f1610f811d0fd21f1440ecd451a42140c6a347e98fd2314c0718c4a8fd3037c06d8d1c8f8b1f1468f8ddf1a3601147f547c5837a1b7437186b50172326c3108c988eff00ec24b8347000642540d683090cbe07743c4925d0efd1e26914846300521d7409c864323fd1dfe29c877b9d1638743bac11d1a911bfe6898da91b3a047610f82b30239125e2a4923488330bfc49889331286504c48242e584ee274c1728a5883bb0b7432791fc835b00ec184865f0c8a10641e181dd112a118425d9057097a0b6c16e8325064e1d1c7a9877525660e9c7dc875d11621bfc1ab849702660ab401180ab02fe1dec41581ad017e0df23bdc4f1034e112c07d4497897a11843228fe3095213c424b4775897a1184322925d21863f8c25484f128f51d761a39229000640ea3a3c65f0b3219c4861847a8d0325744a292251ef63dfa20cd09500760c2417f893512ae242c25d9057054a15c416888db03ba25b49e7909f0d010776322803b0612197c44a84610976415c25e90e505ba0c9443994af0c56430ca2a888711324acc7f184a921f619c44588f43083a106420f85b127f20772396c0e901d60cca37ed34b20151bde92781b1035603a403f41dd83ba0944372c02105591a0634289728cf3265c33bd413129d19d60fb92350b370b6c32b405389c6014a2b1c2a31501150e025822f00fd147e06290ce89bb2e8419944d59742137403f44cf850a217c0d44467867609da1bbc911122a3dcc3ee877d0eb90b9653485d52802292a0fac4732461075e1d985e3047e1f5c3bb87dd2902134201dc1d7007607d477a85970cea0b921a8c54320b10b9683b8996807707d4172846700763bd42d98351054a488c1bb87210c6619043228b0f080311644c4435183ea3bd42cb907712c907d6172835108ce100401d8675220a257c4ae84390d0607d445287dc86a3119c01d92231faa1f8434142e58076119c20083b306a224241528675122618c42968ef50b66165c33c91051222241c21c82e10d06175431c81f50d024f5c48787dd05ca12bc47484570c8a1b94a15856288d34474a17435186a2) (ReplayFast.packedGroup 6 0xb52165c86710c905a684a8571017200ec1d781df0126193426480590bf248d42638583045e44ec03a887d026e0ca4184816903d709a414281a105d221820b4c03b01721324326865f00b242540ef919501260ebc2fc84c70b0608bc03a887d227606042b89235026e05a486191c50652095415d81eb106e10e4a4841eb892e10e473a8e0b1a76396c6418e3304ae07aa15dc03b06120bfc52f89f315924fb45184255835a07842ea87f503fb06b401d830910fd05a60d68029260203f42b8927d10f22fbc5b586c310be21941618145108904de01d9195065206b4184865f027206748fd82851656291443c8bb50832217c432874d03d220ea049d0950076077c8ca832900b202e41d781ad0612197c0b4813704a2193426484c703fa17e42c1813900ea47ec43e809284a34d0c23e41fd875e425432685f9098e160c03a887d227608bc4c892350ae207f4165881c83fb1a140f0c6390c6a18dc54e4093a4fa024a09bd095007602e41d7816903be0164184925d02ba048479c8027021211945e8813703c2186c37584730cb107861d785710cbe430c319877a826f425401d832900b202e41d781ad0612197c134927d233611e43389389246a04dc0e1887d050a0684165886083bf016401d80b9075e42540d68309066608e40ef861d0c9a11f423c925d0ce209542a993890fc6101c1328023004e073c039817f053e078413484fb04a207f212ad25d047248d42c191ff04aa0eac0908f3904d2009c10681e109f604dc70e854f1b9207440fe41e1835206ac06284f683bf08e4a51889f2941016601d80b9075e15c484a83090cbe0b6c16e8325064e193c329805908fa1d1c13290cd2186154c00e80210b561684a5c94af015641dc143886f24e6214c049c8b310f10166329864f00760c9c19282dd05b602e41d781ad0612197c314862508ca2f0486184810ce2016429c854d1162154c9c4906f18e2007c01188730126077c7918285017e03b427d8ed703c209462a7813683c3378c6ee834d1aa9077e01d83090172194c16e864f0cbe189486184810ce201649c480230126425445884650c522f0422b8327075e15c40d681df110241dc34585d10bda0fc40d480af03c20a941538883110e29420f0c96110ea235412882a314b9077e01d83090172194c16e864f0cbe189486184810ce201649c480230126154c6388629035a425445884651782115c19382d1075e15c40ef90770d1617442f683f1035202bc0f0896111aa25741288ab305da2ac2128d08d0eee1d643cc905b208a28a20f0d09500760ebc17f855103c20ed481487770eb210dc20141e192f6248c1df894883bf00ec18480b90ca60b74327865f0c4a430c240867100b24e2401180930a9a007c439855303c24254458846505b618a45e08327075e15c40d681df0832094415d80bf09f6531c6df42bb85a200ec17f85d508ce488c3908fd50e061f8415d86050cfd119e1888377862a2472128c03b01720ebc84a830904a20b9455c8a27063629ea128c03b01720ebc18485710d01077e168803b06120bfc42c846703be258441f884283bf20dc0ef89cd13d20efc50541df86ee02ee31c890680b302e401d864f08ae0c941d79095061201642ac8fdf0176077c1288913083214b40d6803b06120bfc23386310cee224c4ed46778cee27a41708a028cef241c9108b3284a315c40ef82d100760c2417f867683bf00ec1848880817718a42f581df277212ac05d887280b302e401d83af212a0c2402c8f2304a2220620c82a505462512128c2d10ae200ec18482ff04a219de20c88db12be265c01d82ff0ced094601d83091226106429681ad08ce18c4128888091270b844f7488193ca52ec4f04251922a18f4876890e80b3115c168803b01720ebc2b89095035a0c2417f8251122614b442c84670c62158c4408961138201644ed4881920e0b8450083bf138d21664de89d7139e0efc4e84563854a2162128c457007602e41d78571212a06b418482ff04a241dc2e885ed0ac6220444982a5054623544b048939106221c15389329107292c1538a5891030b440d6803b06120bfc44088831496296453383bf1425220e44389331106246a443ca4d14a652345274883877e24fa440c2d100760c2417f88db110209dc55b8a8f061a28da440d08d0eee1df42e394250bfa0a4c494456385a2220449d856311b522065508af514820efc5614563854a158a3bdc6851321094601d830901720ebc16890950ae2214c128875d0d031a044b2475d854a1062128c57105fe106412888db0cf1125e6d68daf0792317a1d7c4db098a48ca05cd09500760c2432f810f2452118c01483af0172136c262946b08f6190c8ff8120875f193c3ae428f88720a3a128c91f12124fb44af40b9875e00ec84a810f245200940158029074e4b7c23180b9092e0d1c00185710612197c443875d233618cc321858320fe47fc03a822f024211548ee833322760944172833b10a60a140d0877b1c3a07a420c485385ca214c4408a390876284a440c30d062a2a4a429c03b0612214c5134251866600ec2b881ad0612094416582e910ff217c433891f10cb20dc4328311125d217e41a885380760c2417f856b107e214c9f68ac890a74fb43a6483f907627ca41ac30d062a2552174c269050a068406288c3056e10c44d142cb9166))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18dc2b1829682d314b44e889db13de04b62b1863105c1026e84a809b0bea04b4225828f1d6904b684a809b0bea024c791803b061217c4062813503be18cc3218913000214b42df80bf0516433c59d81bb050a08f403e82db0ce631c422a865d08e204b430b85d5112e19fa096ceb31c1614ec752409b81263c8c84a803b0612026c2f880c5026a190c0968137800202fc86781bb00fa115209ac0c50be200ec184865f026a14cc2ac93b9026e195c7f8857d09a904de1928327099e2cec9e54135818a17c4791803b0612000405f865705b6433a096c09301363c8c06285f1212a06b401d83090c66190c00080bf051606ec14285af015a07e4638945b06c604b47058c8304ae396a096d09500760c2417f812d132204d42ea894d0cfe3be49b841358aba2582096c43905c902fe192832905360a7432e84c9098e4b9c5d092e302fe500a04dc09b01263c8c84a81ad00760c242258eb5056e13dc1728c09126e488c391843915c2175426e409b81263c8c84a81ad00760bfc1fd844b0136090475a84f705ca302421885c7235e264204dd09507f6112c01d8309017d024e84a803b0612026c0b4844b012602fe15b8eb4812704dc04d8093212a05a405f812d124624dc91187230df625ec3c98948825b112c0d6812d026a078413b8a1283c3177429782410b8e0ec49fa85950e461d6c9118409142904d6225812d1255024e7ef8092825b090401d82ff0bca04b409a85c7076210c4600878d0e46488c81c8930826b00ec17f82771496299ca098fdf14d104b60d6803b05fe04d413b812d149504d629785e50482171c1d893f50b2a1c8c3ad92232072102452740bfa12a026c09b81ad00760bfc2fa80bf120a04d41d881e104863bdc39185b92759078644789c6826b05a409a89c482d3026c9f98092826b425404d85f5017e15540d685df048604d44f085b903f904d601d82ff013642542fa80bf120a3bdc3918799077e411416885710cae190404940bf817e026c0498fdf27e627f205fc09b026e42541fd9436813704dc84a81ad00760c2404d833b017e20dc7ef93f3026a05a444789cb061a27920b4c9c7061a278209ac9c5061a277a05fc83f13de3f7c9f98961111e27b204dc169212a06b401d83090136289c52c8ab314f623447ef93f312c204d4558409b82d204dc84a81ad00760c2404d864120ee3f7c9f985970ba2258415b80bf0ce617e402c9116817f257c2e38573076621ec3bb902d0e9e1df48d5883d1d1a094c2fe409b82d204dc84a81ad00760c242b581df03c2190c2ac8675017e1d3404d81e90872009c70e8e170f0e13dc20684130add02fe01d830912c9026e0f086430cea14cc01d83090ad606b432f874d03d2387427b8e1b0bd219c404d84391c2e1e8422a813900ea070c05f41e180760c240d6896104a207840f5425180760c245648573057507ae2ea867d0fb23e3443d41df835a00ec18485c921ea22c408780011e1211c41ae86550cba0b6c16e832703de007c011802710e605fc8d280be82d306b401d830902d24fcc41a82cb0a62172487a88b1021e077c00080271e1207bc238829483bf05a49f981ad00760c2417f865f0002077c2e490f51ede3c24972847106ba413c32e82db05ba0c9c8d281ef003e008c439817f017d077e1658315061a2abc555949314ad05a609b909502d2171c12081ad03be07ac49283b3211e1ddc49593ad124507ae2e38241062a0c340f590770ba2252c0fed08f0eee1f5c297895083d72abc54f888f1531077e0d6803b061222c47ef88350595075e186895482d324841868946826f42540d6803b061204dc45990771fbe17440b4895d03be075c3ba41df95360c3451f41d787661164268877709ba14bc4c641698dfe27c209bd095035a00ec184813713223f7c9f98169140a27ec4fa89c913fe27c4121870082d34fcc01d8309124e08fc4ae81ad20ee3f7c2e8816914c629ac537870114d905a613b86f7244504de33d8092821f17242a9810f1edd024e84a81ad05ca024c48c85410ef2423c487409385ca06b401d830905fe024c2e383b30a821de4268908f0c26075c50f94131455024e17281ad00760c244b282ff0eba090417387250ef2423c4c4400180b202e41d78571212a077c0008137295a214c05c805903be04dc1d7909510fa024a09bc5c9271217e4013861d0c9a395c23e409383be02e41d791ff039a00ec91a8269212a02e41d7800105ca0cec0ef83290612220402c82ff0126094432684c70b0608bc142819d034203144618419056e10ec1208adb15a22b742e093ab0925024e84a803b01720ebc00082e506760c242b8888105fe046420c843b0f1e2b6a000c0930076077c194805901720ebc84a8309026e4d0c23c82510ce2395c92e815d004e2f449c4923500020a14074887d03d60732000c05901720ebc84a80010dfa21f2000c5710076425405c809300b204dc9a184790ce209440ef8e57004e4e240fe923517a206b401493010042057479c925d0cb2186c31991950652125c12a87e905764194a6383fb1d7610e473a8e0b043e39d472d8ead1c6635dc7548789058a000209bc093212a00ec0ef8329061215c405c83af00b2193426484c70bf2160c91a8075042608bc89d887d026e05a409081eb03fa060421c8eb11cea382c69d8e331aee066c1598889058a) (ReplayFast.packedGroup 6 0x3ac35e84c5089622a41f6800109c2130435943db83860f6a35ec6530e591ace3188d428d4f131c3208657064e500c43943ed9be2373a1edc6410992198434481a905df16848fe424f849e11ac238843b0c55093e5ba83ec849b44a41ed411785de093c12681168d170edc85946858ae6245218acd851d02390467e814506290fbe2cc85a907dd1a0623891da8cff09d47124315858a0c5229cc0410a7119de47888ed060623fa337c66f0cd119d693b823c8ce710e447c42bb8982180c15d44c1898210e421b896687030e7c1c043eda39a0fb2338c1612185197e2ea94b68c9b287421c8a208c972a9421b8a968423009c1084631a9323d0496a415b82b64baa308cd2d1ca20acc6fd447f88fe184229cc0450a71185e1c4838f1af911fe070847e8c2311fc07280dd18c9180e3018e751aee0b1471946038c0635bc1608d608c070b0c1648e2a8c030b0c1648e2c8ac74a7c27a929086770cec2b145f983b600b22a8c0e10aa117be2f790ce8a7714ec2a845f582864f840da453b81ca14ea2efc04b045601fa0c4cb6919ee376c0c48d7a8b9f167c12393628b93088410d8df68b8f0644035455381c6154a2dfc38f0d6516565f38be50c551646023877e8b0b368c63b88c91cc50d4e025807e86770cec1a9818d0316328a2bec2c9254515ae44d8a24895712ac769838d1d8912ae1cb83891d9511fe23f80db01c631d223fcc6301be3732170c2e108fe037c06c8c3e88ff31940698cba85c3036c07180d51891045e255847f022e0b822b1cd9b197e063c6ab455381aa33fa2a8d1a1196e33622a7c4590c7e121a2a6c77d0c061614300437d874e0cf4289857906f90b6611182d88a9336e46f481831b1115062a285ce829b05240a642d982961b1c16c453b81ae32ea285c1430a1514e601f8ca8825703fc0954343868611fa28fc041170105360a681411aa5142e0c5870889bb02d435a8afa89ab050c0a88d0c86c301141b044cf861e1ef225bc0f308a912663608848892f196c26484bd0271124e24e813c800b052496a8b430d8a001439b834888f7052496a818325f511b63d3918f0dcd119e01a90f68173268405c4463871e0ce4359443b8b3216a41f9442d87fa4c8420cc6bd1661029606f86930d421ad435692ef08620292204ce2f042e3952059c1b5200602ca048d399014e172c048440189322dba1d7c50f07c61e821b4c22b04110b4e0a082c300d64ac4169435d8c9612a21a9cd4d1b2e0624659433b8676064c0c3819119490cee37981850306329a18ac2710de105a618a8169030632b218acd9902d232f2007c27305921bc2003d01d000e003c35943098c824fcc34484f30bce0e02176cce107fa3992174c7fd20f22dfa173ccaf033e3412172c00112c50b861a9802c85ab171411f83b50bca0b543c687770f9e40a4304916285ab184c3039248859710dc2eb83b507fe3f1c90642bb929225344a5875712a10ade493892112462494447892a852f04e40d44295861e2552147c28f06260c3c48e428f91d60c3447742778c7e11642c8417d82de05f212acf0d1dc60a9c188903484a709041828f0a8027011c00942518ca247320eac1d503dd027e1ca809e847b16a42d0842684530ff498d86bd06d107f601891c283d701341d0822883c30f849b541df82a212da0ddc54903e106b624280ff25b105a60c28744826f01e4a034135885a243a096c5f128b5043e2f8851e817f008c37240b9906e20fa04dc1db0419024e4a389730622255a000c03b212a000484f84db098a0ebc05c84630cba11ec19390cd0a5600a493740598c824f8a000c001012606b41f84001a2be00040d680930f9500060d6809309f600ec184817b00020b6c16e8325064e04ec02c81f71b1e36fc7378def1c3a064404d80bf06222eea05fc9ad136a07a4484409b8322531c4db4059835a024c00082dd0276016401d82db09f6172487a88b1021e3c2463881ef1dda11c41ae8019003e073c76b887301a2026c6c782c91c99026e6c781471dba11b472640018136172487a88b10002445432e409b835a024c27d803b0612026c32e9143017e363c76e84fb02f63a2c6df819102064bca05fc1ad0cba450c05f409b835a024c27d803b0612197c00092350a66190c7f8813b2186352404d80bf9b1e0b0c745409b89f605ec70e8d8f1d1636fc0c882b31355024e84a81ad00760c2404982691e46026c0ef812d026e02fc27b813502d206ec15b8ed083770c4447390d9129905a60b486050c1a18444aa82e1131105a627b8169056e297c5608ac910d6307414b416982d20a941538a5682d3265c4bf85d712860ecc12085c70a5a18c420086a6826b06b40dd8ad515a22a4c4538a6915b611642eb85bb0c7e0904153852d0c620ed435340bf826e024c79181df013642540d6803b061217c406281350c66190c00080bf0516433c2d782db28b60ccc1b181b302d225cc0ddc03b061210ec52c8311149505a601d830902d226444a6831112b905a632e84af037605a44aa41bb835a00ec18481bb132e0c444b08abf08b242a49f741bb835a00ec184852d0f8a18c415182e112b60c444c441698872142a09bc0931e46425401d8309089617c406281350c8604da096c09b0076425419d80931e4606b418481df122614b40b489d913d204b4501416982d214b418889e1139e)) (q (ReplayFast.packedGroup 6 0x509c7768342906b439c2a18656903b034c1464811830a46da0f6c1ed065d202626a814d1a3d1ff610c82231c5110ee001834708751fd65d182fc8fd308cc0f747e380f601cc22940c9863222d2012c0c9004a4c5a327c64f0c551f866cd8cbf0326376a3ebc2c316cd1f2e3eb87cb060e40623ebca7114ba0c144ea47cb940e0c0456247c58dce362a3dec0f326d644a48e94797909a187423c478f92c6250418089168f1b0c7418b894485130a3c48f947305111e264848311120d1e1e31b863912951dfe2db85bb122d02264ce88bb1231021e04480870f19137606a84dc8ad715ac456428992020c644aa4207840e0a2226bc305060e24ca228c5d508a2135a3bdcd3f1cee0acc706477581da114a38ecec7240a392a335cf911e0a19aa377c6ef0e3a16f4489475da0c209f2141c2831e951d6e1618d348e0316dc7be921a86371c0418d88ac8eaf1d1c737474d856637fa3a3cf0304de09cc66a42d39caa35b469882d31cbd08a61c482288e8b1d143a38191032632ba3a3ccb5032a353a3a2ccf71af6063c6d8472d81da1152391c339070e0daa390c3891f6506c68fc90750361002e3d3800b0da11c5636f949a8253040c10081288d6f040c35b47099d7236340ca8d028a0f05cc283417d862205f2380c30d11350f1e18783c6858f16ec16346ff8212433235bc1430d6d1bf62db94408ceb087c42544298cea10a2095c14102551bde0ae94e489ab052426a46f38bb24e8214cc0430531032e1d480ca8bbb17743cb43f581b60fd212bcc9304ae3872127c24f1d691a1630b817a8d0318e449845f99a9217e4745466d9cbe35b41618e548c9715945d944298b52168421446178cc645a2308c7a70d961b74a4c460385860b046b145f9856638722f7c0df1625169668291b7192500f601e8d028aef0e5c2bb459b9ee63dec4114375809a4b5c1ba85f88b23202409045818d0a244a2bec023014d154e89482f88aa3421c6f7453b8202353a29cc0d901ca3382293c4d90a4d13d606e80df1cd111ae2db85b912e10f6e28c844a82d305a46df40198032457a184c00109c10aeea428dd883bb07542d8408f9ada062c72f403b8956154c8084019898a190404783a900323b7c8f24019811e190400c803b0ca60aec9f1403b80b2190432b8019011e0ea433084f50336112c79a94f10d120cc40ee803a84a3397c6b68e290afa34c201dc5a104a218ac235803a857713d40cd91c10665023e18483db0576190400c8661011e463405394af23890c261ed82bb0ca600640cd830887b7016432086890002517427083da8a0f05d421ec2a900590f6e32084f50d12476c1ed4309a6a20cca15dc05900320c243208689087a517404780010b4213d4330884d0992195c16d82bb08d618ac8e4907d06610aee34485a1003219849cb91cd23920cc415d80f124ea202c41388110b6e18bc91f443d8032190434485a10b2e198421e846b0c56138477a81dd85e2077221ec4f507b7130476743098032066c02c42ef9fbe17ba00cc4c50031052e0a0814b1ae509ae1358e7085cf0ba4474401980320162156cd911ada17dc6c4426b9c52155c732424f8bee3af201dc5972859006e2a8853a8033006c00c86410076194c135403b8c82132426394030b3601fa00dc4c90c821984127803b0032006c0d4424f85de1a2200dc0750992190400980e728ba1a2200cc6411e36131c27a803b0cc20c24344819f0342168400c918505ce114c00d865326920cb200dc4c9098e195c8618873003e006c00e82ad014e093a173c5a50b2e03dc07783da8033190434485e70ba216942cb85391e3613242638181212a12bc17f86a7064e195c2b8859108a6150c194868107e600645db82130b0208d417386030c2e141c308864b1cea339473d8da71cfa3804139808b02060ce40e8843c8c97051416b87150d964a9409381031a21184669686111ca20b4c72d4507999a38f47118df51c7638ac2838d288c2f14e46b48d7f1b02342c6b78cab1ab6141e1c380d711190b9e0d981810de60b9c37888550c9619b43e787d10efa1a642fd8507144209bc78142e78a720b9c30b8d731a1e1bac06c8f448de737e46958e391c5e359415982d28d0311c41af8583046a1a0218ace67062a035c67e46f185920b1473c46eb9af635941608d728d0319a470d8e891c9621746c64591a95a0d7c8a043db8d02450215dc331065e03c45d2403da36e324201dc03d0a1a0f6c01d84e0856f25c4219897c807b131426384c907b60aec37583f123d23c8c9f984c1065e3f7c75782db1e4a0adc2c8803c8dd70f6c19842bb87b612bc37591e901ea0cac2ef8fdf20ee2d2c2f682ba8dd71bc40e6919301ee03a437588a31b791bc69f9844b065a194c35e4315862a399a375c8f3100a23e2125c24b1b36355c0c88dda8497092c6d8818b1a9d092e0c3824a8dcb1b94698441b88364f7a372cd4b0bee3512359c18519ed0f6e1ed84730d651b1e1118fb28d670f6c32086610d651af67678e6d0bee3b6a359c1611866430a353c1610c82198434485a1218519fea3c8e7088ab0ea422a43db87b6190426293e28cdf23ac47888ef11fe01b447643db87b6132426386a70a86194c32093f3098a12bc7ef866f04d71324263940304d60cca337c44b033e0aea334c66f0cd219fc72e43dba7e6060406883db0342) (ReplayFast.packedGroup 6 0x18e408b8a8a86eb3d9490442d98c5e469a14ac29512c9099e001849e847b3fc441a411182224efa064c1810191081e153944483d7038428541e78bd6081a08bcf7521363eaa01dc49b0075032e2f5858c814b00fc05240b385e6045a055c0d5016502a61c5851e80ab187c1ba400781f20ea45d240038006001c30d80a91179000e0658003068e0fbc02a8047015610a413388171016201c2188c1a8197001c055805508e614c405480ca800f001c02a804b0b4216ac194905f148e1fca065d04d0d1d02ae30d865901530154032801d000e0c9c5f887f7024202a202ac0ab000e07ac0b281e700aa186c065832c83d752fc0f3c007015603dc0f383a910e5079e0038163015603dc4379062815702ac003861b03ce07ac465865683d70154055832d03cf001c19588b88157186c32c8c33000e0cac05580550b323bd411e843b09c102ae00385110b52001c30d8655299643cc2d084230d1a128c02a85ab0c4e14c429981c729720bd4143923d23220a245b98783130626144ad88a1121d015630d805503ce195a02ac1eb000e194c4658055015630ca133c0070a2a30ba055c473015507ae38c800683cf0c9c00340a997f62d6c15a8bbe80ab186c2988533116a195a003cc33000e11cc30d80a900aa22dc054833280ab02a430d8657000e079c02a81eb04ce000400183470b5216649a883f309c1099e262800683d7001c05480ab03cf14c429988b480ab02a400381e70a6614d425e942700aa000c5d38c23177e2d6c5c58bf5043e126413341e7815202ae30d86250c4e16545ad8bf529660b62054c5330a6a001c25e94270ca62fc400183470a6252e4a3092691325001e00394be80ab230c7cd86c2801b24f449f8f9f1281001e29b80551e6e49cc00183470b52166405483f3118201545f880070a62497449d896b13162054006872f176a079c22440a980aa001c9398c330b56189c05588af0a66263430d8655295e174c055898f0a62262c2de81eb0ae2000c1a3862505fe497444b87c909521e544c083bf0ab62dcc0fc80a8800f52fc00385378c3614c429986551fea4352003c61b000e1962224c003006a1a748088ffb173a2dec9878b0a835b533492b4007800e23042808bf1000600d4299853724ba00343979259116206b45cf8b8f08922e420d6c003006a06fc80886e1200a40545dc82151799001e280800720c614c429988b328fe06b486a48b38a02000c92f8c2c8e5f1cbc45948c3808a00fc59748c180060e3c1c88c18800f000c6168391000630b46118b5b000e2c8a0d6d0f3070a30b460b8b5b035a2dda45ec657168e0cb245cc653187922de5a38656916b08d45e7442d890a10b2457c2fb0f962fea11ec61b0caa000c1a38625112e22ba054c15f047a186c2d094d10d1252bc054423d87ca03cc94a886e81534a7c0f580a9047a4d82251c61b0cb2195431284a321e6532a459cb9f028e2d7a458c04300822d8a457d4af014d0936078824d015922b620a844a8c03180475c46eb8dd60b0c44647fd882a1dd2204c7fd08111f863f0818d030e32d2454c4152131229e07a829e914b4d3c7de82ab2195223e07b8f32901320244478b208de338e43788d7a912743bc44948a387ca112a44fc02303dd226e25e80188ecb46d427c437981de50121b9c64906e61d920fbc1d51ee207da1aec37906b9225e01090cd08f92256959837d1055224e6ef8d21197e355c881800b1bc90d8610d8360801f035c007488f9cf222361648e2e91130d7c23e4809828a20222c1c5831cd1221e84a844a84f3178c13c48838e8e397c714827519c1160e7328ce11cc610b46d142d385a6160c69840aba12a02aa301c5652981180630086031ae11cce19c83870e660daa26ad25d10a1053626a814c91034604124828504c6026a404c2c3164105360a68809028e342243fc3951fd521f63588f471ed121ee0768f3290f308b47a4409f8a06027a43ac46128324f0a435d10123d5219e1ce84528533035c14c424d81e209320eed235046a172c0ee486589ee3a82430c5c5160d217e270880490b311648b3484d9ca637f41598d2e90973de448947bb9fee3dac3454297a70e465414b474d8c5e22aa2c4c4af0cb5160e3a68e5488a3116422840ab81565134056457b80460d6a1bfc02b06fd156631f88ae8a4f08fc1da85270c1e184c775940c8a4f0ed481493d30eee18347974449842a3faa223c4d9098a149c2958449088e21cc199865d26860a6c85d85828a4f190c26c84c50ab22f2ca354297815602b48fc802100e60a5a131c5eb0515091e2dd8293047e098a103c247040d0dc62f483710af64efa0d7c4eb038e149a0acc15923f905fe9a58332818b03142f8938b035e04343dd817e8997132c32a4527887e149a1eac2550b120f523a1cee327dd0efe42593f31302212c1df8fdb12ee3f7c4c683650c76263c2eb84591e46249c49d894d03f61d0a1dfc00110b2212c426898d1e46249c4ae8259129a0b443e583be90bb0994240435b8b960d6a42ccfdf1095215630f865890a70ed47ae8fb68bbb0d942ee47c98c5a1f22426c019109700044c08911131e26449f787d90d2e3bec49d47d38fa6486a424c4731d3d211671886b11c11210e2398ed8907f13242638ba08feb18a43fa483d84e609d4713483b8c3e195a101c203050920de30e86568687))) (q (q (ReplayFast.packedGroup 6 0x247c2968613125215b49c9836303f21234389840484ef10ec492833f11d6247c90f8277123910ee19f891f07da17340bd8a17125e13946df433f867e10ec492433f867e519c497433f8c6e247c2e6921f123a0cfc153844309d6248c22c940d0fb61d843dc93a30a5a24ac88789288887071c3f983231e2110ee3f984e7038e12fc20dc3230a49102e1da89250c82006421b8fdf0caa24ac2b885dc87e716dc91f43ef860a24b21f6c16f11d50dde26b878e86df531c4b2436b8a1a03121abc22d215d02fe05f855083af0cfc49781d712c90cfe08e8377128903262b5884f019226da19dc2211c110c8e26280c4849b178429341c58ae24e920a6c2670cb1031626d801b802a143c8af801a817f43a444840518c76177201dc78527de252a00dc4d90036267400a850f00760cec05f401b89b2005428780510676014400d80150a1e09344c4845912e60ecc2e18965030210bc28080c512fe423c7a885d7186e37bc76b877728e2054434a9088818b25544b28443038a51ac32e86430ae2266c2e9814d018a24ba0a6c52f04863b92028c01b002a143c02840bf829a20ac82b805306dd014619180bf05b60b742ce8050864705ec480896502de36fa00dc0150a1e006c191833ba0ae12ec26a81c511290c8e1f9824d8a6e02fc0e28532817f197419783330ae20bfc14880be80370054287801b037214dc29983f2803706e4222844307e621cc32e87870ae2006a001c003049907de00181f683bb000c0ee41598006056217dc0030f790bce001868485e3000c20d42e1800619c2048c00301210ae60018b52856f000c205427d800609f2156c00321850a5e001931c84c3000c8b6425d800647ea128c00323c507ce00191d28133000c04c410b8006042a0f6c0030b6106f6001862a8373000c331900e829b214425d9153112904f61888952819f246477d8942817f1754380409386720daa00ac4d90029006e2db85d51f561f743ec877d0d2e17ec3c8921a802b00542ad8093003600541a384e90a5213b405f8971130e258c47f816f12fa098478f40bf8006005412e8661003614a4276849f0c82413c04985370a5213b40bd84e91e4602fc067866e8127000c00d80150cc20d1c32090d109d2097479194670892413c2b8910b05a20a84154924b0bb610ec04980b1029a04f44b4409392920c64049414d816204f43cd896e827b0ec446784330e921d4c2014093929245444bd4015802a006c049852909c6139c19d813d029a25c44be8433184905362358532827b05ec4b9896512fe531c0dc4093802a147c0498971130e258c22c908d0ef21f7c29489530c6e05f418888ff281a13ac4be4093802a024a08ec3110fc9024e28f85d507de024c181853528d224d200ac529002a006c1a384e709d604744b88987057225f208ec4e707e613ac028c5370a650056294801b08de198c29d83f3002a25c44c388ff12a6116484687790fbe1e1200ac01b08de198c29d847707e60cec00a85010006198c25183ef09320bfca2a849f027a3e5c03d807320a2215401492db15520bea00ac0150a5100ee2ea850a802b006c237847703e613ac27381a50346000c2358175067e06043318297002a18ac30b86590caa141c19882dd0ae20e9c1ab8291174228f42fd87ab0f521a5c771803b0a1619f4302920c807714c44ce40158a020534170910b112606f4370900500761b7439486b505be187c3218051002a0bfc179811d04d2233419183ef056d047600186630b9a2dc42f987470b6209442a083250cb900ee75a811d1d6d0056001866322020cbc86581ed0fd2193c2e684ab002a00ec25c85c883e7000c331801b08de11dc280853b1f4605342ca82f105e64e1c2c683250c9e0fb437282ad08fe07ca2c6c4a31f16198c32e92290a8a16322cac4a31f460cc445281888b1b000c27f8fa3111606222adc4e50a510cee237853b09fd033e067833a8a77000c271864520ae12ec24f837d095114de2e285c31215135e26b9447121114d64ad8303127114c64b989971312246431688bb217d0426866810905ed06b685887ce8037006c26681ad0a62139c26a4531899a11ac29484eb0a62175428585339f26045c4b34531931226744b9897f211e427421987770c5a495c7668ebf1b121d641a686a8899b198432080fb04b906b600d85010a521334241864520ae03ec5c28ba9184a2e34071901f035a2de2266c4a3270211ac1f985d50a16484412543f3933a25cc4c4909d0c5e250a0dcc433170503ee00190f880370fcc00d84ed0a51024e4ab946912b5006e26683f3030240ac30e850128d614a42758093034a068c0b5846b0036147c2ea869b0a15006e16e814d0c3a195411d862917460bd41929387003603ec4398b89070a224c0dc86df0dc21b0480284b90f8a351a049c61d0caa15c422b87f50125147e4ce89731312405c4068942812711ac28f8093076613443bb877d274a25fc08b897c8a3f36c475b8ea725163502285c97128d2261a251c8f311fe045c48043f380061334294902b0c3a19542b8843b0c4651ac24f84650a020fcc24cc14d0a924f5408e87690d82126408d86e70a7512666908d150306343a224cf1b0b9910ee23588f311fe23dc84781170eee24043be84e9274a23d2218cf4b0853000c075875c87e73ef40c443efa4361f1c7718fab27de) (ReplayFast.packedGroup 6 0x1d403e8499091613d4069844d19c213ee20a8e6e891701141098fb10716122a26bc4d51ada06041c9423b9cca011402182130302053c11d8c77005e036c26b87211cd1135e0c0807d00ea084c0218e6500de02946d1823b18ee39b426b8ce109324d1473744d781b600bc0a784fb09ae39a227dc389007d135e0228499089a0fec8cf86b90d422d74245c3871cd611c4731423b80de01d405640a59cda02940378e6500ea46ec11d834b1b9d08ee63b8d6d00860b440c080db0cda08ec2428e6b08e64a8c698423b808635b416881810cda17d2052c4d500860b448418dce80df39b473280450086084c0c080a518ee00bc11d8dcf09aa35b40a2806f1cd213d41c48fb106961b446d1810307271f5c72f406f808608ec6e784d51ada05140528c77078639941ee8e6300de034c0e88ce08697066c737423b814a31dc1e18e650086084c0a780db047639a41ee869f1cc508ee732804503020e241fa91f11b461ad411d92ef05a7135c670423b89ae0bb2052c3c31cca010c1f283eb1cd2398c11d80a51b9d08ee732804309aa35b40a2806f03a214e2119c2ed03a3068473740a5829e038c037c2130d3d010e03c807500fa39545c98233047638a46ff8e7103a20b4c6e7806f014a0e4c734850b1cca010c1e18e6d07d6398c33f833906961ce439886ed0e7a47cc963826907f64a4417640439cd208ec05282331bfe01d403e8079172638a4736821300ea46ec6d1804302a2052427d404381c600cc02186930d6a2c14245450b9caa08ec03780a5046637fc019807500fa01e45c98e2900860b4c6e783931cd2038c109850b03023eca285c14302a205246b68e6b25d234c21c9c06f00fa12648f38e6c814b39c424c8397072639a49358e6280df39541698dcf18ee08cc6ff803300ea01f403c8b931c52074411d82130302397c0378ce1014a35b40ffc1a71cdd02960c0821300ea01f403c8b93047608cc6ff8e2903a200cc1698dcf18ee397c0378ce101b639c40a181ff1cd6461c36880a50a0f368c26bc1a51cdd07fe0a18e5f18ee036c11d8e7100ea01f403c8b931c5208cc10981ff1a6211fc0da41ff9bfe00cc02184751cc60e4c7d886d1014a3cdc6d1406f81b638a40218e71010609d496986b90dd248040ff82c90aaa09ac6b6806f1cd60544a0f42d389aa35b41198dff00ea01f403c8b931c520c9c7958e59059224c415a8d311e6e368c2c88b48846b08d426d8c76846b01e424c909309ae13546b68145042601e403e80f70302141c73882350a8637fc71482c505a6368c08181270da61c6c33a8d3108ee39b2169c18105a21354a2982d289af398c1fc8e7109ae141e0c084d51ada0b443368507254603f472b8d308a0f35b4a758e5e89f739ac2398d3089af01e424c909287f301e424c909309aa35b41fc810301fe368ca298d3087f3060426a8d6d00f201f407b85431c520b1411a8dff03a200bc0a28041024e1b4c36686ed0e362cb433a82691a62514c0908da30042021472f869104ea0ce467083f91cc9135624c84d51cd203dc26b44dba9b239b226ac49909aa135e5a58e6e89ab397c2518da302ae126403b80e901de070c26a8ce118ee064c33991b689ab0fec1768e6f265e127438b44ab8756150a24cc4991cd9127e3b586e0893312ac24c8d6d009212bc24f80c4894704340cb9130893339b424c8e690a1e39ba24cc4a31cd60e5426a8ce10932373c0478e6d0a0203140268e65090a47dc81144a3894639b226ac4991cda011c25180c4895739ac251c50d1cdd127e2888e6e893339bc2888e6c891b0f0c1e493eb18ed122e8c58ce089131034885447f8dbe1b04373433183660cc20c3c3931ce1023e0c3808e88df47e463b446b872a0e241c78e6b1cca398c20f848f2215061e841876d021a368c0c38e5e88bb47e4670445b913e029a222c0ff23a20acca27444384762e2221dc23f05261bca205c4e70a75005600a852a880b0b8c5de40a582060b24093403f810600fc06d802f014a4c420c6c18d04e602aa1f7c5f10bd63d0a02dc1950592016c96943ed99aa0b14657433f89c23b3a121c2a704861ed4304816f0f7e3f843e387250cce1de42c38fca84bb09746f341f5897e0062085c10b03e9006e288850d00350bce18387f084bf171485e917304bd0b3e86e93bc84ef0bcc320864509f509869e783be848b0314291421589f63b62103c64504c105b60b681db923e43f4088892f243e247ca05891c82db00044964111822209dc493816d124a4fcc491891d0c7e102a0b6d3cf022323ac13b892702221a1c49185cd123e487c21b817b07da42446dc888712590446475891d124a247c1478111125614bc22c81250c7e247c153921f0f6e122438584af040d044647589250c822474092863f123e0a9c90f85e7067e04442b7836302da1edc3af848c82db487c48f891d11d60a3c49285e7067e18fc09282cf125204449c880190b6a076c2b88555054e1fbc22d845d02da081e16682d104b105b6387870b205a1c7c29f821503a2218c122816d040d076e2b886410c7e0a9c33084050e1e1c2c81687b70a7a115c1a3847d01f60962088c5e70c82049431f82a703f2101438587110f6e1d8c22b8f2d03b60444104860306c608b42c4848a859f179c48e891f0af24e4c481922103f21ac41678f6f07dd0cfe48e81250c7e)) (q (ReplayFast.packedGroup 6 0x4c73581b3000a2f9c8c68115022601bc19a8651037901e6002849907f64d1c176406f80d6368c00284991cde463408a827680d701bc06d80d500d501be73680131cd611cc04786311a6101ae22e8c76807f041486e40138662004c0478005093223e428184db1cd1004e63b80db0026001424c808f11f239b42818e691cde12bc5f3803f11ee12ec322905708c2099c07d847d09520f74206837c807f0014047849911f2140c7348da31cde120c01f8d3122a635b42428e65081a13e201fce6f011e001424c92d50d7e1ad427c83fb082a467c670401382d639bc257808f000a126447c82770a06115c99884d30ae215343bb40118abe10748ef4005807e3384283803f19c201e473480111b9e004c63b80db00d63fec0028e6b00de35b40a181810932040c3f583c308223994046c201258101e6009806b1ff60014735806f1ada00fc67080111b9e060403c8da30b0a027c24184851cde4ab47324079807e0b4a035c03f19c201ac04686df000a39ac0088dcf00de35b40a181811cda4a6473480e3264901ae36f80111b9e31dc06d80111b9e01bc6b68143030206d2002c0111b9e0014734806f1ada06040a1806b0dbe038c0da406b9cda11cc360803f19c200446e78e6f034a368c96a8d30802700fc22e40058022373c0378d6d007e33840028181002605840b38d311caa397c03586cb0dba526c237406f807e07fc670403f807e368c03780111b9e39b42398d3101aa060403c84831cde4b143088d6c80f301bc01f8da300f2056c6b6407980de00446e78e6d08e634c407f80d50302010c9ba406f80de120c01f8da31cde068c6b680111b9e39ac0a880d5030206d42fa86dd0cda1b2c79b87a71a6101be01f8da30022373c736806f1cd24d3463b80831cd605440c084dd1cde397c057800509320fec27b82ef02223f7c13a820f1c5101be0088dcf1cd603540c084990a060e540ef8483077d01362418128807f00fc0b580af00222f9c0d4804d020a1bfc10393f6809b0044199403f8022373c06a81811a6200fc021c6c10dbe526201fcd3100224b546e740119cde06846708e5f002238a4142803384ea05b2008c011090613546b68e6f0336368c08181a119c201040028181009600fc026802b039e079c0e9810f1bfe0e0c0198e65090a39ac02183d2809b012c00283d3007e09a400884d51ada39bc0cd8da303423384020800503020e140268e6b090a39941ce83a1073639a47388e630a7200d493386b926aa4d9472a822110f237fc2e7828a809b39bc0d080050336368c6708e5f07520e941cf8e691cc6399419c93090451010e04583a9074a39a47319321067242e201fc03f1cd605940258e6f1cbe0684670819b1b460014107855503860f4c5d683a9074a39947348e63067208a201fce6f0336368c0d08ce1011613546b681031cbe060401f86d10db61f5c72a8327080a396201fc011090613546b684851cca00fc7388e6f03420014026839d1cd214e4021404d80960f4a01fc3a10c0615941bf40119cde066c6d181a119c2022c26a8d6d0206397c0c0803f1cd60f0436886bb002239a429c932125a6499c05a8e651c5209a41fd864b1cde066c6d1818109aa35b4081803f1cd60f0436886bb034233840088e690a72397c04592d31c52499c1348e710087461c3588dfe8023060426a8d6d1cde066c6d18103007e39ac1e086d10e820684670808b00820014021838507560e8c1ce8e631cca00d419c80930022155413581cf0419010e73780f71cbe0684670800503820f4c1a98e29050a09d43f9403f89aa35b4737819b1cbe0684670800503020594021804d01ee00fa026c1811cde066c0d08043000a01bc02683d280df39bc0d08e690a7213546b6819b19c20604732858304660e2400584751a61010e1d483a5073e160a01fc35300fe38a4142827510d1001602182d1066600141a58da2800b00146e784d51ada040c0218213030235b40a282d11cbe19b497887d6800b01e401f800507ca39b2002c0a519c2035403c803f00de126400280ad077d001673483c30426140c7368e6b07d6398c1c78473000a34c2056c48301aa407c23540a5a3f201e601f83c30086060463b80791b9e053c35587ea80f3074463b803f00de010c109818119c202946e784d51ada0514081807909661b441c9407989aa35b40a280d300f201d403e80ad1cd20e5c1c783951ce2398c73585431c520b1414683fb2216123c73740ad815a398c1ee8e6c815b0fe40c340a599c2126c63b803f078601bc021821300ea060424c814f10224a1c1fa83fb086a219c734403f80de010c03a807d030212640528ce1046a00fc226840d1cdd00fe6e7814f042601d4734823b015a373c01f8c7688d735b424e8e6e846b0294670849b09aa35b40818235232a31da11ac04308d608d4734446b81a600bc02184d51ada0514109818104761a4c365839284770e3c11d40a580de010c10981810932462c2088c771cd200bc27a80a51b9e13546b68e5f0082051408187d70da24c9c7d8823b9cc60e5473684711cd502960378499082239a48c58c77042639bc0d38d6d08d64c7a037c1811cca01bc0528da30476373c02184d51ada040c26b86d10d76122c63b8e6d10ee536467093211cd1122e73680a51b4600bc0218e650476373c26a8d6d0206135c368814500de) (ReplayFast.packedGroup 6 0x19941e1811712fe0cc44ba84e50896217c4bb4331a13a18bc49b4015802a10cc19889371df6243200ac433002a25d43e3826d9f4e423a00ac433002a25fc1e18b19098100562198331165225d433283c3098210bc25f8015038e091413687c71dc61e144a4426d84da24da198c433064700044be41fd8b960ae20f2c97d22ee266202ec001131d000e001841311450026020821f056607f459a805d0d8a00240f243218b6e483492487cf0c2651c2129c001130e16dc129895b064205b449c806d12950c86791898884a717544ad8001130e243c129894a85df24e41778001130d0bbe1ba8f7f129500ee0008987121e00ec3ec86971df624e201dc03b04890bb6112917a813f027c92e913485cf147406242d388ca0aac0de42b9876e0ae2146c7550c124ff2145c4e704010a1e67f91910f1643142a4426b800225c204cc5a70b3e03b404c42458466240400088ff048a1f1c7718f7f11dd097612e88fd000223fc47482450f9e40b413585710af223ec8ba88ec84d7097447e86430ca9097600088ff048a1f1c77182331f8a2402122c233120216dc2ea8245243648347bc82ff0c12181447d869b22423fdc0b587a911d215c418282c711e23e5c0b642458466240490188f2846b191411d423391da08cc11a84ef11ee23bc31f800111fe18bc15188591df623a211ac24511ee08d447a800111fe3edc2b887770ef21e643e887b11ef223f42bc88fa848b000447f864911ea3c6c0b682d511d108ee82b80fb113108d611a84bb11ed08d6119848321a213e2119d12311fa08cc47b86411ec202bc7d488f48467448c3439052821f05448bd40138026043a052c0130149012600980488453004c1b542018026106a00ac013002907fe00982448037004c00d40c5802603120f7c0130645001e009800683d7004c26541e78026111a0edc013107d074600994088167004c05941a980262f2a0d2c0130779030e00980c2830f004c4654177802621ba04ec0130139059e0098b9482c3004c3d1415b80263cfa016c013005901fe009807e8253004c43940699b16355c2818d8880cf145428d8ed880cb359471f84851c91018e747867c809738c41628e72808f0a8c42c4013802600044134013802620bc2ea85b700ca018c03380690ff218e493a889d0fd9004e9ff881f00c6012c0348013102e3c8c3fc81db03f641dc2f6880b08a610dc723401380262004032806300ce01a479187f903b6206c93a401389d2202c32080470892519c3f380b10025047e2e287d503b504562eb9432822718f4401410f822610f40bb41058c7e2162057c38123be1952056c9cf060a2952052c51106d5027e25284612836441a047c14f01c2204a03cc5f11ed101be6ed86b31b6101ae12e84952285016e1d984508093131c3a8848126622cdc9a1401f877e23e2007c195001d00761d5807307ae1f8c1d7841303d9004e0358cbf00ca007400f8067024232843fb804919de0ad4009404980b633ac0258cd5009232bc1928cf703d60012035c05b19d6012c1958005050a1d1c3f9405b809601241f687f8802707bc66540058026373c26a8d6d00b600146d181911cbd00167378e6d0026373c26a8d6d00f234c40a0800526fe126489d806f1cca01ac07b934d29ce4d74a028c771cd6338472a80d3071611140f78dfe80d7004c6e784d51ada01e46988141000a12640bd806f1cca39a41c4806b01d247e499e8abb280a31dc21082491caa13d4143844518e237fa035c0131b9e13546b6806b00b501e60378e650026373c26a8d6d023e041c23b84731cd2398c73582ed091a1e7a037c05b0026373c26a8d6d0e0a01ae67081951cbd016e0098dcf09aa35b40358e6b028e001424c805b1a62057437b89bb212631dc0748e6919c20e540378e59064e395472f866d28a604846d1802901fa20745b394eb07f60bb43688e7126be1024259406f85fe126400280131b9e016c69886f705ce004c6e78499000a057489d826480b7004c6e78499000a13546b6806f1cb201e463b82e711da0ac472a94051e5603440748ce10106016c6388e2880f301bc00280131b9e12641bc832c80df004c6e784d51ada03fc0188005093244ec1938e551cbe19b4a7587d7107239c436986d10e3619d46ff806f00e6116c00280131b9e126419384d50cda35b407f8e551cbe1f5c369871b0cea37fc7d28c7700f239a40478ce109f61dd2047c0131b9e13546b680ff1caa397c3eb86d10d76020c069805b162e38a413486b080f300140098dcf064e13543368e551ada03fc72f87d70da61c6c33a8dff0da21aec36686c10e5601ac73594eb1ce200c40a38041072a037c7d8840903a601e467091bf1b462aec134832105be05ea03cc083259e2c5c73282690c0501be35d80050026373c24c8fa5227613546b6806b1cd6051c0209093039a105c73480d101d231dc1ca8ce11f62020c9678b170812399413481d30c0501ae0098dcf09aa35b4002849902ca39b40358e552126073473480e901de338463b84731a6203fc72f87d70da21aec97780791cdd01ae24c80050026373c73684731a62059426a8d6d039a0de4795832701a203a463b8e5919c2020c173805b000238a443e8676802701ac6d180131cd6001403791d91ad901be0098e6b1cda11cc698806f18ee036c047809388fe5262037c06b1b46)))) (q (q (q (ReplayFast.packedGroup 6 0xbc02280a31f621b140508dab007e067c8df91531a6d028e0508dab010a020c739803f02ae088c113807b1cb23a8c02e809d1d350286251803e810700fc0cf815480e303bc1ac405d88c63a5201fcdd900ba00fc0508e9d20d20cbc9dd8dab1d262c9c0418b2702a233bc045818d1cb208dc07c8071015609a413a93671c61028605081a7110902869628dab1bb233bc0c292c51b56376405f8e9f0c6211cc69b403f80ba376405f80a31d3200fc9dd8dab164e053c0988cef034a052405041a5836e1b7435a81a4829f376402e803f277636ac5938e93017e3a740a881b70dba1ad40418cef01160d9c58f92d304d23964718823724824fda041c1a704b900fe0518e99007e3a740478082807f3764739814f01463a6402e80bf258a36ac01f81b70dba1ad40988cef034b467c1fd8c7282630e7c0d392b700524af201fd2c51b560e7c02e8dd90302061495e803f19dd028e051813103022212098c0a3258a36ac0988d370202376405f92ae8263017492b40a39d3a0e2c041cdd9017e020c74e407b9ce6087c03d40839bb2054424f81be80bb376405f84830922127474e8e9902a201141c5925d1a6e00c40de80a30262320402e886d0d4501ee0d28e0880bb3a741c580451bb205445fe850120d23a7c041805d036a33bc1e183dd26563a54356873500f5020e6ec8e9d20d239cc69b8151000a020c111870726ba1b148df8daa836b39cc69b80311d3a4fec751822722f504c692e8d3709223a7424e8e990716376424180bf026241a474f934d036904c669b8e9d0716376424181c4814706f492e8d370062376405f81310145071695d81df01fa04040c0918d1b5506f692e8d3709223a7424e8e990716120c0aa81a3036b36ac08092d882ab2ff4133410da0d2536474f40bf81c6036c06a8e9b190249e467740a39ce6124474e849d1d320e2c0228dd902a2120c0c081df0d8e41a472c809d1f66089c75140a1a4ae34da047c395017e46f474d408399de376473980830302061415d8ea11b56043495e8e9d1bb20014017822301c240342498e9916ba023c356850120d24cac1e187a08107020c0508005029e03840da80ab0dbe09a41388ffb1c62028c35882e8828b3a541a680411d463a542428147071a159c0a28e59071a00bc3918b310aaa155c2ba83fb1c6245ec95580d319dd05161c6802f01ba0bb209fc13f028a01fc0aa8e728377038c06a8e9f1d364a6c67741a59ce608641138e3103763a8a0adc04509364ab474c415580fa01d409440f3a5de33ba073c54724f502fe1c583911d320cf474a409b9d46101c0e9822f17fa11940de87c10135029e2f791be80f70ce41c38348803b3fdc0aa835f003a188c23e83ad0b46172c6f983b7256613240ad807f279a039c2138355260100760e2807302aa03cc2e5835f1be61dc47fb8efd076e0fec1e181d506b607dc01185f1014e13249e68889003a0adc0398023014e0764122861d00e601ec82881a5017d07660c085a4838b172c1af8df31fee3bf41db815b279a47e41ad8c7103ee008c2f8907d02ff220c0b640cf819e26720adc3ab088201fa0aac0f308e6137c2e5835f1be63fdc77e83c3038a0eac22083e502b601fc09f815502ba0d6c638817f0cc62d9418591eb06ee2fe45cb8beb17862fdc5be8b1504320e441fa417f9dfa3fdc1d585cb06be37cc220807f02ba056c1db81dd0be205fa0e2c35f1dfa172c6f993cd04ca01cc2bd80a681e7172c1af83b707ee3eec07980a700464e220b3cffb0f39023e022838b011d042e1f0919481f74b0436a84850e4502f619e840f07be4c0c2b281d9068207b204fc22b02cd01b613f934e80bb22b4454841507c610a201fc029256d005e00093cf0c921984230889b20ae12ec87282db047603ec2708889002d007e488803f12ba090449d805d0c5e00043e585b716b22d443e3801f132209544a6401f9276253401f895d00ba16dc187806d11f2044400f403f80ba253404f83bf003e24ec3178857007d027e488800100ba24ec04f80bd25660d1c407898b06be138205ec09f0c8a198c085409f8c8a198c1698899024243347f8403f80b2264200ac01507860cfc19a833f078600fc26285250a42072c05e403f86d600fc19f81ef002a027c26283c309fe1184883840b0cc62e141b78b86813f13142dc84e71312423c3bb874f0efa0f341a38479038a4cc201fc33f098a00541e18375066a2264883809f09ce1914262903120ae0df401f9154813f0dd419f84c5013d0dfe0e3820086eb0cfc262800103de00542dc8375130e41ec91687dd13321df4321846886f31f3c3ee885a86eb3e540f7436b9136190432a836b000207bc2dc8571274a1eb47b18f2302da254c8228fdf13310dae8af889b03de00542dc833f21a215c49d287ab1f1a1d2c1b5433f800200541e1844b067d0dae1d880a51fe620cc2684353848a13b400f434ba79e0912088d3c702210cd619a80a51da102f622780bd07561e5a19ac44b07b60b9a198c5730bb907be0f7832283eb4f1c12241ef866207bc4bf833503ea12fc49b862f1292080442b81c7048907d60f7897f0baa51a44ba41ef878607bc2258977100a199427041ef83de0cc40fa9123099a21d20f7c331002a0f0c00c833503de148429280f7089e0eac86841ef83de14747684335866200541e1922e8663) (ReplayFast.packedGroup 6 0x3c01a81651576066ca728cef01b23a7c9bb937f227603d4000800509c211c41e18e95071e0824718821705321a741a782e8806b003c021802b1d3600a46ba80071a6e03fc0a080311bb200d40c082bb269e4314002841f02363a643628621042e0874422403580563a6c6ec80e30069003e0158e9b005235d40038d371b56003c6ec80e308f5003e6d5802b1d36003c6d580291aea001c69b80ff0282046c95186bf0d6a1b5c12281a119de3a4c0458045061a2ef2007c029001e35d2021c0291aea010c0b2804b030201346d5818f29ae33ba026c04b0086059474f80291aea4ddc74980e9032a33ba025c0430096066c122404b805235d40038d3701fe050408d86bf0d6a010c0b2826900563a6c6d5804519de03a4586404581b2499a021c02b00863a6a017c2bb005d010e0148d75000e34dc6ec80e301fe0504017803983163a4a015c02b1b5600e46ec80431d2500e60158dab1d3e536464080291aea001c69b80ff0282060c08d8b1b0d7e0f0c35a803880870ea407b816500fe04a410980291aea001c69b81411ce6171c16192f080730ea425b844b0e5a32041fd80f280570004750935d0052539c6ec82bb00563a7a01ac0291aea001c0498d36805f010c08d402b800e34dc9a684e119020f0c5928714800f001c0228daa800f00a46ba8007001f06447494007805235d4081800f00563a6c07b802f006a0ea409f8129024e001c1964035801e00ac74d80291aea3a749608ea11d32145c447400780563a6c00780291aea0ea4003809f009500be369871b005e3a74007802b1d3603dc0ae83a900fe084c0148d75027e04a473982d705863a4a017c00f00563a6c07b802f19de021474f402f805235d4081800f00563a6c045802f009e034c06b8c811cb200d40858e94806b00ac74d800f02ba027475186d30e361b340148d75006a38c401c8e99073a058473982c526f100e62ab80fa806b003c0158e9b01ee05740148d7500822ff42ef822b073a3a6419c80fb0d2215540e7820b050209ec0f9936a805f022c0148d75028e1b4435d86cd0206003c0158e9b01ee0574020926704d200bc72c809d1d46461c704823100fe0e8c1ce8e951d3200d419c80fb06c21a442aa8e31039e082a017c0291aea051c35d800f00563a6c07b815d00824b3471884ab1d460e6411292a909663a540f08c80805700e40228dab009a034400780f5000a03a467780ef190200bc4248e9d072a026c1fd807707fa3a641bd802b005235d40c780750146499c9668269041238c2051c00f009a03bc6408039008a36ac06880f5000a03a4677802f10923a741ca809b07f60ff474c910b1d2a0f2403b837b066e1ae439a83ca813700a46ba818f02064b2c35c86cf26ca4b0411282171d3202467518f3d1c610136424800f1d3e0134054408581463a82026ce9d072a00a46ba80410122051c04d8c8123e21ad406f80451b56021474f8039001e063c026409b8122003c74f8e9d072a00a46ba8147008a36ac01c804108ee3a5401a91f919de063c04580d90d261ad4026c0b51d4210dc02640919d3e3a740228dab001e05740148d75042611dc74a80911d462e2474c809b01533a8467780a38342237a04dc18f0859023619d8ea2809b02941df88de808b514c0074039801e514c750800f008a36ac01c8e95005235d408188491d3a0e440a38483009a45f41e0404d801e00a46ba8181031e26ec0748cee808b144474f400f801e212474e400f801e3a5401cc4771d3d003e2578dd91d42011400780291aea050c1c880391cb203c4026808d1ce6057c04d844302ee3a6483484850672211c9828dab078646ea04dcea30123088410d8e0918e238c2022c0e301aa3a6c67784150089023600780f117fa089c10f82191d46382471881d30ac202440f840399bb203840268223007239ca026c4af001e3a8408680291aea37640a1804125521b8c01a80a9036e3a640c08841057500e6112821d042e3824718809b2199003e75080291aea37640a18c8101b63a7c23984771d3a3a541c880ab20d2003c6d58103030601340518039011a3a6201cc00526d200e411282171d4615947184039805200e46ba40a3809a3a7c23980ab20d23a7423b8e950722376464080db01463a840148d750286010407c80bf090a3a64206839d23820dec0e8844d1d460cdc73983c3044e119a05fc04d1902003c6d580851bb200a46ba818302061adc36686d902e20b7c129404d9902003c6d58dd9005235d40c180db02860132007ce9f08e602ac83484771d2a3a7464080a31d4200a46ec810719de0aec05f80dd005235d40a1800e817f00a46ba840d267602fa007c0291aea2194749886b1fbe4da474c814523822f44002800f1c61037679b9056817f0fec20692ef08323a62055c01f01473a841148e9e8143122474a407181c601c474d408f81b606ec64040838aae38c2038c0db01aa01146408cef087e462a022cbfd01c2036c06a8e59190233bc8c5929107b20f9c13e402980523a8201fc51b1d3d00a601f819f110a00fc0cf8029008a320406980df01ba33bc74d8e59082a0a0c28b876509f900a60148c81008b00fc0388e9e8053020c7398e9d02a602846d5803f02ae067c0228e99093a023c99786a5005203f469b91bd1d36029c1e48e9502b601ec8f64045810639cc74e81530716)) (q (ReplayFast.packedGroup 6 0x51ac16e81a9055a012201cc6412192017402f8245126e3c6c0b680b100c2007c344946b1262179c01c893e80c3091449b816d0162140421b8287213213e4682405f80be4fcc49b405f8302017400c805f003e0d4c1bf405f92623c8c0b6805d127210dc2eb8fdf127e0ed41b284ad0c8d0176850816d0d0e24dc9e782451632007c0008941086e42441469144809f12fc1bf404d802a25c2015c30b0055012603b804880671084019404b87720d12022c5ad0131010e33182d2808312f4907403f8a320b9a013c027065900e60c080cc806703ac178402780060cba011c4c7099201fa004c0230cca0024183830313b5008e4f38a8506022952004c0ad1491000e00080090652000c4838953060e24c2004c329004603d4004815d039a164401340138dd61bc2004c0090656004c01986eb09460ca4001802700723e5c08e8001011100e689c819b230900d60b6811d006900ce194800328b200cc17a803080670cac01f40138026009a018c00106ed00be0cf8eba802700c41948003065639e4158800901ea440400986f10946154c7e093851209004e194945918e20be40cd933900c1002601883290656004c0139101005e000c73c814b1af61bc4a2c836904fe31c417c8cf71c1e4ce4643938501a60022017c4a3005d009e00083290055004e19480f50656004c0138039008244c401080c71c5e00cc675404186560ca40098027007222346b9403986d23c948808fdf06360322013c329000e004c018832b00720ad47018c711f8238bc01382c9226235ca01fc8550c3e061c32b403986520cac01c867b007e05e48808f971f824ce4701825b18f500e61958329008235cc1648e2f04fe33ac0ca8f23135d004e0188329058600e400982b10082010c8808f970f5e3f0499c81791abe096c62d404380723c8c0098031056200fa020c4a323263e5c850803f807e0c741878a5e807f26b418889ae807300c401c82b1002500e616082c3065200e488088bf06d2010418c803f135d010650c803fa30a128c6b2403980720c3418789a4807305b418c89ac806300c46a0832b058234d2018cd2b1a8231c40184035861a2592018c329000600c42518d1505c60cac69a945905f23494157893280633504687832b0eb5008e01188a7065608e4856402f85ee0aac898402b86ee001a014c16d048a0a3c18c894480470ca488280130046061c194832b06ee2154865402385360ca407a801306ee432c30f81ea80270ca400340118616001a005c3ad0a85001e0038003011e3762001c00717fa002c67780d901a6035c74d8c811cb23a8428b80031d3d002e8fc80071902037c74d8ea10342105428b8fa50ee9001e0148d75000e34dc07f8141023600ac74e80291aea004c2428e990906002c74d8ea1072a001c69b8141006201045fe86c51f62008c73984450432088c1138e091c62396475181d30aca180c00880e71dc209ec0f64023805235d402080071a6e00c40a0802b1d3a002c74d83950d8a3ec400984851d32120c01f90690656001411282170121004e0148d75000e34dc0a080ff00563a740058e9b072a004c67784b50ece1b2c01a83c080173a8400980291aea001c69b80ff0282002c0178dd8801700fc280800b111e3a62005c00b002600fc280802b1d3a00a46ba80071a6e0504020838b090a011401c80f700463a5422583c324b610aa01cc0071a6e00a46ba82bb08d9002e009802900563a746ba80391d3212141fd8cef000e34dc021800b057603dc0a08041008a008c74a856716610116018917a808700ac74e838b1d3200e62068ea08027004c75040238746013a009c03f0a0200ac74e8013070a0e543fe8e9a802700fc01580431d32012c74d90690342008c04a8abb02f63e2c00990ca804703a40158e9d005235d424280071a6e050401880411b5601741fd91f91902011402f807d074e013475180c7004600e4349873d0412020c1b64039807201ea02fc045000e34dc014805f1ae90176074802b1d3a00a46ba8485000e34dc9ee919123620204640805d009a017e097804f842601ec0b1807e809b00a46ba80071a6e03fc0a08031074e3a8c2fb8e59065609fc03d88091d25012e0158e9d005235d4242850126ba10546d5804b034246c43fe8c8107460eac0a2404b800e34dc0148d75009a3762021c03f0056001c69b80291aea010c0258dd920d24d746d5804d830611b2025c03f083e1404074931503421c149ee92b9190246446d5809710f600a46ba80071a6e03fc0a0804117fa3a6c74f804507de07b41f485130a8a152c04691ec808b00a46ba80071a6e050474a83c9014d010e20f850100563a740148d75000e34dc07f814109064ab474a811b0d8a1abc39b80431d3641a498a81a127ba320404092f8808703b41ce9317089a0cdc1e183ca807f00fc0158e9d005235d40038d3701fe05045fe92bb02360e541c8839907161afc74d8e951d463a64365812b017a38c41648e92807f00ac74e80291aea001c69b80ff028201042418ea1090a3a6408d86c5007e4b2495480a11d3500fe0148d75000e34dc07f814102361b243b7802b1d3a017c25c4039844a0cac72c4035832a3a4a015c0291aea001c69b80ff001e14040158dd900e24abc0158dd9005200e46ba402b807e003e750802b1d3600a46ba80071a6e050401880410086) (ReplayFast.packedGroup 6 0x1646a082b50fd2383a042c327220a00aa041cd41056a383a040c78d052901f67cb8249215d01ee142817e80df1f84037407789e220aa03ac5b7076a175c37e8437022a3edc20183ff0a0a142411280d7071a043a039c07506ad01c60008f970055017e1048f491ed101760019101041208341248f9704c64cf4074837100fd016679b8108807336346f6818b1d7100de062852a805300e448c805d003e00a448680591226017c1a38037122618b48d182cb0ae251dc2c0405f921a007c0089095122e18b47e483f3095e441c48740598052017401c891900220d7c02c83bb00be01cc3f1933280bf0d7c2e58df31dfa226c42e40599fee0d7c2e590b307ee0eac8f24029807224643308011076e17b402c85cb06be00a434540598072246402e80110002245c02c85710b024f249cf91770032495202cc91312324fcc8d183471136441c02c405d8072246402e84e91219017601c891907f6017402f8ff70ae24494a33813480bf017401c891907f6519c7ef85810269017601c8b19123100e684a89170efe00e40208f93121900e64899095122e18b405d88aa806f425448b402985f60fda008c029001a18bc01c84df006e033c3e38fa70022262422c8fb50b1e49144aa4011807200dc0088029001a246445d84df019e1f34381862f0cc6081c15082a906b6265c40781e9068e0afc08c92b2806f00a4006801109b2007c317864120ee11242f68037121a0fcc848834b121d00de77d87cf0efa190444d911d058d00a6008803909b2007c26f899d122e190483b84491fbe17442f6877f113608fc149899912fa19549d584370ae21ea42fe40118052094c22c84df0022258c48b8241006e09143da8952806f00e426f8011133a00a41298963122e09049f9897d1f6e1ddc1da877f0bae46ac9e08995224a2662014c4df0022258c48b824100722674330820705420ddc01b824527e600a44be403792c600dc34383b512f900a623084df0022245c01c899d005216cc2e0899506be3bf46f9911106e500a64b189170052254a01bcfcb0e4e45ba014c3b5005209147e58727078d00a69e384f302da179461b8f5a8023017c01484d9003e004401b805d121a0184190909103ea05b202ec05d069500de02f80290072137c80b891912fe171412083b50bae46640d6922a8023017c014803909be094c0089017123221844bf401184a6116401b87c71f4e40a44868305002100de791816d244200dc48685e50b6e48343038852806f171401b405f89be2424499830700210176120830502de3c7430a82eb0ef2182c3e88b50805300e402e891927e609144848f2302da00a4121890680bb01744a280390082017c316805d060a2d443e38fa71e1a185412293f312a9017e864899680bb010401c805d132e257c9f984cf0489017601c804109be18b402f816d00ba43244b2405f9e46405c008405d847e0c14153830d0ddd00e602e80390c72017a030c62f001900e602e806102da00e4331890705aa2524020894f0c5a3de477787c712963b8c1038fc505524f6c4a8403980722512030c039128a017448385c51f26252415c804107d2253c31688ab0c6a1e1c4a88461097a4acc92e835c80bf1d34006405d89be00e44b180610492245c02f86830fb61c343ee902d0cc600344a98639054601744c38207097a0aa41ad899522ea1ecc2b8899901964532030c4df122e017c34187dd02da178c030898728ca3e3c4be858712a61bec3c989990c8617a421d406189be00e448b805f12c61a0c3ee8799205a198c1e18483040e254c154800d06b626542e08ef122ea09342b8873f0226079202fc4df0072258c48b84d9003e198c1e185d512a618e408e831d1efe1f743ed800d205a1d64151805d05de081c154835b132a1ecc77884250e6648ea02ec45928ca2c3c4be81fd132900e626f8039122e017402f86830fb21c7c9b8895280bf137c01c813c80bb137c16f8376807300e402e831100be0c1448686830fb21a5c020884a80bf0c44153863907a9017601c82df09be1dcc1228949120e002408f9199057a1f1c1298ee301863f144a8403989be00e416f80090cd500e6418800d801a24dc01c89430002525c4a0400d80ee05b40308071126600e44a1805f001a24e422c805d0c6e44843e386651ef213840fe893c80ef00e44a1800d1272116402e863722421f1c2f18f8f1f020ecc3ee89350f32137c4a08f79127a44947fb893f0ae2411449840718072250c006893908b218dc89087c700ee24d400089411ef201c203bc0391286003449c8459211a1de43ef8fdd1261003601c8943001a13c4122807712661dcc03040778072250c000894100ee182430788aa80ef017c02e800109c2250433180391286081c15089310c722d54038c93d0083449400e400d8072250c02f8461008201c4122805d12620c7400084e1003a0032038c85100e224fc230804080e300e44a189310c7204cc0918fc50fba1f6c3cc870d10560d8c25087a500e215c449982a706220b34168849680e33f143ee87990aba044c0fc8b3d02d9017e01c89430baa00044a080710fb21a5c7bc893d0ee2014c02f40718072250c7d580390d02250a02ec05d00c300044a0405d8072250c2ea85b7022e24d41bc877d00ba18b43dd893c80bb00e402e894280bf24d4a34893880bb1a04455404989b2))) (q (q (ReplayFast.packedGroup 6 0x1a5c2db9216802304dc052400f864a226c12c400b8322363a000c00100ce05940e680e92276000c00a83f1271a017c142800e8003019c000800b107601cca4a8015000603148c081a102da01c4002400b80ce01cc0e1801100ce1154005802f000600040c080c503420a1406940118386000c008800b018a068403d4011802a0004013802f038600f400686630006059441b883b098e01fc8e78011068602cc02582fd033605cc0cc8175005a080c0b6875710fa02343bd400f8eae05b2000c00101320172000c165000203dc1d482db00fd0006193800f00020594018917100a200f416d802301d2003403d82890d6200d2007c051003100067918327001e05940189171000a194c02a828501d201f412780cb01a20c740004055806219440b291710ca600ac11691011f2e432c15592591e92017c04a805527b9014632984ba8063070c01840358106001a018c2db004500a614e80c100f100760458092802b094c018801d006e014400a826b005251941914029835e015a00ac0cd006e00740188029048200547cc805b02de00d461b405180c600c2014cb29005100d627582448063014406580b12436007402880cb12321f1c7868955006e090401a8f58803b00dc0438051003a00c4058401d80a200dc043801d011e0c1485e8955054e0412047c305217a1d0c3e3401d810e014401b801d011e0c143168678811f00dc04380510162007404d93ef019202d47e8800c803b014400e80b1006e021c018c031282602ea00ec037010e0c1415e8037010e0c140289199003a1f1c1368972810f014405e891900c700c415e403580a2255401b8035061e09140e384c503ce08044b984eb0029015e122817d017501460288245006e015c791816d001a0c4ca4480ba80c30a4c48340579e4601441228037227e05b2028c03700a24fcc7ef800d054a0c0c3179335160625ec31d885880a34fcc1918099003e3f7c05c804d086e0ed402b8051243a026a02bc63b066100de1728057003e036402b801f098a015c00f806304a6018427487ff0ff600dc0d981c70392000c02e8945027609140928d731032001447181530446039443f406380c2015c00f84e9097e191427181ff00ba1962030c057003e13a44b282e5087e045c4ab4057810e257c1728f790f8e14b4030805712ca018c04784ef04a6116400692451289023e03180571ec22592043c06105ca48343e886990f8e3e9c3e7874f00c6015c4b285b70a0201044ab830910e210e40408ff307a2115c309845f0bb2021c047406180c20b92031c2e512b202dc04b8062816f16dc172406392b2018c122909105c9018e02b896505ca16dc4ac8063012f1824018922a80c716dc91f80970222094a02bc2e50b6e015c172806312c218d406e8f7712ad018e05b895f0baa4494321857912ae45dc21c82530c6e2ce403140dd816e01044af40b785ca18b405b88aa81b32564a4b809912c903160e380d4814b0294037900d031102960c08137269e03aca6a824a812308fc2ec82930b763bec317920b0f9e444c12f86f50df61df4306863503c6091c13c82c70bfe024499581670aed011e31f804681333c8ca3382331632006405284e90302026406c8fa30e110296052915e813302648c880c481b7437ca2890dc81b301bc8c9874481af3ae41618e8881ab01cc76c40899e4a004a00ec01f016216dc04486670f9e1df48928ff70ae202c400f86fd003a25fa044cff70ae202c43049125003a25fc81490330df901d648c87610e0602c4006917512aa0a8c17982d1105a20a4058807512fe15c42b9899b0c8617a48bb865b277e262425783630a9d00f6239803d186a0b8201ec03d098a11cc0e18641042900f626280191376000c01e8663187611cc0d0808903ae301a01ec03d02ba009c14b8120807b000c19389bb005e210c0d0847301ae1a9c01e8619047a01ea01ec4f707f60ea40c084550786035401e40d78342000c03d800b0d7903568948251082606c2069c3150c0219a43264009849244b2000c00100110136000804c81a3000433b40cf80024e3a066c0010efd032e00090168193000441040c380022bfa05fc001155902f60008916817700044a940b98002266205ac001104902c6000899c815b000457540ab80022bca054c0011601029e0008ae68147000456f40a18002283204fc001061502760008a78813700044ca400b82ca002a00dc01b0371026684c91910a55006e000801b0c8a30d411d4097a41a1f3c3be87590b6e10dc92487c324fd024e080903d023500a6014890a812308fc37a83c5048d015602a8568811f0d1c2df90fe810b128c8ec820081033c8c0b640738002004427040719d7209cc681402f833a000c0388285033e00bc039816c80e3067c0388327001a49740408f290bf10206001819d033e065c0178071064e0704040925d011e00140e1820504c622040ea912904ae0212047c00d0d6202340b64081a14a448c8b08080811b0234139884c811b339c64e82b3198d02262d1941080e3067c038808900e200bc0cb819f0006070c0468209045a009a046c6b10afa521c05c4089a24644f401340858f122462038c19700e100ae000802a8103084409c4073907a33441378cdc80bb072c0e38245010a0a2404083270006058c7cb824900fa01cc02e4085864e001c0429101001a) (ReplayFast.packedGroup 5 0x914004806b02d10026007800901aa00fca0b400f8012493406a4009801e002406a914303fd002601580250012462400740098b4e16bc0048249008a108a009c4a328a244c2007c55103560912003cebb03263412002c4e7009d000e0e3828a8003004c00c86410002004c78d8003000a503c0b640038c8200040098f1b0132003c0018007004e0b6c14f80f90132005c0568a6d060e27fa00bc0731da900060008017003e020400986411e36457c7ef8b71004200bc0fd8e491c7212c42428319061a359412292570346069c6958da1003a3352017c01700420d9432086890bda2522016c0610009008600086411e363f7c5b8801701021a242f6859722be19840108eab1c7e07ec1378275000a33ec2188b4f0ac600b40d38db7191637942538d82800302640098001004619047ef8f1b05b6083c32986890bda0e0400b80730e39008e013800f0665005e00980190c8219542b886590042007c04080130d1217b42e88f1b1fbe0264330802302b2005c13780052382000c03482c9017e0b64529402d83424642011c15916e20192010c0130c821a242f68fdf015d007e3208013013209849f14017a1823aaa009c099002d004601780e922620084063400f8022007c0c0800f01aa0c94001809f00260624016806e8027198c0c080230b3e004c12582fd110a2152009c06d12aa004c016c40104ed004600f8181064a000c1488011001a00b418e8639019a166c2b881db0cb900b617f80bb0baa16dc317905711ae00ea011c0330861007e12280230baa0c9417f801f0b6e003431792430c6641543c3401f81aa0c94148801f01763dfc31c87dd0fb61df43b080cd022a208c191857109e219741778073095e00f2011c01f048a003c192802d0afe0bfc4cb80b12082008c3e787cd0f8e1d543c087ab205a3e9c03a402d801e00b42db85bb014100b600780d505220bfc0188115005a008c3af804100a213c402a858b0ba62bf4578804b20810156148800f022a014419282ff0bfe17eca18842f00aa282c57e8af10fa6410437c87c71f4e3ed42c9905d14ed01562b8865d095e15cc5778adb0c7611647d783b7090e048c1b1812d01122aaa028cae30cbe3efc5724041864a415c016800f05fe01042c585d314162bc48cc804b9e9e3ed2020c32520ae00b4011875f0062003c14885fb286215c432e8657095e18cc7fb81db152625a47928faf0246004a01ec0d71f5d00b61488031022a003c06a80a9014e174c27885fb2862033c01680a28063003c19287ad0f561cec7c68023007a00c482b908f015500f605480c301421ecc04e4031801e028c06a832520ae00b602084f68047)) (q (ReplayFast.packedGroup 3 0x1c00180010011000e0019209001900264aa86630c8a006c23084bd008606e427e814d06ba002a003c24502da000c18f8007001a18bc0489313120d001e17f800d23ea09140b6831f000e009c02c8fc10069001e001800d0c5e09140b68009000700ac3318003000d003e331800780e608d2001c4bf0c8a000c015804d0cc60122001c00300a6138c1a88085000d002e25e8461040e1f1c77187cf0f3219147d0899b022641141b1857100ee0b3c254400990ae00b2003cebb01aa0264004800b1b7e09140078011000d003e122800f006d002e6df824500163aea008c0110492004a007c31706dd002661d80d50402) (ReplayFast.packedGroup 2 0x180150002175400682ef27de1f6c3ec8f8d0d2e482405d845927e2423c2ac816b04d60f3c04d400180060004058898912aa003431780472411000e015800300020924002800700e63b6427e802900120734a0284c28013091401180db0071001e002801a8007000c0158005800a003a001c02b02da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28358 : (runProg 6 (evenMask 217) (s28358,get4 s28358 0) p28358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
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
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4057 := (m.poolC true [14, 25] [1] 0 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4061 := (m.poolC true [14, 26] [1] 0 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4195 := (m.poolC true [22, 26] [2] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4251 := (m.poolC true [22, 62] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h45 h46 h47 h56 h64 h78 h86 h90 h91 h95 h96 h106 h109 h120 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u124 (R u121 (R u106 Z2975 106) 121) 124)
  have u60 := (R u124 Z3052 124)
  have u61 := (R u57 (R u53 (R u45 Z3122 45) 53) 57)
  have good : Claims4 f s28358 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z3996 u14 14) u78 78),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z941,(R Z5160 u86 86),Z941,Z941⟩,⟨Z2000,(R Z6577 u95 95),Z2000,Z2000⟩,⟨(R (R u56 Z2884 56) u64 64),Z7516,(R (R u56 Z2884 56) u64 64),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨Z175,(R Z4265 u90 90),Z175,Z175⟩,⟨Z1162,(R Z5424 u91 91),Z1162,Z1162⟩,⟨(R (R u106 Z2188 106) u122 122),(R (R Z6847 u64 64) u128 128),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z7719 u46 46),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4750 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1505,Z5868,Z1505,Z1505⟩,⟨Z2454,(R (R Z7030 u64 64) u128 128),Z2454,Z2454⟩,Z3564⟩,⟨⟨Z705,(R (R Z4869 u14 14) u78 78),Z705,Z705⟩,⟨Z1816,Z6270,Z1816,Z1816⟩,⟨(R u124 Z2707 124),Z7272,(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3759⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4041 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z5215 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2023,Z6666,Z2023,Z2023⟩,⟨(R u121 Z2939 121),Z7568,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z228,(R Z4333 u91 91),Z228,Z228⟩,⟨Z1235,(R Z5488 u91 91),Z1235,Z1235⟩,⟨Z2235,(R (R Z6900 u64 64) u128 128),Z2235,Z2235⟩,⟨Z3353,(R (R (R Z7767 u47 47) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4772 u14 14) u78 78),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1574 u32 32),Z6022,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R Z2501 u128 128),(R (R Z7081 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3593⟩,⟨⟨Z740,(R Z4907 u86 86),Z740,Z740⟩,⟨(R u68 Z1854 68),(R Z6334 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2742 117),(R (R Z7331 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3803⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4102,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1032 53),Z5292,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2060,Z6717,Z2060,Z2060⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z7619 u46 46),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨Z317,Z4506,Z317,Z317⟩,⟨Z1346,Z5558,Z1346,Z1346⟩,⟨(R u124 Z2276 124),Z6949,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3413,(R (R Z7811 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z4797 u14 14) u78 78) u90 90),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u65 Z1698 65),Z6110,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2583,(R (R (R Z7144 u64 64) u95 95) u128 128),Z2583,Z2583⟩,Z3645⟩,⟨⟨(R u96 Z790 96),(R Z5059 u86 86),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R Z1919 u109 109),Z6402,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u53 Z2760 53),(R (R Z7397 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3861⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4188 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1099,(R Z5354 u90 90),Z1099,Z1099⟩,⟨(R u121 (R u106 Z2112 106) 121),(R (R Z6778 u64 64) u128 128),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7661,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4685,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1449,Z5737,Z1449,Z1449⟩,⟨(R (R Z2398 u78 78) u109 109),(R (R Z6981 u64 64) u128 128),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,Z3471⟩,⟨⟨(R u68 Z587 68),(R (R Z4821 u14 14) u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1761,Z6178,Z1761,Z1761⟩,⟨Z2646,Z7221,Z2646,Z2646⟩,Z3719⟩,⟨⟨Z864,(R (R Z5093 u86 86) u91 91),Z864,Z864⟩,⟨Z1963,(R Z6482 u47 47),Z1963,Z1963⟩,⟨(R u53 Z2820 53),Z7469,(R u53 Z2820 53),(R u53 Z2820 53)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4005 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z964 u91 91),(R Z5177 u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2005,(R (R Z6589 u47 47) u95 95),Z2005,Z2005⟩,⟨(R u57 Z2917 57),(R (R Z7530 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u1 Z182 1),(R Z4278 u90 90),(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1178,(R Z5443 u91 91),Z1178,Z1178⟩,⟨(R Z2212 u47 47),(R (R Z6862 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R (R Z3259 u95 95) u128 128),(R (R (R Z7729 u46 46) u64 64) u128 128),(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4754 u14 14) u78 78) u86 86),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u96 Z1530 96),Z5966,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7038,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3570⟩,⟨⟨Z710,(R (R Z4875 u14 14) u78 78),Z710,Z710⟩,⟨(R u4 Z1825 4),Z6286,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2725 53),(R (R Z7282 u64 64) u128 128),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3775⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4045 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),Z5224,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2027,(R Z6678 u47 47),Z2027,Z2027⟩,⟨(R u121 Z2944 121),(R (R Z7577 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4361 u91 91),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1279 121),(R Z5497 u91 91),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2239,Z6910,Z2239,Z2239⟩,⟨Z3372,(R Z7776 u95 95),Z3372,Z3372⟩⟩,⟨⟨Z515,(R (R Z4778 u14 14) u78 78),Z515,Z515⟩,⟨(R u96 Z1646 96),Z6042,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R Z2505 u128 128),Z7101,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3606⟩,⟨⟨(R Z752 u95 95),Z4936,(R Z752 u95 95),(R Z752 u95 95)⟩,⟨(R u68 Z1862 68),(R (R Z6348 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2747 117),(R Z7350 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3826⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4126 u86 86) u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1064 117),(R (R Z5313 u90 90) u91 91),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2071,Z6725,Z2071,Z2071⟩,⟨(R u121 Z3037 121),(R (R Z7626 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z329,Z4530,Z329,Z329⟩,⟨Z1358,Z5576,Z1358,Z1358⟩,⟨(R u124 (R u106 Z2284 106) 124),Z6957,(R u124 (R u106 Z2284 106) 124),(R u124 (R u106 Z2284 106) 124)⟩,⟨Z3420,(R (R (R Z7831 u47 47) u64 64) u128 128),Z3420,Z3420⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1734 u42 42),Z6122,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2602,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2602,Z2602⟩,Z3671⟩,⟨⟨(R u96 Z803 96),(R Z5066 u86 86),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1937,Z6425,Z1937,Z1937⟩,⟨(R u117 Z2784 117),(R Z7420 u47 47),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3874⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4196 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1129,(R Z5362 u90 90),Z1129,Z1129⟩,⟨(R u121 Z2125 121),Z6798,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3180 u61 61) u64 64),(R (R Z7677 u64 64) u128 128),(R (R Z3180 u61 61) u64 64),(R (R Z3180 u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R (R (R Z4733 u14 14) u78 78) u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R Z1471 u61 61),Z5796,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2435,Z6990,Z2435,Z2435⟩,Z3501⟩,⟨⟨Z595,(R (R Z4840 u14 14) u78 78),Z595,Z595⟩,⟨Z1788,Z6190,Z1788,Z1788⟩,⟨Z2660,Z7232,Z2660,Z2660⟩,Z3726⟩,⟨⟨Z882,(R (R Z5101 u86 86) u91 91),Z882,Z882⟩,⟨Z1967,Z6494,Z1967,Z1967⟩,⟨(R u117 Z2844 117),(R (R Z7478 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩,(R (R (R Z3977 u14 14) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4016 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z969 u91 91),(R Z5194 u90 90),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2010,Z6634,Z2010,Z2010⟩,⟨(R u57 Z2922 57),(R (R Z7545 u64 64) u128 128),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4294 u90 90),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1182,(R Z5449 u91 91),Z1182,Z1182⟩,⟨Z2222,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2222,Z2222⟩,⟨Z3319,(R (R Z7738 u47 47) u95 95),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4761 u14 14) u78 78) u86 86),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1566,Z5982,Z1566,Z1566⟩,⟨Z2484,Z7062,Z2484,Z2484⟩,Z3578⟩,⟨⟨Z717,(R (R Z4888 u14 14) u78 78),Z717,Z717⟩,⟨(R u4 Z1833 4),Z6298,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4053,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z5234,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2032,(R Z6694 u46 46),Z2032,Z2032⟩,⟨(R u57 Z2955 57),(R (R Z7596 u64 64) u128 128),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z301,Z4413,Z301,Z301⟩,⟨Z1300,Z5521,Z1300,Z1300⟩,⟨Z2249,Z6918,Z2249,Z2249⟩,⟨Z3378,(R (R Z7784 u47 47) u95 95),Z3378,Z3378⟩⟩,⟨⟨Z526,(R (R (R (R Z4784 u14 14) u78 78) u90 90) u91 91),Z526,Z526⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),Z6077,(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7117 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3632⟩,⟨⟨(R Z757 u95 95),(R Z4952 u91 91),(R Z757 u95 95),(R Z757 u95 95)⟩,⟨(R u53 Z1874 53),Z6362,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2752 117),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3830⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4142 u86 86),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R Z1070 u86 86),(R (R Z5320 u90 90) u91 91),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2080 u120 120),Z6737,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u124 Z3088 124),Z7637,(R u124 Z3088 124),(R u124 Z3088 124)⟩⟩,⟨⟨Z334,Z4549,Z334,Z334⟩,⟨Z1394,Z5662,Z1394,Z1394⟩,⟨(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R Z6968 u47 47),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2316 45) u46 46) u47 47) u61 61)⟩,⟨Z3427,(R (R (R Z7841 u47 47) u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u106 Z1740 106),Z6142,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2610 u122 122),(R Z7193 u95 95),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3677⟩,⟨⟨(R u1 Z814 1),(R (R Z5074 u86 86) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1948 u46 46),(R (R Z6446 u64 64) u128 128),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨Z2806,(R Z7435 u95 95),Z2806,Z2806⟩,Z3878⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4209,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1135,(R Z5401 u90 90),Z1135,Z1135⟩,⟨(R u106 Z2173 106),Z6808,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3204,(R (R Z7687 u64 64) u128 128),Z3204,Z3204⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4737 u14 14) u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1479,Z5810,Z1479,Z1479⟩,⟨Z2445,(R (R Z7005 u46 46) u95 95),Z2445,Z2445⟩,Z3528⟩,⟨⟨(R Z620 u14 14),(R (R Z4847 u14 14) u78 78),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1797,(R Z6218 u46 46),Z1797,Z1797⟩,⟨Z2666,(R Z7244 u46 46),Z2666,Z2666⟩,Z3733⟩,⟨⟨(R Z913 u86 86),(R Z5108 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1972,Z6510,Z1972,Z1972⟩,⟨(R u117 Z2848 117),(R (R Z7488 u64 64) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩,(R (R Z3982 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4025 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z978 4),(R Z5207 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z2014,Z6654,Z2014,Z2014⟩,⟨(R u121 Z2935 121),(R (R Z7560 u64 64) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4310 u90 90),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1203 u32 32),(R Z5463 u91 91),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2228,Z6894,Z2228,Z2228⟩,⟨Z3337,(R (R Z7753 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z440,(R (R (R Z4767 u14 14) u78 78) u86 86),Z440,Z440⟩,⟨Z1570,Z6002,Z1570,Z1570⟩,⟨Z2491,Z7071,Z2491,Z2491⟩,Z3585⟩,⟨⟨Z733,(R (R Z4896 u14 14) u78 78),Z733,Z733⟩,⟨(R u4 Z1838 4),(R Z6314 u95 95),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2738 117),(R Z7304 u47 47),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3789⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4064 u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),Z5257,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u56 Z2044 56),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u56 Z2044 56),(R u56 Z2044 56)⟩,⟨(R u57 Z3012 57),(R (R (R Z7604 u64 64) u95 95) u128 128),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z306,Z4489,Z306,Z306⟩,⟨Z1309,Z5531,Z1309,Z1309⟩,⟨(R (R Z2268 u42 42) u60 60),(R Z6937 u95 95),(R (R Z2268 u42 42) u60 60),(R (R Z2268 u42 42) u60 60)⟩,⟨Z3385,(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R Z543 u91 91),(R (R (R Z4790 u14 14) u78 78) u90 90),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u1 Z1663 1),(R (R Z6098 u64 64) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2560,(R Z7138 u95 95),Z2560,Z2560⟩,Z3639⟩,⟨⟨(R (R Z781 u14 14) u32 32),Z4995,(R (R Z781 u14 14) u32 32),(R (R Z781 u14 14) u32 32)⟩,⟨(R u117 Z1903 117),Z6382,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u56 (R u53 Z2756 53) 56),(R (R Z7387 u64 64) u128 128),(R u56 (R u53 Z2756 53) 56),(R u56 (R u53 Z2756 53) 56)⟩,Z3837⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4161 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1090,(R Z5328 u90 90),Z1090,Z1090⟩,⟨(R u57 (R u45 Z2095 45) 57),(R Z6761 u47 47),(R u57 (R u45 Z2095 45) 57),(R u57 (R u45 Z2095 45) 57)⟩,⟨(R (R u124 (R Z3101 u122 122) 124) u128 128),(R (R Z7651 u64 64) u128 128),(R (R u124 (R Z3101 u122 122) 124) u128 128),(R (R u124 (R Z3101 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u4 Z341 4),Z4613,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5692,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨(R u106 Z2385 106),Z6976,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨Z3443,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z3443,Z3443⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4815 u14 14) u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u106 Z1749 106),Z6162,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2634,Z7205,Z2634,Z2634⟩,Z3684⟩,⟨⟨(R u65 Z849 65),(R (R Z5087 u86 86) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1954,Z6469,Z1954,Z1954⟩,⟨(R u56 (R u53 Z2810 53) 56),(R (R Z7452 u64 64) u128 128),(R u56 (R u53 Z2810 53) 56),(R u56 (R u53 Z2810 53) 56)⟩,Z3882⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4230,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1153,(R Z5417 u90 90),Z1153,Z1153⟩,⟨(R (R u106 Z2183 106) u122 122),Z6833,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R Z3208 u128 128),(R (R (R Z7704 u64 64) u95 95) u128 128),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4744 u14 14) u78 78),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1497 u95 95),Z5846,(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R Z2449 u109 109),Z7010,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3534⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4853 u14 14) u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1808,(R (R Z6232 u64 64) u128 128),Z1808,Z1808⟩,⟨(R u124 Z2694 124),(R (R Z7262 u47 47) u95 95),(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3739⟩,⟨⟨Z917,(R Z5137 u86 86),Z917,Z917⟩,⟨Z1976,Z6552,Z1976,Z1976⟩,⟨(R (R u56 Z2880 56) u64 64),(R (R Z7500 u64 64) u128 128),(R (R u56 Z2880 56) u64 64),(R (R u56 Z2880 56) u64 64)⟩,(R (R (R Z3992 u14 14) u78 78) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4001 u14 14) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z944,(R Z5164 u86 86),Z944,Z944⟩,⟨(R Z2001 u47 47),(R Z6578 u95 95),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R (R u56 Z2885 56) u64 64),(R (R Z7521 u64 64) u128 128),(R (R u56 Z2885 56) u64 64),(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4269 u90 90),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1165,(R Z5425 u91 91),Z1165,Z1165⟩,⟨Z2189,(R Z6850 u95 95),Z2189,Z2189⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R Z7720 u47 47),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4751 u14 14) u78 78) u86 86),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1507,Z5954,Z1507,Z1507⟩,⟨Z2472,(R (R (R Z7033 u46 46) u64 64) u128 128),Z2472,Z2472⟩,Z3566⟩,⟨⟨Z706,(R (R Z4870 u14 14) u78 78),Z706,Z706⟩,⟨Z1817,Z6272,Z1817,Z1817⟩,⟨(R Z2715 u120 120),(R (R Z7277 u64 64) u128 128),(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4042 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R Z5216 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2024,(R (R Z6670 u64 64) u128 128),Z2024,Z2024⟩,⟨(R u121 Z2940 121),Z7572,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4334 u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u57 Z1239 57),(R Z5489 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2236,Z6901,Z2236,Z2236⟩,⟨Z3355,(R (R Z7768 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z493,(R (R Z4773 u14 14) u78 78),Z493,Z493⟩,⟨(R Z1577 u32 32),(R (R Z6026 u64 64) u128 128),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2502,(R Z7086 u95 95),Z2502,Z2502⟩,Z3594⟩,⟨⟨Z744,(R Z4920 u86 86),Z744,Z744⟩,⟨(R u68 Z1857 68),(R Z6338 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2743 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3806⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4113,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1038 53),Z5297,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2061,Z6719,Z2061,Z2061⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7620 u47 47),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨Z322,Z4509,Z322,Z322⟩,⟨Z1347,Z5566,Z1347,Z1347⟩,⟨(R u124 Z2278 124),(R Z6950 u95 95),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3415,(R (R Z7817 u64 64) u128 128),Z3415,Z3415⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4798 u14 14) u78 78) u90 90),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u65 Z1700 65),Z6114,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2585,(R Z7159 u46 46),Z2585,Z2585⟩,Z3647⟩,⟨⟨(R u96 Z792 96),(R Z5061 u86 86),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1924,Z6412,Z1924,Z1924⟩,⟨(R u53 Z2761 53),Z7406,(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3866⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4190 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1100,(R Z5356 u90 90),Z1100,Z1100⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6781,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R (R Z7666 u64 64) u128 128),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4686,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1450,Z5742,Z1450,Z1450⟩,⟨Z2432,(R Z6983 u95 95),Z2432,Z2432⟩,Z3472⟩,⟨⟨(R u68 Z589 68),(R (R Z4824 u14 14) u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1765,Z6182,Z1765,Z1765⟩,⟨Z2648,(R Z7223 u46 46),Z2648,Z2648⟩,Z3722⟩,⟨⟨Z875,(R (R Z5095 u86 86) u91 91),Z875,Z875⟩,⟨Z1964,(R (R Z6489 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u53 Z2821 53),(R Z7471 u47 47),(R u53 Z2821 53),(R u53 Z2821 53)⟩,Z3966⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4008 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z966,(R Z5186 u86 86),Z966,Z966⟩,⟨Z2007,(R (R (R Z6598 u64 64) u95 95) u128 128),Z2007,Z2007⟩,⟨(R u57 Z2918 57),(R Z7533 u95 95),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4286 u90 90),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R Z1179 u95 95),(R Z5445 u91 91),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨(R Z2214 u47 47),(R (R Z6868 u64 64) u128 128),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R (R Z3260 u95 95) u128 128),(R (R (R Z7731 u47 47) u64 64) u128 128),(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z4756 u14 14) u78 78) u86 86),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),Z5970,(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7047,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3574⟩,⟨⟨Z711,(R (R Z4883 u14 14) u78 78),Z711,Z711⟩,⟨(R u4 Z1827 4),(R (R Z6290 u64 64) u128 128),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),(R (R Z7286 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3776⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4046 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),Z5226,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2028,Z6682,Z2028,Z2028⟩,⟨(R (R u121 Z2945 121) u122 122),Z7582,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4362 u91 91),(R (R Z279 u78 78) u86 86),(R (R Z279 u78 78) u86 86)⟩,⟨(R u121 Z1280 121),(R Z5498 u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2240,Z6911,Z2240,Z2240⟩,⟨Z3373,(R (R (R Z7781 u64 64) u95 95) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z517,(R (R Z4779 u14 14) u78 78),Z517,Z517⟩,⟨(R u96 Z1649 96),Z6050,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2506 u128 128),(R (R Z7106 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3611⟩,⟨⟨(R Z754 u95 95),(R (R Z4937 u90 90) u91 91),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨(R u68 Z1863 68),Z6350,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2748 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3827⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4130 u86 86) u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5315 u90 90) u91 91),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2077 u120 120),Z6733,(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z3039 121),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z330,Z4534,Z330,Z330⟩,⟨Z1363,Z5656,Z1363,Z1363⟩,⟨(R u124 Z2285 124),(R (R Z6958 u64 64) u128 128),(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨Z3422,(R (R Z7832 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1735,Z6126,Z1735,Z1735⟩,⟨Z2605,(R (R Z7172 u64 64) u128 128),Z2605,Z2605⟩,Z3672⟩,⟨⟨(R u96 Z804 96),(R Z5068 u86 86),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1943,Z6426,Z1943,Z1943⟩,⟨(R u117 Z2785 117),(R (R Z7422 u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3875⟩⟩,⟨⟨⟨(R u68 Z164 68),Z4197,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1130,(R Z5366 u90 90),Z1130,Z1130⟩,⟨(R u106 Z2163 106),Z6799,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R Z7681 u64 64) u128 128),(R (R (R Z3181 u46 46) u61 61) u64 64),(R (R (R Z3181 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4734 u14 14) u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R Z1472 u61 61),Z5800,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2436,(R (R Z6991 u64 64) u128 128),Z2436,Z2436⟩,Z3503⟩,⟨⟨Z599,(R (R Z4842 u14 14) u78 78),Z599,Z599⟩,⟨Z1789,Z6202,Z1789,Z1789⟩,⟨Z2661,(R Z7235 u47 47),Z2661,Z2661⟩,Z3727⟩,⟨⟨Z885,(R Z5103 u86 86),Z885,Z885⟩,⟨Z1968,Z6496,Z1968,Z1968⟩,⟨(R u117 Z2845 117),(R (R Z7482 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩,(R (R (R Z3978 u14 14) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4021 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z970,(R Z5196 u90 90),Z970,Z970⟩,⟨Z2011,(R Z6642 u47 47),Z2011,Z2011⟩,⟨(R u57 Z2926 57),(R (R Z7551 u64 64) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4305 u90 90),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u56 Z1186 56),(R Z5453 u91 91),(R u56 Z1186 56),(R u56 Z1186 56)⟩,⟨Z2224,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2224,Z2224⟩,⟨Z3323,(R (R (R Z7740 u64 64) u95 95) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4762 u14 14) u78 78) u86 86),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1567,Z5986,Z1567,Z1567⟩,⟨Z2485,(R Z7065 u47 47),Z2485,Z2485⟩,Z3579⟩,⟨⟨Z719,(R (R Z4889 u14 14) u78 78),Z719,Z719⟩,⟨(R u4 Z1834 4),Z6302,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2735 53),Z7293,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4057 u90 90),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),Z5247,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u56 Z2033 56),(R (R (R Z6698 u46 46) u64 64) u128 128),(R u56 Z2033 56),(R u56 Z2033 56)⟩,⟨Z2999,(R Z7599 u95 95),Z2999,Z2999⟩⟩,⟨⟨Z302,Z4417,Z302,Z302⟩,⟨Z1302,Z5523,Z1302,Z1302⟩,⟨(R Z2264 u42 42),(R Z6923 u95 95),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3380,(R Z7785 u95 95),Z3380,Z3380⟩⟩,⟨⟨Z532,(R (R (R Z4785 u14 14) u78 78) u90 90),Z532,Z532⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),Z6078,(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7119 u95 95),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3633⟩,⟨⟨Z758,(R Z4965 u91 91),Z758,Z758⟩,⟨(R u53 (R u45 Z1879 45) 53),(R Z6366 u95 95),(R u53 (R u45 Z1879 45) 53),(R u53 (R u45 Z1879 45) 53)⟩,⟨Z2753,(R (R Z7376 u64 64) u128 128),Z2753,Z2753⟩,Z3831⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4143 u86 86),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1079,(R (R Z5322 u90 90) u91 91),Z1079,Z1079⟩,⟨(R Z2081 u120 120),Z6742,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u124 Z3098 124),(R Z7640 u47 47),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z335 4),Z4594,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1415 u32 32),Z5673,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),Z6969,(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2318 45) u46 46) u47 47) u61 61)⟩,⟨Z3428,(R (R Z7842 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u106 Z1743 106),Z6146,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2611 u122 122),Z7197,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3680⟩,⟨⟨(R u65 Z840 65),(R (R Z5076 u86 86) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1949 u46 46),Z6450,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u56 (R u53 Z2807 53) 56),Z7439,(R u56 (R u53 Z2807 53) 56),(R u56 (R u53 Z2807 53) 56)⟩,Z3879⟩⟩,⟨⟨⟨(R u68 Z168 68),Z4210,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1137,(R Z5402 u90 90),Z1137,Z1137⟩,⟨(R u106 Z2175 106),Z6812,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z3205 u122 122) u128 128),(R (R Z7696 u64 64) u128 128),(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4739 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1481,Z5816,Z1481,Z1481⟩,⟨Z2446,(R (R Z7006 u47 47) u95 95),Z2446,Z2446⟩,Z3530⟩,⟨⟨Z637,(R (R Z4848 u14 14) u78 78),Z637,Z637⟩,⟨Z1802,(R Z6222 u47 47),Z1802,Z1802⟩,⟨(R u56 Z2667 56),(R (R Z7247 u64 64) u128 128),(R u56 Z2667 56),(R u56 Z2667 56)⟩,Z3735⟩,⟨⟨(R Z914 u90 90),(R Z5114 u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1973,Z6526,Z1973,Z1973⟩,⟨(R Z2857 u120 120),Z7491,(R Z2857 u120 120),(R Z2857 u120 120)⟩,(R (R Z3984 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4026 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),(R Z5208 u91 91),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2018,(R Z6658 u46 46),Z2018,Z2018⟩,⟨(R u121 Z2936 121),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4321 u91 91),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 Z1213 96),(R Z5474 u91 91),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2230,Z6895,Z2230,Z2230⟩,⟨Z3341,(R (R Z7758 u64 64) u128 128),Z3341,Z3341⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R (R Z4768 u14 14) u78 78) u90 90),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨Z1571,Z6006,Z1571,Z1571⟩,⟨Z2493,Z7075,Z2493,Z2493⟩,Z3586⟩,⟨⟨Z735,(R (R Z4897 u14 14) u78 78),Z735,Z735⟩,⟨(R u68 Z1848 68),Z6322,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2739 117),(R (R Z7306 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3791⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4077,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),Z5263,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u56 Z2047 56),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u56 Z2047 56),(R u56 Z2047 56)⟩,⟨(R u57 Z3013 57),Z7606,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z310,Z4490,Z310,Z310⟩,⟨Z1310,Z5535,Z1310,Z1310⟩,⟨(R u106 Z2269 106),Z6940,(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨Z3386,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z3386,Z3386⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4792 u14 14) u78 78) u90 90),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u1 Z1668 1),(R (R Z6100 u64 64) u128 128),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2576,(R Z7139 u95 95),Z2576,Z2576⟩,Z3641⟩,⟨⟨(R (R Z782 u14 14) u32 32),Z5042,(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u117 Z1907 117),(R Z6390 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u56 (R u53 Z2757 53) 56),(R (R Z7391 u64 64) u128 128),(R u56 (R u53 Z2757 53) 56),(R u56 (R u53 Z2757 53) 56)⟩,Z3839⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4166 u86 86),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1093,(R Z5329 u90 90),Z1093,Z1093⟩,⟨(R u57 Z2097 57),(R (R Z6763 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u124 (R Z3102 u122 122) 124),(R Z7654 u95 95),(R u124 (R Z3102 u122 122) 124),(R u124 (R Z3102 u122 122) 124)⟩⟩,⟨⟨(R u4 Z345 4),Z4614,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u124 (R u96 Z1438 96) 124),Z5697,(R u124 (R u96 Z1438 96) 124),(R u124 (R u96 Z1438 96) 124)⟩,⟨(R u106 Z2386 106),(R Z6978 u46 46),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3446,(R (R (R Z7851 u46 46) u64 64) u128 128),Z3446,Z3446⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4817 u14 14) u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1750,(R (R Z6166 u64 64) u128 128),Z1750,Z1750⟩,⟨Z2635,Z7209,Z2635,Z2635⟩,Z3686⟩,⟨⟨(R u65 Z851 65),(R (R Z5088 u86 86) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1959,Z6470,Z1959,Z1959⟩,⟨(R u53 Z2817 53),(R (R (R Z7460 u64 64) u95 95) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,Z3883⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4245,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1156,(R Z5419 u91 91),Z1156,Z1156⟩,⟨(R (R u106 Z2185 106) u122 122),(R (R Z6838 u64 64) u128 128),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3211,Z7706,Z3211,Z3211⟩⟩,⟨⟨Z384,(R (R Z4745 u14 14) u78 78),Z384,Z384⟩,⟨Z1498,Z5852,Z1498,Z1498⟩,⟨(R Z2450 u109 109),(R (R Z7021 u64 64) u128 128),(R Z2450 u109 109),(R Z2450 u109 109)⟩,Z3540⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4854 u14 14) u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1813,Z6234,Z1813,Z1813⟩,⟨(R u124 Z2700 124),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3741⟩,⟨⟨Z935,(R Z5141 u86 86),Z935,Z935⟩,⟨Z1977,(R (R Z6566 u64 64) u128 128),Z1977,Z1977⟩,⟨(R (R u56 Z2881 56) u64 64),Z7506,(R (R u56 Z2881 56) u64 64),(R (R u56 Z2881 56) u64 64)⟩,(R (R Z3993 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4002 u14 14) u78 78),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z950,(R Z5173 u86 86),Z950,Z950⟩,⟨(R Z2003 u47 47),(R Z6582 u95 95),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2914 57),(R Z7522 u95 95),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4270 u90 90),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R Z1176 u95 95),(R Z5429 u91 91),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2198,(R (R Z6853 u47 47) u95 95),Z2198,Z2198⟩,⟨(R (R Z3237 u47 47) u61 61),(R (R Z7722 u64 64) u128 128),(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R (R Z4752 u14 14) u78 78) u86 86) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1509,Z5958,Z1509,Z1509⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z7035 u47 47) u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3568⟩,⟨⟨Z707,(R (R Z4871 u14 14) u78 78),Z707,Z707⟩,⟨Z1818,Z6274,Z1818,Z1818⟩,⟨(R u53 Z2721 53),(R Z7279 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4043 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z5221 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2025,(R (R Z6672 u64 64) u128 128),Z2025,Z2025⟩,⟨(R u121 Z2942 121),(R Z7574 u46 46),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4345 u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1242 57),(R Z5492 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2237,Z6902,Z2237,Z2237⟩,⟨Z3357,(R Z7770 u95 95),Z3357,Z3357⟩⟩,⟨⟨Z512,(R (R Z4775 u14 14) u78 78),Z512,Z512⟩,⟨(R u96 Z1643 96),Z6030,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R Z2503 u128 128),(R (R Z7094 u64 64) u128 128),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3595⟩,⟨⟨Z746,(R Z4921 u90 90),Z746,Z746⟩,⟨(R u68 Z1859 68),Z6342,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),(R Z7344 u95 95),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3808⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4122 u86 86),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 Z1043 53),Z5302,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2065,Z6720,Z2065,Z2065⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7621,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z327,Z4526,Z327,Z327⟩,⟨Z1349,Z5570,Z1349,Z1349⟩,⟨(R u124 (R u106 Z2280 106) 124),Z6953,(R u124 (R u106 Z2280 106) 124),(R u124 (R u106 Z2280 106) 124)⟩,⟨Z3417,(R (R Z7822 u64 64) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1706,Z6116,Z1706,Z1706⟩,⟨Z2598,(R (R Z7162 u64 64) u128 128),Z2598,Z2598⟩,Z3649⟩,⟨⟨Z793,(R Z5062 u86 86),Z793,Z793⟩,⟨Z1928,(R Z6414 u95 95),Z1928,Z1928⟩,⟨(R u53 Z2762 53),(R Z7408 u47 47),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3868⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4193 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1101,(R Z5357 u90 90),Z1101,Z1101⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6787,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3158,(R (R Z7672 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R u4 Z353 4),Z4689,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1461,Z5746,Z1461,Z1461⟩,⟨Z2433,Z6986,Z2433,Z2433⟩,Z3489⟩,⟨⟨(R u68 Z590 68),(R (R Z4825 u14 14) u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1782,Z6184,Z1782,Z1782⟩,⟨Z2649,(R (R Z7226 u64 64) u128 128),Z2649,Z2649⟩,Z3724⟩,⟨⟨Z877,(R (R Z5097 u86 86) u91 91),Z877,Z877⟩,⟨Z1965,(R (R Z6490 u64 64) u128 128),Z1965,Z1965⟩,⟨(R u53 Z2822 53),(R (R Z7473 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4013 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z967 u91 91),(R Z5192 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2008,(R (R Z6626 u64 64) u128 128),Z2008,Z2008⟩,⟨(R u57 Z2920 57),(R (R Z7536 u47 47) u95 95),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4289 u90 90),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1180 u95 95),(R Z5447 u91 91),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨(R Z2215 u47 47),(R (R Z6873 u64 64) u128 128),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R (R Z3261 u95 95) u128 128),(R Z7733 u95 95),(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z4757 u14 14) u78 78) u86 86),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1564,Z5974,Z1564,Z1564⟩,⟨Z2481,Z7048,Z2481,Z2481⟩,Z3575⟩,⟨⟨Z713,(R (R Z4884 u14 14) u78 78),Z713,Z713⟩,⟨(R u4 Z1828 4),(R (R Z6292 u64 64) u128 128),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3778⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4047 u14 14) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),Z5228,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2029,(R (R Z6686 u64 64) u128 128),Z2029,Z2029⟩,⟨(R u57 Z2951 57),(R Z7584 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4365 u91 91),(R (R Z280 u78 78) u86 86),(R (R Z280 u78 78) u86 86)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5501 u91 91),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2241,(R Z6914 u47 47),Z2241,Z2241⟩,⟨Z3375,(R Z7782 u95 95),Z3375,Z3375⟩⟩,⟨⟨Z518,(R (R Z4782 u14 14) u78 78),Z518,Z518⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),Z6054,(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7112,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3613⟩,⟨⟨(R Z755 u95 95),(R Z4938 u90 90),(R Z755 u95 95),(R Z755 u95 95)⟩,⟨(R u68 Z1864 68),Z6354,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2750 117),(R Z7362 u95 95),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3828⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4134 u86 86),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5316 u90 90) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2078,Z6734,Z2078,Z2078⟩,⟨(R u124 Z3086 124),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u124 Z3086 124),(R u124 Z3086 124)⟩⟩,⟨⟨Z332,Z4545,Z332,Z332⟩,⟨Z1364,Z5657,Z1364,Z1364⟩,⟨(R u124 Z2287 124),Z6965,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨Z3424,(R (R Z7836 u64 64) u128 128),Z3424,Z3424⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4806 u14 14) u78 78) u91 91),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1736 u42 42),Z6130,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2607 u122 122),(R Z7179 u95 95),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3674⟩,⟨⟨(R Z806 u78 78),(R Z5072 u86 86),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1945 u46 46),Z6430,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2787 117),Z7428,(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3876⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4199,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1132,(R Z5383 u90 90),Z1132,Z1132⟩,⟨(R u106 Z2164 106),Z6800,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z7684 u46 46) u64 64) u128 128),(R (R (R Z3182 u46 46) u61 61) u64 64),(R (R (R Z3182 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4735 u14 14) u78 78) u90 90),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R Z1473 u61 61),Z5801,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2437,Z6999,Z2437,Z2437⟩,Z3505⟩,⟨⟨Z613,(R (R Z4843 u14 14) u78 78),Z613,Z613⟩,⟨Z1790,Z6210,Z1790,Z1790⟩,⟨Z2663,(R (R Z7237 u64 64) u128 128),Z2663,Z2663⟩,Z3729⟩,⟨⟨Z888,(R Z5104 u86 86),Z888,Z888⟩,⟨Z1970,(R Z6498 u95 95),Z1970,Z1970⟩,⟨(R u117 Z2846 117),(R (R (R Z7485 u46 46) u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩,(R (R (R Z3980 u14 14) u78 78) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4023 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z973 4),(R Z5199 u90 90),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z2012,Z6646,Z2012,Z2012⟩,⟨(R u57 Z2928 57),(R Z7554 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4306 u90 90),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u56 Z1195 56),(R Z5457 u91 91),(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2225,(R (R Z6883 u64 64) u128 128),Z2225,Z2225⟩,⟨Z3325,(R (R Z7747 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4763 u14 14) u78 78) u86 86),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1568,Z5992,Z1568,Z1568⟩,⟨Z2487,(R (R Z7067 u64 64) u128 128),Z2487,Z2487⟩,Z3581⟩,⟨⟨Z722,(R (R Z4892 u14 14) u78 78),Z722,Z722⟩,⟨(R u4 Z1836 4),Z6306,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R (R u53 Z2736 53) u61 61),Z7296,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩,Z3786⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4058 u90 90),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),Z5251,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2035,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2035,Z2035⟩,⟨(R u57 Z3010 57),(R (R Z7601 u46 46) u95 95),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z303,Z4469,Z303,Z303⟩,⟨Z1305,Z5525,Z1305,Z1305⟩,⟨(R (R Z2266 u42 42) u60 60),(R (R Z6931 u64 64) u128 128),(R (R Z2266 u42 42) u60 60),(R (R Z2266 u42 42) u60 60)⟩,⟨Z3382,(R (R (R Z7786 u64 64) u95 95) u128 128),Z3382,Z3382⟩⟩,⟨⟨(R Z540 u91 91),(R (R (R Z4787 u14 14) u78 78) u90 90),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z6086 u46 46),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7127 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3635⟩,⟨⟨(R (R Z779 u14 14) u32 32),Z4973,(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u53 (R u45 Z1885 45) 53),Z6370,(R u53 (R u45 Z1885 45) 53),(R u53 (R u45 Z1885 45) 53)⟩,⟨(R u56 (R u53 Z2754 53) 56),(R Z7380 u47 47),(R u56 (R u53 Z2754 53) 56),(R u56 (R u53 Z2754 53) 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4146 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1087,(R (R Z5325 u90 90) u91 91),Z1087,Z1087⟩,⟨(R Z2082 u120 120),Z6750,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R Z7642 u64 64) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128),(R (R u124 (R Z3099 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u4 Z339 4),Z4597,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1418 u60 60),Z5679,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R Z6970 u64 64) u128 128),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61),(R (R (R (R u45 Z2319 45) u46 46) u47 47) u61 61)⟩,⟨Z3430,(R (R (R Z7845 u46 46) u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1744,Z6150,Z1744,Z1744⟩,⟨Z2613,(R Z7199 u47 47),Z2613,Z2613⟩,Z3682⟩,⟨⟨(R u65 Z843 65),(R (R Z5081 u86 86) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1950 u46 46),(R Z6458 u95 95),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u56 (R u53 Z2808 53) 56),(R Z7441 u47 47),(R u56 (R u53 Z2808 53) 56),(R u56 (R u53 Z2808 53) 56)⟩,Z3880⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4217,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1146,(R Z5407 u90 90),Z1146,Z1146⟩,⟨(R u106 Z2177 106),Z6823,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3206 u122 122) u128 128),(R Z7699 u95 95),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4740 u14 14) u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1495 u95 95),Z5838,(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2447,(R Z7007 u95 95),Z2447,Z2447⟩,Z3531⟩,⟨⟨Z639,(R (R Z4850 u14 14) u78 78),Z639,Z639⟩,⟨Z1803,Z6226,Z1803,Z1803⟩,⟨Z2670,(R (R Z7256 u64 64) u128 128),Z2670,Z2670⟩,Z3737⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5131 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1974,(R (R Z6530 u64 64) u128 128),Z1974,Z1974⟩,⟨(R u56 Z2865 56),Z7495,(R u56 Z2865 56),(R u56 Z2865 56)⟩,(R (R (R Z3986 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4029 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z982 4),(R Z5210 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2020,(R Z6661 u47 47),Z2020,Z2020⟩,⟨(R u121 Z2937 121),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4322 u91 91),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 Z1216 96),(R Z5476 u91 91),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2233,(R Z6898 u47 47),Z2233,Z2233⟩,⟨Z3351,(R (R Z7762 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R Z464 u42 42),(R (R (R Z4769 u14 14) u78 78) u91 91),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨Z1572,Z6010,Z1572,Z1572⟩,⟨Z2495,Z7076,Z2495,Z2495⟩,Z3589⟩,⟨⟨Z736,(R (R Z4903 u14 14) u78 78),Z736,Z736⟩,⟨(R u68 Z1851 68),Z6326,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),(R Z7317 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3794⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4085,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,Z5267,Z1023,Z1023⟩,⟨Z2052,(R (R Z6710 u64 64) u128 128),Z2052,Z2052⟩,⟨(R u57 Z3014 57),Z7612,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z315,Z4494,Z315,Z315⟩,⟨Z1312,Z5536,Z1312,Z1312⟩,⟨(R u124 (R u106 Z2271 106) 124),(R Z6943 u47 47),(R u124 (R u106 Z2271 106) 124),(R u124 (R u106 Z2271 106) 124)⟩,⟨Z3390,(R (R (R Z7796 u64 64) u95 95) u128 128),Z3390,Z3390⟩⟩,⟨⟨(R Z545 u91 91),(R (R (R Z4793 u14 14) u78 78) u90 90),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u65 Z1689 65),Z6102,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2581,(R Z7140 u95 95),Z2581,Z2581⟩,Z3642⟩,⟨⟨(R Z783 u32 32),(R (R Z5057 u86 86) u90 90),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u117 Z1909 117),Z6394,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2758 53),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3840⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4181 u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1097,(R Z5333 u90 90),Z1097,Z1097⟩,⟨(R u57 Z2099 57),Z6768,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R Z7656 u46 46) u95 95),(R (R u124 (R Z3104 u122 122) 124) u128 128),(R (R u124 (R Z3104 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u4 Z346 4),Z4617,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u124 (R u96 Z1439 96) 124),Z5701,(R u124 (R u96 Z1439 96) 124),(R u124 (R u96 Z1439 96) 124)⟩,⟨Z2388,(R Z6979 u47 47),Z2388,Z2388⟩,⟨Z3469,(R (R (R Z7852 u47 47) u64 64) u128 128),Z3469,Z3469⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4819 u14 14) u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u106 Z1752 106),Z6170,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2639,(R Z7212 u47 47),Z2639,Z2639⟩,Z3691⟩,⟨⟨(R u65 Z854 65),(R (R Z5090 u86 86) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1961,Z6474,Z1961,Z1961⟩,⟨(R u53 Z2818 53),(R Z7465 u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,Z3884⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4251,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1158,(R Z5420 u91 91),Z1158,Z1158⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z6839 u95 95),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z7712,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4746 u14 14) u78 78),Z387,Z387⟩,⟨(R Z1499 u95 95),Z5856,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2451 u109 109),(R Z7023 u46 46),(R Z2451 u109 109),(R Z2451 u109 109)⟩,Z3550⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4857 u14 14) u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1814,Z6256,Z1814,Z1814⟩,⟨(R u124 Z2701 124),Z7265,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3756⟩,⟨⟨Z938,(R Z5143 u86 86),Z938,Z938⟩,⟨Z1984,(R (R Z6568 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u56 Z2882 56),(R Z7509 u47 47),(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R (R Z3994 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4004 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z956,(R Z5176 u86 86),Z956,Z956⟩,⟨Z2004,(R (R Z6588 u46 46) u95 95),Z2004,Z2004⟩,⟨(R u57 Z2916 57),(R Z7528 u47 47),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4277 u90 90),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R Z1177 u95 95),(R Z5430 u91 91),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨(R Z2210 u47 47),(R (R (R Z6855 u64 64) u95 95) u128 128),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3258 u128 128),(R (R Z7726 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z4753 u14 14) u78 78) u86 86) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1518,Z5962,Z1518,Z1518⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R Z7036 u64 64) u128 128),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3569⟩,⟨⟨Z708,(R (R Z4874 u14 14) u78 78),Z708,Z708⟩,⟨(R u4 Z1822 4),(R Z6280 u46 46),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2724 53),(R Z7280 u47 47),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4044 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),Z5223,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z2026,(R Z6674 u46 46),Z2026,Z2026⟩,⟨(R u121 Z2943 121),(R Z7575 u47 47),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4346 u91 91),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),(R Z5493 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2238,(R Z6908 u95 95),Z2238,Z2238⟩,⟨Z3359,(R (R (R Z7775 u64 64) u95 95) u128 128),Z3359,Z3359⟩⟩,⟨⟨Z514,(R (R Z4777 u14 14) u78 78),Z514,Z514⟩,⟨(R u96 Z1644 96),Z6038,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R Z2504 u128 128),(R Z7098 u95 95),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3596⟩,⟨⟨Z749,Z4923,Z749,Z749⟩,⟨(R u68 Z1860 68),(R (R Z6346 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),Z7347,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3823⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4124 u86 86),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1062 117),Z5306,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2067,Z6721,Z2067,Z2067⟩,⟨(R u121 Z3036 121),(R (R Z7622 u64 64) u128 128),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z328,Z4529,Z328,Z328⟩,⟨Z1352,Z5571,Z1352,Z1352⟩,⟨(R u124 (R u106 Z2282 106) 124),(R Z6956 u47 47),(R u124 (R u106 Z2282 106) 124),(R u124 (R u106 Z2282 106) 124)⟩,⟨Z3418,(R (R (R Z7829 u46 46) u64 64) u128 128),Z3418,Z3418⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4801 u14 14) u78 78) u91 91),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨Z2599,(R (R Z7166 u64 64) u128 128),Z2599,Z2599⟩,Z3651⟩,⟨⟨(R u96 Z794 96),(R Z5064 u86 86),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1931,Z6422,Z1931,Z1931⟩,⟨(R u53 Z2763 53),(R (R Z7410 u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3873⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4195 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1102,(R Z5358 u90 90),Z1102,Z1102⟩,⟨(R u121 Z2123 121),(R Z6797 u95 95),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3179 u46 46) u61 61) u64 64),(R Z7674 u46 46),(R (R (R Z3179 u46 46) u61 61) u64 64),(R (R (R Z3179 u46 46) u61 61) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),Z4729,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1469 u61 61),Z5752,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2434,(R Z6989 u47 47),Z2434,Z2434⟩,Z3495⟩,⟨⟨(R u68 Z592 68),(R (R Z4838 u14 14) u78 78),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1787,Z6186,Z1787,Z1787⟩,⟨Z2659,Z7228,Z2659,Z2659⟩,Z3725⟩,⟨⟨Z879,(R (R Z5100 u86 86) u91 91),Z879,Z879⟩,⟨Z1966,(R (R Z6492 u64 64) u128 128),Z1966,Z1966⟩,⟨(R u117 Z2843 117),Z7474,(R u117 Z2843 117),(R u117 Z2843 117)⟩,(R (R Z3976 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4014 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z968 u91 91),(R (R Z5193 u90 90) u91 91),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨Z2009,Z6630,Z2009,Z2009⟩,⟨(R u57 Z2921 57),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4290 u90 90),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1181 u95 95),(R Z5448 u91 91),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2220,(R (R Z6877 u64 64) u128 128),Z2220,Z2220⟩,⟨(R Z3263 u95 95),(R Z7735 u95 95),(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4759 u14 14) u78 78) u86 86),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1565,Z5978,Z1565,Z1565⟩,⟨Z2482,(R (R Z7052 u64 64) u128 128),Z2482,Z2482⟩,Z3577⟩,⟨⟨Z716,(R (R Z4887 u14 14) u78 78),Z716,Z716⟩,⟨(R u4 Z1831 4),Z6294,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4048 u14 14) u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),Z5229,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2030,(R (R Z6690 u46 46) u47 47),Z2030,Z2030⟩,⟨(R u57 Z2953 57),(R (R Z7587 u64 64) u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z281,Z4402,Z281,Z281⟩,⟨Z1299,(R Z5502 u91 91),Z1299,Z1299⟩,⟨Z2242,(R (R Z6916 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3376,(R (R Z7783 u46 46) u95 95),Z3376,Z3376⟩⟩,⟨⟨Z523,(R (R Z4783 u14 14) u78 78),Z523,Z523⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),Z6074,(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7115 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3620⟩,⟨⟨(R Z756 u95 95),(R Z4951 u90 90),(R Z756 u95 95),(R Z756 u95 95)⟩,⟨Z1871,Z6358,Z1871,Z1871⟩,⟨(R u117 Z2751 117),(R Z7364 u95 95),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3829⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4141 u86 86),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u117 Z1069 117),(R (R Z5318 u90 90) u91 91),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z2079 u120 120),Z6736,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u124 Z3087 124),(R (R Z7632 u64 64) u128 128),(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z333,Z4546,Z333,Z333⟩,⟨Z1367,Z5658,Z1367,Z1367⟩,⟨(R u45 Z2313 45),(R Z6967 u46 46),(R u45 Z2313 45),(R u45 Z2313 45)⟩,⟨Z3425,(R (R (R Z7839 u46 46) u64 64) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1738 u42 42),(R Z6134 u95 95),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R Z2608 u122 122),(R (R Z7187 u64 64) u128 128),(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3675⟩,⟨⟨Z811,(R (R (R Z5073 u86 86) u90 90) u91 91),Z811,Z811⟩,⟨(R Z1946 u46 46),Z6442,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R (R Z2805 u86 86) u120 120),(R (R Z7433 u64 64) u128 128),(R (R Z2805 u86 86) u120 120),(R (R Z2805 u86 86) u120 120)⟩,Z3877⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4206,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1134,(R Z5398 u90 90),Z1134,Z1134⟩,⟨(R u106 Z2167 106),(R (R Z6805 u64 64) u128 128),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R Z3183 u46 46) u61 61),(R (R (R Z7686 u47 47) u64 64) u128 128),(R (R Z3183 u46 46) u61 61),(R (R Z3183 u46 46) u61 61)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4736 u14 14) u78 78) u91 91),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1478,Z5806,Z1478,Z1478⟩,⟨Z2444,(R (R Z7000 u64 64) u128 128),Z2444,Z2444⟩,Z3527⟩,⟨⟨(R u45 Z615 45),(R (R Z4844 u14 14) u78 78),(R u45 Z615 45),(R u45 Z615 45)⟩,⟨Z1796,Z6214,Z1796,Z1796⟩,⟨Z2665,Z7242,Z2665,Z2665⟩,Z3732⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R Z5106 u86 86),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨Z1971,Z6502,Z1971,Z1971⟩,⟨(R u117 Z2847 117),(R (R (R Z7487 u47 47) u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩,(R (R Z3981 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4024 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),(R Z5202 u90 90),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2013,(R (R Z6650 u64 64) u128 128),Z2013,Z2013⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7556 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4309 u90 90),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u56 Z1198 56),(R Z5462 u91 91),(R u56 Z1198 56),(R u56 Z1198 56)⟩,⟨Z2226,Z6890,Z2226,Z2226⟩,⟨Z3331,(R Z7751 u47 47),Z3331,Z3331⟩⟩,⟨⟨Z436,(R (R (R Z4766 u14 14) u78 78) u86 86),Z436,Z436⟩,⟨Z1569,(R Z5994 u95 95),Z1569,Z1569⟩,⟨Z2489,Z7068,Z2489,Z2489⟩,Z3582⟩,⟨⟨Z732,(R (R Z4893 u14 14) u78 78),Z732,Z732⟩,⟨(R u4 Z1837 4),Z6312,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2737 117),(R Z7298 u95 95),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3787⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4061 u91 91),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),Z5252,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u56 Z2038 56),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u56 Z2038 56),(R u56 Z2038 56)⟩,⟨(R u57 Z3011 57),(R (R Z7602 u47 47) u95 95),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z304,Z4477,Z304,Z304⟩,⟨Z1308,Z5526,Z1308,Z1308⟩,⟨(R Z2267 u60 60),Z6934,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3384,(R (R (R Z7790 u64 64) u95 95) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z541,(R (R (R Z4788 u14 14) u78 78) u90 90),Z541,Z541⟩,⟨Z1659,Z6094,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7136 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3637⟩,⟨⟨(R Z780 u14 14),Z4978,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u117 Z1900 117),Z6378,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u56 (R u53 Z2755 53) 56),(R (R Z7382 u64 64) u128 128),(R u56 (R u53 Z2755 53) 56),(R u56 (R u53 Z2755 53) 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4154 u86 86),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1088,(R (R Z5326 u90 90) u91 91),Z1088,Z1088⟩,⟨Z2083,Z6754,Z2083,Z2083⟩,⟨(R (R u124 (R Z3100 u122 122) 124) u128 128),(R Z7649 u47 47),(R (R u124 (R Z3100 u122 122) 124) u128 128),(R (R u124 (R Z3100 u122 122) 124) u128 128)⟩⟩,⟨⟨(R u4 Z340 4),Z4598,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R Z1419 u32 32) u60 60),Z5687,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨(R (R (R u45 Z2320 45) u46 46) u61 61),Z6972,(R (R (R u45 Z2320 45) u46 46) u61 61),(R (R (R u45 Z2320 45) u46 46) u61 61)⟩,⟨Z3441,(R (R (R Z7847 u47 47) u64 64) u128 128),Z3441,Z3441⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4814 u14 14) u78 78),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u106 Z1746 106),(R Z6158 u47 47),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2623,(R (R Z7201 u64 64) u128 128),Z2623,Z2623⟩,Z3683⟩,⟨⟨(R u65 Z845 65),(R (R Z5083 u86 86) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1952,Z6466,Z1952,Z1952⟩,⟨(R u56 (R u53 Z2809 53) 56),(R (R Z7443 u64 64) u128 128),(R u56 (R u53 Z2809 53) 56),(R u56 (R u53 Z2809 53) 56)⟩,Z3881⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4218,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1151,(R Z5411 u90 90),Z1151,Z1151⟩,⟨(R u106 Z2180 106),(R (R Z6828 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3207 u122 122) u128 128),(R (R Z7702 u47 47) u95 95),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4742 u14 14) u78 78),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1496 u95 95),Z5842,(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R Z2448 u109 109),(R (R (R Z7008 u64 64) u95 95) u128 128),(R Z2448 u109 109),(R Z2448 u109 109)⟩,Z3533⟩,⟨⟨(R Z646 u78 78),(R (R Z4852 u14 14) u78 78),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1805,(R (R Z6230 u64 64) u128 128),Z1805,Z1805⟩,⟨(R Z2690 u60 60),(R Z7259 u95 95),(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z3738⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z5133 u86 86),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨Z1975,Z6540,Z1975,Z1975⟩,⟨(R u56 Z2878 56),Z7496,(R u56 Z2878 56),(R u56 Z2878 56)⟩,(R (R (R Z3988 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4032 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),(R Z5213 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2021,(R Z6662 u47 47),Z2021,Z2021⟩,⟨(R u121 Z2938 121),(R (R Z7566 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z225,(R Z4325 u91 91),Z225,Z225⟩,⟨(R (R Z1231 u86 86) u120 120),(R Z5480 u91 91),(R (R Z1231 u86 86) u120 120),(R (R Z1231 u86 86) u120 120)⟩,⟨Z2234,Z6899,Z2234,Z2234⟩,⟨Z3352,(R (R (R Z7765 u46 46) u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R (R Z4770 u14 14) u78 78),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1573,(R Z6018 u47 47),Z1573,Z1573⟩,⟨Z2498,Z7077,Z2498,Z2498⟩,Z3591⟩,⟨⟨Z738,(R (R Z4905 u86 86) u90 90),Z738,Z738⟩,⟨(R u68 Z1853 68),Z6330,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R (R Z7319 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3801⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4097,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1027 53),Z5278,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2058,Z6716,Z2058,Z2058⟩,⟨(R u57 Z3015 57),(R (R Z7617 u64 64) u128 128),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z316,Z4505,Z316,Z316⟩,⟨Z1313,Z5553,Z1313,Z1313⟩,⟨(R u124 Z2274 124),(R (R Z6945 u64 64) u128 128),(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3412,(R (R Z7807 u64 64) u128 128),Z3412,Z3412⟩⟩,⟨⟨Z546,(R (R (R Z4794 u14 14) u78 78) u90 90),Z546,Z546⟩,⟨(R u65 Z1692 65),Z6106,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2582,(R (R Z7142 u47 47) u95 95),Z2582,Z2582⟩,Z3644⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5058 u86 86) u91 91),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u117 Z1913 117),(R (R Z6398 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3854⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4182 u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1098,(R Z5339 u90 90),Z1098,Z1098⟩,⟨(R u57 (R u45 Z2100 45) 57),(R Z6770 u95 95),(R u57 (R u45 Z2100 45) 57),(R u57 (R u45 Z2100 45) 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R (R Z7659 u64 64) u95 95) u128 128),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),Z4674,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1447,Z5707,Z1447,Z1447⟩,⟨(R u106 Z2391 106),Z6980,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3470⟩,⟨⟨(R u68 Z586 68),(R (R Z4820 u14 14) u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u106 Z1755 106),Z6174,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2645,(R (R Z7214 u64 64) u128 128),Z2645,Z2645⟩,Z3718⟩,⟨⟨Z859,(R (R Z5091 u86 86) u91 91),Z859,Z859⟩,⟨Z1962,(R Z6478 u46 46),Z1962,Z1962⟩,⟨(R u53 Z2819 53),Z7468,(R u53 Z2819 53),(R u53 Z2819 53)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4254 u90 90) u91 91),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1161,(R Z5422 u91 91),Z1161,Z1161⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z6845 u47 47),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z7717 u64 64) u128 128),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4749 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1500,Z5862,Z1500,Z1500⟩,⟨(R Z2453 u109 109),(R (R Z7026 u64 64) u128 128),(R Z2453 u109 109),(R Z2453 u109 109)⟩,Z3563⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4858 u14 14) u78 78),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1815,Z6266,Z1815,Z1815⟩,⟨(R u124 Z2706 124),Z7266,(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3758⟩,⟨⟨Z940,(R Z5158 u86 86),Z940,Z940⟩,⟨(R Z1998 u47 47),(R Z6574 u95 95),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R (R u56 Z2883 56) u64 64),(R (R Z7511 u64 64) u128 128),(R (R u56 Z2883 56) u64 64),(R (R u56 Z2883 56) u64 64)⟩,(R (R Z3995 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28358 ok28358)
