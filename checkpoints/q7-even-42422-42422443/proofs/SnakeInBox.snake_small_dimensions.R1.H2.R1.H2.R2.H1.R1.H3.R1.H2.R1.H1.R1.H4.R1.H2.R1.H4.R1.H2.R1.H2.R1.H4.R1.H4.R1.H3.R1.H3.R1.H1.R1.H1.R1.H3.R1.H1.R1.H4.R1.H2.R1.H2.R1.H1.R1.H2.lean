import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s29805 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 86870478979102) (lf 90117) (lf 90117)) (node (lf 10773132748219717271556) (lf 95663552102446) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 59928820162573) (lf 124809335144496) (lf 59928820162573) (lf 59928820162573)) (node (lf 25233883224) (lf 990879889018322966) (lf 25233883224) (lf 25233883224))) (node (node (lf 1006739467) (lf 8926216276) (lf 1006739467) (lf 1006739467)) (node (lf 12684927117) (lf 1144016568389894202) (lf 12684927117) (lf 12684927117)) (node (lf 119311441649815) (lf 124809066037336) (lf 119311441649815) (lf 119311441649815)) (node (lf 3178773) (lf 846773497706709024) (lf 3178773) (lf 3178773))) (node (node (lf 1812111379) (lf 1026916379263352860) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025301) (lf 1035953265466703956) (lf 134702591025301) (lf 134702591025301)) (node (lf 134705812644005) (lf 140746884366348) (lf 134705812644005) (lf 134705812644005)) (node (lf 3195205) (lf 972880885416919088) (lf 3195205) (lf 3195205))) (node (node (lf 85232590831888008332066826) (lf 9297969747952281223198) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 14161600707) (lf 1022405086409916438) (lf 14161600707) (lf 14161600707)) (node (lf 7449927759) (lf 5903633724897170210836) (lf 7449927759) (lf 7449927759)) (node (lf 3252619) (lf 14765506654) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1204363) (lf 1035923580733145134) (lf 1204363) (lf 1204363)) (node (lf 6912598055) (lf 9371972905825460846638) (lf 6912598055) (lf 6912598055)) (node (lf 52232238784527) (lf 15235219550) (lf 52232238784527) (lf 52232238784527)) (node (lf 141304224719069) (lf 140750106050582) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 42333143932939) (lf 1135024762163740677) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318524477583) (lf 927853679062138956) (lf 97318524477583) (lf 97318524477583)) (node (lf 14564384969) (lf 828743704692031500) (lf 14564384969) (lf 14564384969)) (node (lf 3391773) (lf 140750106132512) (lf 3391773) (lf 3391773))) (node (node (lf 46731190542357) (lf 102260219002908) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416614552) (lf 1144039658134208602) (lf 12416614552) (lf 12416614552)) (node (lf 128108608413863) (lf 675618015739559950) (lf 128108608413863) (lf 128108608413863)) (node (lf 3244369) (lf 107764757495876) (lf 3244369) (lf 3244369))) (node (node (lf 1279038238836817932) (lf 927828390294700062) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1026932878448541828) (lf 138001327013914) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 17248936113) (lf 855771900062990356) (lf 17248936113) (lf 17248936113)) (node (lf 3539325) (lf 120959567380550) (lf 3539325) (lf 3539325)))) (node (node (node (lf 122887) (lf 1135006071204577332) (lf 122887) (lf 122887)) (node (lf 11879653543) (lf 9298086853637220974644) (lf 11879653543) (lf 11879653543)) (node (lf 1513254010118275088) (lf 127555966140515) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 9445881521099734106302) (lf 1153009475872096282) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 81605370723245044590043142) (lf 1144039658738401380) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 1450159) (lf 1144026463994593356) (lf 1450159) (lf 1450159)) (node (lf 69825364451359) (lf 693631314737446924) (lf 69825364451359) (lf 69825364451359)) (node (lf 3227943) (lf 846773497975144484) (lf 3227943) (lf 3227943))) (node (node (lf 711652314142883974) (lf 1135020364117164060) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 105015911211163) (lf 1022435872064864268) (lf 105015911211163) (lf 105015911211163)) (node (lf 15638257865) (lf 990879888481452046) (lf 15638257865) (lf 15638257865)) (node (lf 3359067) (lf 108863999950918) (lf 3359067) (lf 3359067))) (node (node (lf 105014166282395) (lf 1035914782559649822) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486466154191170060422) (lf 124807321747488) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2007219) (lf 104466222317588) (lf 2007219) (lf 2007219)) (lf 102258473926661))) (node (node (node (lf 1187975) (lf 1144016568994218042) (lf 1187975) (lf 1187975)) (node (lf 1433771) (lf 8412634134196832010298) (lf 1433771) (lf 1433771)) (node (lf 64327403610133) (lf 124807723860036) (lf 64327403610133) (lf 64327403610133)) (node (lf 3178761) (lf 882809990904578074) (lf 3178761) (lf 3178761))) (node (node (lf 5435957263) (lf 918821190502694940) (lf 5435957263) (lf 5435957263)) (node (lf 12148170899) (lf 1135020364117262414) (lf 12148170899) (lf 12148170899)) (node (lf 827491) (lf 104465953816588) (lf 827491) (lf 827491)) (node (lf 3473719) (lf 120959031099430) (lf 3473719) (lf 3473719))) (node (node (lf 10805780629) (lf 1135032458745249820) (lf 10805780629) (lf 10805780629)) (node (lf 139650796044462) (lf 1022401787740766228) (lf 139650796044462) (lf 139650796044462)) (node (lf 109412288176133264657432618) (lf 140750105985038) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3359079) (lf 17181409360) (lf 3359079) (lf 3359079))) (node (node (lf 2214830097) (lf 7896044228741662457902) (lf 2214830097) (lf 2214830097)) (node (lf 15638012103) (lf 124806919143462) (lf 15638012103) (lf 15638012103)) (node (lf 958517) (lf 1153049057888632852) (lf 958517) (lf 958517)) (lf 125353386082332)))) (node (node (node (node (lf 155659) (lf 1035914784774340638) (lf 155659) (lf 155659)) (node (lf 10773348927599102173188) (lf 1144009971320127534) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 121509793849541) (lf 140754334122032) (lf 121509793849541) (lf 121509793849541)) (node (lf 1007707) (lf 990883187553255446) (lf 1007707) (lf 1007707))) (node (node (lf 9597722763) (lf 126450682986503) (lf 9597722763) (lf 9597722763)) (node (lf 103365502861452) (lf 9298122885732774887482) (lf 103365502861452) (lf 103365502861452)) (node (lf 1108004270019068102) (lf 15235514462) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3326229) (lf 103366442352672) (lf 3326229) (lf 3326229))) (node (node (lf 10403094675) (lf 837768490630152220) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759972) (lf 1144040757645852756) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1099005867797004452) (lf 5903624714399380570126) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3342661) (lf 140750106263600) (lf 3342661) (lf 3342661))) (node (node (lf 102815008776331) (lf 837756397747126302) (lf 102815008776331) (lf 102815008776331)) (node (lf 55530505150531) (lf 138001326981142) (lf 55530505150531) (lf 55530505150531)) (node (lf 7449731119) (lf 990874391325884436) (lf 7449731119) (lf 7449731119)) (node (lf 3449251) (lf 891820483728162884) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597587) (lf 1135002772669693998) (lf 1597587) (lf 1597587)) (node (lf 8486285992611741450374) (lf 7527109350565335220276) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 17181376635) (lf 113813078204559) (lf 113813078204559)) (node (lf 1153060609606975676) (lf 990899680227917846) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 9887797105876965343236) (lf 126450683035653) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015105904783) (lf 112156226519116) (lf 105015105904783) (lf 105015105904783)) (node (lf 12765696389844703002698) (lf 7969660049559096819724) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3490079) (lf 104464342827040) (lf 3490079) (lf 3490079))) (node (node (lf 83418980840614172431630340) (lf 1035930175722176540) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 9371981942711529554020) (lf 1531963) (lf 1531963)) (node (lf 8781695141208057757862) (lf 846761401870663694) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3162451) (lf 108864403341382) (lf 3162451) (lf 3162451))) (node (node (lf 52229017165851) (lf 9298086841542593069086) (lf 52229017165851) (lf 52229017165851)) (node (lf 56630687948871) (lf 124804905173018) (lf 56630687948871) (lf 56630687948871)) (node (lf 15973810352) (lf 7231862348601457147924) (lf 15973810352) (lf 15973810352)) (node (lf 3441023) (lf 118753564754000) (lf 3441023) (lf 3441023)))) (node (node (node (lf 1171591) (lf 927843786745823290) (lf 1171591) (lf 1171591)) (node (lf 12416524453) (lf 963869282344288308) (lf 12416524453) (lf 12416524453)) (node (lf 5704933443) (lf 17181409403) (lf 5704933443) (lf 5704933443)) (node (lf 17249067261) (lf 1153018271965249562) (lf 17249067261) (lf 17249067261))) (node (node (lf 96217938911371) (lf 1135033558995271782) (lf 96217938911371) (lf 96217938911371)) (node (lf 1450129) (lf 963883575726997582) (lf 1450129) (lf 1450129)) (node (lf 69825364353055) (lf 855771899526119436) (lf 69825364353055) (lf 69825364353055)) (node (lf 3457327) (lf 120958896865316) (lf 3457327) (lf 3457327))) (node (node (lf 963857191810515078) (lf 125351037141020) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 9224218816401005428890) (lf 140752723214348) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1049465172316979368) (lf 1153012773601722382) (lf 1049465172316979368) (lf 1049465172316979368)) (node (lf 3490139) (lf 17181376592) (lf 3490139) (lf 3490139))) (node (node (lf 87421577519247) (lf 9298185920734395400222) (lf 87421577519247) (lf 87421577519247)) (node (lf 4899528773) (lf 124805307826208) (lf 4899528773) (lf 4899528773)) (node (lf 2023603) (lf 891817189756682260) (lf 2023603) (lf 2023603)) (lf 112159112134684))) (node (node (node (lf 1187973) (lf 112156226453509) (lf 1187973) (lf 1187973)) (node (lf 11745452195) (lf 927843783457488954) (lf 11745452195) (lf 11745452195)) (node (lf 1761367) (lf 1022435875957178438) (lf 1761367) (lf 1761367)) (node (lf 3293449) (lf 140750240301082) (lf 3293449) (lf 3293449))) (node (node (lf 3288604689) (lf 86867458637852) (lf 3288604689) (lf 3288604689)) (node (lf 29140480991253) (lf 9298194954321929224270) (lf 29140480991253) (lf 29140480991253)) (node (lf 1876195) (lf 140749837533196) (lf 1876195) (lf 1876195)) (node (lf 3440955) (lf 120957419782182) (lf 3440955) (lf 3440955))) (node (node (lf 14563942553) (lf 1144052852273938460) (lf 14563942553) (lf 14563942553)) (node (lf 21475229728) (lf 124807187431444) (lf 21475229728) (lf 21475229728)) (node (lf 1958059) (lf 882783597659455502) (lf 1958059) (lf 1958059)) (node (lf 3539303) (lf 17181671612) (lf 3539303) (lf 3539303))) (node (node (lf 88521290481808) (lf 9297996778346138517550) (lf 88521290481808) (lf 88521290481808)) (node (lf 1044953874296258756) (lf 1022424878693253158) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7852564565) (lf 855768601662275606) (lf 7852564565) (lf 7852564565)) (lf 138547391594524)))) (node (node (node (node (lf 1138821) (lf 810743599364210734) (lf 1138821) (lf 1138821)) (node (lf 12148088997) (lf 9298122879135705120814) (lf 12148088997) (lf 12148088997)) (node (lf 120960038027460) (lf 15235268792) (lf 120960038027460) (lf 120960038027460)) (node (lf 2056379) (lf 1153018271696814102) (lf 2056379) (lf 2056379))) (node (node (lf 10403045515) (lf 139646903238740) (lf 10403045515) (lf 10403045515)) (node (lf 26941189316623) (lf 1135009369000984634) (lf 26941189316623) (lf 26941189316623)) (node (lf 1108004270018969750) (lf 5903597691702104670220) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3277079) (lf 120958628397088) (lf 3277079) (lf 3277079))) (node (node (lf 12013723795) (lf 963869282075574300) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424645268) (lf 1135024762163773526) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1892455) (lf 5682272792713718054926) (lf 1892455) (lf 1892455)) (node (lf 3260743) (lf 1153030368069730352) (lf 3260743) (lf 3260743))) (node (node (lf 102265185853578) (lf 8486340030305348829214) (lf 102265185853578) (lf 102265185853578)) (node (lf 97926090784102505085681668) (lf 124804636737558) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1958063) (lf 846761402273316884) (lf 1958063) (lf 1958063)) (node (lf 3187075) (lf 1044942872669454404) (lf 3187075) (lf 3187075)))) (node (node (node (lf 106501) (lf 927840488210939956) (lf 106501) (lf 106501)) (node (lf 1384489) (lf 9371783757939645825076) (lf 1384489) (lf 1384489)) (node (lf 130855776895118) (lf 108864268427334) (lf 130855776895118) (lf 130855776895118)) (node (lf 1720444884832075870) (lf 140747555454998) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 918813498284261508) (lf 139646433181703) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781505959783715651750) (lf 1144026463994544204) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 104576584825607806998102042) (lf 6493929530858903093260) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3244321) (lf 7969885240535582031904) (lf 3244321) (lf 3244321))) (node (node (lf 98966046916740) (lf 963882476215304220) (lf 98966046916740) (lf 98966046916740)) (node (lf 1414197357163397146) (lf 1022398488668962828) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 57731273498665) (lf 693632414249074702) (lf 57731273498665) (lf 57731273498665)) (node (lf 3408215) (lf 12752191582) (lf 3408215) (lf 3408215))) (node (node (lf 17044242358287) (lf 1026907583170641950) (lf 17044242358287) (lf 17044242358287)) (node (lf 98531217821735768226848774) (lf 124804905287706) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 958515) (lf 846773496901402644) (lf 958515) (lf 958515)) (node (lf 102263507337223) (lf 17181671504) (lf 102263507337223) (lf 102263507337223)))) (node (node (node (lf 204817) (lf 102263507599418) (lf 204817) (lf 204817)) (node (lf 15637881001) (lf 1144013269855060020) (lf 15637881001) (lf 15637881001)) (node (lf 6107586579) (lf 15235514558) (lf 6107586579) (lf 6107586579)) (node (lf 3162371) (lf 101165405290522) (lf 3162371) (lf 3162371))) (node (node (lf 7600770206283894702214) (lf 1144040758250029158) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 3557187603) (lf 1144027563506171982) (lf 3557187603) (lf 3557187603)) (node (lf 17248788641) (lf 720652912501719052) (lf 17248788641) (lf 17248788641)) (node (lf 3309873) (lf 828759099599880230) (lf 3309873) (lf 3309873))) (node (node (lf 5972893719) (lf 1035945568885194780) (lf 5972893719) (lf 5972893719)) (node (lf 16980091067) (lf 124806918946830) (lf 16980091067) (lf 16980091067)) (node (lf 892971) (lf 104465953832974) (lf 892971) (lf 892971)) (node (lf 3318163) (lf 14765457502) (lf 3318163) (lf 3318163))) (node (node (lf 720663361889681550) (lf 9372080983420424912926) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5436416069) (lf 124805307940896) (lf 5436416069) (lf 5436416069)) (node (lf 1859795) (lf 140750240251924) (lf 1859795) (lf 1859795)) (lf 8926167068))) (node (node (node (lf 1253521) (lf 113255335444485) (lf 1253521) (lf 1253521)) (node (lf 11879669925) (lf 8486430117691059191866) (lf 11879669925) (lf 11879669925)) (node (lf 48934106488855) (lf 140752723689542) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260685) (lf 140752253567002) (lf 3260685) (lf 3260685))) (node (node (lf 10805715087) (lf 1144001175226662940) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740181) (lf 1026938369496236116) (lf 101716973740181) (lf 101716973740181)) (node (lf 1876069) (lf 891817189219811340) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 101166881570864) (lf 3350935) (lf 3350935))) (node (node (lf 32437673631771) (lf 7895990176750040891422) (lf 32437673631771) (lf 32437673631771)) (node (lf 21475229728) (lf 124804502519828) (lf 21475229728) (lf 21475229728)) (node (lf 2056363) (lf 120955809169422) (lf 2056363) (lf 2056363)) (node (lf 3539307) (lf 107764890976324) (lf 3539307) (lf 3539307))) (node (node (lf 3422855203) (lf 9298077843139431333934) (lf 3422855203) (lf 3422855203)) (node (lf 13893214411) (lf 140752723427366) (lf 13893214411) (lf 13893214411)) (node (lf 16980549813) (lf 1153006177068728342) (lf 16980549813) (lf 16980549813)) (lf 139647037456412)))) (node (node (node (node (lf 1138823) (lf 95666437783598) (lf 1138823) (lf 1138823)) (node (lf 3154452519) (lf 1135002771931217966) (lf 3154452519) (lf 3154452519)) (node (lf 1695823) (lf 124809066774616) (lf 1695823) (lf 1695823)) (node (lf 208915598884980) (lf 101165136855062) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 13624369291) (lf 117653784674311) (lf 13624369291) (lf 13624369291)) (node (lf 11142328842871013425166) (lf 9371972912422530613306) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 5973401625) (lf 855762003921321996) (lf 5973401625) (lf 5973401625)) (node (lf 3195163) (lf 103364831084576) (lf 3195163) (lf 3195163))) (node (node (lf 7748434236364146507923) (lf 1135006070465789980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 20804059158) (lf 9298194958719975735382) (lf 20804059158) (lf 20804059158)) (node (lf 13208364209366475784230) (lf 846759202847375374) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3490125) (lf 140752253747248) (lf 3490125) (lf 3490125))) (node (node (lf 15944730714125) (lf 7896125284738862252062) (lf 15944730714125) (lf 15944730714125)) (node (lf 112713432342723) (lf 1022405086678351898) (lf 112713432342723) (lf 112713432342723)) (node (lf 17114718415) (lf 693635712783958036) (lf 17114718415) (lf 17114718415)) (node (lf 3416479) (lf 1153049061109858372) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155205) (lf 1035926879268028468) (lf 1155205) (lf 1155205)) (node (lf 3288670245) (lf 8412634130898297126964) (lf 3288670245) (lf 3288670245)) (node (lf 12396576851988690042896) (lf 14765490275) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141304358953151) (lf 7231844337501482516506) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 43433863667727) (lf 1135032459483644004) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 9298122895628379537484) (lf 1450033) (lf 1450033)) (node (lf 69825364451415) (lf 846761401736445964) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195173) (lf 120957017243680) (lf 3195173) (lf 3195173))) (node (node (lf 84023517438318590189256710) (lf 963883575726948380) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105016045559963) (lf 103363489062924) (lf 105016045559963) (lf 105016045559963)) (node (lf 7047258153) (lf 855771899660337166) (lf 7047258153) (lf 7047258153)) (node (lf 3211609) (lf 1044942878038360132) (lf 3211609) (lf 3211609))) (node (node (lf 10551960966121102983190) (lf 963857187716382750) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 118211393151171) (lf 1022413883174158368) (lf 118211393151171) (lf 118211393151171)) (node (lf 2023669) (lf 101165002522644) (lf 2023669) (lf 2023669)) (node (lf 95666437472284) (lf 140753058463838) (lf 95666437472284) (lf 95666437472284)))) (node (node (node (lf 598041) (lf 1035930177937129530) (lf 598041) (lf 598041)) (node (lf 3959808043) (lf 7600977394952135344186) (lf 3959808043) (lf 3959808043)) (node (lf 117661905731730) (lf 1022425980218163268) (lf 117661905731730) (lf 117661905731730)) (node (lf 3416479) (lf 972880883940524058) (lf 3416479) (lf 3416479))) (node (node (lf 1187857) (lf 1144052852877934716) (lf 1187857) (lf 1187857)) (node (lf 3959840803) (lf 9298122896727891165262) (lf 3959840803) (lf 3959840803)) (node (lf 140752254075040) (lf 846773496364531724) (lf 140752254075040) (lf 140752254075040)) (node (lf 3522869) (lf 140749837746214) (lf 3522869) (lf 3522869))) (node (node (lf 10268893333) (lf 126450683035676) (lf 10268893333) (lf 10268893333)) (node (lf 140200551866543) (lf 124804099866638) (lf 140200551866543) (lf 140200551866543)) (node (lf 811083) (lf 101164599984142) (lf 811083) (lf 811083)) (node (lf 3424613) (lf 17181425852) (lf 3424613) (lf 3424613))) (node (node (lf 855771350710796430) (lf 9371756733043346669614) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 7047094345) (lf 103365099675684) (lf 7047094345) (lf 7047094345)) (node (lf 2007157) (lf 81370169344020) (lf 2007157) (lf 2007157)) (lf 117656804573212))) (node (node (node (lf 1646745) (lf 113258758094926) (lf 1646745) (lf 1646745)) (node (lf 12684976269) (lf 102260621869114) (lf 12684976269) (lf 12684976269)) (node (lf 12617996333166656897046) (lf 127558583386192) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3244303) (lf 846766900636844064) (lf 3244303) (lf 3244303))) (node (node (lf 11879587985) (lf 927837185984806940) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 125351037190228) (lf 103916265447573) (lf 103916265447573)) (node (lf 107598678076773038304280644) (lf 140750240186380) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522881) (lf 104466222546992) (lf 3522881) (lf 3522881))) (node (node (lf 32437539397643) (lf 6862999530218191224862) (lf 32437539397643) (lf 32437539397643)) (node (lf 97322144410151951708749891) (lf 138003474448404) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 7315693645) (lf 140752253468686) (lf 7315693645) (lf 7315693645)) (node (lf 3391859) (lf 17181425744) (lf 3391859) (lf 3391859))) (node (node (lf 8338730055520019054755) (lf 8412643134799017001006) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13893197963) (lf 138001327194160) (lf 13893197963) (lf 13893197963)) (node (lf 17114783959) (lf 846764700942467094) (lf 17114783959) (lf 17114783959)) (lf 918821194462494750))))) (node (node (node (node (node (lf 548869) (lf 963857190736281630) (lf 548869) (lf 548869)) (node (lf 10773348921001831055364) (lf 1026916379263664174) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 12249124497688531386436) (lf 1044959919931719728) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 206715971502168) (lf 720658410059857942) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 1812045835) (lf 125353251864660) (lf 1812045835) (lf 1812045835)) (node (lf 103365905563812) (lf 963872580879171642) (lf 103365905563812) (lf 103365905563812)) (node (lf 135804250415255) (lf 1044959922616074328) (lf 135804250415255) (lf 135804250415255)) (node (lf 3195157) (lf 792721500716531744) (lf 3195157) (lf 3195157))) (node (node (lf 1812127763) (lf 1035923578652311580) (lf 1812127763) (lf 1812127763)) (node (lf 103915996881045) (lf 1135032458745249876) (lf 103915996881045) (lf 103915996881045)) (node (lf 128108474179749) (lf 1153049057351761932) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227973) (lf 120958896963632) (lf 3227973) (lf 3227973))) (node (node (lf 85232590957989897477251090) (lf 9371756724247253647390) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 14161633475) (lf 1022408384944848918) (lf 14161633475) (lf 14161633475)) (node (lf 7449927727) (lf 828744804740546580) (lf 7449927727) (lf 7449927727)) (node (lf 3375481) (lf 127558114328680) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1335435) (lf 1135002771930857477) (lf 1335435) (lf 1335435)) (node (lf 88859811084653856798556166) (lf 9298194936729743179822) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 43435743043599) (lf 127558584041576) (lf 43435743043599) (lf 43435743043599)) (node (lf 141304224719037) (lf 120959030968342) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 42333143965709) (lf 1135024762163740679) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015240155279) (lf 927853679464792140) (lf 105015240155279) (lf 105015240155279)) (node (lf 14564384921) (lf 846758103201513484) (lf 14564384921) (lf 14564384921)) (node (lf 3440925) (lf 891817190561988640) (lf 3440925) (lf 3440925))) (node (node (lf 46732801187861) (lf 963872580610506780) (lf 46732801187861) (lf 46732801187861)) (node (lf 101716906541208) (lf 1135033558256894042) (lf 101716906541208) (lf 101716906541208)) (node (lf 135805189808295) (lf 1153003977508569102) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260753) (lf 12617973840) (lf 3260753) (lf 3260753))) (node (node (lf 1302559) (lf 7896134291938117009438) (lf 1302559) (lf 1302559)) (node (lf 1026932878649892996) (lf 138001461231642) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 17248886961) (lf 7969714097152671875092) (lf 17248886961) (lf 17248886961)) (node (lf 3359103) (lf 140752253927494) (lf 3359103) (lf 3359103)))) (node (node (node (lf 188423) (lf 1144013269854748677) (lf 188423) (lf 188423)) (node (lf 12416524455) (lf 9371873829932193398836) (lf 12416524455) (lf 12416524455)) (node (lf 1728595) (lf 127558584074344) (lf 1728595) (lf 1728595)) (node (lf 1153061709118619838) (lf 990883187821690906) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 96217938927759) (lf 1135033558256893957) (lf 96217938927759) (lf 96217938927759)) (node (lf 11879702697) (lf 9298194953222417596492) (lf 11879702697) (lf 11879702697)) (node (lf 69825364418639) (lf 6493974566855176880140) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326247) (lf 103366442385444) (lf 3326247) (lf 3326247))) (node (node (lf 7895918115861830975622) (lf 1144027563506122780) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9224227824150620029098) (lf 124809334849548) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15638257833) (lf 720654012013346830) (lf 15638257833) (lf 15638257833)) (node (lf 3391835) (lf 140750777417798) (lf 3391835) (lf 3391835))) (node (node (lf 88521357582479) (lf 1134993975838195742) (lf 88521357582479) (lf 88521357582479)) (node (lf 8486466157489772093574) (lf 138001461280800) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 2056439) (lf 103364025778196) (lf 2056439) (lf 2056439)) (lf 102258473926663))) (node (node (node (lf 1253511) (lf 112159112200268) (lf 1253511) (lf 1253511)) (node (lf 1400995) (lf 8486421110491804434490) (lf 1400995) (lf 1400995)) (node (lf 12544308436063486623812) (lf 1044959921273897028) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3211529) (lf 104463940059162) (lf 3211529) (lf 3211529))) (node (node (lf 2214731789) (lf 927828389891653660) (lf 2214731789) (lf 2214731789)) (node (lf 12550824099) (lf 1144027563506221134) (lf 12550824099) (lf 12550824099)) (node (lf 843875) (lf 101164465651724) (lf 843875) (lf 843875)) (node (lf 3522871) (lf 140750240399398) (lf 3522871) (lf 3522871))) (node (node (lf 12416393365) (lf 1144039658134208540) (lf 12416393365) (lf 12416393365)) (node (lf 139650796044446) (lf 1022405086275698708) (lf 139650796044446) (lf 139650796044446)) (node (lf 1958115) (lf 120959030902798) (lf 1958115) (lf 1958115)) (node (lf 3408231) (lf 120960776110168) (lf 3408231) (lf 3408231))) (node (node (lf 10625473221738958618640) (lf 837765194242801710) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 14564270277) (lf 103365233893414) (lf 14564270277) (lf 14564270277)) (node (lf 8389566565) (lf 5903651740395191353366) (lf 8389566565) (lf 8389566565)) (lf 126450682527749)))) (node (node (node (node (lf 286731) (lf 1134993976576671774) (lf 286731) (lf 286731)) (node (lf 12148056227) (lf 963865983809404974) (lf 12148056227) (lf 12148056227)) (node (lf 112713566560397) (lf 12617973859) (lf 112713566560397) (lf 112713566560397)) (node (lf 1007675) (lf 747680007824130070) (lf 1007675) (lf 1007675))) (node (node (lf 10403029131) (lf 138546787287045) (lf 10403029131) (lf 10403029131)) (node (lf 103365905514636) (lf 9371909862027747311674) (lf 103365905514636) (lf 103365905514636)) (node (lf 972895731106496662) (lf 127558584336488) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3162391) (lf 104465953980448) (lf 3162391) (lf 3162391))) (node (node (lf 12013707411) (lf 918833285130780700) (lf 12013707411) (lf 12013707411)) (node (lf 9002857885867424759956) (lf 1144052852273938516) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1044961022799544484) (lf 828743704826249230) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3162439) (lf 120959031181360) (lf 3162439) (lf 3162439))) (node (node (lf 837756402512576650) (lf 7896044219945569435678) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 46734412161093) (lf 138001461198870) (lf 46734412161093) (lf 46734412161093)) (node (lf 1958119) (lf 1153003977911222292) (lf 1958119) (lf 1958119)) (node (lf 3473785) (lf 891820484667686980) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1597603) (lf 1144009971790233646) (lf 1597603) (lf 1597603)) (node (lf 1035920284480454790) (lf 7600896326860307644468) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 131405532684431) (lf 12752224355) (lf 131405532684431) (lf 131405532684431)) (node (lf 1153060609606779068) (lf 120956346040342) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 9887797112474035109892) (lf 126450683035655) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 105015105872015) (lf 1026932871938080844) (lf 105015105872015) (lf 105015105872015)) (node (lf 12765696389844703002650) (lf 990873291277369356) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3522847) (lf 140750240350240) (lf 3522847) (lf 3522847))) (node (node (lf 810731505810817156) (lf 1135009369000722460) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 32439015923739) (lf 9372081021903331885156) (lf 32439015923739) (lf 32439015923739)) (node (lf 9076870067985174806694) (lf 855768601125404686) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375445) (lf 12752191568) (lf 3375445) (lf 3375445))) (node (node (lf 18144022421519) (lf 9371873817837565493278) (lf 18144022421519) (lf 18144022421519)) (node (lf 98530627489893313900199942) (lf 1022435873004388378) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17181819056) (lf 990882087907393556) (lf 17181819056) (lf 17181819056)) (node (lf 3473791) (lf 1044953867785797712) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1237127) (lf 927843786880041018) (lf 1237127) (lf 1237127)) (node (lf 15637749925) (lf 9298122882434240004148) (lf 15637749925) (lf 15637749925)) (node (lf 5704933395) (lf 17181925564) (lf 5704933395) (lf 5704933395)) (node (lf 17249067261) (lf 103366442303514) (lf 17249067261) (lf 17249067261))) (node (node (lf 113810124955787) (lf 1144040757645852677) (lf 113810124955787) (lf 113810124955787)) (node (lf 1466419) (lf 113255738146894) (lf 1466419) (lf 1466419)) (node (lf 12913288357382309134366) (lf 720652911562194956) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3178801) (lf 140750106165284) (lf 3178801) (lf 3178801))) (node (node (lf 1253401) (lf 138546787287068) (lf 1253401) (lf 1253401)) (node (lf 9224227823600260169882) (lf 1022405085873045518) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 909421) (lf 846773496498749454) (lf 909421) (lf 909421)) (node (lf 3539291) (lf 120960776077400) (lf 3539291) (lf 3539291))) (node (node (lf 105014032031895) (lf 9371972897029367824414) (lf 105014032031895) (lf 105014032031895)) (node (lf 5436416071) (lf 1022435873407041568) (lf 5436416071) (lf 5436416071)) (node (lf 2056419) (lf 104463537405972) (lf 2056419) (lf 2056419)) (lf 112155286536199))) (node (node (node (lf 1253509) (lf 112156226453511) (lf 1253509) (lf 1253509)) (node (lf 12550791339) (lf 7896134307331279798330) (lf 12550791339) (lf 12550791339)) (node (lf 48934106587159) (lf 124809335324742) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326217) (lf 990899680496353306) (lf 3326217) (lf 3326217))) (node (node (lf 5436088337) (lf 1026907583170199580) (lf 5436088337) (lf 5436088337)) (node (lf 1387172460461703204) (lf 9371981930616901648462) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1892579) (lf 972880883000999948) (lf 1892579) (lf 1892579)) (node (lf 3473723) (lf 140748629196838) (lf 3473723) (lf 3473723))) (node (node (lf 14564139161) (lf 6641611579735509680158) (lf 14564139161) (lf 14564139161)) (node (lf 2621488) (lf 1022424877485293588) (lf 2621488) (lf 2621488)) (node (lf 1859787) (lf 882783598598979598) (lf 1859787) (lf 1859787)) (node (lf 3309929) (lf 17181409374) (lf 3309929) (lf 3309929))) (node (node (lf 1335331) (lf 9371783754641110941742) (lf 1335331) (lf 1335331)) (node (lf 1663051) (lf 1022425978204897318) (lf 1663051) (lf 1663051)) (node (lf 7852564533) (lf 7231817313704694988822) (lf 7852564533) (lf 7852564533)) (lf 138547525812252)))) (node (node (node (node (lf 1204357) (lf 837765197128482862) (lf 1204357) (lf 1204357)) (node (lf 15369412773) (lf 9371909855430677545006) (lf 15369412773) (lf 15369412773)) (node (lf 112713499443340) (lf 124807724597316) (lf 112713499443340) (lf 112713499443340)) (node (lf 2072701) (lf 891813891356016662) (lf 2072701) (lf 2072701))) (node (node (lf 11476787339) (lf 139646433132551) (lf 11476787339) (lf 11476787339)) (node (lf 61026184060967) (lf 1144016568389943354) (lf 61026184060967) (lf 61026184060967)) (node (lf 1108003719927611542) (lf 6493893502061884063756) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293463) (lf 101165807943712) (lf 3293463) (lf 3293463))) (node (node (lf 14161207443) (lf 98962086723612) (lf 14161207443) (lf 14161207443)) (node (lf 20804157478) (lf 1144031961552732246) (lf 20804157478) (lf 20804157478)) (node (lf 57731273252903) (lf 5903633721598635327502) (lf 57731273252903) (lf 57731273252903)) (node (lf 3342663) (lf 120958090870832) (lf 3342663) (lf 3342663))) (node (node (lf 102264984453258) (lf 9297996769550045495326) (lf 102264984453258) (lf 102264984453258)) (node (lf 97926681079912863791333380) (lf 1022435872735952918) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114718439) (lf 855768601528057876) (lf 17114718439) (lf 17114718439)) (node (lf 3219847) (lf 8560262135479863541828) (lf 3219847) (lf 3219847)))) (node (node (node (lf 172037) (lf 98964972666932) (lf 172037) (lf 172037)) (node (lf 2751782949) (lf 918833285667848244) (lf 2751782949) (lf 2751782949)) (node (lf 130855776862350) (lf 12617277520) (lf 130855776862350) (lf 130855776862350)) (node (lf 210015244730478) (lf 828750302701420570) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 1171471) (lf 139647037456474) (lf 1171471) (lf 1171471)) (node (lf 8781442908838841073806) (lf 963882476483821644) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 16980353229) (lf 846759202713157644) (lf 16980353229) (lf 16980353229)) (node (lf 3277089) (lf 972865486348484640) (lf 3277089) (lf 3277089))) (node (node (lf 98966248267908) (lf 112156226453532) (lf 98966248267908) (lf 98966248267908)) (node (lf 11585104749883086422042) (lf 1022405085738827788) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7047274569) (lf 6493974567954688507918) (lf 7047274569) (lf 7047274569)) (node (lf 3424599) (lf 17181425848) (lf 3424599) (lf 3424599))) (node (node (lf 52228882915351) (lf 1035914782559600670) (lf 52228882915351) (lf 52228882915351)) (node (lf 118210990497987) (lf 140754333941786) (lf 118210990497987) (lf 118210990497987)) (node (lf 811059) (lf 1153018271562596372) (lf 811059) (lf 811059)) (node (lf 138547391594503) (lf 17180639312) (lf 138547391594503) (lf 138547391594503)))) (node (node (node (lf 335889) (lf 102263641817146) (lf 335889) (lf 335889)) (node (lf 8560118009301034123428) (lf 9371972909123995729972) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 102157552558725185994768402) (lf 16846127294) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3195139) (lf 140749837647898) (lf 3195139) (lf 3195139))) (node (node (lf 7600842263877932630150) (lf 1144052852273938437) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 483379) (lf 963883575995449422) (lf 483379) (lf 483379)) (node (lf 17248755873) (lf 7231862344203410636812) (lf 17248755873) (lf 17248755873)) (node (lf 3375413) (lf 846773498109362214) (lf 3375413) (lf 3375413))) (node (node (lf 2214797333) (lf 1135024762163740700) (lf 2214797333) (lf 2214797333)) (node (lf 16980091061) (lf 103363623280654) (lf 16980091061) (lf 16980091061)) (node (lf 909411) (lf 891813890819145742) (lf 909411) (lf 909411)) (node (lf 3514795) (lf 17181671608) (lf 3514795) (lf 3514795))) (node (node (lf 855771900802187414) (lf 6862999539014284247086) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5973286981) (lf 1044959918857977888) (lf 5973286981) (lf 5973286981)) (node (lf 1859763) (lf 7969876226739257507860) (lf 1859763) (lf 1859763)) (lf 5637373959))) (node (node (node (lf 1384593) (lf 113255335444487) (lf 1384593) (lf 1384593)) (node (lf 12685025451) (lf 9298086856935755857978) (lf 12685025451) (lf 12685025451)) (node (lf 52232641470487) (lf 124809065988176) (lf 52232641470487) (lf 52232641470487)) (node (lf 3293453) (lf 140747823890458) (lf 3293453) (lf 3293453))) (node (node (lf 11879456911) (lf 810743593928343580) (lf 11879456911) (lf 11879456911)) (node (lf 103915996995749) (lf 1035945568885194836) (lf 103915996995749) (lf 103915996995749)) (node (lf 59930430971941) (lf 104463000535052) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375425) (lf 120958628528176) (lf 3375425) (lf 3375425))) (node (node (lf 50029859676187) (lf 783713202621235230) (lf 50029859676187) (lf 50029859676187)) (node (lf 21475229728) (lf 1022435872601735188) (lf 21475229728) (lf 21475229728)) (node (lf 1663147) (lf 140747018469390) (lf 1663147) (lf 1663147)) (node (lf 3285391) (lf 140750643249220) (lf 3285391) (lf 3285391))) (node (node (lf 11208532131) (lf 927837186387722286) (lf 11208532131) (lf 11208532131)) (node (lf 13758980291) (lf 124806919225392) (lf 13758980291) (lf 13758980291)) (node (lf 16443547829) (lf 6125039690877872898070) (lf 16443547829) (lf 16443547829)) (lf 783713205641134110)))) (node (node (node (node (lf 1204359) (lf 963865986695086126) (lf 1204359) (lf 1204359)) (node (lf 56628003282983) (lf 1144009971320176686) (lf 56628003282983) (lf 56628003282983)) (node (lf 52232238784583) (lf 15235514552) (lf 52232238784583) (lf 52232238784583)) (node (lf 208915598884972) (lf 140749837615126) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 7453250302387237781643) (lf 1026938371710943318) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328842320922066958) (lf 9298194943326812946490) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 5973385289) (lf 990869992742436876) (lf 5973385289) (lf 5973385289)) (node (lf 3244315) (lf 972880884343177248) (lf 3244315) (lf 3244315))) (node (node (lf 1220629) (lf 1144013269854748700) (lf 1220629) (lf 1220629)) (node (lf 170427658059798) (lf 9372081014206750490710) (lf 170427658059798) (lf 170427658059798)) (node (lf 131407277777095) (lf 855766402102116366) (lf 131407277777095) (lf 131407277777095)) (node (lf 3457359) (lf 140749300285488) (lf 3457359) (lf 3457359))) (node (node (lf 18143888187405) (lf 918821191442595870) (lf 18143888187405) (lf 18143888187405)) (node (lf 918844288368394372) (lf 124806919045146) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 17114718383) (lf 6051252713483388846100) (lf 17114718383) (lf 17114718383)) (node (lf 3441021) (lf 120959567265862) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1220741) (lf 1035926877187244039) (lf 1220741) (lf 1220741)) (node (lf 7046766629) (lf 9371864822732938641460) (lf 7046766629) (lf 7046766629)) (node (lf 12396576851988690042896) (lf 15235514556) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 141304358887615) (lf 7969714100451206758426) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 81604190059559036492267526) (lf 1144039658134208517) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3288719401) (lf 9371909871923351961676) (lf 3288719401) (lf 3288719401)) (node (lf 52232909938719) (lf 855768600991186956) (lf 52232909938719) (lf 52232909938719)) (node (lf 3227941) (lf 140752253616160) (lf 3227941) (lf 3227941))) (node (node (lf 118207768879251) (lf 113255738097692) (lf 118207768879251) (lf 118207768879251)) (node (lf 103916399648923) (lf 1022424876948422668) (lf 103916399648923) (lf 103916399648923)) (node (lf 13282128667113555558440) (lf 7231844330904412749838) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3227993) (lf 140750643200068) (lf 3227993) (lf 3227993))) (node (node (lf 10551960966121102983182) (lf 8412679154799943008286) (lf 10551960966121102983182) (lf 10551960966121102983182)) (node (lf 127008023109831) (lf 124806919094304) (lf 127008023109831) (lf 127008023109831)) (node (lf 2056437) (lf 972878684514615316) (lf 2056437) (lf 2056437)) (lf 95666571690012))) (node (node (node (lf 598057) (lf 1135009369605242938) (lf 598057) (lf 598057)) (node (lf 3154468875) (lf 918836584202731578) (lf 3154468875) (lf 3154468875)) (node (lf 48933972369477) (lf 124807723745348) (lf 48933972369477) (lf 48933972369477)) (node (lf 3514795) (lf 120958896783386) (lf 3514795) (lf 3514795))) (node (node (lf 1140973581) (lf 783713199668314140) (lf 1140973581) (lf 1140973581)) (node (lf 3959840787) (lf 9371909873022863589454) (lf 3959840787) (lf 3959840787)) (node (lf 17181671584) (lf 792710505600253964) (lf 17181671584) (lf 17181671584)) (node (lf 3359031) (lf 891816091453014054) (lf 3359031) (lf 3359031))) (node (node (lf 10805780631) (lf 138546787336220) (lf 10805780631) (lf 10805780631)) (node (lf 140200551866527) (lf 124809334865934) (lf 140200551866527) (lf 140200551866527)) (node (lf 811051) (lf 140749837549582) (lf 811051) (lf 811051)) (node (lf 3457381) (lf 972885284268736580) (lf 3457381) (lf 3457381))) (node (node (lf 1318945) (lf 7527109347266800336942) (lf 1318945) (lf 1318945)) (node (lf 7047159881) (lf 124809335046180) (lf 7047159881) (lf 7047159881)) (node (lf 1024117) (lf 120956211937300) (lf 1024117) (lf 1024117)) (lf 8926216220))) (node (node (node (lf 1646761) (lf 1135020364721520718) (lf 1646761) (lf 1646761)) (node (lf 12685025445) (lf 1026922976333430842) (lf 12685025445) (lf 12685025445)) (node (lf 119311441748167) (lf 17181728848) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260687) (lf 990882088712699936) (lf 3260687) (lf 3260687))) (node (node (lf 792721505079378060) (lf 95663149137948) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 134702859493557) (lf 126450683035732) (lf 134702859493557) (lf 134702859493557)) (node (lf 107598678076773038304280612) (lf 120955674951692) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 882808892869345328) (lf 3547567) (lf 3547567))) (node (node (lf 50031738724379) (lf 7527082316872943042590) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 124804502634516) (lf 13356277955) (lf 13356277955)) (node (lf 8389501005) (lf 140747018584078) (lf 8389501005) (lf 8389501005)) (node (lf 3424627) (lf 120960776126552) (lf 3424627) (lf 3424627))) (node (node (lf 1351717) (lf 9298086850338686091310) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1022424879364341808) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16577781975) (lf 855771900197208086) (lf 16577781975) (lf 16577781975)) (lf 927828393717252126))))) (node (node (node (node (node (lf 90119) (lf 86870479028254) (lf 90119) (lf 90119)) (node (lf 88255274414891845003001860) (lf 1035923578652622894) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12249124497688531386380) (lf 140749300326448) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1024123) (lf 1153009475603660822) (lf 1024123) (lf 1024123))) (node (node (lf 2885787659) (lf 126450682986501) (lf 2885787659) (lf 2885787659)) (node (lf 96768433094796) (lf 8412679170193105797178) (lf 96768433094796) (lf 96768433094796)) (node (lf 118211661586583) (lf 140751984681048) (lf 118211661586583) (lf 118211661586583)) (node (lf 3227925) (lf 990888685782564896) (lf 3227925) (lf 3227925))) (node (node (lf 3422773267) (lf 1135002771930857500) (lf 3422773267) (lf 3422773267)) (node (lf 134702859460773) (lf 1144039658134208596) (lf 134702859460773) (lf 134702859460773)) (node (lf 134705543946405) (lf 5534689832924518449166) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260741) (lf 103365904941104) (lf 3260741) (lf 3260741))) (node (node (lf 85232590957989897477251082) (lf 7527109338470707314718) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8338874188302428700867) (lf 124806919012374) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523735119) (lf 846759203250028564) (lf 8523735119) (lf 8523735119)) (node (lf 3408249) (lf 17181671614) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1597579) (lf 1135002772535476270) (lf 1597579) (lf 1597579)) (node (lf 127005338427555) (lf 9371981913024715604014) (lf 127005338427555) (lf 127005338427555)) (node (lf 52232104501263) (lf 17181376611) (lf 52232104501263) (lf 52232104501263)) (node (lf 141304224522429) (lf 104463671738390) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 9887580933094851559428) (lf 1144031961552699397) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 131404458762415) (lf 9298086866831360507980) (lf 131404458762415) (lf 131404458762415)) (node (lf 119311374549144) (lf 855765302456254476) (lf 119311374549144) (lf 119311374549144)) (node (lf 3490077) (lf 104464342712352) (lf 3490077) (lf 3490077))) (node (node (lf 83417800140907063963435012) (lf 102260621656092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12416516248) (lf 1144040757645852762) (lf 12416516248) (lf 12416516248)) (node (lf 9076870068535266394310) (lf 5903651735997144842254) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3293521) (lf 14765490360) (lf 3293521) (lf 3293521))) (node (node (lf 18144022454295) (lf 927828390697353246) (lf 18144022454295) (lf 18144022454295)) (node (lf 1630279) (lf 1022424877887946778) (lf 1630279) (lf 1630279)) (node (lf 17181819112) (lf 990879888884105236) (lf 17181819112) (lf 17181819112)) (node (lf 3383707) (lf 140750776680518) (lf 3383707) (lf 3383707)))) (node (node (node (lf 319495) (lf 1144013270325116980) (lf 319495) (lf 319495)) (node (lf 15637749927) (lf 98962086985780) (lf 15637749927) (lf 15637749927)) (node (lf 5839167571) (lf 17181409379) (lf 5839167571) (lf 5839167571)) (node (lf 1153061709118554302) (lf 846773497304055834) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 113810124972175) (lf 1135033558861054054) (lf 113810124972175) (lf 113810124972175)) (node (lf 11879702673) (lf 9371981929517390020684) (lf 11879702673) (lf 11879702673)) (node (lf 52232641437727) (lf 828750301761896460) (lf 52232641437727) (lf 52232641437727)) (node (lf 3408175) (lf 120958628429860) (lf 3408175) (lf 3408175))) (node (node (lf 963853893275631750) (lf 117653516222492) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029082) (lf 138003474382860) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241481) (lf 1153009475066789902) (lf 15638241481) (lf 15638241481)) (node (lf 3440987) (lf 14765457488) (lf 3440987) (lf 3440987))) (node (node (lf 105014166282391) (lf 1144001175227154462) (lf 105014166282391) (lf 105014166282391)) (node (lf 8486466157489704943750) (lf 1022424878290599968) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 2023651) (lf 120958896734228) (lf 2023651) (lf 2023651)) (lf 102263641554972))) (node (node (node (lf 1384583) (lf 963882479369502796) (lf 1384583) (lf 1384583)) (node (lf 1532075) (lf 9298077849736501100602) (lf 1532075) (lf 1532075)) (node (lf 12544308436063486623764) (lf 140752723673156) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3227913) (lf 120959031001114) (lf 3227913) (lf 3227913))) (node (node (lf 3288473613) (lf 86867055984668) (lf 3288473613) (lf 3288473613)) (node (lf 12550824083) (lf 9298185947122674466894) (lf 12550824083) (lf 12550824083)) (node (lf 811075) (lf 972878683977744396) (lf 811075) (lf 811075)) (node (lf 3359035) (lf 990899681301659686) (lf 3359035) (lf 3359035))) (node (node (lf 14563877013) (lf 1135033558256893980) (lf 14563877013) (lf 14563877013)) (node (lf 1144019321196232862) (lf 124806918995988) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 2056431) (lf 140750240202766) (lf 2056431) (lf 2056431)) (node (lf 3424615) (lf 140751985410136) (lf 3424615) (lf 3424615))) (node (node (lf 10805829785) (lf 8412553062806469427246) (lf 10805829785) (lf 10805829785)) (node (lf 15638012101) (lf 124807187578918) (lf 15638012101) (lf 15638012101)) (node (lf 8389566549) (lf 828747003898052630) (lf 8389566549) (lf 8389566549)) (lf 126450682527751)))) (node (node (node (node (lf 548875) (lf 1144001175697211422) (lf 548875) (lf 548875)) (node (lf 15369281699) (lf 8412679163596036030510) (lf 15369281699) (lf 15369281699)) (node (lf 121509793849485) (lf 15235252408) (lf 121509793849485) (lf 121509793849485)) (node (lf 2072827) (lf 1153012774138593302) (lf 2072827) (lf 2072827))) (node (node (lf 11476770955) (lf 138546787287047) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 1026922976333479994) (lf 1433647) (lf 1433647)) (node (lf 1108004270019068054) (lf 17181728988) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3211543) (lf 101165807829024) (lf 3211543) (lf 3211543))) (node (node (lf 14161191059) (lf 927840484519739420) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1026938369496268886) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 9003056068993060733092) (lf 990873291411587086) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3211591) (lf 140750240481328) (lf 3211591) (lf 3211591))) (node (node (lf 86871821664394) (lf 837756398149779486) (lf 86871821664394) (lf 86871821664394)) (node (lf 55530505183301) (lf 1022424877619511318) (lf 55530505183301) (lf 55530505183301)) (node (lf 2089199) (lf 5903651739295679725588) (lf 2089199) (lf 2089199)) (node (lf 3506553) (lf 972885277557784644) (lf 3506553) (lf 3506553)))) (node (node (node (lf 7158066364012550996100) (lf 1144009971924451374) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1035923583082487942) (lf 7896044232040197341236) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 130855776895174) (lf 107764756799556) (lf 130855776895174) (lf 130855776895174)) (node (lf 1139548161054572732) (lf 120956346155030) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 13758472331) (lf 138547525812314) (lf 13758472331) (lf 13758472331)) (node (lf 131403384938639) (lf 1035940071327039564) (lf 131403384938639) (lf 131403384938639)) (node (lf 12765696389844702937114) (lf 666609716973174796) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3178785) (lf 990899680899006496) (lf 3178785) (lf 3178785))) (node (node (lf 83572884127876) (lf 1144016568389681180) (lf 83572884127876) (lf 83572884127876)) (node (lf 1414197357163462698) (lf 9372081023002843512934) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1908841) (lf 7231817309306648477710) (lf 1908841) (lf 1908841)) (node (lf 3424597) (lf 118760007991384) (lf 3424597) (lf 3424597))) (node (node (lf 52229017165847) (lf 963857187447930910) (lf 52229017165847) (lf 52229017165847)) (node (lf 98531217785703672605851654) (lf 124809334964250) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17181769904) (lf 828753600833699860) (lf 17181769904) (lf 17181769904)) (node (lf 3506559) (lf 14764720208) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1368199) (lf 102263507550266) (lf 1368199) (lf 1368199)) (node (lf 12416589993) (lf 9371909858729212428340) (lf 12416589993) (lf 12416589993)) (node (lf 6107619411) (lf 124807724646468) (lf 6107619411) (lf 6107619411)) (node (lf 2105599) (lf 101165405175834) (lf 2105599) (lf 2105599))) (node (node (lf 113811198828687) (lf 1144040758115811430) (lf 113811198828687) (lf 113811198828687)) (node (lf 434227) (lf 1026933971449708622) (lf 434227) (lf 434227)) (node (lf 17248788697) (lf 7969714092754625363980) (lf 17248788697) (lf 17248788697)) (node (lf 3244337) (lf 120959031083044) (lf 3244337) (lf 3244337))) (node (node (lf 1677910037) (lf 139646433132572) (lf 1677910037) (lf 1677910037)) (node (lf 12685107381) (lf 1022408384407977998) (lf 12685107381) (lf 12685107381)) (node (lf 893027) (lf 792711605111881742) (lf 893027) (lf 893027)) (node (lf 3244383) (lf 118759604600920) (lf 3244383) (lf 3244383))) (node (node (lf 105014032031887) (lf 9298194927933650157598) (lf 105014032031887) (lf 105014032031887)) (node (lf 5973286983) (lf 124809335013408) (lf 5973286983) (lf 5973286983)) (node (lf 2056403) (lf 120959030951956) (lf 2056403) (lf 2056403)) (lf 113258757996572))) (node (node (node (lf 1384581) (lf 1026932874152804428) (lf 1384581) (lf 1384581)) (node (lf 11745452171) (lf 927843783860142138) (lf 11745452171) (lf 11745452171)) (node (lf 52232775721031) (lf 124807858077766) (lf 52232775721031) (lf 52232775721031)) (node (lf 3195149) (lf 120956614475802) (lf 3195149) (lf 3195149))) (node (node (lf 5436219409) (lf 1035914782559158300) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703188) (lf 9372081009808703979598) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1859779) (lf 120958896668684) (lf 1859779) (lf 1859779)) (node (lf 3506491) (lf 1153049059096592422) (lf 3506491) (lf 3506491))) (node (node (lf 7969822190145161576596) (lf 6862972508620426952734) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 2621472) (lf 1130511268542185492) (lf 2621472) (lf 2621472)) (node (lf 1859755) (lf 990900779202691086) (lf 1859755) (lf 1859755)) (node (lf 3359083) (lf 140753059151976) (lf 3359083) (lf 3359083))) (node (node (lf 2617548835) (lf 918829987132964910) (lf 2617548835) (lf 2617548835)) (node (lf 6107537483) (lf 124809335062566) (lf 6107537483) (lf 6107537483)) (node (lf 7852433461) (lf 990876590483390486) (lf 7852433461) (lf 7852433461)) (lf 139646903238684)))) (node (node (node (node (lf 1335429) (lf 918829990421299246) (lf 1335429) (lf 1335429)) (node (lf 8412526037914533249156) (lf 1026916379263713326) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 120960038027404) (lf 124807858815046) (lf 120960038027404) (lf 120960038027404)) (node (lf 1711436586065756268) (lf 972878684648833046) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 13624270987) (lf 117653784674309) (lf 13624270987) (lf 13624270987)) (node (lf 11142328842871013457958) (lf 8486529196882861523002) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1777753) (lf 828740406157099020) (lf 1777753) (lf 1777753)) (node (lf 3326231) (lf 140749837697056) (lf 3326231) (lf 3326231))) (node (node (lf 12013756563) (lf 1026919677798285340) (lf 12013756563) (lf 12013756563)) (node (lf 20804157462) (lf 9298185951520720978006) (lf 20804157462) (lf 20804157462)) (node (lf 13208364209916567371846) (lf 6124994650483552600078) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3375437) (lf 140749300170800) (lf 3375437) (lf 3375437))) (node (node (lf 18143888236565) (lf 9371783745845017919518) (lf 18143888236565) (lf 18143888236565)) (node (lf 97926681115941660810297348) (lf 124809334931478) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16040911055) (lf 7969687075554907602964) (lf 16040911055) (lf 16040911055)) (node (lf 3375485) (lf 140752253911108) (lf 3375485) (lf 3375485)))) (node (node (node (lf 303109) (lf 98964972716084) (lf 303109) (lf 303109)) (node (lf 3288670247) (lf 7896125296833490157620) (lf 3288670247) (lf 3288670247)) (node (lf 1071970524325265550) (lf 15235252304) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 210015244730462) (lf 846764701210902554) (lf 210015244730462) (lf 210015244730462))) (node (node (lf 43432789811215) (lf 1135032458745249797) (lf 43432789811215) (lf 43432789811215)) (node (lf 8781505959783715651726) (lf 8412679180088710447180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16913244364) (lf 990874390789013516) (lf 16913244364) (lf 16913244364)) (node (lf 3326241) (lf 120957017128992) (lf 3326241) (lf 3326241))) (node (node (lf 1237015) (lf 1144026463994478620) (lf 1237015) (lf 1237015)) (node (lf 11585104749883086422042) (lf 1022407284762116108) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 7047274537) (lf 828750301896114190) (lf 7047274537) (lf 7047274537)) (node (lf 3473751) (lf 972885284000301124) (lf 3473751) (lf 3473751))) (node (node (lf 52228882915343) (lf 1134993975838146590) (lf 52228882915343) (lf 52228882915343)) (node (lf 118211393167559) (lf 1022407286104293408) (lf 118211393167559) (lf 118211393167559)) (node (lf 679987) (lf 103366442254356) (lf 679987) (lf 679987)) (node (lf 86863432089607) (lf 140752254074968) (lf 86863432089607) (lf 86863432089607)))) (node (node (node (lf 598033) (lf 1026922978548154426) (lf 598033) (lf 598033)) (node (lf 1400875) (lf 9371981916323250487348) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 16845881438) (lf 14430134467) (lf 14430134467)) (node (lf 3260675) (lf 104466222366746) (lf 3260675) (lf 3260675))) (node (node (lf 7600842271574581174406) (lf 1144052852743716988) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 417827) (lf 8412679181188222074958) (lf 417827) (lf 417827)) (node (lf 17181671640) (lf 855775198061051916) (lf 17181671640) (lf 17181671640)) (node (lf 3391797) (lf 990888686185218086) (lf 3391797) (lf 3391797))) (node (node (lf 5972893717) (lf 1144031961552699420) (lf 5972893717) (lf 5972893717)) (node (lf 138551150198964) (lf 138001461133326) (lf 138551150198964) (lf 138551150198964)) (node (lf 909387) (lf 101164599869454) (lf 909387) (lf 909387)) (node (lf 3375461) (lf 17181376606) (lf 3375461) (lf 3375461))) (node (node (lf 855771900802187406) (lf 810743596075876398) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 7047028805) (lf 1022408385884373028) (lf 7047028805) (lf 7047028805)) (node (lf 1728691) (lf 891794096388620308) (lf 1728691) (lf 1728691)) (lf 9060384796))) (node (node (node (lf 1646737) (lf 963883575726948357) (lf 1646737) (lf 1646737)) (node (lf 11879669901) (lf 9371873833230728282170) (lf 11879669901) (lf 11879669901)) (node (lf 52232641372183) (lf 15235514448) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162383) (lf 6125057710773940551712) (lf 3162383) (lf 3162383))) (node (node (lf 10805715085) (lf 837765192095219740) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995733) (lf 1135024762163740756) (lf 103915996995733) (lf 103915996995733)) (node (lf 57731139018789) (lf 120959030886412) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408193) (lf 1044936280431722544) (lf 3408193) (lf 3408193))) (node (node (lf 32437539397651) (lf 8412499010814847860766) (lf 32437539397651) (lf 32437539397651)) (node (lf 1597507) (lf 120956211978260) (lf 1597507) (lf 1597507)) (node (lf 1126030763894587562) (lf 972855591146553358) (lf 1126030763894587562) (lf 1126030763894587562)) (node (lf 3482023) (lf 120959568166982) (lf 3482023) (lf 3482023))) (node (node (lf 11476983971) (lf 7896134300734210031662) (lf 11476983971) (lf 11476983971)) (node (lf 13758980235) (lf 103365904982064) (lf 13758980235) (lf 13758980235)) (node (lf 138554908639412) (lf 6493974572352735019030) (lf 138554908639412) (lf 138554908639412)) (lf 810734803405406238)))) (node (node (node (node (lf 1335431) (lf 95666437832750) (lf 1335431) (lf 1335431)) (node (lf 6912548903) (lf 8486529190285791756334) (lf 6912548903) (lf 6912548903)) (node (lf 44535523106831) (lf 16846127288) (lf 44535523106831) (lf 44535523106831)) (node (lf 1711436586065756268) (lf 120958896750614) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1155085) (lf 1026938371845161046) (lf 1155085) (lf 1155085)) (node (lf 97318524510351) (lf 9371981919621785370682) (lf 97318524510351) (lf 97318524510351)) (node (lf 5973385241) (lf 5903624713299868942348) (lf 5973385241) (lf 5973385241)) (node (lf 3277083) (lf 120958896832544) (lf 3277083) (lf 3277083))) (node (node (lf 29139004465171) (lf 918836583665713180) (lf 29139004465171) (lf 29139004465171)) (node (lf 101716906541208) (lf 1035953265466703962) (lf 101716906541208) (lf 101716906541208)) (node (lf 135805324288199) (lf 7231799294908138962958) (lf 135805324288199) (lf 135805324288199)) (node (lf 3178833) (lf 1153049059767681072) (lf 3178833) (lf 3178833))) (node (node (lf 1279039888305635348) (lf 9298077834343338311710) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 8412634141899923931268) (lf 103364428587034) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16040714415) (lf 828750302298767380) (lf 16040714415) (lf 16040714415)) (node (lf 3473789) (lf 140750776565830) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1351813) (lf 1135006070465789957) (lf 1351813) (lf 1351813)) (node (lf 7046832169) (lf 7896134304032744914996) (lf 7046832169) (lf 7046832169)) (node (lf 1513254010252525584) (lf 16846127292) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 140204310388927) (lf 990879889286758426) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 81605370651179753903570950) (lf 1144039658604183652) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 3288719377) (lf 1026932871938129996) (lf 3288719377) (lf 3288719377)) (node (lf 69825364451407) (lf 7969687071156861091852) (lf 69825364451407) (lf 69825364451407)) (node (lf 3260709) (lf 140748226543648) (lf 3260709) (lf 3260709))) (node (node (lf 118208171548823) (lf 1026933971449659420) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916399583387) (lf 1022425976460066828) (lf 103916399583387) (lf 103916399583387)) (node (lf 15638257893) (lf 7305631307199385174030) (lf 15638257893) (lf 15638257893)) (node (lf 3277145) (lf 108863999836230) (lf 3277145) (lf 3277145))) (node (node (lf 88521357615255) (lf 9298122870339612098590) (lf 88521357615255) (lf 88521357615255)) (node (lf 7896134315035445444742) (lf 103364831240224) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2007267) (lf 120958628298772) (lf 2007267) (lf 2007267)) (lf 98964972404764))) (node (node (node (lf 79791760605869320014184452) (lf 1135009369739460666) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 7896125300132025040954) (lf 3959775267) (lf 3959775267)) (node (lf 48933972369429) (lf 1022435875822960708) (lf 48933972369429) (lf 48933972369429)) (node (lf 3547567) (lf 103364428546074) (lf 3547567) (lf 3547567))) (node (node (lf 2214731791) (lf 810734797835190300) (lf 2214731791) (lf 2214731791)) (node (lf 12550840499) (lf 1026933971449757774) (lf 12550840499) (lf 12550840499)) (node (lf 17181638816) (lf 1153018271025725452) (lf 17181638816) (lf 17181638816)) (node (lf 3408183) (lf 120958896881702) (lf 3408183) (lf 3408183))) (node (node (lf 12416393367) (lf 139646433181724) (lf 12416393367) (lf 12416393367)) (node (lf 140200551768223) (lf 124804099981326) (lf 140200551768223) (lf 140200551768223)) (node (lf 1007659) (lf 120958896685070) (lf 1007659) (lf 1007659)) (node (lf 3506533) (lf 140750643232836) (lf 3506533) (lf 3506533))) (node (node (lf 2214846493) (lf 7600896323561772761134) (lf 2214846493) (lf 2214846493)) (node (lf 13490512069) (lf 1044959919126413348) (lf 13490512069) (lf 13490512069)) (node (lf 958565) (lf 140752253517844) (lf 958565) (lf 958565)) (lf 9060433948))) (node (node (node (lf 7379454317793767374980) (lf 1135020364855738446) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11879620749) (lf 1035930175722389562) (lf 11879620749) (lf 11879620749)) (node (lf 119311441748119) (lf 120960775381080) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293455) (lf 6494001599448057430048) (lf 3293455) (lf 3293455))) (node (node (lf 1204243) (lf 963865983540641820) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 138546787336276) (lf 101716973625493) (lf 101716973625493)) (node (lf 107598678076771388835266596) (lf 120955675066380) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3457347) (lf 891816092124102704) (lf 3457347) (lf 3457347))) (node (node (lf 50031738740763) (lf 7600869293167915466782) (lf 50031738740763) (lf 50031738740763)) (node (lf 13624713411) (lf 1044959918052671508) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 1153049057485979662) (lf 1957999) (lf 1957999)) (node (lf 3506547) (lf 118760007254104) (lf 3506547) (lf 3506547))) (node (node (lf 55528894275619) (lf 9371873826633658515502) (lf 55528894275619) (lf 55528894275619)) (node (lf 1679437) (lf 1022425978875985968) (lf 1679437) (lf 1679437)) (node (lf 206715971502168) (lf 7231844335302459260950) (lf 206715971502168) (lf 206715971502168)) (lf 86867055984645))))) (node (node (node (node (node (lf 548871) (lf 1035914782559158279) (lf 548871) (lf 548871)) (node (lf 10773348927598900822020) (lf 1135002771931168814) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12249124496039062568972) (lf 140749300523056) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1040507) (lf 828753600967917590) (lf 1040507) (lf 1040507))) (node (node (lf 1812062219) (lf 126452763508820) (lf 1812062219) (lf 1812062219)) (node (lf 103365905563788) (lf 8486466146488078221370) (lf 103365905563788) (lf 103365905563788)) (node (lf 135804116066455) (lf 140752723837016) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277077) (lf 1153018272367902752) (lf 3277077) (lf 3277077))) (node (node (lf 10134659219) (lf 1144009971319816220) (lf 10134659219) (lf 10134659219)) (node (lf 6936804533563976614036) (lf 1135033558256894036) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1099005867797004484) (lf 5682263785514463297550) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3293509) (lf 1044938479454978096) (lf 3293509) (lf 3293509))) (node (node (lf 102815008776339) (lf 7600896314765679738910) (lf 102815008776339) (lf 102815008776339)) (node (lf 1613893) (lf 103364160151574) (lf 1613893) (lf 1613893)) (node (lf 8523735087) (lf 7969669061156398088212) (lf 8523735087) (lf 8523735087)) (node (lf 3424633) (lf 17181425758) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1335443) (lf 1135002771930857479) (lf 1335443) (lf 1335443)) (node (lf 783718705347707014) (lf 9372080992216517935150) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 100949364644899552838074382) (lf 17181728952) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1153060609606975708) (lf 140750240268310) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 81000833945388945089052676) (lf 1144031961552699399) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131403519221903) (lf 963882476215369804) (lf 131403519221903) (lf 131403519221903)) (node (lf 52232909840411) (lf 7231790286609372577804) (lf 52232909840411) (lf 52232909840411)) (node (lf 3408159) (lf 120959031050272) (lf 3408159) (lf 3408159))) (node (node (lf 83418980732527781374738436) (lf 1026922976333217820) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 101716906541208) (lf 1144052852273938522) (lf 101716906541208) (lf 101716906541208)) (node (lf 9076870068535266394278) (lf 828747003361181710) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342673) (lf 17181409464) (lf 3342673) (lf 3342673))) (node (node (lf 18144022454287) (lf 8412643126002923978782) (lf 18144022454287) (lf 18144022454287)) (node (lf 56630151028807) (lf 1022425977399590938) (lf 56630151028807) (lf 56630151028807)) (node (lf 140753462165680) (lf 720657310548230164) (lf 140753462165680) (lf 140753462165680)) (node (lf 3408255) (lf 1153049061244076102) (lf 3408255) (lf 3408255)))) (node (node (node (lf 581639) (lf 1144013269854748679) (lf 581639) (lf 581639)) (node (lf 11879653541) (lf 1144013269855010868) (lf 11879653541) (lf 11879653541)) (node (lf 6107603027) (lf 17181728956) (lf 6107603027) (lf 6107603027)) (node (lf 1148555360443678910) (lf 990888685379911706) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 113811198713999) (lf 1135033558256893959) (lf 113811198713999) (lf 113811198713999)) (node (lf 1450153) (lf 9372081008709192351820) (lf 1450153) (lf 1450153)) (node (lf 69825364418591) (lf 846764700271378444) (lf 69825364418591) (lf 69825364418591)) (node (lf 3440943) (lf 140749837729828) (lf 3440943) (lf 3440943))) (node (node (lf 963857191877664902) (lf 6040485916) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 9224227824150619963546) (lf 124803965763596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638241449) (lf 828753600431046670) (lf 15638241449) (lf 15638241449)) (node (lf 3473755) (lf 12348801104) (lf 3473755) (lf 3473755))) (node (node (lf 105014166282383) (lf 8486529181489698734110) (lf 105014166282383) (lf 105014166282383)) (node (lf 1646665) (lf 1022425977802244128) (lf 1646665) (lf 1646665)) (node (lf 2023635) (lf 140750106034196) (lf 2023635) (lf 2023635)) (lf 112155286536197))) (node (node (node (lf 1646727) (lf 963882479503720524) (lf 1646727) (lf 1646727)) (node (lf 1400971) (lf 9371864826031473524794) (lf 1400971) (lf 1400971)) (node (lf 12544308434414017740820) (lf 124807857963078) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3260681) (lf 104463940173850) (lf 3260681) (lf 3260681))) (node (node (lf 5435957261) (lf 963857187447488540) (lf 5435957261) (lf 5435957261)) (node (lf 1482805) (lf 9371972923417646891086) (lf 1482805) (lf 1482805)) (node (lf 811043) (lf 120958628233228) (lf 811043) (lf 811043)) (node (lf 3391803) (lf 1153030367398641702) (lf 3391803) (lf 3391803))) (node (node (lf 12416458905) (lf 1144040757645852700) (lf 12416458905) (lf 12416458905)) (node (lf 139650795946142) (lf 103364025933844) (lf 139650795946142) (lf 139650795946142)) (node (lf 1958091) (lf 7305793436785970806798) (lf 1958091) (lf 1958091)) (node (lf 3457383) (lf 14765490270) (lf 3457383) (lf 3457383))) (node (node (lf 10805829777) (lf 8486340039101441851438) (lf 10805829777) (lf 10805829777)) (node (lf 15638143177) (lf 124807321796646) (lf 15638143177) (lf 15638143177)) (node (lf 8389566517) (lf 846761402407534614) (lf 8389566517) (lf 8389566517)) (lf 126452897726492)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144001175831429150) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 125906229436579) (lf 8486466139891008454702) (lf 125906229436579) (lf 125906229436579)) (node (lf 121509793800333) (lf 16845865144) (lf 121509793800333) (lf 121509793800333)) (node (lf 2089211) (lf 846773497035620374) (lf 2089211) (lf 2089211))) (node (node (lf 13624254603) (lf 139646433132549) (lf 13624254603) (lf 13624254603)) (node (lf 26941189349415) (lf 1035930175722438714) (lf 26941189349415) (lf 26941189349415)) (node (lf 9076770979996205891734) (lf 140753059471464) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3227927) (lf 972878685319921696) (lf 3227927) (lf 3227927))) (node (node (lf 10403111059) (lf 98961684070428) (lf 10403111059) (lf 10403111059)) (node (lf 9002857884217955877012) (lf 1035945568885227606) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1099004218327990436) (lf 666610816484802574) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227975) (lf 1153029268558086192) (lf 3227975) (lf 3227975))) (node (node (lf 102265185853586) (lf 8412553054010376405022) (lf 102265185853586) (lf 102265185853586)) (node (lf 55531042086981) (lf 1022425977131155478) (lf 55531042086981) (lf 55531042086981)) (node (lf 1958095) (lf 828747003763834900) (lf 1958095) (lf 1958095)) (node (lf 3539321) (lf 107758448410692) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1089541) (lf 918833288956182580) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 837768492777685044) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1071970524325265550) (lf 124807724630084) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 2089087) (lf 140752253534230) (lf 2089087) (lf 2089087))) (node (node (lf 13758505101) (lf 139646433181701) (lf 13758505101) (lf 13758505101)) (node (lf 131404458745999) (lf 1135019264605585484) (lf 131404458745999) (lf 131404458745999)) (node (lf 12765696388194831515674) (lf 8559955859918876213260) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211553) (lf 891800692518862880) (lf 3211553) (lf 3211553))) (node (node (lf 810731505810817156) (lf 112155823800348) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1414197357163462682) (lf 16845865059) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 7047274597) (lf 990876589946519566) (lf 7047274597) (lf 7047274597)) (node (lf 3490133) (lf 14765506744) (lf 3490133) (lf 3490133))) (node (node (lf 52229017165839) (lf 86867459080222) (lf 52229017165839) (lf 52229017165839)) (node (lf 98531217821732469624815622) (lf 138003474497562) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 958547) (lf 828759098391920660) (lf 958547) (lf 958547)) (node (lf 3539327) (lf 127558113624144) (lf 3539327) (lf 3539327)))) (node (node (node (lf 1630343) (lf 102263641767994) (lf 1630343) (lf 1630343)) (node (lf 15637815465) (lf 1135006070466101300) (lf 15637815465) (lf 15637815465)) (node (lf 6107586627) (lf 15235268688) (lf 6107586627) (lf 6107586627)) (node (lf 2105597) (lf 120958628347930) (lf 2105597) (lf 2105597))) (node (node (lf 6420178585566483398790) (lf 1144040757645852679) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 3959857203) (lf 1135020364117213262) (lf 3959857203) (lf 3959857203)) (node (lf 14832836769) (lf 990879888347234316) (lf 14832836769) (lf 14832836769)) (node (lf 3260721) (lf 1153049058962374692) (lf 3260721) (lf 3260721))) (node (node (lf 2214797335) (lf 117653784674332) (lf 2214797335) (lf 2214797335)) (node (lf 139100906021045) (lf 1022413881966198798) (lf 139100906021045) (lf 139100906021045)) (node (lf 893003) (lf 1153018271159943182) (lf 893003) (lf 893003)) (node (lf 3277151) (lf 140751985377368) (lf 3277151) (lf 3277151))) (node (node (lf 105014031999119) (lf 9371981904228622581790) (lf 105014031999119) (lf 105014031999119)) (node (lf 7047028807) (lf 138003474546720) (lf 7047028807) (lf 7047028807)) (node (lf 2056371) (lf 104463537520660) (lf 2056371) (lf 2056371)) (lf 5637373957))) (node (node (node (lf 1646725) (lf 1144026464464650316) (lf 1646725) (lf 1646725)) (node (lf 12550758563) (lf 8412643141396086767674) (lf 12550758563) (lf 12550758563)) (node (lf 52232775720983) (lf 1044959921408114758) (lf 52232775720983) (lf 52232775720983)) (node (lf 3244301) (lf 120956614590490) (lf 3244301) (lf 3244301))) (node (node (lf 9731956877) (lf 1134993975837704220) (lf 9731956877) (lf 9731956877)) (node (lf 101716973740197) (lf 117653784674388) (lf 101716973740197) (lf 101716973740197)) (node (lf 1859747) (lf 140750105968652) (lf 1859747) (lf 1859747)) (node (lf 3522875) (lf 103366442483760) (lf 3522875) (lf 3522875))) (node (node (lf 1269787) (lf 7600842271570151194654) (lf 1269787) (lf 1269787)) (node (lf 21475229728) (lf 1022425976996937748) (lf 21475229728) (lf 21475229728)) (node (lf 2056395) (lf 1153030365788028942) (lf 2056395) (lf 2056395)) (node (lf 3457387) (lf 120959433949252) (lf 3457387) (lf 3457387))) (node (node (lf 2885984291) (lf 7896125293534955274286) (lf 2885984291) (lf 2885984291)) (node (lf 6107553867) (lf 1044959919260631078) (lf 6107553867) (lf 6107553867)) (node (lf 16980549861) (lf 693636812295585814) (lf 16980549861) (lf 16980549861)) (lf 139646432673799)))) (node (node (node (node (lf 1597573) (lf 927837189676056622) (lf 1597573) (lf 1597573)) (node (lf 1368103) (lf 1035923578652672046) (lf 1368103) (lf 1368103)) (node (lf 120960037978252) (lf 15235219536) (lf 120960037978252) (lf 120960037978252)) (node (lf 1711436586065756268) (lf 120958628315158) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 11476885643) (lf 117656670388310) (lf 11476885643) (lf 11476885643)) (node (lf 11142328842871013457934) (lf 9298185936127558189114) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 5973401685) (lf 846754804666581004) (lf 5973401685) (lf 5973401685)) (node (lf 3162395) (lf 104466222415904) (lf 3162395) (lf 3162395))) (node (node (lf 14161240211) (lf 1035926877187244060) (lf 14161240211) (lf 14161240211)) (node (lf 170427658059798) (lf 9371972927815693402198) (lf 170427658059798) (lf 170427658059798)) (node (lf 13208364209916567371814) (lf 828744804337893390) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3457357) (lf 1153040263674527792) (lf 3457357) (lf 3457357))) (node (node (lf 18143888236557) (lf 918821191039942686) (lf 18143888236557) (lf 18143888236557)) (node (lf 97926681115943860034904068) (lf 124804636852246) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 16040911023) (lf 990876590349172756) (lf 16040911023) (lf 16040911023)) (node (lf 3391869) (lf 140750642462788) (lf 3391869) (lf 3391869)))) (node (node (node (lf 565253) (lf 1026919680013271092) (lf 565253) (lf 565253)) (node (lf 7046766631) (lf 918833286070501428) (lf 7046766631) (lf 7046766631)) (node (lf 1513254010252525640) (lf 118759873077336) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 1720444884832075870) (lf 855771900465643546) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 43433863536651) (lf 1135032459349426276) (lf 43433863536651) (lf 43433863536651)) (node (lf 8781505959233624260750) (lf 8486466156383682871372) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 52232909938767) (lf 828747003226963980) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178789) (lf 972865486751203360) (lf 3178789) (lf 3178789))) (node (node (lf 5838725143) (lf 113255335444508) (lf 5838725143) (lf 5838725143)) (node (lf 105016045559987) (lf 124806918930444) (lf 105016045559987) (lf 105016045559987)) (node (lf 7047258185) (lf 846764700405596174) (lf 7047258185) (lf 7047258185)) (node (lf 3178841) (lf 120959433900100) (lf 3178841) (lf 3178841))) (node (node (lf 52228882882575) (lf 1144001175227105310) (lf 52228882882575) (lf 52228882882575)) (node (lf 127008023060679) (lf 1022408385615937568) (lf 127008023060679) (lf 127008023060679)) (node (lf 13651140117477859147826) (lf 882806691967041556) (lf 13651140117477859147826) (lf 13651140117477859147826)) (node (lf 86870478536732) (lf 17181671518) (lf 86870478536732) (lf 86870478536732)))) (node (node (node (lf 335897) (lf 1035930177802911802) (lf 335897) (lf 335897)) (node (lf 3154468899) (lf 9372080995515052818484) (lf 3154468899) (lf 3154468899)) (node (lf 14430134419) (lf 127558584090728) (lf 14430134419) (lf 14430134419)) (node (lf 3326211) (lf 103364428431386) (lf 3326211) (lf 3326211))) (node (node (lf 7600842271574514024582) (lf 1144052852273938439) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 417811) (lf 8486466157483194499150) (lf 417811) (lf 417811)) (node (lf 14765719712) (lf 828759097855049740) (lf 14765719712) (lf 14765719712)) (node (lf 3424565) (lf 1044936279760633894) (lf 3424565) (lf 3424565))) (node (node (lf 5972959257) (lf 125351037190172) (lf 5972959257) (lf 5972959257)) (node (lf 105015911243935) (lf 1022424877082640398) (lf 105015911243935) (lf 105015911243935)) (node (lf 909355) (lf 120958628249614) (lf 909355) (lf 909355)) (node (lf 3391845) (lf 14765506748) (lf 3391845) (lf 3391845))) (node (node (lf 855771900802154638) (lf 9297969756748374245422) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 5973352521) (lf 124806919127076) (lf 5973352521) (lf 5973352521)) (node (lf 9224480056518695862450) (lf 120956211822612) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 117656670355484))) (node (node (node (lf 1384601) (lf 963883579015348302) (lf 1384601) (lf 1384601)) (node (lf 11476967565) (lf 963872580610719802) (lf 11476967565) (lf 11476967565)) (node (lf 12617996333166656897094) (lf 15234482256) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3211535) (lf 6493992592248802672672) (lf 3211535) (lf 3211535))) (node (node (lf 11879456909) (lf 918829986595848220) (lf 11879456909) (lf 11879456909)) (node (lf 103916265447589) (lf 1144031961552699476) (lf 103916265447589) (lf 103916265447589)) (node (lf 59930162274341) (lf 104463000649740) (lf 59930162274341) (lf 59930162274341)) (node (lf 3440961) (lf 140749837828144) (lf 3440961) (lf 3440961))) (node (node (lf 50029725442067) (lf 9297942726354516951070) (lf 50029725442067) (lf 50029725442067)) (node (lf 4765294659) (lf 124809334915092) (lf 4765294659) (lf 4765294659)) (node (lf 8389501029) (lf 120955809284110) (lf 8389501029) (lf 8389501029)) (node (lf 3359091) (lf 14765506640) (lf 3359091) (lf 3359091))) (node (node (lf 12013854883) (lf 927837186790375470) (lf 12013854883) (lf 12013854883)) (node (lf 13893198019) (lf 124807187660848) (lf 13893198019) (lf 13893198019)) (node (lf 17114783975) (lf 828750302432985110) (lf 17114783975) (lf 17114783975)) (lf 837756401169678366)))) (node (node (node (node (lf 1597575) (lf 1026916381478387758) (lf 1597575) (lf 1597575)) (node (lf 3154436131) (lf 9298185929530488422446) (lf 3154436131) (lf 3154436131)) (node (lf 61029271347279) (lf 12348842078) (lf 61029271347279) (lf 61029271347279)) (node (lf 208915598835820) (lf 103364160110614) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 15944059559947) (lf 1035945571099918422) (lf 15944059559947) (lf 15944059559947)) (node (lf 105015240155303) (lf 9372080998813587701818) (lf 105015240155303) (lf 105015240155303)) (node (lf 12691760790363645214744) (lf 6051198665889813790732) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3375389) (lf 103364831199264) (lf 3375389) (lf 3375389))) (node (node (lf 29139004497941) (lf 927843783054671900) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416614568) (lf 1135032458745249882) (lf 12416614568) (lf 12416614568)) (node (lf 135805324288167) (lf 990874390923231246) (lf 135805324288167) (lf 135805324288167)) (node (lf 3211601) (lf 12752224440) (lf 3211601) (lf 3211601))) (node (node (lf 1279039888305635340) (lf 9371864810638310735902) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 1026930679425286276) (lf 124807187480602) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 17248936169) (lf 846764700808249364) (lf 17248936169) (lf 17248936169)) (node (lf 3506557) (lf 972886377472131142) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1613957) (lf 1135006071070359604) (lf 1613957) (lf 1613957)) (node (lf 11342766245) (lf 927840485325258804) (lf 11342766245) (lf 11342766245)) (node (lf 1513254010252492816) (lf 12617277534) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 1153061709118619886) (lf 720660609083113498) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 81605370723237347941498886) (lf 1144039658134208519) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 1369121227842846736) (lf 1035940071327088716) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 52232909873183) (lf 990876589812301836) (lf 52232909873183) (lf 52232909873183)) (node (lf 3309861) (lf 990883188492779556) (lf 3309861) (lf 3309861))) (node (node (lf 118208171532435) (lf 1035941170838618140) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015911276699) (lf 124803965648908) (lf 105015911276699) (lf 105015911276699)) (node (lf 128108608659625) (lf 720654011073822734) (lf 128108608659625) (lf 128108608659625)) (node (lf 3342681) (lf 972886383511928902) (lf 3342681) (lf 3342681))) (node (node (lf 88521357615247) (lf 9371909846634584522782) (lf 88521357615247) (lf 88521357615247)) (node (lf 8486430125394151096454) (lf 124807187529760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2007251) (lf 140749837598740) (lf 2007251) (lf 2007251)) (lf 98965106622492))) (node (node (node (lf 1106053) (lf 1144016568860000314) (lf 1106053) (lf 1106053)) (node (lf 3959775243) (lf 918836584605384762) (lf 3959775243) (lf 3959775243)) (node (lf 48933972254741) (lf 124809335308356) (lf 48933972254741) (lf 48933972254741)) (node (lf 3383707) (lf 140750106083354) (lf 3383707) (lf 3383707))) (node (node (lf 3288473615) (lf 837756396002066460) (lf 3288473615) (lf 3288473615)) (node (lf 12148170915) (lf 1035941170838716494) (lf 12148170915) (lf 12148170915)) (node (lf 140752254075040) (lf 103366442188812) (lf 140752254075040) (lf 140752254075040)) (node (lf 3424567) (lf 140750106181670) (lf 3424567) (lf 3424567))) (node (node (lf 14563877015) (lf 1035953265466703900) (lf 14563877015) (lf 14563877015)) (node (lf 105015844126878) (lf 1044959917650018318) (lf 105015844126878) (lf 105015844126878)) (node (lf 614443) (lf 103363623239694) (lf 614443) (lf 614443)) (node (lf 3539301) (lf 140750777450566) (lf 3539301) (lf 3539301))) (node (node (lf 2214830105) (lf 837765193840148526) (lf 2214830105) (lf 2214830105)) (node (lf 14564270279) (lf 1022413883576811558) (lf 14564270279) (lf 14564270279)) (node (lf 958549) (lf 140747421237268) (lf 958549) (lf 958549)) (lf 125353251864604))) (node (node (node (lf 1138699) (lf 117656670355540) (lf 1138699) (lf 1138699)) (node (lf 12685025421) (lf 1135009369000935482) (lf 12685025421) (lf 12685025421)) (node (lf 135804250415303) (lf 124809335472216) (lf 135804250415303) (lf 135804250415303)) (node (lf 3326223) (lf 990883188224344096) (lf 3326223) (lf 3326223))) (node (node (lf 1543675923) (lf 95663551791132) (lf 1543675923) (lf 1543675923)) (node (lf 134702591025317) (lf 139646433181780) (lf 134702591025317) (lf 134702591025317)) (node (lf 134705812644037) (lf 140752253452300) (lf 134705812644037) (lf 134705812644037)) (node (lf 3178821) (lf 103365904826416) (lf 3178821) (lf 3178821))) (node (node (lf 85231410240267290920763402) (lf 810734799982854174) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 13624729795) (lf 140752723279892) (lf 13624729795) (lf 13624729795)) (node (lf 8523735143) (lf 5682272796012252938260) (lf 8523735143) (lf 8523735143)) (node (lf 3539315) (lf 140751985426520) (lf 3539315) (lf 3539315))) (node (node (lf 55528894308389) (lf 963865983540953134) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535388872717) (lf 124806381568048) (lf 44535388872717) (lf 44535388872717)) (node (lf 25233883240) (lf 7969714098252183502870) (lf 25233883240) (lf 25233883240)) (lf 86867055984647))))))
set_option maxRecDepth 524288 in
private def p29805 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44366df81951ca5442e2c3857f1445442667a8dcd03363a9a883c3df07c60e1265fc195033632fa71cc16b063937662c78dd587e210c2687cdd91a1e10746ea4dfd9d4634e420e8ea49a7734ec6fe81b11c71441671e8e0103623502881c01900360632880cfbd0ea943f6271858321f943fe29685a6a1fb088428b50fb8b0e40863029020a1f3178c2bb86178c0a185a87bc265050943d629682b90b4d43ce01c803f082d43c636f879aa1df0fbc7e150ed83322e62875c3a91dcd10ce2c784329f7f3efc1b650e984b2409230cc6050c313f4e12c8fd2a1cf09cc2ba50e58b1e16aa871c58b0b4d438622684b90955408630b87a3a0421e8a38dc7750e35331e25c8630997332e466381991c6932e60ca819b1971437e3d0865d06d511ee23d85d6a1bb0b3c17550dba11a434a86cc039007a435e16082610509435636982eaa1a70b3418950d18ad216aa7f4cfe90b6d1b1e2c182210d8e0a62867c23317dd42de85b805ca19b163c2d250cb807200f42d38569050932be01d8039007e32bc27a8ca6a193162c293475b8eea1d6a863c60f0c220a8c1b250c58afe1452861c60f0c220a8c1b046658f02199402e50c18e4e078c37886b4a17f10fc84fd09f00b9428e02e90a304011d663ac87890f3542f624081d6a1771cdc345c7910d1542e63b38746a153059c85447798f321de42db50b183c642c434746838f261a0a85bd0ad0cc519f636887510cf942d607f81389fff183c7ff466d82be05020c2c1850cd91b7e3c486de8ef71e243bd85b68dab1e6436a50b38d5a19d63c88674a1631e04358509da162427458850b18972130c570473588ee1cd428a50af81e64002856c7930cd942ae0b490a981f201f2853c66d0f261a32852c72b08c9428e35c86628ccf0174333873ca1430174220909fa13e199239dc73b213f1e0439048c180920ada35dc7810d7522f645e88c100f91d267df836a8c6f05ac03e41918972113425587490ea61bb43d683310aae18da0c7c1910042063a84ec4bd15b1426e16090998b220ad230ecfc30bca187284bc3310dde12c284ac2390401424e17282e320854146307859b20a11bbe37786fb0e95424630586348e671e243994ff18c1605ec7f8508f8df61bba846c6e10ecf1dd43b347a38f4640c2845cfe50f29409630590249fdf182c0be8fc1065e157c7f750898c2218a42e08342a04f138c81350878afe18c2842c2b906dd420e1d485148cbf197c832508187e2104283fc3e500f941f629685a48d2f1e4434b507b8d6641e6333805ca0ef113423c50758c220d6432250738a421522838c5910b551dbe3b78560a0df163431f506d8b220ac2835c5f90c7d1e5e30286348cb319643cb506984d615d2833c0cd08611d063d28740a0cb182425690638aaa18c2830c58d0c893fce3cb87990de9197e30287a30f4e197c32c87950e863fca82fc10f02911246308835b0c8d122e24885c7091541762c39030a0b7163c21650598b1e15d282bc3f907ee00b230ac6070c2a40a4319c6070afe18ca28cc4e30a3141562758595077617ec295505387e2403230fc57b0bca187a828c3590c81413e122823f0a11413627584ef04511db62b087950f4a1db232dc65b0e91412e2bd9049897a181c82386150f2a197c3d186f8a08f12f41f785850c0e16bc3188fe3095141163cc8742a0870fd41f9802ca08318c47f1cfe30e8540fe2eb903d81320e0c08b802ca0770d4414150398eca1ea281bc4ed09de00b281ac4c30c611c5e3ba8716a06712cc31550318c0e18ca817ceab1ba2066c67c502d819a09ac1ab82b4a05713a48065029a0421e8a363c5170d8e1d963c48764a04f0ea428c47358ece1dd439a502585a60cb2318c6070c61408e3a090218f4a1e52364c7750d91407e11385970455407602682270b2e3fda333c7730ccd406e1bd83be862300f411f81f304290c1e18385c106210a7e0268241053e089a80cc683030b1e4c3574183830a00240c15017821a042c2eb4eb385ba0d0a758c5c90baa1222757ceaf1d620f2c7594eaf879a0f5c75750158076058c03e501386160c1c2f9824b0a914046120823f0505403e5e383cb1791403630882650ae9402e0b583e7200940262ca900787e215d2000c00d0002117c1c84e75846a08e473a5005809a090c03e412b821204aa801c16703d1400602783e100f93ffe30883629ffb13ac30785f70bad3fee19c818a9ff303d40f446b98f261ae27fbc23f009a07cc1154ff5853e1c2e026824104591b9e3c8870a8d4f1b9c3cc86a69fe712ac25685af0c3b153c30e4ff186663fbe2da84ae9fdb099414482830692022c07b80b09fd718342f786288dcb3fac30e87950cbe1b943bb832d0ab616da7f5c54d0aa216dc1968fe98ef61e243744fe78b3a10d27f2c7a50dc93f8e32c87a69fc30ee40164fdf85ba0c3a7eec1d305460742283c4e90a0d3f6e34787810cf11be630385850c61197632e86f8866b05f419a41b9826e06e27ecc61b0aa20cb27e7c32f0b623f3a7ebc7a71fab1e643734fd3859e0cb27e8c31f1d293f3e19885510c2d3f3630387410e86197c32c87950f4e18542a58630864319d43c8871c863f0c8403b831e9f97176c2bd86169f930b4c1994fc785c608aa7e2c5e10c013f0e304844709513f06304817d06613efe3798fbd8f4a1e8a7ddc37f0789) (ReplayFast.packedGroup 6 0x19a43ca51c58cca19e28e1c573050d41de09b9076a3830b4c19751bf82be051a8dec6d90b6d46ee121822ca07f01d41ce463b8c7618e481f900ca373059c19251b782e20cba8dac2dd061546ce19c818ea363132437c51af82b605028afc44522bd46b6109850ea357153c30b51a98b3a15d28d3c72d0dd146962228462a3470ce41b151a185ba175a8cfc26b06cd467639686008877427c21d519b8cb61eb431a51998bc6185a8cbc09301ad46561328eb2a327082c1415191888e418a8c7c3bb085946362fb85930c7d462e2ed91899f9a12a42a78555230f185c8148630a0c7179430e8fcd09521e9c83151858df61c828c1cfbd20c612a28c0c75b09f145fe24b86009e873d0c2388e1aa2fb14b4380c4950bf914ee33187010a7545ee8148616a2f3185c8bbc72f0f3d45d61bd83bca2e7185c8b8d08b065d45be05c8d5aa2db1774226849722a945ae2598626a2d30914113516782c60c728b2d0450951458e1d2842ca2c30e44378805ca2bf125c23b515d8bde189a8adc7230f05456629685fca2af1de43d3466b8cb619aa8aac38f212d454e04880cea2a319643c2514f821e05740a0514d8bba452e29785fea2931cb43a2514788ee1ccc3a2514584d60d0a8a1c09101ad4506297913f8af23fc284bd0971f8544f625984daa277084c18451398f4e44de8228fc2a26b0e3c7ca461da08a196430e51338ca619da898c5ef0a0d44be04880d0a25b0fc421651298b361912893c4f908c61cbc3ae511f8af6185a862c57b218a408c30b50e18b3241aa862c44d216b0fb425450a987de12a284bc4630e121d1284ac10f02813fc61c784f89fdb166431f4fd98e6611da7e9c0f301a93f3e1bd83c09f93125c2fe4fc387da3f0a3d2c04722591e6602391288f27182c84b47918c223fb23c4c6051fb11e1e02491268e6b138c39a478187da3fc20c8c60b03211876302861c8eff18147e746c789c61b1a3bec4bd0df10cd630583348eef138c88f47758c163f4a3b9c04321691dc627190c48edf0934854476b8c0e43823b0c03521291d5e0ae831c80030f4c000475381163fea27cc4e109f1049601981248a2b138c28a4207806a081a101c0350405081601a8204840300d41004393806e0e4a1c8c03707210e5601b8394815300c405440ab806202aa052c0310149029e01880a68273010c09c4129806604a205dc041017502fe02080be817b010405e40c180820302111c04504450e5e01b8396841300d410441278066049a3a8c60b1f910eb602383ac875f011c1d743ab808e0eaa1d8c047076118d630386348a2f138c28b46a18f321a823a1c7990ead19a63d286688e471e943b046db8f4a1b6a32ac7730ca91c163b987048d7b1dcc35e46718ee619c2367c7730d9d19ee3b9867a8e231dcc391470f8ee61c42381c7810e051b063c086c08d1f1e0434746858f021a1237dc7810e1d1b8e37d86e28db31bec36c46ab8df61aaa397c7530e5d1c663a987188d531d4c35446a58ea61a9239fc7750edd0de63ba83788e5b1e243c346d78f121b5a384c7890e591bc637887088e531bc439f47278de21c9a389c6f10e251c063a8876a8da31d4436846bf8ea21afa329c7930ca51bf63c987008d331e4c34c44538f22114a328c7910ca116de3bf85b68cd71df42db46698eee16da2b0c7710ac1114e394845286f31bf41bc405d8cd60172331c66900b91986331805c8caf198402e400f8cae003a32ac655001d194e329800e866313040be832f0b6a181c198855f0aae18c43d387990e8612c2196c60b06590cbe305832e8667182c199461b8c0a186a7e5c6051f9512b630484ac8963182425844a98c1212a2255c609095512be30484ae89f7138427d44fd89c213f288ec04f2239446e024911aa20f13b4883466d809619b2864c4eb2191426e130909aa0c3183c830506f8c1e41ba83ac59b20e941ae307906aa03b08fc80e501f809a407a827c4e9209d406e027901aa077099481d502d8b3a40b282fc04b20bd40ce3069032a06b161481a4eb38c223aca095c03b0255089e026822684530134114422b809a08aa117c04d045d0f0602783c0878b013c1e243bf809e0efa1dec04f07790f0e02783c29f77013c7dd46438c1e190a320c60f0c81191630786448c7f183c31f46478c1e191a116c04d04593f1e0268fc6869718441a540b1807202c20fcc4ef03f10e162768384826300ec098412d807604b2069c04901a5035e02480d68a5713ac29541438096050a0a2c04b028905260258148828f012c0a340d580920352067c049019d034602480d0825f00ec097414180960502099c03b0265142627485088a1b13a4286452989d614a2293c4eb0a4d14962758524842b00f410a439d807e0e721cdc03f07350e8601f83a0873f00fc1cf43a3807e0e8a1a1c61106850d163088344868f18441a343498c220d22285c4e90a15143e274850e8c5b1834316462b8c1a18aa314c60d0c51189e3068626a22f181488b504d809a4132328c651001d44b60769128a25703a40768e8ca2530f2c85f5127819e024c892c0950ae9448e02e81250d06198a1c0c3c109da0e042eb512188aa115c016511f8afe145a88ec37f077d446e04a80d0a233012402682b2a22f18243038b26a22b013c245511385924392888c1c709b93b8e6b282911dc5443e724819719b9)) (q (ReplayFast.packedGroup 6 0x23e423b890525ba15ec30b879d0eb63fc430a89029fe34b748fe852d0a7a24047f888faa60f059c1935063888e12f48315305a61a241c23b8905260e1e547de9304a61f47f48be92f2a5a74b4c3c1530d8c9a4baa985c6f50cb21862984c02704294c1e96e8618a60b1df447f53038f061802841c4e321054c0630b902321514bfe8a885fca5fb0eec8fe92f3092614ac3368245004e089a97dce311eaa4be60ae8146a5ef454430052f58e461e52979c3bb0bf61222978d19111fd40262759008a5df423c3d79030a37b192431448f391fa12e447f479188ee2412311d15b0a2911de32791bd11ea11dc2f7890111f6188c81988f7071e15e427085f111e6170496e88ff0c12111c3c884fd24bb4b843aa47918f7207ec3c851bd88ee17c447982cf0c1617bc48088fb0c4640cc47b838f0af2138496e88ff088e19a43aa91bd09f1188e23b86230bde24042f888f311f616e492e835111e94976167925d0dd21ea4837890725db40c42ab832ca4bb0b3c30584e125ba3ee636b872d0ef60bb422e860088ef193c23b432b8ab60cac3bc447788ee23fc314920511ea0d4c47d84470c123ee447951bd8a5a46f27dcc52d25ba3ee40fd8509120246f6297860312053ee693591bd0da6156c7f290248ebf14f4301c58b0b4911de8b588f711f623fc3af890107da111c30184a90cb61eb423b88fd25d6241c7dc90870a7a240a23bd16b11ee23fc1f688fb088e18a43af89010c0612a43a2873325ba125c84b8477070e143c283853d12060ea447c827b21c9180e223860925ba4bb44839061231a4bac48188fd09c612ec24b88db06b623d4169925d0c054bb63dc87bb097a12e426088f911fa236c87290cd049e14f42a28903210a01f40798433074a48da842c1e5094613723afc3ed088e4b742bc838f09f21d543ae875f0e821cbc32e84a908c6125424b84dd11fa076c9758907097a23e484290e4a5d7163483552e9a45e40c2973c1e709b946f693582cd23794b963ad87468e33101c38c875ca5c70f941d152e1859a19a296fc64f22d54b762ef88faa5b7057496cc25106494b5e16e8fdf0612058c09652d584260a0a3a1c5ff0e861e128c0d1810f154b4e7de86308277009c010813b24714b4608981110bad4b3e04480ef016249d406792cd87e216748f747138e2619fa965c0e1014e19bc37d841d07554b2613482250b2e0ac2963c027038646ba962c0f1037e07a2961c45f258303fc09452bf8ace104a95ec40d0ae9430607590c108714aee171826f06914ae61e48377024e4a641c852b782c204b2156c2ad23dd4ad60ae824306451b0e289822307621c4c36152b38062039c32b451b8a3610ac1df52b18a3a11fc1e052a981c600c402180ff0cc21a0c95452af804e008c0c952ad82ce03c483f52ab8002029a954c19b024d4a9e17e812ea54b13342d552a38be6143a34ac7130d294a8622f837707211b462c986468cc7198c36882bea53f166c1518644a53b166c1ae8644a537159c20a52998de21a2294bcfe5252b1bcc1b6529382d60c92948c10f0cd94a3e1e78664a51b15cc141528b8be218b2944c11501160cec0c952878a060e7a942c1150bad4a0e07f81268a03140410a5281847e089a93fc481028949f6084812c8ce71afc339527b811602c293cd0ad0ced1a6e35f8692817f020405f41818206060409c868f0d3549de27f839ea4eb022407780d0a4e71bcc938cfbd206116ce2d9926fa06249b67eb832c9fc3448491c8489027e3f82935c2cd05d549a60d5814f24ae040c33c868f027141fe01f907ea4cf0f5c07590be96db00cc01b8b6ca4cb0d840668362a4c712e48c552618a9640c292fcfe90ee949763348782a4b71d6427c525981be03747415257810e02f292ac0eb01c234ca21ec033006e00d46d44437886e015421e525387ae31e2928c163061d493e07982a3218e1e1a926c6bf0cc5492e5c8846f18ed492603c807b064948d60399234a48f01cc922c071064d490e226844515fd49062ed85ff0f161e143b386590a2a152c30b523f82ba0c9291ec5df0bc2291a91dd1510c3148e6890848ca46f18cc81c8770a46b01c4192523380f20c927e7c3dd1f9d48c6319914d245f1cb43d4522d83da0802915c03f0072104a8cfc2dd068b0d248cf8344a44f09949139204a4530594099434784ca0d1a913c5c1069148968148618a447056c0a352218d061a3290fc08b031934e60d88d38a43b1b5c176521b8be20d3c31452198bda485e166921582460bb2909c23b20f141461ac826b20a217241a552118bb6186223cc44508f147a62bc91e8a41f0b3c197520d84d60d2a905c3ed080d48260918466a40f04dc900520586a218a2901c10f028548061668314a3ff15a41a5479384b21e4a8fec5950bf60eec29251fb859a1dea8fcc5870c6147de2f28618a3eb17c431451f38aa2185a8f8c261050d0ad613082b4a3df09842ba51ed888e12aa8f5c59b06b2191a8f4c38f09f9479e109830ea3cb176c30051e3a0ae15d289dc5f32275478630b91dfa05218d2392c6d10e49463e1f88595231d47762ac84a8a3b70224016419182f606428ecc5e70c2d11e609b849708f1475e24b8462828305640a051d5842614228e9d03921f9474611090fd211b423418951cf89c61dea8e6c2dd0689472e2f38618a39302e42c48296a38f) (ReplayFast.packedGroup 6 0x4f6698c831f05c208c40138bf717f2043418093d90bae509e769851f04554c76238805b00ae4b0c22f931ca633057470784871dfa0c7c17380271e0e08ec7608231046e3b4c113901f05fa36c498c94271e02098414391b91d024fcc0ae8e0f00ae03f40148bf717f219cc3468f030d064af496183a11df550be0df92cea8534a4c78053199e0e08ec7608213063d148e98c849e8a431484115448782ba383c02b8053046203f40138bf717f2509c7809429090e36c48dc831f1d020b9c170830f285e3c1c11b8ed30456148c2eb81171c8a06940ca9313a626078aa17c15d1c1e016c02b8029250e3bec22f92c30d121ca424f815d1c1e50b62378f04890f08c40138bf717f2058c80b832327b2121c7695429a8520c7aa15c2271da550a62df85b917ee2fe417785f31d8208cc11d8ed320e63c1aa13c231252550960cc93faa8470f941cf542187c20f02a0fc19919b2507607a941b881e02c2a0ad41519b150660b5941787ce1292a0ac3fd282703d4058541188da3c12a07c1951d010576777815d04620c92a06c0d11a95502e1fe83ff281302c466c41138226009c96882ef0a01501e1158ed2a80b06ac0d38e0f021e3912a01c45f28030e6c77d53ff86f60f741cd53fd81ce0ffc05353fb8106029a9fcc3cb07554fde0a781a5216204e2901c1bd24054fd604080db01794fce5fb8bf9034606ac9678d4aa7e3043c0a253ef80e64fb61928f26a7d7022407780b0a7d307249d953e788ea0eaa9f2d27506ae40429f1c24b20014f860d181a9035a383c9d98e44901f3f6c9df480d901e203403e53df8b3219129eec4d31e114f6e1e88438a7b308cc77782fd1d814f5e08493a0a51f011c94753d58026006c03e53d38022006403e42ffa02e04b2177c2ff05de175a9e8c3cb083610e29e7c40f07354586023837722c14f361288548a79704bc17883010bad4f260d6934c811f1654293408d811a023c2ba53c7884206bc05e53c581d6038469a528787ca4a1a9e1c41d01794f060d8829101754efe0d89256a71b00cc9c653bd806605541eb938ca777070c96753b986ee144c1d653b7839a454a9dac08107fe02a29d9c15f24054ec647188e9097a23c29d7c03901ea01f29d6c74920614eae1a9928a854f10a42158574853b0a741538574a7530f1c03a86ff25420ff4058467388e204e2055c0ab0ce648b29d3c3e10a4244729d2c02b0429484e01a815100860f6c90953a3a63a049a9d0c16502594e7e11981ed04094e7612882490a114e6e038807509494e66387907900060eaa049c093053a034a80cc1e32032049a9cbc03707a641e29cac5f10bde08529c9c283051203dc0585391812240da934c0dd24d1433e06e8b58a1472d8c0aa8bca97bb428c63183d118f12f565ea90cf17b94e3e0ab815316e54e3683c8687024d4e2e0778089019d4e0e2b685d309d213bc2de828705064ca49c1538981c64e1e04180a4a70b03b406f8b58a7070c2c10a532582b2041c096523389d613a412892330a9149461bb9324a49b0c7c928832497ab08ec11b8bd48413493410450a387b20f5462d4b9f83da428a5b4cb69032a2e7a9c0d22f0c654dae2de936b26ff193c314537d81c603ac59f537b82c60c929bcc40f07414dde019803716d54d9e00c806101614cfe2e285d10912158c2b5842d16c62f245e38bcb267e4d9c5e8537585fa4cc29b9c16326e309341924b4d808a01045a650118112034a601d01104552fbe187831e97bf2f7c601823517dd2f7e11e823717bd4dbe3488138a6db2f240ca8ba8a6af038c04193568dd71cfc3758332a6d301e49b4536b86a60c7c9aa536980f60c9a9b3c41b08da2b229b2c15b038a07a29b1c16102654d86197819d0d4a1bb29afcaad0a5e2aaa9aec15108de42ee09c90bb093d4c962369324a6ab4d54613535b821204c29acc19726b14c860ac9320a6b3038c04181a526af02940c2c18503c54d563128c1aa6a713a427582510a9201e4193533189d213bc99853519fca1b4a9a7c02101614d360a78138a6970f9c2a4534989d613bc11553478666157c257534589d213bc1258214a687092c14251278af20e3c893534198ca117c643533f978a117c5e5533d859216aa99dc4e909da0e7a86dd0fd0442436a3dfc7bd0f7e01f299cc2c704a2169a994c03b26514cde0b18132a66b1e9c7ea832ea6672d0c0cd8b76a663092410a532f8bd613d4175532d85820d82640cc6d190211c45cb532b8582169a168c11d05a20bb218ec25106394ca6084808b206d4c9e324906ea3ab17cc8ea507387c241ca98ac043262a348a333c667093d4c961eb841b0756461421c527f82be49fa991c02902894c86083812ea63f057c2409316a63b1a24394849ea0e70914839531b86f60e7a98cc7050e794c5e1ef84a4890f148c1154485890a121c2eb5315808a352498a923f1ab54c561218d5aa6271abc3418124a623090c1155305820e05640a252fb842a0c44125852686870b8c1378342a5e314ac8b485249fe3143c125850691ef059409548f3809601240ec48db91b6241c47d8477120a4bc447b88f2920318d48ce87a891b723dc47e864d20c20d6c46d813725f612ec47f48f792023fc447b4901a60a23e42c78477120a0fc4988857720562402988d30511f24c34483918f120611dc48292dd0c293fc69868907260a))) (q (q (ReplayFast.packedGroup 6 0x4f541f18efb06ee502c1c9804702ba02d478383cf214236c401980eb20f21a1c32b86e701fa00840138bf717f213c427a8ec1042a0b9c092819b19b23c0c967931d1a96107480f93b91da54b2e023815d016a3c1c1e790a11b6200cc9ee8e8101d6195c345928f0d6201d49658e0f27de0774a00d4330ee54fbe74081e327b306b47825397832a06940f152cba7ba3a048508db1021e45847229245a88a078a858ccd90ee6352c0d192cea14336c40a9815528123a0227fc41b1e0902d66d8801b09fe02d40a981551d024f6478040b589fe510c05a8db10066057400d801321423c041f393d91d0250dc03e84a501b203bc2348d4b1dfe501485887731c1e043c2408e451dfa021c1e591c52785428627f9443016a36c40ae80fd002600a485081270d0e1c1492292cb07fa50f477d83d3272e4a8477e9001273f4aa4a1d52cb9b6202d4a2184ff005242849a7924582ba03f496550a188be3bec78183e5279d13fe6d880b52886336427f939f248a3c040aa940101fa05749f790a127aa038c9548e80a803057407e83c728824e329f7c0fd28860574965c0d921414916a21815d01fa006c009802907ce49dc77d92cb1c1e0534a1b807d01b249149c652cb87ce510c0ae80fd0036004c0af807d01b24b2c9c683c9263e3bf2965c10f1c8a020c00983e70036057c03e805902a63a04777944b01e2506477f8d4b08d2120477e837725954e7e6d88bf717f24e7c0a681551c1e3c04777944d25a14e7e66c9441273d4ef6954807ca73f36c405a8cd909fe4e7c1fe944301fa05749c683c700524914a00539fa88603f40ae938d078e049c343867100522fdc5fc80a70106391408b81150bae4e7c78092b11dfa0f2c77f539f81fa0574850d3bd1dfd147628e83be89ff510c6d8803302ba00a427f8f0102aa117c77d83e507360ff477f80e707ae4282809c721088113fe05a8db11e060f9c0148bf717f213fc707810f02be391425284cf263e120c7408efd25a23c1477f815324ee106c0d483cb1df60ffc86044ff829a03f427f812505ce3bbc0b5831c89ff0f9c07e86810d1650dc2678e81094a11a4089d3c91e0902d605a8ec11b62044c090812327de513c66c81991c8a3c0c0878117022a383ca079013008600cc0ae802700522fdc5fc845f1df60e7c77f84f109fe039c1eb85d70cc21ae49cf9426a89f008400d80f501624f64780845f1df650f62078f02a7b30f9c9ec53ef824200cc0ae80fd00523a040ca819b1c8a3364781810f286a383c021901327e64ea478093cf1df63bfc1e890790d224d342349419099a3c9a9d4c45f2806103c77d41139b62044c8b08e0f27523a0478193ef1e0250d4a1e83d71dfd50f60a680430066057407e90790d0e04a4173831f1ddd50a6234934ca7df50dc9ea84cd27dd4ea66d8811322c2383c78192a927aa4ea4a07c4cf1e014ea677f80d9029a010c019815d01fa0f5c83c868702524ae617393071ddd4aa60b38eeea2c3006c0878e45032a06647408cd902b64eba089c075078e0f841f383e51dfa3bfc7808efb02aa404c707810f0226503c722501387ce3c040aa83e51df60f8477e83771dfe0f1c03a80fd004211c49d486e70d164fe43398419083a50f2089c03302ba00845fb8bf9021e39140cc8cd9277602c46a583fd22c102d66d8803302ba008400d8bf717f202d4707810f1c8a4aa48098e8102b6044ca1492b90332336478193af01ea4eec058941f07c2352c1fe8eff1df63bf48b0c0e122c150a601492871df6117ca04d3dd1e014ae66d880b51c1e044ca2190131d02056c954815d01fa00840099429271a3bec06c90011dfa3bfc95c80e707fa5022089cbf717f205547808eef022651362419418a887009ca2650138052510c8098efea89b011c0228efd0a423b4a809c0b51c1e043c7228db101d65124780815f07ce404aa24c0eb032a054c07e845f288f4064a22c1a91e09404e6d88153016a383c5fb8bf9255204446d8803302ba009c98f84a51dfa11a4241804725a2044c78286570a02404c20d86e70a220ec2954d429248a3bea05ad4291df602d4922c3d11dfd02d605a8efd07c200a492292b1255201c477780210036004c0138bf717f2506489082ef06454aa600994372001491605a8efd28523bec6d88f0108be511ca248eef09e20534021803302ba511402e86f1072e0ff492292a8a89701c49d78cd907fe3bfa954c14d02ba008400990010162059c66c92a91d0151261099447816a3bf4a148efb1b620534021803302ba009c10a82e725861a1c83c8eef288b004c06c900102ce50ee740943581d63bfa05acdb1005250d4a1d8f01016a510e9438efaa883039c77f40b588e20534021803302ba03f4010802706ee117ca1f92c305ce085427883950dfe1bf4373868b016a1982a1fc4710086057407e80210d021a1c373868b20f202d61d5867301b2106405a943d83465032a1dd43728730c94777543782d63bbaa1ac3c928523beaa19c4751e0950c634a83aea85300a494353a9829a010c0ae802107ca3bfc77d92b3275233620aec15d1ddd4f660b493aea63b09dc95e80b0a6330b9c18f44878a0615220aec15d1c1e08c401484871dfa0c7c17382e126324f646d89429061e4a1c98e5429a7b236c498c831f05ce121c77e815d1c1e08c401485f328464c7677d931d2851) (ReplayFast.packedGroup 6 0x12093c033008600140ae9013024e41e4858c3d90d7b3c1c101c2511ddd049e0708d4b01ce336402a90130d7a1c3c002807300423c0ca0d8efb024e42847694127800a01cc010841917ee2fe40938ec104964c74783842b27723bf2093c00502ba07b41018eef09ea049a850c005202b090c77750138d221ed63b987578346044c74080050d6301dc03981e8824f094478341138086057407e8029029e049c7228117022a04246d880331dfe03ac05a90790d22044a093ceff0086053c07e81a5269a1a4409380eb27ed061601b83d120f1049e002807302ba00840148195032e36c466c810b021a4f8477d80371dfe03ac05a9078800b001477f4007830a029a002c0071d0200140838e0f02123914086810b02ba008401480b5017e336435880371df6049c07793e0824f1ac400181271e0e00a4002810b021a02d40038e8101d6041c70781091c8a06940138d4b0eae3bf41cb841d0cf21bec85883ac8eaf1ac401b8efb00520f741cd86b1006e3bec0ae8005021239140838e0f000e3a04014810b021a02d405f943d19b11ac601480050216043405a80071d0203ac0838e0f029e042472281a50086057407e86570cea1a2c09c84690d623bf43ab8d4b24ae10641de807928711d5e00281071c1e001c740814f008600a4085810d016a03ac0ae86570d623bf40848e45017e336400d801301de1d5c78081650f330f7c03e475781fa057400281091c8a041c70780071d0200a4085810d016a053c02180eb0cae069434587b48d6300140838e0f01fa001c740814f021239140d2868b286604e21cbc0872785049e01480050216043405a80071d0203ac0838e0f029e042472281a50086057407e83970cae1a2c09381391dfa11a43398f0109ff0594a0b4397805200dc01a8efb250e3b02093c3e101fa057400281091c8a041c70780071d0200a4085810d016a02fc66c80eb029e069400d86750d1604e423483bd1dde106480a93bf01de352a05ac3c707b20f2c78380b51df902fe0cb803101d6053c0218661215a4e2205acbf717f20f441eb8efb1e0249dc95885d6800f3c0c2688f08800b3bfc05f84ff02b61ac47808db1000a117c77d8007008e010477e8d4b07ba03c49ea40079b6203f401080bf021e391427f86b11e02001422f8efb1e06507c85080b51e0e0f6c0ae9013006641e4343812505ce1d5c777400589fe404c05f810f1c8a02d478386b11e020f6c8508db10066057407e8021004e2fdc5fc800522c2066403a8cd91e06504c9dd941b07fa352c77d804120f2198434386fd072e04a2002c0bf09fe056c80980b51e0e1ac478083db214236c40ae80fd0042006c009938d024e011c0208005000e1a1c77e8d4b0ce21c14078807d07ba3bec9fe9415072113fe80980bf021e39143588f01214236c47408eff09fe512477d44ff821e39140ca80fd288e00cc0ae924507ba3bf427f8798a48b3c0c0878e45032a00a4a0193a907fa336404180a7215a1abc9225013a02602fa954d4111df9404e5fb8bf91dfe03ac07380e11d0233649dd8d4a8e53117c77d8f0307ba4ea4a208cd8817f02d478386b11e0242846d880fd1c1e02fc8098efb08be50b409386890e520f6c24f5013817e383c05a8f070d623c048508db101fa50b49548e812026049c340868b27b21dca809c3db273e404c98c539f808600cc0ae80fd1dfe03ac83c8687024a0b9c9b48eeea0273c0c1ed803302ba00a4a0193a907fa336477f80e3251e404a98ccf0307b6010c019815d01fa00a477e83dd2752336407190791dde1a1c98c8124a5730ff421c52a9a3723bba858c5110a26501a05fce0f008602d478386b11e020f6c8508db10066057401390b11dfa11c49cf8e8125723bec95480d901ea03c4947865719b2352c77f86790dce107405f83b1051a144ca1552b98d623c0405a8f0707b642846d8803306ee50fc95c92c2a5533bfc05a8f070d623c048508db125524f729f7ccd927c3506c78153dd80860f6c0ae80211e06506c66c92b30d161dcc9dec1a303d14e7e7838f0107b600840cd93bd19b23c0c1f48075283542c670780b51e0e1ac478083db214236c40ae939f07ba3bfc77d845f285a42c21cbc39705ce13c427a82151d8142c6021803317ee2fe424f86670e6e039c070868b21614ef6019815d0052066c66c8f03286a4ea4333539f9c1e4e7c9ee8f050036004c0d681b71d02352c07893bca73f010c05a8f070d623c041ed90a11b6200cc0ae801b00261a4483c80d9273e01f29eece0f0d623c0485080fd0f6b50b409c46b1a14202d47838db10066057407e93dd1d021ac477e83df1dfe03ac1ec87b522c2066c7078cd900864fcc32b868b027211a4777816b09491ed605a8f071dfe0f649ee8e8101d61ac477e83df214236c4019815d00524f841de841927de383c087815f1c8a4f543da8d4b008250148e2d1c524ad4fbe019815d1e0a03ac9f753e181d6120470793ef1e091ed674080eb1b6200cc0ae80c51e0a4fbc707848127c21ed496553ef808606b4965d079203f1acc0f146b19dfe407c0ae80b51e0e42846d8803327ba3a04075928f0d62068c9658e0f021e39140ca81e2a597068c02380b51e0e0f3c6d88033214205749ee8e8101d6195c3459400a03f50dc6d88033008e02d478383cf02ba42849ee8e8101d6198437e80212596)) (q (ReplayFast.packedGroup 6 0x4f3e20b8415007e410a9e5c609088e1de29e3c3250619090e03b8243025a0c329e1c2c120591e5e2638796a0cf1674833478184d60d5c1a5456187da158439f908f0e8e1e028b2ccc7089a12e4370d1650f4d18b6259862c852b0964169822106260a5436486e0a327098c8c953c184d63aca9dfc0c50865050e0838142a7734be40a381590615155e7de8fe52062155c81253b58aee178c27d53a98f5e19743d486df06da053c18a53a38bb61bd4379939f8cb23ef4930d2610c2d4e262c882c127114e6601e806d007601ac1928306a72f4934184538d841607e29c4d31d03f613ec9acc52d0b514d5e300836d092a4d460ed84d68cbf13040b9865ea63b0994141402380464aea375c2590b06182c375531b84b243e48459024a633088484693158a5e43f2977c6170f2a3f94812855720414b0e2c8826105820ac41888282a563130431a52ad87c20ef2011c023004e0632844c265211146de16791b68a470f4c291501982a64062055c23301554aa60b193caa4cf055c9334381809e0e025fbc3d717ed46962f291a4a54f040c9fb52a1810e4f02945c14f272d15760cb9356827701ac09d4141820e0502195c55d065516ce2a985b2a12f111c84b51558bd245521cbc0e1072d4a1e07093c68ce70544339528581c24ed2941c14f26b14a0612892aca4ef0f34950525982a24b0a92ac3e309490de627283789d03057c74044878496121a922c34f25151406125850081370fd404d522d81de4f92290c2450a41489e1f193cea3eb17e48f551f1846648b28d6c197271146860b192a68a370f8428d50838b02420a8bac351244d45860709258a2a303b492a4773829a1dca47ac8db11e944960b0927ca163010498a50a187ba4c6a808c0ef2021413e1f1933a8da317dc368501d8be646b280dc3dd22e940560f9901ca00f0f7480d4fa98b3a033415b4f9fa5de40923abc1ab035a3562170c2e10ead3c1e0cd8db49e0b47bc20582849e0305549d14eff858247c277ed08f0f42186277dc1dd06d93be61a991f49ddf4ffc2924ed3897a12b2760c17b25de1d4238dc6ef0665109e2a5855124dd0a6e05c8589099218c43d586c90e360a6c2af84268c6f093431b4e8189060512722c7790dba0c4a180c16302660c0417f4e0f87ae03b432b448787ca121a6d8c04302a21992049c0f301a6024c8924d75848a147c2a44cd9884206dc0604bf98b1e16a25fbc42108712fbe06d808108424f1c578c321087102662b48282812f026404b8574937f413c115475785be00b239ac1f325011ca62c790068e270b3c3ba935105d91b0e2bd83ed0805148e29183908d7b18448d046a9a1f245448a6450d87e2376414ec29d098b03cc3c34429885226fc4d584b7138910a62148adb097e2c4a214c4c509762b8a1e4c16103d1080e263820284cf03c489742038c6a06e435487ac83db093c83f8410813702b4133809a82bb35d47d4841d1f3d049e2c585a881a30ea42978734816b0f441bb841b27cd023e0a6928280a30e6c9ff837d08590016002807b00ee0144234875700a24aa400286c30406001480a800500f600a40288469016a383c083811104a6049c0474051800a1af42868efb07923c040688efd0852014405a8e0f020e36c4019810f1c8a001403d815d00521c4c394940307fa3c0c2078cd9284a19bc332804503d91c4e2868efb0e260f2478080d11dfa10a402880b51c1e041c6d880fd27451c4e05a8e0f020e36c40878e45000a01cc010819927dd143628680050d870924777450d9d8213d405a8e0f0a1a04fc1e48f01020e36c422f83871e121b0c296850b13611b0e05a8e0f1e0a043c72281a91d021344781450d87923c0405a8e0f020e36c422f83870a5a034477e800500f600a4850808f0b723bbc1248ec10a1a13d457843c981a20f2477e4429816a383c1018f0707b64c7c7804203840600121e4c0b5263e383a068c0b51c1e001403b807b00522fdc5fc80d1079a0f241e78f011df63c1c93b84a509064b42068c00501a207b680a8ed281a33bbc2148d4b0042001403980470e26033c14680d10832057412482511d823c1c0f686c28e27014405a8e0f020e36c4019810f1c8a05740d181c31d020654a1d92ca885310a42128f048853001421483b10a261af2214c0b51c1e011c02881071b6200cc0ae86e70cae038477f4051816a383c0838db1021e3914002807700e601ec0ae802100b201440aa8f011dde090c98f824904a23b4c77e8ec11e0e144c0f684a508d204fc78284291a9606d40438425017a1c4c1d8442981a2033c20c828d0d8502d605a800500f611a403b84290eaf1294780408f877a023c1e0442b822e4a12214d42d0169049e2dc8bee821b0204086411381b63362086c0db014d02d60898e811dfe02d40a89408816b010c002807302ba03f40108029024e36c4084810b021a391405a8ef9085210ac09c86910d16061495993ef1df510ae00280730042068c0d8940c88533be401481271b62042c08680b502123914021815d01fa2fdc5fc84190eae04e4348868b0cf641e49cc92b3277e00d477e8cd91a963b04215842904ef09dc2ba4ef997f203846a580e719b22fdc0898e811df24b3a3dac37727f1049e0898e81024e1ed407380e119b2352c93a8ef9838e3be2809c41b27f11ed602187b50d2200cc0ae90792162) (ReplayFast.packedGroup 6 0x1e543a0844702de12bc2a7945523da1e6c38494890f42197439686df0f3a1d6c3089195069a132c2c8835705823c149c489631df6272a265c367034607346ec894313fa17fc1b6836b0c0251e41ed81e103be0aec3a684caa8c31e543a09433088e1e6c384879d0e2e5184905507b81d251e42ff8601254e0f6c11e849d0632078c022907aa6af049c30984b50bca18643d0865d0f361cb49ab53598bfe4d641b554b7857216a2372c60505a61b92a5ac171238152ce0be817112b952c674f8f6789a23d9aa53d4a712b95296a5288f0a95f13d41c94ccf8332333a8e7d1cf123552b690b8a42a957048c42254a98a5a0e1c28354a7a42e2942a52d2171305528e1b39194a9430f6421c51cf926a250c1669009239e259aa4fc2dd0f0152760b79454a93712dc87746cf836235da0bac7a10cba1e547f2879b0e5a1b7c2f282d30302525c2ff91c1062a0c4ca3c860106da0dac0ba8151027208dc0f082bf0d9e1a422c4c5890e7d52667f28741088e05eca3e54978f2a3fbc3d0865d0bca3bec0c04fef9fca1d047f75495809a013c295425f8ae60a120c0c7a10cba1e547f2879b0e5a1b7c16991c1204a51e41b68601062a097c24e81a50301524e3cd8618a92312fc877530ba6163beaa47c2cd1f71522e0668432833b07740b9819c8e9f123410b813506311d363a7874d291641e2a46c4950c01522e6d880450631001e04180e3032e001a989c10102a64c4aa44c033006e119aa40d1d5124d483e4ee89e123fa279a46bc17b2381234e0cb840484db05f4a1986ef241d06ee13682690059049e327864d11a6235c0dd9481024e0cac4b4548784b21d42093c64d0376520415c85df05a6049c51385910b5214b42ff87851faa40942ad93cb164d0cae2ef82d306d61bdc37a86df0e5a3f5418a860128f240948e0849d04ba097c0b88175065604e422494858caa1a42093c2d30572096481286e90dbe1cb418985ff044214b40938b2ca8b7516c1b5548384b251ce0bd94730dde1d429acc2b926b152063278a9e9f93177c7e4540b8246502ca3c547fa08a3f54a3ec4af28f7157c3a854798bbe45fa8ebc44523ad51c6a3886d2a8ef0b3c90a54758116064aa39c17b286551c63a08fe5268d51be0e081e8a8db1674216546b8856064a38dc71b286551a68e0833328cf1ba425785590ef551960bd89c4a8c7111c54954618332119aa2fc52d23a94e3616f938c8a4f164c2fb8526a8bb125c23243338c161d143a5877b211e156c199545b859e182c37b86f51f723f54a2cc55b20493ee62ef8fb8a8af0f8c1cd5455888e0fbc257538d84c64e32a08c57305113c16130941104c213a480e82131e095046274901d2822512aa29c1dd252e4702a28c22503f10a2e01e80390515513e0b8817d12b551362c98526a3cf4a8c8f38508a89740748ea91e787ca0e6a816c3f108291a862f991e68377193c32681bb0d42512c1608a57164e164446c88d50c2240b457683ef289a1e0418f85d305ca47bc4b481312126048c25a8dbca89b111c2ef816f12d2048c25787450dae1b6aa25c6a1037651161ab9194a8870894a0a53f78a5a17fa350c1bb0582193432789d112d21a8452b82cd27ed1b6e16682ec8d4319343278b270c9a193c0dd896913a205cc13589d103ba0d34143809d06da067c35086f48377193432781bb14ae289c4b481230bbe0b3417686d30db21b6c3c790d30bfe180410b82210a5a125c5968b1b282b17ec8645383a48e400a0ddc1bb2875338e60b92bd19c51aae2108d56837719343278a27288a06ec2d082dd11b223543088265069a465489d8b2b0d564e0c0e08189030e40dc806904304160c1c144927d257a059426b53838c9a0d9a355c34d04ca05bc5639415282d06ee1a6864d0c9e0b7446c861104ca44ec98e828704224e0ca258729015e2bb4593816f12d2111c1f784af0e961aac0dd89d1030e510a0ddc1dd017212fc0dd544b965605bc56394158af250545935445a88a4652a24cdc519da066c74e54478ad216a2a22c64d0c9e50ec1a68265144e236446a861106ce48d40c381c1031240dc5938447288616849b8900d02d6135c25a9043257a082c1445443a87605bc1a6826511b22354308931d25aa0a1c1058b2b24f61ca48218aed201a0fbc2c584af165a1d1c3b39314a88334dc6fc81b71d3d0df61be83faa7ef17b409193f69d2712d47974d5f9abe387c0d78d189abf06b40d58d5e8eaf1d5c7498df7036e34d23abc7571c3206bc68b543f9c663a4c0d98df6a87b058c93e543b84ca0b741a68348a32b0d348ca543987de12c2a1bd00300e646e2205c40b0ae948361ac920ca86b138c1108e44a82b07ec1098b2b0bd20e3ca0a9433888e50aa9f9d3f305d9338e7268ce3032e3a32a16ce4f1d22065c673542b87da12baa13c08d0161507e36d8782a82f4e4c0458288a82b4b9427e506787e2419aa08c37d0ae9503e2b38410a81b0df41d0540b8f0a1b54176420f841e00b2a04c3572781501e1eb843aa80b01d4a01c07903d1500629681fb0a114fde0ee82ed06da4fce36a86f4a7df393c74881951b794f966de8e4f0332339a7a6c07b0949188e31185fe9e7f03e40f44e159e9a385423a8f3e9e6f3d2c6de845f1e6d4f8622384aea7bb012c02481d68a7f01c406944598a7e091c2844383870611629ecc66d0925)))) (q (q (q (ReplayFast.packedGroup 6 0x1b7c31783290b22155c18a83130de6085c1b5836d057208d40a780e9057e198c13086cd05660ac43609265159e16147cf825d04460e9c2998770aa37176ca88551985f250b2a8bc0cd0565545615c836a93ab0b0422948b586a616dc45a85e105a649bc4ea85910c9e544e16085aa88a7193c8724003893e199c39b800308a543fe24a92f2916b0d4c18f90fe907b05eca1545b785a6177ca8985570b6e16cc8ad87550de61e0c36f836d06d618042ff8315029e03a424d845b0a5a109e16985b30dbe0c540218313046a109c93795110cc600d441e84fd23aa22d2a89c353063e177c87fc64f0c5e0ca42ab8f330f060d842ff8591058243faa84c5872a11544616994d2aa1f0984159550d8ace169aa85d3eb056554262c289fa8a53162c29455078a8217ec2c583b70a49541624a84dca5ab095415c92d485ab139c16a866899c7177c6715137998e12ec89b8730a8cf05cca1941598be6056279ac4971e691536223854ca68f40a487c50778c220d242e98728998f125c25d907686670b4c304817d0666519c9a34149822205222a6ccc70a9a154c810544d8a5a085ca264e8b8bbe3a2a96bc2dd061e042496b51c789c2471c87c521da43a1e6a04cc24901324ce297ac2210dd21b7c18942db8bde0b6a87ed2f521f9540e9f58284aa033f5432c91f30659498613092d4a28330949704fe98bbe45027f1c5fb07764bcc9488492866b130419a4559848a08b219ac2d30c16111c0be83330962157c2ac8fe90669331e30287790ef61e9c3cd926086670b4c0be83328ed71dac7f18cc6a9ff025c0c94ce3888a338aa7ec08b282549be2c3825924dd42962ef8445092e19a485254fb8b0e1304a7454f9898a10ba2c4c3ef0b113f667ec87a8a9ef40440ea52ed9f7a3f9497654f58afe1462a79d0450cb246ae8d593e0a9e31e7c8e554ef89c61baa107c4c923c105668aa820e828705640a154ed877617ec2ca92f0a27344e431a54eba562130489c548fa91e1e6a16dc58b05b512462c68490a9d341047e154e78a7a47f2777c4b922d90b6e29e8eef0a0d0b6616d82d929cb194435b8200a9c705f4260919b09554b8e97185a4a8c30e3ca3054e1849a46e27dac3a31bba3ed422f8f94a9bf3f8ca6c54dd9e66189479754db874a088428c54d9897a43baa6bc72d0cba4d62a6ace71032a37728eed04523b952b622386070bbe4f2c7228785042e52b42ff45b78c0e16daa69c42725dd52f622294bca973177c22394b8a8a705c4a2954bda97a51663058fd528b1534625c9190a99f12e48cd876aa99b3f8c854515b8c0e0b3c2ad8fb90b671ba42d945b78ab616dc3bd908f0b671ea4976455b8ab616ca3bbc52f229a456c3bb54cb89824ac40b98fe323d953262c394c7a44a40c2834c59120d153167b28f5d08be371aa61c4c1232114362c891ee88ab143487241bb891a122c2e685d108ae115402781baa983125c6dd54bf8c1e166c83454bd8f0a51e2a5dc1231ea64cdc6ee54b982f64e22a56c52d219152a612785a4a94f3dac6b081b71c415296132834a88cb111424b8464a90b0cf42ba5459a8b21de2a3bc53d0b5112462fc8490837706ec2ba547187e2104a97bd2f70c3111962ef812308ca51ae397878d0c0151a60bd84470bbe0b3ca389476a8bb19741b653898c160b4ca3451a7a34e47029abc09728d54c4e95e8286a34f469c300522b8c024b843c1514586b2451290bc3e30745479ea428138a39f17e43235155807e00f4287420f841e479a323c59b06ba191a83dc44722a93a2e222945c9aa3065498942ad83e60a12093c1270bca0ab46a8861902ea0ab409385e50c321e547f290e89aa3049c2f282ad088e1b92671c4971f9252a423144cb8bca1814270877a855b193409382ad09961794a5386d98c321b643d049ab9df627123a6c59106cd132e2f286190f3a1e6c3d087670e5a19742ff93590a5a16442c591d514362c9498a8b20855b193409385e5055a24b430c879b0dae132c90b8a308997193415681270bca18643d0865d0f361cb43ce876726b216442c5859f13d62a748ea931515310ab69ab84cb055914fe1f8858f085a3764850938908250ab629f826b0b22049c2f2864d0c321e543a0879b0dae184416090d922321d34a2a949102de52941ab878121360ac42e9909305591d36135864d063e049c2f286190f361b5c308844707fa18148e794ad259a4f0c60d94a509a207745dd453f8c9a0c7c09385e5088e18643cd870929121e8432e87950e821cb436f86d70c2209944d58d51083251548779491294a0db41b58e8b03b641ec2b3856b07ea06540cb874d19c64af42108ca1192a14fc0994e8b883252241b6836b03b641ec0ca8467070e104c80881d1264a342c2108db89aa30994326831f024e179430c87a10cba1e6c36b8611088e0ff430291cf1aa252b42c783f10e5240242168dd9205648ac27684ef0b8a303460d804f0196428426684131fc209fca1085a89aa3179477d94a49357193418f81270bca18643ca87410f361844223860502de12bca2a89ab07d615640c38189245635442c78729085a013c81b4d51a91e290a4d5c64d06ce3cac7978c1109a21ca47988e8b2286354421081af13554e2605680af019d132e9ab84cb287545f62c893588e9b0db41b581db0572135c8be85a88997049c32685e50c32) (ReplayFast.packedGroup 6 0x51ac231545394fa0e1c02884630b3a1cac4f391599f7a417289ad45314c629f40f3908510ae216424a84a100fa177c89a8a9b0af6185c3cd872d058e45642d65135899e12845318a7d22ba2a541d19134a8a7298c066945314e22a3c9868a9d097a53a453e545389aa079c842885710b2507c1da807d096a163ca548452a83f122c0e18432a53f192c8b540cd819a279c2c381f7a61a2a72066c1f7255e03325cfd3a3273e4d62066cb9f0456473c54e858514e203342be84310ae60b044464b9fa39e2a742c28a710afa2e7a0fbd1cf153a1614538857d03ee2e7e16180cd08622fe42b98245111907de8e78a9d0b0a29c4066885910ae07dc0e88433076a2e7c0f3807c973f03340f281d083ef473c54e858514e20334219813f027a04d48e78a9d0b0a29c4066885910ae15f41da807d08620b142b785730ad6415c5fc888d0a5a085c0fb84850bb217fca0f83188a8b0b1403e420d9fda171c2e485b920c2183c2a2853d09d2163c872827101e64a7c3c3820d0a1e01447e7912c84e310cc21883f72841083687285450a8e13a407981cf039a444403e816504e2083408c91e2898b08cc5cf40d581e613142c780d4a8170ff49ff540187c600fc02480f30c6d499e78b8db308be3c3a8c0d14d0a5e46028a0c5e10dae1cb4935940123cd234e1ed857b0c2e1e8432e87950e821e7438b836d06d6077c0f0823d0cce113494084af24ce234a2aec5910ab904ae0b0812a985306cc70b46a5948e0c8e8d3945306461a941a88a308d4b0c8ca29831f234e0d4416685df125a4854369812718523094a3186688647177c09386a522820b34191940b12d10c8e2348605064545062ef8a57247651e2352c1270bbe0c7c8a08a571086211c526891b0c323d4c3cd87950f3e1e8439687410d4a19742ff86010936127452884b528aa36fc0ce8133210a260aa2ac3fd08be3cec2078ce91e92066c0cc80e706e6515411e843aa283516c16681270bbe0c7c304844728b225a490a91410da5516630485df28b1516e093831f0bbe2c9c88b94598c323094a475453863e049c79353a985ba184413594090692025c0c6538980e204ba989c6550d3a05fa849c7810ba6424c83451a984d646a2950c44d096e42a28d6c59104c20b0495050b7a16e46b297ac59104c20b04a858286a543540c15951a782ea000c4a692a116160c6c5238223a47a2bfc111817b089a4e22111d45305a605d446b817b0dd2469c36b86df0e5a0b4418a822323cd4a8600181751126223c16985db227e474436e86f50f0a0c54189836d06d617fc0a7823503c20f6c333846b0dc94a6e0bd8afea50312dc86251f387da1cfa8f4c44d0dc947462ed86010f0a44fe7ea865923e6409287ad26706d902661638098a0d318448344bf781c22fda66cc0e119b1422606f92a08277018c09d4fe78bd247a27a6c5e9227d3c161a89088990b012494048b1a00201f4457c049086518ee308863a91330b4c97a90e8912b16441608f04889716e49934333888e0cca224c1230e25105e20a841725360fcca1185a483db16940f685aa8647125c22285df28f21e143bc8c25190a05ac7a68322865717c48b5425d8a7a142a10fc0cd1fcd06062c8860d26d64eac160826106a64c4a0bad45905a64ea40ba8003024e1634975918d129e097444c8895161e0cac0bcd0f523a105d6a2d945905a64ea42ef8003164e22c445786e50c3254048b8844b0892525c0c081750dba1e140bc821ea8b7516c15c94590006049c19493cb05ce0c7c799907106c1516ea2c8003024e516c9e5432d84b20cb2a2cc4472972177c16993a928b21b7437a831506da0dac07492a7271145c68b88618a7973be452853a98bbe52f212eca0b129e4a74a2989b88007000c12e85538c9e18a42f88335863e3c9a111c3db2175000ea8d82d30006424431990310aa61614111905d0bbe4ea42be854b04ba0cd49e58a19097252b42fd8a10a797177c13082c1050616a4a3b81fb0a5a17fc3c587850eb64f2c27d8b1e866b0b4c3058b231446111c19a8261058239144e6821711194ea6570909d15d217eca5652d5960e2bf45038acf0972130457a89b5181f0eeca4548b583f622d22aec2c10b51156e327862a8007000c18d855c884f0c7c3278f268637193c77c4003aa36303c00185dd0bbe2c0a001c7a90e5a1b7c1698313042e303c96a87af0cba0db41b580e9046a0c543d38fd52382040c9d4855b11ae1574173831b0f561d6c30585ff0c021dec29683db08d6000c22d8426a5ab25844a585dd229a51e42ff896512a614b4a0a4c0f8aba09743d7865d0f4e3f5481292d506d5098e13182268abb1ebc32e87a71faa1ea436f825d0c5e0b4c194831f062a0c4c10b9025181e470478f8c0d06d64ea41b6825506c20ae40d285910aba0acc66f93eb257a3c92a90caf5026e26d2995c5912655547e18f8f54a8ef162ca3b539f8f0a4e7c3c151e38b1e478a85dc15121750c6e0228043063554765839315140d479e2f085fe843f0c4c18a8601043e05448f355178e5a16caa66c36103a93f5e3be84bd299922d629685dd0af213ea446c59d2a2d0cc61988fd72561222e2638b108ecb09842c882c105611b061d287708b6f423c3d786ed0cb6113425c86310aaa12c22abc5910565097645a85b704470b4c937951b140e222c44685b30eca)) (q (ReplayFast.packedGroup 6 0xc642da952123fa2b3c8548afc942b0aec2ec857723c10a6e1d2829a941b3c0c6ae82911db9280e0c7927b13f3099414349a78c6608324c8d43b201a05bc1f593e092eb4114a4849618c9a41ba233c447071e119a4afc5bf0b724f642444641a1423e622cdd49d2875155630284e10b121e7487c453b888e15dc98042bb92c217cc2ec85b9057614ec5018555160a166c53d82d3227e226436e878516020c4ca2685fe8b370aec2f98555160a25842ec919506b626c498589488aab0aec2f9853b143a280a29dc5f305762be42f982bb0a7626c42aa8b05098218d43d7865d1df625222aac5c10be60aec29d89b10b3616e42aa87951fca47ac8e08a7a8aab17cc15d853b136225842ec85bd0b76447c5558555259a2b322cdc16f02fa483453d4555897e0fbc4a48173095a25d43a5453b857617cc2dc853b0c8e2c1229dc003288a29ea15dca630f2a3ef43cd872d0a760aec4b0859b0be615548c890630972190445d905d1419155653187951f7a14ec15d85f30aa9190682e89f88aab417450a453b94c617cc4b0859b057614ec3cd872d0f2a1d047de86410aaa22ec2ec917f161922ee2ec85bf261d15568c884c1097215542ec85c10b7e1e0430090ff137519062f98961057614ec3ca8fbd0e82170432088bb20c613044d387810aab05bc9f08555206122ee15d87951f7a22ec45fc585206122ee2f98adc8c834644318858515b914ee15d89610be614ec54a90630c8114ee4b082bb0be622ec29d88bf0f361ea430f87971322419c54348bf892e17648ce48bb92c2166c2f985d90b7e463c97991fd1322125429692ff0c3d0aee2cd82bb10b3049c8c6464182ea2a3229dc175150914462ca92fc857717cc42c8641117622fc2cd851112c217644af8357144218643cd87a10e5a19742ff860106d6126c24e82bd057614ea4afc9610be617644af4a7da866408c30f49758cba3bea320c5f30c81166e2cd8975143b25842ec94c88f471e8c8fb497594fa17cc2cd8b2912c2176430c879d0ece25d424a8497162e160c2df85b929b612224bac5d925ee258230ec1270b7241ba2cdc5f30c3a166c51081270be616e44b085d902ea27943218975261623d24c7cff31df5166e4c7861d0be6166c320d19510b1166e30e85b90b36049c320498f8bb217cc4b0861d131e18742f988590b3616e442c89c7824e18fa4c7c35906ae257e4e5930b12c5187650e898f12c217cc2ec895f138e2a7430e91f70f2a3ef4a4c8a96938f05d4493495f92c217cc2ec8357138e257c31987a90e5a17fc581c52d0ab9271e2ec89c7153b489431949c7938e2a6e0ee93a306d9263e50e89610be617644c786190f2a3ef454bc6331639263e0ba8961232213042f98a97232a263a54bc961232212f42f985d90b822a5c31986150f4e15eca79816f0f0229848338a6e952f25848ca861c952b05d45374a8782ea263a50ec9610be628742bf85d9298d298e4b085d90c3125862f985f11606298c2f885f3160625845438b2b152a532c58f4a958be617c44e48a95288a287a54ac5f30be22a1c595905d0f521cb458185d9152a45fc58a4a958be617c45438b2b20ba1ea439689c90bb216fc2dc8601092a1234547d195039650ea543c5f10be62c0c53ec5b90c5e049c837464386b6190a531c175152d26460ba8a6090b305d454c420d841a264430e8a9b0e62193c42c49299f864b947f34859951e24a40c788568e632164931820d0e62264242cc20d1322298c54e873189822a3a30ec1f7150e08344c88859151e29f40fb8a870c3a1cc453e820d198e26420fbc1f7041a2a544c8513587be0f026eacfbf0c692a5654792b10f4e411432f892894e3063c7384a63841a26445318a71097e2a3a531c20d13224384543885989762a3a42bc1731ce51e366bd81ab1c61083653e80c5951e37541068a6309660314543878d153a192c8b58fb70b7212dc7f68a708f1b03145438dd5041a298c25984b90c9e3eda106c0c5150e11146ea885710b2125c2ef878d151e118c1c3838f152a17bc8988ce30f0a41147e192a1097229c454e864b04191e36397878d0bbe03148bf8a869bab2a6c89a81db1baa298c2bd861b212f51743d04dd5a422375453880c5150e1e543a092a1151d375689a9097153a16646ea81c728a6191289ad097153a193489a5453a12e498e3268a9ca26b176c26e849525ed42be25c90c4a12f03145438a8f2083113493140cd87de16148b240c5951e29f4062930d153a12f4066904129b140a63d386592421279e16685ed0ef1151615c8296818b29f42a28a7120ce279c9868a9d018a2a6c7f8c5e5299103166ec80c50b1e0fc442c84b31fe2193c0f281ec8a8b07dc53e8a63019a40c43d386590c3e2a6c3278a6314fa033489a85449fe3193c89e45459fe2136c2a284dc9fe3193c54d90312052187a2a2ca7d0946215c266930d153a151453184b3151e2a6c8318a7107e2163c86690e51bb210b412790ae8a8b4c3454e84cd0942128c24a83fd0a8a26440668a8f28a629f49868a9d0bbe2a6c2bd90490c2e29c43cd872d0bfa14b48664545a61a2a7453e84a109462a3c2ef849510ae216422394fb0982279c8c5907b212e164454d8a95070e17bc7f885452549514e53e84470bbe298c42b885929d212f4538945328aa0e3c54a85ef1fe2444c03e54558bbe) (ReplayFast.packedGroup 6 0x1d04a488fef14b214fe0938fec8a232aa429f879b0f2a1cb428884bb097e2a9c45d8aa08a7f0aec87c849c8a23126c52d82bb093a15dc2ec8fe50e8205f47e0855f096216d48b9449d893617c4557817514c9126e06285f10b72126c5638aaf0b26271a24dc0c509362ac415d85bd21f21e542c5874113222b0224dc49b018a187224dcaa90b260aec2df85bd0da20d6c4cb90f90f2a4034a1d874107d605bc25784ad089a12fc5538fe315410c1654a863285df000c10642998a5e1dc2062c5110c5e03141b382ef053213242608305232a1272182c5970a220c1482e87a70cb21ea439682ef0532131c26080c5093617cc2f888bb1622187c29f8ab28b2f144418282ef0532130415d87310e01144617782990992131c26080c5057617c42ec871915c22c444398596860b0bbc14c84c9098e130406282bb0bb216fc2dc89f7141614441828a168e330bbc14c84c9098217642de85bb0e460d344f9857f0e324b34985893a8e330bbc26484c109360aec3bd871915451dee24d82ef098e130406282bb0e322acc4398abe8e470bbc14c84c9098e130406285d9093a167416085a90a5a000c541887305f607da24ec00314d90a66062862f057617c42ec849d1386000c2bb898d0e4625cc1359021018a17c44e1849b057616ec2bf85851382269443990091372266c24b82988e470a34a51449d818a18bc15d85f1093a0a342c38367000624048ca8992893b0bbc25c84bd018a0aec2f885d9093a26a44de897710e60c144e64701818a0bbc15d85f10bb216fc2dc89c31646131c82e852f0e022c42360d31516450a661c7861f22ee4692062c0030be20a6424e80c51522511450c459796460c1629782fba70217fa062c49d05320bbc2f884bd0972031436082fb060a298c4f8430585de12e425e85f10b8216f42dd94090f0209ac18281870e46419c43e8ae910f6165ca2890430ae91c8e5528ab9181e2b0a17dc299093a031417784bd0be20ff439182fb13f51c8e391849b07fa1b0414c849d018a111c15d85f10ef60bec511472387fa0a6424e80c505de12e42f882fb14211b0691882ba818b126c17784b9097a111c15d85f10bb216fc2dc89e914e62a248338a650ef603142978fe9224e1d5424a87230d8212223bdc5d90b7e47f4979852d092a449a3bbd0f916021e6a3acc7590c3d127616b879b0e5a0b5c3d0865d0f2a3ef42ec83198bfe40c41b5852d0afa52da16bd0f905750a6615d87770e6221c417784b90936111c2c381a30c0e0aec27085f10bb216fc2dc905d0f561ea43d786c90ece1b7c396877b0cba17fc300931505ae14b429b8539092a1274547848d1142228c58c90c9042e0c6409c869120f20af41b880dd053121c624d85d920ba1ea4396917f20ba1ea439686df0f561d9c15d85f10bb217fc30093150a5a1254543477785de17c44388a91097a12e43bb48718e620aea3bbca731512161c24d82bb20621eac3d487670e5a4c5445d80c48e031c0491b449b90e2126c15d877705de176487c879b0f2a1cb47de905d140212e44ff88bb22962812398d34720b9126e46987770e620aec2bb85d912be126c4d0495f91a61ddc17784c9153624da469c73105de0aec2ec85bf0b721d3c43988d30a5e48dc3198701874a1ea4244872d0e01234e57d84c1136521ce2ce85bf0b724bcc1dd91fd0942128c295895f048a4f5406384328e9f1d3c4d784b913591d3e26084c715dd1cc6001887105761ddc2bb82ef0bb21d3c53c84b914ee4e7c30a88bb0e611d3e3a785f105f750241ab82fb1d2521c615d87770aee1d3c2ec849b154221c44398acb07da4e7c49b85ff11a618023bbc2ef0be228742f88a7b136a285414682ef057610640018a7f04d60d5c96a8fa9042e1dda53dc2ef0be2130457e4a158be20bbc50a8a1d959e12f457e4a158be2281c82e87a90e5a1eac57e87670be20aec17784b915ea22eca8e474f85de0aec2f8874f15fa12f425c8acf15ea0fc48c78b070a5e48dc1d2905a918f16f42dd92cc8e9f176417782bb0aee1d3c46349f3857624069a39030918f43ec81086151402161450284b913e6463c4ff474f8bb216445cf449b8b0a4082177ca150e9e0ff450e82bb0be217642df85b9162a000c4808635092a126c24e84970f521cb48a685ff0a7229ec1068b191646231c4618447091a04f41778f471e62073c0e293c51fae10ea177c5bf0b7a16ec2dc82fb05de4dc498e4b158c6a0aec2f887af0cba2c54296852f160e162ca8a85a8962b1ea4580c72d159b17642ff4a9d80062a4254bc74123052a568808fe88e9f28543a782bb0be217642dc86350f521e9c36f872d208a17fc8a6852d160e432410b83130b6a2abc85a8afc8e9f285415d85f10bb216fc2dc89010c6a125424b87a90dbe1cb42ff914d0a5a2a1c89c8ac30e9e2ae2543c5bf0b722c8c588874f8e9e4322542c00314e5287650e8a85150e18d43d3904523da05bca1d4a87950a28540018a1d0be2264c31a87a7208a47b40b9892a950b285415d85f10bb218d43d4872d14f6452c5914a7b8c6a1ebc32e87a90e5a162c2ec935894c727ec508918f14450a6e2c594150a4a085c14d4719871e15e42de85bb0a1a0b0413083eb251a0a1c0fd809d0e323f9a50eca150c6a1ea43d386df0e5a41142f882bb0bb216e42ff914d0a5a2c1c86482170626))) (q (q (ReplayFast.packedGroup 6 0x93c3bd4acd8cb243e2562c4e909d609445624ac389d213ac0938ac2958b0f942a44ac3960a1aa45844abfa6822dfa552d0ed16c52a6e120904c952b049c585478b87de1e2a547c5630b512a1e27584ed09020f0253ec15b03d129ee2978b0894c7437c87c40cb819610c20f8c4eb09da07c2512c56b09d213b420a83a0943b2f1459d8ba501c6054c85b4a17821e4e4250ac5912a252816a5587ec93e7176ca6449f188be3dba028c3e500a121868ac878290a7487430b484b80c6019c252884f115e212c4308852915f013c4574861a61a21844e3d4df0ef927067d68d77083a3e824d9cd73084a3e724cdcfb31f4a10746bd4991a10e08324bbc58f009e01241f8842e8b27164c2fb949492eb0fbc8b24973807a4f8a1dec3df24fe120401483bc92bf031410592d691a7012c02784928db3179c36c9214919f44cc05e4799809e1e62465c2210da21d8c7ea90e8918f072c94848bba1721b420cec1230339228e16685ed1c8922862c3875890e751fc3d34871863e3cca3c7c16f0ed516de22694388b671b5c2d943f987f2032c21a44b1897211340bd84b10b6e51ea3c5c4bf09591db627085770eda43e23bdc4eb09d215223bbc5e325dd1d6681090310b6249b23a1c57923311cfe32d87ad212109be171826f06951c8e1f990688e3338840d58d608e031d047de90648da3160481346c5889a12e48c446c387de3b4a350c34d28760b74350943d227517ce045802c8be3466c256459b8b6a16bca69455f818a01b401e803b00d64f1a2aac175130d0c060ba898a848703141848301061d08fe11f824281a31604068453982ea2632262c045098914962c685a4893b29a49508a76893747041dbc2d3062a06941b6417d889a05f425843798b6a12c2062c0c5020b16e44b040c5820a03142f8852516150aee2c592f083e30f841df410586f207c408280c5057643e43ce879b0eb61cb47a6849b229a2b121bcc5f1018a176415d810503e22b1c3a18f4c83e3041406282bb0be217640f88b270aee0edc06283790ae615a41c381270da216aa0f8c3790ae6041406282bb0bb214e40f885550a760e1c20981270939155606285f10aaa2bb229dc577076f496c87c41f18a720de42b9856903e2031446381270be616f42dd83b70b564284a7c45398a7614e41bc856903e203142de85bb024e115229dc5f1222e0de40f880c5057617642af853b0aab03142f881f113a215a409385ab0b3615544ba86c48b3715a42f880c5024e16ac0f889d10ae6166c3a394908b37041415d85d90eb613e41c386d08abf0fbc12a84e1097e27442bb90f90f3a1cfc20f81271ec114e608280c5057617c43bb8aec86f30aec29c90f906f21e6a29cc5f1018a07c44e885bd0b761ca457685390e8a0de639683788aab0ae42a882c12392289a29cd491164d14962ec82bb020a144687c84cb8f361cb42ff449d8ad2126613f85aa876f51c413f90e485af111c89342d58eb23d320f8c175020a031415d85f10b820de43c587850f1e1d6c3b390450cb219747a681f1076e0b5c0938b2705aa289c98a8b2d080b162ca8a85aa876f43e454f4379820a2b3216ad0670f02527457641f1a1f22b1a082c0c50bb20b9c15d855f093a14442aa849b09960fb487c87950e8204142cd89b7093a14442ec82bb018a157c2aa849b05ce132c082858b0a5a4a0457b83b70b51041615d85110bb203142af849d0aaa126c87c87a10cba1e6c396879d0e2e0b9c2658893111e0fb42bb853915a2041420290f506f1041624e85110bb20aec062855f0aaa126c1f690f90f2a1d0417384cb0a5a47f457b9243095e18148e38105218a12ec0f883890f361cb4449888f0a7214dc041837909320b4c16a931309fb1944051865686f3176430041f18abe176415d90f90f361cb430082bb0abe15dc24e85110bb203142aa849b21f21e7438b83ed080e1b0c073879b0dbe0b9c2658893111e16e42c5852d0a4a0e9486482170a7214dc0f885b52486199c0a8831683e315dc87c879d0e2e0fb4203875b09fa1e543a0860506f212bc8e38083020a07c4a7244cb8aee111c1c7861f14fa1e743cd94610e2e1c2426586c32416119c231810501ce020c0aa81250d0e19c405245558a7214bc29b82e7158a233c4658b09071e111c2bb861f14fa1e743cd94610e2e1c2426586c32416119c231810501ce0554891449d857614bc0628b250aaa144424e849a8aab031457f4511857614bc29680c50aaa2bfc592858b0a21155615d852f0a5a03142f985b90aaa2c242c58525214216a43808ad107e21b42380c3ef0a5a0aec29780c50aaa2c242c585a90abe43e43ca874125422bdc1db89b70b3712fc25681731299155615d855f0a5e0314380858f0b1616445758a250aee43e42aa879504b21d042cd820c8e0314b406285108da316f42dd857504ea104a1dbc0c5112216e429690c90482162ca4a8525076e1b44164807c8da316fc2dc84a3027a123230ed1a71501165e0ba8a9e8abf03142f882bb0a5e2cb42c5852d1616144609385a484cf06fc133449d85760e3c06285f1024e0ff42f985bf096a3e54a0683a10746441c26a449b818a1274558849b02ea299a24ec49b05761274288855f14b6265c368835d263627b22afd18d018a049a288c49b0a22157c0ba8a5e8abf144424e849b018a0aec2dc90f90f2a) (ReplayFast.packedGroup 6 0x29560658a25175202cc5d3841d174e15ac0658563085e413c5d585c50ba212245d88a1d88da285a39bc07926750c8605980cb0ac615ac2758321073b10c480343218a62032c50e856b0ac602cc217887509d213b439b832107c60e741fe8bad036a31ac63a80e1072e19fc39393d0864313a427683a107fa31fc5d681b518d631d45fb8321072d1cde2e285d10196413c244936b09a231c4643846d0e6d287627484ed26f2322243ac4eb0832401c35245318166032c2b1856b09d614c421890070d4a171450e85f30ba213ac06585630ad602cc2189007092621d452a8c8918d611d45ca4a558ac615ac059843119122e540db89a30382314250ec0cb144a02cc06585630ad613ac2189007143a1a963528c77083a31b250ec0cb209e13ac80385d10b8a122446089cf142d14ee2f1853a942f032c2688c8f0e6d273e64089cf08da11bc5c749cf98d211d45c948c182b6480a39bc56309d22b5456c85770bc6185c3ce875b20fa13e2298c737008202cc06585c50ac615ac2e884e909d62f445b1803308622f2480380e108422f1c8078bcd209e2f2c244815508da2b5456b84dd177e189456c85770bc643e43ce875b09f214c485f487589d213b4045840f207e506a2f9c04b021e17ca39ec4e909da508a39bc0cb02124cec03c812c8d4b10842128c668197032c62f4219a4f202920a1c3df150d032e50e86a516d623045d293d718ba273c62d86a516d623045d293d714aa31940a186a516d62d445ab8c610842285c2b1856b0862317408480cb01ba17142e884e909d604d4246887515aa21dc56b82192652127c59d8127060a2fba10cc04109d613bc39b873d0cea1a2c83c81390462002411580bb04322fa2460c6a516d64c946308bdd18ba06a452a8b8d11821a443888c6518b60f5c0758c2f0c4a12d45f3c3fd088129563528a5516d52f762668c64891f17142e8804b009e123a5e2c10302712df602491da96a3012460848c18206230409c4a55829e050e9928b8c819731843528b6b0076158c2b584eb09da11a4460846d171a31640258143078a032c81b4a178d4a2dac01d81ad035e2e345ab804b142d1a963528c12943b2d445e245f389de13b401c85f291a30904150904c919b0a8c9db46a5823600cc2e885d309de13b455f8be9008a1a9452a8bfb046a2df45e28153189a2f74146829116ae01245f388d1007203bc044802d119a033a468cbe716fa2afc5f48a5517f608d402288d1006628725f3ca5517f62afc5f48033008a1a9411a8b7d178a054c62d88d1189a2f741488b57051a199439081cd2286106421f4bdd91a2198a5becc5f16a313446324b2982ce51ba53dc0f1200519f6080867c94ab29542b5841326d612d462f46a598b603b407386a517f5295613f8c2e91a30f1c27484eb11a1273e1eb8c5a91a34f345ee48c188d213ac276846f08ea317489a8c588e4b011411b86608d4b30bc13f8b3a8cfb054c09244a7838e07a210ecb29043a234409385a314f6308a21bc4eb09de090411542938e4a01342b1856d06ae2304392421d91a2158c2b68293086e19f410e8363094e0acc0e68c271736049c540929b1299129e468882d18450876253821d069a1a92392c5d316f90a3e07883c8843b13ac277856d0ac60a4c10e82b3045601dc03984a714aa0b9c6638c5717ce0b340f4856d0ac60a4c159821714aa23442748b5117760c4c0d386dd13a22b344e5421d894e295414982e7198e315c5f3828f043a10de2968a8e851f13ac4b389cf02e62c9210ec2e714aa129c1478293198e0aac62b82e711a215b45f98c2317c24d1410e828527d649d41fe8419182e03b421b8725057d331e5f3816f05ce2954253856d0ba60d2c1aa4c5786ae0d52608c03b09de13b4048810900592f9e1738a55094e23446088b9b16cb0ce41aa4a21a9665194478467d8ac615b4158882d18ad0a4e149828f14aa289c2748a210aee178c27584ef045e129c468834d120e27641668c1117e62f841b38339046a2e6c5b28b8517ce2eec0e38b5101be422433e82be97cf06544294b65838a4c845dd819516c92ca64688c2694ab129c4689354919b073c08c482d89d613bc3b6c2450455129e4688c0c851f0a34147829386c22344608428f91a215b42e984e909d60a3c14983490eda0884594896726d609fca1d8b2d14aa178c2bb82cd17362cdc0cc8852852713ac277828d045e0a4c5f3833917c90a4e14688d109d620b411088cd05250a3e14688d109d61db44168221119a0a3c149cb1d06ce3042147c8d117e613ac274822116522344149828f26d62cb43028b9b1842129c592476d89d613bc146822f11a22f82253c4a70ed9165e2cb8b0a852b160c14a48d191a2492499d4c8f89d213b42de916b0741318e8d3892c96ff2dfc5e34bf18832401a5cfcb9f07b60f646394b9fa4a6320a5bfcbb70a262f4a561cb7f191d2afe27584ef262123464688abf024e29ea55fcac311a248cc2b185a726e2058c55f8a7b89d213ac53d8b04958748cc0b5856315852dfe5f8851318e12346919856311a205ac561d3710b51234656188d096fb2c743c04ac38ac648cc12685a891a34dec919936b1906323c6318b7d08be2b0c585482d91a208844164b6185f24cda58ec187031240da58ac41309692c1e872922c96030f9c5754aa5954a066c0cb8b6095d7)) (q (ReplayFast.packedGroup 6 0xb7442f46038bde455215bc04d009215cc2b382b68bb3061c17287808a0b03840c242e9a452031417f42d78c1a18441aa41f78bb20b5c495892123ee1e6c39685ff0a5a180c16b892b119a249c49080c512120d5431089230c0e17642df85b90c021254246932111f207dc271831f1b6a117c8fb8f210f3614147dc82e91d8523e649091fd123e418c49242d78c42248c30180c5121217642df85b90bde0b5c490892711f218048a685ff092a08342968489091a42849909415256a3cda47cc4e1124a1e14303844713cd18863018607018a24242ec8621125617bc4908927088a125c270922a8c43180c3108920919b031448485d90b721aa487c820d0f361b7c39685ff0a5a432410b90d28c83248c310d4d11249180e082892c85af24842f78927096624741c789250c4216fc2dc88cd05ae180c47c86410911180e4908927123a0e3c297820d231a162c866892d25c6247c25e8f9685af233431089210bde249c2ec849505ae14bc301820c91f324842f789270bb2248c2228497224e12cc48e48cd924214b42f7892709c2031448485d90966249448e8609088e49747a642d78966249416b891c8e7b1cf47c7841d1f151cf621284211f110f3e60080df16b5033e39e83cf01b2233455280cf02ce23e401c8a87200523e69b888f8954b00241c3856b08224fac63a80e116b526ee9b584b4819f0f3c067827f1819033e466873d079e00e406c88f901122a1c93a80cf0b8a158c2b584eb09da133c0dd842d28060f02466c73d079e036400483870ac615ac2e985bd119a4adc01080b108224d8c552830904fe26ea552c3cf0e7a4adc06c80210ad600241c380b10822158c13e89bb89a216aa47cd385169e03845ff48cd8e7a15b49ba8b6129c20a0a39ec3cf05ee2f240768bb904fe2efa39bc03909de13b45be43cf8e6e0f3c07382f71792134c63d43cf8b8a1744246873d0e6e036c07382f700120e1c2b1856b08262f245c88b5918e6233463b842d079d23360e38c4e879f015406c83cf225e2ea239ec73701ce0bdc2e285d30b9613ac27685bd28420e045e4807b0ac6169426891b918351cde17b8b33169213445a143cf88de00242748103036642ec4dd838f13310bde17b937c864350c43b942f785ee03ac13f8c3485ef03ac0748bfe81970f2c83c40bf879e41e2004c0cb209e032c39e8009017e08dc47c8abf17be2afc5ea827b17c902fe00488f9017e4cc417b8c4282c703cc46640bf957e2f52004c8f901962cf45cf832109d213b439b8c7300124de40b18b4124fa2eac05f93251725002639b8b3718d223e4562832101962cf463980eb19062e7c27484ed271e2dcc019928f0cc219bc34183a107fa103c0048b408e6f032c27484ed154a1cda33fc67f16631c9c21f473781962cf41908737167a2e7c47c8b37158a0c840ab8b4b16ae2cc459f866100ba42b43938b3516c6058c2208b5096c711045b84b3f958a0c840ab8b3100ba1c9c59f4b57819613a4276937896972cf40658b9f11f22cdc562832102ae13a427680330cc2017485686830e4e00249bc8b3f88822cfa004c8f90642032c0cd80a700120494173936926752cd60cb93fa966300cc01a8031166a2cc2562cabf15891cde06c873726fa0224a0d4b379696032a47cc0cb167a2d5c47c84e909da0e842078b3696af15b427584ef184608f411d823717e62f5c5f0827b180523e661180cb182e0c84071803111f22e7c5a58c15251e1c8427484ed17ce0e825a8cb7124fa2ea25a5c4e921412d1e128907e967b4d441904b35966a4dd459b473b87ae10e439d849e967701943bd4aeb82ae053c5c94ac5808e01145f54a17942e31aa561c5dd230123e60ab8c188e6f03ac8674321819623e41908737151e4dc460d48758006248a190c32109a221d252ac103217523e639e80ca890f121c14243218642032c5a588f9158a2eea47cca8f11f24dcc5dd48f997a62f241ec8b6311f22ccc0738a8f14aa05545dd94011795295652a8bb511a22edc0228bd3047600d427484ed0cc242b45618b99154a5092561c0f3119a2f02552c3fd074123e647c93ea94ab2a3c13d8bbe90eb032c52a8874950f13bc2768049011200b42e885d3038606fc08c4a5587ca158c52a48758ac61692190c32110ea032a52acaeb0b55287663c841d18dd10de00187c4873b2b0c44f4321864210dc1ce48f9881e2f321cec0b30196158c2b584eb073a15ac2b180b3085e13a40658a1d07ca13ac2a480b30ac615b4127824517fa2fac159829111f1287605985630ad62a1c2178c6f09d213ac49f852f127910de1d283210166158c2b5842f143a032c1d284e909da508c275893f0ac62dfc21b85a8943b15ac1d28563016610bc19080cb143a413c64483a50b8a174463f848908da24e250ec5c50ac61744827936b12821344244863f127624e4820821c942f31fc2388b94879303d41e4453181ea05a40f44321819614c41908a1d142d28962bb85e30c2928762b1873d177e09fc2d44a1796662a945df8b6117750c8629880b30196158c2b58321144a413c543842f167a287499289cf0d4a285a50ec0cb016628945438a55167a15ac2b1842f1676032c8278b5103322d0459f8a1d168d2d46065904f16e22dec5b98a1d883a287259eca87209e17142e8848896772cf40cc8b6e950f158c2b584eb0739) (q (ReplayFast.packedGroup 6 0xcce2f28332847f031411f467d8c2246a2282c0410a0918862bb87768beb177c8eb45898c5e2162233c5e908cd0fe60a683f88abf065433e454f89da1c8a2a6c0c52369152e06286bc86130314184430f818a0c3a185c0c50615150606285f48a030314280452b8bca1532293c0c5277113de06292d6899718242c4445b8bc24b8222ac5e123f5108e00883e7049e42aa10fd2872166087a1fcc0ff0249032e07580ca80db0ffc0364249836e053407f847504924dba1d5c1a71a3d0cb600187f686273f0c9728f4c861b4334872824f0b1e0fc4216845507c21dea16cc0c506190b2e2a190e2857b11d49534255834a04e2124c67b0e1e02f400683aa8453092417e93092341087e0d781e284370ff41ba839a816f043c0e58752815700442ce85fb077614ac10f83f9044a415c890813f092501be26184c9137101b60718b3480d300cc0188c9c80bf371c0cd8cee807f00940148192807b05447a5403b8396453a01cc151027100be376908f0cb61e84257854f0c35005e46b86ef285500561bf94208027162c2a085a4802343640098011002e207a008c01521b2004c40982d3002215dc2f191730fb61ee2009c039002a00fc009901d10aa004487c87a10cba1e6c39686df0f2a178c27087b10c0a00bc2af82cb062a0c4c2ff86010cd20dac0a8823507b611ac22d82bd0ccd00e600880130bb6157c1658efd0659005e01e803f2546004a00acb37002500460098b370a96216c86c882504b2004412a88d50026017c45b90250dd2177438940118a96095446a864d0a96095446a8013018a4554037806d0ea2152c00980c522aa22dc12a88d50c4223142978039007e51c40378017077e005403690d9045221ec008806901a613841fe87b3104a0b9c01d802f007a4e647cc8ecf1afa3e9c6818de11dda0d3427b80b706ee108c10d80ab10b60b640cc86ea80d715cc20940138a96004c41f85db00d6132c009854b0c3220fa035c0130a5a1d2441b8255108a436400a806d0a5e149c41c40138a96095486c806b00d201b40378013105623543e4852d0e9222f487c87951fca1dd442f87bd0572298a3e4c54b04aa23542f387c88fa3179c28847c984aa152c46a923b0bfd1ef601c803d21ed1d2601e803f0a15004e036806b064e004c39ec58d0c9a1692009c06d00de193498680130a9209762fb8960802700ec6df803f1e7601ac009801700de097425283c11e9e117c0a28f4310fd1c4e396854b229a23149fb8621a1b200540368527844e149a301c2210da1158639e8d691ad6106c6b3454b8c0609540358069007601b4037864f0a9622f43ef930d1106226c25284971df220dc19381231b75152e2a590d904aa20ac40e85dd0e924c3440a881910364c9c22384970bee449c29788208a97193c12a806b007601b403787491df20c9c2b0886f10c6152c98684a5298221922b0c06d00d6193c77c832704aa00fc03785610fda1f44986838f094a3cd43eb45618c9e4dac12a8039007a15843108891109a16341a8941120191886036806b1df20c9c301803f00de0e3c31093270b7217dc9028549041a14bc79c462184aa18822b0c5790c9e3be42ee84e100d600ec01f806f0ac222041c78713261a20d425288970246125c6e9471384aa211450287128ac3096412a94730ac222442c1918d110d158630485608eb3193c8c64751a31a15223a4c4b321e5152e3e488628517066472442558eb209543a4828a84ab09543ac854b007200f43a8885b04ca1d2414247518eb2161c2a5803b007200f401f825924de49c4939905d0b620b3c3c187a7107e3f5480e8751116e1fa40b8836b06da17fc15e81971aa22cfa12ac3530c9e0d443ac82550e930ae43a4905c84ab1d642c38039007a0a1486582550a5a204441987bd1d8220d2419c75910630b3c93748118eb2152c46685dd10c217fa3acc54b21b2209459e87588fb705ec40e4759a1b220442a5882500761f6c40c864f0eb2371a3edd0d90a9620941a88b4110311d6609187b882b3048c745405f80be004c008801702b1152e01d803d0eb203142a5834d1fbd152e3ac803f203a152c2bd90d90fb6204c42a85870bc640823edc03f203a152c2bd90d910a21ddc40f47598fb620c43ac85870a9615ec81048318bce20ca3acc7db21b220622a5c7db0a961d64431481785724eb23acd0d9007a00fc3ac85771032220c285825d0a5a221c8e986328eb300e401f94710eb220c482488348eb3179c8bd8b488a97436401e803f2546152c40a873110d9152e01e803f25464e641a687590aa2152c2bb8f9f10a91d6601c803f28e24364424875904b2205a428c2591141205e40b904910391d6645090d9007200fc40a94710eb2161440b4849909241244284b49a1b200e401f905d206220542c29471102d2d0686c881322b6204259fc52d195e327a12ec03d007e0972417c22121a51f6e4178b3f106a0b3436c87da967f179486c854d059a5324408482f8bca43644178b372992204a417c5e52a211f263e48123105d116e035803b007e01b422e845b064a36da59ec35327312cde16e855e9667368c66681991c752b160da81b11c052afe6a181b31a250ede16985db2a0245c436e86f5076d2a966af9440950f38dc69c8dfa93cf36946678e3c91f3328c6cf81971b21233642a860310b51886191855f234e) (ReplayFast.packedGroup 6 0x12dc4a1440b870e002415782a90815313e0ca8bae81f703ec6274c779b8a3a740ca8e5a860f39bc6ed81951d710bce18382f3061531c639a822f05be0c22637c19b168931b66868c9b033234ba617cc6d185e06a40d68dec98db38f470081b31d71315e62b8e411c0a06cc75e4c5798ae06940d48e3098d33aec67f81971ce131669a792b6988731647cd41af835e06b46914a639336238a4d9cc431d0d266e53189b3133531961aa828105b1318607080ed1a9d317e7028ebd036e35125d5cbab22523f4a62ec0e501ce3c5202fc05f1d412f060e38bc098b70d6c32186450b9247fa45ec41b11792d3e57483ef164503765a780dc98b310946b84c579be206b47394bfd97fa065c0ca8ca098a339c46ee819919fd313e9a1807c8e331c647504c4d83363372613cc271d492ffe472817511bd2ede0ca8e5e84f309e42ba4b4f81d22d3a5bdc049259e02245db4b6396f62d8a131c2630e6a0a125d5c2a31fa52d7e69d8bab034e069468e49e796be279a442d36d16e10eae5ff888507564412621cdb3032a392261acdd719f606647364c2f9cde06947164c2799e6066c6e54c19a09e15d260bce9d19da065c72d4c1584a24a4a5f5c56b08212efe307842b17d64d5a5dbc5d30ba22eda5b4cb69177d304e170830a982301ec03b84a497ff22146f64b5f997e365c0cb8caa943b28745af4bfd996e066c6c7430386060a125fdc2750ae92fae1ad818c97d310440584be79b86065472b4b8f86b6075a5bfcb7f171d2f961ef83c297bf057c9f84bd3806600dc0188ca681c7038c5e94b8f971e3672116c231045a19ca5eec045008637ca5eac0451c0d038e07480e297a7038c07680e519952f1e19f85d6978310cc1ef83f6976f04643ba4bb581d6010c0a78185203d191e07780890c8e49d25b5c04316d52eae69681ab1bd52ea60d78d1087ef16641e0c43108660fdc1e04ba7884a3cf25bdc0e916f52d8e5b18b7a974b06940d68e66973f38640d48de496ff054c5bf4b6381da2d8a5b5c0450082345259bcb3716d52e660aa8f4e972722dc6dd4b8f82a605346fb487b809221ea5c6ce4919ba01b47874b37966e069c0d28d04966f36040d88d08950f2a1c59b43979a9e0e5c78840e3971a038c0758cda971b330c0738e8281bb037469980db19852dfe0a78d8296fb0124077807c96f745848a88d4c96e7091c12682d881bb038c06e8c9296df386c72981b11ab52d2e0a98b4a96d7341c6c681ab1afd2d8e06f8d3e96b3013c1ee807c96af040c0d9935c96a317ec7fb4b4f81be0394648421984324fd2323c64701a52d2e0aa814d1bfd2d260a781571b0d02fe02380be9683072c82f4b3f8ee648840474b3d8ad6104a34acef304723b12339c673047a08d476b46739da208dc77a43b188e219cc34a83b08483090411348f9997223e259bcde91c6e06ac6954a87950e069c0d28d1a91432afc45081a503523482124c42504912afe59b88a1157d2cde6928de3036e38fa59ac3cb0836092258ec2351c0d2b167d88cff07fe3e52531c99b0842106c6b7428b85163372502c175126d0bce17985c126fd0e163bb8385005927c62269147254126562f6920891ab1ddc80648cd86a240ca255c44d097612aa462c26109d215d2461c6491df122f61e593e6916f05540ab8d9c91630f6c0ab86669153103c93d44b18e7e12c2450c1a71589226e6c98e37033632ea44bc4b91f8522467538dcd032a3992443c9f11b99221609a9105034a06ac697488394422652440ce611cc60ffc65d47dba77e1f6a43fc199032e368243dc0f300f921be67e8e6f0332376a436c04d048a01f22f4c5e90bda294a432d3b10982132449d4863897212f449c4861806e00d40188cd290bf1c2c0fc485ba7a64f540c948599bde06ac6984855859a28ba426c1dd1ba9212629691e6908b417c713483f826e0c5241cc5e5235520de11e8666906b193c90d4701898206740b987010d3d1b361668609089a1b2e09b87790dba4802283c24b04a20b6205dc53d0a0d002e06f86cd0d961aec33a8761001602ea131c26104c520ce01880e520f120ae0739424904b0d2495d85d305ca1f5a410c4c10955207e21080c0865f16d4197481d9bb24e2c816481182f6204240dc60d0b1615d2408d487211e00bc3d0881090333f6c9fa451f8a3e3fda40ac60923e51fb61f983848f1300c401a8037006636ac64f840f1b5116c681887a71faa196430c85b10f111f8e1ad90608d4707940f3807c8cd71814223866b21dd068645487e30342177c44241a1806200cc3f681a10d461c24442844729111fb60bd820d02de1fb4461864f22e9204e2f3926a902316bc30c47ed915222142f2844729121c24a494293845a08bc03d802b077d004600882928fd3004458e479980221e623efc01121251f6e00888b08faf00448f141bb802206ea170c01105c118de00886368f9300447f047bd802248e23dcc011224118ee008863a8f67004481e47b1802242aa3b7c0110edd1dee00890568eef00448214775802240da3a9c01120091d46008900a8e9b0044800402d802200b203ec01100f91d261ff8cb48ddf088437747238b1a1d32389d1e708b61e0a171c0110b9e0b94171826523c51bbe368903920691bae27085eb059a1de2374d3950c511af62f2930a8197011c06542e982ca0ba2262c0350989)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x277c45d849c8657192c8c6820d253a29b454189e30da2230c42a40d1875212dc24b89f0819b005c03580cd14ea2a2c540864f152612dc87787450e121ccc74585f522be048c1c383a914620834062832b0176299c8b68a98819b005c03580d10b6e03344e38a6a819b01ac00b80d10b6e0334303864f0bfa12cc1958a2b02460b3428c45fd8972111c52c8eef216a29bc19787448b6f034453b80cd14d103465418a6d098629e4222864f0b6e12cc819915d082e2a3424b80d1041a162c24c45b7888a297c2ef8497206a1ea4384872d08c617f41c3838f0a5a44c4546401780d6469c325929d002e05d48c686dd02f64704376865b0b6e27fc44c8af2802f05d45648acb264e11340bd80170b724a7c55046dd94022bbc4658afa8b13193c313453f897a196c3d686f88a33125c8528b75245231f2197c7090e5a17bc671406b865e146436e874b0b32183c3178a7f024e14fc2c4806a8e97146436e832f153e1d2c8338a6515122a4422684b9216a196c3d68a89152212e431a474b8a321b745448a9f065e27a453f84450e9618ec54883a5092e12e47ec905c8e9727a454f8a8914fe161c5328a91097253a236ec74b065e1664307825d0c9a2584035c6dd0b8a01ac25a48119d4233bc0cb8e5e8e9714643a547938b1e509c9f58d108eff25cc142474b8006165a39fcff72a1d1b9624a81db09b91b76326918d20c213545e084da80d718ec1f8872921ca3f3c5fd806a8d8f05d4553446b88d6185a28cc32f0963163c2ed921108d71e6ca6b87a0865f0cbc326929d231a11ac2588a8914e627a410685810752088428c86dd0ec512c62588a1111322c62258c79311321b92235c64d20c2463494e858d08d612c44f0820d14d608842d585a505723fd429686c71dd6109492044b18bb612c444c8a0b02f634fa258cb0f1022283a235c64d231a4a742c6846b06f2083425892a10e8e1d9c83e9082896327742d28cc5242111ae1bc89e3041a29b41d486d124822154296852f23aa2a321bcc5db08d50cbe19783790e962c6a1bcca9d06f22a240668a7286f32a740bd909d09622b642c283ef0e7e0de444d44b1a13a12c2197d1a71ace357c8208d44805f05ec2cd802f0efe408c1974d6795262a2c46b8a749abf2a0c5368d4d8986350a6a2ccb514d5182e30582cf0bda497a6a1d0290df12d3e0ba8ad093fb000c4fe46e594321b944fd479395d22d3c5918a23089a05ec25b87929a7f0b4c8b848bb844222ea235c2d308d6474269ec8cb1401235e950865b0f3e48423a5caed153e2c9c372c5b70e96423c46b46dda08a4a8454845b7896e16da235c6e5227e11ac36e83149a770b0484d87650a1a4fac7fb825e9a7351c47e7863a9a6705ec197c32f28f934c622684b71a6242a2368c221211a1b423c7c78f287534c632d94f09a5b00441ab9069056e1f7a695c2b917f10d0e00885d906ae41a41a182b70eed2bc60708af124ad349e7b28e2108de3daa2dbc17b0b6d331629690fc97fb2ff46624d258bb64bfc9084d21859a50d25dbcdc7176e3a8268ecdb5032a392a68dd10f1d0d332601080b118d132961a8834691374cd4318487f913621fc664819519490b7e1aa82df04160b6268ad22d18c933166ce8cc5033238ca689c5670b4934462b784309a1b38d40d98df899eb33d47544d0999fe38da683cb491696368a59ec009070e2cf2682c5670b51340e1ed83d71f5d2e5e4e78255172d33d667a8ba5974a37a2092c155024933fe0d98dfa99fb011c0208d3c99eb06947124219810208621d1c3a3074201ec9d24ac39586083243ad04110e90c0618089ac99e74b4c2ff4cdb8e5240b42b482750b55090e105824299ab061ca0b820b0fad334e2b385aa99a3000c4c9429d8b1e0a748724ccfa34e2a4a5a2cbaf179e065c5a24ccd9ce634040cc8dde99973734732819919e933067df905c995b17ec15d4c99995a369c66881991c7d0a461488c98995b33046cc8197195933060cd81951981331e16795171f891b3e71686cf1cdd330e6f28d27035638ca65fc3e70b5132ee54e8b268a570f9c2d6442f8a8647f214ec29d085d0b16166852a85870b0c162807c99730b1c164807c856b075c19c81d08187164406182b4996f4afc2d543b9877218ea65ad0470c321e547de877c989b31346df4caf877200b2655c3f501a50c861e58320994f374467c81991cd10a2e1458db29947250c001891e843f021c10f4c4d833633a25d4cc4d1b652afe0ca8db891431deca36485991422afc42c81ad175132761f8911a84ab040c12a4c5fa17a10ca5e1cc9d17851e369c59275055641520d7cc5f035e1e32650c8f10006237a171c5d305c5087e075821e98e346ec6384b9382a62e4a450c16f114114fe317853e903f038440f4255829e0952037c4bd00dd327e0a692c098b303d462c4b4982a62d2240dc4eb103518ee2c7912c867f0cfc31d429b8bf60a6a429c5e710a508ae039822a993b31540d48ba2989f2de46278bce9937065c5a14c6d81d203ac7894c35986a10846364c938672319240cccff1bba35e471788190ee532462b585630861323e1ef83be990f120c0eb4c838c220cec3f485d685230a4466a4c818b8a170c13c4c7b8ae607e43bd4c799f6237746bc8fa31e3238bc7db80df166910de21b87f090c731e4431893b0986253a63cc95512ba) (ReplayFast.packedGroup 6 0x3a6c32a8e5890f32d3c53a485f890a1fb242ad4711956104a424c0f7054a509a3dec0331b691cc604587308f1f217c142478187a20f647c9476b8ed636bc3b98cb1033637d23b5cb1d046a1dcc6d6474b87a60f6c7c84731a55e1ef409f81928df33a5c72a81951b811bae80894cc8dc33474a588d371c6a108457846dd87ae0f447ad46d997ce3a62333cd851bce06646594655832e33aa27bc4f71c95190e98680cc8c63011c0208d528c0f3a3c6dd819b19c9180e1eb86668beb01140208d468b83392c6da81951d1104ee0998131245204ea13ac275257916de0cc8dc48a9f16e4321451998b601aa27fcdbf1ca6066467444f7832e337a265c2cf25da4a52258c00314fd12be874908b242112b60018a8288ab000c4f4440592ee163c13290530fd22cf413f907681a31ea43969478802300440358835019b01ac008864f06a23c148ba88cd0382033406843fb99be3c1c74443eb89ae48a418ac9e706724422008c25b00220c4603582d186b619349ef425b80d6096c00888af28761fa42c7861104ca0d34a1d905319a9096e12d801100d60b442c793c30622292c50885e120ba1ea4a6b87ae8623163c18f83eb20ba0c543d487af18421cb432e84b906210fae30389d714321784166844d097218d460f9156862b163c82e87a90f5e1cb432e8311089a12e482e87a7208a12a41f5900c8623293c2f0935885a3096c1918b0a856348a46df425b8962004212bc58f20a5056615c8d04802301ac00880c386b602ee3269060802302ec0088a148177030c05d806b02b2095c58d8aed25421d1c3b3875b144e2364576821d04ca0d34350943b1656061c0c48603165a162c806825b12be235212dcac7272622d41584257a13a095c56c8a1107de50ec0b784ad0cb61eb48fc4257aa121e3a0acc0c30176056458d8aed25421d1425b844d14ae182418f8c1f08a9056606180bb02b22b64525909d05d9056605d80c30022542484e8975089a182452089fb23f21ea43d386df21a608843758ae90ebe2b92061c011142a02ec008806b02b2030c03582d107de068c8ca834d0d4250ec0b781c10622229c4528a13162e13842bb90f90f3a1e6c3ca84cb0dbe1d0412d8257095e16d422784510caa1a4418a934d1d410c4625b8f6a85a32b6c8ca834d0d4250ec57381cb0bc643e43cd872d291a349a0acc0bb06220fec52685e7034648443cd86d70dbe1cb4168921902b10fee1fd88d714850fee69891cb0f361cb4a3c8ad0862302ec8208cb5147a13fc4fa40bb802202ec50a8b2716222b8484e8a1923f21ebc32e86ef080a2c8a05dc06b01760c44a228b1314360fec4598ae3043a0d34350943b1642061c27b820b21f223543ce87670c06162c59243fba88a286c571821d04ca0d34350943b1642062487c879d0eb61d9c3019417164a07ec2c593b5201a14b4158431180d6004405d831115962b4c8fb85e50f361cb48bf4311869a1a847b588bf09861e9c5668b0c817702ec52882cd0db22bfa05dc01100d602ec43883570a3102ee51f85e70c3253243cd89f70e5a2124995401180d6004405d8311152a42748ca943b06ae05bca8486310f4e41143619509287605bc3b58ad8862302ec1888127093a235c57b4311817601ac00880c3996a46543508357208227d43988ad48177004403580c3164e46541ab8a19162202ec82e42b1a82e0fec39a837f0a51030e2fe801100d646543508357018616146a689011619030e4fb873115b9004603580c3152a004484e82b114960c4452042b18022427415882ed87de0b3431a8dd50f521e9c36b9045095216bc17681950d850c461f7844d0dc240d2158c011213a182456c844d0c6a1ea43d391dd08a9030e035801101860ac452188d714990ac609381a30bce472c3cd87950dae1b7c3968741093a4a841688159859a479c30080c987b642ec18a40c380d6004465a80c3208228f2061c06b002232d42f391cb0d8a1e6c3ca872d1f7a479c82e852d0aba27d2008c011164e2b84588903501771ea4396947915f9004605d80c30bfa099430880c9002217641ab82c10b2214342a78765223216a41fa802d0a5a089418f85b714922c3c2f382fa819340a481a905d1415030e05d887915c628fc2f384ff13ee00442ec8357058216443b285a911aa14b411282fb15bd02ee2fe82650bea056430885190582164400883570f02030c84c8575056234ec2e0942701920df412f80bb062117d62fa85fd824e2bfa2fac1590a320d5c84d93eb037e12d49ad91088b6f130c79845199a9a292450584ff8bce53220accad3147e2a8c7e5879b0e12056224ec12715a105660ac8aca80d701ac00b801508cb13fc00b806b08ca2a2c3278ef9145a27544f0905d0f524334396884888cb193c77c85b7093a28c42328a80893b03344ea8ef926d61834866849d0b1e12e4a1380511f66340428c83ff1f2d146628c8a5a8b6f28bc2328a788a3328a44ed849720ba48bc7e244ff802e01ac8d380158c96166431f85b90b8a171c2e48645231a18343148453219a22bc7fa827b21ce005463d8433039a44440e784ff023112762598cda865728eca4189d881a34d6c93d805e819b4e6c973401780d6005c066864b253a463410684e30656182424e84470a3203444f082211146230c516451989c6277411088a3118628aa24eca7714d2)) (q (ReplayFast.packedGroup 6 0x147934227a10a04ca0ddc8b51665061e046827906fe00b20b6c9fd13b904f67718f0c815b16ac2c590d1015900f601e822681f716ac2d6858b0ab102b62d68487196d01de0dd8263007b0b2c1174005863e0334002803d09a603ec0de848b009e16840568077027a061c0c4833b0fd20cf44ea837f005a0794160827b1972541c3c7413d8c9e0d5203bc0771e4902b6002822d00ef134401ec0ad01f600140668077007a193c26b8b650942128c9ee8cb880ef02b4002827f00ed02b6066816d027a04fc02584cd0c9e02b407d80050b46168412982d706aa32e413d827303120cec3f49507058240343c787d7005a1ddc1be837f07d105b626680cd0916193c07d80050b4208cc0b68253009e0b5c1aa8cb9056a1fa41da82c10125094e11980ad07f508ce9ad80fa815b03ec00285a1019a1334119804b0be602b40e4423381f6001406685a1099a09fc245804f015a30340e440fb84a603ec119936327c9094e0028233045b09fc79240fb8466001432180fb182e279c9908fdd03a60fac1b040fb8466001432180fb045908ce268823317fa08cc00285a10c9e094c30881c904fe2da2129c3550b81072607b81c8845b3f740e9822d03a108ce0668643000a4c847ee81d303a248a424585a121860d8409d85c501260994153422d845a4fac2028360845b0b0480841f58c1a03dc9b59426839309d4a1341bb83ea0ab2057c68f007100163278004807b512447b84d6800b00f400280af16ca038e18f8f2e81bb1154513403d800a068c057831f01c6134c01e932103864f94140831f0d2a3d447a286ab117500f6071831f000a4d8c9f280cd01ba02bc07184d303ca079c9b182e50916013c140803d0b1e0b8c1da85a9294a21b40e38c7b086100f6066800501c6134c46b81e503ce4d8c245831f08d2068c01e40e3863e037400280e301f74c849f740e3863e001406681d103a650b49f5922d21020ee41f88bf90b1e40aca1140dd86aa02be0028077863e3c92034c5c30bf644741df8575004a00a4154938901a5001632784b5019a068c1fe80690b3e01dc0028b3d01c6012c09f813d264207240e581bd063a037432780af06aa0cf446a80fb050a07cc1e38f31114e3cac22084210e3a19d440f93f50522335a071c069000a2cf403b859f07fa033423481a3037618945b28355201a414c20484d1099a0c7c9ad80e30e96122c5e993a71e56181c1eb84410e421a3c3b586651b622f520ddc00500ee13449ad80af863e0fea002c07700d2167c066840d000a04fc2f9900d28e9001626680cd0c9e103403b80690b3e122c02780ad000a0d543f48278800b01dc06680690b3e1334245935b09a2103c2068004815b18442e18730800b0c7c0b683e1009e0ff4057827713ae01f44369475007e08c42a18005077e106444d831f0e963c8c36e88a280ef01a426884cd015a0c7c03b932117f901de18f8b3d0c9e03342cf81d10916012403b83550fbe414c42a85fb02762ff203bc0cd09160f8418f80e307fa23e409d8131026617ec014802700ee052c1df876d0a921064a3885030caa13dc1198e79006a2f74a038e98815b13342688069081a167c32180cd0376012c09f822d05ae09e40568774845b0334321859f03764c8418f85c0837707440e98049011206ec13b900d245a320427787c88377122c1b0926504c206ec0f889d880d313440348bf9019a094c26685a926b6511c2c8858b0a160ff4207901107aa0c7c80a829316c622941168789091618c40e5805d0e4e1104795425380d2094c2d494470a174054142425397f216a42c8901116c6162c207806907fa13340e8897507aa4ad439a82930f1208b445286310cca1c8422088b280d313444f89321019a50545fc83fd0db207240e584cd063e2294339825312ee401c7988f2d1e560f5c03488a717de3382129c64f0b52158c2b280cd13e20c7c26686d903924c8409e804b07fa103c3708281251202bc28582530a8201f424283e88dc313341ea831f0ce622945b187bd1e4611042fa909e8db327dc4f89321063e2ff4321864f0b52158c2b284cd13e24c84066831f288e04fc0258bf907fa068c20790110dd60f540ea86d905020cdc056850b03f200b43dc854110bd1b6637086d893e327c44fbc5910b5127c626880cd282a2fe41fe89f10c9e13349ad848b0e96401c4bb83d520222d8c5b581d7063e2d943398f2308821c846da80330cc927c65fc80cd03a2404442a84cd091527662e1857484ef184498e934504ed275e9bb878916da09da4eac611290925de68284128e972d243a542339cea39f41198e7680d333f406e80691d5e37f421d4975a6424d6c0e84973884242fa4afc3d716ad0b9622b82e5023124064578caf0865235e2dc85bf0919230e07085b78842495a22ccced0b6e396a208c777082100f670b8f451c9e36f47a58043007a1dcc081803307ae42ec3458f37200e42845ac84590462383c77948bb9e8a393c6de8f4b1aae00cc0aa83d7008203848e2447b88fe11ea3c0c781188522de01980351b351e0620d84211ad91d2e5a58d0702a236021eac7810e963eac1ea8f8c916b22d465481971b2922d60cd819519791e061eb87809167393455f8e8c914f3254685819b1a6922965c988b71d1d21568038855082601d488e48a3887601140218e06913703b40748e988cab) (ReplayFast.packedGroup 6 0x241c38beb04ea13ac2768bcd18ea0bdc15f84db191203041ef8143077e2e5420c8c91029e06b416581e327d60a449eb822e859700241e882f7045b1acc388843e818301146448c8b001231d41e8856318d60ddc20d864d0b5210fc116821d0e421c7428986fb0cea2fb48098a9b11a2131c14680c116b50afe02284e909d60f9c9e68c1a856313a4275935e85272aac5128aac84eb011426b4237991a011611b84cf046e0114268848f0526013c026804b09d6273c1ce42378ac60114024856b009e10d42e885c511a60a4c02584e909d608dc26689cf113a227c43b852f143908de02285d10b8a234c0318067094a1372022c045099a158c11b8b010b4908de2b192a4808b4dac02241198c9e1372067c1c3028101161da80cf008a134462340cf808a134413f8384808b0ed413a932509ba09d49948119066e002401b85c50ba215b42e985cb09d613bc2de80cf0562123415f85a304fa4dcc1848c03008a08dc32b868b026604c403c80fd0702273c5dd82e327922e1215fc11904ea15b4172828284eb046413a8c0d0ba609f4187831e84eb04645479233181907c61ff844082330ed426e8119265209fc992828116c226ec2e885c5091a0ac419e856303e209d432392752022074c12d85a905560cea13ac3fd0ba2171424682b1067a0df419b8009006e158c2e985cb09d616f420c912d070201ec9a480450cae10ec5cd868b17922e44639924b04a907c62e885c5091a13ac27682ca823309fc26e8275023212d41fe85d30be60c7419b85630ada13ac632834b0b521934296821d05020d3419e81f11a2a073c9c58419225a0a341d29237057e20ec45588070fca1c0444442bf867a0df40048037217e198c77841f18ba217141be831d066e002401b8c91105a07c45a6848900ba308439388630882221208cc27509ba17142b1856b0ba2174c27584ed0b7a123408c85a90c9a31946499421043a320c21692750ba2171424684e909d613b464881d7078a273c15f8ad915aa1aa456b41198232137213ac37d063a137419b8009070e17142b185d109d613b41ea85f3091a0fa41fe85a90c9a4d4ca1082e7267e09d4220834d0e4e063c35a81a304b6078a1f4d23524f50f562b1811925b616a208cc5d30ba2171427584ed0232123439b82cb83a2216464883c5139e239c4d682cb024d0ed659e84b4870b158c2d54237984608dc5f0437d85ee2f240768bb8867b2fcc11c8bd685632bac158433b8ba215ac19b8009006e17142b184eb09da033c2468045284241e4216869110c60b8a19bc00907a20f4c639431da71e428a172d37518190b2e27684eb19220f1415f82cb13462b4c2608bd085c72f445cb8bb0859707744d142bf8d4a01bc5ae42b1979605445c04045808a010c5c1427580122e446338c7304ea2dc2157cbad168606645bb42ad800a07a214ec01b00c604b2149c06716750a465e68c9b175909de2c685aa8017002c15f4275a4b24a6493b4273818a189a137d221193d098e17c8f2e8467173c08a94fe834f330c0d38d35036237da0d3c1a7034a345a117d333179908b61e583ad230a10fa115c58d267a509a0fcceab1ba2065473441d5a8e20fc47e7829c82774ba430040cd9b9e066c75440bf846e02fa002c31f000902ae22990cd210a22bc12780ab03ce108c3a6941e8157114c866824f115e421487084dd094221ec3ed82c318be12041dd83610a920ad47f540698b220b0c9524005800a3ccc00280cd25d60754002806903ca04cc06681c70382071423481a309fe3d4c8ba836126d618342598849046501a60ea800500d20d44793406983aa00149b5860d019a01a4870913d24ca0d844ba859d04c208bc11681f9255e223488c9427015608aa034c005019a4bac0ea800526d6033423481a306c20a341318069045e36fc0e581cd1c36356c3b986911e9219ec66c4069a64248a409989750276122c03c82af00d1098e0028f54844f16b42d583e10b160efa0eac00504c64c840ea8227037a09bc13f84fe84df09bc1318227038a06f41a3426f800a0d54793426383aa098c16380cd044e09fc07c80051ea60794267848b16b21d346898b1484c7098c113826f03823c7a137c0cd04de089c267848b03aa001423481a304e60f1c1ee8f651b8e38847ae8e5f08be2952139c4cf0916013c0f28cb884df4d8c113c0cd000a0754113822d83f209fc79341d5800a3d4c1168355019a00140ea826f04ea06f40f281e704ca133c139427584de001413a932109fd09d613781d5099e08b41aa8265019a00140f381e504e7122c3bf85ac84df075426780cd000a08b40f3846905024d8c13781bf29fa22a43c490b104ea3bdc11c8ec684df075426780cd045a0d5413981c5294a3ac4025813f05ae174c137818703ce070c0f293630502001423485ad21ca41c401e858b0e9a401c118843d0bea09d66df8f4f1e923cec5cc845f18c2180a139c0cd000a11a40d1825304673d247aa8c611ca6386c1198d5a84c700147b441f9989a3a520eac22d03aa2d940028f3283ab098c0668005045a0d5411393ef17fa094c0ea83370502094c0ea8357027e012c13284dd01f611f493f81f9096a103c04d838484c70334002822d06aa089c15a81d3000a2c1c5fe4253942a439480842338206108492b86790d1e00e43b982b11e9d08be8868e94845b))) (q (q (ReplayFast.packedGroup 6 0x894117456d9efa3dc422f8dce8ad726241bc89ac81bb12ec25f80dc8acb000c53c4095812a05da2b1c3250a990f56325907482330f5432d87ad256102ce08c80b28aa313040b985f08a970b3c0919360848f0c8c4a6402386a2008c1329175282e1ba40398247140515160b9817b1311150648288fd11ea4b748f488fe8a7f281448f4175928a05d449142f785ee0d52291d153035d0b8e03782e28a2b1304289c4bd135107260b9817b1325002600481c88467002411941d580120752115c0090455061e004818688f7002423d450d80121e4a285c00920b113de0048bfa84f3002413c44ef8012439a276c009177d13ae004935689d3002446a44ab801250ba247c0090cf90ba600482e889130024a13448780124ea206ac00901a9121600487d6887b0024829443b801241a204bc009012d10b600494be88570024966440580121432049c00901250fae0048728878b00242a5408d801202321dfc00927750e86004842a85ff002417f42a780120a9a1c2c00925510df6004848486e30024968433f80124b3a199c00923dd0afe004924e852f002419f425980121e1a12bc009202d0626004900c82ef00242ba40c98012175a059c4b5019202cc4ad8947031218bc0bb4189928e25741e291f70f2a3ef40c488e920ba236c833837c831346c43198797127625648c7894e81670e1406484b5031225a44a582bf1256095c4b4844729c623bc833890504b2161c2c78dd90c76417405983a50f561ea436487670e5a0a5c15c85a90a5a3f2428a8953231e259215fc94b12d2115412bc9c71281062606484b5057e095c0c48333232212f465143339bb218ec05983a5232221d48c7833320ce17941b88ff112050dc62bf85b111ea417430a92370f56154429686c90a8a2fe2199c3bf0afe1e8a0c4c4b501920afc12b84550666464425e8865058a24341b8893f0bf606221b8c6a90d4224f2199c8632321095e12b89210b36538c65a88e5126e419c4f988fa84af002419984bd04ae24da199c4551a8624da15fc0c90482137211bc4c1231505de09384dc82b31a8457c40c9870a032206ecac9066629aa064c4b5046e0e841f580c901ba32ec4e18afd0bbe1154570858520621eac3d487af0ece1cb432e815922fa28620acc00503121a842fd86c1163d037625a83eb01920e8465d81dd03462bf42ef845515c213248d887a90f5e1cb432e8ea900120d9c2ff906906e214b40ac40c987d60e8411b84b5085a137406480dd087a1df48d38a7281bb463c31d83a502ee419c88590310f561d9c06e82bf044253d20bbc9b5132610ec223817b10e503262348455086a10143d587a90f4e1ebc3b386df0e5a411432e84870b0a12f4a6c86c3208e42a409d8cf302ee16d40644487959e177c243917d13f5121e00281890d4217ec572931515d11016004905d0efa18cc4fd8ae90bb20d5c83484050eed10d621a853f135111560048256885b068c0b984c103ba10b40c78e3e885b0774260817308aa466c21644558012184471f8ea906821ca221ec7a7208a3f546998a7f29b229ca21dc63313990626004854b05ba18441a68188886b26d4a6c89a8885b1e2c8f68ace881b066c6784405a886168c96443eb86320e82121c539135d0626a1d824303121ee21f4caf9144a2bea1eac17310410e861d08a9509b90e8611b84dd24221e8432e879b0e5a176c2348127111e224c1d0430f9fde2a0211bc25b09ba08dc18c830f15fa2c444e1849703ba131c75b430f861e26d44de82e5088e125c2ef8a9726050c3e14883e8846f096c11b830f152a48443ca87410bfa12ec1ea43e982e60fa457a919b23d90fa68cd84aa86df0ae40ee93a306dd0f560b991ed09562bda1e7c17313050f16a8d8924877f23b4260895885330abc14c88f0876b15a42d243b18012183c31c8bc687430dac2ff860106da08f40f088b08633176c30c879b0f2a1e843968fbd0cba0c621ced44b07410bbe098813300520e72148c29105dd0e7603c839a870b193426e438182e6513c548437d917e24ea1a5c9330982238214cc29911ce12e4474433d824e187219dd51b134d0cde2ff88370c010c7626085db1f9a197a187c12715ed0c0e8d3898c85ef098416083031dfd0bbe58d84bb164d0b964de84b913850b8e56984c713490b2e59b845f16bd0afe1778b2c856305cc44142af8532255425d895c85331304263894e8523130444542759a1a06a40d68de6843333d410c8ba51a1103360668cf68483049c4a64237824e26da01ec241007908be45788a0843b102460c41498292149a10cc1a919fd036e06d82188287184441240c18bca19aa022c3cd076100260228009070e087464580c117d6050a060c0c109a608da0a1c04502862d0c13a8045045d09d60228c7f00122ddc22f82b107fe31d210ec04500120e1c15f8beb018201140048c7f07a6050c5a18c7507fe039c22087210e3e1c0c856821d25564ff45bb8083224a2eb210ec04502860874117cc3b16c2306a10ec04518fe00245bb82af08be055402285bd09d613a42c484ed155a2aac55785dd0aee185c3ce8767045e0e94a108299261a0872117c04518fe03040048c6b06ee148c23488c1142d050e02293eb16b6010463f80c118b22ddc0aa800907a6076c01b85c5187609fc1408c01079e2f6c4b08239043a330433140c1808a) (ReplayFast.packedGroup 6 0x4f5c0b28f1b1c921084934846908ea4c5c78840458042003474380eb0ad63c646048049008a0cfc9f580ef016648a420793d702ca50ec7878f1b1c92029c0358bb5057a08c43cc8f10814f003478c804500424fac2078f0f006e01240599229018a30249d0825701fa05940778e87029e15ac23484a108fe04e49ea8f110d2208c40654045809200840068f1919ba029c0228d1a814f0124010800d1d0e03ac0a7856b03c61abc856816b27fa029c78783fd27fe3c4478d84dd057a4f5c724416b801a3c640418e49008b4f5c0594021801a3a1c0758f19029e15ac6038c051b6603fc0108cdd1752078c80c86ad0d5e1acc34590ad0d061c449a683f9088a0b342f686690e5601146a780490166125423183d103e1011604080a4804336cc07f800d1d0e03ac2b58c07180a008478b8f1b008a4a2c6a881950d5a4a9c15e90190cea11cc78882cd0bda0f7c334872b08c62ed41188ef702d62df412940459e363924022846908ea3c4477b816b262d01160068f1b1d0e03ac0a7856b18121dcc348868b0e221ab40f18f09008a3c44786928923660ce4002806b018a11ea022cb3507224f42010d505001b3c540068e4902063c642678f1b1e2e06cc23783d7217600e43468691215a19ec0108db324ce011466e941d081e02249ff8396808b31740cc938680433c642678f171e3611bc0068e49020606cc01c86910cf63c540b0829d0042337462e804501e2094e2db8d4e808b0f5c0a8804308de00e434592b304621a44388844107fe3c3c5ac907f1e223c7420d85350089008678c84cf1e2e003472481031e3611bc78a81b3256e008401c86910e22504c1fe8bf704a6353a1bfc02506fe2fa21c8cd4f07fa4faa006cf19224a36cc0068f0f1e2a133c78d8f1708de0f5c1c88d4f18c206dc12487731e221a449ff871107fa2fda1c8c0f1037e400c77b400d870e44940069267099e3c62006d1251b66053478a85751812166c00684ab19ba317478c84cf1e36158478b400d9e2a166c2ba83d11a9e318421c87210e3a1c0c33a8391001a02f40db8f1a8b3710641338d4f08423c6a2bac3fd07fe53f466e439d9d020e722b5c56b1c2206b478d456b83b615ac02580b31e3115ae0af81a31e3606a484a8e48873b11f4064408b81ea400c045800505f23c22045c16701ea36cc0458e4902023c6478d84cf03d23c5478b81a3000a05541eb82e7073a04a45ab86811c2219d40e18d4f18c216da1ced2672836103c012839c81173c6460484ab1a9e03d478d8f1508423184045941d29fa0ff46d99003099e06f478b92671c2205542b0c46f0e750946128874c8aab15546ac8f47083a3d022aac5551aa6106c6aa455588422e9a13dc27b1c29112e22591bc8587164416185aa8a832bfc18789b68a6726bc29c8a448a570d9c39182b28a3332d4550450f91c626844c3948312dd0fa61f48afc86030fc42c783008933503c24c8c7682bb1584687845f02b913de5108a9289b3001426884cf091601ac28c921b04b50dc61b8866c893702cc26c4457919a008a1d3c3a70a6648da218c3510c9e40cc011426f84de1dca19ac04b2229097e8b187708417192c94e4149908a414208dc43104b5035e06b8ab90c9e052406b8ab9023620d451a411b92620b9c002899902362aec5538701156505264988a5d01ae2ae45598aa728d23be451a411b81ae2ae427b864b0d8e008c52e40d78236035c52e852b1332186c3cd87950f421b7c7f2865d0935046e08d80d70a822aec30786130aee2ad4109864d0b1a143c46282c10456097a08dca350236150455d864d01ae29742f385f7156e22644f7932b0a5a44fc3c291e6823715044b08aba81af150455d864d0b1a14ac4cc80d706b2062408d833505ba50ec0a4820b246a4ce4184d1b908ad082e06289ef10ce0c2439a820b1db21ecc1108ffd156d0cd608d85411576193419a411b8a822aec32685db01ae183c295899906720d3451a831f126208ac16684ff1df6046c9f940d78a822aec326852b1332163430780d71e660c7c91a82f90912400c81789308a8324c49d1852b1df6266229cc5e70c321e6c3ca87a10dbe3ef432e92010c6a06b41b6452b8c2613dc12d89308a4b02cc26b4523838250ea287cab914ba12bc4f744f7818613da06bc1a31262077474b94371e3d02568cb809501ad13de035893088ef4b7c81984b30b5617bc13f841688e311dc23888fc88ef11a423b854088e34c3448388f52a361e42232c40506c110c6002924508c90fee1f8858f0c1e1934180c4f721c90ac60e881d306ba034a13dc47108de3d0210eca21125a0ac4549410b8b1e10c206ec0b3021616343078c11231a09dc00489610b7241841808613096a0c342928523057e2f941f3854902ca298c30984b50c1e304494980dd04ca0874287827b07f503760c7856b1932037429c43018b1a09dc83091bf057e06ba085c6130aea02cc6089293096a15540b2922927421294291810b0a5609fc13e83008aab1554308830d00de3d522aac18f0aa915d6059939b237e184c25a8c57035e115c0c78c9d087515561b181f91941148e92a84a5257e0f9c2d244578a46315a214cf871d5606b471343c184763b2a171c58f078101be21482e3085201bc25c84c113450c060629396845f2bec5778acb1a7a29e206ec0dd060212dc2aa422588ae)) (q (ReplayFast.packedGroup 6 0x183c2c6834102ee0fcc04b82dd228a31c49c684e9058e0b240848c1325262ca424d401b8602075200cc01b00c6018400c93bd003d006600d8019003a184c0ae806300c2013c02581e909a6122c12d401f803e006c00c801d0c2605740278049009610cc4cd87fb04b60704234818d053a3da463c827f1031007e00d806300c207a400d8019003a184c0ae804f0096019412d848b09a64a4c799401b8036440c00d815d00c60184024804b00ca019c002829d10b60ad42b1401b8092012c1c8806300ca018403380190036203419281a680370e441df801d04c21fcc82e87a70cb2472c3fa943b065900662c9815d009e0124025930d0c9a10cc8308017003e006414a801b067206bc027804d1012200c3fd87f30752088476d401b809e0134024804b10b20a2415d8809054a1fca00cc01f02ba4c340278049086619348308017003a184c00d80190096062c42c82b6803f0574986804f009210cc3269061070a005e1ad8016803b036c00e801f00360064024804b0376062c42c880a8377007400f815d00d64c3416840db803a007c0ae806300c2013c02481e900d610cc98680db10f9007600f806300c2013c024801d03d210cc43e80c301b701840ae806303d2013c024804b04b6122c269899a803b036c881801f02ba013c00e804900964f742198b8f115a0d5c43e88d904b632b441484bd11920cd48fc40db803e012402583bf03a2202a00fc15d00c6018400d8019003e0124025806701b60c9c0f4818b072e12cc14e80b107360fec3fb884b109e0b2c0dd43fb82ba018403181e9077e201440087f9290609843f943bf8092012c42c43978036036c00c83270316018403181e902ba007c033864f22ba0a741cf89e709324d9a193c15d000a031419385888723012c02481d0864f0124030806300ca036c033885b009607440c6c15d009e012c26c40db82ba036c41a800481b70c9c1a780c5237a006c00c818d01b50c9e881832719490dc61eb90be864f1c8c03080190c9e11dc058910300ca018c193801b02ba04bc03081e917f90cd63d486df0f561d9c98a882f11721a8442042d191b2000c42e42898092012c14442bb8092012c0e888590ff5098613082c10b22446214ac35905290ade405880306f21fda152c22121d50a5615b842c8513074442c880282bb1f740ae804f009210cc12b87cc82bb0a2414a87eb009e007c024804b00ce133c25984330faa0a74245839b0f9a1f6425b815c85130b4414a87eb0c1a018c030804f003a01940338335054a3fac3148ef90dd218ac3f085b90f7e0a24166847126320aec3f342a5852a193c3f5428984c20a0c14482a500110cd619a83710f8a10dc168859306ba1f9c44c847086e30a541a887ea866b0b4400d80191ff6012c3db804910b10b4619a806300c2006c00c82d103d2064c4794335852a1fac3278f0485a30b449ee87b685a3012402581a3070a0b445434295809e012421987cd052a1fc41c8858520621ea439683350fb2130c1b84335866a12548f243918092012c3db8385220621621c2c06300c207a21b8c2950fe21614027804d06e21f9c294853d0fc2176c2bb918686e30a543f88063009e01941d486ef0f7610dc19283571e510b460d19102852b0184031829503d21edc3268049009606ba14ac64d253a4184238835b095e1f1212bc7811381091626484bf164d03cea1f8b9f035a069472840c78bf6165482a91fd292a09141f384a300fa258421993bf018e03cc952929306ce3cba0bcc2d302f20a5203bd0e106220dc4168929d0b324384145860f08e2444c244838507222264110891d1256095c15c80771db10e464a8896506f208321c2d33923724a4c26e43718c92438400a428ba61a0fec326918d1a71095e1b58ff31f95094e06282e10191087e296920e84370b04a8781f3050507c62078c58837b162c0dcc64f08ed05ae74a8e5303523d520a3c1dd02e252d435381b8828b387c0d28e9e81b70d3c8cf40cb86e2120c8df400d820e00340a240bd90ca4ec44ae84bf128502de15581f322d1029e0028470811707cc290402185ce0012006c48308fa0e12003cf19001a38440108f17099e4c94743800713662ea478480b71e19001e04580211e2e133c743800d1c224c946d981531e2a03ac2b58f1b03c61ab435986e70e22001c25084811e22106c3da901327a2086c78740078116008478b84cf1d0e15ac00388e68117008478b800d1c22057c2348147000f008478b84cf1e2a003470893251b66022c6a793e913663a1c075856b02a6078c35987111e36001c04480ef014e1064431929d2021001e0068e1100423c5c2678f15264a36cc0458d4f27d226cc74380eb0ad639240a981e30d5e42b40af8cdd171a001c1f183fd26460e6a053d3eb28360ff49ed8f0e81173a1c78d800d1c22057c04593f11c91022e0a98195043d00860068e1100961254059815b004206f484a402180420034708804b092a02cc0458e4919ba3c5478d800d1c22056c0538d4f01e2070c0f440a7884206d406d408b9c920034708804b092a02cc78a83d71e3630241df8d4f18c2108404381b50cfe02f2010c00d1c22012c24a80b30042022c77b4021801a38440258495016600841458045821e06f48d74021801a4c94708400d9e2a0114010800d1e320a740594045808a353c010800d1d0e) (ReplayFast.packedGroup 6 0x25b40b994ce824f277c0a389e10c5e049c238806b12da063c25d885682b351e48a48896828f051c98689ea828f05644f4814702f22774229864f219a093c8ae84d5018e4d2a0a3c17913ba05644f4864f13c6051c26080ab12d9051e0ac89e90966276c327817913ba433429689e313be3f0c189865b13ca1eb40a3417993c6271c4ef415988d24c344f5817913ca43e43ce875b0ece277c10189dd02b2163c4ed918f07e20834297825e840727ac2c287a282f34c344f589e313be271c4ee94e7041a27ac2ed82c505f6517c4e941599fd2087c16a4147a9ce2642001c00312f104de530915b147102660a3858d013227b40ac8aad0c9a04dc0bc8a5a826f0564556809913da051c110930d154e080c519834d232a50ec638835b168201244cb84bb026e382a101c147261a2a9c326809913da056455682cd21b61b4429690cd1541051e0ac8aad013227b42c18ab120621ea436f814702b22ac41018aaf0006296c3508292840702644f68ab102b22ab431987a90dbe08bc0a3c82f1465026604c8aa7028e01241018ab1097224bc002884d132d080e04c8aa7009211343048203155e051c5198159155a138c16685e10d96082c4cb4203828e28cc2f38099154e056455684e300921b3412e4147828e080c55883592329080e0a38099154e012441a9041155d051e52d91a7009202645538203155e24bc10589970976051a101c09906f22a9a04cc09914b6000c11b409982b22ab404c930d156215fc41a8aaf206248bc2ed82fb229a14b48ea8aaa813308dc519809902b22ab44cb8539155e178417d86330a5e1ea455585ef228105660ac82891562000c52d828d13da09ac10185fb1466162c04c89970a722abc16d843b05820d4481d91c325864bec3c6821a851b0a245588203146641743d4872d23ce14b412e91fd05362a82144d30d0407080c5538099132e131c426892e84bb02644cb415982b22abc11781590eb22aba117cab1000620d452d415982b208bc12e8ab10922473c52d84af13d90976024851913e6303c4f6422f845e296c1db8996845f265c0ac822f046f4c34558422f8bf601241e28443046d080e12e8ab082b32a9c02485db04ba1b1455841498bba0b3c2658cc710624bb414681570de61e0c0ff836b23ce03a429b8662813300144974049822e2bf4024809915fd045e4a3811702920d4c5224149803a29e41738005135e077494b91b6822f012457f8117045e26ba08bc04915fe007453c81a3076e2bf43258ef9128e063c18f81711c9501262b2801d928e00740248a01022e2bfc82e87a70cb2052457e90f902b1052618d801c822f00740628149237a045a00ec00504062bfc00e8afd0c96115a00ec005135e0774309836d0dea196400e8288840701241018a0082930124500814915fe251c1a68203800a26bc0ee8cc082930d4408bcafd013302649868aee8093012457f83d5022e01248fa8afe822f2bf404c8aee8093251c02489af288a0012024c0490346045c299835115f9045e02481a3128e0d3c57e829d15f2263c87c4049834618bc4a3811705ba0d140b781dd106a2bf414e83e9040605240248aee8293031430883a11baa17ec3a74117834614cc2138afc809316449e082dd018a09ac308818905823bfc98e91930092013c91680c916a20aca04cc09915fe045c4d787970f5e19741524117813211a4309825b128d02662c68469045e26bc1bc813714f2052400e818915520a5c15a8a45018a0b74a1d834d0a4e02641d88117070502661a68e1b013248d418442b5a40e43c47e542978c9a46544384149935e04dc23483590c9a0522117c9610c9a17dc94e807725d641848c6835b045d0a3616785b321b9083e19481a302e2063c734401d803a193c466401d841e2bfc00e820f15fe09943088947000a26bc326858d07d6285404a831f159645bc500420f95fa083c4a380050a65083e3178afd0c221a8457c82970bc615dc4d7828d140210ac1078aca851b46543178297051a0d9a14bc34d0d422be457f80c50c5a0a5c57e42a59df6251a14ec5650d4214ca14bd0f90f2a3ef43108a79069a502482e8a0085132bf47e58aa884a7125409d40c78776031a0c0c29d11da060447782890f3a1d6c129829727620a648c794e723fa2384475852d1e9a239214ec18111de0a243ca8fbd04a618cc4784297830223bc12988f123be0a220c0c8e50862237c0c088dd04a6456c478418186a60314306829703023bfc160859125ea122493085a900ea01c491a8d7505fe0bca14bc2532946328214ac4d1099a07b2144d1f711c9094e129930d11cd094e4728bff092e163412988ef0bca18043c290450cb2187c470843d11c6526c47442538c92163431f88e90c12239498688e7088a19242fb8bff11da177c90d83d511ba348423840198032094a130c019093507b600c852483ab00641614069803201a206ec01901b902ce00c80b2830f00640c341bb803210420d7c0190d45069e00c8cb8831b00649e741438032050a0c5c019168d05de00c842282bb00640f640db8032121204bc01905c101f600c863680cf00649d74065803241fa031c0190f71018600c8296809f00643d9404d80321ec2025c0190edd012600c877a805b0064016401f803201f200ec64d069a09dca1d9061018a16343078097003a17dc276401d8032)))) (q (q (q (ReplayFast.packedGroup 6 0x1a2c38888bd269a30c4234808080ff020c03f408f808e2e1c02c8bbd035a30fa036c07f00da00dc61680ef115230e2040d01b27fe10641fe94a102f901b603f8059177a30cc0238b8716a606ac0418b6701fe01b40408b39187230cc01b8c2d008e2e1c20793ff1862023c23a8c3e810701749eb8c3680ff01645de8c33008e2e1c5ce8103034a01fc5a9808700d901fe5ce809f00fe020c59c80ef006e0284616409f80b22ef40238b87034a040c6198037185a010c02b84e709ca194c357809f167203bc04480a1a83630e204fc1970139023e27284e30641017602e8059177901b60708037185a011c5c3804300ae139c272865300da1a3420c841d027230c4234901a80db139c27288ce80bb12540ed814a806f13942708037033a30dc1e980a307262d9c1fe8c3918660ffc59c8c59016500de04f808f177a07fc05b8b67006e1bc40848c37008e2e1c021805700ba01b45fa8235047a08e46058be318822f643a882fd248d01b60238b870086015c378803700ba08c40848c37016e2d9c0b286fd186601b45a9887b07ce3104392823b17c62f64150873480db042461b80b716ce05940478bbd0e0619bc37f86e7006e07bc61880a101ee2ce403693d7173907be27284e3040d02de01b86f1011e2ef405b8109186e1bf435786ff0d161b9c0238b870086015c27384e509c603fc328877308d2081402e81fd03de2d4c5fa8081167203dc605807d18660f7c6188207883a0eb2102c08f177a07fe0758c3283fb011c5c380b70ee611a4021805700ba07bc5fa8c2b02c64a2c5ce41ef847a05f66059419188102de0238b870086015c0d281ab173a2d4c615816317ea03a402e8235047a08e45f18c41016e2f62084c17d011f027c0478109186e117c5b381ef26c50426381866f1866042407880f516a64a1459c4109986605a404f86ff0dce00dc0238b87014230c405a8c3e81431bc40238b870086015c1ef8799046201740768bf500fa302a04fc3d11865023e37886890dfa1c7c37f8037008e2e1c02184e709ca04245b380ff011e327c32882e7000a07f45ce81ff16720204050809f16a6099c20c8439186507fe08486f10d12011c5c38b67011e327c17380051ff2059c60541fd96ce011c597816f0332021c59c8b7b16a5042637f8037008e2e1c0218b2f09ce139495b80fd021219445ce808701062d4c59c833f038e30aa0f7c2e70e0e1afc27384e1040e2f6417e8c0a833b30e42668c44808f011c02ccc3909a23112023c059173a011c0a08b67177a0674343855f05ce0c7c605419d808e30cc272870f029646fc2348481187e404c6184059808e0114948814a808f01640f6819d173a011c0f7419d918e30aa023c047010e0672023c10100b22ef40ca8033034630cc02b84e709ca02743568651008e4c7c61841efa64a2d9a0cecb53039e30aa0bec495029702cc61c40a387a6028a052c24f00c9028e27284e108be0e5204ec0eb03c5015e02b8bbd029e2e1c0a98b671816055c61b814b165e003202bcc0b00ae2d9c18f814d170e055461b8b2f018a032c02cc1c51855015e02c8b2f09ca138c02b870d013a2e1c982932108d2031417883af06fa30c204ec151186e134c622405780ae1ae499b84e709c20b9c17e820517b102161e283628047008c4b14035a40a153c22b402392ba003e1918a47001e2a04111894c801f08dc58585770c22291c0078265129a00148ec89b70f2a05cc3a0878b07d62b42007c3230132003c540802303de0b3411b8b0b0af20fb42f588530e861e743cd87a10e2e1b5c32e82eb265e07ec203809d04ca0a1415c894d03360da2007c02303de05f427a819d0e56003c5588935088e2652007c19d0e561c54011817d09ea07bc0ff81fd09e600d416785eb07da003c223920b132a097c231840301ce0f6c3f78661215a4e1c05280850e35003e1f68893129a00140bd920b014626dc20180a107b246dc376865b107a1e2c22784511662003a0bec17d033b07bc16785eb033a138430484470cd106767f287411a6625320bec1ef059e17ac86a411f897605f208ec0c725e5008e0f785eb004602642bc811d04d62c2a08ec023013207bc11b894d000a26dc540817b059e15e444788930bd60c3c0ee87550d3e4d8427c84fb033e047c08e838d071207f40ff80a109f9008e0f7825d126a00144cf87d1158e193c0ce869f1fde008c533426b8c2e1e6c39691e684bb07bc7a6875d0e5e0e3c2238995048d07be51d8a4703de3d343aa874104b907be51d8a4703de1d1c12ed433123600141e741ef8a5a13c452385e90af20e3c1f68843108e1d6c38b8fe70806482c11d80e707b2097404281ef0d721aec330866f04be029439580050e82519c4c1425d948e0e3c2bc871724160fb420180e704ba13c42f48843108e138440a857d083e42fc1008a5722f2097e223838f08ce0554231425d8af2291c1c783ed1086211c2708fc3062641ec49487470e8a196c296823b07b61c5c384879f0806482c23380e702aa198435c81ef102a15f410090f914ad080632785a483df07bc1004237906a045e08b864f2a3d045e11b8117097a12e4218864f000a25140558936846f08bc4a68005086108be1a8844a843f0fc4247420ba4524d8c05942038c9a28520bcc2bf0b55051e2ed898f223d049e4f1812713d6051c4f0847100d6) (ReplayFast.packedGroup 6 0x3d82003c00100aa036401d8f65001a38840188c4b000e12ac044833f1cbe068c6938f692836531452a4007800233bc0738f608003016401b803b1eca003471080311b8e03fc0a6805d1e4e01941188001093e42ec39c868302520b9c00393070e31001e0d1805f00a5000603282311e4e00dc02e805b0e4200ec7b2800d1c4200c46e380ff298a3da403680390d2202cc0b38f6b1ec2001c6b080f100022d640df84d8800f00ec7b280311b8e0034710824917ee502c7af40019896321419f8f6d000208f4003406d801a068c02f80530e31017e006805f1c410196793805d00763d940068e210062371c07f814d0066010c32b868b1ed200e4059805f9ed6529c0d980f11cbe2ca47ac405d8076017c7b2405b80763d9402f800d1c4200c46e3803b1eca00cc6d882311ed23c9c8dc80b2806f00ec7b2800d1c4200c46e380ff0066312401b805900ca118422e805b1ebe0f3402e86851b620494166871308b608ec86a405d8e423d8401d8f6500b63d7c1e68f6b083610fa02dc03b1eca00c46e3805900ca3da4a62800d1c424ffc1fe840f1ec233bc1eb805d1ed601b472f805b0cde1c8408684391ac21064133405b80763d940068e210062371c019805b1b6101b607f81b3284a429c01c405d80760172032c03b1eca003471080311b8e03fc780805f87ae3d8202dc23123723c9a02cc03b001a349a01dc00d1c4200c46e380ff029a312401b807f1d42012c02c803b00b640640f186ad0d5e1a2c341877307f211a422285ed059a4b8479386d328320bac11d8f6c80b7016c0328f5e80b701fc0188f6b1ec2017c01d805b00b23a84025800d1c42371c07f814d083611d459a81391ac21a449f5871125710196018807f00be0f7c03280f700fa3c9a032c03b000e08d411e82391dbe3db40458eca807701fc750804b001a38840188dc7029a00cc02180651ac23d8401d89731ed501960328f610077016403f8ea10096003471080311b8e05341e583d907a23d7c7b68f5d06f601b40f186ad0d161dcc234803a80db01fc018805f244e3da2032c05900fe3a84025800d1c4200c46e3814d0066010c9658657176e014c3458005039a1dcc8ca846900d5016603f8ea1001a38840d68f6a80a700c4625833f00bd00c67b080590062020c72f80d901e235840408f65001a38840d881031ed6349c210880f007100c6040800d1c42020c72f810300863d940a883d70062014c67792b30d163dac69381b30071014e01880591ed23d940068e2102a2020c72f810303e23d740298d61036214143488d270071014e041807300b20034625833f038e0d1c693806b02e900c67b48f6500b20584118805300ca33bc0f88f5d011e0ff40368f6d0e9a00c47af408f98b20162032c23100b2058404783fd07fe3d741778f2700ca0bf41e08f6c811f014c7b283d7001a38840418e5f020611047b58d270e4206cc0574083a24a0162039c059224a02047b2800d1c4211a402c8c4b1cbe040c7b581b300721a443888f6100e631641fe8bf71ac20cfc0e38f5880e701640408f6508d200347108e5f02063dac0d9803902a201cc7ae83d31ec21a2c0b0804319de4acc11893ec810301fc02c407380b201fc02c807319de07c426a4073801a235c2458f6b1eca11a402c81611c42312c89293ff1cbe0ff408181b300721a443888f6105fe0f5c07384390bf62fc2036c23d04763c2413e8eca80b309840b2800d1c423a847b581ad1896012c02c8469025a4f5c174802901fa397c23f934d254e3d7c3488f6910221c3c9138f611eba106c3da40599ed60984750804b02ca00347108ea1035a312c09693d705d200a407e8e5f00b23d7c15e847510224d347b48691244e3d8438780b51eb901661ef8057226900eea0c8f26801b02047b2931f00da3a8402580811eca00ec02c80731ebe3d841e5800d045a078a01dc03b00da3a847b581a303524ecc72f4059807601b45ef8058810301b4a82403b80da3a840408dc702a613742408f5f1ec211a47b5808f013a020c0d48f591cbe00ec793409d80da13749488058811f01b475080811b8e054c26e84811ebe3d8423481a3010601640e58f5881070f2c039806d1d42027486086ad07fa1b9c3da93f91eba0dd4a2b408180da13742418c4b05d100360af806d1d42312c0a98f27001a371a039c06d08323dac7b084dd083601ca036c06d038a3d62036c06d1e4d01fe2678f6880e70ef47af406da47e01cc801405d81663da202cd325176d012e0758f6080033d8467780e702ce03e40008f6d04a2062c0bb8f5f1eba3d941ff8031a4a23daa000c7051ec233bc073804b049a000476580591eca484c91f8e20800333bc7b0804b049a00c4036800080631c14338867b1ec233bc073804b078e059c7af803107c63d741ff8377072613c41148dc7284a0172018cf5f049a00c46e3806d85fa459a018cf651ec233bc073803102aa02fc76f81f3053e3d6202ece5f00ba3cfc0d181bf27ea358202ec419083a099c6b040018e0a19c40738dc707be0f747b28f5d07fe00040544059878e0f7c1f18f5f1eba0ddc1ff94ae808f147c1d04037806e30b459784e300ba30dc1f18047006606845b3816505d2015e2fd84a4808f30cc02c8bbd01d6017461b8037185a011c5c3805709ca01b459c808f187e01fc5b380ff0336078c35686b30dce)) (q (ReplayFast.packedGroup 6 0x384a073c1b3036a347a02fc141021e487c02f40e59c9e30a47a840e1820e0e7498240dd82e205ec12140d995322c1452981710a95035e1dd80c729da10cc24592c703d9016e02d80d70b1e06e206bc05b09660014327807d138e52ec4be405b800a035c18c898100b626a206bc00507e2035c06c802f208227cc4c5843b12e1036600289bd032211544c940d7800a463c06b8981139a17842bf863b074a188c296881717f1035e1f88005005e48444f980d712f210ec4b540d78f4219743cd872d1f8a479c24a852d03da076c695837281ab0d7c322400782ce001a067c30d052a2072064c005010102fe05f816709a233a2010c26f00422cfa05fc16719cd02de86382a301a902ae00291b31e0a063a050c0b70156028400294050d62001c79f8cd30b5a434440d854903aa3fac7998365236645d205bc13301560014a0286b100ce001c27f800116ca3cca05ac42106e102be0d88d7a815713440038f2f000a134405094050d62019c00380ab02664f92055c00509a2468c79240a18c9a0282054cd2f036e37b2051d18d21c20fda050c0051e7e09da04fc4d11999001e0028006813b12c42cb409785220b944e8408382ae4b2a037c1a70b4d01464dc808300de163c2d585a50532025c5888431037207d41b180511506063c06b81711101025e041806f0b1e0a644dc8b1306de16aa047d09721f1022e06e84da8107020c06b89b90c9e0a440a3829881072c4c037829507e2207421d84ac8103244c041890d0102246c4e3890e81130eec0638433091600dc05940838102020c14a89131236163c044891909661694487890b0a5a022c48884b9112e0c4c3a2832f1229022e0418089123212cc485890f01020a54489891b29d602ac0c040898116245404486a9122d022e04589110bb6020404182951236539c86689170a5a0bea045c9130102410448d40838106183448c808f0116242a047d081010618343088571012e0d5423882c1011d025e041861112124204816860d0ae216ec16b89190102246c047827d10a200042bb85a30a122452047c3871232163c2d482830a5a140c29d89148107163c040891b01062464045890b07e20ccc23885870f46243a045c57b0102246c2ed80890c2a245a041c58f08a6156c32781b922ba09fc0414089921e020448d89132082530c48881812a0e031c21781af03d9020e9718ac512150206326808080ef3fb42fb80768103020498689110fc64a748c6890908e2245c03b88cb12190206489860f261a0204486918d0036242c0c08911226e243a040c90f03024c3448884bb29221d14399930d08f2244203fc64d0b5501f61398005022e01242a28a7080e309cc00283fd0c560d4403f807100fa53f49c180490a8a393a03ec07d1d7501c6315807f050209fc3068273000a0cfc038807d07fa45740408da51a823a1445b8e7b0242048c02080df0472020c756921709bd020e1c7838b0411020603f807107fa09cc002915d280a14c47da407f8c560d441398005031e3144038c3fd04e64d8c038407d87fa09cc0ed807d00e34d6c099813100e2332203ec62b06a209cc002818f29a901ce03980df022501ce6a580e5192d01b62c8821a80d704d413d40658c1e08aa02fc3152891014e2df805280bb178493540178622005a02dc4bd05d9010e0068c34807705dc26a40319efe389c7bc8e6912be3e1a013c4c1145d00360068031004e314c19f4027804e010c00280370062098c4484027801a010c01881d300760a04766808901de11a413f8f0b1c46314c00291952756031417381a303ca016c02e80c90bf6009c1318c651b9a4c443b98ee10d261afc8f84027804e4e34096823f064a319202ec46918a6014c0318dcd03d61dcc34d876080b717242ea8097092601661bd837e80873d5c018c00d27d60224077805d000a071c0e7943b00b60d84006805d038e001415182a900620a0c63b82fd1e4900c6006805900ba071c9f581cf00be102c15182ab000a0a0402180311c0206546c482f91c2d00c600282e700623a147568eb51cf60f4407684c5029a3a4417c8da48063065400282e7006247c46d582f91d8900c635b868b0061010e75f8ed51c1239fc7728ee9047203a4021814f030a1a44018c03108d2095202fc00d00ba071c0028c3d189e0be460e405d9ffe0cfa025c38100950166006808901de4fac5d7833f038e073c02c805b85160ac202cc00d175e0cfc0e38e3d039e37b40a78043000a50ec0d193eb06c23f74155840b1c8e31b4721938d1cd606ec736823501fa06140188691285100c602e805a801b00340188059000a017c72d4059801a0a3c02c405f85f2393a018c00d0062305c5b0803128590176188811a80b7005c08d4031806200340788161094d01562e185cd091900c6018800d00aa031402c80f102c2016c8e680cf1c3a010c081805d05e20bf480184d3034601ac7b1846902a204e496c86910d16340c95b8509249a4dc49248029073e08c478188611c1e20cc67d405d9e4a016e006826300a9016600680552a32305a02ac055063e50b202ac055001900c60068c690062015417c8f5280ab058407882ac80a7171c17f404b8392270a01dc005287601aa006c00d199500de07881c314f900364f381c713ce03c480193e4800f491c0f440018002001c0258ea0800f00040038d6101c2) (ReplayFast.packedGroup 6 0x20a06ac1db03d9024e04980bb04060d7a049c92d0302249408994c3124101fe03f828b123d01fe3268a150b1a01fc986873d0c1e106404980010832193430784ef07e64ab44cd40cfa31e1902045c35f0175013606280ca80370ce400040078bee193405d835b0bf2001c307804d003601bc26d404d81760d6c32685f9000e022c13091bf0bee2f94026806b063e1d5c2aa811880d71934077404d975609da003c0bb06b617e431e864d000e17dc3589405009a46e491185ab016e0b8c1e1806a809b01342d540078c9a41d430785f90bee193414b835b0c7a001c0c480951f76033c4cd89f4819f17e4326829706b6001c307863d0bee02540c48fbb019e03546a48ee71dd610944d181b71db24be470640d59336088456b40cf8ab21c2ca8640078c1e17e42fb864d052e18f41ad933d04b2001a047c64d20e901760ed80d500ba023c4b140c18c22087c067405d98c61a841234047808e157416080d6808f1844023842b00ba030206bd47701ae258a023c0d5126a15ec02392f502aa0d3436b80810f364762023c2c10b2218442028157010203141a6943b251a121c023855c82af035449a857b0b22179c235405d8582259c271826501aa18143b18769208a196436a86e302b2257402e8d2d0686068c1ab816f069a41b441c8081042e179c16686db0ef20c5c226802080bb18443b486e30ec61b54160859102ae543c19f8eff21ae0d340fd805d010105663b486e30ec61b5416080d502aa055e10b8ff721a64c741a6808082ab4bd48d6834d03f6204c04040c1858216444b389430b02055c0aa87652a1e48b477f834d01020b3406a894309c6257405e80c11299055e160826506ae41b40aac2171606145a06bc52d01aa178c2884035806a035a0a8c5fd138a077404c80011d5646cc72084f7069a3f4204cc09924221e8432e89ab000a333c0a7c5232329053671587491c5102be73980af1c61052e1f0851c828b0d8c21d8366813b09d40a28e5c8007000c04e40f7800603da04bc003012d012e001804a8293000c17b414780062a1209cc003086904de001825a826b000c16f413380063342098c00318c904b60018b648253000c41141258006209a091c003143104760018a228237000c4de4119800626a208bc00312b5044e001892a821b000c4b2410980062502083c0031385041600189b481ff000c50340d98006274206ac00312d1031e00189cc8157000c4fd40a38006289a04cc003164d0226001898080fb000c4ce407b8006272203cc003143d01d6001835480e3221c7bd406f800612d2032c0c703d9018673982951cdd016e00683aa80a318bc0284035823a41541dd8224804f163c3268a1501a9008e00183550001007e1b18890802b162c00f854300dd003e062919500c250ea001c003261a003c03d807900ea009c01180030c9e1634830820107ce1d3405981e926ca3be402d400f8006193c007859927be00540bc80a2802b0054001400f8c9e000c013875909661634830803500ca05e4007822f00050196001864f0b1a16ac3ac83c30046183494e87e3012614fc77c831f0aa9016e1ad831f00d605d2013c027000500d6001864f00c9009e082858880470c6c002864f000616340dc806520c21d640bc8035001f0d7c86b82c10e7d001e13890cc80070c6c001800f0046001c01380810c9e40cc8b5915b06a207da013c4470232016a003c0230966003c18d80070c9e045c03e80268047154c007831b0006001c1a880230132009c00283ed0aa21ffc4bf89890ffa05244d84027810224844a487cf0fa60522011c3510046009c18d80810006003c003864f22b6271c0ac81f7124e247c0ba86270af20e3c0448ac2804f000c011831b06a2003c327800500e2063c10594eb138e28541b2850f194e444c286402386a2003c18d8007026e008c18d8005001e000c0138a29066225ea013c00f00061c048ad80268047020448e87c70f960522007c31b0006001c055800f004600144e581dd01b102ae18d80fe804f0c6c002800300b62612001c64f0156115c0038003206612cc20b8a15037206f413f8365281e16b41f293cd1e65000e083864f142a193c77c820b009202ac22b802706ca04240918003279504261b28dd0820f193c05584571df2001c0138071020d009e013895c820f21a455e8ac1146e21ac0a48a5e8077136c669803b1a2502ae0558ccf015620d4002895c8157001c32780ab106a00144ab8049119a0d4413291751266505c18f838f07463cea013c027122502ae18d80ab0092456c06440ab8636001449240078636042432780070102285423885870bc23304372813a804f01248ad8924800f193c8ae8feb01560014083820b142a0d947f581f9000e5372001c0050006083c0138f868213193c91e915d041612cc2f7875f020e2854084804914a22a4c4ae844914350426084800501922534496896708e2111c271860a8213063c10e83650212253404c8a470a822c245408a09136e0fb434f82cf03ba067c731840129dd04260848081065628c2084c109125a24d413681808213048c6c7939d1c72001c05941078c9e0d447f540ff864608da028c1a3098e130402840f9897e130424e40f781ee0914570851515d903de4e1851313a103be1a6800081db3a8c2068dc881d70114948826080d701ac70a8e1908da))) (q (q (ReplayFast.packedGroup 6 0x7a40b480370916011c19f80bf051e013c0d98e271b1602dc0cc90d1054e02f2028c05f009e009c157805102e60542027c00f00ee00d40278141280a056c358806700c9013e0308027009e02ba032c09f10dd018601a8a7b004e039401a8a7b09a23d5202fc06100be00d435891b91ca5017e01a801d14f6020a00ec027003a013e14a807e803b00d40239223235e044401780c506fa19340138433017a03e407b801d0131011e7ff8c55006a009c5d181b503662e2c01b8b54806b009c01a86110c1e0d8c5e14035805e00d426b8035008d013664e8414808f031401380cb185d00d614a802718ae0134059402f8046003e017800f063e00d4799402f801e0c7c0179321008e009c02f828f009e03ca02fc047004e003c0179321063e01d43ab812b02c20284040807b01ae2dba023c00f005e0c7c03a8329034600141ab8065008e017c0ed81c102c204bc07e806b000a330406b406b9ca6356c043806a80bf011c1ab8065001e0014017932103a223dc03c8260808f0d5c032800f000a032401781c700da48a4130402f80be00bc023835700fa073c0e3808500ca003c18f82650c2202240478e1b1d2a142c941901119d1023e2b3800f063e18440448e1b1d2a00ec2d59283001233a2044c00f063e2dfc03a81a306520a5406b905d0f5e197404786ad01123302047c68b0d2e060c25c8bc51c2d02260f1912b06d50216007831f010901f6023805f00ea00bc007831f0652068c042807d1ab60a546ab40859ca6020e14a8e4e80fb021c03e82951e8a037433b869902fe04046de407d810e36fc080806b82fe1a7433d80dd1e91011e013800f00be020403a806b06ce011c03dc4c10a72045a017c02f039a013a017c00f025a017c01781c106ae019402f800100f3003c040806d81ae161c0f685e104a500be007812d00d60d9c03d8295058201b4391802e80bf003c0028027063e184402f829500f605ac27f8079067e2dba03dc027001e0c7c03a804f01d6356c0db8e1a80bf003c0028027063e01d403d8d57036e385c03c805f27dd01ee0078005063e184419f804f27c901d603a8295001e0c7c7a84075801e547a035c00f0c221634061808f0106193406c8095004e11c418f8081184a356c05c8109127224ec2ed86cc809f0ce4308833f01a900d6007829501c500be1328287263a16a4125800f042a51dc017834902863f1c91685570a562834032402fa63a16a4125800f042a51dc280802f06ae073403289bf141900be13282870c220cfc4df852a801f0994308943b069a3acc077806b050e4c748c9800f006a0cfc03a81890b52013c01780850a3e155a03ac265069a1c8c7594035869a01ac98e8211006a50ea035c34d28760b1c160802f006b033c94993d70a9900be132834d1d6601ac1b340158432074c013401380260052011c093031e01d4000802f0126009c0119321013900be0118077052a31da011c02300ea3d9c03b8093004e00d4017807982b6028201ac02300ee024c01a8ba11a520cfc03c816109a2116203cc0351a5203c404981e8806b01dc0498027036602840ad81611a322e2419f8666805f06d40db8de6804f02a4082802f02360344013402f81ce00d401780c10272041a01ac10500f201ec017807d020e0c1401a8138804f009c01786350c66025c07b8035806a031a03cc0e70d4202240c080790dae48640824079805e1bdc3d4836b0c660ae4a3b80c680cb02a403280c3026e11c2032c0a705ba124430881230146031407481db00f2047403280ff138e02aa03cc471014603a40ef81e103b611a409481250c6648c43d487a70f5e01e439690450cba0dac15c810d015612f41f794d9074e12a42d78336821b163c0f685a9197e128c23d85470fb503a66ea836d097a1bcc0558fbd006a18cc08e408b852a16aa041c083011501b6134806c81cf04cc01740dd836a230a010c1a30041014e2e6805281b3193483540d582c627e2041c64d010501264cd8048809706bc2508136809304f40b6402f81b2009e0038049004e00ba024c181261a046c3268107031e012c25b8e72805f02a408c401d805e0c7435e801c805f01dc06a80dd009247dc3d0865d1df618bc073802f0605039e4f98a15024d037606a818f00ee18bc0258e7100de012c0c78bb31cd20d9421580f71ce50126024802f063a262206ac62f052a063c03b836301aa01242a28e6481ab01dc0c7862f052a0d8c06a91f70f2a39940068fbd01ba417484d812681ab012c73240cf829e07b2054c5db24221e8432e879b0e5a18041b6849501a9005e05d864d261a1f8c00b8076800f001c4b04093800a01da041c0071fd901fe36780e7015101de041809300fe01dc0848117019e0fbc0748181023e1d1436f82d3107d03a632680bb06ba03a203bc10d0302020c3268076821b020c0d1802681d3463423888cb0219035e32682408127020c04980cfa61a05d2049c37900fd020e8d3807f8126020c496807f123a044c2ed8fcb0f2a3ef449290af02ea00d419d4093810624b403f891d0226247c82589248107024c08985db0c9a463403b820d0046247c2c092eb02ea0ea4311852d0a5e520203fc07f125a24940898083123e418c49040838106083403f892d0226033c490408380fe24b42bf80930346044c2ed87c30f820bec09d93a307b614d41b5836d01d2) (ReplayFast.packedGroup 5 0x1c01c943b00120a5450a8001006e0d8401290e501f6089c0244009803a004401c943b000e0024006802906c207149968557142a134c02a848b0aba22548394029807250ec003800b001a000c7ab8ccb1f02358c6e6827f0502010401981211e163b3406f82391f0a134c7bd80b51eed009601780072876009400e801100520a540378a1507720142014c025005250ec01580070012002c63b89e7060e013c2c88c4f001a036c50a8187067a1e040294025803a50ec01280070016079c01e80b100860a5450a8361194d010e008803d03ce0094058800d001621bc015802900862404a1d800700b500f60f38011287600ac0148007077200f40c68059001a095c02dc87900a702a40a3403d83ca0a5401e840f0732069c056403d80220ee40f38025052a2854069943b000e0d84015803d099e002c001806303ca1fb42b683b3034e359409e816d08423de2028c6eb0031013e005836111210136005932d003209fc37c4039800a007200cc00b06c221fa004c009000e15cc2b8800f08c900262b985690ae2002c00482951eae09e46654009801600247ab85730ad215c413c8c50801315cc2b485710016022c00483b5003a21fc0f281e7014a0132005c019003a0044003800b264a0002005c00b003a00e4059814f00090136209806e8073003c005801d099e4c940e98019000e0d82018c8791a4a051a00cc00b052a2852005c031001631640188161000e00e409b8053000a0134269804f0ade0fcc1f883f50032053c992848b0002052c2ae404f8062013426980310072001c09b8005264a01540a78405000101360188039000e04dc002800b01ea058401d815d0b224c940a78000807300c41e4800a806300c4013814100b500c6992803480170074002800b182e0bd45a2800d018a074407081ec8017003400282e7034605840f38031007201cc6ae8f031e4a0bf492483250ea63b241188a0d001500e6018816126e23c92018c007000a0be4018814f06c23cba018c031000900061b08000800702a40014035801a0742018d49f0291005e5b985070b59001e00b8007002b063c00e4001802a00d400e84cf09a2068c2348e691c4e3dfc0188f79020600e4346806f215a0ff40008dd108be20ac7b9840f19f10006268800116c23cca023c00f00ed00d601a802703b2003c0068076806b068c00ec04f008e0074023802700be013c0d981b5006a013479f815b1a450136023805f004e013c0da8d6504ee003c1b14047808e02ec32680b704ed011e01a80f103d205a401b8047067e017c013804f036601442458061052a01349ff800d029a0d2c02e4061804e017c028803501e2)) (q (ReplayFast.packedGroup 4 0xa5400a8137038207940f3848b000601c48508b590426151c2844009800200140228015038207940f381bf002604dc234848b1ba23dfc713802108be3e147b9806f0812042c8034005800e00040048295000a009c07584290012001400082952366002c0b18cd30289002e0048005052a00040758aa5004d001600482950002001400d80050012004414a9085016612840348360800b0024008800b052a02cc002800127ae321c0eb810f08fa0f14a3a902e8017000400480b327ae024414a80050022421425081cd232a064c08a801716fa21ec2d6808b007e146c29690e5092a033461380ed083600c2004c00100124f5c26b4009801e00040c784db0022135c25084a3000200fc01181a7001616a41198009182a0c2c5e78b79026231ba005c5910b1e162c2cf8361191e3a9c7bb8f831eea3c2c7c08dcd02a608f420d80330f4900260d38023018a00042d4823309d63054283805705b2084c9a540018016001c012803928760004004829518ee279c02785910aba0034008803509ae04fc60a8135189e0234016400d80120a5401c80012876001c005801e8013285401c80012876001c00c804d06c24394a7b801c800300e4a1d8025000e007400881e503ce002414a8013142a000401b813f001a1c2c9c6802d013601ba006c01d0022) (q (ReplayFast.packedGroup 1 0xc0008169258a011401184d3099e005401d803f03ce0044025810b27ae005c2e485d50926004c6474003800200148928001000a011401180c50012) (ReplayFast.packedGroup 0 0x11c0078007000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29805 : (runProg 6 (evenMask 217) (s29805,get4 s29805 0) p29805).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4483 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 61] [2] 0 0 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6153 := (m.poolC false [9, 45] [48] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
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
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h27 h30 h31 h32 h46 h60 h64 h78 h86 h91 h96 h104 h106 h109 h111 h112 h120 h124
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u28 := (R u60 (R u32 (R u27 Z1401 27) 32) 60)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u118 := (R u120 (R u117 (R u86 Z2783 86) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s29805 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4084 u106 106),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z885 u22 22),(R (R Z5269 u106 106) u109 109),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1940,(R Z6478 u46 46),Z1940,Z1940⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R Z7198 u46 46),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4558 u106 106) u109 109),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u86 Z1119 86),(R Z5550 u106 106),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z2224,(R Z6678 u111 111),Z2224,Z2224⟩,⟨Z3412,(R Z7424 u30 30),Z3412,Z3412⟩⟩,⟨⟨(R u1 Z392 1),(R Z4778 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1330,(R Z5774 u106 106),Z1330,Z1330⟩,⟨Z2601,(R (R Z6882 u64 64) u111 111),Z2601,Z2601⟩,⟨Z3633,(R Z7647 u30 30),Z3633,Z3633⟩⟩,⟨⟨Z621,Z4950,Z621,Z621⟩,⟨(R u65 Z1700 65),Z6174,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2818 53),Z7038,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3854,(R (R (R Z7791 u31 31) u46 46) u111 111),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4234,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z935 27),Z5302,(R u27 Z935 27),(R u27 Z935 27)⟩,⟨Z1986,(R (R Z6522 u28 28) u111 111),Z1986,Z1986⟩,⟨Z3196,(R (R Z7256 u30 30) u64 64),Z3196,Z3196⟩⟩,⟨⟨Z237,Z4613,Z237,Z237⟩,⟨Z1161,(R Z5653 u106 106),Z1161,Z1161⟩,⟨(R u112 Z2273 112),(R Z6737 u28 28),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3452,(R (R Z7452 u30 30) u64 64),Z3452,Z3452⟩⟩,⟨⟨Z453,(R (R Z4816 u78 78) u106 106),Z453,Z453⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z5827 u109 109),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2649,(R Z6914 u111 111),Z2649,Z2649⟩,⟨Z3691,(R (R Z7689 u28 28) u30 30),Z3691,Z3691⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5002 u106 106),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1763 u106 106),(R Z6256 u30 30),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u120 Z2894 120),(R Z7073 u31 31),(R u120 Z2894 120),(R u120 Z2894 120)⟩,⟨Z3879,(R (R Z7827 u46 46) u111 111),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4308,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),Z5371,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6561 u30 30),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨Z3259,(R Z7306 u64 64),Z3259,Z3259⟩⟩,⟨⟨Z306,Z4692,Z306,Z306⟩,⟨(R u120 (R u86 Z1212 86) 120),(R Z5686 u109 109),(R u120 (R u86 Z1212 86) 120),(R u120 (R u86 Z1212 86) 120)⟩,⟨Z2417,(R Z6776 u111 111),Z2417,Z2417⟩,⟨Z3501,(R Z7502 u30 30),Z3501,Z3501⟩⟩,⟨⟨(R Z540 u91 91),(R Z4857 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1487,Z6010,Z1487,Z1487⟩,⟨(R u120 Z2698 120),(R Z6942 u46 46),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3733,(R (R Z7715 u28 28) u111 111),Z3733,Z3733⟩⟩,⟨⟨Z734,(R Z5031 u109 109),Z734,Z734⟩,⟨Z1815,(R Z6314 u31 31),Z1815,Z1815⟩,⟨(R u121 Z2934 121),(R (R Z7128 u30 30) u31 31),(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R Z3993 u78 78)⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4420,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u86 Z1053 86) 117),Z5526,(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z2152,(R Z6618 u111 111),Z2152,Z2152⟩,⟨Z3351,(R Z7362 u31 31),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z341 4),(R Z4739 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1271 121),(R Z5730 u109 109),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6830 u28 28) u31 31),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3577,(R (R Z7601 u31 31) u46 46),Z3577,Z3577⟩⟩,⟨⟨(R u68 Z583 68),(R Z4892 u78 78),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R (R Z1601 u91 91) u96 96),Z6106,(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨(R u53 Z2736 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3784,(R (R (R Z7758 u30 30) u64 64) u104 104),Z3784,Z3784⟩⟩,⟨⟨(R u32 Z772 32),Z5226,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u68 Z1854 68),(R Z6406 u28 28),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u60 (R u57 Z2950 57) 60),(R Z7172 u64 64),(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩,(R Z4028 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4104,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z890 u22 22),(R Z5276 u106 106),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨Z1955,(R Z6492 u64 64),Z1955,Z1955⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7223 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4571 u106 106),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R u86 Z1127 86) u118 118),Z5557,(R (R u86 Z1127 86) u118 118),(R (R u86 Z1127 86) u118 118)⟩,⟨(R Z2236 u111 111),(R (R Z6690 u46 46) u111 111),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3420,(R (R Z7434 u28 28) u30 30),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z418 65),(R Z4785 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1336,(R Z5782 u106 106),Z1336,Z1336⟩,⟨(R Z2608 u118 118),Z6886,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3641,(R (R Z7651 u30 30) u64 64),Z3641,Z3641⟩⟩,⟨⟨Z639,(R Z4969 u106 106),Z639,Z639⟩,⟨Z1718,(R Z6196 u30 30),Z1718,Z1718⟩,⟨(R u53 Z2822 53),(R Z7049 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3861,(R Z7797 u104 104),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4248,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z966,Z5328,Z966,Z966⟩,⟨Z2016,(R (R Z6531 u28 28) u64 64),Z2016,Z2016⟩,⟨(R Z3206 u118 118),(R Z7268 u46 46),(R Z3206 u118 118),(R Z3206 u118 118)⟩⟩,⟨⟨(R Z251 u22 22),(R Z4629 u109 109),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨Z1169,(R (R Z5664 u106 106) u109 109),Z1169,Z1169⟩,⟨(R Z2316 u46 46),Z6743,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3465,(R (R Z7458 u31 31) u111 111),Z3465,Z3465⟩⟩,⟨⟨Z464,(R Z4821 u78 78),Z464,Z464⟩,⟨Z1447,Z5856,Z1447,Z1447⟩,⟨Z2662,(R Z6922 u30 30),Z2662,Z2662⟩,⟨Z3697,(R (R Z7698 u28 28) u31 31),Z3697,Z3697⟩⟩,⟨⟨Z709,Z5010,Z709,Z709⟩,⟨Z1782,(R Z6270 u104 104),Z1782,Z1782⟩,⟨(R u120 (R (R Z2908 u104 104) u118 118) 120),Z7087,(R u120 (R (R Z2908 u104 104) u118 118) 120),(R u120 (R (R Z2908 u104 104) u118 118) 120)⟩,⟨Z3883,(R (R Z7834 u104 104) u111 111),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4378,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R Z5382 u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2091 57),(R (R Z6567 u30 30) u64 64),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u120 Z3292 120),(R Z7342 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨Z321,Z4704,Z321,Z321⟩,⟨(R u120 (R u86 Z1224 86) 120),(R Z5708 u106 106),(R u120 (R u86 Z1224 86) 120),(R u120 (R u86 Z1224 86) 120)⟩,⟨Z2421,(R Z6784 u31 31),Z2421,Z2421⟩,⟨Z3540,(R (R Z7527 u30 30) u46 46),Z3540,Z3540⟩⟩,⟨⟨(R Z545 u91 91),(R (R Z4862 u78 78) u106 106),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1498,(R Z6026 u64 64),Z1498,Z1498⟩,⟨(R Z2716 u124 124),(R Z6970 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,⟨Z3739,(R (R (R Z7722 u28 28) u64 64) u104 104),Z3739,Z3739⟩⟩,⟨⟨Z742,Z5045,Z742,Z742⟩,⟨(R u4 Z1822 4),(R Z6326 u104 104),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u121 Z2938 121),(R Z7138 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R Z4002 u78 78)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4481 u109 109),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1062 117),(R Z5532 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2189,Z6634,Z2189,Z2189⟩,⟨Z3357,(R (R Z7369 u31 31) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4743 u78 78) u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1296,Z5745,Z1296,Z1296⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6838 u28 28) u64 64),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3593,(R (R Z7619 u46 46) u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u68 Z590 68),(R Z4903 u78 78),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R Z6130 u30 30),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32),(R u32 (R (R (R Z1627 u28 28) u30 30) u31 31) 32)⟩,⟨(R u117 Z2745 117),(R Z7010 u104 104),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3792,(R (R (R Z7765 u30 30) u46 46) u64 64),Z3792,Z3792⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5233,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R Z1865 u104 104),Z6418,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z2954 57),(R Z7179 u31 31),(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4042 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4190,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z901 86),Z5283,(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z6498 u28 28) u31 31),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7237 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4586 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1135,(R Z5564 u109 109),Z1135,Z1135⟩,⟨(R Z2240 u111 111),Z6716,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3427,(R (R Z7440 u28 28) u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u65 Z427 65),(R Z4790 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1340,(R Z5794 u109 109),Z1340,Z1340⟩,⟨Z2613,Z6901,Z2613,Z2613⟩,⟨Z3647,(R Z7672 u64 64),Z3647,Z3647⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4974,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1734,(R Z6210 u104 104),Z1734,Z1734⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z7058 u30 30),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨Z3866,(R Z7806 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4270,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,Z5339,Z970,Z970⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6541 u30 30),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R Z7291 u64 64) u111 111),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4647 u109 109),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1177,(R Z5671 u106 106),Z1177,Z1177⟩,⟨Z2321,Z6752,Z2321,Z2321⟩,⟨Z3471,Z7469,Z3471,Z3471⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R Z4840 u78 78),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R (R Z1471 u30 30) u31 31),Z5958,(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2670,(R Z6929 u111 111),Z2670,Z2670⟩,⟨Z3718,(R (R (R Z7702 u28 28) u31 31) u111 111),Z3718,Z3718⟩⟩,⟨⟨Z716,(R Z5015 u106 106),Z716,Z716⟩,⟨Z1790,(R Z6282 u111 111),Z1790,Z1790⟩,⟨(R u57 Z2918 57),(R Z7108 u30 30),(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3919,(R (R (R Z7839 u46 46) u64 64) u104 104),Z3919,Z3919⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4390 u109 109),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u68 Z1016 68),(R Z5396 u109 109),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u57 Z2102 57),(R (R Z6586 u31 31) u46 46),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3317,(R (R Z7350 u28 28) u111 111),Z3317,Z3317⟩⟩,⟨⟨Z329,Z4708,Z329,Z329⟩,⟨(R u57 Z1245 57),(R Z5716 u106 106),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u112 Z2496 112),(R Z6790 u111 111),(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3550,(R Z7567 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u4 Z555 4),(R Z4871 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u86 Z1535 86),(R Z6058 u28 28),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u53 Z2725 53),(R (R Z6983 u28 28) u31 31),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3756,(R (R (R Z7727 u28 28) u46 46) u111 111),Z3756,Z3756⟩⟩,⟨⟨(R Z753 u111 111),Z5056,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨(R u4 Z1831 4),(R Z6338 u111 111),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 Z2942 121),(R (R Z7144 u31 31) u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4010 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4513 u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u86 Z1103 86),Z5537,(R u86 Z1103 86),(R u86 Z1103 86)⟩,⟨Z2198,(R Z6650 u64 64),Z2198,Z2198⟩,⟨Z3376,(R (R Z7394 u46 46) u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u68 Z365 68),(R Z4750 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1317,(R Z5755 u106 106),Z1317,Z1317⟩,⟨Z2560,(R Z6849 u31 31),Z2560,Z2560⟩,⟨Z3613,(R (R Z7637 u28 28) u104 104),Z3613,Z3613⟩⟩,⟨⟨Z602,Z4928,Z602,Z602⟩,⟨(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R Z6146 u104 104),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64),(R (R u32 (R (R Z1631 u28 28) u31 31) 32) u64 64)⟩,⟨(R u117 Z2750 117),(R (R Z7023 u46 46) u104 104),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3809,(R (R Z7773 u31 31) u111 111),Z3809,Z3809⟩⟩,⟨⟨(R u1 Z819 1),Z5256,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u117 Z1900 117),(R Z6446 u64 64),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2979 121),(R Z7187 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩,(R Z4048 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4214 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z922 27),(R Z5290 u109 109),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨Z1977,(R Z6514 u28 28),Z1977,Z1977⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R Z7245 u28 28) u111 111),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4591 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1154 u31 31),Z5576,(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u60 Z2252 60),(R Z6722 u31 31),(R u60 Z2252 60),(R u60 Z2252 60)⟩,⟨Z3443,(R (R Z7447 u30 30) u104 104),Z3443,Z3443⟩⟩,⟨⟨Z436,(R Z4797 u78 78),Z436,Z436⟩,⟨(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),Z5809,(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1366 27) u28 28) u31 31) u59 59)⟩,⟨(R Z2639 u59 59),(R Z6907 u30 30),(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3677,(R (R Z7684 u46 46) u64 64),Z3677,Z3677⟩⟩,⟨⟨Z657,Z4993,Z657,Z657⟩,⟨Z1739,Z6234,Z1739,Z1739⟩,⟨(R u117 Z2846 117),(R Z7065 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3875,(R Z7817 u64 64),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4294,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z982 4),Z5357,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z2052 u48 48),(R (R Z6553 u30 30) u46 46),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3244,Z7299,Z3244,Z3244⟩⟩,⟨⟨Z301,Z4688,Z301,Z301⟩,⟨Z1182,Z5678,Z1182,Z1182⟩,⟨Z2413,(R Z6769 u30 30),Z2413,Z2413⟩,⟨Z3489,(R (R Z7483 u46 46) u111 111),Z3489,Z3489⟩⟩,⟨⟨Z515,(R Z4850 u78 78),Z515,Z515⟩,⟨Z1476,(R Z5989 u30 30),Z1476,Z1476⟩,⟨(R u60 Z2681 60),(R Z6937 u31 31),(R u60 Z2681 60),(R u60 Z2681 60)⟩,⟨Z3726,(R Z7710 u28 28),Z3726,Z3726⟩⟩,⟨⟨(R Z728 u31 31),(R Z5021 u109 109),(R Z728 u31 31),(R Z728 u31 31)⟩,⟨Z1802,Z6302,Z1802,Z1802⟩,⟨(R u121 Z2930 121),(R (R Z7122 u28 28) u104 104),(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z3982 u78 78),(R (R Z7852 u64 64) u111 111),(R Z3982 u78 78),(R Z3982 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4404,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),Z5521,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R (R Z2131 u106 106) u109 109),Z6602,(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3331,(R Z7357 u30 30),Z3331,Z3331⟩⟩,⟨⟨Z334,Z4732,Z334,Z334⟩,⟨(R u57 Z1253 57),Z5723,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6819 u30 30),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3570,(R (R Z7587 u28 28) u64 64),Z3570,Z3570⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4878 u78 78) u109 109),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1594,(R Z6078 u104 104),Z1594,Z1594⟩,⟨(R u53 Z2731 53),(R (R Z6989 u28 28) u111 111),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3778,(R (R (R Z7740 u30 30) u31 31) u64 64),Z3778,Z3778⟩⟩,⟨⟨(R Z757 u111 111),Z5207,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R u4 Z1837 4),(R Z6361 u30 30),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2946,(R (R Z7160 u104 104) u111 111),Z2946,Z2946⟩,(R Z4016 u78 78)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4524 u109 109),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u86 Z1110 86),(R (R Z5543 u106 106) u109 109),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨(R Z2212 u59 59),(R Z6666 u104 104),(R Z2212 u59 59),(R Z2212 u59 59)⟩,⟨Z3385,(R Z7401 u30 30),Z3385,Z3385⟩⟩,⟨⟨(R u68 Z377 68),(R Z4773 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1326,(R (R Z5762 u106 106) u109 109),Z1326,Z1326⟩,⟨Z2581,(R (R Z6855 u31 31) u64 64),Z2581,Z2581⟩,⟨Z3619,(R (R Z7643 u30 30) u31 31),Z3619,Z3619⟩⟩,⟨⟨Z607,Z4938,Z607,Z607⟩,⟨Z1680,(R Z6156 u46 46),Z1680,Z1680⟩,⟨(R u53 Z2759 53),(R (R Z7033 u46 46) u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3835,(R (R (R Z7786 u31 31) u64 64) u104 104),Z3835,Z3835⟩⟩,⟨⟨Z859,Z5262,Z859,Z859⟩,⟨(R u117 Z1913 117),(R Z6456 u30 30),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z3037 121),(R Z7192 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4088,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z887 u22 22),(R Z5271 u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R Z1945 u46 46),Z6486,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u60 (R (R Z3076 u28 28) u59 59) 60),(R Z7199 u111 111),(R u60 (R (R Z3076 u28 28) u59 59) 60),(R u60 (R (R Z3076 u28 28) u59 59) 60)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4566 u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R (R u86 Z1124 86) u118 118),(R Z5551 u109 109),(R (R u86 Z1124 86) u118 118),(R (R u86 Z1124 86) u118 118)⟩,⟨Z2225,Z6682,Z2225,Z2225⟩,⟨Z3413,(R Z7428 u104 104),Z3413,Z3413⟩⟩,⟨⟨(R u1 Z398 1),(R Z4779 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1331,(R Z5777 u106 106),Z1331,Z1331⟩,⟨Z2602,(R Z6883 u64 64),Z2602,Z2602⟩,⟨Z3635,(R (R Z7648 u30 30) u46 46),Z3635,Z3635⟩⟩,⟨⟨Z622,Z4951,Z622,Z622⟩,⟨(R u65 Z1703 65),Z6182,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2819 53),(R Z7042 u28 28),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3858,(R (R Z7792 u31 31) u46 46),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4245,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z940,Z5305,Z940,Z940⟩,⟨Z1990,(R Z6526 u28 28),Z1990,Z1990⟩,⟨Z3197,(R (R Z7261 u31 31) u46 46),Z3197,Z3197⟩⟩,⟨⟨Z243,Z4615,Z243,Z243⟩,⟨Z1163,(R Z5655 u109 109),Z1163,Z1163⟩,⟨(R u112 Z2275 112),(R Z6738 u30 30),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3454,(R Z7454 u31 31),Z3454,Z3454⟩⟩,⟨⟨Z459,(R Z4817 u78 78),Z459,Z459⟩,⟨(R (R Z1444 u91 91) u124 124),(R Z5830 u109 109),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨Z2659,(R Z6916 u64 64),Z2659,Z2659⟩,⟨Z3692,(R (R (R Z7691 u28 28) u30 30) u104 104),Z3692,Z3692⟩⟩,⟨⟨Z705,Z5003,Z705,Z705⟩,⟨(R Z1764 u106 106),(R Z6260 u31 31),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u120 Z2903 120),Z7077,(R u120 Z2903 120),(R u120 Z2903 120)⟩,⟨Z3880,(R (R Z7829 u46 46) u64 64),Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4309,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),Z5372,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2083,(R Z6562 u30 30),Z2083,Z2083⟩,⟨(R Z3260 u111 111),(R Z7328 u46 46),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z315,Z4701,Z315,Z315⟩,⟨(R u120 Z1215 120),Z5700,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2418,Z6781,Z2418,Z2418⟩,⟨Z3506,(R (R Z7512 u28 28) u30 30),Z3506,Z3506⟩⟩,⟨⟨Z541,(R Z4858 u78 78),Z541,Z541⟩,⟨Z1495,(R Z6014 u46 46),Z1495,Z1495⟩,⟨(R u120 Z2699 120),(R Z6943 u111 111),(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3735,(R (R Z7717 u28 28) u64 64),Z3735,Z3735⟩⟩,⟨⟨Z736,(R Z5034 u109 109),Z736,Z736⟩,⟨Z1816,(R Z6316 u31 31),Z1816,Z1816⟩,⟨(R u121 Z2935 121),(R (R Z7131 u30 30) u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R Z3995 u78 78)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4474 u106 106),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 (R u86 Z1056 86) 117),Z5527,(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨(R Z2157 u46 46),Z6622,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3352,(R (R Z7364 u31 31) u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u4 Z345 4),(R Z4740 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1279 121),(R Z5731 u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6833 u28 28) u104 104),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3579,(R (R Z7604 u31 31) u64 64),Z3579,Z3579⟩⟩,⟨⟨(R u68 Z586 68),(R Z4893 u78 78),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1602 u91 91) u96 96),Z6110,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u117 Z2742 117),(R (R Z7005 u31 31) u46 46),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3786,(R (R Z7759 u30 30) u46 46),Z3786,Z3786⟩⟩,⟨⟨(R Z780 u48 48),(R Z5227 u109 109),(R Z780 u48 48),(R Z780 u48 48)⟩,⟨(R u68 Z1859 68),(R Z6409 u30 30),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u57 Z2951 57),Z7173,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4029 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4116,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u86 Z895 86),(R Z5277 u109 109),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨Z1957,(R (R Z6493 u28 28) u30 30),Z1957,Z1957⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7224 u111 111),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4581 u106 106),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R u86 Z1128 86) u118 118),Z5558,(R (R u86 Z1128 86) u118 118),(R (R u86 Z1128 86) u118 118)⟩,⟨(R Z2237 u111 111),(R Z6694 u46 46),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3422,(R (R Z7435 u28 28) u31 31),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z421 65),(R Z4787 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1337,(R Z5788 u106 106),Z1337,Z1337⟩,⟨(R Z2609 u118 118),(R Z6890 u28 28),(R Z2609 u118 118),(R Z2609 u118 118)⟩,⟨Z3642,(R (R Z7656 u31 31) u46 46),Z3642,Z3642⟩⟩,⟨⟨(R Z646 u78 78),Z4970,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1723,(R Z6200 u31 31),Z1723,Z1723⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7052 u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3862,(R Z7800 u111 111),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4250,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z967 u91 91),Z5329,(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2022,(R (R Z6533 u30 30) u31 31),Z2022,Z2022⟩,⟨(R Z3208 u118 118),(R (R Z7279 u46 46) u104 104),(R Z3208 u118 118),(R Z3208 u118 118)⟩⟩,⟨⟨(R Z253 u22 22),(R Z4631 u109 109),(R Z253 u22 22),(R Z253 u22 22)⟩,⟨Z1172,(R Z5666 u106 106),Z1172,Z1172⟩,⟨(R Z2318 u46 46),(R Z6744 u46 46),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3467,(R (R Z7460 u31 31) u64 64),Z3467,Z3467⟩⟩,⟨⟨(R Z487 u78 78),(R Z4824 u78 78),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1464,Z5862,Z1464,Z1464⟩,⟨Z2665,(R Z6923 u31 31),Z2665,Z2665⟩,⟨Z3707,(R (R (R Z7699 u28 28) u31 31) u104 104),Z3707,Z3707⟩⟩,⟨⟨Z710,Z5011,Z710,Z710⟩,⟨Z1787,Z6274,Z1787,Z1787⟩,⟨(R u120 (R (R Z2909 u104 104) u118 118) 120),(R Z7091 u46 46),(R u120 (R (R Z2909 u104 104) u118 118) 120),(R u120 (R (R Z2909 u104 104) u118 118) 120)⟩,⟨Z3884,(R Z7835 u104 104),Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4380,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),Z5388,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2093 57),(R (R Z6568 u30 30) u64 64),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u112 Z3293 112),(R (R Z7343 u28 28) u30 30),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨Z322,Z4705,Z322,Z322⟩,⟨Z1235,(R (R Z5709 u106 106) u109 109),Z1235,Z1235⟩,⟨(R Z2426 u48 48),(R Z6787 u104 104),(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3545,(R (R Z7530 u30 30) u64 64),Z3545,Z3545⟩⟩,⟨⟨Z546,(R (R Z4866 u78 78) u106 106),Z546,Z546⟩,⟨Z1499,Z6042,Z1499,Z1499⟩,⟨(R u53 Z2721 53),(R Z6972 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3741,(R (R Z7723 u28 28) u46 46),Z3741,Z3741⟩⟩,⟨⟨Z743,Z5046,Z743,Z743⟩,⟨(R u4 Z1825 4),Z6330,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u121 Z2939 121),(R (R Z7139 u31 31) u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R Z4003 u78 78)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4483 u109 109),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u117 Z1064 117),Z5533,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2193,(R Z6638 u46 46),Z2193,Z2193⟩,⟨Z3359,(R Z7373 u46 46),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z352 4),(R Z4745 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5746,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6843 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3594,(R (R Z7631 u64 64) u111 111),Z3594,Z3594⟩⟩,⟨⟨(R u68 Z592 68),Z4921,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),Z6138,(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1628 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R u117 Z2747 117),(R Z7013 u111 111),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3799,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3799,Z3799⟩⟩,⟨⟨Z811,Z5234,Z811,Z811⟩,⟨Z1871,Z6422,Z1871,Z1871⟩,⟨(R u57 Z2955 57),Z7180,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4044 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4198,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z908 86),Z5284,(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z6502 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z3158,(R Z7241 u28 28),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z213 65),(R Z4587 u106 106),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1136,(R Z5565 u109 109),Z1136,Z1136⟩,⟨(R Z2241 u111 111),Z6719,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3428,(R (R Z7441 u28 28) u111 111),Z3428,Z3428⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4791 u78 78) u109 109),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R Z5795 u109 109),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1363 27) u28 28) u31 31) u59 59)⟩,⟨Z2623,Z6902,Z2623,Z2623⟩,⟨Z3651,(R (R Z7674 u46 46) u104 104),Z3651,Z3651⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4977,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1735,Z6214,Z1735,Z1735⟩,⟨(R u117 Z2843 117),(R Z7059 u31 31),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3868,Z7810,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4274 u106 106),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R Z5353 u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R (R Z2028 u104 104) u111 111),(R (R Z6545 u30 30) u104 104),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R (R (R Z3233 u31 31) u59 59) u64 64),(R Z7296 u28 28),(R (R (R Z3233 u31 31) u59 59) u64 64),(R (R (R Z3233 u31 31) u59 59) u64 64)⟩⟩,⟨⟨Z281,(R Z4648 u109 109),Z281,Z281⟩,⟨Z1178,(R Z5672 u109 109),Z1178,Z1178⟩,⟨(R u112 Z2388 112),(R Z6754 u30 30),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3472,(R Z7474 u104 104),Z3472,Z3472⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4841 u78 78) u109 109),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1472 u30 30),Z5970,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u60 Z2674 60),Z6934,(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3719,(R (R (R Z7704 u28 28) u31 31) u64 64),Z3719,Z3719⟩⟩,⟨⟨Z718,(R Z5016 u106 106),Z718,Z718⟩,⟨Z1793,(R Z6292 u64 64),Z1793,Z1793⟩,⟨(R u57 Z2927 57),(R Z7117 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3967,(R (R (R Z7841 u64 64) u104 104) u111 111),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4392 u109 109),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1018,Z5407,Z1018,Z1018⟩,⟨Z2105,(R (R Z6588 u31 31) u46 46),Z2105,Z2105⟩,⟨Z3319,(R (R Z7352 u28 28) u64 64),Z3319,Z3319⟩⟩,⟨⟨Z330,Z4729,Z330,Z330⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5717 u109 109),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨(R u112 Z2499 112),Z6798,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3563,(R Z7568 u30 30),Z3563,Z3563⟩⟩,⟨⟨(R u4 Z557 4),(R Z4874 u78 78),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u86 Z1544 86),(R Z6061 u30 30),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u53 Z2726 53),(R Z6985 u28 28),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3763,(R (R (R Z7729 u28 28) u46 46) u64 64),Z3763,Z3763⟩⟩,⟨⟨(R Z754 u111 111),Z5194,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u4 Z1833 4),Z6342,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 Z2943 121),Z7147,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4011 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4515 u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u86 Z1104 86),Z5540,(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z2202,(R Z6654 u104 104),Z2202,Z2202⟩,⟨Z3378,(R (R Z7396 u64 64) u111 111),Z3378,Z3378⟩⟩,⟨⟨(R u68 Z366 68),(R Z4768 u78 78),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1319,(R Z5756 u106 106),Z1319,Z1319⟩,⟨Z2573,(R (R Z6850 u31 31) u104 104),Z2573,Z2573⟩,⟨Z3614,(R (R Z7639 u28 28) u46 46),Z3614,Z3614⟩⟩,⟨⟨Z603,(R Z4929 u109 109),Z603,Z603⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),Z6150,(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨(R u117 Z2751 117),(R (R Z7026 u64 64) u104 104),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3823,(R (R Z7775 u31 31) u64 64),Z3823,Z3823⟩⟩,⟨⟨(R u65 Z840 65),(R Z5258 u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1903 117),(R Z6450 u28 28),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2981 121),Z7189,(R u121 Z2981 121),(R u121 Z2981 121)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4218,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z924,(R Z5291 u109 109),Z924,Z924⟩,⟨Z1982,(R (R Z6518 u28 28) u46 46),Z1982,Z1982⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z7247 u28 28) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z225,Z4598,Z225,Z225⟩,⟨(R Z1155 u31 31),Z5579,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R u60 Z2256 60),(R Z6727 u46 46),(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3445,(R Z7448 u30 30),Z3445,Z3445⟩⟩,⟨⟨Z440,(R Z4798 u78 78),Z440,Z440⟩,⟨(R (R (R u27 Z1367 27) u31 31) u59 59),Z5816,(R (R (R u27 Z1367 27) u31 31) u59 59),(R (R (R u27 Z1367 27) u31 31) u59 59)⟩,⟨Z2645,(R Z6908 u31 31),Z2645,Z2645⟩,⟨Z3684,(R (R Z7686 u64 64) u111 111),Z3684,Z3684⟩⟩,⟨⟨Z663,(R Z4994 u109 109),Z663,Z663⟩,⟨(R Z1760 u106 106),(R Z6250 u28 28),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2847 117),Z7068,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3876,(R (R Z7819 u46 46) u104 104),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4295,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),Z5362,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2053 u56 56),(R (R Z6554 u30 30) u46 46),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3246,Z7302,Z3246,Z3246⟩⟩,⟨⟨Z302,Z4689,Z302,Z302⟩,⟨(R u32 Z1187 32),Z5679,(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2414,(R Z6770 u31 31),Z2414,Z2414⟩,⟨Z3491,(R (R Z7485 u46 46) u64 64),Z3491,Z3491⟩⟩,⟨⟨Z523,(R (R Z4851 u78 78) u109 109),Z523,Z523⟩,⟨Z1479,Z5998,Z1479,Z1479⟩,⟨(R Z2689 u56 56),Z6938,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3727,(R (R Z7711 u28 28) u64 64),Z3727,Z3727⟩⟩,⟨⟨(R Z729 u31 31),Z5023,(R Z729 u31 31),(R Z729 u31 31)⟩,⟨Z1808,(R Z6306 u28 28),Z1808,Z1808⟩,⟨(R u121 Z2931 121),(R Z7123 u28 28),(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R Z3984 u78 78)⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4414,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u53 Z1039 53),(R Z5522 u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z2138,(R Z6606 u104 104),Z2138,Z2138⟩,⟨Z3337,(R (R Z7358 u30 30) u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u4 Z335 4),(R Z4734 u78 78),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1254 57),Z5724,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6823 u104 104),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3572,(R Z7590 u30 30),Z3572,Z3572⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4881 u78 78) u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1595,(R Z6086 u46 46),Z1595,Z1595⟩,⟨(R u53 Z2732 53),(R (R Z6991 u28 28) u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3780,(R Z7743 u30 30),Z3780,Z3780⟩⟩,⟨⟨Z758,Z5223,Z758,Z758⟩,⟨(R u4 Z1838 4),(R Z6386 u46 46),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R (R Z7167 u46 46) u111 111),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩,(R (R Z4018 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4546,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u86 Z1113 86),(R Z5545 u106 106),(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z2217,(R (R Z6670 u64 64) u104 104),Z2217,Z2217⟩,⟨Z3386,(R Z7407 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R Z384 u104 104),(R (R Z4774 u78 78) u106 106),(R Z384 u104 104),(R Z384 u104 104)⟩,⟨Z1327,(R (R Z5763 u106 106) u109 109),Z1327,Z1327⟩,⟨Z2582,(R (R Z6870 u46 46) u104 104),Z2582,Z2582⟩,⟨Z3620,(R Z7644 u30 30),Z3620,Z3620⟩⟩,⟨⟨Z609,Z4940,Z609,Z609⟩,⟨(R u65 Z1689 65),(R Z6158 u111 111),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2761 53),(R (R Z7035 u64 64) u111 111),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3837,(R (R Z7787 u31 31) u46 46),Z3837,Z3837⟩⟩,⟨⟨Z864,Z5266,Z864,Z864⟩,⟨(R Z1919 u109 109),Z6462,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z3039 121),(R Z7193 u31 31),(R u121 Z3039 121),(R u121 Z3039 121)⟩,Z4080⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4092 u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z888,(R Z5272 u106 106),Z888,Z888⟩,⟨(R Z1948 u46 46),(R Z6489 u64 64),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7201 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z181 1),(R Z4569 u106 106),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R (R u86 Z1125 86) u118 118),Z5553,(R (R u86 Z1125 86) u118 118),(R (R u86 Z1125 86) u118 118)⟩,⟨Z2230,(R Z6685 u64 64),Z2230,Z2230⟩,⟨Z3415,(R Z7430 u46 46),Z3415,Z3415⟩⟩,⟨⟨(R u1 Z404 1),(R Z4782 u78 78),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1332,(R Z5778 u106 106),Z1332,Z1332⟩,⟨Z2606,Z6884,Z2606,Z2606⟩,⟨Z3637,(R (R Z7649 u30 30) u111 111),Z3637,Z3637⟩⟩,⟨⟨Z623,Z4967,Z623,Z623⟩,⟨Z1706,(R Z6190 u28 28),Z1706,Z1706⟩,⟨(R u53 Z2820 53),(R Z7043 u30 30),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3859,(R (R (R Z7793 u31 31) u46 46) u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4246,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z956,Z5306,Z956,Z956⟩,⟨Z1995,(R (R Z6529 u28 28) u64 64),Z1995,Z1995⟩,⟨Z3200,(R (R Z7262 u31 31) u111 111),Z3200,Z3200⟩⟩,⟨⟨(R Z249 u22 22),Z4617,(R Z249 u22 22),(R Z249 u22 22)⟩,⟨Z1164,Z5661,Z1164,Z1164⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6739 u31 31),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3456,(R (R Z7455 u31 31) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z461,(R (R Z4818 u78 78) u109 109),Z461,Z461⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5831 u109 109),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨Z2660,Z6917,Z2660,Z2660⟩,⟨Z3694,(R (R (R Z7693 u28 28) u30 30) u46 46),Z3694,Z3694⟩⟩,⟨⟨Z706,(R Z5004 u109 109),Z706,Z706⟩,⟨Z1765,Z6262,Z1765,Z1765⟩,⟨(R u120 (R (R Z2906 u104 104) u118 118) 120),(R Z7078 u46 46),(R u120 (R (R Z2906 u104 104) u118 118) 120),(R u120 (R (R Z2906 u104 104) u118 118) 120)⟩,⟨Z3881,(R (R Z7831 u64 64) u111 111),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4310,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z5374 u106 106) u109 109),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2086 57),(R (R Z6565 u30 30) u64 64),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3261 u111 111),(R Z7333 u30 30),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z316,Z4702,Z316,Z316⟩,⟨(R u120 Z1218 120),Z5701,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2419,(R Z6782 u28 28),Z2419,Z2419⟩,⟨Z3538,(R (R Z7518 u28 28) u46 46),Z3538,Z3538⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4859 u78 78) u106 106),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1496,(R Z6016 u46 46),Z1496,Z1496⟩,⟨(R u120 Z2704 120),(R Z6945 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3737,(R (R (R Z7719 u28 28) u46 46) u104 104),Z3737,Z3737⟩⟩,⟨⟨Z737,(R Z5035 u109 109),Z737,Z737⟩,⟨Z1817,Z6318,Z1817,Z1817⟩,⟨(R u121 Z2936 121),(R (R Z7133 u30 30) u46 46),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R Z3996 u78 78)⟩⟩,⟨⟨⟨(R u68 Z162 68),Z4478,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 (R u86 Z1058 86) 117),Z5530,(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨(R Z2159 u46 46),(R Z6626 u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3353,(R (R Z7366 u31 31) u46 46),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4741 u78 78) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1280 121),Z5741,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6834 u28 28),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3589,(R Z7608 u46 46),Z3589,Z3589⟩⟩,⟨⟨(R u68 Z587 68),(R Z4896 u78 78),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R Z1603 u96 96),(R Z6126 u28 28),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u117 Z2743 117),(R (R Z7008 u31 31) u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3787,(R (R Z7762 u30 30) u64 64),Z3787,Z3787⟩⟩,⟨⟨(R u112 Z791 112),Z5229,(R u112 Z791 112),(R u112 Z791 112)⟩,⟨(R u68 Z1860 68),(R Z6410 u30 30),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2952 57),(R Z7177 u28 28),(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R Z4031 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4118,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u86 Z897 86),Z5279,(R u86 Z897 86),(R u86 Z897 86)⟩,⟨Z1959,(R (R Z6494 u28 28) u30 30),Z1959,Z1959⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7226 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4583 u106 106),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1129,(R Z5560 u109 109),Z1129,Z1129⟩,⟨(R Z2238 u111 111),(R (R Z6698 u46 46) u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3424,(R (R Z7438 u28 28) u104 104),Z3424,Z3424⟩⟩,⟨⟨(R u65 Z422 65),(R Z4788 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,(R Z5790 u109 109),Z1338,Z1338⟩,⟨Z2610,(R Z6897 u46 46),Z2610,Z2610⟩,⟨Z3644,(R (R Z7659 u31 31) u64 64),Z3644,Z3644⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4971 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1724,Z6202,Z1724,Z1724⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7053,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3863,(R Z7803 u104 104),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4252,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z968 u91 91),Z5331,(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6537 u30 30),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R Z3209 u118 118),(R (R Z7287 u46 46) u111 111),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨(R u86 Z264 86),(R Z4644 u109 109),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨Z1174,(R Z5667 u106 106),Z1174,Z1174⟩,⟨(R Z2319 u46 46),(R Z6745 u111 111),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3469,(R Z7464 u46 46),Z3469,Z3469⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4825 u78 78),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1469 u30 30) u31 31),Z5868,(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2666,Z6924,Z2666,Z2666⟩,⟨Z3710,(R (R Z7700 u28 28) u31 31),Z3710,Z3710⟩⟩,⟨⟨Z712,(R Z5012 u106 106),Z712,Z712⟩,⟨Z1788,(R Z6278 u46 46),Z1788,Z1788⟩,⟨(R u120 (R (R Z2911 u104 104) u118 118) 120),(R Z7096 u28 28),(R u120 (R (R Z2911 u104 104) u118 118) 120),(R u120 (R (R Z2911 u104 104) u118 118) 120)⟩,⟨Z3885,(R (R (R Z7837 u46 46) u104 104) u111 111),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4382 u106 106),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),Z5389,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2095 57),(R Z6570 u31 31),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 (R u112 Z3298 112) 120),(R (R Z7347 u28 28) u104 104),(R u120 (R u112 Z3298 112) 120),(R u120 (R u112 Z3298 112) 120)⟩⟩,⟨⟨Z327,Z4706,Z327,Z327⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5711 u106 106),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R u112 Z2492 112),Z6788,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3547,(R (R Z7535 u31 31) u46 46),Z3547,Z3547⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4867 u78 78) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u86 Z1531 86),Z6050,(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R u53 Z2722 53),(R Z6976 u104 104),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3753,(R (R Z7724 u28 28) u111 111),Z3753,Z3753⟩⟩,⟨⟨Z745,Z5049,Z745,Z745⟩,⟨(R u4 Z1827 4),(R Z6334 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 Z2940 121),(R (R Z7141 u31 31) u46 46),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4008 u78 78)⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4490,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u117 Z1065 117),(R Z5534 u109 109),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2194,(R Z6642 u111 111),Z2194,Z2194⟩,⟨Z3373,(R (R Z7384 u46 46) u104 104),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z353 4),(R Z4746 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5752,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z6844 u30 30) u46 46),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3595,(R Z7632 u64 64),Z3595,Z3595⟩⟩,⟨⟨Z595,Z4923,Z595,Z595⟩,⟨(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),Z6140,(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64),(R (R u32 (R (R (R Z1629 u28 28) u30 30) u31 31) 32) u64 64)⟩,⟨(R u117 Z2748 117),(R Z7018 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3801,(R (R Z7768 u30 30) u64 64),Z3801,Z3801⟩⟩,⟨⟨(R u1 Z814 1),(R Z5248 u106 106),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u53 Z1879 53),(R Z6434 u46 46),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u57 Z2956 57),(R Z7184 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4046 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4206,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z914,(R Z5286 u109 109),Z914,Z914⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z6506 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7243 u28 28),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z214 65),(R Z4589 u109 109),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R Z1151 u31 31),Z5572,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2242,(R Z6720 u28 28),Z2242,Z2242⟩,⟨Z3430,(R (R Z7443 u28 28) u64 64),Z3430,Z3430⟩⟩,⟨⟨(R u65 Z430 65),(R Z4793 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),Z5805,(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59),(R (R (R (R u27 Z1364 27) u28 28) u31 31) u59 59)⟩,⟨(R Z2634 u59 59),Z6904,(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3671,(R (R Z7677 u64 64) u104 104),Z3671,Z3671⟩⟩,⟨⟨Z653,Z4978,Z653,Z653⟩,⟨Z1736,(R Z6218 u46 46),Z1736,Z1736⟩,⟨(R u117 Z2844 117),Z7063,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3873,(R (R Z7814 u46 46) u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4282 u109 109),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),Z5354,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z2029 u111 111),(R (R Z6546 u30 30) u104 104),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R (R (R Z3234 u31 31) u59 59) u64 64),(R Z7297 u30 30),(R (R (R Z3234 u31 31) u59 59) u64 64),(R (R (R Z3234 u31 31) u59 59) u64 64)⟩⟩,⟨⟨Z290,Z4685,Z290,Z290⟩,⟨Z1179,Z5674,Z1179,Z1179⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z6760 u46 46),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3475,(R (R Z7475 u46 46) u104 104),Z3475,Z3475⟩⟩,⟨⟨Z493,(R Z4848 u78 78),Z493,Z493⟩,⟨(R Z1473 u31 31),Z5974,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u60 Z2675 60),(R Z6935 u28 28),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3721,(R Z7707 u28 28),Z3721,Z3721⟩⟩,⟨⟨Z720,(R Z5019 u106 106),Z720,Z720⟩,⟨Z1796,Z6294,Z1796,Z1796⟩,⟨(R u57 Z2928 57),(R (R Z7118 u28 28) u30 30),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z3975 u78 78),(R (R Z7845 u46 46) u64 64),(R Z3975 u78 78),(R Z3975 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z4398,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1023,Z5411,Z1023,Z1023⟩,⟨(R u121 Z2123 121),(R (R Z6592 u31 31) u111 111),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3323,(R (R Z7353 u30 30) u31 31),Z3323,Z3323⟩⟩,⟨⟨Z332,Z4730,Z332,Z332⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5719,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6809 u31 31),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3564,(R Z7574 u46 46),Z3564,Z3564⟩⟩,⟨⟨(R u4 Z561 4),(R Z4875 u78 78),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z6068 u31 31),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u53 Z2728 53),(R (R Z6986 u28 28) u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3775,(R (R (R Z7731 u28 28) u64 64) u111 111),Z3775,Z3775⟩⟩,⟨⟨(R Z755 u111 111),(R Z5198 u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R u4 Z1834 4),Z6350,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 Z2944 121),(R Z7155 u111 111),(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R (R Z4012 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4517,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u86 Z1105 86),Z5541,(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z2207,(R (R Z6658 u46 46) u104 104),Z2207,Z2207⟩,⟨Z3382,Z7398,Z3382,Z3382⟩⟩,⟨⟨(R u68 Z371 68),(R Z4770 u78 78),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1320,(R Z5759 u106 106),Z1320,Z1320⟩,⟨Z2576,(R (R Z6852 u31 31) u46 46),Z2576,Z2576⟩,⟨Z3615,(R Z7641 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z605,Z4931,Z605,Z605⟩,⟨Z1659,(R Z6153 u46 46),Z1659,Z1659⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z7028 u111 111),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩,⟨Z3830,(R (R Z7778 u31 31) u46 46),Z3830,Z3830⟩⟩,⟨⟨(R u65 Z849 65),Z5259,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1907 117),(R Z6453 u30 30),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R (R Z2998 u106 106) u124 124),Z7190,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩,Z4060⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4222 u109 109),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z926 27),Z5298,(R u27 Z926 27),(R u27 Z926 27)⟩,⟨Z1984,(R (R Z6520 u28 28) u46 46),Z1984,Z1984⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7253 u30 30) u46 46),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z228,Z4600,Z228,Z228⟩,⟨Z1158,Z5580,Z1158,Z1158⟩,⟨(R u60 Z2258 60),Z6733,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3446,(R (R Z7449 u30 30) u46 46),Z3446,Z3446⟩⟩,⟨⟨Z446,(R Z4814 u78 78),Z446,Z446⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5823 u109 109),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2647,Z6909,Z2647,Z2647⟩,⟨Z3689,(R Z7687 u64 64),Z3689,Z3689⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5000,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1761,(R Z6253 u30 30),Z1761,Z1761⟩,⟨(R u117 Z2848 117),(R Z7071 u28 28),(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3877,(R (R Z7822 u64 64) u104 104),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4305,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),Z5364,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2054 u48 48) u56 56),(R (R Z6556 u30 30) u46 46),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z3255,(R Z7303 u46 46),Z3255,Z3255⟩⟩,⟨⟨Z303,Z4690,Z303,Z303⟩,⟨(R u32 Z1190 32),(R Z5681 u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2415,Z6774,Z2415,Z2415⟩,⟨Z3493,(R (R Z7487 u64 64) u111 111),Z3493,Z3493⟩⟩,⟨⟨Z526,(R Z4853 u78 78),Z526,Z526⟩,⟨Z1481,Z6002,Z1481,Z1481⟩,⟨(R u120 Z2693 120),Z6939,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3729,(R (R Z7712 u28 28) u104 104),Z3729,Z3729⟩⟩,⟨⟨Z732,Z5027,Z732,Z732⟩,⟨Z1813,(R Z6309 u30 30),Z1813,Z1813⟩,⟨(R u121 Z2932 121),(R (R Z7124 u28 28) u46 46),(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R Z3986 u78 78)⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4416,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),Z5523,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2140,Z6610,Z2140,Z2140⟩,⟨Z3339,(R (R Z7359 u30 30) u111 111),Z3339,Z3339⟩⟩,⟨⟨(R u4 Z339 4),(R Z4735 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1268 121),(R Z5726 u109 109),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R Z6828 u64 64),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3574,(R (R Z7593 u30 30) u46 46),Z3574,Z3574⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4882 u78 78) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1599,(R Z6090 u111 111),Z1599,Z1599⟩,⟨(R u53 Z2734 53),(R (R Z6997 u30 30) u46 46),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3782,(R (R Z7747 u30 30) u64 64),Z3782,Z3782⟩⟩,⟨⟨(R u32 Z761 32),Z5224,(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u68 Z1848 68),Z6394,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R (R Z7169 u46 46) u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩,(R (R Z4020 u78 78) u109 109)⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4548,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u86 Z1114 86),(R Z5546 u106 106),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z2219,(R Z6673 u46 46),Z2219,Z2219⟩,⟨Z3388,Z7411,Z3388,Z3388⟩⟩,⟨⟨Z387,(R Z4775 u78 78),Z387,Z387⟩,⟨Z1328,(R (R Z5766 u106 106) u109 109),Z1328,Z1328⟩,⟨Z2585,(R (R Z6878 u46 46) u111 111),Z2585,Z2585⟩,⟨Z3627,(R Z7645 u30 30),Z3627,Z3627⟩⟩,⟨⟨Z615,Z4941,Z615,Z615⟩,⟨(R u65 Z1692 65),Z6162,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2806,(R Z7036 u64 64),Z2806,Z2806⟩,⟨Z3840,(R (R Z7788 u31 31) u111 111),Z3840,Z3840⟩⟩,⟨⟨Z873,Z5267,Z873,Z873⟩,⟨Z1924,Z6466,Z1924,Z1924⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),Z7194,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩,(R Z4081 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4103,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z889 u22 22),(R Z5275 u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R Z1949 u46 46),(R Z6491 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7216 u28 28),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4570 u106 106),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R u86 Z1126 86) u118 118),Z5554,(R (R u86 Z1126 86) u118 118),(R (R u86 Z1126 86) u118 118)⟩,⟨Z2235,(R Z6686 u64 64),Z2235,Z2235⟩,⟨Z3417,(R Z7433 u64 64),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z415 65),(R Z4783 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1335,(R Z5781 u106 106),Z1335,Z1335⟩,⟨(R Z2607 u118 118),Z6885,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3639,(R Z7650 u30 30),Z3639,Z3639⟩⟩,⟨⟨Z637,Z4968,Z637,Z637⟩,⟨Z1712,(R Z6193 u30 30),Z1712,Z1712⟩,⟨(R u53 Z2821 53),Z7048,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3860,(R (R (R Z7795 u31 31) u64 64) u111 111),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4247,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z964 u91 91),Z5312,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨Z2003,(R (R Z6530 u28 28) u64 64),Z2003,Z2003⟩,⟨(R Z3205 u118 118),(R (R Z7264 u31 31) u64 64),(R Z3205 u118 118),(R Z3205 u118 118)⟩⟩,⟨⟨Z250,Z4619,Z250,Z250⟩,⟨Z1165,(R Z5663 u106 106),Z1165,Z1165⟩,⟨Z2310,Z6740,Z2310,Z2310⟩,⟨Z3462,(R (R Z7457 u31 31) u46 46),Z3462,Z3462⟩⟩,⟨⟨Z462,(R Z4820 u78 78),Z462,Z462⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5837 u109 109),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2661,(R Z6921 u28 28),Z2661,Z2661⟩,⟨Z3696,(R (R (R Z7696 u28 28) u30 30) u64 64),Z3696,Z3696⟩⟩,⟨⟨Z707,Z5006,Z707,Z707⟩,⟨Z1771,Z6266,Z1771,Z1771⟩,⟨(R u120 (R Z2907 u118 118) 120),(R Z7079 u111 111),(R u120 (R Z2907 u118 118) 120),(R u120 (R Z2907 u118 118) 120)⟩,⟨Z3882,(R Z7832 u64 64),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4311,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R Z5381 u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2089 57),(R (R Z6566 u30 30) u64 64),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z3263 u111 111),(R Z7339 u46 46),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z317,Z4703,Z317,Z317⟩,⟨(R u120 (R u86 Z1221 86) 120),Z5707,(R u120 (R u86 Z1221 86) 120),(R u120 (R u86 Z1221 86) 120)⟩,⟨Z2420,(R Z6783 u30 30),Z2420,Z2420⟩,⟨Z3539,(R (R Z7521 u28 28) u64 64),Z3539,Z3539⟩⟩,⟨⟨(R Z544 u91 91),(R (R (R Z4860 u78 78) u106 106) u109 109),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1497,(R Z6018 u111 111),Z1497,Z1497⟩,⟨(R u120 Z2705 120),(R Z6960 u28 28),(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3738,(R (R (R Z7720 u28 28) u104 104) u111 111),Z3738,Z3738⟩⟩,⟨⟨Z739,Z5042,Z739,Z739⟩,⟨Z1818,Z6322,Z1818,Z1818⟩,⟨(R u121 Z2937 121),(R (R Z7136 u30 30) u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R Z4001 u78 78)⟩⟩,⟨⟨⟨(R u68 Z163 68),Z4480,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u117 (R u86 Z1059 86) 117),Z5531,(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨(R Z2161 u46 46),(R Z6630 u104 104),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3355,(R (R Z7367 u31 31) u111 111),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z347 4),(R Z4742 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1288,Z5742,Z1288,Z1288⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6835 u28 28) u46 46),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3591,(R Z7617 u64 64),Z3591,Z3591⟩⟩,⟨⟨(R u68 Z589 68),(R Z4897 u78 78),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z6129 u30 30),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u117 Z2744 117),Z7009,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3789,(R (R (R Z7763 u30 30) u46 46) u111 111),Z3789,Z3789⟩⟩,⟨⟨(R u112 Z793 112),Z5230,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨(R u68 Z1864 68),(R Z6414 u31 31),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2953 57),(R Z7178 u30 30),(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R Z4032 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4120,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z899,Z5280,Z899,Z899⟩,⟨Z1968,(R (R Z6496 u28 28) u30 30),Z1968,Z1968⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7228 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4585 u106 106),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1130,(R Z5561 u109 109),Z1130,Z1130⟩,⟨Z2239,(R Z6710 u64 64),Z2239,Z2239⟩,⟨Z3425,(R Z7439 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4789 u78 78) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1339,(R Z5791 u109 109),Z1339,Z1339⟩,⟨(R Z2611 u118 118),(R Z6898 u111 111),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3645,(R Z7666 u64 64),Z3645,Z3645⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z4973,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1729,Z6206,Z1729,Z1729⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7057 u28 28),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨Z3864,(R (R Z7805 u104 104) u111 111),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z35,Z4266,Z35,Z35⟩,⟨(R Z969 u91 91),(R Z5332 u109 109),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z2026 u104 104),(R Z6538 u30 30),(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨Z3211,(R (R Z7289 u46 46) u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u86 Z270 86),(R Z4645 u109 109),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨Z1175,(R Z5670 u106 106),Z1175,Z1175⟩,⟨(R Z2320 u46 46),Z6746,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3470,(R Z7468 u104 104),Z3470,Z3470⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4839 u78 78) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5914 u30 30),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u60 Z2668 60),(R Z6928 u46 46),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3713,(R (R (R Z7701 u28 28) u31 31) u46 46),Z3713,Z3713⟩⟩,⟨⟨Z714,(R (R Z5013 u106 106) u109 109),Z714,Z714⟩,⟨Z1789,(R Z6280 u46 46),Z1789,Z1789⟩,⟨(R u57 Z2917 57),(R Z7107 u28 28),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3886,(R (R Z7838 u46 46) u104 104),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4384 u106 106),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5395 u109 109),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u57 Z2100 57),(R (R Z6578 u31 31) u104 104),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u120 (R u112 Z3304 112) 120),(R (R Z7349 u28 28) u46 46),(R u120 (R u112 Z3304 112) 120),(R u120 (R u112 Z3304 112) 120)⟩⟩,⟨⟨Z328,Z4707,Z328,Z328⟩,⟨(R u57 Z1242 57),(R Z5715 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2493 112),(R Z6789 u46 46),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3548,(R Z7566 u64 64),Z3548,Z3548⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4868 u78 78) u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1533,Z6054,Z1533,Z1533⟩,⟨(R u53 Z2724 53),(R Z6981 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3754,(R (R Z7726 u28 28) u64 64),Z3754,Z3754⟩⟩,⟨⟨Z748,Z5050,Z748,Z748⟩,⟨(R u4 Z1828 4),(R Z6336 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 Z2941 121),(R (R Z7142 u31 31) u111 111),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R Z4009 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u68 Z167 68),Z4510,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u117 Z1067 117),Z5536,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2196,Z6646,Z2196,Z2196⟩,⟨Z3375,(R (R Z7392 u46 46) u111 111),Z3375,Z3375⟩⟩,⟨⟨(R u68 Z361 68),(R Z4749 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1316,(R (R Z5753 u106 106) u109 109),Z1316,Z1316⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6847 u30 30) u64 64),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3596,(R (R Z7633 u28 28) u30 30),Z3596,Z3596⟩⟩,⟨⟨Z599,Z4926,Z599,Z599⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z6142,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨(R u117 Z2749 117),(R Z7021 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3806,(R (R Z7772 u31 31) u46 46),Z3806,Z3806⟩⟩,⟨⟨(R u1 Z817 1),Z5249,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u53 Z1885 53),Z6442,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2977 121),(R Z7185 u111 111),(R u121 Z2977 121),(R u121 Z2977 121)⟩,(R Z4047 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4210,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z917,(R Z5287 u109 109),Z917,Z917⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z6510 u28 28) u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7244 u28 28) u46 46),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4590 u109 109),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1153 u31 31),Z5575,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u60 Z2245 60),(R Z6721 u30 30),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3441,(R (R Z7444 u30 30) u31 31),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z431 65),(R Z4794 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),Z5806,(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R Z2635 u59 59),(R Z6906 u28 28),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3675,(R Z7681 u64 64),Z3675,Z3675⟩⟩,⟨⟨Z654,(R Z4992 u106 106),Z654,Z654⟩,⟨Z1738,(R Z6222 u111 111),Z1738,Z1738⟩,⟨(R u117 Z2845 117),(R Z7064 u46 46),(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3874,(R (R Z7816 u64 64) u111 111),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4290,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z980 4),(R Z5355 u109 109),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z6549 u30 30),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R (R Z3237 u31 31) u59 59),(R Z7298 u31 31),(R (R Z3237 u31 31) u59 59),(R (R Z3237 u31 31) u59 59)⟩⟩,⟨⟨Z297,Z4686,Z297,Z297⟩,⟨Z1181,Z5675,Z1181,Z1181⟩,⟨Z2412,(R Z6768 u28 28),Z2412,Z2412⟩,⟨Z3488,(R Z7480 u111 111),Z3488,Z3488⟩⟩,⟨⟨(R u27 Z512 27),(R (R Z4849 u78 78) u106 106),(R u27 Z512 27),(R u27 Z512 27)⟩,⟨Z1474,(R Z5986 u28 28),Z1474,Z1474⟩,⟨(R u60 Z2680 60),(R Z6936 u30 30),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3725,(R (R Z7708 u28 28) u46 46),Z3725,Z3725⟩⟩,⟨⟨Z723,(R Z5020 u106 106),Z723,Z723⟩,⟨Z1799,Z6298,Z1799,Z1799⟩,⟨(R (R u57 Z2929 57) u59 59),(R Z7120 u28 28),(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩,⟨(R Z3976 u78 78),(R (R (R Z7850 u46 46) u64 64) u111 111),(R Z3976 u78 78),(R Z3976 u78 78)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4402,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u53 Z1036 53),Z5417,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u121 Z2125 121),(R Z6594 u31 31),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3327,(R (R Z7356 u30 30) u104 104),Z3327,Z3327⟩⟩,⟨⟨Z333,Z4731,Z333,Z333⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5720,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6818 u28 28),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3566,(R Z7586 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4877 u78 78) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1593,Z6070,Z1593,Z1593⟩,⟨(R u53 Z2729 53),(R (R Z6988 u28 28) u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3776,(R (R (R Z7737 u30 30) u31 31) u46 46),Z3776,Z3776⟩⟩,⟨⟨(R Z756 u111 111),Z5206,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R u4 Z1836 4),(R Z6358 u28 28),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 Z2945 121),(R (R Z7159 u46 46) u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4014 u78 78)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4520,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u86 Z1108 86),(R Z5542 u106 106),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R Z2210 u59 59),(R (R Z6662 u104 104) u111 111),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3384,Z7399,Z3384,Z3384⟩⟩,⟨⟨(R u68 Z372 68),(R Z4772 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1325,(R Z5760 u106 106),Z1325,Z1325⟩,⟨Z2579,(R (R Z6853 u31 31) u111 111),Z2579,Z2579⟩,⟨Z3616,(R (R Z7642 u28 28) u64 64),Z3616,Z3616⟩⟩,⟨⟨Z606,Z4935,Z606,Z606⟩,⟨(R u1 Z1663 1),(R Z6154 u46 46),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2758 53),(R (R Z7031 u46 46) u111 111),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3833,(R (R (R Z7783 u31 31) u46 46) u104 104),Z3833,Z3833⟩⟩,⟨⟨(R u65 Z851 65),(R Z5260 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1909 117),(R Z6454 u30 30),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z3036 121),(R Z7191 u28 28),(R u121 Z3036 121),(R u121 Z3036 121)⟩,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4230,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z928 27),Z5301,(R u27 Z928 27),(R u27 Z928 27)⟩,⟨Z1985,(R (R Z6521 u28 28) u111 111),Z1985,Z1985⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z7254 u30 30) u111 111),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z230,Z4604,Z230,Z230⟩,⟨Z1160,Z5586,Z1160,Z1160⟩,⟨(R Z2264 u48 48),Z6734,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3451,(R (R Z7450 u30 30) u111 111),Z3451,Z3451⟩⟩,⟨⟨Z452,(R Z4815 u78 78),Z452,Z452⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),(R Z5826 u109 109),(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2648,(R Z6913 u46 46),Z2648,Z2648⟩,⟨Z3690,(R (R (R Z7688 u28 28) u30 30) u31 31),Z3690,Z3690⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z5001,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1762 u106 106),(R Z6254 u30 30),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u120 Z2890 120),(R Z7072 u30 30),(R u120 Z2890 120),(R u120 Z2890 120)⟩,⟨Z3878,(R Z7824 u111 111),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4306,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z999 68),(R Z5365 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R (R Z2055 u48 48) u56 56),(R (R Z6557 u30 30) u111 111),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R Z3258 u111 111),(R Z7304 u111 111),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z304,Z4691,Z304,Z304⟩,⟨(R (R Z1205 u22 22) u56 56),(R Z5682 u109 109),(R (R Z1205 u22 22) u56 56),(R (R Z1205 u22 22) u56 56)⟩,⟨Z2416,(R Z6775 u46 46),Z2416,Z2416⟩,⟨Z3495,(R Z7497 u46 46),Z3495,Z3495⟩⟩,⟨⟨Z532,(R Z4854 u78 78),Z532,Z532⟩,⟨Z1485,(R Z6006 u104 104),Z1485,Z1485⟩,⟨Z2696,(R Z6940 u104 104),Z2696,Z2696⟩,⟨Z3732,(R Z7713 u28 28),Z3732,Z3732⟩⟩,⟨⟨Z733,Z5028,Z733,Z733⟩,⟨Z1814,(R Z6310 u30 30),Z1814,Z1814⟩,⟨(R u121 Z2933 121),(R (R Z7127 u28 28) u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z3988 u78 78)⟩⟩,⟨⟨⟨(R u68 Z159 68),Z4418,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u53 Z1043 53),(R Z5524 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2151,(R Z6614 u46 46),Z2151,Z2151⟩,⟨Z3341,(R (R Z7361 u30 30) u64 64),Z3341,Z3341⟩⟩,⟨⟨(R u4 Z340 4),(R Z4737 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1270 121),(R Z5727 u109 109),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R Z2506 u104 104) 112),(R (R Z6829 u28 28) u30 30),(R u112 (R Z2506 u104 104) 112),(R u112 (R Z2506 u104 104) 112)⟩,⟨Z3575,(R (R Z7596 u30 30) u64 64),Z3575,Z3575⟩⟩,⟨⟨(R u68 Z581 68),(R Z4889 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1600 u91 91) u96 96),Z6094,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u53 Z2735 53),(R (R Z6998 u30 30) u111 111),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3783,(R (R Z7753 u30 30) u64 64),Z3783,Z3783⟩⟩,⟨⟨(R u32 Z770 32),(R Z5225 u106 106),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u68 Z1853 68),Z6402,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u60 (R u57 Z2949 57) 60),(R (R Z7171 u64 64) u111 111),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩,(R Z4026 u78 78)⟩⟩,⟨⟨⟨Z175,(R Z4554 u106 106),Z175,Z175⟩,⟨(R u86 Z1116 86),(R Z5549 u106 106),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z2223,(R Z6674 u46 46),Z2223,Z2223⟩,⟨Z3390,(R Z7419 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4776 u78 78) u109 109),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1329,(R (R Z5767 u106 106) u109 109),Z1329,Z1329⟩,⟨Z2600,(R (R Z6880 u46 46) u64 64),Z2600,Z2600⟩,⟨Z3632,(R (R Z7646 u30 30) u104 104),Z3632,Z3632⟩⟩,⟨⟨Z620,(R Z4942 u106 106),Z620,Z620⟩,⟨(R u65 Z1698 65),(R Z6166 u64 64),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2817 53),Z7037,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3841,(R (R Z7790 u31 31) u64 64),Z3841,Z3841⟩⟩,⟨⟨Z879,(R Z5268 u106 106),Z879,Z879⟩,⟨Z1937,(R Z6470 u104 104),Z1937,Z1937⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),Z7197,(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩,(R Z4083 u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29805 ok29805)
