import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s16221 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1153030366190682132) (lf 90117) (lf 90117)) (lf 103915996995733) (lf 958547) (lf 6040272924)) (node (node (lf 84671925944459) (lf 103365905481776) (lf 84671925944459) (lf 84671925944459)) (lf 97926681115943860034904068) (lf 1720444884831944766) (lf 918833286473154612)) (node (node (lf 10256777044238822162438) (lf 103365904678960) (lf 10256777044238822162438) (lf 10256777044238822162438)) (lf 14430150867) (lf 3342661) (lf 138546921832506)) (node (lf 88858040197222780681601030) (lf 12765696388194831515674) (lf 94566925910060) (lf 103364831592462))) (node (node (node (lf 1597579) (lf 846777895082197014) (lf 1597579) (lf 1597579)) (lf 31339772698647) (lf 2007157) (lf 138546921832476)) (node (node (lf 1187857) (lf 108862389141566) (lf 1187857) (lf 1187857)) (lf 1646665) (lf 3244301) (lf 963882476215304246)) (node (node (lf 10805780629) (lf 1153040263674527792) (lf 10805780629) (lf 10805780629)) (lf 134704738771093) (lf 3391835) (lf 116556689047636)) (node (lf 11342766245) (lf 69825364451415) (lf 954862082686615559) (lf 990893082621181966))) (node (node (node (lf 581639) (lf 87971265495066) (lf 581639) (lf 581639)) (lf 101716906541208) (lf 974951) (lf 3892756526)) (node (node (lf 1204243) (lf 122060555944030) (lf 1204243) (lf 1204243)) (lf 14564270277) (lf 3326231) (lf 125351037190198)) (node (node (lf 14966595739) (lf 1153040264211398712) (lf 14966595739) (lf 14966595739)) (lf 135804250415303) (lf 3482023) (lf 990874390789013516)) (node (lf 97318390243469) (lf 128108474179749) (lf 116557158858836) (lf 1153040261392826382))) (node (node (node (lf 1646725) (lf 999883785980330010) (lf 1646725) (lf 1646725)) (lf 34638576148527) (lf 1007675) (lf 117656200593454)) (node (node (lf 46731190542357) (lf 1153018272770555942) (lf 46731190542357) (lf 46731190542357)) (lf 44535523139655) (lf 3473719) (lf 8456355898)) (node (node (lf 12013838499) (lf 120959567183934) (lf 12013838499) (lf 12013838499)) (lf 53332287348821) (lf 3506557) (lf 972880883000999948)) (node (lf 97318323159184) (lf 614443) (lf 98964502642716) (lf 846773496901402644)))) (node (node (node (node (lf 155659) (lf 140752253517844) (lf 155659) (lf 155659)) (lf 101716973625493) (lf 974899) (lf 8456192028)) (node (node (lf 81000833945388945089052676) (lf 103366442352696) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 8412634141899923931268) (lf 3293443) (lf 98962489688116)) (node (node (lf 963853893275631750) (lf 972880885416919088) (lf 963853893275631750) (lf 963853893275631750)) (lf 14430134419) (lf 3260743) (lf 116554675683406)) (node (lf 11275657350) (lf 16913244372) (lf 9060139054) (lf 1044923084010487822))) (node (node (node (lf 7158066364012550996100) (lf 936852086653059094) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 93696104730988573316399126) (lf 958517) (lf 94564442882092)) (node (node (lf 3288473613) (lf 17181179966) (lf 3288473613) (lf 3288473613)) (lf 7047028807) (lf 3244303) (lf 6040436790)) (node (node (lf 14563942553) (lf 882808893406216248) (lf 14563942553) (lf 14563942553)) (lf 9003002018649834406036) (lf 3318163) (lf 117654187360342)) (node (lf 11879653541) (lf 53332690018385) (lf 98964973010996) (lf 972880883135217678))) (node (node (node (lf 1630343) (lf 990888685379911706) (lf 1630343) (lf 1630343)) (lf 11585104749883086422042) (lf 8523800663) (lf 138546787041326)) (node (node (lf 10134659219) (lf 140753058922600) (lf 10134659219) (lf 10134659219)) (lf 15638143177) (lf 3490077) (lf 138546787385398)) (node (node (lf 14966546583) (lf 107764756545598) (lf 14966546583) (lf 14966546583)) (lf 122609976631447) (lf 3408249) (lf 87970325970956)) (node (lf 96768634421388) (lf 134155788124324) (lf 125353252077668) (lf 720658413683654676))) (node (node (node (lf 1384601) (lf 999920073890840602) (lf 1384601) (lf 1384601)) (lf 4228325425) (lf 208915598884972) (lf 138546921832494)) (node (node (lf 83418980840614172431630340) (lf 103365233590310) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 52232104501263) (lf 3473723) (lf 1135023662652096570)) (node (node (lf 55528357404707) (lf 999917870841004094) (lf 55528357404707) (lf 55528357404707)) (lf 6510288921) (lf 3408255) (lf 140750105968652)) (node (lf 3959873587) (lf 7315693613) (lf 116553870131228) (lf 990893083023835156)))) (node (node (node (node (lf 548899) (lf 103364831658006) (lf 548899) (lf 548899)) (lf 6936804533563976614036) (lf 111830139851395718072385586) (lf 963886874261880860)) (node (node (lf 918813498284261508) (lf 107764757299268) (lf 918813498284261508) (lf 918813498284261508)) (lf 98530627489893313900199942) (lf 3547567) (lf 116553870164022)) (node (node (lf 5972893719) (lf 140750106263600) (lf 5972893719) (lf 5972893719)) (lf 119311307530437) (lf 3342673) (lf 6443188302)) (node (lf 3288670247) (lf 1826911) (lf 117656804573230) (lf 990883187016384526))) (node (node (node (lf 565253) (lf 120956345892886) (lf 565253) (lf 565253)) (lf 3825655849) (lf 16980549861) (lf 94564040261676)) (node (node (lf 10805715087) (lf 120959567921222) (lf 10805715087) (lf 10805715087)) (lf 5973352521) (lf 3195157) (lf 116554675683382)) (node (node (lf 10404224881745549475850) (lf 999902483718062136) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 52232775720983) (lf 3514795) (lf 125351171489882)) (node (lf 15637815465) (lf 827491) (lf 8926117946) (lf 140747018321934))) (node (node (node (lf 598041) (lf 1153022670011826202) (lf 598041) (lf 598041)) (lf 16912982196) (lf 7047159865) (lf 6040272942)) (node (node (lf 10403111059) (lf 846777896021721124) (lf 10403111059) (lf 10403111059)) (lf 44535388872717) (lf 3260709) (lf 138546787434550)) (node (node (lf 999887088542466190) (lf 17181409342) (lf 999887088542466190) (lf 999887088542466190)) (lf 135804653068439) (lf 3539321) (lf 7231862344203410636812)) (node (lf 26941189316623) (lf 1908841) (lf 94561624227868) (lf 1153006176934510612))) (node (node (node (lf 1006739467) (lf 828752502127525924) (lf 1006739467) (lf 1006739467)) (lf 1597507) (lf 140754468896988) (lf 98962086740020)) (node (node (lf 954846693886673028) (lf 140750106181670) (lf 954846693886673028) (lf 954846693886673028)) (lf 12396576851988690042896) (lf 3375425) (lf 117656200593466)) (node (node (lf 99517413499043) (lf 140752387293246) (lf 99517413499043) (lf 99517413499043)) (lf 977398781112287384) (lf 3539327) (lf 990906276626694156)) (node (lf 98968060313746) (lf 2105553) (lf 125351036895260) (lf 120958896734228)))) (node (node (node (node (lf 1138823) (lf 140748227002390) (lf 1138823) (lf 1138823)) (lf 9002857884217955877012) (lf 2023635) (lf 117656200593436)) (node (node (lf 9961448974183116652550) (lf 14765490336) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 963880284776317062) (lf 3227913) (lf 125351036928054)) (node (node (lf 10268893333) (lf 1153029268558086192) (lf 10268893333) (lf 10268893333)) (lf 134705007239381) (lf 3227993) (lf 963886874530332756)) (node (lf 3825541157) (lf 53332690001999) (lf 98964972421172) (lf 990888684574605326))) (node (node (node (lf 1613957) (lf 990906277297782806) (lf 1613957) (lf 1613957)) (lf 12416614568) (lf 16443547829) (lf 94564040425516)) (node (node (lf 11879456909) (lf 120960239009872) (lf 11879456909) (lf 11879456909)) (lf 14027399367) (lf 3162391) (lf 117653784674358)) (node (node (lf 156132597514252) (lf 140749836894264) (lf 156132597514252) (lf 156132597514252)) (lf 119311441748119) (lf 3457383) (lf 138546921832550)) (node (lf 3959791659) (lf 107598678076773038304280644) (lf 8926511162) (lf 8560181040999756775438))) (node (node (node (lf 1253511) (lf 999902481704796186) (lf 1253511) (lf 1253511)) (lf 8523341883) (lf 1693418338057388088) (lf 112158642372654)) (node (node (lf 14161240211) (lf 120957285416996) (lf 14161240211) (lf 14161240211)) (lf 121509793800333) (lf 3309863) (lf 112158642372666)) (node (node (lf 122056126677134) (lf 140751985410136) (lf 122056126677134) (lf 122056126677134)) (lf 9076798002144061571222) (lf 3391869) (lf 846777894411108364)) (node (lf 26941189365801) (lf 893003) (lf 3892690972) (lf 936836693356052500))) (node (node (node (lf 5033385995) (lf 103365234393126) (lf 5033385995) (lf 5033385995)) (lf 115462010077379) (lf 139104597278908) (lf 98964502659124)) (node (node (lf 10256632912558071889926) (lf 1153035864956862502) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 6107603027) (lf 3178821) (lf 138546787385402)) (node (node (lf 6641602578041397330052) (lf 140752254074968) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 119311240331416) (lf 3624108037) (lf 1153043559793541132)) (node (lf 103916265447603) (lf 17248886961) (lf 112155286781980) (lf 120956211675156))))) (node (node (node (node (node (lf 90119) (lf 990906277163565076) (lf 90119) (lf 90119)) (lf 99517816152213) (lf 958515) (lf 6442926108)) (node (node (lf 1155085) (lf 936845490254381104) (lf 1155085) (lf 1155085)) (lf 117111747289283) (lf 14093884496544902398014) (lf 963869282344288308)) (node (node (lf 118207768879251) (lf 882808892869345328) (lf 118207768879251) (lf 118207768879251)) (lf 14295916739) (lf 3162439) (lf 963882478899740748)) (node (lf 88859811084653856798556166) (lf 104576584825607806998102042) (lf 94566925942828) (lf 87970460188686))) (node (node (node (lf 1335443) (lf 990893083158052886) (lf 1335443) (lf 1335443)) (lf 34638307581975) (lf 1024117) (lf 94561892745260)) (node (node (lf 1140973581) (lf 114359947362366) (lf 1140973581) (lf 1140973581)) (lf 4899528773) (lf 3260685) (lf 112156226453558)) (node (node (lf 12416393365) (lf 140752253747248) (lf 12416393365) (lf 12416393365)) (lf 121510330671253) (lf 3440987) (lf 9298185950421209350228)) (node (lf 11879653543) (lf 69825364451407) (lf 98964972716084) (lf 1153022669206519822))) (node (node (node (lf 1171591) (lf 120957017735194) (lf 1171591) (lf 1171591)) (lf 11585104751532957909034) (lf 974935) (lf 112155286749230)) (node (node (lf 1543675923) (lf 127558114082920) (lf 1543675923) (lf 1543675923)) (lf 15638012101) (lf 3244315) (lf 8456454198)) (node (node (lf 10805764239) (lf 999920075904106552) (lf 10805764239) (lf 10805764239)) (lf 119311441649815) (lf 3424627) (lf 990876589812301836)) (node (lf 103915728511117) (lf 134155989721284) (lf 125353251864672) (lf 140752253468686))) (node (node (node (lf 1253521) (lf 140747823628314) (lf 1253521) (lf 1253521)) (lf 69823216705591) (lf 1711436586065756268) (lf 8456454190)) (node (node (lf 46732801187861) (lf 846777896155938854) (lf 46732801187861) (lf 46732801187861)) (lf 52232238784583) (lf 3359035) (lf 963886874261880890)) (node (node (lf 12013854883) (lf 120960238354494) (lf 12013854883) (lf 12013854883)) (lf 6510288983) (lf 3539325) (lf 120958896668684)) (node (lf 1466419) (lf 13355992207900459745322) (lf 3892756508) (lf 990888684977258516)))) (node (node (node (node (lf 286731) (lf 1153043560330412052) (lf 286731) (lf 286731)) (lf 134702591025317) (lf 811091) (lf 112158642372636)) (node (node (lf 81000834017446539126980612) (lf 120958628397112) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 8412670170696942895236) (lf 3326211) (lf 98964502954036)) (node (node (lf 1253401) (lf 120958896963632) (lf 1253401) (lf 1253401)) (lf 1744981) (lf 3342663) (lf 117653784674382)) (node (lf 11208507526) (lf 16913244364) (lf 8925954094) (lf 140748226936846))) (node (node (node (lf 106501) (lf 972880883672088598) (lf 106501) (lf 106501)) (lf 1515577) (lf 8389566565) (lf 1026915279751790636)) (node (node (lf 5435957261) (lf 936856485370658884) (lf 5435957261) (lf 5435957261)) (lf 5436416069) (lf 3260687) (lf 6443089974)) (node (node (lf 14564139161) (lf 936852088934760504) (lf 14564139161) (lf 14564139161)) (lf 9002984002601856041108) (lf 3375457) (lf 117656200626262)) (node (lf 12416524453) (lf 193520556818520) (lf 8925954102) (lf 120958896685070))) (node (node (node (lf 204807) (lf 1153018271965249562) (lf 204807) (lf 204807)) (lf 94905178124557991190806554) (lf 8523800631) (lf 8456159278)) (node (node (lf 10403094675) (lf 846773497975144484) (lf 10403094675) (lf 10403094675)) (lf 6107537483) (lf 3522845) (lf 8456503350)) (node (node (lf 14966546575) (lf 118759872987198) (lf 14966546575) (lf 14966546575)) (lf 118211661586583) (lf 3424633) (lf 936836692819181580)) (node (lf 103365905588364) (lf 57731273252903) (lf 125353386295396) (lf 990874391325884436))) (node (node (node (lf 1646745) (lf 140752253567002) (lf 1646745) (lf 1646745)) (lf 175926021652528) (lf 1711436586065756268) (lf 98959939256372)) (node (node (lf 117110136283283) (lf 936852087726800934) (lf 117110136283283) (lf 117110136283283)) (lf 1712209) (lf 3506491) (lf 116556688949306)) (node (node (lf 88253503491431971867082756) (lf 140751984590910) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103971162662587912732344344) (lf 3441023) (lf 120955674804236)) (node (lf 3959840787) (lf 8389500973) (lf 117653515976732) (lf 1153022669609173012)))) (node (node (node (node (lf 77978150488493595035746308) (lf 87970997059606) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 9002857885867424759972) (lf 2023669) (lf 116556688949276)) (node (node (lf 918828891447050372) (lf 108864268927046) (lf 918828891447050372) (lf 918828891447050372)) (lf 98531217785703672605851654) (lf 3383707) (lf 117653516009526)) (node (node (lf 3825410069) (lf 120958090723376) (lf 3825410069) (lf 3825410069)) (lf 121510330785989) (lf 3375445) (lf 8456454222)) (node (lf 3825541159) (lf 53332690034775) (lf 8926216238) (lf 1153012773601722382))) (node (node (node (lf 1155205) (lf 140747555192854) (lf 1155205) (lf 1155205)) (lf 466999) (lf 16980549845) (lf 94564442914860)) (node (node (lf 11879456911) (lf 1044943975939375174) (lf 11879456911) (lf 11879456911)) (lf 7047094345) (lf 3227925) (lf 1026937269984591926)) (node (node (lf 10404368996933625331722) (lf 1044938479991849016) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 48934106488855) (lf 3539297) (lf 8456552538)) (node (lf 15637881001) (lf 843875) (lf 8926216250) (lf 1153029266276384782))) (node (node (node (lf 598057) (lf 103364428283930) (lf 598057) (lf 598057)) (lf 16912982188) (lf 1693418338862825560) (lf 6442926126)) (node (node (lf 12013723795) (lf 990893084097576996) (lf 12013723795) (lf 12013723795)) (lf 121510062301381) (lf 3326245) (lf 138546921832502)) (node (node (lf 122056529363094) (lf 140750643232836) (lf 122056529363094) (lf 122056529363094)) (lf 135804116066455) (lf 3187075) (lf 846773496364531724)) (node (lf 34637904994319) (lf 7047274597) (lf 94561892663324) (lf 828750302298963988))) (node (node (node (lf 1812045835) (lf 103365100175396) (lf 1812045835) (lf 1812045835)) (lf 4765294659) (lf 140754468896956) (lf 98962489393204)) (node (node (lf 954862087049461892) (lf 120957419634726) (lf 954862087049461892) (lf 954862087049461892)) (lf 14027432137) (lf 3408193) (lf 6443188282)) (node (node (lf 99517413531813) (lf 7674737355146901635140) (lf 99517413531813) (lf 99517413531813)) (lf 119311374647448) (lf 116557158711303) (lf 990910674673270796)) (node (lf 1482805) (lf 2105521) (lf 6845546524) (lf 999902481302142996)))) (node (node (node (node (lf 1204359) (lf 990883187553255446) (lf 1204359) (lf 1204359)) (lf 9002857885867424645268) (lf 2023603) (lf 6443188252)) (node (node (lf 9961593089371192508422) (lf 122058408460382) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 109964519030918) (lf 3260681) (lf 6845579318)) (node (node (lf 10805780631) (lf 1153030368069730352) (lf 10805780631) (lf 10805780631)) (lf 121510599237781) (lf 3277145) (lf 963886876946251860)) (node (lf 3825606697) (lf 69825498701911) (lf 98964972453940) (lf 1153018271159943182))) (node (node (node (lf 122887) (lf 1153035863883120662) (lf 122887) (lf 122887)) (lf 12416614552) (lf 16443416757) (lf 7896161321232462676012)) (node (node (lf 14026940557) (lf 140751448309840) (lf 14026940557) (lf 14026940557)) (lf 14564270279) (lf 3211543) (lf 117654187327542)) (node (node (lf 156132597465100) (lf 1153030368606601272) (lf 156132597465100) (lf 156132597465100)) (lf 122610110881991) (lf 3391851) (lf 720654015100207116)) (node (lf 3959808043) (lf 107598678076773038304280612) (lf 125353251864654) (lf 1153030365788028942))) (node (node (node (lf 1187973) (lf 1044938477978583066) (lf 1187973) (lf 1187973)) (lf 4228309039) (lf 1024123) (lf 8456355886)) (node (node (lf 7748434236364146507923) (lf 140752253648932) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 120960239378628) (lf 3326247) (lf 6040436794)) (node (node (lf 10805772432) (lf 17181671612) (lf 10805772432) (lf 10805772432)) (lf 9076770979996205891734) (lf 3416479) (lf 990893082486964236)) (node (lf 3288719405) (lf 892971) (lf 8456093724) (lf 120957017686036))) (node (node (node (lf 9597722763) (lf 120957420437542) (lf 9597722763) (lf 9597722763)) (lf 97926090784102505085681668) (lf 1720444884832141406) (lf 963869282075623476)) (node (node (lf 10256777027746147745798) (lf 846777896827027504) (lf 10256777027746147745798) (lf 10256777027746147745798)) (lf 6107619411) (lf 3195205) (lf 8456503354)) (node (node (lf 8412490009117514285188) (lf 140752388325470) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12765696389844703002698) (lf 3624108039) (lf 1153002877996924942)) (node (lf 101716973740197) (lf 17248690353) (lf 5234966556) (lf 999880487445446676))))) (node (node (node (node (node (lf 155655) (lf 990910675210141716) (lf 155655) (lf 155655)) (lf 103916265447589) (lf 974947) (lf 125351036928028)) (node (node (lf 24740957921293) (lf 120958091526192) (lf 24740957921293) (lf 24740957921293)) (lf 125908377247941) (lf 2105596) (lf 963869282746941492)) (node (node (lf 14429659287) (lf 891816092124102704) (lf 14429659287) (lf 14429659287)) (lf 14295916691) (lf 3211591) (lf 112158642536524)) (node (lf 92370185240710) (lf 139103053717709) (lf 94566926499884) (lf 936836692953399310))) (node (node (node (lf 1597587) (lf 1153022669743390742) (lf 1597587) (lf 1597587)) (lf 93696104730989123407855654) (lf 958565) (lf 94563234922540)) (node (node (lf 3288473615) (lf 14765260862) (lf 3288473615) (lf 3288473615)) (lf 5436416071) (lf 3162383) (lf 112156629106742)) (node (node (lf 14563877013) (lf 1153043562209460272) (lf 14563877013) (lf 14563877013)) (lf 134705007206549) (lf 3490139) (lf 1026937271729553492)) (node (lf 12416524455) (lf 69825364418639) (lf 1026919680013271092) (lf 103363622977550))) (node (node (node (lf 1237127) (lf 140748227035162) (lf 1237127) (lf 1237127)) (lf 11585104751532957909018) (lf 974903) (lf 5234933806)) (node (node (lf 1812111379) (lf 17181671584) (lf 1812111379) (lf 1812111379)) (lf 14564335817) (lf 3277083) (lf 125351037239350)) (node (node (lf 14966595735) (lf 140752253812792) (lf 14966595735) (lf 14966595735)) (lf 135804250415255) (lf 3252619) (lf 792721504743063564)) (node (lf 103915460010125) (lf 134155989721252) (lf 125351037239303) (lf 1153043559927758862))) (node (node (node (lf 1384593) (lf 990906277566218266) (lf 1384593) (lf 1384593)) (lf 69823216705583) (lf 1711436586065756268) (lf 8456503342)) (node (node (lf 83417800140907063963435012) (lf 990893084231794726) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 44535523106831) (lf 3391803) (lf 116554273030202)) (node (node (lf 97867676287139) (lf 140751447654462) (lf 97867676287139) (lf 97867676287139)) (lf 6510288981) (lf 3359103) (lf 999902480765272076)) (node (lf 3691421747) (lf 8389501029) (lf 112155286749212) (lf 1153018271562596372)))) (node (node (node (node (lf 548875) (lf 990876590483390486) (lf 548875) (lf 548875)) (lf 134702591025301) (lf 811059) (lf 116553870327836)) (node (node (lf 112711552835723) (lf 140749837697080) (lf 112711552835723) (lf 112711552835723)) (lf 8412670172896167501956) (lf 3416479) (lf 98964503003188)) (node (node (lf 1677910037) (lf 999902483181191216) (lf 1677910037) (lf 1677910037)) (lf 48933972254741) (lf 3178833) (lf 117654187327566)) (node (lf 1384489) (lf 138553297895628) (lf 8926117934) (lf 1153011674090078222))) (node (node (node (lf 172037) (lf 120958896750614) (lf 172037) (lf 172037)) (lf 3825655861) (lf 8389566549) (lf 1135001672419295276)) (node (node (lf 5436219409) (lf 972885282389688388) (lf 5436219409) (lf 5436219409)) (lf 5973286981) (lf 3326223) (lf 8456355894)) (node (node (lf 1269787) (lf 972880885953790008) (lf 1269787) (lf 1269787)) (lf 1761367) (lf 3408225) (lf 117656200675414)) (node (lf 15637749925) (lf 193520556818512) (lf 116557158711350) (lf 140750105985038))) (node (node (node (lf 598023) (lf 846777895350632474) (lf 598023) (lf 598023)) (lf 139100905971885) (lf 7986798647) (lf 112155286781998)) (node (node (lf 12013707411) (lf 990888686051000356) (lf 12013707411) (lf 12013707411)) (lf 6107553867) (lf 3195173) (lf 1135032458745249846)) (node (node (lf 14966513807) (lf 14765490238) (lf 14966513807) (lf 14966513807)) (lf 135804653068487) (lf 3449251) (lf 120957017620492)) (node (lf 846773498580074636) (lf 13208400238713586335814) (lf 8926511206) (lf 1153003977911222292))) (node (node (node (lf 1646761) (lf 1153043560733065242) (lf 1646761) (lf 1646761)) (lf 21475344440) (lf 141304224719069) (lf 98961281433652)) (node (node (lf 117110136316053) (lf 972880884745830438) (lf 117110136316053) (lf 117110136316053)) (lf 53331750412365) (lf 3522875) (lf 117653784674362)) (node (node (lf 88255274378863047984037892) (lf 127558113624126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 119311441764553) (lf 3473791) (lf 999876089398935564)) (node (lf 12148170915) (lf 7315497005) (lf 6040240156) (lf 103364025630740)))) (node (node (node (node (lf 1138821) (lf 936836693490270230) (lf 1138821) (lf 1138821)) (lf 9002857885867424759956) (lf 2007251) (lf 117653784674332)) (node (node (lf 918828891648401540) (lf 114361827065936) (lf 918828891648401540) (lf 918828891648401540)) (lf 98531217821732469624815622) (lf 3178761) (lf 6040272950)) (node (node (lf 5972893717) (lf 140749300023344) (lf 5972893717) (lf 5972893717)) (lf 121510330785941) (lf 3178841) (lf 8456503374)) (node (lf 7046766631) (lf 53332690034767) (lf 125353251864622) (lf 846773496498749454))) (node (node (node (lf 1220741) (lf 1153029266813255702) (lf 1220741) (lf 1220741)) (lf 466997) (lf 16980549813) (lf 1026915279751823404)) (node (node (lf 14026940559) (lf 140750777221190) (lf 14026940559) (lf 14026940559)) (lf 7047159881) (lf 3277077) (lf 1135023662652096566)) (node (node (lf 10403070090) (lf 140750106329144) (lf 10403070090) (lf 10403070090)) (lf 52232641372183) (lf 3375461) (lf 138546921832544)) (node (lf 3154485291) (lf 1876069) (lf 125353251864634) (lf 7969885230639977381902))) (node (node (node (lf 79791760605869320014184452) (lf 972880883940524058) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (lf 4228341815) (lf 1693418338862825528) (lf 138546787074094)) (node (node (lf 14161207443) (lf 103365099372580) (lf 14161207443) (lf 14161207443)) (lf 114912724033677) (lf 3227943) (lf 963882476215304250)) (node (node (lf 122056529363086) (lf 140750777450566) (lf 122056529363086) (lf 122056529363086)) (lf 9076798002144061571270) (lf 3219847) (lf 990888684440387596)) (node (lf 34637770711055) (lf 7047258153) (lf 94566456066076) (lf 103364831641620))) (node (node (node (lf 1812062219) (lf 1044925284241702948) (lf 1812062219) (lf 1812062219)) (lf 5033746499) (lf 1153060609204125884) (lf 98962892046388)) (node (node (lf 954862087250813060) (lf 140748628934694) (lf 954862087250813060) (lf 954862087250813060)) (lf 14027432081) (lf 3522881) (lf 8456454202)) (node (node (lf 125906229469349) (lf 8191327255104513048646) (lf 125906229469349) (lf 125906229469349)) (lf 977398781112287384) (lf 8925855772) (lf 999920072951316492)) (node (lf 31339638464533) (lf 1712305) (lf 138546787041308) (lf 1044938477575929876)))) (node (node (node (node (lf 1204363) (lf 846773497035620374) (lf 1204363) (lf 1204363)) (lf 34638441930791) (lf 1728691) (lf 8456454172)) (node (node (lf 9961593105863934074886) (lf 127555966599272) (lf 9961593105863934074886) (lf 9961593105863934074886)) (lf 963880284776317062) (lf 3326217) (lf 138546787074102)) (node (node (lf 12416393367) (lf 990906279042613296) (lf 12416393367) (lf 12416393367)) (lf 134704738771141) (lf 3342681) (lf 116554675732564)) (node (lf 7046832169) (lf 69825498701903) (lf 98964972617780) (lf 846777894545326094))) (node (node (node (lf 188423) (lf 140752253534230) (lf 188423) (lf 188423)) (lf 101716906541208) (lf 2023543) (lf 1026915281496997932)) (node (node (lf 11879587985) (lf 120960775880792) (lf 11879587985) (lf 11879587985)) (lf 15638012103) (lf 3227927) (lf 117656200593462)) (node (node (lf 10805797015) (lf 990906279579484216) (lf 10805797015) (lf 10805797015)) (lf 135804653084887) (lf 3457387) (lf 6493893502061884063756)) (node (lf 1417261) (lf 134705812644037) (lf 1026937272199315540) (lf 990906276760911886))) (node (node (node (lf 1253509) (lf 140750106083354) (lf 1253509) (lf 1253509)) (lf 8523341879) (lf 1040507) (lf 1026937269984591918)) (node (node (lf 1220629) (lf 846773498109362214) (lf 1220629) (lf 1220629)) (lf 114362968211596) (lf 3424565) (lf 6443089978)) (node (node (lf 2617548835) (lf 140752388063326) (lf 2617548835) (lf 2617548835)) (lf 9076798002144061472918) (lf 3441021) (lf 1153022669072302092)) (node (lf 3288703017) (lf 811083) (lf 98959670804508) (lf 140748226986004))) (node (node (node (lf 10403029131) (lf 140748629737510) (lf 10403029131) (lf 10403029131)) (lf 97926681079912863791333380) (lf 1720444884832141374) (lf 98962489425972)) (node (node (lf 84023517546404981246148614) (lf 990893084902883376) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 6107586627) (lf 3227973) (lf 1135032458745249850)) (node (lf 8412526037914533249156) (lf 12765696389844703002650) (lf 3892543493) (lf 1153003977508569102)) (node (lf 101716973740181) (lf 140753059315888) (lf 116553870163996) (lf 140747420975124))))) (node (node (node (node (node (lf 548871) (lf 999920073488187412) (lf 548871) (lf 548871)) (lf 103916265447573) (lf 974931) (lf 138546787074076)) (node (node (lf 42334217805837) (lf 140749300826160) (lf 42334217805837) (lf 42334217805837)) (lf 7822338331541218279556) (lf 3260675) (lf 963869284760207412)) (node (node (lf 14429642899) (lf 936852088397889584) (lf 14429642899) (lf 14429642899)) (lf 14430134467) (lf 3227975) (lf 116554273030222)) (node (lf 92370185240710) (lf 14832795852) (lf 8925921326) (lf 120957017636878))) (node (node (node (lf 1597603) (lf 103364159848470) (lf 1597603) (lf 1597603)) (lf 93696104730989123407855638) (lf 958549) (lf 94564040228908)) (node (node (lf 5435957263) (lf 122056528871486) (lf 5435957263) (lf 5435957263)) (lf 5973286983) (lf 3211535) (lf 112158642372662)) (node (node (lf 12416458905) (lf 103366441549880) (lf 12416458905) (lf 12416458905)) (lf 9003002018649834406084) (lf 3539291) (lf 1135023662786642004)) (node (lf 15637749927) (lf 1827030) (lf 1135006071070359604) (lf 936852086116188174))) (node (node (node (lf 1368199) (lf 846773497304055834) (lf 1368199) (lf 1368199)) (lf 11585104751532957843482) (lf 8523800679) (lf 6040240174)) (node (node (lf 1812127763) (lf 140752387833950) (lf 1812127763) (lf 1812127763)) (lf 15638077641) (lf 3375389) (lf 6845890614)) (node (node (lf 14966595727) (lf 1153043562746331192) (lf 14966595727) (lf 14966595727)) (lf 122609976631495) (lf 3375481) (lf 103364831576076)) (node (lf 103365905588388) (lf 127558718357668) (lf 125353386082400) (lf 1153049057485979662))) (node (node (node (lf 1646737) (lf 990910675612794906) (lf 1646737) (lf 1646737)) (lf 69823216672815) (lf 208915598884980) (lf 8456552494)) (node (node (lf 83418980732527781374738436) (lf 1153022670817132582) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 52232238784527) (lf 3440955) (lf 116554675683386)) (node (node (lf 1351717) (lf 120960775290942) (lf 1351717) (lf 1351717)) (lf 6510288969) (lf 3383707) (lf 1044938477039058956)) (node (lf 3959857203) (lf 7315693645) (lf 5234933788) (lf 846777894947979284)))) (node (node (node (node (lf 286739) (lf 828750302433181718) (lf 286739) (lf 286739)) (lf 103915996881045) (lf 679987) (lf 8456355868)) (node (node (lf 774698310208405636) (lf 12617777214) (lf 774698310208405636) (lf 774698310208405636)) (lf 1630279) (lf 3514795) (lf 112155286782006)) (node (node (lf 3825410071) (lf 1044938479454978096) (lf 3825410071) (lf 3825410071)) (lf 12544308436063486623764) (lf 3244369) (lf 117656200593486)) (node (lf 2751782949) (lf 138553297895628) (lf 116557158711342) (lf 846767998940528654))) (node (node (node (lf 303109) (lf 140750106050582) (lf 303109) (lf 303109)) (lf 3825655861) (lf 8389566517) (lf 94566456148012)) (node (node (lf 9731956877) (lf 140750643003460) (lf 9731956877) (lf 9731956877)) (lf 7047028805) (lf 3178773) (lf 116554273030198)) (node (node (lf 50031738724379) (lf 120958897029176) (lf 50031738724379) (lf 50031738724379)) (lf 52232775721031) (lf 3490145) (lf 8456503386)) (node (lf 12416589993) (lf 1585320401457315920) (lf 125353251864630) (lf 120955809021966))) (node (node (node (lf 598033) (lf 990893083426488346) (lf 598033) (lf 598033)) (lf 12685050028) (lf 7986667575) (lf 5234966574)) (node (node (lf 14161191059) (lf 1153018272636338212) (lf 14161191059) (lf 14161191059)) (lf 1679437) (lf 3227941) (lf 125352782102582)) (node (node (lf 87971266216078) (lf 127555966140478) (lf 87971266216078) (lf 87971266216078)) (lf 122609976533143) (lf 3506553) (lf 140748226920460)) (node (lf 34637904994343) (lf 13208400238713586335782) (lf 138547391611004) (lf 990876590349172756))) (node (node (node (lf 7379454317793767374980) (lf 792723705108496420) (lf 7379454317793767374980) (lf 7379454317793767374980)) (lf 21475344432) (lf 141304224522429) (lf 954862082686631988)) (node (node (lf 810731505810817156) (lf 120958896881702) (lf 810731505810817156) (lf 810731505810817156)) (lf 101553310987325458780586000) (lf 3350935) (lf 117654187327546)) (node (node (lf 88255274414891845003001860) (lf 17181671486) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 119311374647496) (lf 3506559) (lf 140746884104204)) (node (lf 12148170899) (lf 2105577) (lf 6442893340) (lf 972880883537870868)))) (node (node (node (node (lf 1204357) (lf 120957017702422) (lf 1204357) (lf 1204357)) (lf 9002839869819446395028) (lf 2007219) (lf 117654187327516)) (node (node (lf 1171471) (lf 118759873577048) (lf 1171471) (lf 1171471)) (lf 98531217821735768226848774) (lf 3211529) (lf 6442926134)) (node (node (lf 5973155865) (lf 7969876242132420296752) (lf 5973155865) (lf 5973155865)) (lf 121510599237829) (lf 3211609) (lf 8456552526)) (node (lf 3288670245) (lf 69825498701915) (lf 8926511150) (lf 7674638246268285353998))) (node (node (node (lf 1351813) (lf 1153030366324899862) (lf 1351813) (lf 1351813)) (lf 101716906541208) (lf 16443547861) (lf 94566456180780)) (node (node (lf 10805715085) (lf 972891879459455056) (lf 10805715085) (lf 10805715085)) (lf 13490512069) (lf 3326229) (lf 116556688949302)) (node (node (lf 15944730714125) (lf 120958627594296) (lf 15944730714125) (lf 15944730714125)) (lf 122610110882003) (lf 3424615) (lf 125352782119012)) (node (lf 3020251171) (lf 57731139018789) (lf 138547391594554) (lf 990900779202691086))) (node (node (node (lf 1187975) (lf 120958896783386) (lf 1187975) (lf 1187975)) (lf 4228341807) (lf 1693418338862694456) (lf 8456192046)) (node (node (lf 12013756563) (lf 140750106165284) (lf 12013756563) (lf 12013756563)) (lf 121510062301325) (lf 3260711) (lf 112156629106746)) (node (node (lf 122056529330318) (lf 140751448539216) (lf 122056529330318) (lf 122056529330318)) (lf 8191327264458147414166) (lf 3375485) (lf 1153018271025725452)) (node (lf 1450033) (lf 128108407095464) (lf 3624255516) (lf 87970862841876))) (node (node (node (lf 2885902347) (lf 140748495519780) (lf 2885902347) (lf 2885902347)) (lf 13356277955) (lf 140754468700348) (lf 1135006070465806388)) (node (node (lf 1237015) (lf 990906278371524646) (lf 1237015) (lf 1237015)) (lf 114912656949392) (lf 3547567) (lf 6845890618)) (node (node (lf 125906229502117) (lf 140752254009424) (lf 125906229502117) (lf 125906229502117)) (lf 119311374549144) (lf 98964972404764) (lf 140752253452300)) (node (lf 93091568007182266614972436) (lf 17248886993) (lf 8456159260) (lf 140750106034196)))) (node (node (node (node (lf 1335435) (lf 1153018271696814102) (lf 1335435) (lf 1335435)) (lf 34638441930775) (lf 135256306499762) (lf 8456503324)) (node (node (lf 79174434898054) (lf 17181409440) (lf 79174434898054) (lf 79174434898054)) (lf 117661167575174) (lf 3195149) (lf 8456192054)) (node (node (lf 14563877015) (lf 1153035865627951152) (lf 14563877015) (lf 14563877015)) (lf 119311307415701) (lf 3359067) (lf 116556688998484)) (node (lf 7046897705) (lf 52232909938767) (lf 954862085975212084) (lf 7305739393590442262542))) (node (node (node (lf 319495) (lf 103364831690778) (lf 319495) (lf 319495)) (lf 12416516248) (lf 1040503) (lf 98959670804526)) (node (node (lf 14027071633) (lf 140751985180760) (lf 14027071633) (lf 14027071633)) (lf 14027399365) (lf 3277079) (lf 6443188278)) (node (node (lf 10805797007) (lf 1153035866164822072) (lf 10805797007) (lf 10805797007)) (lf 122610110881943) (lf 3285391) (lf 6789041407241773760524)) (node (lf 26941055082509) (lf 134705812644005) (lf 1026937269984591879) (lf 1153035863346249742))) (node (node (node (lf 1384581) (lf 120956614328346) (lf 1384581) (lf 1384581)) (lf 8523341871) (lf 1007707) (lf 117653784674350)) (node (node (lf 46731190509587) (lf 990888686185218086) (lf 46731190509587) (lf 46731190509587)) (lf 120960239378572) (lf 3424567) (lf 6845743162)) (node (node (lf 11208532131) (lf 140753059151976) (lf 11208532131) (lf 11208532131)) (lf 1777753) (lf 3473789) (lf 103363488759820)) (node (lf 11879686313) (lf 811051) (lf 98959939239964) (lf 1153012774004375572))) (node (node (node (lf 10403045515) (lf 828759099197292592) (lf 10403045515) (lf 10403045515)) (lf 97926681115941660810297348) (lf 14093884496544902398014) (lf 98964502691892)) (node (node (lf 10256777044238889312262) (lf 1153022671488221232) (lf 10256777044238889312262) (lf 10256777044238889312262)) (lf 6107586579) (lf 3260741) (lf 8456552506)) (node (lf 56628540203047) (lf 12765696389844702937114) (lf 810742499852582956) (lf 792721504877281294)) (node (lf 103915996995749) (lf 974965) (lf 117653516009500) (lf 1153029266679037972))))))
set_option maxRecDepth 524288 in
private def p16221 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x140422b49f783d209124fac0b705b927ce180832893e3049c11f432785060c9a2a7c3730a9d27be258849493db05dc1e449eb8372091a4f4c44906c2279e23f8989075527960b881c68993132409c49e393be0eaa29dc53b0ad211ea4f0c3630755277e29589dd92fe11ea4edc01f03e127664de846493af09dc14c49cb88ca272c12249d5834e06124e9c27b09de01521dcc42507711526246854893a306ac11f49c7804a0a6a4dcc42507a611524d3c9b101dd14ee290848d0a75267e07e899b8972122a218c43107851476165851c8a3f147c1d54995886e0a141e1470d9372119a2aac38508e1153619d83768a970b2c1bd4545870a0a2a2a0c2cd06f514fe01c89a689071184241453b88b6266a27ac3a309e914c6230853a8a5300f438643cd87660f3228ec45f138d144622d89948833117420c45098246267a123c461048d0ee61d883b881cb00b4072416d805e05b20b7c02f02dd05ae017816a84fb00c413e427b806209ea13fc03104fd022e015808a811300ac04440fd807a03f207dc03d01f5040601e810081ff00f407f40f9807a03e2074c02d01d1026601d8098813700ec04d409d807602720c1c03f0305060601f8180850300c414040e7805a039a149c04105250a56020829485230104148429780820a5a23fc45d08fd121e29f848689ff14fc27f44d78a7e135a268c53f09a1128e29f84a2895714fc25545078a7e142227ec54509f913562a284d4897b151425e44b38a8a12ca27bc5450a0d132e27b84ca899314c426443e38a820f8a280c54d0a9513762a684dc89df13bc280450b89de147227dc4ef0a211366277850a893b14a426c44978aaa13ea02ac49d00a9125624b80548917125402a40138916004a243c48700251226244801284871184121424b88c2092a122c46104890926230824888d3116c234437f88be0dfa1c1c45f07050dee22f837a86fb117c1be438188be0e021ddc3b1077527360d18184936b01244da49ad834e26b214ec0350539062e023818a8537012414d429980920a6214fc049053d0626023818882f700dc0bd40938066024a048c033012103c601a80f081df00d4077409f8086027a079c03501e504260228108812b00cc04a40f5806a03d20bcc03702f105f601b817c851300e4144428780720a1a145c03905150a3601c828c86130c1c18480289393237447d8221103926de024835693070c0419549818252056a11bc12b046d228e450878305ca228a235c45b08d50f3e1d9844d02fe0f3a23ec45b08f9253e21583e508cb116c232494991ae1fdc0fa89348e5b0b344c1472b930209b2394c1bb1391119e22d84668a7706ec29d47158fba1d3c09b884488fb11944db847c8e1f1c3c4a7471184be09642c5470f876e2522271c747026e20fa235c46b09c513862b1849104d5089627081e5045a08922a9c99709e112662a2849900a9145628a84b98aa612e2258c55509611c3606180fa873f0e7c1c98395072e1c3a1cfc70d0e2a0e7c396470d87420e8c38643a58e220e9439447138e560e64389470b87360e74385469d939a274433446498d3a19243694543844e15ac26fc54d09bd10462a68543082114662a28518894b154c25249d184c21b4a24fc555093d273e09480bd00dd2736131864984ca19222e3c0bf00dd170e2e185c700dd126e02a849b0a35143e28c85450a1d172e0f98236899f151426745c98b92172c03749bb816a01ba292c98104d5120e22483a105f60df429285310ade120a4cdc983085a266a4cac3eb08d1147e4ca851e89db13dc27644e189c214e62a085388acb118413189ba88fb1594271840988ba11f420482429397265c2ab49c988c209544dd49c785f60e4c1bd4567888e11ea2acc2c300dd14f624d805487c714f41f1448d891a15622adc5670a3d14be23788c689031174240448f8ab2156c2794419889611fa1b9c48f0a5d0dbe219832886bb0dbc0358372860b0c0c182802886af0d7420c835684cf1174225826708f9271622e844708f9124e247852488c70e8c22e89c308c6155c249851f0aca13d24e1c3a3059a11741ff840108f6264c1bd45218ab614824c9c9930a4114de29b856a9383117423e49bf88620f124dec9b70ac914de2a68536937707a4121447b88ba11ea4dcc51f136f159c2ab449b8a7e126a4dac277053506160238184843700dc0d0815f02f908461088417043526ce05e815a9363033c066841e866f0cdc19e841e935f00d4091806e935b0af40c349ab887208524d4c215042210e40d683d6934f085421d83bd0515061e0238186934b011c0d2806e853b032c0774187830e009c14e49a3869a0d1c20f49a180920af4037499f81960824077499d838e023e019808e899b155426640038342011c0af818680030034001800100aa0a4424a85038aa6140a235c4930aae11aa4cdc3d908d52666218847281e7032407949978ace138a4cac5670a55264e246856893230bb41d6498f83b609ba4c6c1770391262e25e8545095113d622e82cd08f6101c1bd4491892213d24c4c97f0a55261e2b484e58ab6139229dc1e70485143625285530a19102e22e847f0ad2123429082cb07da14ec205837a8a7711740da847d04770f8c2b4855b0a7508e611d806904712616214823508ad260e22f82f906f52606278897f8ace15924bec43308f1) (q (ReplayFast.packedGroup 6 0x28c16882e714592b1603880a301352b0e03d80af01212b0619a8290957f0b141bb44f3819613ca524c04114912af600b801b00dd05860b081f0802b005400c806e936326c407841fb841607ec20f49d3808209cc4e94abb87820a2251fc2c3147d2ae60ea8098956f0b9404d4ab583a202624fdc02d13f52ace0168115056227ea149c27307960a4a558c07105a2022a23ac43308e92abe057808e955b00cc05b806e8a63095c298440984b206e42044a47849a291a555c2a100ce13e453082cf01212aa619980fa954703140fa80e49543009c0be4a9f88de1212279c12509e505be0c7815d02dd0dd6031806706e9275e15b89d6953b00c4156853c94b30afc1698323050d292e03a80988f271e4c3e28214946b0c6c08c4a21821a030c07c49fb8a7a12d407349a5824a292a3e3c06b14b115162a282888233046406480f08f8b1f0409089b303951f0e090815a8f83048405b815a8f7708e4510823e8f27049c0ad80bd016e072a3c6c01900ae0242376c07b013d171625f80fa8b7f048407a45a181f614541b54573814614f2026c1190099154e11986728a370074048444d89fe12fa112c39305f60df20bfc44d04b60f3c0bf8224893715a42728244852f096414b43a581760bda1a9c39f07490a5e12e869684df01940ad421b8636283a106c2cd06fd069e2a9826e830f10e44fd40ef87420e5c377404b8dda0e6c3794005807a00143be400789360daa002c03f0f2601043dd804b030a008c0b180050696061c084400580821eec01f87930096061401180ef0f82001c0028437052e1e8c22887c703430af41eb40ef823e28d2025c0410f7601b4034804b14721f02025c03f00961e4a026c0c901dd001e002803f0f2601043dd843b06a6001a025c1a7034a2a7c3e340078096001c0208aa30f75012e08d878a800f0014036806b08762a82002ca9d00821eec2df83430f82171400287b3155210e41de8aab0f8d0016106877b0b8a01043dd85bf06861f041a787c5065a2a7401f8793061a15cc00285a1000e146c1da821b0f1a07d414b87a2800f01141d4878b0f7e046c05f806f134a06843d181f50f1900161868007000a012c02681f3086a03a425a84ff04f60b3c1c787c2841b171402087bb0b7e0d0c3e08a9d007e1e4c079820d08721e8c22887c7034e0f5a554c2770515171602087bb0b7e0d0c3e0834f0f8a0cb454e803f0f260af415c82b700061f1c3df87b30f1a0ea41db851b061a1dec07984390b89146e003804b009a0dac13f84ff0a3516fe01f879300821eec4d687c715521f042df806b00da114411f87a28b7f2aa43e080410f7600fc3c989ad0f8e16fc084811d153d16fe54e802501921dec555843905161ecc18685bf08a20edc3d1820b0f192aae01f8793052e2a7a554c0410f76047c15d8374954f047c552c34305762a8e084802505312a8601f879300821eec0c2802302c60d2c0844a9d953a1e2a54fc4510f452a7601f879300821eec54e80250046034c0c2834b00da0a6254ec11b007e1e4c02087bb02120d4e1a581630f6206140d181a50f3609a43d1434b86960d4c20f418780d601a40c34a9b834a061254cc0c9023204222aac4330aa92a5e0ea88dc952b048407749f5817e27d2549c2f5016e0b7a548c365087e278a547c0bd130127e612e8419046627e42b54a8d824e0902545c32b05b20ca2544c4ab0989281e1808a06950f151c22b4a85870a25f2541c4ed0ae2270250ac25d1381158650a89c08a831504249856108d12a062a9826a8c9b106c10946438c9a098c321465f8736197a53fc42d08c914de011801d020614da53ec10914f70354069841e94f30a44256c4d9095929de0538089094213dc172829094eb0c6c26d4a73861a29c606180e894df0a8c13980e714aa09ea26dc12101e10a5e08e81a50479060e1e58183052e136426d4a6d805602ac2454a6b86820a62534c023003e04d2533c12701621562532c4390791298e26c84c094c30c34139827a94bf097c12b825b0d3d2976036806906ed003e07c800f0301296e093815a94a704a45298a5980ce056a52bc3a9123d18ee1b283630c75295627784b694a704a41bb4a51932e13c6278826c949f04ac11f4a4d816e2602525c31b06f129261548498948f10d423c4a45833200bc01e810f0a790c7608a80c3066603f2188c311063a107a521c07d026929060f7823c947f0f041454a3d81ae107a51dc0c301cd28e61a18376946f0efc0be4a3586860422519c0cb01e128c6062813701cd28be03e8090945b01c404d8089093e129a279c31b01e113a61de831d051510264bf89970811103627984f109ca25fc204440588c210141f184e90ada1022202c405081a28ae4e08a29930e090a2acc0390ab1197e1cb865e944f10ec182832a910702944414a2580ea026a511c0a70efd245e15882ab122d28860918218943f01ac036823e9433019450c4a1d80ca286e03182408a931524233453786120d62223c447138a14dc1e64a1980c608fa50bc447138a26e450ac5010ad5284e0ae816a942307040bd494192d625041348920931312044c483ac941f049407a49bd937a119a506c0b70129282e25884ba9413108c2334a078876107a502c43508e5280e17c837c940308cc22b49ff88ca26f423f49fd87ba0dea241c12f090527ee0bb83c493f3) (ReplayFast.packedGroup 6 0x2bcc03780a102f227ea0b7c2c9063a2b64060801b002e047c03780a102de27ec1518a39120905be068884700e6005c164801b023e01bc0288113110223ec1848aff01622b9c4838795065a0d0c482827314ed035e3f080d7021a0454089881d121223ec27c8a7a81af1d4c0b580e30fc2030400d8017004a039c06b80a10156220448382c7061201bc484811b02de0efe57a881c8633006c00b80250532051c29b40d78ea605ac07180c10fc20c7456c802513f60a8406b82a702dd035e3f080e30ea605ac06b82cf063a030456c89fb05420094484831912060a1c18b890a86330a840bcc2ab077d035e18e80c115b227ec15080e7096a128c012808900e6211c06880d901ae207420f8179121229ac48282a5077d05e60608ad913f60a84073802515ea05be14d890482d70c74071817911961f840168ad90182006c012830b02d6242408a830d1206242c1618287059e0b4c48380ab056214f424a84b5093e039404481f500e223ec3ca8a67110105ae18582c906822202071c17911961f840b5830b01c2038c44083190ea604dc423890b01a22074226816f12120d06094837882df113401e830b005a2b640118025061a2b4c48182d30516241c1da80ab05621254266816f11b90c6600e801b016e02440de8909061a240c11bc2d9121506f61648a4082d722043f08237096e20740868179119600b456c816b108e036406b81bd0ea6242c2688abd014202fc483855912120de41bb831915920c5c20f890306820aac4e989048ab302fc48380a1021a00f40168ad901820ac429e84b501d207cc0fa8a8d11f513463f08179046e12dc40e81bd0ea6242c086803d119600b456c80c1004604a4093890911f608440fa80e9096a13442ac8a1311b9156656c8085010e14f454e82b11206241c16983670d0106f600e80b7133905ae25b881d021a2b6400e801b026e1d4c4858aad016e023c04882d715c604a409381bd059e241c481890911f6245c0fa8a73096a134427f816b002209ea25bc01b01a2211c09b88810ea6046c556423780ce0a8415e82c705920b0c48289071212240c08a844d103a08dc440444d8592242408a82bd120a0a84060844d155508de0168ad9003a034442381370ea6050c0488795059e26a20bcc7e1005a2b6400e801b02f220740688847046e220408d8559134212dc09b875312162ab405b814301220b5c57182bd0f2a0b3c4838903120a26a605389d29343046c012830b147e240c186890905920de225bc7e102f220742ac831d1102046c11b8ad90182007400d8017096e27ec48180a100de26841638905120e29bc05582cf15a9156608a8113121223ec51b84f9868a2b9a18ec023063912de0bc881d1102046c11b87e115b2030400d8af70ab22414050804113f50c7601f88dc846f05e440e82a1046e241457b8903055a242408f8a3882f30c7448282bd15ee240c0bc82ad055624241dfc90711020c2609480bf157905e618e890515ee240c15e87e1021a00f40168ad90036008c01283bf14d612dc03180a1093212841848881155a02fc0588753120e1e5455881bd02f205ec0f789aa8613007400d801700462b9c18481fb047912de00b8af313410efe18e890515ee240c15e87e1121226a41da83bf143623ec57e83b5061a0af408680c1004a2be414084f909de12e425b8a7305320cb411780fc95f3007416780910ea60b4457c4afd861a043401e802d15b2006c050805509de0a0457f88809437286c57e4aff80c62ab405f875305a2241a57ec01715f90efe4d483bf0fc20c744828af71206043401e802d15b2005c0f981ef14e6085425a8aff0a7926a618e890515ee240c15e87e1021a00f40168ad9004605f40f981ef14e612d429e89a9002e2bfe0508afd95da2682513c01d0036005c0118a2695ef0af4577431d8fc2043401e802d15b2030400e801b002e008c0128237063a242457b8903058628fc1e08abb06160c140be81f3087603a41948a8b096a0b4c3a9853d15f702ac4834af7821a03040118273061a2bd453981f302fa0ed413f844d09f12bd606084af089b12e4554431d846e0c7407b8023089a061411f89c8889b03dc0958185139108de15382a3121208dc481431d8fc2043401e802d15b20c7448482c9046e240c1398af715ea0154277844d076a09fc185835c95eb006c00b8af495f3241c1fb891095ef0b2401e8ad90182006c00b832d01fa12fc29e8af5814201bc579c129110111363f0831d089a242229fc32d06b9113616483d6846f0b240118025078205f40f782370a7d0c7608680c10046009418e84bb096211344818a3f07820c2c0be8aeb83e603a2226c31d097612c4086844d14e60ed40f9817c9557043401e8ad9003a0b1c1618907120629b4555875295b32bac56c88fa95e3262c07c444d861a09cc18e844d04fd29060948aac846f0b0c012812b09d208dc520821915df0f041eb4aed824e2202575c18d15d327c44404acf826e2b3a573c12b05920dda572c3c302f92b8e09b8753016e2b8616c809095bf006c00b82bf0b8d2b761678adb816e024256cc18d0046064c46e4ad7816e023a56ac0910ea528de06a802314f607ec51b48dd830a2372569c30b061a0a1c48142d585aa0bda568c0ab05a20222567c07301112b361528290959706cc0374ac985a2242c18b8902958f))) (q (q (ReplayFast.packedGroup 6 0xe04278c23304b22684278438184b21afc2f782f9025e0e042b489c50d8d092e18e890c813f1bec365861f0e5e109c17c824a80ff055c0a9807f013d28e612f8a37937a2702517c3a30db928b64ac8953061a1fda513c2c106f10c1e1ac8357060e0a6a332c2570cc9288e0d181e0849704bc125448f891e09b2146c2bf0519154611982550aa227b228fc3950a3e27e22a8c551092209b2125c461088a09540f4824a9437286452d4a1384661a5a508c9810252019c1bc4a038a3e280a500c33706b9154e11a855293f30e5439649ed888a28024f4c747112a0b4444849d987660ede16683e284fb0edc13e49d38d86096c33144d7826e1d320c0c18109ae12fa273c23304d9127613488a489131274244430f81ba0c3a1eeca1901210e0629084e5048f0e041f08246849727dc12584e707020f74208416583da0592125c4610a46149c20884ed07be092a143c2c1050d073601b803303992126034806303c11f8e0918a328cef08cc33b41f78fc6212409b875482cf059c0fb44a5894a0c221c6c30b071902e605c809493931fa442781370eb519a6334825b0da519e611a82330cf126e6022804302ad0c4601283108cef08d433b49b5847e085a4d5c07d01251936209864c935326a412c82550d6d26a6375825d0d212686225897f1381133622284cc922f00dc02f803500ba08fc108490f8f76084a0b2c17102c9243612c844b08bb27644e04289854e0a2211dc45d0475241621f89f88a830e542a041838552060a481c39b13d113a622584e881df01d455a404b81de012a268c1e909a105be022816e91bb044c5514051814e0142465c0a7156d220e0888aa8903b029c5584793814628b2376c2a714c11a060888a72863311044dc411f823e0c62149c1ad05250af615e829a81d703ac51342c385862aea2e3c1a91421159605388828ab302b45114529821a14a2284c0350a1114de03d8aae8a1b0484519400580760012057c0af0dd913fe21c89ec89f30adc4da44e984c62a0c2b244d18372098c121423b876608ec4e241a183de0682266c23308a912de12b8a810a61128e276856308cd1256097837e889b093450243bf87460dfa1dec3d906fd0ed612c812f1506091a18ec3db14550c661a2810886230f141454309856202b424542b38176025214fc2b9053d0a4e1618aee851300c4020811105022a7425484bf013200245544281807a044424c416d832a0edc0ae816c84df02e4081423d8a1a0bba11bc0bf02b5082e05d82d7145d06f605f8980834307b4014417d804e05ea0bcc0b505ed05be08d85c682d728940638af0820701f40474081811a020207ec2ab04e60b8c56040e3821a28ea06bc0d91479005e440801701ab01a413740d384e62b32067c15d0301005e00b8880819b0aec037405180ea2ada00bc051019e033400d80250242005c48380d3157a2ab43a980d505660aac15882a5121e240c484890509d229ac20f40d58196211c064881d01621e54039802b014200f456c80d5120a2adc254890b093204444d2890881ab032440e802b007a2b64060802501aa2424088848b097203ec196829881ab269448540d380ce1f0c028401780a20484064881d0182006c00b802302d602fc56f890900de240c08882a1058e0ae44878905066609cc55484bf0a0e034c14a405181ae243c028890908a22ba447d40d387962372028c88100a2035c48787e1005a2b640b5890701aa2414069890d0282051c4238795014e01d41728a490952026a069c0d5120a034c40e80d7121e05ac48382b3025201443f0833505c6038c160890304e60a4426c84c10a51038e1718335007a2b6400d8017155a01bc3a980a1016229b40008795094a2ada06ac0d3103a00f406b890f02d6241c159812900a22b6400d801705762ab40378753014202c45368795094a01c406a890d05ce026a06ac2bb02521532069c12901a62a9448240d381ae243c0b5890700a21f840688847005a2b6407181430f2a029c52484a91449014606b890f0fc2008c0858051021a04540898881103a242447d80d101aa211c07e8753026e01cc0698903154a24141398103120e05ae162830881a7034c01282c102d629ec188828b087208f20b5c34506ed040e1688ad1094213f413e827b076a0edc18588cb02fa07ec1a2835c81fb1f84086881d01a6044c47d811512122204028810b01ae243c00e801b00462ab415d82c1058a2414481890704e6038c56e80fd0a0a125c13e83b5076e232c0be817b04161e4a07ec29311b9038e17182e5121a05343ca40d78fc2006c06b80e3022a03f2071c0d70036038c07ec909037a2202071c0d701c61f84060802501fa039c25a84ff02060b3c11b8903055a29841408905076a0682081c7e101c60c7406b802501fa146c56c80c1014202ec559890681fb0c2c186890312160b0c16c828681af1f84071831d0ea605ac06b816f1212045408180c101ce104c56c802502f203f414489fb054e0a644824289957a242408a80a311021e5408d8319077e2412081cad901820a841638afb13f503f6196875302d6038c06087e101ae05bc484811501ce12bc25c8179157a040c40e80fd0046061457689c882f3030408a80e7096a0c7456c802501422acc54e890712060ef417a828882df0c7456c80c10036005c01282c909d2240c0b7881d021a) (ReplayFast.packedGroup 6 0x75e09b884a839b0f3c12f81cd087e1b1a0e6c3cf0496245c13684d3039a075c231426d84960f3c48b826d085a15fa136c24b039a245c1da81d7079e092c48b84a1096d092e1ff824b0b6e10fc1e7824b04ca06ec515840d03c6079c2d38035045609b21ffc4ef07fe0f3c21b81d708ba118e2cd843f046a097c29289c088bb0f3c21683b5879e06ec1da4437806600dc0e443b58aee10fc1da85a2885b079c21f8a2a87ff0f3c12f84ef0afe10fc11a872b14790f6e0978592879f161c278858a8497092c1ed83cf07fe10dc2c083e504be16321ffc25f0b1d0f3e01b803907fe0f94216845d0b1e16f41e383d10b8227142b68539079e16b222ec42f00ba016c02f8061086e16ec2e1839d137a12021ffc3ff0b3a118c2d143ff885e10fc22e43db806e00e453283ff07b60f942da84e90b5d0ffe2cc83ff037616362c684630b250ffe38883fe8b3316c423185b2885b167c21b85a48497092c216858704be10fc51b424b889610b41258a390b15092e216824a8b0309742d744ef849a134a26bc03d133d134e2c084f10b05133e1ce86de886f00dc01c84370791128611982350b3109f63ed84d7108505b605481bf02da134c26784ef094209f4006808a8ae700ac01d85728843283c1d889b0862301a403680f501e20ec4188422f8bf61ce43018609073a0ec42ef8421087e1b7c2b58501045e115a39cc6030c120e7421f84eb08f617f42b4843708661234302894f0c0d08be11785e28e6f260419547338142056a398c273052106060c080f88e4f0aa429e450f93162882177c2b105de143c1b547258162056a38ec5eb09e217fa38bc0c70b410a4e14981c88e2706cc4d7470f8bba13c42ef470b8646143202cc05902b50d4e38583528e1311bc1c54707951204ca380c0c701f5162611185888dfb0c6c1c442b385ae0aca374c121046d1b9e16b83868db713ac1b546d384ba19021fbc3f70bed023e32582550cad005600a808e8da3017c02d81e089c313844a746cd813e1c8235ac2c513751ac62118a388ca321dc3a781bf110d17d621f8397084e13ac4ee8a8686df0c041b7455d85ce1e4a066c0490199132604384c913d5150650e8a5a88fb13e41ab446b83720fb411d440388d609221ffc47d07fe100c51443ff93820ffc23e4477892615bc12c848088a70ec40018185034a084a203c1a50f7506ae1d88219042a06ac4f843bf859a0efa200c47308ee10cc1c3431d881e101c2008259063900d61d88037006a085a21dc39f0e2510e61d8805f006e00d402e89b4886b191c2a886508707103c1c143b188a610ec2fa84350e4e0ec421c8421129e157428084cd0d6d114e04f84eb0d6210e41f28a7f076210842ae850108a6101c22285f50d5a150436146b18bea10d436985510e01199e2a886c2876310e41e985f50e6610e435883d30bea1c5c33383e5076206ec27346b18bea10d421c83d30e7102ce0598a228d531aa427886da8cbb0e7436d45f58cba17d43588397013d1ac632e85f5087e027c1ce87370d511a6e37384f10d6119762fa843b0cba0e5c1d187088cbb17d421d871d073a1c1a2fac69b08720f9421f84210cba10e434d85f50d6a10ec34846b59522027a34dc4210d6a1a6c21a86d10d6a10fc21c842107a6159c2b5850109d6114a35ac43508761ad427886e88d67264c37e45f5887e17d234dc4eb1209197612e89fe8beb253c2ab897f04b211fa2afc4f10be914ee12e841888b70f5c1fe43b78e1e23521d8c45b07620edc2af894e8497112c1254439887210ec29d8725087614ec21c865d0d661b342228421147114ee04f873108421b3422084390a761a6c367453b8d9a14ec21c86c10e6f29b412e85608e631b3421c8737087e14ec3984723867e0d720d3c9eb03b6069a366c439086a10ec36687228dfb0e8c23d46cd8d9a154437e49f78c0215442f642c7858e2b2a37fc2350852115237bc3631309139e27386f68dbf10fc23d44e78dfe1b7c1ce843f09ce11ea4c8c56f06e6264234dc54914d915c62b4848d1411139e2b8849109ce1a6a29dc3970a7527be2258a14932b0e5c1bf89930831003e25e84d5001d1ca603880988bb7070c137452792421f941868918898b048414e448f822a03144f74487896a03a2208c48f129d0fde1f186088263121c2628130841b04bc1ca820c850b0e142aa8995050a0fdc16d43e384660954528841107c613c4394866289db2224237888a88231044119825514a1104627887290bb50f8e119825514a227da157c2cb07c509f6157827c81df029407743df8a46149c20884ed07be0922540c1ad042129ee21a847094ef018c17b45518aa2027a539c1bb048515461b284270aa11c1e38383970e111c6638e83630e3129b6213836513d926461ce89908b4304442d04229807e00f411443e787620f9c23081bb07c529ae1ce8a90844f08cc11349ef93de03a24fbc12f13ed13ae1b2809e849707a4131824a89931324275431d863a1172533c0450086053a009c4d90025298616382f68703117c23d856b070215a2524c07d15b528ae13281bb145528fe2558098947b097c4e044e784ba139a51dc72b138127f60d789f0934302dc52d490d927211bc49b472d84be1b1e4e085710922263a1c0c4110a4227f204fc3810de6027c517869704ba10fc23f85690a421cb436e4381813e)) (q (ReplayFast.packedGroup 6 0x862256c4ad08660942256c47104a1127624e84ac8b0b21ac40481370eed160e41d88f9044224fa2c0c0ab015a029c39e457f910e1e2c2bf8819001221f22bfc88d1032088443e457785be0c5c16e4565826e1da20aec003039100fe0ae803e8a77247c47c893f107614ec3df41cd923a073405287bc8a7702940878008839b159448e40b9838602e20dac1cd036a14ec489457590061dc409b88648acb20e449e88f70f7a14c608785308ab3216c3fa81370ecd1536134888082f705ec10a446988d209e20bdc17b042115264978269121514ee0ea88de8a73068410a453184420022292c1ed042d07360e681b48a2b01f4065813485b70b6c0484511824a269a27fc821124e088c4714279805203c413c44d389a61f2408787d289df0aec2a644a3843e088c47244a18942128a0cbc197033621c2250c0ad09410f2e1e5867489d306640cf887489c7011c0d1806e89c3068406d44d38226043440744cd808e01ba25bc1a9035e0842256c77f01461d121adc35b0156029c39d435b8e96028c3c2431986b60c62251c5650ab21e5a250c0a50f090ade02482b700dd12560238494884306fc210449d814a02a439d4495834200a40af8218892301043934489814a02a439f439b87360e4c30e442f859e2b3a216c42f085911ee2948a0b01c511660948724888b0e5c1ce86a884cb098c132864688771b0c1f186f4883b0b9402884ad078d080e1d88203083d105e20b88fd032e234a20bc19903362332205c8e7032223fa125ca550495074627187d48013074400442c785d20b1a1f3c1d3044600221e6c2a505c60b1a1e0c2e907810e063cd82e512350d6e3bd82e510010c663f5877b0fa21f343ef810f0875075e0eb875684b7154430641db872e18520c3c18703b60f8c2fb41db83fe105c23c81e303b617bc12d85e5087e17bc0c382550bda0b2c1cb83110ada175c20583e70ba205dc2f8425b887e0e142f485ed084e089e17c83970701076e1f1818784aa178c11981db0ba6182412d81870ad605dc280831883b7076c2f1823304aa1824292825a83b7076c2ec41878bc6061c30382330c06111412a841d0836078c12d856d0ad614e426f8501044e03dc22c835f06c617fc1ad828f079a0c66302831909cd0f364df84e707a20f3222cc233088a27b422c842507a226fc3024469850600a20c3c2550bc6182412d8569091a15ac2808511129e174c302818707a2108c266425b8896270212ac2550bc6096c2ec425584aa09642fb44639322133a136c127017e09b21b6c30106da0caa019c04300650f0605182c685ab0ac4275871685870c541c4417d878205f416140bb81760afc16a445d82be27321b8c12906e1113e22785f683e3007c0f843a18c2e0e8430d426184c2099435344558de20e4c37a4441826e1f5a21dc22102d510e63ba8869026e201a0f8c01d03e10a364a9828d12ad10de06b841f13b604d2217c42f072e0e6c341442f8d120e84342442d8d1a1a2c1c98686885700c4017802b0ea10e7e14b86650df50d4e1cf835308761cba124c4e50a4204bc24a837d07c209220bdc1ed02f51086315863d09e218d2208c4eb14050f6616583d887ff00ac054853c87d70974395853a8303250c2378930801f10fc1cb847a8017031c09940098322003c25480990012002c0c043e5857205e2122c40f04890f6e2b78311872e1202182c433065500fe01f8489019d0abe22f82ae8493103c124428b8312062c0368027053500ce01986b4819b00cc066416f806605ba0d0c033034105d601989ce81e300cc1824029806600a2037c03300dd01a608780f8804b0c44034806d01e203d4012817505150f6612e8994806f0ac401b43cf824a108204fc09f0d35069e12b81a6844f111411340e5821a03921e3c2a30e61033e0c780ce876b028c39442138762084a10cc3b1043108561d8821484df13ac38c4195893a22120c1c195030506c601982c90362273a072c0c301c907060e0826e858f04340618335001a171201bc3a9006d09ee209841506b5085e1d8821681e70ec419280f284db00cc163400d8956141c04d800d052109ae1a4841e849709cc151827e84830c7c0928a2683d325843d782e512c507360e981d111e506d63cc8791039e1eba04ec021004a04d2030c8a904d2223202fc2ad04f501761d881ef0431016e08880fa80730f642344037822a0cc436d85150a5100d605382e5013900ce01a8033006e1652019c0350b16161c0f4803900660f9421589cb07b615d201cc0350b1609542c3403580be017402f803900b600d42c184ff0b6a00cc2d582330821017e019805b04ae108c21c81e3094629ca01ac03504ae017612d85aa806b00dc0ed8033006a16d427082330b5500d60da81db00660fac234805b0aae158c4cb8491048609ac0f1822b006900de01b803914ca016a019c033039a173a02dc05b039a16a202dc033039a017402d805f00c2165c2e7824b07a209042e4894f0aae265c29885b8849700cc0e685cf046a10bc0e680330b9e1734220854908a9090601b8039078d00ce12081cd00ba016c0ad80330b2e161436881db110211bc4424241839a09042d4824d122d09060f9805d00b6056c019805f048208d42764033839a017402d805f006616a4120823502b62232019c1cd089a161402e805b006600dc368815b0ca1) (ReplayFast.packedGroup 6 0x11f654f84548787012c32a80d50f8e1a4c23e80b7149a0b6434a835706b201f41e1829b153e2a844ce447d85ba13e41ab812908f91a5605781588d2719540a08693090a11bc1c285410b7e1152349c655028e02dc5268a5b090a11bc1c285950a56150c1b289a88d07154c44446498d0619241c44683870a121232ac4850c9311bc2d1c2390a9911f623e82dc88cf0e7c23383ac839f073c349447d8b4611f2295c9270d2a2402133ca0904cd119e295846712fe108c133448d9122227443c887302da1d1a233c52d0a5612344bf846704cf192434e866904ce1952337c23907c2297c33c843b0cae04bc427441587521a0a1c1c3830dc90d66209841506b119b63b1866d10ad18fe11a866e8b3708e429881b50b1e08d431f43bf88ee19e41df83108a63244c3d78937106214c447944a58d560b3434b4035914a22f43ed81150bbe053c1a788b90b361e1c0e988b10fb622f401a802d0949135e10f84d68d0b1e1c43d8817111614c4442403b808200ec34287b508a21ee2352c6a1116e0ab445546a185620aac456469b854e0ab44b945438d362422225c25d0896150c4f7468d815e05522d9c5b30d9519f642a8761026e1fba339c68d0ce613c433e4689925620a448386890f4d0da649384ff0a420da41cf469b925a20ac3d4853111d91a563d288270a6223a2349c1d30f1d1a3e3ec8815115614a445b84bb09621a02345c83f0f02224420e889287c309641f046898a6223aa343c5db0b691a16020803b0f3d1a0e15880068aa711dc18883950aa519ae11c8845111a11dc09782330cd519be119866e8cff2a5c3ca467b90b21fcc09b87648ceb046c0ac467186460b7222ac62108aa09a431b466d826e1fc2332c04d02421c940ac465b8fd6214409b875c8b9b07dc4e482690b7514863ce88210012238a22ac7e10ea604dc423442d917211bc44a437f8b9e08da025c04b052d016602b805883cf04dc402404b809610b4025837f0096079c22a852083cf012c221842907c6079c361452188861482216c6870cfe1a2c21682490a5a27821bfc37f0de112b62e2866e8097012c21684ad0892277c4f044ad8cf616bc341404b895a153c02544ad845a12b4349854f887e08d412c8a3a895b11242904475895a11d2290c6f70a9e27821bec46f10d108961be86d483cf0bec0f3812f04490f7e1918388844b0f7c112449b8f5620b4497890b0a6223ba241c153009a194223bc235046619c21dfc6b3077d11962e2869088c3171434a43a384661a3a1c1c4f10d5d0b3609782cd07460e0a201c4f10c4d0f8612f86d2870711dc1c1849a877b196c278864486ff0f8c35e437d89e21a82123c70d06f909160978245048d0df609783bd08ca155c2ad812f06fe0df41f0840f08050a5e14b85b6864f0c0c1934087810e1de43ba846f0ec908f6053823d14490dee4ac882f0662257214bc2970dde173437982fb0df611243298a3d0ad214841bd82cd0db90a5e2de84f10d7e1aec14b848287bf11841ef417f8d2e194c33e817f09cd1966242889e8ca309f423781d08c8f106c53e449b84b2126c2404441908211043a4421784a2094c0f68171042d035e03e80d68c870c6c4ad463d8ede2454054862e8a63029429843b7876e240231bc8530fda04dc3af46358716162a2a4c549129918be48a88330f6224e429888f48c5710cc23946218eb21f9c09b884c8c3f1cbc09786fa8c37064c0cd88e08c2f028c3c5461186c61b8a210c611117d0ede1db88d508421d7a308c8c7075222ea2a6c88f0a9a2222005c00b15122892034c21f00d1183e36b870509e21a92301c1110c0518361b186108c07045c40745ff809611522f5c449089617aa2afc55f0c0d17be27583630e35177e45e88c1075222e22e9c2f505e601ba2e7c06b14ed173602586fa85470a8c37c45c990c21fec09b876c8b8b08cc1f545c38de613861f186be88d3138423445c190da1de409b880a8b7b1bec1f186ca8b771fe442f81370ed5157e2af862085470a8c39a45b78b6e187a2dcca2f0de516de2f784f10c05098632c82610db116d60ca888a8aa3154430945b38d560e8c35f45518c1215442fb446b87e20b7a18ec2c9058a0ff2188c233046a19b2151c4f10d91000615182e500010b2e165846a80730c7412c8397062211dc2b4837b091a00e22d8c25d0d2913d64e184670aae156c4bf84f4845b08b41f545af849209642b483108b5b262c1da43c1854a0f022d5c7fd0ede04dc43141d783ae1f922d4c60f0bf613c42f3429584e60a8c14a45a78f1622ec42288af083a22d22d2c537020605622d1c317144d140e17288b2891714a400684be8003001424c8001091612a4281809b078e1eca2cfc647072e192a22fc45f13b1146e0868a70891f02dc28d417d835a05f20abc02d091d03460ab89b901a200a22cec5551585166e020803b0f6d16662e984f10ba1165e0a7833f02a9165604f86cc8b27245440f821f11fd0186030888681af035c09a400b80ea002a2c7c21f043a206a2c6c971128e09a4492458b92de25141348922832f065c437819910fd0e8612f8642873718dc1f1862e83b7076c30f839b0c31076e1d0839b03b5161e2f684f10c01058e1088187042905860b081c6808f011c0b184688a37146c26d458384a609440e28216815b029c056879a8a77160c29d421993a2)))) (q (q (q (ReplayFast.packedGroup 6 0x185c0cc828884cf04b40028391029605240f38a6904ce176c4d581030aaa01940508a19030a094431742678292052c45483a7065a099a13cc8bf0bde0964275861084cf297c3a7878b0b5a0c1a128c59507c226a4208843a848f282c28d41e7800a094a092c125063a0cdc1bb415d87120fd433841578762191a09dc2b10d3504e618d8a00800b00241268485000901fe3b981e710cd011e1fc88c308a222f2002c15d0386020c004824d03e60e441288047149a02dc4d080d5028a051c0ad80050242085c0c2824f00fe14ec056862f073e099c4a08365027204ec158815680ff0b5c2e7404784a20024126815d048e011c10082c3074e00241d8841f06a205b2023c251001209340ae81c307620e2c1c482d9011a0b5c1d38983067e0cdc19d81ed03de07e40238279008601fa095c12b14ba08fa128c15d038623144d0858a82bb0024126815d048e0a7412883f50097012c1c5429d8e2a27f432d85ab07c2297c119864a84a323144d981210b09091e004824d02820e4445483e10cd2297c4e98423048e195a0aec009049a0e44128829d0b5616141c5815d049a0bac233429d841e0722128c009028207241028060849f186c205422d887e1ac207ac0f5064a269a0f8c96d12ce114449b41cf93d212320b0c2d707490246219833706dd012e16f83df05b900c60e7867e802f10fc2b08456801308e400b82f3001204f4025803114220582004c04b0012094400b82f303e201643e380d501220d5405b8aad020a16920f8c7c70b7e10cc22a84708123005c025803105e62844048813d02c30d5c3e384828123012c004825100620bcc5088017012201643e380d50b2a0d54556810502b20d64561847308e2070c16b858d1282154c1d4893e81231314332403185e601643e380d50012094423a801708661554025830106fe1154018812d027a04fc524809d086e10f41df829b128e1fac3ae8825127e1e8c1e0893a80630024128801700960c842ce8aad020a0562017c02d00621ffa00bc391002e19cc2de822d0a9e1a5a00bc00904a20e4400b824f126a0c4423b8679005e16bc2aa84630745005e004825105e605041c880911366048400b8161038600bc32d4161805e24d200bc9b30242155431580b90cb6005c2d540918012012c1798145028e050419680910cf223fc428882512721e8c0638a5f014a01d404c84a9097a14a402d87eb053a2502048c00905e60e440488a111282171427586910a9e12b2048c2510012012c17980590f8e03540a2814702820c0423a8555086618ac1b681c5016e02440b081f1087a107a0e2c1d70cb609a42d5416188660c043e38391016e29340e28091065600842a283c507a20f840b0890c86db048454a8aad004606141f0863c85e700241b6812d05e622321b6c88d046a19aa1aac009064317042a9865a84a30024128847d12690c2618082b9057e0d54209836c860f206429487dc8003001429e8001097e14a2182c10f09ad0a4e149891e85eb04bc333429d941e0c8414e42ef877a193a000c837106a1df4000883a8527246c3cd8919083a212a133c4cb0a66158c263897f075a099c056862e82bb0ff414982dc80ff1284269857e805f165433c8a910c7d005e1f0867880130fcc2428017009600bc17a82ef00fe04f4182813f098a093c11c815d0b3614c43f487a1104623f424488e5021a128c00442ef85ea00bc00b82ef0cca08e421c855313910c164be847914220d6217ac07f002e00bc0a0814705ea051411c824f02ba19bc29842f584721522017c04b00fe02dc3e38a4d02b60414017835705ea271c52142f5816e13fc0ad402f802e01fc05b815b009629340a082f5020a042c12781c507e208e4025832d0cde105c489883110be23644b18967007a031c07d802f09720c2217ac66f12990bbe11c88c10aa6222a03fc01700fd0a7619e851082ff128c2c7882280ff08e42da404d86b227ca00bc4f5060a01342378307009601fc1c38017027a1f1c0bf8981014204fc06a8239025a0bcc534818510421f9c08682f484370b44177404d802e0a74025830500d6086c02684ed86ae120e04e829a860f08e4341889a860b01fc00b8709060d0bce33c843f077d05fe180835709f21154182416188ee19e418883bf025e0f840bf898905da0e8a00bc01702c201fc02582f3071611bc2a087c70cf61156026821b152a271c1ab42f380fe0e2c00b81610905005e03f870902c208e427680d5028e05141bf84550312086c54a86890a86005c295858105e513b603f838b0e1208e4276867907c2223a0b0c16108de13d603f838a88fb11dc33c831109ea19da0b0c07f00961e340b0847d01aa1f1c55684ff820a1a5223ec16100fe2b0c0aa416180fe08e4561816101aa2b6c0a2801f08db06141e1c52b06d30f8452f864b07c6195a0b0c04b00fe0e2c1c3830108da0da40838351083e07c40b0809286d301fc561814e860f05042d142f591f613fc29042f384d20da203fc3ef0caa03540c4807e82db02bc0a7407f809601fc0228105009a195406a87c7027a1504556847c80ff012c16783c305ea0b5c16982f30c9201fc06a81bd0dd2296c1ab8359060e0a6c54f843d004e2b9433d812d077e1d64494893311c623ec0b688d08cf719ec2a9862080ff19241e182f500fd19261e182d705ea19243748a5b0282) (ReplayFast.packedGroup 6 0x248c53a84db064624840a2891902862494156879b02b61ba405b891f0eae0b9c16883a90479012e025843a82071c1c04d40f9833e1242010c02105b503b608f80ec800f13ac00340ed8672107a070c06b01bf058449140d9818629140fa848681a3031c11180f88173088c2878ab881670b2403781b31501027e1238528808b01144db4095813e1c82049c2250e0502461cb85ae811f0e5c4f140858002000a031c5d907c6175a001c009000a05040a381450006018c4fe89b3024208440bb81710b8e0212031c0d513ca27c42364003800a286c0028a0d0006018c09089b307161522031c00502820e2c336400380c6000c1d3408586d218da001c009076211e40028a0d028205140a38387000604841088621130605f433e84510ab1000e06a89b3010a193400183c2810b0c041d8841f03da11b2031c00500120ec406a8a11151e293c031808508f20c6c18b843102f5021603183ef0c55018e242863480bb17ac2278618809b048408d804c801b029c172800c80ab0ec4487404b84b216c201dc03b0bf1011e30083e30bd900fe2f3825b0bf500ee27885e4805f12540b24025858a0c2200ec0d102a9005618680e8800b0004004800507620fcc2398658800b001400a8119000200240128351003a281a012c0051532005600a8005029a05240008899004a0b5c16c8895074e0cb41a7868a804b00040028015001200941a883490a9a28640fd81c70129009600080050012153408e8157043100560028149000222640e88119064600bc00a82dd07f6227a00ac02f000200140a4889903a228d444b8119062a0c8c0a68009076200541a783510716107c101847303fa10ac1fd83f9085a22241ad813b0076045c274805509f6114401285030f1100be0028149000222640e88119062a00241d8801506a2107c00ec1fd0a990056002800102922a640e84005800a05b400a4005802a04b40008009076207cc1c8814b000a082c28a8a4303de01740e084a1003a0e1c16c83a7065a0cdc4d182510fae1a3c35088a10f06204c451848a803b005403e80010012001428a809d1486006c29c80d903de01f4000801d150a0f7200ec00907620e2c5458337074d005600a8001003900961ad89e905e100560008015110222640e88009076200bc0fe8123041208fc20381b3004a005401780090762000444f848503a2048c11f81b303fa08242038a1f113222041918a85029e05e40e7402f80021532012c387004a0b3c2464015800a005401780010012011c01f804b150a0572025c8491465011e0658135003200fc023804b00c30fcc226404783be0ec41fd85d308e603b41c4403f87160fcc200402f8012000400280150196052c53483b1026a072c00c854d03fa08243f18a19143e114c191871307920edc01883e1011d00560008015003b0fcc44f4015829612740008881111e29a42a68a9b10f21f544088781021a0f9a002c899000300041f98009003a0e9c0008485153e0e440028145028e03544f887c7005e293405b8015024200d41b7853107c2094452f89a905ea195a017c01d00022a7c1c88141028a051c04280d513e2173437482df031206d40e6853105de0bb401f4001803a03544f883a7065a051c0a287c70282001400483b1008e293405b8a0d15ae0054010810b024200d40f08253053611c415982d9005e093c29d8941015a0ac40008318808f001400e80d500c6007406a89f1028e05143e38141000a00241d880470402083c374812507fa062412983d708e20f24191863d00c22502042c5c30b7a17142524063817a0782023c0d513e2071201fc3a104c100d60018525030900761d38005006a14dc01f801d00120ec4242846f0ca2081c100888b066e011c2da4035803a0014129846f00c60e9c01f800907e20fcc04281ff040207e42ca8885032e165c01a408580120e9c01f83b1029e0d44135406380120e9c01f801d000a094c23780630b2e0dba031c201140e0d440a7403f82960e9c196801d000a002401f81e708de052403180850f0e22944d48a5f102e1f6c3a680e101be16b407d403f874e007400481e708de0524534803f040e0fcc0c58684807f11bc04881f9007d0216103803e80c7040c50c8686807f0fcc2da401d800a00241d88267003a053429b80630e2a231445482070402083c09c88bf134600fc030c4eb135100fe29b88a9111a231438a83230856018452f88450e9e206443b88b5115e02cc0638073043e09cc01f887c80c7001400e8537029a099c004829700c60d7438a88a9117e081c107863b0c062234422874f103221dc0158085007a031c0cc8069097e0d9c29e4063800a007429b814d04ce002438a88c51152081c1078323063622fc446842b0c06079c2aa8063108a1a943a78819117621dc055803d018e087c07c81991335018e05a8a6105850076133800500120ec4183801d065a0d441a4834f083e08040fc8063118a1c54144838680c7094c2aa87150172018200ec307052e00743918279115100761838267000a079c2aa8a990e2a024c04a801d00c60422183c267029d0bce25c805a85871144464429d8d022954376428985660b642d34267800a00241d88267040e080410783a7066e268c0a5814903ce145453d82890aaa28cc424806085130e1c19188a90e9e20643c5888d10ee22fc45788b514be)) (q (ReplayFast.packedGroup 6 0xe22012c33d079d0046008889e80330c5c4ad40118202257400c895700220b9c0a187ac8023009409e885d019200444ac801912ae0ac4080895d0752030419681430f5a029c51284a909ee14644ad84db01e62a54191830b12a60dac069811712aa24d40fe834a804b00444ac801912ae0ac4080895d07521fdc08a802502861eb405382e7027a002442e895b03e603142b2823d144a0b3c2548a0d096611341c680e8804b00444ac801912ae04044ae83a90b6d0066060801112b202fc09e885d004a256c08384db0fee00c408a80c5012a010407384b300321b9c3b44041801228141c440258dd20404060830b027a217400889590fee009408a80c512b600cc07385b70966010200cc10112ba050c00c4041827a2174080895d02c2050c3b4801980321eb2019c1610ac900c651682bf05a60bda00cc0750952130c562839502650046060810700a20b140b7813d10ba03041a1832d023604044ae81430f5a254408f80110fee29d44ad40118f5a01d405f82c512aa0374018800b03a6029404c801109520aa4259895f011a00640d689350012237446b403192aa06bc03884b709c6016449a895f11e2252410e83ca802300b43d68075031a010404d80330952004424c8113126a06cc0d781a512be00c40c188f080a304f442e80c106862554196810112ba255c1528143020e1eb40538051083a00cc253895304e2127c4ad8a75149a0c5c3fb8769085e0a1a060c11b021204f442e810b0ed201cc06487f70aca0304080895d02861eb40518102823f04044ae82e9154e2552081c5b700f20e641c98102821702dc08d815a8203051444f40f1926a066407888d681ff26641c740f1926a064c0cd88f108ba2442071c345140d01660d4805881c3220c53183330529037e071811d0a35036e13b82bc80670ba401940798e3a1862009c3e9084a09640dc83d3138a08ec20484470ad209d429a84e507720eec4f58243078e05a403c81eb0025034651e8062819f036c014407780ee06dc09840cd9526056a05dc233046a177205cc8c10a5e226a059c32d052d02b632b864f0ca60e742e28640812f16541b2860c81270e0c38f4019803202ca046c01904d9022600c846880e300640d8406f80320682034c0191559016600c817480af00640784029803200a200dc06f0033006c00c8059026a299a024c12f0991011619182d9091d010e046846a806f092c073403394f22892005c00b110d005616983868017042c40f800b124a05040a3884b0f362454063803311c207541118015095212f426a80691442033c47f87e5119e08240048062802b042c40f800b124a051c0a0884b122a005401988e1006e2484094879b03aa0cb452580ad157e247a01bc79b03aa0cb4088833301a2246c25f84ab149602b414f891e806704940c44015801624940a0884b028e1e6c03a810b103e031c48a80151242016c25f84ab0066247c05680511572246c14588e08067002c49281411096005406f8920802b042c40f800b124a050448a81470f3604940948071002a02fc01b4015801624940a0814700e204a4092891f002a0124066833b14820dd43ab803312320b442bb809280670cec4eb4015801624940a3891f015a042c40f81410f36246c1498139054a122c091400b8216207c0928015124204a4022884b018e002c3cd8043016200cc066806f123e245448d82c1066a246407e84d9098201a42948101124623fc3f2822314ea23840118a9a801701144258015124204a4085881f024a015c19683351236012415d80cd14820dc4050829707260e64491800b0636075a02bc097008a0054490805700e30b1416082bb0525015e085881f008a212c00a89210252049402b806f037a028448f82e7144a12a449184bd0a52047a02bc0450216207c42580c70092015c48d82e900e212fc09d8a5b11fd01c62558507158a01441e38757123e02ec48c4045802a248402287e509e6248a022c13f0f36011448f82e7015a245400a89210252042c40f8125021a030c1e6891b00920aec0668a410eae2b1425484b3097a03ec034832d11fe0dd450e830b15d5011648a813f0f36005449081290216207c09280bf058a00de266806f11c207542c440158216207c19880ff109604fc3cd80150242049c3f28529006e12ec48f849f008a03843ab40458fca245440f812500e2028c05c88e10b9e0b3c0448035001100563e3805901fe212c085881f0662044401e8125002a01140ad8aad0a1a1ba405087570616247c015841481ff042c40f833100a6247c06fc10b103e031c02d84bb096202fc096835f02b61f1c37480df0fca038c491852705a6173a029c33107520b52022c0530216207c1988111002a01142c980ff0982142c3748a570db5011600a81250a12233c0c7818911c1005648a813f0f36042c40f833106be0e4409287e5018600dc48f80bf002a01bc266804511c207542c8413b8216207c03489148273246c1c082e3028e2492092c0d5110d048e12087e4823f26943f240df81be075a00ac7e505420b1415f82b912422464293891b022a09cc174832f0522141425880e7002a04760f980088217050c3cd811b02b6042c3f2813d1096051449280a1016e02fc3ab81d7123e0b9c563855d144a248c48c82cf070e12a418583170966248408a8a30821704f442580c90236) (ReplayFast.packedGroup 6 0x4fc006402d82520132012c0570111008611783c50c0900660bf801880370e5c32e401584ee0082006c0af002a210c00d800c803300644794015801a005400dc1210e4900660bf8831044224da00ac00d00122264103888b002a006440b814d118204641038201032a05341fc83fb06a6038c2ef81f10c3e0964509401981ee00040a94015801a23140128009040e0484008c9b30b15003613e814301621614008800d130201fc3e5814708721fe452d8053139215d413483fb03ed00362c2827d028600440588137130201fc3a081470872296c029857507f60032008c27d01621d0c3e78143101a004406e808304fa051c004843903e60cc4275809e8023260403f400d8eaa1dac134875a800f227c003800d0f5a029c052895707ea2442006c007009e02840068959002220bc0128015027e01ec561885d028e25741bd895b05ae2b844ab8a2d07521c5a00ac007001a004441780250fee1da40558957028e0dec09f885d0aca256c23d830b002a28b2003c02d126a001c006895900620d8400d89570752257444f80190f5a004441780250fee030c4fe800b0282016c42e8951097e01d40e98a3e805b00940068031000e25641b0801b12ae0ac4008882f0fee030c016822b01e20c144a84031802220bc01287f701860434018800d12b20044417801b12ae0ac401287f7021a00b401e84b50a7a00cc49a80d90326067c46b88f112be057c4ea4033802220bc01e80250fee00b4086800d12b2006c4ab82b1096a14f4019833312aa0cb444f89fd001606740c8808c806700344ac8011105e00943fb80c300660bcc2574033802220bc01280df0fed00c6073811d01d1006e0068011105e00943fb801b06f6227c4ad80bf006200ae23d811d013d006e44f801b12aa00ac196829e805700cc008882f004a1fdc23d801b12aa0ae40a0802a803700643d6800d12b2004441780250fee030c086803d054e0b1c4ae803300a2227c05f801b12a600dc00182cf023a0a7201bc011105e00943fb80c3021a29bc01b82cf07aa29844af403385d600344ac80250fee0c2c516830d12b60b4c07f828c803300344ac8007006625741d48957016a227c008837b105e00943fb80c3021a00b401e805b097612fc25880190a7a006c4a98a2d0d020474073401b857e06340788127003500ce0a3889e800f02cc0068959002220bc01287f70186043400c8033000e0634020836b0a2e12c407481f3151a227a020c00d09d62562003c019001a2564008882f004a1fdc086802d007a001a019c019001a2564008882f004a1fdc086802d007a03c40034019801a256415682b5054e254c4af80db12a90036008882f001a257402080250fee227c09480330012006423d403382520044417800d12ba010401287f703e6027c00cc32d066a255415d8376801b0064022803312ae004441780250fee043444f812909de25540a387ad05ca0504006885d02d608c4095893480330114020803312ae004441780250fee030c086803d00a20a94155895512a60cec00c835c808b011444f4051805a27ec29e8009096a2baa022c03312ae029c0284041861600cc008882f004a1fdc022806b00da0b0415d82c912aa256c020853f0a5101064af895312ae004441780250fee043401684bb097e12c428380fd12ba016407c89350082172c0724059814e227c028c1470f5901161858341113d0036008882f004a1fdc061810d065a0cec07d8955097e0a940064033837a227a015c85d004a1fdc019895a804b227c02c8025113e0044417804510ba014405080bd016202dc00587ad0ed200ac038895902220ac404a82e512aa275c4a9805f097612fc24f84ab0ae620740ec8a4a80bf0094022885d00a2028444f80bd001602c43d680b70ed200ac03889590562025403382e512aa0a640138011105e0194063805b00be03bc0c288f080bf227c02880b70ed20094022885d014202f400580b10f5a00ac038895905620254172895513ae254c1688067053209c425484fd00be0d8414b4095802220bc0638a25095212f41408883033a06444aa808d92be26b4478407180a2019c4d2895a80a31f0c44f404592b6032c44f802514ea25640a0829707522572012c89f00a20114012850d0a2a1da41858011105e25640888953065a050409f895d0f5a016405183a905ce086a028c04512a600944ac82ad002220bc088832d10ba031c02d84c10a161b6c012895900a2257444f83a900b1014642e805112aa256c1a68347002220bc063804512a600944ac82ad065a227c09080f50762080c02d89a311ae12fc0fe89350e662912028c01110ba0094147827b00e20c2c0284071808a254c1398011105e031c0128959055a0cb444f805b0b42038425d84bf092e141c02f827f078e0b3c1e982ed12be255c05f8a60804b190c01240598dd2255a012c04512a60cb444f8121002220bc286885d018e016403682bb058a25544ab802512ba03f426c84c101f6043c11f893480b3016444f4045913e011418f82c100b304841bc4045913e00444178959008a25741ab827712b62964385895700a62172022c0450ed22564196889f00b2050442e4059802220bc063807300b612fc255889f0242051c3d6895101460ed455c81d311e2244405e81a3099a0adc15f89551196255a022c89f008a256a028c95b08e6))) (q (q (ReplayFast.packedGroup 6 0x46c0428158800b0014346800680070074001400780020da422040018002001c0058021001a00bc01c8036801b008400080170026001c44f8009041e0004338803d0039002e0028007800e1f0400086e90ce2005a003c0130003001c3e08000800f002c000c899001a002410083b10002054407b8a9900da0084003400b82421ba406a87c71366286c0018009041e00844a2800b0eee00fc46d81bf002100ae19884eb005501161b488a8804f03543e38069024200b200fc027003d0106034803e805b2684016403f931a116a01ec3f5039100de01b803d0df608b4056403d806e28242ab855b132e0e7c12284e08073108401f88c4803307a400c403180620d4c01c403182a600c40ac80b1065a1654010830b106600ac3e187fc8063054c018845902b100c61ab832d00620564010897112d6218c419811100a600f43808965097612fc1f2849f059e0b5c3b783f506ce01cc00583ff015207740454039804225c2018c15302b200c400d402f85ae004a008c2330021008e004801b808216dc00d83e30bee00e42f6401b8b6e182400d8571099e17ea003c83d004600bc00483b10b2a0c040038328805f16dc011c10512f223140a2897b075208dc4bb401f803e008c017400380060132020c0030abd00fe00186fc8077000c10b403780060a8a016c0030b0500860018484803b000c129401b8006181a00bc0030711004e001838a802318a4001862d1412155c2ad86270c4a17441068622801f0114001c00f0006007400b84f100ad003e007839b087616f40018013003a00440978058802316f4001801d00b216f4001801d07c6069c2cf4003802216f4008801b0006008400983ab0a5a092421d40038006004400d83e30f8e0d7c1b1802d08761af401b813d09d900de009812f00d62162016c01b00430f8c02b401b8022000c37d869f143608cc02c802c8023004400780210036188c21f872d015900b60c08946803708cc00d83ea8043284c34b801707d500460098011005a003c010860f0092016a016c01109e2000c0168013001e283403880870d4500b627886bf0b3e003c278843f0e5a189a008c4f1001e004435f802d012629ac1328435037610344c78638805b0044354802d0026000c1c287c700120ec4529832705320d4c142801109e21afc267856f06e6294c0078071009e012c35c81b907d20d8c20283af05c225d2016c003070a00b4066401189e2004c00880218122004a001c013000200140018a850b2a284401080370122004c000809309d609644a54037872211840098001150a1654004839100ce1192010c013000a00040018a850b2a008437a86eb09d6147c3704021802628440a08021025e10ea010c0130002008404984eb10a900861f185950722104435b401d8026001405c4013803a004c0078598803b004c00785d480270fdc2db8013003a014403a401d8c02007401b801304aa139c01d8233050a285c302401d84aa10fc2db839708fe15ac26f856d07b6124c00983ed0a960f6420782fd05fe08a42be84e700ee0082009c5e30b6e00dc2f683970be615ec2bc8255003a06e416585e5050a17c41f4805f002500de2db803701260e5c2fe80750bd100de01b830b007d00de2db89f713f2148c24985010ade133c53685f6803b095419681db0b6e007430e83630892279a00ec5b706c60e4c19683a712d2294c453400f803a010450d800f006e09340328162803b01841c8801d008201e402e85b700aa018c023807b0c160d8c047407b85f6152c249856f147a0fda030c055003a010403c85b700c217e430084430a3a124c2b780d10c110186020806304ae229c00e81db0083007414b80610012093400e888f000a226c2ff82570081018602a8009049a1f1c06a800300c22b0c524867500d10186004824d00c2072a032c24d0f89015602a8065049a0022032c055150a165400e8065003a2a141ae8369129501961b184eb04de1b8c04885ee80ab003c01b8063003a291c1c285b700aa187430a809304be240a02ac01d001e00dc02e8a47070a025c2db8055001e00dc2db801d148e0e1404b824d00ca154202ac08f0c25007600e8055001e00da02ac009003b113412683b100aa00740c583f30396071c057817300f605540a7800506a20d240c3841e80f71f1c4f8806902360f0a00ec09d049a015422683b107e20fcc1b481cb01ae145403e80af083606ac00e8005069a228c2d44011859a1aaa003c105118a004411c8207000d01d613184d1130e1062010c3b3055d005e22285b8801f07cc00485b700ea10fc00786ff0a8e25fc12a80510901003e03a854f03e600242db8075001e005c1b1871c802f07cc00480750b6e003c27583d1017610a419682550bc60144273848103ca0f4c2b5844b004213740158166801f10fc2148985002e151c2f6897f001d01d60f9800907ed012612c804880e3100c318401784ba08cc00b405583da05940b88213034a015200cc1b500321912036c0c901da2a62035c12f06fa21b2033c4eb00cb109c21f8397044e0be42fa81e313ba08ac10a8513061d017e22f856d0acd016e31484f10c65016637a83950dc1015e2d984450d860e543564051872e161a027c5f10d9e1b1436080910d31010632f8040809b1214003404584a6001a020c6630726198201bc70f0bc100ce1b4896e8063) (ReplayFast.packedGroup 3 0xc00a80050012000c06a800b000e06240b2801706260b64000800d0052051408380108027000c0028009000200640378013003e05c4013803b13fa072200cc007000a000c00ac081028e050c01840138016005c0038005001200040378029004a03ac0718a52801b01bc067400b801a000c002800901aa1f1c000800b0396007c05b8069015e061452d811b0935002e00380030066010c0068005001203543e38001002600d400580b700d202bc016811b00de0fc41b480150031004e10289a1039100461a985c8801b0fcc4ad83f3000600040e18584800f004c003800b80020da42dd4007800a03543e380691586)) (q (ReplayFast.packedGroup 2 0x6f43e380d5004226cc526803f001d000600080030242008c3e380d500421ba44d98041001d00060008021000900060018141000100160008003027a0da44b887fd12d600ac419400380420112000c001000a00241d880070016005c0018283060627d439b400386d200143e380030536004a001c007000a) (ReplayFast.packedGroup 0 0x36000c01180010252)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16221 : (runProg 6 (evenMask 217) (s16221,get4 s16221 0) p16221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h60 h64 h78 h79 h91 h93 h96 h109 h112 h118 h119 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u53 := Z2719
  have u117 := Z2720
  have u113 := (R u119 (R u117 Z2742 117) 119)
  have u125 := (R u119 (R u117 Z2743 117) 119)
  have u101 := (R u119 (R u117 Z2744 117) 119)
  have u85 := (R u119 (R u117 Z2745 117) 119)
  have u55 := (R u119 Z2806 119)
  have u115 := (R u120 (R u119 (R u117 Z2833 117) 119) 120)
  have u127 := (R u120 (R u119 (R u117 Z2834 117) 119) 120)
  have u103 := (R u120 (R u119 (R u117 Z2835 117) 119) 120)
  have u87 := (R u120 (R u119 (R u117 Z2836 117) 119) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u95 := (R (R (R (R (R Z1601 u87 87) u91 91) u93 93) u96 96) u127 127)
  have good : Claims4 f s16221 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z7157 u64 64),(R u1 Z4 1),(R u1 Z4 1)⟩,Z1320,(R u57 Z2917 57),(R (R (R Z4818 u78 78) u93 93) u109 109)⟩,⟨⟨(R (R Z225 u85 85) u101 101),(R (R Z7424 u16 16) u30 30),(R (R Z225 u85 85) u101 101),(R (R Z225 u85 85) u101 101)⟩,Z1738,(R (R Z3235 u55 55) u64 64),(R Z5356 u112 112)⟩,⟨⟨(R Z519 u15 15),(R (R Z7643 u30 30) u95 95),(R Z519 u15 15),(R Z519 u15 15)⟩,(R u121 Z2112 121),Z3641,(R (R Z5586 u93 93) u127 127)⟩,⟨Z938,(R Z2320 u46 46),(R Z4130 u91 91),(R (R Z6936 u16 16) u30 30)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z7238 u30 30),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1349,Z2946,(R (R Z4903 u78 78) u127 127)⟩,⟨⟨Z334,(R (R Z7454 u16 16) u95 95),Z334,Z334⟩,Z1818,Z3375,(R Z5445 u91 91)⟩,⟨⟨(R u68 Z583 68),(R Z7681 u64 64),(R u68 Z583 68),(R u68 Z583 68)⟩,Z2178,Z3735,(R (R Z5773 u112 112) u127 127)⟩,⟨(R u68 Z999 68),Z2413,Z4275,(R Z6988 u46 46)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z7298 u16 16) u95 95),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,(R (R Z1446 u96 96) u124 124),(R u60 (R u57 Z3001 57) 60),(R (R (R Z5208 u87 87) u91 91) u93 93)⟩,⟨⟨Z387,(R (R Z7483 u16 16) u46 46),Z387,Z387⟩,(R u68 Z1859 68),Z3430,(R (R Z5482 u91 91) u109 109)⟩,⟨⟨(R u79 Z735 79),(R Z7726 u64 64),(R u79 Z735 79),(R u79 Z735 79)⟩,Z2223,Z3830,(R Z6760 u46 46)⟩,⟨Z1114,Z2602,(R Z4570 u115 115),(R Z7030 u64 64)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z7367 u95 95),(R u68 Z167 68),(R u68 Z167 68)⟩,Z1564,(R u57 (R u53 Z3123 53) 57),(R (R Z5284 u87 87) u127 127)⟩,⟨⟨Z453,(R Z7577 u64 64),Z453,Z453⟩,Z1978,Z3577,(R (R (R Z5541 u93 93) u103 103) u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R Z7778 u46 46) u95 95),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2243,Z3878,(R Z6843 u30 30)⟩,⟨(R (R Z1229 u87 87) u96 96),(R u53 Z2735 53),(R (R Z4798 u78 78) u127 127),(R Z7108 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z7169 u46 46) u64 64),(R u1 Z12 1),(R u1 Z12 1)⟩,Z1328,(R u57 Z2922 57),(R (R (R Z4825 u78 78) u93 93) u127 127)⟩,⟨⟨Z250,(R (R Z7434 u16 16) u30 30),Z250,Z250⟩,Z1761,Z3325,(R (R Z5390 u109 109) u112 112)⟩,⟨⟨(R Z543 u91 91),(R Z7647 u30 30),(R Z543 u91 91),(R Z543 u91 91)⟩,(R u121 Z2125 121),Z3647,(R (R Z5710 u103 103) u112 112)⟩,⟨(R (R (R Z968 u87 87) u91 91) u115 115),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R Z4196 u87 87) u91 91),(R Z6944 u16 16)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z7251 u30 30),(R u65 Z34 65),(R u65 Z34 65)⟩,Z1367,(R u60 (R u57 Z2950 57) 60),(R (R Z5095 u91 91) u112 112)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z7460 u16 16) u64 64) u95 95),(R u4 Z346 4),(R u4 Z346 4)⟩,(R u4 Z1828 4),Z3385,(R (R (R Z5456 u91 91) u103 103) u109 109)⟩,⟨⟨(R u68 Z590 68),(R Z7689 u30 30),(R u68 Z590 68),(R u68 Z590 68)⟩,Z2185,Z3756,(R (R Z5789 u109 109) u112 112)⟩,⟨(R u68 Z1008 68),Z2459,(R Z4310 u127 127),(R Z6996 u30 30)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z7339 u46 46),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,(R Z1472 u30 30),(R u57 Z3011 57),(R (R Z5220 u87 87) u91 91)⟩,⟨⟨(R u65 Z415 65),(R (R Z7488 u16 16) u64 64),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u68 Z1864 68),Z3456,(R (R Z5492 u91 91) u112 112)⟩,⟨⟨(R u79 Z744 79),(R (R Z7733 u30 30) u95 95),(R u79 Z744 79),(R u79 Z744 79)⟩,Z2228,Z3859,(R (R Z6784 u16 16) u95 95)⟩,⟨(R (R Z1125 u85 85) u118 118),(R (R Z2611 u113 113) u118 118),(R Z4690 u127 127),(R Z7038 u16 16)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z7392 u46 46),(R u68 Z171 68),(R u68 Z171 68)⟩,(R u32 Z1611 32),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R Z5312 u87 87) u127 127)⟩,⟨⟨Z464,(R (R Z7588 u30 30) u95 95),Z464,Z464⟩,Z1995,Z3594,(R Z5549 u93 93)⟩,⟨⟨Z871,(R Z7788 u95 95),Z871,Z871⟩,(R u60 Z2261 60),Z3882,(R (R Z6847 u30 30) u64 64)⟩,⟨(R u57 Z1248 57),(R u53 Z2760 53),(R (R Z4803 u78 78) u91 91),(R Z7124 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z7192 u16 16) u30 30),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1335,(R u57 Z2929 57),(R Z4859 u78 78)⟩,⟨⟨(R Z276 u78 78),(R (R Z7445 u16 16) u30 30),(R Z276 u78 78),(R Z276 u78 78)⟩,Z1787,Z3339,(R (R Z5421 u91 91) u93 93)⟩,⟨⟨(R u4 Z555 4),(R (R Z7651 u30 30) u64 64),(R u4 Z555 4),(R u4 Z555 4)⟩,Z2164,Z3696,(R (R (R Z5725 u103 103) u109 109) u112 112)⟩,⟨(R u4 Z976 4),Z2401,(R Z4220 u87 87),(R Z6967 u46 46)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z7261 u46 46) u95 95),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,(R u32 Z1399 32),(R u121 Z2977 121),(R (R Z5107 u93 93) u109 109)⟩,⟨⟨(R u68 Z365 68),(R (R Z7470 u16 16) u46 46),(R u68 Z365 68),(R u68 Z365 68)⟩,(R u4 Z1836 4),Z3413,(R (R Z5466 u91 91) u112 112)⟩,⟨⟨(R Z620 u15 15),(R Z7694 u30 30),(R Z620 u15 15),(R Z620 u15 15)⟩,Z2196,Z3763,(R (R Z5823 u109 109) u115 115)⟩,⟨(R u68 Z1015 68),(R u57 (R u53 Z2512 53) 57),(R (R Z4378 u93 93) u103 103),(R (R Z7008 u64 64) u95 95)⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z7352 u64 64),(R u4 Z156 4),(R u4 Z156 4)⟩,(R (R (R Z1549 u78 78) u93 93) u96 96),(R u60 Z3072 60),(R (R (R Z5227 u87 87) u93 93) u109 109)⟩,⟨⟨(R u65 Z424 65),(R Z7512 u30 30),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1937,Z3493,(R (R Z5501 u91 91) u115 115)⟩,⟨⟨(R u79 Z753 79),(R (R (R Z7740 u30 30) u64 64) u95 95),(R u79 Z753 79),(R u79 Z753 79)⟩,Z2234,Z3864,Z6798⟩,⟨Z1135,Z2666,(R (R Z4753 u78 78) u91 91),(R Z7067 u64 64)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z7400 u16 16),(R u1 Z176 1),(R u1 Z176 1)⟩,Z1659,(R (R Z3205 u118 118) u125 125),(R (R Z5319 u91 91) u109 109)⟩,⟨⟨(R Z488 u78 78),(R (R Z7596 u30 30) u64 64),(R Z488 u78 78),(R Z488 u78 78)⟩,(R Z2053 u56 56),Z3614,(R (R Z5558 u93 93) u127 127)⟩,⟨⟨Z895,(R (R Z7795 u64 64) u95 95),Z895,Z895⟩,(R Z2290 u112 112),Z3886,(R Z6870 u46 46)⟩,⟨(R (R Z1282 u91 91) u93 93),(R u120 (R u119 Z2893 119) 120),(R (R Z4807 u78 78) u91 91),(R (R Z7133 u30 30) u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z7201 u16 16) u64 64),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1339,(R u121 Z2937 121),(R (R Z4875 u78 78) u127 127)⟩,⟨⟨(R Z302 u15 15),(R (R (R Z7449 u16 16) u30 30) u46 46),(R Z302 u15 15),(R Z302 u15 15)⟩,(R Z1813 u103 103),Z3353,(R (R Z5425 u91 91) u93 93)⟩,⟨⟨(R u68 Z574 68),(R Z7666 u64 64),(R u68 Z574 68),(R u68 Z574 68)⟩,Z2174,Z3727,(R Z5753 u109 109)⟩,⟨(R u4 Z984 4),Z2406,(R Z4254 u91 91),(R Z6978 u46 46)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z7279 u46 46),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,(R (R (R Z1442 u91 91) u96 96) u124 124),(R u121 Z2981 121),(R (R Z5140 u103 103) u109 109)⟩,⟨⟨(R u68 Z372 68),(R (R Z7475 u16 16) u46 46),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u68 Z1851 68),Z3422,(R (R Z5473 u91 91) u109 109)⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z7704 u64 64) u95 95),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,Z2219,Z3789,(R (R Z5868 u115 115) u127 127)⟩,⟨(R u53 Z1032 53),Z2581,(R (R Z4418 u93 93) u127 127),Z7020⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z7359 u30 30),(R u68 Z161 68),(R u68 Z161 68)⟩,(R u32 Z1557 32),(R (R u60 Z3077 60) u64 64),(R (R Z5257 u87 87) u127 127)⟩,⟨⟨(R u65 Z431 65),(R (R Z7535 u46 46) u95 95),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1968,Z3505,(R (R Z5531 u93 93) u127 127)⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R (R Z7762 u30 30) u64 64),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,Z2238,Z3874,(R Z6829 u30 30)⟩,⟨Z1183,(R u53 Z2724 53),(R (R (R Z4770 u78 78) u87 87) u93 93),(R Z7076 u16 16)⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z7413 u16 16) u30 30),(R u1 Z193 1),(R u1 Z193 1)⟩,(R (R Z1706 u101 101) u113 113),(R (R Z3209 u118 118) u125 125),(R (R Z5326 u91 91) u127 127)⟩,⟨⟨(R Z514 u15 15),(R Z7622 u64 64),(R Z514 u15 15),(R Z514 u15 15)⟩,(R u57 Z2089 57),Z3632,(R (R Z5570 u93 93) u112 112)⟩,⟨⟨Z911,(R (R Z7845 u46 46) u64 64),Z911,Z911⟩,(R (R Z2294 u112 112) u124 124),(R (R Z3989 u78 78) u91 91),(R Z6882 u64 64)⟩,⟨Z1315,(R u120 Z2903 120),(R (R Z4814 u78 78) u93 93),(R (R Z7141 u46 46) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z7159 u46 46),(R u1 Z8 1),(R u1 Z8 1)⟩,Z1322,(R u57 Z2918 57),(R (R (R Z4819 u78 78) u93 93) u112 112)⟩,⟨⟨Z228,(R Z7428 u16 16),Z228,Z228⟩,Z1743,(R Z3237 u55 55),(R Z5382 u109 109)⟩,⟨⟨Z523,(R Z7644 u30 30),Z523,Z523⟩,(R u121 Z2117 121),Z3642,(R Z5679 u127 127)⟩,⟨Z940,Z2321,(R Z4134 u93 93),(R (R Z6937 u16 16) u95 95)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z7244 u46 46),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1358,(R u60 (R u57 Z2947 57) 60),(R (R Z5088 u91 91) u93 93)⟩,⟨⟨(R u4 Z335 4),(R (R Z7455 u16 16) u95 95),(R u4 Z335 4),(R u4 Z335 4)⟩,(R u4 Z1822 4),Z3376,(R (R Z5446 u91 91) u109 109)⟩,⟨⟨(R u68 Z586 68),(R (R Z7684 u46 46) u64 64),(R u68 Z586 68),(R u68 Z586 68)⟩,Z2180,Z3737,Z5777⟩,⟨(R u68 Z1002 68),Z2415,(R Z4282 u109 109),(R Z6991 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z7303 u16 16) u46 46),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,(R Z1469 u30 30),(R u60 (R u57 Z3002 57) 60),(R (R Z5210 u87 87) u91 91)⟩,⟨⟨(R u1 Z389 1),(R (R Z7484 u16 16) u46 46),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u68 Z1860 68),Z3445,(R (R (R Z5487 u91 91) u109 109) u127 127)⟩,⟨⟨(R u79 Z736 79),(R Z7727 u46 46),(R u79 Z736 79),(R u79 Z736 79)⟩,Z2224,Z3837,(R Z6775 u46 46)⟩,⟨Z1116,(R (R Z2607 u113 113) u118 118),(R Z4650 u112 112),(R (R Z7033 u46 46) u64 64)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z7369 u64 64) u95 95),(R u68 Z168 68),(R u68 Z168 68)⟩,Z1566,(R (R Z3179 u46 46) u64 64),(R (R (R Z5291 u87 87) u109 109) u127 127)⟩,⟨⟨Z459,(R Z7578 u30 30),Z459,Z459⟩,Z1982,Z3589,(R Z5542 u93 93)⟩,⟨⟨(R u65 Z851 65),(R (R Z7783 u46 46) u95 95),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u60 Z2248 60),Z3879,(R (R Z6844 u30 30) u46 46)⟩,⟨Z1235,(R (R u53 Z2736 53) u55 55),(R (R (R Z4799 u78 78) u91 91) u93 93),(R Z7114 u46 46)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z7171 u64 64),(R u1 Z13 1),(R u1 Z13 1)⟩,Z1329,(R u57 Z2926 57),(R (R Z4848 u78 78) u127 127)⟩,⟨⟨Z251,(R (R Z7440 u16 16) u46 46),Z251,Z251⟩,Z1762,Z3327,(R (R Z5396 u109 109) u127 127)⟩,⟨⟨Z546,(R (R Z7648 u30 30) u46 46),Z546,Z546⟩,Z2136,Z3651,(R (R Z5717 u103 103) u109 109)⟩,⟨(R (R (R Z969 u87 87) u91 91) u115 115),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R Z4198 u87 87) u93 93),(R (R Z6945 u16 16) u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z7252 u30 30),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,Z1394,(R u57 Z2951 57),(R Z5096 u91 91)⟩,⟨⟨(R u4 Z347 4),(R Z7462 u16 16),(R u4 Z347 4),(R u4 Z347 4)⟩,(R u4 Z1831 4),Z3386,(R (R (R Z5457 u91 91) u103 103) u112 112)⟩,⟨⟨(R u68 Z592 68),(R Z7691 u30 30),(R u68 Z592 68),(R u68 Z592 68)⟩,Z2186,Z3758,(R (R Z5795 u109 109) u127 127)⟩,⟨(R u68 Z1010 68),(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R Z4314 u91 91) u93 93),(R (R Z6997 u30 30) u46 46)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z7342 u64 64),(R u4 Z145 4),(R u4 Z145 4)⟩,Z1473,(R u57 Z3012 57),(R (R (R Z5221 u87 87) u91 91) u127 127)⟩,⟨⟨(R u65 Z418 65),(R Z7502 u30 30),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u53 Z1879 53),Z3458,(R (R (R Z5493 u91 91) u112 112) u127 127)⟩,⟨⟨(R u79 Z746 79),(R (R Z7736 u30 30) u95 95),(R u79 Z746 79),(R u79 Z746 79)⟩,Z2230,Z3860,(R Z6787 u16 16)⟩,⟨(R (R Z1126 u85 85) u118 118),Z2623,(R Z4692 u127 127),(R Z7049 u46 46)⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z7394 u46 46) u64 64),(R u68 Z172 68),(R u68 Z172 68)⟩,(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z5313 u91 91) u93 93)⟩,⟨⟨Z476,(R Z7591 u30 30),Z476,Z476⟩,Z2030,Z3595,(R (R Z5550 u93 93) u127 127)⟩,⟨⟨Z885,(R (R Z7790 u64 64) u95 95),Z885,Z885⟩,Z2264,Z3883,(R (R Z6852 u46 46) u95 95)⟩,⟨(R u57 Z1254 57),(R u53 Z2762 53),(R (R Z4804 u78 78) u91 91),(R Z7127 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z7193 u16 16) u95 95),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1336,(R u121 Z2930 121),(R (R Z4867 u78 78) u127 127)⟩,⟨⟨(R Z279 u78 78),(R (R Z7446 u16 16) u30 30),(R Z279 u78 78),(R Z279 u78 78)⟩,Z1788,Z3341,(R (R Z5422 u91 91) u93 93)⟩,⟨⟨(R u4 Z560 4),(R (R Z7656 u46 46) u95 95),(R u4 Z560 4),(R u4 Z560 4)⟩,Z2167,Z3707,(R (R (R Z5731 u103 103) u109 109) u127 127)⟩,⟨(R u4 Z978 4),Z2402,(R (R Z4222 u87 87) u109 109),(R Z6970 u64 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z7264 u64 64) u95 95),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,(R u60 (R u32 Z1401 32) 60),(R u121 Z2978 121),(R (R Z5108 u93 93) u112 112)⟩,⟨⟨(R u68 Z366 68),(R Z7472 u16 16),(R u68 Z366 68),(R u68 Z366 68)⟩,(R u4 Z1837 4),Z3415,(R Z5467 u91 91)⟩,⟨⟨(R Z621 u15 15),(R Z7695 u30 30),(R Z621 u15 15),(R Z621 u15 15)⟩,Z2198,Z3764,(R (R (R Z5831 u109 109) u115 115) u127 127)⟩,⟨(R u68 Z1016 68),(R u57 (R u53 Z2518 53) 57),(R (R Z4390 u93 93) u109 109),(R Z7015 u64 64)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z7353 u30 30) u95 95),(R u4 Z157 4),(R u4 Z157 4)⟩,(R (R (R Z1550 u78 78) u93 93) u96 96),(R (R u60 Z3073 60) u64 64),(R (R (R Z5228 u87 87) u93 93) u112 112)⟩,⟨⟨(R u65 Z427 65),(R Z7518 u46 46),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1961,Z3496,(R (R Z5508 u91 91) u127 127)⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R (R Z7747 u30 30) u64 64),(R (R u79 Z754 79) u95 95),(R (R u79 Z754 79) u95 95)⟩,Z2235,Z3866,(R Z6819 u30 30)⟩,⟨Z1137,(R u60 Z2668 60),(R (R Z4754 u78 78) u93 93),(R Z7071 u16 16)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z7401 u16 16) u30 30),(R u1 Z180 1),(R u1 Z180 1)⟩,(R u1 Z1663 1),(R (R Z3206 u118 118) u125 125),(R (R Z5320 u91 91) u112 112)⟩,⟨⟨(R Z491 u78 78),(R (R Z7601 u46 46) u95 95),(R Z491 u78 78),(R Z491 u78 78)⟩,(R u120 Z2068 120),Z3615,(R (R (R Z5559 u93 93) u109 109) u112 112)⟩,⟨⟨Z901,Z7797,Z901,Z901⟩,(R (R Z2291 u112 112) u124 124),Z3935,(R Z6874 u46 46)⟩,⟨Z1288,(R u120 (R u119 Z2894 119) 120),(R (R (R Z4808 u78 78) u91 91) u115 115),(R Z7134 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z7223 u46 46),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1340,(R u121 Z2938 121),(R (R (R Z4876 u78 78) u109 109) u112 112)⟩,⟨⟨(R Z303 u15 15),(R (R Z7450 u16 16) u30 30),(R Z303 u15 15),(R Z303 u15 15)⟩,(R (R Z1814 u103 103) u115 115),Z3355,(R (R (R Z5426 u91 91) u93 93) u115 115)⟩,⟨⟨(R u68 Z577 68),(R Z7672 u64 64),(R u68 Z577 68),(R u68 Z577 68)⟩,Z2175,Z3729,(R Z5760 u127 127)⟩,⟨(R u4 Z987 4),Z2407,(R Z4258 u93 93),(R Z6981 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z7282 u64 64),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,(R (R (R Z1443 u91 91) u96 96) u124 124),(R u121 Z2982 121),Z5148⟩,⟨⟨(R u68 Z373 68),(R (R Z7478 u16 16) u64 64),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u68 Z1853 68),Z3424,(R (R Z5474 u91 91) u112 112)⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z7717 u64 64),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,Z2220,Z3803,(R Z6716 u16 16)⟩,⟨(R u53 Z1038 53),Z2582,(R Z4530 u103 103),(R Z7021 u64 64)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z7360 u30 30),(R u68 Z164 68),(R u68 Z164 68)⟩,(R u32 Z1558 32),(R u57 (R u53 Z3110 53) 57),(R (R (R Z5267 u87 87) u103 103) u127 127)⟩,⟨⟨Z436,(R (R Z7563 u46 46) u64 64),Z436,Z436⟩,(R (R Z1971 u101 101) u118 118),Z3506,(R (R (R Z5534 u93 93) u103 103) u109 109)⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z7765 u30 30) u46 46) u64 64),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,Z2239,Z3875,(R Z6835 u46 46)⟩,⟨(R u32 Z1184 32),(R u53 Z2725 53),(R (R (R Z4783 u78 78) u87 87) u127 127),(R (R Z7078 u16 16) u46 46)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z7419 u16 16) u46 46),(R u65 Z202 65),(R u65 Z202 65)⟩,Z1734,(R (R Z3232 u55 55) u64 64),(R Z5331 u93 93)⟩,⟨⟨(R Z515 u15 15),(R Z7633 u30 30),(R Z515 u15 15),(R Z515 u15 15)⟩,(R u57 Z2095 57),Z3633,(R (R (R Z5571 u93 93) u112 112) u127 127)⟩,⟨⟨Z913,(R (R Z7850 u46 46) u64 64),Z913,Z913⟩,(R Z2316 u46 46),(R (R Z3991 u78 78) u91 91),(R Z6900 u64 64)⟩,⟨Z1316,(R u120 Z2905 120),(R (R (R Z4815 u78 78) u93 93) u103 103),(R Z7142 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z7163 u46 46),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1325,(R u57 Z2920 57),(R (R Z4820 u78 78) u93 93)⟩,⟨⟨Z242,(R (R Z7430 u16 16) u46 46),Z242,Z242⟩,Z1755,(R (R (R (R Z3313 u96 96) u112 112) u124 124) u127 127),(R Z5383 u112 112)⟩,⟨⟨(R u79 Z526 79),(R Z7645 u30 30),(R u79 Z526 79),(R u79 Z526 79)⟩,(R u121 Z2119 121),Z3644,(R (R Z5692 u112 112) u127 127)⟩,⟨(R (R Z966 u87 87) u115 115),Z2391,(R Z4186 u127 127),(R Z6940 u16 16)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z7247 u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1363,(R u60 (R u57 Z2948 57) 60),(R (R Z5091 u91 91) u103 103)⟩,⟨⟨(R u4 Z340 4),(R (R (R Z7457 u16 16) u46 46) u95 95),(R u4 Z340 4),(R u4 Z340 4)⟩,(R u4 Z1825 4),Z3382,(R (R Z5447 u91 91) u112 112)⟩,⟨⟨(R u68 Z587 68),(R Z7686 u64 64),(R u68 Z587 68),(R u68 Z587 68)⟩,Z2181,Z3739,(R Z5778 u127 127)⟩,⟨(R u68 Z1004 68),Z2418,Z4290,(R (R Z6992 u30 30) u95 95)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z7306 u16 16) u64 64),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,(R Z1470 u30 30),(R u60 (R u57 Z3003 57) 60),(R (R (R Z5211 u87 87) u91 91) u103 103)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z7485 u16 16) u46 46) u64 64),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u68 Z1862 68),Z3446,(R (R Z5488 u91 91) u112 112)⟩,⟨⟨(R u79 Z738 79),(R (R Z7729 u46 46) u64 64),(R u79 Z738 79),(R u79 Z738 79)⟩,Z2225,Z3854,(R Z6781 u16 16)⟩,⟨Z1119,(R (R Z2608 u113 113) u118 118),(R Z4651 u112 112),(R Z7035 u64 64)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z7384 u46 46),(R u68 Z169 68),(R u68 Z169 68)⟩,Z1568,(R (R Z3180 u30 30) u64 64),(R (R (R Z5297 u87 87) u112 112) u127 127)⟩,⟨⟨Z461,(R Z7584 u46 46),Z461,Z461⟩,Z1984,Z3591,(R (R Z5543 u93 93) u109 109)⟩,⟨⟨(R (R Z859 u85 85) u113 113),(R (R Z7786 u64 64) u95 95),(R (R Z859 u85 85) u113 113),(R (R Z859 u85 85) u113 113)⟩,(R u60 Z2254 60),Z3880,(R Z6845 u30 30)⟩,⟨(R u57 Z1239 57),(R u53 Z2758 53),(R (R Z4801 u78 78) u91 91),(R Z7117 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z7184 u46 46),(R u1 Z14 1),(R u1 Z14 1)⟩,Z1330,(R u57 Z2927 57),(R (R Z4849 u78 78) u103 103)⟩,⟨⟨Z264,(R (R Z7443 u16 16) u64 64),Z264,Z264⟩,Z1764,Z3331,(R (R Z5402 u112 112) u127 127)⟩,⟨⟨(R u4 Z548 4),(R Z7649 u30 30),(R u4 Z548 4),(R u4 Z548 4)⟩,Z2151,Z3689,(R (R Z5718 u103 103) u112 112)⟩,⟨Z970,(R (R Z2399 u78 78) u109 109),(R (R Z4210 u87 87) u103 103),(R Z6958 u64 64)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z7253 u30 30) u46 46),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,(R u32 Z1395 32),(R u57 Z2952 57),(R Z5100 u91 91)⟩,⟨⟨(R u4 Z353 4),(R Z7463 u16 16),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u4 Z1833 4),Z3390,(R (R (R Z5463 u91 91) u103 103) u127 127)⟩,⟨⟨Z599,(R Z7692 u30 30),Z599,Z599⟩,Z2189,Z3759,(R (R Z5801 u112 112) u127 127)⟩,⟨(R u68 Z1012 68),(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z4330 u91 91),(R (R Z7000 u30 30) u64 64)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z7343 u30 30),(R u4 Z147 4),(R u4 Z147 4)⟩,Z1544,(R u57 Z3014 57),(R (R Z5223 u87 87) u93 93)⟩,⟨⟨(R u65 Z421 65),(R Z7508 u46 46),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u53 Z1885 53),Z3489,(R Z5497 u91 91)⟩,⟨⟨(R u79 Z749 79),(R (R (R Z7737 u30 30) u46 46) u95 95),(R u79 Z749 79),(R u79 Z749 79)⟩,Z2232,Z3861,(R (R Z6789 u16 16) u46 46)⟩,⟨(R Z1128 u118 118),(R Z2634 u55 55),(R (R Z4706 u115 115) u127 127),(R Z7052 u64 64)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z7396 u64 64),(R u68 Z173 68),(R u68 Z173 68)⟩,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z3196,(R (R Z5316 u91 91) u103 103)⟩,⟨⟨Z482,(R Z7592 u30 30),Z482,Z482⟩,Z2032,Z3596,(R (R Z5551 u93 93) u109 109)⟩,⟨⟨Z887,(R (R Z7792 u46 46) u95 95),Z887,Z887⟩,Z2270,Z3884,(R Z6853 u95 95)⟩,⟨(R u121 Z1270 121),(R u53 Z2763 53),(R (R (R Z4805 u78 78) u91 91) u109 109),(R (R Z7128 u30 30) u95 95)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z7196 u16 16),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1337,(R u121 Z2933 121),(R (R Z4868 u78 78) u109 109)⟩,⟨⟨(R Z280 u78 78),(R (R Z7447 u16 16) u30 30),(R Z280 u78 78),(R Z280 u78 78)⟩,Z1789,Z3351,(R (R (R Z5423 u91 91) u93 93) u109 109)⟩,⟨⟨(R u4 Z561 4),(R (R Z7659 u64 64) u95 95),(R u4 Z561 4),(R u4 Z561 4)⟩,Z2169,Z3725,(R (R (R Z5737 u103 103) u112 112) u127 127)⟩,⟨(R u4 Z980 4),Z2403,(R Z4230 u87 87),(R Z6972 u30 30)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z7271 u64 64),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,(R u60 (R u32 Z1407 32) 60),(R u121 Z2979 121),(R Z5109 u93 93)⟩,⟨⟨(R u68 Z367 68),(R (R Z7473 u16 16) u64 64),(R u68 Z367 68),(R u68 Z367 68)⟩,(R u4 Z1838 4),Z3417,(R Z5471 u91 91)⟩,⟨⟨(R (R (R Z650 u78 78) u93 93) u109 109),(R (R Z7696 u30 30) u64 64),(R (R (R Z650 u78 78) u93 93) u109 109),(R (R (R Z650 u78 78) u93 93) u109 109)⟩,Z2207,Z3775,(R (R Z5852 u112 112) u127 127)⟩,⟨(R u53 Z1027 53),Z2560,(R Z4398 u93 93),Z7017⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z7357 u30 30),(R u4 Z158 4),(R u4 Z158 4)⟩,(R u32 Z1554 32),(R (R u60 Z3074 60) u64 64),(R (R Z5233 u87 87) u93 93)⟩,⟨⟨(R u65 Z428 65),(R (R Z7522 u30 30) u95 95),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1963,Z3501,(R Z5523 u93 93)⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R (R Z7753 u30 30) u64 64),(R (R u79 Z755 79) u95 95),(R (R u79 Z755 79) u95 95)⟩,Z2236,Z3868,(R Z6825 u46 46)⟩,⟨Z1146,(R u60 Z2681 60),(R (R Z4767 u78 78) u127 127),(R (R Z7072 u16 16) u30 30)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z7409 u16 16),(R u1 Z186 1),(R u1 Z186 1)⟩,(R u1 Z1672 1),(R Z3207 u125 125),(R (R Z5322 u91 91) u115 115)⟩,⟨⟨(R Z492 u78 78),(R (R Z7604 u64 64) u95 95),(R Z492 u78 78),(R Z492 u78 78)⟩,(R u120 Z2072 120),Z3619,(R (R (R Z5565 u93 93) u109 109) u127 127)⟩,⟨⟨Z905,Z7824,Z905,Z905⟩,(R Z2292 u124 124),(R (R Z3982 u78 78) u87 87),(R Z6878 u46 46)⟩,⟨Z1302,(R u120 (R u119 Z2895 119) 120),(R (R Z4811 u78 78) u91 91),(R Z7135 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z7228 u30 30),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1346,(R u121 Z2944 121),(R (R (R Z4882 u78 78) u109 109) u127 127)⟩,⟨⟨(R Z306 u15 15),(R (R Z7451 u16 16) u30 30),(R Z306 u15 15),(R Z306 u15 15)⟩,(R Z1815 u115 115),Z3359,(R (R Z5429 u91 91) u93 93)⟩,⟨⟨(R u68 Z580 68),(R Z7674 u46 46),(R u68 Z580 68),(R u68 Z580 68)⟩,Z2176,Z3732,(R (R Z5761 u109 109) u112 112)⟩,⟨(R u4 Z989 4),Z2409,(R Z4270 u103 103),(R Z6982 u30 30)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z7289 u46 46) u64 64),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,(R (R Z1444 u91 91) u124 124),Z2999,(R Z5182 u127 127)⟩,⟨⟨(R u68 Z377 68),(R (R Z7479 u16 16) u46 46),(R u68 Z377 68),(R u68 Z377 68)⟩,(R u68 Z1854 68),Z3425,(R (R Z5480 u91 91) u127 127)⟩,⟨⟨(R u79 Z732 79),(R Z7719 u46 46),(R u79 Z732 79),(R u79 Z732 79)⟩,Z2221,Z3806,Z6719⟩,⟨Z1076,Z2600,Z4566,(R Z7023 u46 46)⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z7361 u30 30) u64 64),(R u68 Z165 68),(R u68 Z165 68)⟩,(R u32 Z1560 32),(R u57 (R u53 Z3116 53) 57),(R Z5271 u87 87)⟩,⟨⟨Z440,(R Z7568 u30 30),Z440,Z440⟩,(R (R Z1973 u101 101) u118 118),Z3566,(R (R (R Z5535 u93 93) u103 103) u112 112)⟩,⟨⟨(R u1 Z814 1),(R (R Z7767 u30 30) u64 64),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2240,Z3876,(R Z6838 u64 64)⟩,⟨(R u32 Z1193 32),(R u53 Z2731 53),(R (R Z4784 u78 78) u91 91),(R (R Z7081 u16 16) u64 64)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z7422 u16 16) u64 64),(R u65 Z206 65),(R u65 Z206 65)⟩,Z1735,(R (R Z3233 u55 55) u64 64),(R (R Z5333 u93 93) u112 112)⟩,⟨⟨Z517,(R Z7639 u46 46),Z517,Z517⟩,(R u57 Z2100 57),Z3635,(R Z5575 u93 93)⟩,⟨Z914,(R Z2318 u46 46),(R (R Z3993 u78 78) u93 93),(R Z6916 u64 64)⟩,⟨Z1317,(R u120 (R Z2911 u118 118) 120),(R (R Z4816 u78 78) u93 93),(R (R Z7144 u64 64) u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z7167 u46 46),(R u1 Z11 1),(R u1 Z11 1)⟩,Z1326,(R u57 Z2921 57),(R (R Z4824 u78 78) u93 93)⟩,⟨⟨Z248,(R (R Z7433 u16 16) u64 64),Z248,Z248⟩,Z1760,Z3323,(R Z5389 u127 127)⟩,⟨⟨(R u79 Z532 79),(R Z7646 u30 30),(R u79 Z532 79),(R u79 Z532 79)⟩,(R u121 Z2123 121),Z3645,(R (R Z5709 u103 103) u109 109)⟩,⟨(R (R Z967 u91 91) u115 115),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R Z4194 u87 87) u91 91),(R (R Z6942 u16 16) u46 46)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z7248 u30 30) u95 95),(R u65 Z33 65),(R u65 Z33 65)⟩,Z1364,(R u60 (R u57 Z2949 57) 60),(R (R Z5094 u91 91) u109 109)⟩,⟨⟨(R u4 Z341 4),(R (R Z7458 u16 16) u95 95),(R u4 Z341 4),(R u4 Z341 4)⟩,(R u4 Z1827 4),Z3384,(R (R Z5453 u91 91) u127 127)⟩,⟨⟨(R u68 Z589 68),(R (R Z7688 u30 30) u95 95),(R u68 Z589 68),(R u68 Z589 68)⟩,Z2183,Z3741,(R Z5788 u127 127)⟩,⟨(R u68 Z1006 68),(R (R (R (R Z2448 u103 103) u109 109) u112 112) u127 127),Z4306,(R Z6995 u30 30)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z7333 u30 30),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,(R Z1471 u30 30),(R u57 Z3010 57),(R (R (R Z5214 u87 87) u91 91) u109 109)⟩,⟨⟨(R u1 Z398 1),(R (R Z7487 u16 16) u64 64),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u68 Z1863 68),Z3451,(R (R (R Z5489 u91 91) u112 112) u115 115)⟩,⟨⟨(R u79 Z740 79),(R Z7731 u64 64),(R u79 Z740 79),(R u79 Z740 79)⟩,Z2226,Z3858,(R (R Z6783 u16 16) u30 30)⟩,⟨(R (R Z1124 u85 85) u118 118),(R (R Z2609 u113 113) u118 118),(R Z4652 u112 112),(R Z7036 u64 64)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z7388 u46 46),(R u68 Z170 68),(R u68 Z170 68)⟩,Z1571,(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z5306 u87 87) u115 115) u127 127)⟩,⟨⟨Z462,(R Z7587 u64 64),Z462,Z462⟩,Z1986,Z3593,(R (R Z5544 u93 93) u112 112)⟩,⟨⟨Z864,(R (R Z7787 u46 46) u95 95),Z864,Z864⟩,(R u60 Z2259 60),Z3881,(R Z6846 u30 30)⟩,⟨(R u57 Z1242 57),(R u53 Z2759 53),(R (R (R Z4802 u78 78) u91 91) u103 103),(R Z7118 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z7191 u16 16),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1331,(R u57 Z2928 57),(R (R (R Z4858 u78 78) u103 103) u127 127)⟩,⟨⟨(R Z275 u78 78),(R (R (R Z7444 u16 16) u30 30) u95 95),(R Z275 u78 78),(R Z275 u78 78)⟩,Z1765,Z3337,(R (R Z5419 u91 91) u93 93)⟩,⟨⟨(R u4 Z554 4),(R Z7650 u30 30),(R u4 Z554 4),(R u4 Z554 4)⟩,(R Z2159 u46 46),Z3691,(R (R Z5724 u103 103) u127 127)⟩,⟨(R u4 Z973 4),(R (R Z2400 u78 78) u112 112),(R Z4214 u87 87),(R Z6961 u30 30)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z7256 u30 30) u64 64),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,(R u60 Z1398 60),(R u57 Z2953 57),(R (R Z5101 u91 91) u127 127)⟩,⟨⟨(R u68 Z361 68),(R (R Z7467 u16 16) u64 64),(R u68 Z361 68),(R u68 Z361 68)⟩,(R u4 Z1834 4),Z3412,(R (R Z5465 u91 91) u109 109)⟩,⟨⟨Z609,(R (R Z7693 u30 30) u46 46),Z609,Z609⟩,Z2194,Z3762,(R (R (R Z5822 u109 109) u112 112) u127 127)⟩,⟨(R u68 Z1013 68),(R (R Z2479 u16 16) u64 64),(R Z4346 u91 91),(R (R Z7005 u46 46) u95 95)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z7349 u46 46),(R u4 Z154 4),(R u4 Z154 4)⟩,(R (R (R Z1547 u78 78) u93 93) u96 96),(R u57 Z3015 57),(R (R (R Z5224 u87 87) u93 93) u103 103)⟩,⟨⟨(R u65 Z422 65),(R Z7511 u64 64),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1924,Z3491,(R (R Z5498 u91 91) u127 127)⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R (R Z7739 u30 30) u95 95),(R (R u79 Z752 79) u95 95),(R (R u79 Z752 79) u95 95)⟩,Z2233,Z3863,(R (R Z6792 u16 16) u64 64)⟩,⟨Z1134,(R Z2635 u55 55),(R Z4730 u127 127),(R Z7064 u46 46)⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z7399 u16 16),(R u68 Z174 68),(R u68 Z174 68)⟩,(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),Z3200,(R Z5317 u91 91)⟩,⟨⟨(R Z487 u78 78),(R (R Z7593 u30 30) u46 46),(R Z487 u78 78),(R Z487 u78 78)⟩,Z2052,Z3613,(R (R Z5552 u93 93) u112 112)⟩,⟨⟨Z888,(R (R (R Z7793 u46 46) u64 64) u95 95),Z888,Z888⟩,(R (R Z2289 u112 112) u124 124),Z3885,(R (R Z6855 u64 64) u95 95)⟩,⟨(R u121 Z1271 121),(R u120 (R u119 Z2890 119) 120),(R (R (R Z4806 u78 78) u91 91) u112 112),(R Z7132 u30 30)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z7198 u16 16) u46 46),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1338,(R u121 Z2934 121),(R (R Z4869 u78 78) u112 112)⟩,⟨⟨Z281,(R (R Z7448 u16 16) u30 30),Z281,Z281⟩,Z1790,Z3352,(R (R (R Z5424 u91 91) u93 93) u112 112)⟩,⟨⟨(R u4 Z566 4),Z7662,(R u4 Z566 4),(R u4 Z566 4)⟩,Z2173,Z3726,(R (R (R Z5746 u103 103) u115 115) u127 127)⟩,⟨(R u4 Z982 4),Z2404,(R (R Z4250 u87 87) u127 127),Z6976⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z7277 u64 64),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,(R (R Z1441 u91 91) u96 96),(R u121 Z2980 121),(R (R Z5114 u93 93) u127 127)⟩,⟨⟨(R u68 Z371 68),(R Z7474 u16 16),(R u68 Z371 68),(R u68 Z371 68)⟩,(R u68 Z1848 68),Z3420,(R (R Z5472 u91 91) u127 127)⟩,⟨⟨Z657,(R (R Z7701 u46 46) u95 95),Z657,Z657⟩,Z2216,Z3787,(R (R Z5856 u115 115) u127 127)⟩,⟨(R u53 Z1030 53),Z2576,(R Z4414 u93 93),(R Z7018 u46 46)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R Z7358 u30 30) u46 46),(R u68 Z160 68),(R u68 Z160 68)⟩,(R u32 Z1555 32),(R (R u60 Z3075 60) u64 64),(R (R (R Z5234 u87 87) u93 93) u127 127)⟩,⟨⟨(R u65 Z430 65),(R (R Z7530 u30 30) u64 64),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1965,Z3503,(R (R Z5525 u93 93) u112 112)⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R (R Z7758 u30 30) u64 64),(R (R u79 Z756 79) u95 95),(R (R u79 Z756 79) u95 95)⟩,Z2237,Z3873,(R Z6828 u64 64)⟩,⟨Z1182,(R (R Z2716 u115 115) u124 124),(R (R (R Z4769 u78 78) u87 87) u91 91),(R (R Z7073 u16 16) u95 95)⟩⟩,⟨⟨⟨(R u1 Z192 1),(R (R Z7410 u16 16) u64 64),(R u1 Z192 1),(R u1 Z192 1)⟩,(R u65 Z1689 65),(R (R Z3208 u118 118) u125 125),(R Z5325 u91 91)⟩,⟨⟨Z493,(R Z7619 u46 46),Z493,Z493⟩,(R (R Z2078 u103 103) u112 112),Z3620,(R (R (R Z5567 u93 93) u112 112) u115 115)⟩,⟨⟨Z908,(R (R Z7839 u46 46) u64 64),Z908,Z908⟩,(R (R Z2293 u112 112) u124 124),(R Z3986 u78 78),(R (R Z6880 u46 46) u64 64)⟩,⟨Z1312,(R u120 Z2902 120),(R (R (R Z4812 u78 78) u91 91) u127 127),(R (R Z7136 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z7237 u64 64),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1347,(R (R u121 (R Z2945 u113 113) 121) u125 125),(R (R (R Z4888 u78 78) u112 112) u127 127)⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R (R (R Z7452 u16 16) u30 30) u64 64),(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,(R (R Z1816 u103 103) u115 115),Z3373,(R (R (R Z5430 u91 91) u93 93) u127 127)⟩,⟨⟨(R u68 Z581 68),(R Z7677 u64 64),(R u68 Z581 68),(R u68 Z581 68)⟩,Z2177,Z3733,(R (R Z5767 u109 109) u127 127)⟩,⟨(R u4 Z990 4),Z2412,Z4274,Z6985⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z7297 u16 16) u30 30),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,(R (R (R Z1445 u91 91) u96 96) u124 124),(R u60 (R u57 Z3000 57) 60),(R (R Z5193 u87 87) u91 91)⟩,⟨⟨(R u68 Z378 68),(R (R Z7482 u16 16) u64 64),(R u68 Z378 68),(R u68 Z378 68)⟩,(R u68 Z1857 68),Z3427,(R (R (R Z5481 u91 91) u109 109) u112 112)⟩,⟨⟨(R u79 Z733 79),(R Z7722 u64 64),(R u79 Z733 79),(R u79 Z733 79)⟩,Z2222,Z3823,Z6720⟩,⟨Z1088,Z2601,Z4567,(R Z7026 u64 64)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z7366 u46 46) u95 95),(R u68 Z166 68),(R u68 Z166 68)⟩,(R u32 Z1562 32),(R u57 (R u53 Z3122 53) 57),(R (R Z5277 u87 87) u109 109)⟩,⟨⟨Z447,(R Z7574 u46 46),Z447,Z447⟩,(R (R Z1974 u101 101) u118 118),Z3575,(R (R (R Z5537 u93 93) u103 103) u115 115)⟩,⟨⟨(R u65 Z840 65),(R (R Z7768 u30 30) u64 64),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2242,Z3877,(R (R Z6839 u30 30) u95 95)⟩,⟨(R u120 Z1221 120),(R u53 Z2732 53),(R (R Z4785 u78 78) u93 93),(R Z7106 u64 64)⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z7423 u16 16),(R u65 Z212 65),(R u65 Z212 65)⟩,Z1736,(R Z3234 u64 64),(R (R Z5339 u93 93) u127 127)⟩,⟨⟨(R Z518 u15 15),(R Z7642 u64 64),(R Z518 u15 15),(R Z518 u15 15)⟩,(R u57 Z2102 57),Z3637,(R (R (R Z5580 u93 93) u115 115) u127 127)⟩,⟨Z935,(R Z2319 u46 46),Z4126,(R Z6934 u16 16)⟩,⟨Z1319,(R u57 Z2914 57),(R (R Z4817 u78 78) u93 93),(R Z7151 u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16221 ok16221)
