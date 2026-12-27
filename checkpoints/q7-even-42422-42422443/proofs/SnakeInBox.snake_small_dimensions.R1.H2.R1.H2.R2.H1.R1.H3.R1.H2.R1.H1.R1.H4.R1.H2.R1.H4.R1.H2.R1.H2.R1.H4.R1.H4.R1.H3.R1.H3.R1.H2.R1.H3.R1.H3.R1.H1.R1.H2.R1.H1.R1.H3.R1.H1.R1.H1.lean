import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s30417 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473791) (lf 8191345269503022563398) (lf 90117)) (node (lf 1400875) (lf 1135006070466150452) (lf 1400875) (lf 1400875)) (node (lf 14430134467) (lf 1022413882368851988) (lf 14430134467) (lf 14430134467)) (node (lf 2056437) (lf 8560172037099036901396) (lf 2056437) (lf 2056437))) (node (node (lf 1138699) (lf 1144016568860000314) (lf 1138699) (lf 1138699)) (node (lf 3959873587) (lf 1144050653250650166) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 16845832248) (lf 1794139) (lf 1794139)) (node (lf 2056411) (lf 114359276273686) (lf 2056411) (lf 2056411))) (node (node (lf 12147957909) (lf 1144040758250029158) (lf 12147957909) (lf 12147957909)) (node (lf 105015911276699) (lf 138553095848026) (lf 105015911276699) (lf 105015911276699)) (node (lf 811075) (lf 7969732107153134878732) (lf 811075) (lf 811075)) (node (lf 3309863) (lf 972891874627551264) (lf 3309863) (lf 3309863))) (node (node (lf 6375563279) (lf 9150566939844758159404) (lf 6375563279) (lf 6375563279)) (node (lf 5436416071) (lf 9150666042126304673878) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 7674593210272011567118) (lf 1941675) (lf 1941675)) (node (lf 3227993) (lf 7231952435987167510576) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1335435) (lf 1080958476085460999) (lf 1335435) (lf 1335435)) (node (lf 33538124898317) (lf 102260219002934) (lf 33538124898317) (lf 33538124898317)) (node (lf 12544200349672429617172) (lf 16845553686) (lf 12544200349672429617172) (lf 12544200349672429617172)) (node (lf 16712114357) (lf 6789095455934860443670) (lf 16712114357) (lf 16712114357))) (node (node (lf 9887652990688889487364) (lf 16912539772) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 33538661720085) (lf 1080966172667183162) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956933029609626) (lf 1022435875957178438) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 14093884496544902398014) (lf 999883785980084250) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 2214797333) (lf 8043591158634331406380) (lf 2214797333) (lf 2214797333)) (node (lf 4228341815) (lf 139654083887216) (lf 4228341815) (lf 4228341815)) (node (lf 108203214782563297027211302) (lf 104463000387596) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3408183) (lf 7969786163542802956324) (lf 3408183) (lf 3408183))) (node (node (lf 11476983971) (lf 9298276000423524368428) (lf 11476983971) (lf 11476983971)) (node (lf 14564335817) (lf 9298239996915272777818) (lf 14564335817) (lf 14564335817)) (node (lf 893029) (lf 107761669537806) (lf 893029) (lf 893029)) (node (lf 3424613) (lf 7969876246530466807864) (lf 3424613) (lf 3424613)))) (node (node (node (lf 122887) (lf 1035926879402246196) (lf 122887) (lf 122887)) (node (lf 792728653582860428) (lf 16912449590) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 135804250415255) (lf 124809065988128) (lf 135804250415255) (lf 135804250415255)) (node (lf 16712130791) (lf 936831191234117654) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288604689) (lf 138546787287045) (lf 3288604689) (lf 3288604689)) (node (lf 34638441930803) (lf 102261293056058) (lf 34638441930803) (lf 34638441930803)) (node (lf 1826911) (lf 16846094424) (lf 1826911) (lf 1826911)) (node (lf 3514795) (lf 114359544709146) (lf 3514795) (lf 3514795))) (node (node (lf 50031738707979) (lf 102266124582956) (lf 50031738707979) (lf 50031738707979)) (node (lf 1556656) (lf 6711672916) (lf 1556656) (lf 1556656)) (node (lf 66527500738633) (lf 6789077437138304417806) (lf 66527500738633) (lf 66527500738633)) (node (lf 3195197) (lf 7969849213937586257956) (lf 3195197) (lf 3195197))) (node (node (lf 810742502202318980) (lf 837768493180338228) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 6241738765) (lf 1080990361923141732) (lf 6241738765) (lf 6241738765)) (node (lf 17114734831) (lf 7231799298206673846292) (lf 17114734831) (lf 17114734831)) (node (lf 3375473) (lf 12751192124) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1106053) (lf 126452897726518) (lf 1106053) (lf 1106053)) (node (lf 7583703085) (lf 1080983764853276726) (lf 7583703085) (lf 7583703085)) (node (lf 53332287332425) (lf 1022424878693253158) (lf 53332287332425) (lf 53332287332425)) (node (lf 136905641238713) (lf 8191183113528157863958) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 10403094675) (lf 139646433230855) (lf 10403094675) (lf 10403094675)) (node (lf 11511025036863824265240) (lf 16107044948) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332690051161) (lf 7231790286609372577804) (lf 53332690051161) (lf 53332690051161)) (node (lf 3277077) (lf 12348489760) (lf 3277077) (lf 3277077))) (node (node (lf 120956615032972) (lf 136350985551916) (lf 120956615032972) (lf 120956615032972)) (node (lf 109964384813188) (lf 1144046255204073556) (lf 109964384813188) (lf 109964384813188)) (node (lf 909421) (lf 8117261024846317568014) (lf 909421) (lf 909421)) (node (lf 3490125) (lf 855775192826740774) (lf 3490125) (lf 3490125))) (node (node (lf 3288670245) (lf 1035926877187506228) (lf 3288670245) (lf 3288670245)) (node (lf 16107839688) (lf 124803965485068) (lf 16107839688) (lf 16107839688)) (node (lf 132507057660081) (lf 91269397528596) (lf 132507057660081) (lf 132507057660081)) (node (lf 3449251) (lf 114361960628286) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 155659) (lf 810742499852582956) (lf 118761215164496) (lf 155659)) (node (lf 3959775267) (lf 1116991671688265780) (lf 3959775267) (lf 3959775267)) (node (lf 981902380672499858) (lf 1130511268542185492) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2056439) (lf 8191291198819703324692) (lf 2056439) (lf 2056439))) (node (node (lf 1812062219) (lf 14630838362) (lf 1812062219) (lf 1812062219)) (node (lf 12550824099) (lf 119859250413626) (lf 12550824099) (lf 12550824099)) (node (lf 104576584825608357357961290) (lf 127558583386172) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1711436586065690684) (lf 120956346138646) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 84023517546404981246148614) (lf 1135043454465704056) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1126004372998013082) (lf 16107044960) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1859747) (lf 7231871351402665394188) (lf 1859747) (lf 1859747)) (node (lf 3522861) (lf 990910671452045344) (lf 3522861) (lf 3522861))) (node (node (lf 6375858199) (lf 1035922479141093420) (lf 6375858199) (lf 6375858199)) (node (lf 5973286981) (lf 9372062999808240975958) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 828740400788733966) (lf 1958059) (lf 1958059)) (node (lf 3359067) (lf 11811651632) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1597603) (lf 1144008872412823596) (lf 1597603) (lf 1597603)) (node (lf 33538124849165) (lf 1080966172666970166) (lf 33538124849165) (lf 33538124849165)) (node (lf 47834326425623) (lf 1022435873004388378) (lf 47834326425623) (lf 47834326425623)) (node (lf 8523817079) (lf 7674539171474529533974) (lf 8523817079) (lf 8523817079))) (node (node (lf 139279) (lf 119855693643860) (lf 139279) (lf 139279)) (node (lf 101716973740197) (lf 8043744288718243676218) (lf 101716973740197) (lf 101716973740197)) (node (lf 53332555817045) (lf 16845946950) (lf 53332555817045) (lf 53332555817045)) (node (lf 140204310257855) (lf 91269800181786) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 5972959257) (lf 9150395803058917769260) (lf 5972959257) (lf 5972959257)) (node (lf 8523341883) (lf 981902372551442516) (lf 8523341883) (lf 8523341883)) (node (lf 131407143297191) (lf 114358605185036) (lf 131407143297191) (lf 131407143297191)) (node (lf 3178809) (lf 7231952429390097743908) (lf 3178809) (lf 3178809))) (node (node (lf 55528894275619) (lf 12080037940) (lf 55528894275619) (lf 55528894275619)) (node (lf 614467) (lf 9372081016405773746266) (lf 614467) (lf 614467)) (node (lf 892973) (lf 8191291195521168441358) (lf 892973) (lf 892973)) (node (lf 3359079) (lf 8191291218610912624696) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1171591) (lf 1135006070465789959) (lf 1171591) (lf 1171591)) (node (lf 1062944631225090188) (lf 6711574582) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804653068439) (lf 1859616) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 1044917583901622294) (lf 16577781975) (lf 16577781975))) (node (node (lf 11879456911) (lf 139646433132551) (lf 11879456911) (lf 11879456911)) (node (lf 30239992635415) (lf 1080966172667314234) (lf 30239992635415) (lf 30239992635415)) (node (lf 69825498701911) (lf 16846127196) (lf 69825498701911) (lf 69825498701911)) (node (lf 3211529) (lf 122056126218266) (lf 3211529) (lf 3211529))) (node (node (lf 14698111115) (lf 837764095133827116) (lf 14698111115) (lf 14698111115)) (node (lf 97322144410151951708749891) (lf 139646433230932) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 108807456308923179341512744) (lf 7305586271203111387150) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3326269) (lf 8191237164420267802660) (lf 3326269) (lf 3326269))) (node (node (lf 6912663591) (lf 9371783757939645825076) (lf 6912663591) (lf 6912663591)) (node (lf 6241689613) (lf 1144050653250650212) (lf 6241689613) (lf 6241689613)) (node (lf 62129856913489) (lf 747678904554356756) (lf 62129856913489) (lf 62129856913489)) (node (lf 3482023) (lf 13153894460) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1646727) (lf 138546787041287) (lf 1646727) (lf 1646727)) (node (lf 11879686313) (lf 6711672886) (lf 11879686313) (lf 11879686313)) (node (lf 103971162662587912732344344) (lf 16845684774) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1121531563521933496) (lf 999881586957058070) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013723795) (lf 131950321729636) (lf 12013723795) (lf 12013723795)) (node (lf 12416622745) (lf 119861129461846) (lf 12416622745) (lf 12416622745)) (node (lf 53332690018337) (lf 675616912067182604) (lf 53332690018337) (lf 53332690018337)) (node (lf 3227927) (lf 491552) (lf 3227927) (lf 3227927))) (node (node (lf 4228128795) (lf 981879282807242796) (lf 4228128795) (lf 4228128795)) (node (lf 12027664485213765386246) (lf 981902372954128470) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 909411) (lf 828740400520101902) (lf 909411) (lf 909411)) (node (lf 3391829) (lf 7969849215037097885734) (lf 3391829) (lf 3391829))) (node (node (lf 7046832169) (lf 963869282746941492) (lf 7046832169) (lf 7046832169)) (node (lf 131955422724240) (lf 1022438071088152588) (lf 131955422724240) (lf 131955422724240)) (node (lf 8892402629997261095088) (lf 7969822183543728963604) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3219847) (lf 122058542137406) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 94566926155820) (lf 127557308317776) (lf 1138821)) (node (lf 11611234443) (lf 9150620987438333214772) (lf 11611234443) (lf 11611234443)) (node (lf 46734814781461) (lf 15234924564) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056419) (lf 118757188632596) (lf 2056419) (lf 2056419))) (node (node (lf 13624254603) (lf 1106020) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 131953878499386) (lf 31339638579237) (lf 31339638579237)) (node (lf 104576584825607806998102042) (lf 972881979761164350) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1139548161054703836) (lf 792718200034033690) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 963853893275631750) (lf 1144050653854679160) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 68723570860085) (lf 16107044964) (lf 68723570860085) (lf 68723570860085)) (node (lf 13134568226422340206628) (lf 7969786150348663422988) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3457327) (lf 14764703776) (lf 3457327) (lf 3457327))) (node (node (lf 1297089471455625232) (lf 1080958476085919788) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 7047159881) (lf 1135026961187078234) (lf 7047159881) (lf 7047159881)) (node (lf 1663147) (lf 990869989521588238) (lf 1663147) (lf 1663147)) (node (lf 3490139) (lf 8191291214212866113584) (lf 3490139) (lf 3490139)))) (node (node (node (lf 172037) (lf 12080701492) (lf 172037) (lf 172037)) (node (lf 90673421238057828838834188) (lf 688182) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511405016791359471638) (lf 16845586458) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 8559982887014198624278) (lf 8523800679) (lf 8523800679))) (node (node (lf 9597698182) (lf 6711574535) (lf 9597698182) (lf 9597698182)) (node (lf 134702591025317) (lf 9150548933142830039098) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725718605909) (lf 1022439175163199568) (lf 68725718605909) (lf 68725718605909)) (node (lf 1148555360443547838) (lf 855768595756974106) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 14563877015) (lf 11543167020) (lf 14563877015) (lf 14563877015)) (node (lf 8523341879) (lf 1135024762163740756) (lf 8523341879) (lf 8523341879)) (node (lf 9076843046387410583718) (lf 5534689832924518449166) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309881) (lf 855774093315112996) (lf 3309881) (lf 3309881))) (node (node (lf 88255274414891845003001860) (lf 98962757828660) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14698504387) (lf 139646433263712) (lf 14698504387) (lf 14698504387)) (node (lf 1957999) (lf 8191345238716696985614) (lf 1957999) (lf 1957999)) (node (lf 3539303) (lf 118759604551736) (lf 3539303) (lf 3539303)))) (node (node (node (lf 204807) (lf 102263641554998) (lf 204807) (lf 204807)) (node (lf 4228259855) (lf 138546787287094) (lf 4228259855) (lf 4228259855)) (node (lf 9076798002144061571222) (lf 1022418281489170468) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1693419988264484952) (lf 90170020102166) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 14027202705) (lf 1080983766262743130) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 9298239979323086733370) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6376087639) (lf 16846225512) (lf 6376087639) (lf 6376087639)) (node (lf 3326217) (lf 999890383049900064) (lf 3326217) (lf 3326217))) (node (node (lf 981886983751221386) (lf 9297996777246626889772) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 13624729795) (lf 138546787418196) (lf 13624729795) (lf 13624729795)) (node (lf 136905372803273) (lf 8191029986742780477454) (lf 136905372803273) (lf 136905372803273)) (node (lf 3490115) (lf 118758262374436) (lf 3490115) (lf 3490115))) (node (node (lf 1035920284480454790) (lf 12080382004) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124504285399777292) (lf 9372063008604333998182) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 111225344864161882050265136) (lf 999880487445200916) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3473779) (lf 999917870841004092) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1646725) (lf 102263507648570) (lf 1646725) (lf 1646725)) (node (lf 132503030833297) (lf 139646433230902) (lf 132503030833297) (lf 132503030833297)) (node (lf 136903762043081) (lf 990888681689284656) (lf 136903762043081) (lf 136903762043081)) (node (lf 1121530463204868280) (lf 8117423158830949711894) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 7748434236364146507923) (lf 138547525812324) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1116994424494424216) (lf 136353804124246) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332555735073) (lf 84671790792716) (lf 53332555735073) (lf 53332555735073)) (node (lf 3277089) (lf 999903577189629984) (lf 3277089) (lf 3277089))) (node (node (lf 6375612439) (lf 1080958476085788716) (lf 6375612439) (lf 6375612439)) (node (lf 127008023060679) (lf 9298140915524447191126) (lf 127008023060679) (lf 127008023060679)) (node (lf 811083) (lf 936826793187606542) (lf 811083) (lf 811083)) (node (lf 3359063) (lf 8117504232420335550502) (lf 3359063) (lf 3359063))) (node (node (lf 12416524455) (lf 981883681524891700) (lf 12416524455) (lf 12416524455)) (node (lf 6107603027) (lf 1022401787338113038) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 936830091722719252) (lf 974947) (lf 974947)) (node (lf 3441021) (lf 114362363281476) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1204359) (lf 1035922481221517356) (lf 127557845188696) (lf 1204359)) (node (lf 1417261) (lf 9372026952319524274228) (lf 1417261) (lf 1417261)) (node (lf 51132995510293) (lf 972859989528608790) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859763) (lf 122055723565076) (lf 1859763) (lf 1859763))) (node (node (lf 11476885643) (lf 16644087928) (lf 11476885643) (lf 11476885643)) (node (lf 29140480991253) (lf 963872580610719802) (lf 29140480991253) (lf 29140480991253)) (node (lf 122610245066907) (lf 15235268670) (lf 122610245066907) (lf 122610245066907)) (node (lf 1139548161054703836) (lf 882790193923620890) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1677910037) (lf 810742494550982700) (lf 1677910037) (lf 1677910037)) (node (lf 1423205656064114740) (lf 136354877866086) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 65427989127239) (lf 101164465455116) (lf 65427989127239) (lf 65427989127239)) (node (lf 3375413) (lf 747687702123823140) (lf 3375413) (lf 3375413))) (node (node (lf 87650737709102135901454371) (lf 9150620983040286703660) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15638012103) (lf 1117012562409193562) (lf 15638012103) (lf 15638012103)) (node (lf 8389533805) (lf 8117423154432903200782) (lf 8389533805) (lf 8389533805)) (node (lf 3490145) (lf 120958090969136) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1220741) (lf 98964972798004) (lf 1220741) (lf 1220741)) (node (lf 97318390243469) (lf 819254) (lf 97318390243469) (lf 97318390243469)) (node (lf 122610110881991) (lf 15234203680) (lf 122610110881991) (lf 122610110881991)) (node (lf 7986798647) (lf 828744798566613014) (lf 7986798647) (lf 7986798647))) (node (node (lf 5435957263) (lf 131950321729620) (lf 5435957263) (lf 5435957263)) (node (lf 1098979476296319140) (lf 8855419042361449857082) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8389402717) (lf 1022438076188426328) (lf 8389402717) (lf 8389402717)) (node (lf 3227907) (lf 7969849208440028119066) (lf 3227907) (lf 3227907))) (node (node (lf 972878684850667668) (lf 1080958476085542956) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12819308721) (lf 1035947767908483156) (lf 12819308721) (lf 12819308721)) (node (lf 66527500755045) (lf 8191020979543525720078) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473723) (lf 990882084149493796) (lf 3473723) (lf 3473723))) (node (node (lf 6641602578041397330052) (lf 102266661453876) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6241787979) (lf 1135039055815114848) (lf 6241787979) (lf 6241787979)) (node (lf 8523735143) (lf 127552879132686) (lf 8523735143) (lf 8523735143)) (node (lf 3457387) (lf 972881979022753852) (lf 3457387) (lf 3457387)))) (node (node (node (lf 335897) (lf 8926265398) (lf 335897) (lf 335897)) (node (lf 11142328850567661961230) (lf 1135024762163740726) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1777753) (lf 15235055652) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 7674638250666331865110) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1812111379) (lf 126452897726560) (lf 1812111379) (lf 1812111379)) (node (lf 31339772813337) (lf 14362001492) (lf 31339772813337) (lf 31339772813337)) (node (lf 139652943790294) (lf 7674485122781442850828) (lf 139652943790294) (lf 139652943790294)) (node (lf 3293453) (lf 101159096746016) (lf 3293453) (lf 3293453))) (node (node (lf 14832279693) (lf 119858310889516) (lf 14832279693) (lf 14832279693)) (node (lf 6778560579) (lf 1135033558256894036) (lf 6778560579) (lf 6778560579)) (node (lf 1080992019110232232) (lf 6789095451536813932558) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3260743) (lf 8560081975002093977638) (lf 3260743) (lf 3260743))) (node (node (lf 2751782949) (lf 139650057355316) (lf 2751782949) (lf 2751782949)) (node (lf 7584096337) (lf 1022395190134030348) (lf 7584096337) (lf 7584096337)) (node (lf 132507192074417) (lf 8560027921910960783380) (lf 132507192074417) (lf 132507192074417)) (node (lf 3309943) (lf 14898937916) (lf 3309943) (lf 3309943)))) (node (node (node (lf 1384601) (lf 1035930177937129530) (lf 1384601) (lf 1384601)) (node (lf 1466419) (lf 1144040757645852726) (lf 1466419) (lf 1466419)) (node (lf 136354006220952) (lf 124806918275128) (lf 136354006220952) (lf 136354006220952)) (node (lf 1007707) (lf 8191237156723686408214) (lf 1007707) (lf 1007707))) (node (node (lf 10182981044251920580612) (lf 1117019160485757030) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 94905178124558541550665754) (lf 14630551642) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738600452128) (lf 6125057699778824273932) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3227941) (lf 999906875724562464) (lf 3227941) (lf 3227941))) (node (node (lf 1812127759) (lf 963864884700430380) (lf 1812127759) (lf 1812127759)) (node (lf 8486466154191170060422) (lf 1135024762163822678) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 1044913185855111182) (lf 1958125) (lf 1958125)) (node (lf 3490135) (lf 8191345251910836518950) (lf 3490135) (lf 3490135))) (node (node (lf 15637749925) (lf 9371927873127721943092) (lf 15637749925) (lf 15637749925)) (node (lf 6107586627) (lf 15234875406) (lf 6107586627) (lf 6107586627)) (node (lf 811059) (lf 8191210134026410508308) (lf 811059) (lf 811059)) (node (lf 3359103) (lf 120959433146436) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 548869) (lf 3506559) (lf 8117540284307098763344) (lf 548869)) (node (lf 368683) (lf 1144013269855109172) (lf 368683) (lf 368683)) (node (lf 14430134419) (lf 1022418280415428628) (lf 14430134419) (lf 14430134419)) (node (lf 2007267) (lf 107762072190996) (lf 2007267) (lf 2007267))) (node (node (lf 1006739467) (lf 1144016568994218042) (lf 1006739467) (lf 1006739467)) (node (lf 12550840499) (lf 1144052852273938486) (lf 12550840499) (lf 12550840499)) (node (lf 52233044189267) (lf 104460248924220) (lf 52233044189267) (lf 52233044189267)) (node (lf 2056379) (lf 8191327228716233981974) (lf 2056379) (lf 2056379))) (node (node (lf 810731505810817156) (lf 1144046255673950320) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 139652607492186) (lf 105015911211163) (lf 105015911211163)) (node (lf 811043) (lf 90169349013516) (lf 811043) (lf 811043)) (node (lf 3375405) (lf 990906273405468704) (lf 3375405) (lf 3375405))) (node (node (lf 6375858203) (lf 9298140892434703007788) (lf 6375858203) (lf 6375858203)) (node (lf 5973286983) (lf 9298239994716249522262) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 7969741115451901263886) (lf 1958115) (lf 1958115)) (node (lf 3277145) (lf 8560118009296671146032) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1597579) (lf 1116987274514333740) (lf 1597579) (lf 1597579)) (node (lf 33538393350181) (lf 981886979388424246) (lf 33538393350181) (lf 33538393350181)) (node (lf 1761367) (lf 124804904779802) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 693636810013884438) (lf 16980549813) (lf 16980549813))) (node (node (lf 11610988683) (lf 17046741118) (lf 11610988683) (lf 11610988683)) (node (lf 11363464596172608782372) (lf 1116994970223018042) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 9224362949183415074970) (lf 1022438074980466758) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 14093884496544365527102) (lf 1044919782924877850) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 3825410069) (lf 810742497369554988) (lf 3825410069) (lf 3825410069)) (node (lf 4228341815) (lf 138555109113976) (lf 4228341815) (lf 4228341815)) (node (lf 131407277777095) (lf 8191237151226128269324) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 8560081973902582349860) (lf 3424567) (lf 3424567))) (node (node (lf 12013854883) (lf 9372062976718496792620) (lf 12013854883) (lf 12013854883)) (node (lf 15638077641) (lf 9372026973210245202010) (lf 15638077641) (lf 15638077641)) (node (lf 7315693613) (lf 108861181181966) (lf 7315693613) (lf 7315693613)) (node (lf 3457381) (lf 8117450199120411656248) (lf 3457381) (lf 3457381)))) (node (node (node (lf 188423) (lf 1080962875541815348) (lf 188423) (lf 188423)) (node (lf 1062946280693907620) (lf 17046683702) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609976631447) (lf 124809334456352) (lf 122609976631447) (lf 122609976631447)) (node (lf 16712130775) (lf 972859988789952534) (lf 16712130775) (lf 16712130775))) (node (node (lf 5436088337) (lf 138547391594580) (lf 5436088337) (lf 5436088337)) (node (lf 34638441930791) (lf 1080966172667281466) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332690034775) (lf 1044959922884509788) (lf 53332690034775) (lf 53332690034775)) (node (lf 3547567) (lf 118757591285786) (lf 3547567) (lf 3547567))) (node (node (lf 12550627475) (lf 837764094328520748) (lf 12550627475) (lf 12550627475)) (node (lf 12752191664) (lf 131948912312404) (lf 12752191664) (lf 12752191664)) (node (lf 66527500738601) (lf 675618013457858574) (lf 66527500738601) (lf 66527500738601)) (node (lf 3244349) (lf 8191210142822503530532) (lf 3244349) (lf 3244349))) (node (node (lf 1368103) (lf 837768493448773684) (lf 1368103) (lf 1368103)) (node (lf 6241787973) (lf 1135033558256894052) (lf 6241787973) (lf 6241787973)) (node (lf 17114718439) (lf 8191029990041315360788) (lf 17114718439) (lf 17114718439)) (node (lf 3408241) (lf 936856480001851452) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1187975) (lf 131950321729590) (lf 1187975) (lf 1187975)) (node (lf 7583703081) (lf 1117012562409111606) (lf 7583703081) (lf 7583703081)) (node (lf 66526963769429) (lf 1022425978204897318) (lf 66526963769429) (lf 66526963769429)) (node (lf 136905641107641) (lf 101165136543766) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013707411) (lf 139647037456480) (lf 12013707411) (lf 12013707411)) (node (lf 11511308765289750265880) (lf 16643981396) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 53332690051153) (lf 7674512144379207122956) (lf 53332690051153) (lf 53332690051153)) (node (lf 3293461) (lf 104457765879840) (lf 3293461) (lf 3293461))) (node (node (lf 14765162636) (lf 138550008840236) (lf 14765162636) (lf 14765162636)) (node (lf 13222035588) (lf 1135043453861691476) (lf 13222035588) (lf 13222035588)) (node (lf 893027) (lf 8191048001141289992206) (lf 893027) (lf 893027)) (node (lf 3260753) (lf 882796790993616934) (lf 3260753) (lf 3260753))) (node (node (lf 3825541157) (lf 1080962874132299828) (lf 3825541157) (lf 3825541157)) (node (lf 14027391120) (lf 1130511268005314572) (lf 14027391120) (lf 14027391120)) (node (lf 132506789224625) (lf 96766955749396) (lf 132506789224625) (lf 132506789224625)) (node (lf 3473785) (lf 8560262132181328658494) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 286731) (lf 94566925910060) (lf 8191345275000580702288) (lf 286731)) (node (lf 3959775243) (lf 1135006070466183220) (lf 3959775243) (lf 3959775243)) (node (lf 48933972369477) (lf 1022435872601735188) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023651) (lf 8560226080294565445652) (lf 2023651) (lf 2023651))) (node (node (lf 9597722763) (lf 1089632) (lf 9597722763) (lf 9597722763)) (node (lf 12550824083) (lf 12483035194) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357961242) (lf 811068) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14020088513050138345532) (lf 8560289131788860375062) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 118207768879251) (lf 1135043453861691399) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126002723126591642) (lf 16643981408) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 59930430971941) (lf 91268860657676) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359023) (lf 999917870841004064) (lf 3359023) (lf 3359023))) (node (node (lf 6375858191) (lf 1080958476085887020) (lf 6375858191) (lf 6375858191)) (node (lf 7047028805) (lf 119853479100506) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 7674674275065304383502) (lf 1859787) (lf 1859787)) (node (lf 3391835) (lf 104465416306736) (lf 3391835) (lf 3391835)))) (node (node (node (lf 7158066364012550996100) (lf 98964972421172) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723173) (lf 1116994970222805046) (lf 59927477723173) (lf 59927477723173)) (node (lf 65427317907527) (lf 1022438072027676698) (lf 65427317907527) (lf 65427317907527)) (node (lf 8121147495) (lf 7969687076654419230742) (lf 8121147495) (lf 8121147495))) (node (node (lf 79174434898054) (lf 8926265428) (lf 79174434898054) (lf 79174434898054)) (node (lf 101716973740181) (lf 963872581281824826) (lf 101716973740181) (lf 101716973740181)) (node (lf 6510321755) (lf 972891875365814352) (lf 6510321755) (lf 6510321755)) (node (lf 140203773386943) (lf 8191147086930162090010) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 5973155865) (lf 9297969755648862617644) (lf 5973155865) (lf 5973155865)) (node (lf 8523341883) (lf 117654187327572) (lf 8523341883) (lf 8523341883)) (node (lf 135805189808295) (lf 8191345237617185357836) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211577) (lf 7674674287159932289060) (lf 3211577) (lf 3211577))) (node (node (lf 55528894308389) (lf 98961684086836) (lf 55528894308389) (lf 55528894308389)) (node (lf 745547) (lf 126450683117664) (lf 745547) (lf 745547)) (node (lf 16980517101) (lf 114358739402766) (lf 16980517101) (lf 16980517101)) (node (lf 3408231) (lf 114361557975096) (lf 3408231) (lf 3408231)))) (node (node (node (lf 1237127) (lf 1144013270325116980) (lf 1237127) (lf 1237127)) (node (lf 1062946280693858444) (lf 126450682986550) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 135804116066455) (lf 2056224) (lf 135804116066455) (lf 135804116066455)) (node (lf 2039929) (lf 10066591766) (lf 2039929) (lf 2039929))) (node (node (lf 14026940559) (lf 117654455762951) (lf 14026940559) (lf 14026940559)) (node (lf 65424633159703) (lf 1116994970223149114) (lf 65424633159703) (lf 65424633159703)) (node (lf 6510338135) (lf 15235530846) (lf 6510338135) (lf 6510338135)) (node (lf 3227913) (lf 127553684439066) (lf 3227913) (lf 3227913))) (node (node (lf 14698373275) (lf 837764095402262572) (lf 14698373275) (lf 14698373275)) (node (lf 13356277955) (lf 126450683117652) (lf 13356277955) (lf 13356277955)) (node (lf 108807751488355205487591464) (lf 7674521152677973508110) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3350935) (lf 107763145932836) (lf 3350935) (lf 3350935))) (node (node (lf 88859811120682653817520134) (lf 12080283700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 12249124504285802479684) (lf 1144052852273938532) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 62129454063665) (lf 828743699054985236) (lf 62129454063665) (lf 62129454063665)) (node (lf 3359091) (lf 13288128572) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1187973) (lf 139646903238710) (lf 1187973) (lf 1187973)) (node (lf 132503030833321) (lf 126450683084854) (lf 132503030833321) (lf 132503030833321)) (node (lf 103972048106303450790821912) (lf 124806381404208) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1121531563521802424) (lf 10066821142) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14161207443) (lf 136348368306276) (lf 14161207443) (lf 14161207443)) (node (lf 16711622837) (lf 14362083414) (lf 16711622837) (lf 16711622837)) (node (lf 53332689952801) (lf 6124994649384040972300) (lf 53332689952801) (lf 53332689952801)) (node (lf 3178785) (lf 882809985133166624) (lf 3178785) (lf 3178785))) (node (node (lf 6375612443) (lf 94564443127852) (lf 6375612443) (lf 6375612443)) (node (lf 98531217821732469624815622) (lf 981902373222563926) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1007727) (lf 78069352366094) (lf 1007727) (lf 1007727)) (node (lf 3424597) (lf 104464745218086) (lf 3424597) (lf 3424597))) (node (node (lf 7046897705) (lf 963869283015376948) (lf 7046897705) (lf 7046897705)) (node (lf 131955422724240) (lf 15234859020) (lf 131955422724240) (lf 131955422724240)) (node (lf 1085498367919390896) (lf 8117396136133673811988) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 3375485) (lf 7969930296323065118788) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204357) (lf 981879285692973100) (lf 8191345279398627213400) (lf 1204357)) (node (lf 12550758563) (lf 9298194940028278063156) (lf 12550758563) (lf 12550758563)) (node (lf 51133264076869) (lf 16845537300) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056403) (lf 8191345242015231868948) (lf 2056403) (lf 2056403))) (node (node (lf 10403045515) (lf 15436144742) (lf 10403045515) (lf 10403045515)) (node (lf 31339638579221) (lf 136351925076026) (lf 31339638579221) (lf 31339638579221)) (node (lf 122610379350227) (lf 1022435875420307518) (lf 122610379350227) (lf 122610379350227)) (node (lf 139105000128748) (lf 828746997589868570) (lf 139105000128748) (lf 139105000128748))) (node (node (lf 117657945956486) (lf 1144052852743716988) (lf 117657945956486) (lf 117657945956486)) (node (lf 68723570860077) (lf 16643981412) (lf 68723570860077) (lf 68723570860077)) (node (lf 13134568224772871192612) (lf 8560081960708442816524) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3522863) (lf 1044957166320730144) (lf 3522863) (lf 3522863))) (node (node (lf 1335331) (lf 1135001672419672108) (lf 1335331) (lf 1335331)) (node (lf 13490512069) (lf 1144034160576036954) (lf 13490512069) (lf 13490512069)) (node (lf 9224444023323630321834) (lf 999877188910546958) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539291) (lf 114361021104176) (lf 3539291) (lf 3539291)))) (node (node (node (lf 303109) (lf 98964972666932) (lf 303109) (lf 303109)) (node (lf 97318390292645) (lf 14362001462) (lf 97318390292645) (lf 97318390292645)) (node (lf 122610110882003) (lf 124805575901216) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523800663) (lf 84672461881366) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187857) (lf 9060515924) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 9298122885732774887482) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389369947) (lf 13959454800) (lf 8389369947) (lf 8389369947)) (node (lf 1148555359906676926) (lf 999883785980313626) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 12416393365) (lf 94563637575724) (lf 12416393365) (lf 12416393365)) (node (lf 1040447) (lf 1144031961552699476) (lf 1040447) (lf 1040447)) (node (lf 9076870067985174806694) (lf 666610812324053006) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359035) (lf 882795691481989156) (lf 3359035) (lf 3359035))) (node (node (lf 88255274414894044227608580) (lf 1080962874132054068) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 14698504331) (lf 1080990361923141728) (lf 14698504331) (lf 14698504331)) (node (lf 7584211047) (lf 120955809267726) (lf 7584211047) (lf 7584211047)) (node (lf 3309929) (lf 120958627840056) (lf 3309929) (lf 3309929)))) (node (node (node (lf 598023) (lf 1089590) (lf 598023) (lf 598023)) (node (lf 4228177935) (lf 139646433132598) (lf 4228177935) (lf 4228177935)) (node (lf 9076770979996205891734) (lf 124805576097828) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1693419988264484920) (lf 747680005542428694) (lf 1693419988264484920) (lf 1693419988264484920))) (node (node (lf 936845489248256140) (lf 6711672839) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 93696104730988573316399126) (lf 9372026955618059157562) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 8523604059) (lf 5534662810227242549260) (lf 8523604059) (lf 8523604059)) (node (lf 3195149) (lf 11140382752) (lf 3195149) (lf 3195149))) (node (node (lf 10403094669) (lf 9371783753541599313964) (lf 10403094669) (lf 10403094669)) (node (lf 14161600707) (lf 139646433263700) (lf 14161600707) (lf 14161600707)) (node (lf 136905372803241) (lf 8559964868217642598414) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260741) (lf 120957285662756) (lf 3260741) (lf 3260741))) (node (node (lf 126455112851590) (lf 131953475846196) (lf 126455112851590) (lf 126455112851590)) (node (lf 12249124504285802430476) (lf 9372081023002843512934) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 13577312605488510795824) (lf 9932374036) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3506547) (lf 14496235580) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1253521) (lf 102263507681338) (lf 1253521) (lf 1253521)) (node (lf 16174686377) (lf 139646433263670) (lf 16174686377) (lf 16174686377)) (node (lf 136903762043033) (lf 1044959919931719728) (lf 136903762043033) (lf 136903762043033)) (node (lf 2056315) (lf 8191210135125922136086) (lf 2056315) (lf 2056315))) (node (node (lf 1220629) (lf 139646903238756) (lf 1220629) (lf 1220629)) (node (lf 1531963) (lf 138552827412566) (lf 1531963) (lf 1531963)) (node (lf 53332287299617) (lf 936825693675978764) (lf 53332287299617) (lf 53332287299617)) (node (lf 3359011) (lf 12751192096) (lf 3359011) (lf 3359011))) (node (node (lf 4228128783) (lf 1116987273641623596) (lf 4228128783) (lf 4228128783)) (node (lf 127008023044291) (lf 117654455844950) (lf 127008023044291) (lf 127008023044291)) (node (lf 811051) (lf 972855590743441422) (lf 811051) (lf 811051)) (node (lf 3408215) (lf 8191291208715307974694) (lf 3408215) (lf 3408215))) (node (node (lf 15637749927) (lf 8855419039062914973748) (lf 15637749927) (lf 15637749927)) (node (lf 5704933443) (lf 124804099473422) (lf 5704933443) (lf 5704933443)) (node (lf 974931) (lf 999880487445430292) (lf 974931) (lf 974931)) (node (lf 3473789) (lf 8560262135479863541828) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 1335431) (lf 1035922481355735084) (lf 122060555403356) (lf 1335431)) (node (lf 26941055131661) (lf 9372062981116543303732) (lf 26941055131661) (lf 26941055131661)) (node (lf 12544200349672429731908) (lf 1022438071759241238) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 1728691) (lf 127553281785876) (lf 1728691) (lf 1728691))) (node (node (lf 13624369291) (lf 16643981319) (lf 13624369291) (lf 13624369291)) (node (lf 33538930286629) (lf 981886979388637242) (lf 33538930286629) (lf 33538930286629)) (node (lf 122610245001371) (lf 16845881406) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089087) (lf 936833390257373210) (lf 2089087) (lf 2089087))) (node (node (lf 2214797335) (lf 6862999537914772619308) (lf 2214797335) (lf 2214797335)) (node (lf 1423205656064114732) (lf 138553901154406) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 57731273252903) (lf 972854491232043020) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424565) (lf 7010510435711887654948) (lf 3424565) (lf 3424565))) (node (node (lf 11208532131) (lf 9298194935630231552044) (lf 11208532131) (lf 11208532131)) (node (lf 14027399365) (lf 1144034160576069722) (lf 14027399365) (lf 14027399365)) (node (lf 925805) (lf 8191210130727875624974) (lf 925805) (lf 925805)) (node (lf 3514795) (lf 122057602613296) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1351813) (lf 98962757812231) (lf 1351813) (lf 1351813)) (node (lf 130304007577765) (lf 15435874358) (lf 130304007577765) (lf 130304007577765)) (node (lf 135804653084887) (lf 124807723647008) (lf 135804653084887) (lf 135804653084887)) (node (lf 7986667575) (lf 82467398877206) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 136348368306260) (lf 2214731789) (lf 2214731789)) (node (lf 1098979476296319124) (lf 9150566947541339553850) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 8389369941) (lf 1022439175700070488) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 8191210137324945391642) (lf 3260675) (lf 3260675))) (node (node (lf 1269787) (lf 1116987273641377836) (lf 1269787) (lf 1269787)) (node (lf 12752191664) (lf 1080983764853276756) (lf 12752191664) (lf 12752191664)) (node (lf 66528037642343) (lf 81373390077966) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506491) (lf 999889283538452516) (lf 3506491) (lf 3506491))) (node (node (lf 774711505958748292) (lf 837768492375031860) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 5436432397) (lf 1144046255204073568) (lf 5436432397) (lf 5436432397)) (node (lf 909415) (lf 675621310113693716) (lf 909415) (lf 909415)) (node (lf 3506539) (lf 990896377800671292) (lf 3506539) (lf 3506539)))) (node (node (node (lf 598041) (lf 6442893319) (lf 598041) (lf 598041)) (node (lf 11142328850567259275278) (lf 119853210615862) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 53332287348821) (lf 16845668388) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775456441) (lf 8191147084731138834454) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5570207763) (lf 131950321729632) (lf 5570207763) (lf 5570207763)) (node (lf 66524279136309) (lf 14630469716) (lf 66524279136309) (lf 66524279136309)) (node (lf 14967062742) (lf 8190993956846249820172) (lf 14967062742) (lf 14967062742)) (node (lf 3178773) (lf 936849882931986464) (lf 3178773) (lf 3178773))) (node (node (lf 10335977612) (lf 11543511084) (lf 10335977612) (lf 10335977612)) (node (lf 6778593349) (lf 1144040757645852756) (lf 6778593349) (lf 6778593349)) (node (lf 1117020816129196200) (lf 7010456380421731205134) (lf 1117020816129196200) (lf 1117020816129196200)) (node (lf 3375437) (lf 96768163708966) (lf 3375437) (lf 3375437))) (node (node (lf 3288670247) (lf 981883680853753908) (lf 3288670247) (lf 3288670247)) (node (lf 6510223377) (lf 124803965255692) (lf 6510223377) (lf 6510223377)) (node (lf 132507191877809) (lf 90169885884436) (lf 132507191877809) (lf 132507191877809)) (node (lf 3375481) (lf 15570108476) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1646745) (lf 1080966174076698682) (lf 1646745) (lf 1646745)) (node (lf 3691421747) (lf 1135039055815114806) (lf 3691421747) (lf 3691421747)) (node (lf 1117012018962432152) (lf 990893079735795768) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1007675) (lf 108861718052886) (lf 1007675) (lf 1007675))) (node (node (lf 83418980840614172431630340) (lf 1135033558861054054) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550600218) (lf 126458467762266) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944727638820388896) (lf 6789140486433576091660) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3260709) (lf 13153894432) (lf 3260709) (lf 3260709))) (node (node (lf 4228079639) (lf 9150548925446248644652) (lf 4228079639) (lf 4228079639)) (node (lf 1035945575462789254) (lf 1144031961552781398) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 1941731) (lf 9529720846) (lf 1941731) (lf 1941731)) (node (lf 3539287) (lf 122056931524646) (lf 3539287) (lf 3539287))) (node (node (lf 12416589993) (lf 98962758172724) (lf 12416589993) (lf 12416589993)) (node (lf 6107586579) (lf 16845488142) (lf 6107586579) (lf 6107586579)) (node (lf 679987) (lf 7305793440084505690132) (lf 679987) (lf 679987)) (node (lf 3383707) (lf 122058944790596) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 155655) (lf 3539327) (lf 8191327260602071187536) (lf 155655)) (node (lf 3959791659) (lf 1035926877187637300) (lf 3959791659) (lf 3959791659)) (node (lf 14698569923) (lf 124804502355988) (lf 14698569923) (lf 14698569923)) (node (lf 2007251) (lf 108861583835156) (lf 2007251) (lf 2007251))) (node (node (lf 1812045835) (lf 1106004) (lf 1812045835) (lf 1812045835)) (node (lf 12148170915) (lf 12482936890) (lf 12148170915) (lf 12148170915)) (node (lf 52232909905947) (lf 124808529051708) (lf 52232909905947) (lf 52232909905947)) (node (lf 2072701) (lf 118757322850326) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 1144046255808168048) (lf 1237015) (lf 1237015)) (node (lf 1126004372998078634) (lf 819296) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1892579) (lf 747674507984289804) (lf 1892579) (lf 1892579)) (node (lf 3440941) (lf 999913472794427424) (lf 3440941) (lf 3440941))) (node (node (lf 4228046863) (lf 9371927868729675431980) (lf 4228046863) (lf 4228046863)) (node (lf 7047028807) (lf 9372026971011221946454) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 91268994875406) (lf 2056431) (lf 2056431)) (node (lf 3293529) (lf 972874282441343024) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1335443) (lf 1135001673023848492) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 102261024309302) (lf 26941055082509) (lf 26941055082509)) (node (lf 65427317923927) (lf 1022413882771505178) (lf 65427317923927) (lf 65427317923927)) (node (lf 138555110105268) (lf 7010456384819777716246) (lf 138555110105268) (lf 138555110105268))) (node (node (lf 11611021453) (lf 17046683655) (lf 11611021453) (lf 11611021453)) (node (lf 11363464596172608782356) (lf 1135009369000935482) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 9224371956382669815962) (lf 1044959921408114758) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 115457101795695841518534718) (lf 10335027226) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 5972893717) (lf 810742497637990444) (lf 5972893717) (lf 5972893717)) (node (lf 69823216705591) (lf 139654620758136) (lf 69823216705591) (lf 69823216705591)) (node (lf 131407277777063) (lf 107761535320076) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473719) (lf 96768029491236) (lf 3473719) (lf 3473719))) (node (node (lf 8338730055520019054755) (lf 9372080991117006307372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15638143177) (lf 9298276025712291807322) (lf 15638143177) (lf 15638143177)) (node (lf 1024109) (lf 7969930266636251168782) (lf 1024109) (lf 1024109)) (node (lf 3506533) (lf 7969930289725995352120) (lf 3506533) (lf 3506533)))) (node (node (node (lf 319495) (lf 1116991672560844852) (lf 319495) (lf 319495)) (node (lf 8707655931444491223180) (lf 119852807913526) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 118211661586583) (lf 124809468690464) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114783975) (lf 990874387567869974) (lf 17114783975) (lf 17114783975))) (node (node (lf 5436219409) (lf 139646433132549) (lf 5436219409) (lf 5436219409)) (node (lf 31339772698647) (lf 1135009369001033786) (lf 31339772698647) (lf 31339772698647)) (node (lf 69825498701915) (lf 14764761180) (lf 69825498701915) (lf 69825498701915)) (node (lf 3383707) (lf 8191345245313766752282) (lf 3383707) (lf 3383707))) (node (node (lf 14698111123) (lf 7896044227642150830124) (lf 14698111123) (lf 14698111123)) (node (lf 1507504) (lf 136347495694420) (lf 1507504) (lf 1507504)) (node (lf 66528037642313) (lf 7010438366023221690382) (lf 66528037642313) (lf 66528037642313)) (node (lf 3277117) (lf 104464611000356) (lf 3277117) (lf 3277117))) (node (node (lf 30239321546787) (lf 8855274923874838855732) (lf 30239321546787) (lf 30239321546787)) (node (lf 5436383245) (lf 1144040757645852772) (lf 5436383245) (lf 5436383245)) (node (lf 139654084813030) (lf 82473304375316) (lf 139654084813030) (lf 139654084813030)) (node (lf 3441009) (lf 999906875724562492) (lf 3441009) (lf 3441009)))) (node (node (node (lf 1253511) (lf 136348368306230) (lf 1253511) (lf 1253511)) (node (lf 7583703057) (lf 1135026961187029046) (lf 7583703057) (lf 7583703057)) (node (lf 66526426865737) (lf 1022438072832983078) (lf 66526426865737) (lf 66526426865737)) (node (lf 136904835801273) (lf 855766396733718550) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 14161191059) (lf 126452763508836) (lf 14161191059) (lf 14161191059)) (node (lf 11511308765289616048152) (lf 16912449620) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 53332690051105) (lf 8191020978444014092300) (lf 53332690051105) (lf 53332690051105)) (node (lf 3326229) (lf 120952453562400) (lf 3326229) (lf 3326229))) (node (node (lf 2214813719) (lf 139649520484396) (lf 2214813719) (lf 2214813719)) (node (lf 13423386756) (lf 1144050653250650196) (lf 13423386756) (lf 13423386756)) (node (lf 893003) (lf 84671925010446) (lf 893003) (lf 893003)) (node (lf 3342675) (lf 11140562982) (lf 3342675) (lf 3342675))) (node (node (lf 7046766629) (lf 1135006070466052148) (lf 7046766629) (lf 7046766629)) (node (lf 131955422724240) (lf 1022431474018287628) (lf 131955422724240) (lf 131955422724240)) (node (lf 1085498367919587536) (lf 7231952420594004721684) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3506553) (lf 118760007204926) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 548883) (lf 837764097616855084) (lf 120960238452816) (lf 548883)) (node (lf 11611234467) (lf 1144013269855141940) (lf 11611234467) (lf 11611234467)) (node (lf 48933972369429) (lf 1022438071625023508) (lf 48933972369429) (lf 48933972369429)) (node (lf 2023635) (lf 114359142055956) (lf 2023635) (lf 2023635))) (node (node (lf 10403029131) (lf 1106016) (lf 10403029131) (lf 10403029131)) (node (lf 837768498751226002) (lf 12483067962) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 104576584825608357357895706) (lf 1859644) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14020088513050138345532) (lf 122055857782806) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 83573018345606) (lf 1144050653720461432) (lf 83573018345606) (lf 83573018345606)) (node (lf 9224227823600260169882) (lf 16912449632) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 57731139018789) (lf 6789194529629104635916) (lf 57731139018789) (lf 57731139018789)) (node (lf 3408175) (lf 14496235552) (lf 3408175) (lf 3408175))) (node (node (lf 6509830169) (lf 1135001672419639340) (lf 6509830169) (lf 6509830169)) (node (lf 5973352521) (lf 1035947767908532314) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 8191183109130111352846) (lf 1859755) (lf 1859755)) (node (lf 3440987) (lf 7674728336952530599984) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1089541) (lf 837768495663366196) (lf 1089541) (lf 1089541)) (node (lf 90673421238059478307651620) (lf 1135009369000722486) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 103367511432038939215151174) (lf 1044959918455324698) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 8117261029244364079126) (lf 8121147479) (lf 8121147479))) (node (node (lf 79174434898054) (lf 9060483156) (lf 79174434898054) (lf 79174434898054)) (node (lf 99517816152213) (lf 963872581550260282) (lf 99517816152213) (lf 99517816152213)) (node (lf 68725987057755) (lf 1022435876628267088) (lf 68725987057755) (lf 68725987057755)) (node (lf 1148555360443678942) (lf 96767358402586) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10268893333) (lf 9371756731943835041836) (lf 10268893333) (lf 10268893333)) (node (lf 516151) (lf 117654455763028) (lf 516151) (lf 516151)) (node (lf 9076870068535266394310) (lf 120955675049996) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227961) (lf 8560118002699601379364) (lf 3227961) (lf 3227961))) (node (node (lf 55528894341157) (lf 981883680853508148) (lf 55528894341157) (lf 55528894341157)) (node (lf 614411) (lf 131948912345184) (lf 614411) (lf 614411)) (node (lf 16175177901) (lf 8191327224318187470862) (lf 16175177901) (lf 16175177901)) (node (lf 3424615) (lf 8117540271112959230008) (lf 3424615) (lf 3424615)))) (node (node (node (lf 1368199) (lf 1144013270459334708) (lf 1368199) (lf 1368199)) (node (lf 4228259879) (lf 131948912214070) (lf 4228259879) (lf 4228259879)) (node (lf 9076798002144061571270) (lf 1022408385884373028) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 66528440295513) (lf 6125057705276382412822) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 11879456909) (lf 1035945571099918422) (lf 11879456909) (lf 11879456909)) (node (lf 93694038668630720082395158) (lf 1135009369001066554) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 8523620447) (lf 16846143582) (lf 8523620447) (lf 8523620447)) (node (lf 3260681) (lf 11006148640) (lf 3260681) (lf 3260681))) (node (node (lf 120409073868947) (lf 8855274919476792344620) (lf 120409073868947) (lf 120409073868947)) (node (lf 13624713411) (lf 131948912345172) (lf 13624713411) (lf 13624713411)) (node (lf 136905372803303) (lf 7969669057857863204878) (lf 136905372803303) (lf 136905372803303)) (node (lf 3547567) (lf 8191291207615796346916) (lf 3547567) (lf 3547567))) (node (node (lf 92370185240710) (lf 117659824472116) (lf 92370185240710) (lf 92370185240710)) (node (lf 12249052440094292082700) (lf 9372026979807314968678) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 13577312605488510992464) (lf 936830091722489876) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3391859) (lf 999913472794427452) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1253509) (lf 139647037456438) (lf 1253509) (lf 1253509)) (node (lf 11879686289) (lf 131948912312374) (lf 11879686289) (lf 11879686289)) (node (lf 103972048137830297584074776) (lf 936845486160740400) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 9187586568371679461560) (lf 7231979443291280621590) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 12013756563) (lf 136347495727111) (lf 12013756563) (lf 12013756563)) (node (lf 16711622825) (lf 14362116182) (lf 16711622825) (lf 16711622825)) (node (lf 53332555800657) (lf 8191029985643268849676) (lf 53332555800657) (lf 53332555800657)) (node (lf 3211553) (lf 972881979022753824) (lf 3211553) (lf 3211553))) (node (node (lf 2214780943) (lf 94564711563308) (lf 2214780943) (lf 2214780943)) (node (lf 12027736550504451858438) (lf 8855419057754612645974) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 909387) (lf 855761998686978062) (lf 909387) (lf 909387)) (node (lf 3473749) (lf 8117450189224807006246) (lf 3473749) (lf 3473749))) (node (node (lf 11342766245) (lf 8855401024664405458996) (lf 11342766245) (lf 11342766245)) (node (lf 1728595) (lf 16845471756) (lf 1728595) (lf 1728595)) (node (lf 1085498367650955440) (lf 8191183112428646236180) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 3391869) (lf 8191291225207982391364) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335429) (lf 94566926286892) (lf 120960775323736) (lf 1335429)) (node (lf 12550758539) (lf 9371981916323250487348) (lf 12550758539) (lf 12550758539)) (node (lf 51133264076821) (lf 1022401787874983958) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056371) (lf 120956211920916) (lf 2056371) (lf 2056371))) (node (node (lf 11476787339) (lf 16107217008) (lf 11476787339) (lf 11476787339)) (node (lf 33538661834789) (lf 138550948364346) (lf 33538661834789) (lf 33538661834789)) (node (lf 122610379350219) (lf 990896378270679102) (lf 122610379350219) (lf 122610379350219)) (node (lf 139105000128732) (lf 84666422132762) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 117657878806662) (lf 1144052852273938439) (lf 117657878806662) (lf 117657878806662)) (node (lf 68723570810925) (lf 16912449636) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 96766418878476) (lf 1892455) (lf 1892455)) (node (lf 3211569) (lf 14898937888) (lf 3211569) (lf 3211569))) (node (node (lf 2617548835) (lf 1144008871808630828) (lf 2617548835) (lf 2617548835)) (node (lf 14027399367) (lf 1035947767908565082) (lf 14027399367) (lf 14027399367)) (node (lf 1941613) (lf 9529950222) (lf 1941613) (lf 1941613)) (node (lf 3318163) (lf 118759067680816) (lf 3318163) (lf 3318163)))) (node (node (node (lf 565253) (lf 98961684070407) (lf 565253) (lf 565253)) (node (lf 97318390292621) (lf 14630469686) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311441748167) (lf 124805710135328) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800631) (lf 747680004065984534) (lf 8523800631) (lf 8523800631))) (node (node (lf 1140973581) (lf 126452763508820) (lf 1140973581) (lf 1140973581)) (node (lf 134702322458773) (lf 981886979791339578) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321749) (lf 15235416144) (lf 6510321749) (lf 6510321749)) (node (lf 9408965512754617893054) (lf 10335256602) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 14563877013) (lf 981879282806997036) (lf 14563877013) (lf 14563877013)) (node (lf 17114325179) (lf 119853210615892) (lf 17114325179) (lf 17114325179)) (node (lf 1908841) (lf 6124985643284297842702) (lf 1908841) (lf 1908841)) (node (lf 3391803) (lf 936838887815741476) (lf 3391803) (lf 3391803))) (node (node (lf 99517413499043) (lf 1135006070465806388) (lf 99517413499043) (lf 99517413499043)) (node (lf 119860392116362) (lf 1135033558256894048) (lf 119860392116362) (lf 119860392116362)) (node (lf 8523751535) (lf 8560289127390813863950) (lf 8523751535) (lf 8523751535)) (node (lf 3359083) (lf 122058139484216) (lf 3359083) (lf 3359083)))) (node (node (node (lf 335889) (lf 1105974) (lf 335889) (lf 335889)) (node (lf 7449600039) (lf 117654187327542) (lf 7449600039) (lf 7449600039)) (node (lf 9076798002144061472918) (lf 1130511269615927332) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1693419988264353848) (lf 7969741119849947774998) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1204243) (lf 9060515936) (lf 1204243) (lf 1204243)) (node (lf 1515577) (lf 9298276008120105762874) (lf 1515577) (lf 1515577)) (node (lf 8523604055) (lf 639588115048153100) (lf 8523604055) (lf 8523604055)) (node (lf 3244301) (lf 999895880608120864) (lf 3244301) (lf 3244301))) (node (node (lf 14832328853) (lf 11543412780) (lf 14832328853) (lf 14832328853)) (node (lf 8338874188302428700867) (lf 1080990361923141716) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1117024664621465800) (lf 82472901722126) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3162439) (lf 122056797306916) (lf 3162439) (lf 3162439))) (node (node (lf 126455045701766) (lf 136351522422836) (lf 126455045701766) (lf 126455045701766)) (node (lf 1712209) (lf 9372081028500401651824) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 7674584206371291693076) (lf 13577312604388730732592) (lf 13577312604388730732592)) (node (lf 3539315) (lf 999920069864292412) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1384593) (lf 102263641899066) (lf 1384593) (lf 1384593)) (node (lf 16174686353) (lf 1117019159478976566) (lf 16174686353) (lf 16174686353)) (node (lf 136354006221000) (lf 15235153968) (lf 136354006221000) (lf 136354006221000)) (node (lf 1024123) (lf 104463671476246) (lf 1024123) (lf 1024123))) (node (node (lf 46732801122323) (lf 139647037456484) (lf 46732801122323) (lf 46732801122323)) (node (lf 33539064422427) (lf 139652339056726) (lf 33539064422427) (lf 33539064422427)) (node (lf 12986944728738600517712) (lf 999876089398689804) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3457315) (lf 891820483057057824) (lf 3457315) (lf 3457315))) (node (node (lf 6375612431) (lf 1135001672419541036) (lf 6375612431) (lf 6375612431)) (node (lf 963880284776317062) (lf 1035945568885276758) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 614443) (lf 990869989521358862) (lf 614443) (lf 614443)) (node (lf 3424599) (lf 114360350015526) (lf 3424599) (lf 3424599))) (node (node (lf 11879653541) (lf 9150566944242804670516) (lf 11879653541) (lf 11879653541)) (node (lf 5704933395) (lf 936826794463068174) (lf 5704933395) (lf 5704933395)) (node (lf 974899) (lf 1044916484390223892) (lf 974899) (lf 974899)) (node (lf 3506557) (lf 118760409858116) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1597575) (lf 1080958476085460997) (lf 127558113624156) (lf 1597575)) (node (lf 33538124898341) (lf 9372080995515052818484) (lf 33538124898341) (lf 33538124898341)) (node (lf 12544200349672429731860) (lf 1044959918186889238) (lf 12544200349672429731860) (lf 12544200349672429731860)) (node (lf 9224480056518695862450) (lf 693636808134836246) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 7453250302387237781643) (lf 16912523388) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 33538930286613) (lf 102261024522298) (lf 33538930286613) (lf 33538930286613)) (node (lf 9224371956933029675210) (lf 15235317828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 14093884496544902529118) (lf 972862187813208090) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 3825410071) (lf 98967589650476) (lf 3825410071) (lf 3825410071)) (node (lf 1423205656064065580) (lf 136355548954736) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 108203214782563847118798918) (lf 9395732492) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3473717) (lf 91270471270436) (lf 3473717) (lf 3473717))) (node (node (lf 11476967587) (lf 9371981911925203976236) (lf 11476967587) (lf 11476967587)) (node (lf 14564270277) (lf 9150621008329054142554) (lf 14564270277) (lf 14564270277)) (node (lf 7584194605) (lf 104463134605326) (lf 7584194605) (lf 7584194605)) (node (lf 3375461) (lf 936849882932019256) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1613957) (lf 98965107015732) (lf 1613957) (lf 1613957)) (node (lf 130304007577741) (lf 16107044918) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610110881943) (lf 124807857881120) (lf 122610110881943) (lf 122610110881943)) (node (lf 113039213253971785714155574) (lf 855766396733489174) (lf 113039213253971785714155574) (lf 113039213253971785714155574))) (node (node (lf 3288473613) (lf 136347495596039) (lf 3288473613) (lf 3288473613)) (node (lf 1098977826827436180) (lf 9298140900131284402234) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16980353243) (lf 14496325720) (lf 16980353243) (lf 16980353243)) (node (lf 3293443) (lf 104463939911706) (lf 3293443) (lf 3293443))) (node (node (lf 6107389979) (lf 1135001672419295276) (lf 6107389979) (lf 6107389979)) (node (lf 12752191664) (lf 1117012562409111636) (lf 12752191664) (lf 12752191664)) (node (lf 66528037642341) (lf 675618011578810382) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522875) (lf 1044925280483246116) (lf 3522875) (lf 3522875))) (node (node (lf 810740302977712260) (lf 7896044232040197341236) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 6241738821) (lf 1144050653250650208) (lf 6241738821) (lf 6241738821)) (node (lf 1040495) (lf 6124994653782087483412) (lf 1040495) (lf 1040495)) (node (lf 3539307) (lf 999903577189630012) (lf 3539307) (lf 3539307)))) (node (node (node (lf 598057) (lf 8926298166) (lf 598057) (lf 598057)) (node (lf 1450033) (lf 119853479051318) (lf 1450033) (lf 1450033)) (node (lf 66526426882133) (lf 124805710315558) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775325369) (lf 96767089967126) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 5570256915) (lf 131950455947360) (lf 5570256915) (lf 5570256915)) (node (lf 66524279136297) (lf 786516) (lf 66524279136297) (lf 66524279136297)) (node (lf 17047478490) (lf 78074720927756) (lf 17047478490) (lf 17047478490)) (node (lf 3195157) (lf 972878680487821344) (lf 3195157) (lf 3195157))) (node (node (lf 14765211796) (lf 11543543852) (lf 14765211796) (lf 14765211796)) (node (lf 6778691653) (lf 1117024657037197396) (lf 6778691653) (lf 6778691653)) (node (lf 9150666052579047833768) (lf 7231817309306648477710) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3440973) (lf 8560118003799113007142) (lf 3440973) (lf 3440973))) (node (node (lf 3825541159) (lf 98962489638964) (lf 3825541159) (lf 3825541159)) (node (lf 7583965201) (lf 1022407284762116108) (lf 7583965201) (lf 7583965201)) (node (lf 132507057856721) (lf 7010510426915794632724) (lf 132507057856721) (lf 132507057856721)) (node (lf 3408249) (lf 7969876249829001691198) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1646761) (lf 1116994971095728186) (lf 1646761) (lf 1646761)) (node (lf 3959857203) (lf 1144046255204073526) (lf 3959857203) (lf 3959857203)) (node (lf 1117012018962432152) (lf 1044959920468590648) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 2072827) (lf 8117504223624242528278) (lf 2072827) (lf 2072827))) (node (node (lf 10182981059645284720644) (lf 1135033558995271782) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 94905178115550791936065562) (lf 131956025983066) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 827491) (lf 738667308729532428) (lf 827491) (lf 827491)) (node (lf 3309861) (lf 936857579513495584) (lf 3309861) (lf 3309861))) (node (node (lf 6375563287) (lf 981879283209945132) (lf 6375563287) (lf 6375563287)) (node (lf 1646665) (lf 1135024762163855446) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 6125057700878335901710) (lf 2056429) (lf 2056429)) (node (lf 3178841) (lf 127554489745446) (lf 3178841) (lf 3178841))) (node (node (lf 15637815465) (lf 1035926877187604532) (lf 15637815465) (lf 15637815465)) (node (lf 102157552558725185994768402) (lf 124804502126612) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13651140118577370775602) (lf 7674728321559367811092) (lf 13651140118577370775602) (lf 13651140118577370775602)) (node (lf 3408255) (lf 127556503011396) (lf 3408255) (lf 3408255)))))) (node (node (node (node (node (lf 548871) (lf 8925921287) (lf 8560262142076933308496) (lf 548871)) (node (lf 483371) (lf 1080962874132430900) (lf 483371) (lf 483371)) (node (lf 14698569875) (lf 1022421578950361108) (lf 14698569875) (lf 14698569875)) (node (lf 2007219) (lf 7969930269934786052116) (lf 2007219) (lf 2007219))) (node (node (lf 2885787659) (lf 14362402902) (lf 2885787659) (lf 2885787659)) (node (lf 12148170899) (lf 117660227125306) (lf 12148170899) (lf 12148170899)) (node (lf 52232909840411) (lf 124809065988156) (lf 52232909840411) (lf 52232909840411)) (node (lf 1711436586065690716) (lf 8191345243114743496726) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 5838921751) (lf 1135043453861691397) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998078618) (lf 15435874400) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1859779) (lf 7010510422517748121612) (lf 1859779) (lf 1859779)) (node (lf 3457325) (lf 13959299104) (lf 3457325) (lf 3457325))) (node (node (lf 6375530511) (lf 94564711661612) (lf 6375530511) (lf 6375530511)) (node (lf 5436416069) (lf 9298276023513268551766) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 96766553096206) (lf 1958091) (lf 1958091)) (node (lf 3342681) (lf 1044931877553012784) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1597587) (lf 1144008872278605868) (lf 1597587) (lf 1597587)) (node (lf 33538393350157) (lf 102261292744758) (lf 33538393350157) (lf 33538393350157)) (node (lf 48934106488855) (lf 1022421579353014298) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 7231817313704694988822) (lf 2023543) (lf 2023543))) (node (node (lf 774698310208405636) (lf 17046757502) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11363464594523139899412) (lf 1144016568389894202) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 1810525) (lf 15235334214) (lf 1810525) (lf 1810525)) (node (lf 140204310388927) (lf 90170288537626) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 3825475609) (lf 8855247897879028072492) (lf 3825475609) (lf 3825475609)) (node (lf 516155) (lf 139654889193596) (lf 516155) (lf 516155)) (node (lf 128108608413863) (lf 8191291194421656813580) (lf 128108608413863) (lf 128108608413863)) (node (lf 3522871) (lf 828752495416639524) (lf 3522871) (lf 3522871))) (node (node (lf 1351717) (lf 837768490630168628) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 9372063002007264231514) (lf 1663051) (lf 1663051)) (node (lf 8389500973) (lf 8117504219226196017166) (lf 8389500973) (lf 8389500973)) (node (lf 3539301) (lf 8117504242315940200504) (lf 3539301) (lf 3539301)))) (node (node (node (lf 581639) (lf 1135006071070359604) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 6443139126) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609976533143) (lf 127558583386144) (lf 122609976533143) (lf 122609976533143)) (node (lf 17114783959) (lf 999881586956828694) (lf 17114783959) (lf 17114783959))) (node (node (lf 9731956877) (lf 139646903238740) (lf 9731956877) (lf 9731956877)) (node (lf 65424767508519) (lf 1144016568389992506) (lf 65424767508519) (lf 65424767508519)) (node (lf 6510338139) (lf 15235514460) (lf 6510338139) (lf 6510338139)) (node (lf 3178761) (lf 8560289133987883630618) (lf 3178761) (lf 3178761))) (node (node (lf 12550627467) (lf 8043618180232095678508) (lf 12550627467) (lf 12550627467)) (node (lf 4765294659) (lf 138546787385428) (lf 4765294659) (lf 4765294659)) (node (lf 66528037642281) (lf 7231799294908138962958) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309885) (lf 7674728330355460833316) (lf 3309885) (lf 3309885))) (node (node (lf 3691307043) (lf 9297996781644673400884) (lf 3691307043) (lf 3691307043)) (node (lf 6241787917) (lf 1144046255204073572) (lf 6241787917) (lf 6241787917)) (node (lf 1974385) (lf 84672327663636) (lf 1974385) (lf 1974385)) (node (lf 3457393) (lf 1044942872669356092) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1384583) (lf 138547391594550) (lf 1384583) (lf 1384583)) (node (lf 11216124826914660876304) (lf 1144034160575987766) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 66526963769417) (lf 15235072038) (lf 66526963769417) (lf 66526963769417)) (node (lf 1121531563521933528) (lf 990874387568099350) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 10403111059) (lf 126452897726564) (lf 10403111059) (lf 10403111059)) (node (lf 12416622761) (lf 17046683732) (lf 12416622761) (lf 12416622761)) (node (lf 53332690018385) (lf 81373255860236) (lf 53332690018385) (lf 53332690018385)) (node (lf 3162391) (lf 122052099407904) (lf 3162391) (lf 3162391))) (node (node (lf 2214813711) (lf 963864884029325356) (lf 2214813711) (lf 2214813711)) (node (lf 1630279) (lf 1144052852273938516) (lf 1630279) (lf 1630279)) (node (lf 892971) (lf 747675606019473422) (lf 892971) (lf 892971)) (node (lf 3375445) (lf 7231979452087373643814) (lf 3375445) (lf 3375445))) (node (node (lf 3825606697) (lf 1144013269855010868) (lf 3825606697) (lf 3825606697)) (node (lf 16107839632) (lf 1022435872064864268) (lf 16107839632) (lf 16107839632)) (node (lf 1085498367919587504) (lf 7674674278363839266836) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 3187075) (lf 120959030493246) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 77978150488493595035746308) (lf 11543814188) (lf 122059750096976) (lf 77978150488493595035746308)) (node (lf 12550774955) (lf 8855473082258443518004) (lf 12550774955) (lf 12550774955)) (node (lf 51132995625029) (lf 1044959918052671508) (lf 51132995625029) (lf 51132995625029)) (node (lf 2023603) (lf 8191327227616722354196) (lf 2023603) (lf 2023603))) (node (node (lf 11476770955) (lf 1089636) (lf 11476770955) (lf 11476770955)) (node (lf 1482805) (lf 126456320278586) (lf 1482805) (lf 1482805)) (node (lf 104576584816600607743361050) (lf 2056252) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1711436585126035516) (lf 127553416003606) (lf 1711436585126035516) (lf 1711436585126035516))) (node (node (lf 963853893275631750) (lf 1144050653250650119) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 33539064504365) (lf 17046683744) (lf 33539064504365) (lf 33539064504365)) (node (lf 13134568226422340206660) (lf 7674638245168773726220) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3440943) (lf 999920069864292384) (lf 3440943) (lf 3440943))) (node (node (lf 6509830161) (lf 1144008871808598060) (lf 6509830161) (lf 6509830161)) (node (lf 7047094345) (lf 1080983764853325914) (lf 7047094345) (lf 7047094345)) (node (lf 2056363) (lf 101164599672846) (lf 2056363) (lf 2056363)) (node (lf 3473755) (lf 107763951239216) (lf 3473755) (lf 3473755)))) (node (node (node (lf 106501) (lf 12080685108) (lf 106501) (lf 106501)) (node (lf 90673421238059478307651596) (lf 1144016568389681206) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 103367511432038939215151126) (lf 15234973722) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 8191048005539336503318) (lf 8121147447) (lf 8121147447))) (node (node (lf 9664848006) (lf 8926298196) (lf 9664848006) (lf 9664848006)) (node (lf 101716973625493) (lf 8855401027962940342330) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241869909) (lf 1022438075651555408) (lf 6241869909) (lf 6241869909)) (node (lf 1148555360443678910) (lf 101165404979226) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12416393367) (lf 837764092583657516) (lf 12416393367) (lf 12416393367)) (node (lf 8523341879) (lf 1080981565829988436) (lf 8523341879) (lf 8523341879)) (node (lf 9076870068535266394278) (lf 122055186694156) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3277113) (lf 101166076067876) (lf 3277113) (lf 3277113))) (node (node (lf 88253503491431971867082756) (lf 98962489393204) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6107521091) (lf 138546787418208) (lf 6107521091) (lf 6107521091)) (node (lf 16980484269) (lf 118756785979406) (lf 16980484269) (lf 16980484269)) (node (lf 3457383) (lf 8191327247407931654200) (lf 3457383) (lf 3457383)))) (node (node (node (lf 1630343) (lf 102263507337270) (lf 1630343) (lf 1630343)) (node (lf 3288653839) (lf 136347495596086) (lf 3288653839) (lf 3288653839)) (node (lf 8191327264458147414166) (lf 1022413883442593828) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66527500640313) (lf 738672806287671318) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14026940557) (lf 119855693693018) (lf 14026940557) (lf 14026940557)) (node (lf 93696104730989123407855654) (lf 1144016568390025274) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 69825364451415) (lf 15571116136) (lf 69825364451415) (lf 69825364451415)) (node (lf 3293449) (lf 936839987327189024) (lf 3293449) (lf 3293449))) (node (node (lf 120409073868939) (lf 9150422824656682041388) (lf 120409073868939) (lf 120409073868939)) (node (lf 14161584323) (lf 136347495727188) (lf 14161584323) (lf 14161584323)) (node (lf 132506789404873) (lf 8117243010447808053262) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359043) (lf 114360215797796) (lf 3359043) (lf 3359043))) (node (node (lf 1035920284480454790) (lf 119858847760436) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12249124504285802479628) (lf 9298276032309361573990) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 13577312605488510992432) (lf 972858889278324756) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3424627) (lf 13959299132) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1384581) (lf 102263507550266) (lf 1384581) (lf 1384581)) (node (lf 16174686381) (lf 138546787385398) (lf 16174686381) (lf 16174686381)) (node (lf 103972048137830297449857048) (lf 1022435874480783408) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1121531562716496056) (lf 7969849206241004863510) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 14161240211) (lf 138547391594596) (lf 14161240211) (lf 14161240211)) (node (lf 16711622809) (lf 131955757547606) (lf 16711622809) (lf 16711622809)) (node (lf 53332555800609) (lf 82472767504396) (lf 53332555800609) (lf 53332555800609)) (node (lf 3244321) (lf 990896377800671264) (lf 3244321) (lf 3244321))) (node (node (lf 4228128791) (lf 1035922479140995116) (lf 4228128791) (lf 4228128791)) (node (lf 118210990497987) (lf 9150566962934502342742) (lf 118210990497987) (lf 118210990497987)) (node (lf 909355) (lf 882783596853854222) (lf 909355) (lf 909355)) (node (lf 3490133) (lf 7969930279830390702118) (lf 3490133) (lf 3490133))) (node (node (lf 11879653543) (lf 981883681256456244) (lf 11879653543) (lf 11879653543)) (node (lf 5839167571) (lf 1022399588314824718) (lf 5839167571) (lf 5839167571)) (node (lf 1085497268139327664) (lf 101165002326036) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 3416479) (lf 8560226106682844512324) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1138823) (lf 94567060504620) (lf 122060286967896) (lf 1138823)) (node (lf 837764100167843978) (lf 9150666023434607001652) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 48933972254741) (lf 124804636344342) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 8560289130689348747284) (lf 1859795) (lf 1859795))) (node (node (lf 13624270987) (lf 16107233392) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834773) (lf 139650460008506) (lf 33538661834773) (lf 33538661834773)) (node (lf 122610379350171) (lf 12751495230) (lf 122610379350171) (lf 122610379350171)) (node (lf 139105000063196) (lf 855768595756744730) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 1253401) (lf 1144052852877934716) (lf 1253401) (lf 1253401)) (node (lf 1423171021246464044) (lf 17046683748) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 65428391796839) (lf 7231952416195958210572) (lf 65428391796839) (lf 65428391796839)) (node (lf 3309873) (lf 15570108448) (lf 3309873) (lf 3309873))) (node (node (lf 2885984291) (lf 8855473077860397006892) (lf 2885984291) (lf 2885984291)) (node (lf 14564270279) (lf 1080983764853358682) (lf 14564270279) (lf 14564270279)) (node (lf 7584194661) (lf 7969849201842958352398) (lf 7584194661) (lf 7584194661)) (node (lf 3375457) (lf 8191345257408394657840) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1155205) (lf 98964972765236) (lf 1155205) (lf 1155205)) (node (lf 95119232770189) (lf 786486) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311441748119) (lf 124806381305888) (lf 119311441748119) (lf 119311441748119)) (node (lf 7986798679) (lf 792716001010778134) (lf 7986798679) (lf 7986798679))) (node (node (lf 2214731791) (lf 126452897726548) (lf 2214731791) (lf 2214731791)) (node (lf 828761849185206420) (lf 981886980059775034) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 68725987057749) (lf 16846028880) (lf 68725987057749) (lf 68725987057749)) (node (lf 3162371) (lf 7231979445490303877146) (lf 3162371) (lf 3162371))) (node (node (lf 14564139161) (lf 94564442882092) (lf 14564139161) (lf 14564139161)) (node (lf 17047216314) (lf 119853479051348) (lf 17047216314) (lf 17047216314)) (node (lf 62129454243941) (lf 7231790287708884205582) (lf 62129454243941) (lf 62129454243941)) (node (lf 3440955) (lf 972867685371576356) (lf 3440955) (lf 3440955))) (node (node (lf 99517413531813) (lf 1144013269854765108) (lf 99517413531813) (lf 99517413531813)) (node (lf 5436432453) (lf 1144040757645852768) (lf 5436432453) (lf 5436432453)) (node (lf 925807) (lf 122055320911886) (lf 925807) (lf 925807)) (node (lf 3391851) (lf 936853181466918972) (lf 3391851) (lf 3391851)))) (node (node (node (lf 598033) (lf 8926167094) (lf 598033) (lf 598033)) (node (lf 11142328850567661961254) (lf 1080981565829988406) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 9076798001593970114710) (lf 1044959919126413348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543862660726840) (lf 91269531746326) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 1543675923) (lf 126452763508832) (lf 1543675923) (lf 1543675923)) (node (lf 31339772813353) (lf 9372080998813587701818) (lf 31339772813353) (lf 31339772813353)) (node (lf 140202699612375) (lf 6124958620587021942796) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260685) (lf 11811553312) (lf 3260685) (lf 3260685))) (node (node (lf 14832328845) (lf 117659287601196) (lf 14832328845) (lf 14832328845)) (node (lf 1613893) (lf 1117019159478976596) (lf 1613893) (lf 1613893)) (node (lf 1117024664621465768) (lf 693632410088325134) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3227975) (lf 6789194543922755797030) (lf 3227975) (lf 3227975))) (node (node (lf 1384489) (lf 138550545711156) (lf 1384489) (lf 1384489)) (node (lf 7583965257) (lf 9372081032898448162936) (lf 7583965257) (lf 7583965257)) (node (lf 132507192074449) (lf 8191093040436098662420) (lf 132507192074449) (lf 132507192074449)) (node (lf 3252619) (lf 14764703804) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1646737) (lf 1035930177802911802) (lf 1646737) (lf 1646737)) (node (lf 1080961228892078224) (lf 1135033558256894006) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 119311374549144) (lf 16845766704) (lf 119311374549144) (lf 119311374549144)) (node (lf 1040507) (lf 8117450180428713984022) (lf 1040507) (lf 1040507))) (node (node (lf 10182836929063844724740) (lf 1117019160351539302) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 94905178124558541550665770) (lf 14630518874) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12986944728738600517664) (lf 9395503116) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3195173) (lf 936856480001851424) (lf 3195173) (lf 3195173))) (node (node (lf 6375858209) (lf 1144008871808499756) (lf 6375858209) (lf 6375858209)) (node (lf 1035937878814244998) (lf 1080981565830070358) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 109412288176133264657432618) (lf 999877188910317582) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473751) (lf 118758396592166) (lf 3473751) (lf 3473751))) (node (node (lf 12416524453) (lf 9298140896832749518900) (lf 12416524453) (lf 12416524453)) (node (lf 6107619411) (lf 1044959917650018318) (lf 6107619411) (lf 6107619411)) (node (lf 811091) (lf 9932603412) (lf 811091) (lf 811091)) (node (lf 3539325) (lf 8191345268403510935620) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1204363) (lf 1080958477495304236) (lf 127558247841886) (lf 1204363)) (node (lf 24741897609229) (lf 12482723894) (lf 24741897609229) (lf 24741897609229)) (node (lf 12544200348022960848916) (lf 15234940950) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16980582645) (lf 6493947550754970746902) (lf 16980582645) (lf 16980582645))) (node (node (lf 1155085) (lf 16912449543) (lf 1155085) (lf 1155085)) (node (lf 31339638464533) (lf 102261292957754) (lf 31339638464533) (lf 31339638464533)) (node (lf 9224371956933029675162) (lf 16845930564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14093884496544902529086) (lf 990876586591125530) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 5972893719) (lf 810742496564248620) (lf 5972893719) (lf 5972893719)) (node (lf 1564735) (lf 138554572243056) (lf 1564735) (lf 1564735)) (node (lf 108203214782563847118798886) (lf 7969849200743446724620) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3359031) (lf 6789194542823244169252) (lf 3359031) (lf 3359031))) (node (node (lf 12013838499) (lf 9372026947921477763116) (lf 12013838499) (lf 12013838499)) (node (lf 15638012101) (lf 9298194960918998990938) (lf 15638012101) (lf 15638012101)) (node (lf 8389501029) (lf 8191237152325639897102) (lf 8389501029) (lf 8389501029)) (node (lf 3391845) (lf 12348522552) (lf 3391845) (lf 3391845)))) (node (node (node (lf 1105927) (lf 1035926879268028468) (lf 1105927) (lf 1105927)) (node (lf 130303739076749) (lf 16643981366) (lf 130303739076749) (lf 130303739076749)) (node (lf 119311441649815) (lf 124808529051680) (lf 119311441649815) (lf 119311441649815)) (node (lf 17114800375) (lf 882787994900365334) (lf 17114800375) (lf 17114800375))) (node (node (lf 5435957261) (lf 136348502523988) (lf 5435957261) (lf 5435957261)) (node (lf 1098979476296204436) (lf 9371927876426256826426) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16913244378) (lf 15235481688) (lf 16913244378) (lf 16913244378)) (node (lf 3416479) (lf 8191291202118238208026) (lf 3416479) (lf 3416479))) (node (node (lf 50031738707987) (lf 1144008871808253996) (lf 50031738707987) (lf 50031738707987)) (node (lf 1556664) (lf 1135026961187029076) (lf 1556664) (lf 1556664)) (node (lf 62129454227497) (lf 6124994650483552600078) (lf 62129454227497) (lf 62129454227497)) (node (lf 3178813) (lf 11006345252) (lf 3178813) (lf 3178813))) (node (node (lf 810742502000967812) (lf 8043618184630142189620) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 5033730061) (lf 1144052852273938528) (lf 5033730061) (lf 5033730061)) (node (lf 16175194343) (lf 6789077440436839301140) (lf 16175194343) (lf 16175194343)) (node (lf 3285391) (lf 1044939574134423612) (lf 3285391) (lf 3285391)))) (node (node (node (lf 79791760605869320014184452) (lf 126452763508790) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3288702993) (lf 1035947767908483126) (lf 3288702993) (lf 3288702993)) (node (lf 66526963769431) (lf 1022421580158320678) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905641238745) (lf 828744798835245078) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10134659219) (lf 139646903238752) (lf 10134659219) (lf 10134659219)) (node (lf 66524279136281) (lf 819284) (lf 66524279136281) (lf 66524279136281)) (node (lf 17047478486) (lf 6493920523659648335884) (lf 17047478486) (lf 17047478486)) (node (lf 3227925) (lf 999900278654697504) (lf 3227925) (lf 3227925))) (node (node (lf 14765211788) (lf 126455380754476) (lf 14765211788) (lf 14765211788)) (node (lf 97926681115941660810297348) (lf 1135039055815114836) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1117024664621220008) (lf 7969687072256372719630) (lf 1117024664621220008) (lf 1117024664621220008)) (node (lf 3457357) (lf 101166210285606) (lf 3457357) (lf 3457357))) (node (node (lf 7046766631) (lf 98962758074420) (lf 7046766631) (lf 7046766631)) (node (lf 12396716473473078722576) (lf 1022413881831981068) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 132507057856689) (lf 7231871355800711905300) (lf 132507057856689) (lf 132507057856689)) (node (lf 3424633) (lf 8117504245614475083838) (lf 3424633) (lf 3424633)))) (node (node (node (lf 7379454317793767374980) (lf 1135009369605242938) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3557187619) (lf 1135043453861691446) (lf 3557187619) (lf 3557187619)) (node (lf 136354006106264) (lf 15235219512) (lf 136354006106264) (lf 136354006106264)) (node (lf 2089211) (lf 8191291199919214952470) (lf 2089211) (lf 2089211))) (node (node (lf 12147925139) (lf 1144040758115811430) (lf 12147925139) (lf 12147925139)) (node (lf 94905178124557991190806554) (lf 136354072559706) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 843875) (lf 7674584201973245181964) (lf 843875) (lf 843875)) (node (lf 3162407) (lf 13288128544) (lf 3162407) (lf 3162407))) (node (node (lf 4228079631) (lf 981879283478380588) (lf 4228079631) (lf 4228079631)) (node (lf 4899528773) (lf 1144031961552814166) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 90169483231246) (lf 1941707) (lf 1941707)) (node (lf 3211609) (lf 828759092486406192) (lf 3211609) (lf 3211609))) (node (node (lf 15637881001) (lf 1080962874132398132) (lf 15637881001) (lf 15637881001)) (node (lf 14698602707) (lf 1022407285298987028) (lf 14698602707) (lf 14698602707)) (node (lf 2023669) (lf 8191237155624174780436) (lf 2023669) (lf 2023669)) (node (lf 3441023) (lf 118760544075846) (lf 3441023) (lf 3441023)))))))
set_option maxRecDepth 524288 in
private def p30417 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1804304866903f644b433f86110b0a1a0c03f90850036013c29782eb04de0ce441e892510f224044208861103606b418883251e6124966688c690a3632a241ec1fb05d609bc0dc481791e2161440b883d03f6154c2f348f18c12161430085510bca21d61d08666907b205c897887511e21a0c6478275107921d640b912f0b1e161434185eb162a323c41e80cf048e0bac43a894b138521d61888924907b0bac41e906f10e60c4441c483d90ea0c4441e4817a25e182430086690aa6154440b48f191de23c48774817991e44a440b830f0622282c4c951298d0644a41a248178c2a163c3008925057600e440b88f12261205e18980391416205c898d0ef0689282e1378344924b20f45058839062601fc8778925014a091a897c6150c121a0c3008c8f05de19ac64081350576304c14e8a0b13860d14189826f124944b630486010cce04dc334494b862a252a895cc3102ca3082894c87510e643ba893c6f70d91449682187208d9b1b3407c87bf0dc1424e02f90930f05448e138807e8df31f5c37c512191e623d403f511f819601fa88ec13700fd43be13a827300fd40ae877902aa23719e4140813d2096122c39ec73d0e9a1e4a861c67f0c8a170c357505d8cf60c943cc4789a0ba1e2282cc63b20b10c1618286ae8eeb1f843ba47b58aee173486187b4a233034403f51178e9a1cf288ac72522271f243d750ab8aee42ac39c50a98cf60c9485451118cf60a04887c32305ed1a7e3fc87330cee1a7c2fa82f6a21b418c3f5510b87ee130c24451098cf604f4263848ca20f089c2e95105829640d2881c6310b721a72880c58b0c2e128a82cc10705a5408606480ac8d2716ac349430b8d064084185902305120a2c86a46958d061a5434b860720b143fe849805ea0431a0c2c88213042a408287ec6ef0e5b1f5c39647318f2a1cc287dc5270ab50c163078304a1f316d434e47b98f7215da87bc5c10d59434e32386ac8fdb1a0c30d82890516434c25246bf8d7e1fb285fc6790b4a42fa362c6c50fd61a22865c6790f16432c3c486c50fd61a1a87ac7fb0f11432e33c848d091615b486550f38b7a41b2351c6770d451a663418698a1e3170435947998c6a1a823c5c6750ff21ff436286bf0fd61e2c87846c18d821e6284ac05f212a0b92878c48d21df159434350ed81ce0452875c5b520d90c26341830888f3116c217447585aa097419d445588ea01ec23c444f88aa183422750e98b7a19dc31a832f0d3d439e33b86310b721a7a872c4ff0a411a3e2d2868e839f141428481cea1c740bc34e50e18d8a1ed42bb47b78aee095c3db87ef0e19437e34690dd8aee1fac3fd87b4a1b740bc83647918d821e4286cc6830615435e3f7878aa1ab0ecc869c3b10055434634e83e787ce1e2a867c5b50cee0ccc35150cd8b5e090a865c5f30d394326283850900551d7e3e4875ea18f173c3f687ef0f85431681287c08e17167485a85cf0e16430e3fd87c0a1830fc42578488a17f1fe436287eb09661a1a85ec5b5217719dc34f4713a13e1fe2361c6c30e2542e638787ad8fc21eb285bc20704ad42d6101826104ad42ce2c48579048542c62c48585060940b68168576a15f1a9484d8256a15b15dc3c790ab8f921ee2854c28105ed429e103828105fd4296098810c8d3b19dc34e50a38f121fec3ad50a18f12427e3fd87eaa13b1f24388509b8e221f24400410f816202bc00f8073021d426606f8102a12f01340e642e385c6017c84ac72f21271efc3664525809a14940e742bf807607b40cd81bc856f0adc30382be81cb01340f781cc81c70394071861ca1230a0c182508f8c1e186c226508d886610ec30e508b807204cc03f50818a4e0e648405089833606ea77ec04f21113bde18982fa9deb3bd41c0837f1ded3bd677e83871de942261a88374a10f1a0c1078592a10301348405085809a07c403f4001801600040f181aea107126c2c9508183a200a41bc507f872a0fa283ec04f073201fa83dcf170b963c1a83cc5050cfe191430e46f78fd21bda83bc1ed009a066c0e85075809a07bc0e947558fce1d52839c675091a1e2436287eb0d1941c633a87330e761b1436087eb0f2212342b2868ca0df0bb4177807ea0db19dc31a83310d4941ae1d1807ea0d31f3c3f08736a0cf01cc23b50658c8611c422650638ff61cca830c677050218d417f90450d3d417e82484f4a0bb1fec3cb43e78d7e1ff21f0c3e100ee0f9a2abc557094940d63419034a0b716bc123503b89fa168c81d50598b020c1282bc2830579415627e84b50b420d74210829f0a25414e04f81a704911a6618383090c0e160434c505185d60aea827c61f0cfa12f434a504d873a199a825c13d05fd41268128796a08f187c820c67d0d291cd62d383150d110bee33b90410d8a1fac17d87350d7e1ff435185610d1141163fe90438fde1cd2820c6770e661fe417c85f50d4140fe13e82f6a07b19f4349503b835a144a17dc2fb0ace1a2281cc683060940de33b87890f161b1435f87eb0ffa1a1c2b0869ca06b083c1845033827a081c24585fb05fd40c633b86a10ffa1afc3c583ab0b5240c42fb8488a06319dc2de82030d3e40be2bb87fd205b1fbc3db502b8cf20fc42588488a0530d2c1c98360a04f19e409e82faa04b1fec3fc50238946186c18550218946155e2028407005515562aa807d0aad) (ReplayFast.packedGroup 6 0x1314580466f8cde17fc33841398cc2197c09c471988061c62399c397073a0d52391c131025e19aa38cc47308a51c46033801b03791b166b78e3f02f23a6234fce9f1c8a05e46ba468d8cea1b12016c0390076323c016468990160c84406452189fe16ec31c87f880c32064405880d09fe16ec31c81c9040e31da016c4d9113a148438c802d227e018441c882d1096167c0e6c2070d11018626c802d227e2274290871900c2169c0e6887311e6080c344c3290d3d073626c889d0a421c64016806109b244fc0e68327066622020e6c03b035a3d12030c5210d120c9c391402d905e223c26c889d0a421c640168711035a13f400a85a700c201bc0e6831f0cea080c403903f0e661fec3ce87030fd6144c11883c90d19201e0d6913b0076377c43b47f98392147a391c0370076428c4064719806e00ec8518861105a0c54406402d8a421c8c016882a8d3f16f412fc6750d3d00b62d3831f0cea00b4325884f10ba201c103827d207e13f40d687330ff61e7438187190a22144c11682a3054e07a41c5825f0f5f048c1714723806e00ec38890a310111c4618f86898a4200dc01d90a30cea203440a903f0b3e1b1221bc605086e19aa290d13d00c201bc00a81cd227600ec01b91410a4244fc38886890e460c54425883f065e072478d82291a0d1c8e01c803b104e202440c832f03923c6c1508ddc8d1301840378015039a00dc01d803d0f5e1fe431a8689107220fc2de8203065e13f40e48f671e36341c28682250a3e42e412b468980c201bc00a81cd0d121c8c4724689835a0cbc34447f98076212c479914311fd1ebe41388190e470cbc0e48f608e2300ec01b914110ba20ac405859f035a080c18a8711045a01840378015039a00ec344824d1e391c4633a87090e9a1fdc39a468980763d12290c06100de005403681cd227600ec01b91410cea01ac0098011063e0cd4055810d228a214c31a85210d120c5441f85bd040607243888e4d1afa33e40c38227215d1c4610185bd044608a48578ceb030e335a344c01100d6018405580390076202440c81c91e3a0a8469a8dbd02da3722290c06f002a018401d80372282073489d8335228a0c7c33a852110722054472820304f6072439a85bd0c6a1fcc3f887eb0f921f843fd87110e461fe412d914705a51486037801500c200ec01b9141039a44ec19a91450c6a0c7c33a859f0a4222d441f85bd03923c643d787c90fe61a223d7c20309fa00dc01e87110f5e095c28f82250a1a342245ac635063e00ec13d81ad1e3207242de8675116a18543fd87f90d4a133446b514d89fa1e7438c8511054614d416a86688c2b167c27e86750f3a1c643f58513054e106434645218b3e18d418f913b0cea00ec40488190b7a072478c868904f613f43f987f10f921f843d787230a42147c16783670a6a143414f8614a297167c8a4c6750d11451e0c386a4a28b01840378015039a00ec42588f310d6209c47f8315228706b40e48f18a277141489d514184de083c122513f8c7e19ca727cf271c9e0b1478c471d8e3a1c1e3e48706a27b00e401d862120ad40fe103903ea27715343208610a273097412b5137835a3cfa84fc54d0b7e179a34fc689213e1a7a89ac4cf0d3944a601c8037002600440b1815b092e0542362c6c50e65449e20b9134a21f19ec103910ea14709bc12548a9806e00ec4545069807200ec6474e01807200ec82b4dfb85461e8e3d187c90e39377e0e48f1c993f1e843f08704991f0bac15b4c778a3e20f417b4c558b1217aa610d09d0e711f3e3f083ed0f9d302683485fc97c7143466748a9841e092240bc35d1e9519ce2e086ae8c2b00e401e8ddf1bf6146c70046118b7e14ba300d0a30795136626c80370076184440b858f1152178c122854d113a168429a84fd0d0219fc33986830c021852478c7c90f4522a626c8037007a23c230ac86f1022231c45a88a9062608142dc83ab0966437a300c59f007200dc01d803d09fa19cc30a860106ba12ec2878be3181231543d087e10fe21a3411482a1057a2022478ccb7193e0f145f646cb8fae1b2c02f487980be449c0d746098f421f843f84585825e01fa26cc61110f230842c285eb11e21a0433f86090c0209d4877906f09b219aa373c7e70dcd308663b8665191e30823e6c7ef0f9a17f2647c6130096013c3048453110e33042138ca89843012c6104c77809621546108c77058a320263bc04d18d121e630888f1225231da420c8790622210263bc6090c02323c33585e318ee41ba366c6cd00bd44d623780f922671dfc36ec7e90db944a647880cf225144c61888948a25f24b4188895288df0e242375129a2522fb23c0c7810fae44b63778190a2531a041b284bf193e0f246644c8f8d02323c0678365097e332464f83c917d9323e2f18553191d421625d8b34991f323c63bc049009a31da647c6810cfe01fc26cc47309b2333433f8c8f19a3334426184c515e9334658784cf15d5323e3408af70d0219fc5818ae989922ba259fcb3f095612bc5a34b3f972212d459f4c7798d22fec1278c7693271f84391494b897e058a492c7e10f9f1f3c2fe483da2261ce2369c7e90da5184640b88f10c2218242c286010bce1794334912d03f6034441e894b00fe4214027852f124a23f241ec83d129700ec01e8cd118b6143464f486186260c44404483d81a2)) (q (ReplayFast.packedGroup 6 0x15942b686870e261a728d4c4b10fa640dc24487fd235146b61758668a357409424491a98ada1a728d3c3670859469629a8666a3470084146476386ba16841f7841b0eda1d9c47887630a1e10b48d0c53506ce14b28cfc79109154676107919b829643628ccc71322910c2e0a5830aa32f1dbc3fa51958296128a8c9c34b06e943c687887f485f3452488682f8a3231fc43b5835d0835463e2d0845b07de12d41ae841b079646363af876c8ef31de43a8518b8b8619141cb83a50a5946261ba8029212d461e1da8592a30b07cc84b5183882e38628c0c7fd0d7e45fe25d911aa2fb1dc43ed517b9e1a3bfc2138e4aa2f319dc195827d0d4a1f343fe517788261a2a8bac2d5057145ce3c88750a0c30d7483051718c3e42bc1d2866aa2df1afc3ee516d81ce45ae097810ca2d307fc2ac51678a72194a8b2c20f21b1458e25684630fa61f7432a5161812602c28afcf171e1a193c770515d8a72408e2d09022a0c312bc8308688a2b71ff486b86888fcf1f9c80f5159a1421a2a3e9d0d70d7e1f4a373c1090dce1aea8abc07908e615643375155894e446a810c0932041454e04980aca2a318fc35647bd89560eac3de514f8956434a8a3c27d05fd45162879141883644fe3b787a4a27b1ff435f91278972446e2d28686a217032c057510188c612a427a50f7887211f2878c6c109e943b61fb84b321a70eac24450c19af605bc6aa50b583ea0702857c61f0cd1429e0fe8558a14709b4134807ea0c3106c3b5878ca097009c086503f81ce0432819c4630ca140ae1d5848c8e2f1b2438b82668807113c22684030219408e1ae850e9fff167c3454853840e0bfa3fdc0c9015d1fbe25887d28fd33ddc28d8ffe8fcf3ed432790168fc30d2c1bc47df824e0b8a3d4c45d0ca11a261d587a880c31a2403047d98cee42ba3ebc3272065025e02480968fab0c8c88d47d38cea40aa385c2610e15155e3408556860b19fc18247d18d06408a3e5c67b20951f2619290608e3319dc429410b82161c6221bc60d086d1f1e33d903e8f7f16b485147bd8cf2442a3ddc5b72169043e025810e8f730c8485347998cee1e623d4c67921811e7e1d083e28a1f13f428740f7806203da28ec4ff0a3906c601981b0835f00cc0d7435f806a0d7a050c02f01410426021810881f700c407d41cb808a072a07ec03101f906ce01981b281f300c407c436b808e0daa1b4c04706d10db6023836c8d4319dc350451f89fe147a3b4c7ef0ed11e6e3f7879e8deb1fec37a46d18ff61b42367c7fb0d9d1dc63fd87a88ec71fec3b8471f8ff61c7a007c7bf001d1d4e3df87528df71efc37d46d78f7e1b5a3acc7bf0ec51d5e3df87588d731f5c35c46e98fae1ba236fc7d70dbd1d363eb87568e4f1d3439347098e9a1c221a4c79b06911de63cd87788edf1e6c3b747618f361d823d9c7c90f7106663e481988f431f243e347958fc21f7a38dc7e10e351dae3f0876a8e971f843d043fd8e960ff23c3c74b0f0d18f63ca863c8ecb1e543d947478f2a1d1a38bc7950e2d1c063ca87008dfb1e5437e47418fd21d02055c7e701551bfe3f386fe8c7b1f6431e45fd8faa17f23a8c7d30bf91d3e3e885fc8deb1f2c2fe45778f7a15da379c7bb0aed0ff63b283fc86931d441a446d18e9e0d220ccc6f503311b3e379819880bf1b4402f46c98d9e017a363c6c900bd1aee363805e801f1aec00746bd8d7a003a35cc6b9001d43361ae85a107a2027c12481a70a250bde33d82f685ff19ec17f42f98cf60be217ec67b05f91a1e33a86868d1719d434546a58cee1a92246c6790919124633c8490891319e4244448b8cf2122a247c679091d144627e85108a2713f428948f3809e23ca399c5070e65429602590a4a17319fc89f46738cfe19ca810c04920411846282861089b319f426c50998cfe43c2349c67d0d25424633f90f6a11319fc869452583de14920f6c1ed212d420601c9098a053083c8664f67809643b278dc68321213a660f690889bbf07cc84041d1809a07420eac04d03a90de6027837886ef013c1bb4375809e0dd21bdc04f06f51ac633f86b08d5f19fc35746b38cfe1aca356c67f0d591ad633f86b483a701340e941bb807606ea250c6810941127e340849e861b1a0c18644a58d02129224ec6810939128e34084a2834b14240d243558a0e0d52058c049016114ce28285328223012c088411580960452089c04b022502be02480ae815b012405640a7806e029a081c03902050436025810c8a631414298452f8a0a14ba296c5050a5906e601d81b8838300ec0e041bd807606f20dfc03b037d0d8e01e836286c300f41b04365807a0d92183c683060d1cd633a87348d2f19f434b46918cfa1a4245ac675116921de33a88768e2300ec3884ddd8d0244020e7c04d039d372601e90288d6f089c1118d0281571adc00740978156025404b85929b7b3aa476981671b0935f66dc81671d9534d62c6821504261874684c401080600aa683cee91f9e13cc7e94ceb8b1a33aa67cc125006a449a675c58b013a432266bc027003e0ed263bc16302ba023405348f386a20dda46bc6030c16199a45ac6790cf62af2447c5a3035a08b243bc6790cee2ea21a9c353009e113a429c5bb0c621a9241fcd9d049e3daa403cb0d09922bca338c67116191fe632184510c0a19aa1a9c643089e11441a983768ce3) (ReplayFast.packedGroup 6 0x36140238da317f62fe42228131087e0e5c0888027256614ac1bc444ba5660432222c0451b0a011c6d18bfb17f21f84222844b0c3a4acc0d1852703a201e40864527808e368c5fc8bfb08964acc6d780451b0a149c9888db91136193c8b58d8e8fc301146c280471b461f842958bf917f6232e95981148fc336bc0228d85008e368c3f08da1262a41dc6ef8d7f1b72143445888cb08ba23b298acddf262a04bc33753158222377c012866f262707c40e853118a4e14ac3335081825a42028ffc1bd057e07e429751d78512475a8c2c533230a14b20a7c14f23fd4bf631f92fca61f03441a0530d8eca1b8a3f6c61b0fd9155e2c88213042a155a8f9d1f30ffd4c2e19a9098a5bb0d7496e530984de179a983c63521754c163248d34a60716fc2a685e4a60316ac91c45ef8fb619522f6c5ef0af217b297fc61f0d254bf619a86aea2df1a1c8b786508a3b1474328836708b2113297dc4d70d694ba697485cca5f304bc08952f78ee21faa97ac7f30f4217323f6c4a507661fb2979c3ff089944d63199134a25b1b2c89651838a7a19427fdcffb2306405a978d117100a42ea977d2c10a214bb69608650881b42ec2b782f6854b1c6c3ca8925054a103432a52eb8ca64ba63ca87c4a5cf0f2c1ea85e4a5cb170484452e38c9e106a970c7b30e9d4b7e478878ea5bb143c1e592db8ec21e92826c365073e413296cc1f903814b5e1cf8364a5ab09ec37a52d3827a122a968c5b50b360f642e652cf840a0bda966c25d0b9d4b2e2da86290a7a4adc85d517590021ffc47887950a22194c0d39174a593183c15c52bda57a2002963c79b0f854a0694087fea58b14f428892c10ca54b0e29e850ea5831e6c3ee524b91e2492a95fc28701fe0aea108c24b048e06d4108802aa57b1e842e752bb8c1a19b295cc31122914316862869c9a6b1a0c69a52b7a18a17323d8c4b70d0d1c9e29081c90f621c9c16940eb81d6429232fc65f256e25a42568974a56f12a425b89828cbf25ac4be84b1131903ae07480eb0cb3197c32c861ca56b0444959c0eb01d2187290bc559242e157a958c28904264362957c0f705c24ab639886e28baf04bc0f882f080b317742eb859280ab017402c80550f0211a2955c5c30d694aa62799016a54f157403c847c87d703441f5501980e611f23f4c7e920314a9606783e8a5470e641bd497b92f6118c22f896692f725cc22d897aa03f172c80f50c78b32431a950c3850d954a7e2d7929d8c461a4294dc1ff074a19942af5287a2261d3a063c0c7250d03b6076861ca533067c0de529781ee00240505295887e0442949c66505e14a4636a80a0a51f036407c408b8116031c056528d8be217e4945d0bb208a0bda944c1f50379431e86386868f1712b4262878aa50f022c0535285896e12c45c6528387fe1142940c7950ca540de2679036a4ff195493ec6f50fb549ee2d39148a4f345bc34752779a12114293ac60f0c3611423f0c3930fc149ce3ca87fea4db06540d75265847206ea824c6a3209213e28aad26d24ca28f425e90f30ffa1afc8aa8b1ea4cb49945905271841e493c937c60721b149b693284dca4d705e46b652698c460a0c81e92678b024362932d1db097e125c930c33524c1498e1f79210a4c30c1c184860f0b121aba92fc5a1245549761d583d088d743fc235525b8c521a82235c78308d52e0692d8b2f08c62e0292dc45f08b62d7292cc0e70221495e13d82d0a4ab1a8c2b08686a04f081c813525388b24692928c6290e25490e3c98791222e200c921524f8b5e40f23ecc5bd0fb1493610090d8a497069c2885249835a1442923c27b124949162ba82fea4870cac35186a10ade17d417f5241866648f291fc3110f8d48f62de86a2a3b70cd48ec91db207948ee3158924a473188c81e5237864e081c3e552358ace1a2a919c13d05f948c60d682a2a45f167c2d38990a45b0fc4245522b86ba144a69ac2831a6a3c6a1f3c3e7091948a60e49058a44f1694389c6870e261a82912c2eb066e0cfa911c03b00720ada910cd3521b1487e2b88488a40f169c903521d866a1ace35886b30c1e42c290dc63f0d6148662d38686a42f190429952158c82483a909c63f241d4846083845d085d478e14091e2a41f1884175866aa41b04b4086520b8c6a1e343c88925100615a483652098c7207242909115a22a0b3a12dc25b02f20b4a903c3150d15481627f86391249480e14183068f171e2c3505201820e117c21751ff842a0c228fec5350a5d47ee1918281027a0bfc2ba9108a3f3080c8704e6f820e39ba8fbc205062644428fac2db23e71e5432a51f182ca05a473751ef8ac61a1a8f6c7430dbe03da8f5c6f50fd547a603e807908fd3dae0e48f6aa3cf1de42174479820e18ec1f78478a3cb1cf424651e384f62712828c62120a147861fb83f1165d477e0988112a3bb07c40e951db8af2160418251d98bfe181c85886aea3af084c81c51d58d821f928e9c07307d5474614182ba9d073a0c0b68daca39f1b7436351cd80e611fa8e5d12721421a228e4c5650d0d471e2d78690a38b0fbc20d51c3841e40e28e0c2830c390a4e3b58795124a10741498654a37f1e4440186a0a06f18a481b51bd8ffa46ee35f8686a373167c34351b7812a02c28dac20f1e3546ce0da8242a3630ccc35051a987e246a28d7c6450b861ab281bd0370912))) (q (q (ReplayFast.packedGroup 6 0x40be33b902ea37b16648de470183be1c02155c1330555000e0238002a55f048c95752118c764842905c67724151f5e33d87d6a5e318d497852a7874a4a9a393c6390e4d4a362b4928ca4c718ec931515780f6455a385c5b70e154eb614093aca1cf170c87353078b6a4c1a9c8c1fd27214e2e091938aa70f0e6c9c3536b83f64daa99dc12326754c9e0ec9326a2ab13048aa5345899a43ca3e9c4b10fa5459e31591668da3140436841998a060662367c5030d9d0d262808348a68707dc9a15337825a4d12961c1f9266d4a4e0ff9292a4db076493652ab8b2e4b0a628c57b18a149960fa9264a45f1664917410b8c86042a3dcc67b0f71001602080048afb191495544d98afa13620f6c19b03d93a6601d8e98a5e30c9497890a8a75b081419282f6a1cf19148c2502f89fe40bc8734d8d82da05c46c651bda37a4c1a9bec28726f944ce0929132a757445c3fb868ea75318fc8484305866a0c129d3c5a116814e9639e82fca74715842b3928aa7430e9423f511d83f644729cfc3610046029a9cec1f503714e6e1d185e3273307f42af53978f9a1c841675395874211ea9c9c07d00ee08e49328021014d047e021811f0d954e462ef823b04ed4e3e0659152a71b04ac365538b853e03f29c4c5c707c94e1e01e80cf00fe00741b053858c86115a9c1c0cf014d41ae0fe906aa703026c04c85929a8705d46a1537f81a207f42f18276a6fb0a14015537b819e058a9bcc0cb07c505360a6802aa6ef16941d584b30795449614082d3224a0bda9bac6470ce5470634191c0a6e7051c0a190c8a6e3032404b51c5897647129b7c463096e19542f9841a889b1814306866a886f113c321843708994db61ca8376a6d707dc120501980ee40629b4c4ff0b6643829b3d0410c3e188c4ea5365a38616bc3038690a6c7128425183ff09bd4d862a6866ea6bf1fcc4788512a6bb141c1b0535b87fe135c24e5359840e1f229abc5bf0a594d5687f878308d903b607780ec846f08dc2c95353872e01fa9a8c65d0cc6038a9a7c5c707c11776013934e84970e8c2ee855e848309042c0824aa69f10fc1ba5293826e4a4a9a6c1370cca0e9423d534b87320dd21b4c38106d14d260ff807ea68f1bb40c8534581be0442950c04725410ac6008801700fd0aa615882a90c394a5e3699296a55b4ab407e434d869a0d829a1c2a903790ace0ff855a8557040c15582b30c39023e04780910b254d0621e933e873f0e7c1b046cd80621b3299fc13124b10d3e1a78362967f4cfc59f90858972421299fc4b3167d4cf60678091014d4cee06c829f01ed4ce6039807b07c54cde1cf855e8e6304c421e81108d931b2439882e08e0301141c2851b0d921c040e5513381f244cc234506781ce42923abc07720cd06c60ec81950361000e3ab90ff00060da2835c0d120d54cd601a838921fd31e6288879b8f361eaa628c58d26692ffe5ff8c5118f20a84601533584923014123533397fa049462053318b5e4cbe301903ca65b14ec5a5532b853a048c07b53298a0a28265028a090a76281a993c2a124d9302e094812118154c9637080f8a64700ec01b8248a64343fc327872f05c94c7e05d9289810a0282602c5092511285e09a847e9423285c5084bffa63e301414d8bfea63f0a7414f8c5290f3065443c4cbb99761b1a98ec0bb01862f9298dc6cb0d8e1b5494bc6dd252d32ee36e80fc99630abc2eb483b872e20ea622ccb1188231142738c3e996332ec65684e9196132ee27984eb19754c6609b839708fd4c5e06c8cf8a597165c9655315969e14dc5ab4a178a6e285a2ebc5090bad4a568c98bab0a7a2eca8c9c5390a762eb261dc50d187545160608716a1f7182c30b85050a0e0ddc2295093999e32fc3278c7e8fc3424c62187e11881424e84984f309e232e2849ccaf09de32b26efc575091d23b628488d383f206f245ec5a106ba4512458cc9d082e32fa44dcc3b082e310243ac7650d9120ee282850708720de241accbf196a13cc62447e189da30fa3a9c0cf07c51b963058603074621d22ebc1f7037914a628682a28a4f1a6c6688af6888b14141c9c07b00f215621afc3a30bc60faa15fc149028a00aa15ac5b50c5242ea002c043000a355207dd09308d101460d1828c800f04c494a4005808e368c1af800507263682002c2b51a76011c6d18527087e36bc2238db7084611140228d85082e001441a8529000e0afc6bf850d053e36e46c786610bad001620b8db7084600140288053051e03ec372878708d214a62748d7a856b0d7c0238da30a4e10fc6d78445008a361484082b5056618846bf8d8f072636842948db903e643ea294c64f0a1a23b21c9c34b06c10d7e0238da30a4e10fc6d784471b6e01146c2837107320e541c990771b7236ac6d08d7f09ce14344694007800e0144029846906be1d4c3c145278a4e01ec08945278a4e36bc0238da3008a36146ef8db90a520444096812f1a76363c337864f117a105c8c98da08a5311140238da3004e009406f83791a7614a43f083611b42105c45e88b10c9e14346c782b11afd1f860228d850bae363c32788bd082e14ae1b08da08a53011c6d180451b0a14a42ff86211b9247fc6d08d7f082e14344584527808e368c0228d851bbe36e42228131072e044423d80df0c4237243318d3b1b42363c15f8d7f053e143441d4445808a) (ReplayFast.packedGroup 6 0x3f4c7ed864f1f3d53162d094b2a53f12f494f54c38b0e52f2a60c4d725c952fe4c6898f0b4a49426f2c03d00723792a5dd0410c0a181ca5d54bd87fe135c25254bb829612f486c94b98b22128aa5bc03b00720af2a5ac64b08aa3ee422e8aeaa5f7191c97d54b385aa0d743a5876b2456408c0d3864f056e03cc21054b1a2b61a82a57c7f5223552b65c889ef2892296aa55c2a50fe1488632492208f6f13fc2dd81c90f6d52a688d8baea1a3434434454a7827a134c921848aa5cf16841ae83ab0b8216ac84884c10d121e3c478875f25ce408aa52d2d706ca0e6c2f252e78a6a4b9aa51c7910d115286492949fa1ae487aa4ec5bd2175526e81282b4a9333c3474281651d85525e26a8aea881b1cdc3ff840ca51b15cc9465495961e134c57b53aba7561f1aa49cd9502ea3ba2a48cfd31f92105c6fb548f8ce22efa8d4c4d3235152361cc844ea917181422b548988a2113c2008376a90f09f44d754858296480aa41c64709ae1ac2a40cdaf02da3a12a3fc4c1235d184629a8610a8fb135c844547b88ba39baa3cc73d24593bbe6cc8e7102da3bbaa3bc39b06c951d61ae8ac0a8e704f46f551919582464456291b9158151c686b8deaa30b4fc48c24997932214e44cb52d58c5e4b52a37c5c30a5951b693e87a8a8d709742ea5469896a118ca18853d28ce23c42f987e30ca1508e1f89422a8cf0d748a09430a8cb09740d390288f131e24344506187e24182a31c133020551863af83caa5c7408c1ae92e2a47713fc91d545f850e51762c5861ca8b70e449aa4287850a0a1aa2cd37d0c39515e258922ca7db12c49f652bb8c0a4aeaa2ac38f0d95514e4ca853713395146320852ca8770d74a1d466d8c0e183c336544f8ca2102c955544d809a013c299544b8a761ea2a24c2a50fe21a3a152c62f04f60a92a23c14b27a151160e487baa88705ac0b384890aea0962a20c5b30a7618ac28f543f81b203daa1ec031006a107aa10c4ff284144fe89f8512a2e7166c8b99022a877107c92e80f3013e056a2e4c35d09fa0eac257859b11e21d7c3d990230b920f2aa1cc3b307624df401581b5057150de079841ca5b74b6c92e543588361dbc3a8543387fe187292ec4af24b950c61ae92aa8f5318b43d4542f80f601e42af542d8b2e0fc41d5835d258e4aac09d87a50ec21dbc1e8841f013e03cc0b0542ba74a37aaa14c737091e509e2b88924a84b0fc409e94239cc237aa9f1c52f27c614caa10c6371249507e39c941da13a1e8412b85cf2837070c8fe46fd89fe18ac9f246bd8dfa1af22f8c3f10b6e081c33d859b1bd642b42f885f91cc150662e186450a5d505e10087b2a7fb03840814e618cf61e343c98925222e15cc17f4deb895e4ff26f2ce611bca37aaa0ac67b027a42b625783ab215935e67898d79030e39229f3d3e702a1504e01d803704810eee1dd85d2a823009c0a8540f81da0542a06c35d27f5502e2578e76a48f18bc92354098c921842a03c0cd014d42b685693fc9c6f3b54748817d1c6d38fe0a982af048135be6b781871c7d3e8672181871ae535ae6b58e3b030e3b9a730cdeb082a10647d04d939aea39140c38f0e9a87364c6a18e689b2705c40b68d929b1b36347304de59bca104c6f44e619dbe38e40c38d689b1b363473081751a8150166dd8dd1030e34ca674ccf519aa061c67453e983924fa22abc5570fda4362a01c4ff0c7207249cb54018f42174a73bc35d1cee4ff61f893fca7ff23c43af90cca58b165c96253fd8756123a9fdc5970a7a45cc95552c7895e4fea8b9d2c70b9d3db637a879c9cef4b7c28942c987e213f41ae84af05910b2e8b5810d02020aea164c3ab1cee3db424782cb059245ca9fdc5970a7a0fc41ae83ab0a1e4b7c24753f98b6e173a772c6410a5d399e0b180cd18ed36466c88ee502da399a9fbc62d08ba19529fac16327e704d408153f1809e0dcc01553ef80fa11ea7d6c53717a53e8e29d8bc49bd73eb46f584171f454fb61f8848ea7d7423c8528456a7d318ac2d9853b0a3e45f432953e7804610229f2c67907e21f32186c5570fda0c32925c53d0b2e4af415a825d1002492c12153e38732157a9f0c26f279716b42f54f45840e0a040e48725859e095c84e87249a433d141148d20a59317fc96451b3841a46ca23ad2bd08ea4f2a9efc8f10f42144411185ce812b4584058809521b14f760b38d94a7b74be4089812d05754f663148635149d43562cf8510850f186c14390d509494f5e9ea82bf093e128420383b300554f5620283b109394f4e28288b721914f461419164a79f4f3c30d849ca79f128424e8605080a0ae40da82bea22345248869110a79b16b41078242a79714f49e4d28105694f1e2d586730bfe40f29e2c1ff0abd4af62da8597056a14f495e53c38c7e1aba9e0c5390a414efe29e93b0a0e70eac2599072a77b16dc2de8b60a7771a5c82085790bfe1aba975d2eb0b9d4ece18793b2a583168c29e93b1258249229dcc53d277131e62cb853718f24ed29dcc32f276249cc15a47f78e121fda8ccd19921754ede2cc8629056a14f440087ff0ffa23c43ca86bf0a22194c14d9148a22b18e40e49115276948fe95c910d247d4ed629b8520a59f09f418792cea76709f410282f70e721cdc383871b035a223c23a82a2a65b14f499653b185b618bc32953af873a0d92910c6832441)) (q (ReplayFast.packedGroup 6 0x42ec400911327822e34324918485230b0c17a8a8b052229c48618a6b0c561dc452d83f10d62295422e8e7714da4eec253946714d11ac632386b10d5e13042bc8327284e48e4a43477185860bd414894db14e11bf616d93e885872a2c140862f052239dc3258771282a11545d98bb1175a2dcc861845d0aaa2eac8c986fd1fc61eac3ee82c328812ece3b883f115160a0431782911cee19ec27e86f50f3a53848619431176553861f882810cf618bc27e86f50f3a5382a0ac7710c5e0a4454594151762191ca8686b0a82b1dc41f88a8b050219ec31784fd0dea1e7424082911cee538486186470d5e16c4a0a54e1a8622eea161c2c30cad1dc61488e7705ea5384a718b931716430c5c694310f3a1dc49e054e395160c8ca71546d87de51b2a71c29105ea12f49dd8bb115160a04317867b29c632445bd83ef1eda50c2a71c2f5097a0a44a718b0ea9c32eec5c794db897a4eea148ca3715160a4457b948f8c525442a11c32529394a36a7082b48523508c5348e77284629b454582f529d614f42cb862929da0a4413c89af0c4645d2206c2db064a0a04314867b081a4a3415254239cee2a2c192942316120ad41488b04a8472a2c19282811cee508c9694bb3975a45745d953b38c460c941408629097a4a7c34893b30afe0814a1052d393fe4b4c4fd542395160c941408e7705ea508c94f93b2a8470bd43118a8b064a0a04314867b040a12f4348857f28420fb41ff8c910bfa1f3488b87fd05fe53f482e5421864a0a0424e84a3098204eca8986a0a767262c4c392d3a9da0ad273bc2f5278e4b4c5458e7705e94b4e17a94df0b5648e454592d3276626bc49b8a5b07e253a453453b395164b4c31482f52a224eca969c2f5246b12f4a734c978c9611544f489fd13f6325c22e853925ae3f8a90fc205061e4bc27e0c26f21653eee1f883ef16d13246325845509fa324422e8b72992f192c22a89e913f611741ae8fdc992b13549314b758bfe1a4a17ac2f5064e2a2a41ec7f10fd6249487a921e8ef30cc45124751a0861afc91a82f688eb1ee441e852085eb0bd4545442d8cea542217ac2f5161a10b423a87510ef22c3c25d8b090fdf16d48de4779a9be54644ad4751885a29c43a88a6d23020ad23a8c4752a32325a216c475161a1d44325948308aa430c7f29519085a11742e0897904de4f8419e8f8b2216477441f47518c96520c3f7442d89761d442be85c30c8a130426b87790b321a1c3f987f111e210b4a188b728ef3192c22a867b0ef22dda3a8c4bb0c5e19ec64a87511f762dd488d83ef23d53eee7dd85990a761a1c3f991130a413eee5bb911b07de50843f84c9587fe4bec26b8587094a04ec88d87eb20c61ee223ac5f505023254a418a711f7629b423a8a689f770a045378fc10626325ea6f8936992b0a0432587ef88aa536c52a42f585ea2a2a3a8c64b08aa13fc648845d16e90bd6a8b862f2846325c3a88b9127ca1ff417a8bbf291e417217ac7510fde2e44a8b9423116a4dd417a47ef8c962de422a94da8ea3325ca8b862f284622d43a883f125a51d463a88fbb2a2d1d46a118c972a2e18bc45a8af707e212c43a889250f221fc43f784c121323252a8bd51b14b5508ea8b94232a3729bc25884bf1fcd377e6ef82fea8472ad41408a5aa5a7249491dc7f122fd3eee3178b9317222cfc2d286870fd64094a4e42f58c5e2cfc64a8bb92a360fc431789250f1a12fc1d594230b361a247dd82f509824b842be85b3176932561f8923b0b321a1c3f88c95124948ee1f8917f0fe21fac91d90f525a62ecaa8dc4ff176a15f4a86c4c12a1952ae64194aaa89f14f4a274c95897e3252a8cc2050626535488682f6a5db14f497692aaaa2f0a0454552d387e215f426092d2aa2b0fbc22e8c911249544e82282feaa23134ca86550f83925102a86c323050219ec1f8813d1cc21244a85c5750ae230243e555098e6a4b543f54779850211741f7862f0646484464887789cc30c8c140813d1cc1541e31490f8aa0b27048ed8a02aa07168c37954a18cf21a743ff94a10ff91f1e19387c6aa0314142aa8ccea9ff327c44754fd8276130425047a3835a49243d182a6a9f70ccc85d54f986564b3a945c3290b7a081c94542918a7a165c3148290a9ef098495e429190021ffca7688f10f2a14441488652a9eb16f426990d0a9e7539c5d654f185221442a74c30f29d1512e5b9944b175553be492878d091153b629e84fd0c5219dc40087ff11e21e54a278924a9d70cac15a50b38b4248ac81181a70a6a42cc2f353b3971616ac91c89ef06564ecca6f897ca9d309f410286290cee13f42fe911706520bdaa36c62d28d94fee1ae826127f5539e2d58696a9cb418c3ce4e778b5648e434b8a031762129c25e8b93027a168473b81ad29be263aa0acaf7282a17c609e83270be150565d98bad040e13fc2d09414a8db13f429e946ca84f04f433d92371cc21cdca138490a9c74bec2c3935aa9c31ff482192cea9bf09bc1a054dd8b12091aa6dc45d1fc953660a483b3094947e62d68246a3930eac8fc51a1a1ae1afc8e493ec885b18b422e83ef0eea1e5421691a10f51535e19393aaa9ab0c4c93d53ab86224eaaa69d0a128ad53462cb87b2a99f418c91954cd82ba058c0468150a47f0c9c91f54cb8116056a917d22f0d0d409e1939026a9934d6c2c3947ca98f) (ReplayFast.packedGroup 6 0x1e6e9e0879b22b90b0e1a78291066a0b0c587440f863e103a161c62f05862c324fec01913f930661408679027a3984a148dde81d303a408a4b8d8b5a179a5bbc3a30ea529ae53582f696e70c4c8fb8a6ba21a1a2a1a7c34f15160a04148862f063e50921a7c34f15ed261e742826f17191ea616d927e86cf0d74976434f869e0d9c5868431897a10b62d7869686cf0d3c1b3842d08621ea44c38b73097a410434b85ff0c0a188c2bc857f0d5a128c260813b12b60a04148831f040a0bfc39b87750f2a27449318a6a96e71ea44c3898d04c216dca068bae930f192c22a867b0c5e2ee45bb84bd07de117408390410d2e3064302857f09451ea658686fd897a5322218c367085a252456182610b6e5034560442d869e18bc32592350b822b14a3e867b050211545bc83ef08ba041c65e8f0d18321f34761877302d6498a1b3c34f06ce2a2c33d8281086210b437e8b7b28da2ec237ec291063e0ad4a7687ff0eea32545b9442d88620a0433d862f17722eec2168b77097a0fb464a94f30ee613f43e64431961e0ffc216828105220c7c15a94ed175e261c9d9928d25a510b65dc8bbb13164ecc4ff830f08190d9e1a7923516190d3e1a7862f085a1bf46418281192233143178c9705220c7c5b9917f07de117408387f113261dd43ca905908621ea4a2581c306ce14d43228530992f12ec64b4cc58cea2ddc1f784bb14da2eb2648cc91160a16dc103859909ae0ffc14086750c5e13f464b84a726b6127c1d3813b0aee445c3dc4c978b3219d43438a6d0fe61fc44788795289d324625d917f0fe61fac478875f20c61ee409d94bd0afe0e9c2c890cd1759320e1a78ac322fe1fcc478943115813066140813b1ece1ee460c8c08975714f49ef46fd866e0a42359c71b054510b6148831f08590d3e148864b069e09bc35984550dfa11740838e85171b4be41a246fd8b5a45fc3f988f121662dca359d4c1066d0d3e25d86b30cea1a143178291063e192c1a785c128fa11548bf87eb20c61bf414091f712f20fbc22e8cbd0de91bf655583ef08ba46421a7cac7069e263a359c2910d360cda216ca8b12b60d3e140951885934fc429942a5897a0c2a148ca3705220b248da82a523b61acc50082db2386183c3398bb9069e15f437e434f85220b2481a8147236a0a948ed86b314020b6c8e1860f0ce62ee41a7828b23ae10b437ed3e917691ace15282910dfa1aca5b4c5990d0d1bf614882c9236a0a948e1860f0ce60d3c8ed91d7051640d409d8147085a1bf4260911b0fe21fac3ca90f5245a2e324fec06502051bf6258928513de1bf45c7442d8b86439c26d864b230a10e4037806d106e0bc416d84bf1bc90d3e148910505930a4415291db16d22cfc25f834f05922e445dc942d175d0b2614882c90612162415283070c1e1ad4260827923b62da459f862f0cea16943438bab07e220f2164c291054a476c586813b069e0b24152867517560fc425891a10f5610b42cc86870fe21fac87a945727da13042b8857d248e543c4fe442d93fe262c2168315065a320a5d5c67516d20b244f7897d05b61cd418a832d29552e364f78b8f277e2e2a5b4c2c905220a948ed814b0612162497d8b0d065a256ca5a831513a129ae9df8b72869f0a44152930b26ea498417ac14b09b50b261489485240604ec5358b690286475c5d581550202043409d8a6b171a0b243b882f485930a4414194b71e3608542c6858923ae0a943239185238234d40ea834f059223525c6cb8d171d2ece0fd908a9757474482b82e703750bd614882a523b60cb417a4b6985225214152930b26ea136a164c679059129ae1488f1b0b120a948ed85ff0ce61ad42608b690b6e166c59f8b8d07e251c4535848b0f8609843c885cf0fea14f4a544b8d8b6e25f49fd8b8a94d7263432f8a6a96d32ee45c784b114d7534c91742a5854a2c3a34cc07304ed0a96152832f0c5e103a152ca6b05220a945b48699097a27bc5c793b917151a669b2869902962e2c4f78b8f258225f25b4c2a5246a2bda535c2910c5e52141988af7081f134ca5842a5854a103c5df84b107e219e4240829114d6280c25f917f0fe233149234a6d89fa47ac8dc4a6b89620fc424091b52406263c09d92190fd643d4a4a848a8ee345fc8508dea8ec7482c245440f854a18bc8d48b0c85eb192c22a8f6728f62de2161d181119d0a9614882f517222e4c5c582a50586103c1418b8f13de0cc49db42f58522052c183861b0c5e1dc458742a58c96115414882a510ee2e4c5c58b691f7613f422e82f513de0b6c96a87db27ed0bd65b492031ece0cbc73742a5852252140a5903506120c1c2c4859104f2183c30d84a505ea130425382a5177e2ec4501898f14da2dea152c64b08aa18bc33b8763054a29aa536c4fd07de10b2535c32f192d1d8e33b864b08aa18bc3b182a585b60cbc4678c91297e1ffc1529515062a2de23b1c9e913f611743b148cf865e5272207c2910c3618bc33b840f0ee3052c17a8309094e16442de84a509821a743fe86bf22362c32207c291050609e43178b91171627bc27e82db0ee2167c5c6853922ce1f8c3ee88f10d7e1f34287840f0d0d1dc65c584fd05220a0c4f78b910c1e475c2df91ff167e52b418a897d0d6309bc9e642f5829652e418442c3a3ae18bc81c83070b1208540a581431726233c5c583310b7a)))) (q (q (q (ReplayFast.packedGroup 6 0x12d4859c3d92019423e06e8b20975716cc29d90b292ff443464842f98b320be2460c20527490ff614088c10c8e2eac847829108c6466434284b70ce60c7c9729519097e4054663843907fa25fc8c98afa92ff170432391870b5a25fa1fec4b70c5e46e488787f115f61e541fe946ea3332eac58088c1211e4b94323829108c617045d585ab0d265294301919315f6461c21c8ff506ba2be28c3c67f21ce14cc01480210342461a8c9caf90c5e14e481987e311e2408a8bec4b50521096e12d87b8a21f46e497b93c0a11f2eac8478afca19b18bc29d950f22fa40ca847c291175618bc57c846306cd112e33f86470c3a115c8478131089530662588c1897572eac25488e2a1674ba4819505d8c5e0b6c18892790ca9416631783f120b12eae1f8862f1831230646080dd160523064608baaa0b312a460cc32318313246140910e975703745d584b1164d2eae1f8862f050219ec594911b0fe21fac49290f50ae204f49f64b2981ba2c9a460c0dd0522118c4608bab16523f4c5cd835d275e3f225d5c8c10b560a4423180dd0c5e2ca491c8b9b13f20b6c1878655130a1f8c13788f121652ca625483f10b56118c06e862f050219ec91c899105b619543ee93e509fa2c5a4c8cc9514192306148846301ba18bc4608ba306ce2e6a460c29101ba18bc140867b09520fc42318c95162d207627e927d23051d2610382f68e7f2cd422f8b28863b410c86b8990832f117c59840dd8c5e508c0cb80dd0b460c721fec5352065065e5d5819716290eb613083a987b2166c2e940dd81ba2eac0cb8962863b0c943fe90430ffe18bc06e8bab081a065c8ff882115c9071e2da85cc81bb18bc0cb840d17562074a1188010ffe1e54140832513262cb482e90590902086433d928b19220c7439f8749162a13f449280dd08c6195425a94c481bb0374192828111821da41d483ad07fa071c055505d8c5e065c2068bab28461ffc3ca8993064a0a0416d93b1059e195429a81c308c6117c0e48b5916a22cc4a0493bf16bd41665d5819713ad208625a8820838f071c82c481da0ba2eac0cb8b01103a103282ec197167d13ee0b284fa90431e544104bab881a0c943178baa9f83131425687129757169425c84cd0e252cb6022804305a5264692284908ed313f42d08768881b238c56e43b7840e1da41d39420832f065c1db8325081a0ad43fe90d712db0eac2559108876f0edc20648cfa51a277a40ec4c520ba1ff486b904323f510360cb840d098a41743fe904321ae12ac8fd47698cf616f410387b2881b0c9420688e3103a1da48d0896b2382537a40ed1a1260227723e7c62320811da614082db035a4b3c18786b30e6d10365a0948f032f065c3e7840d064a0f649658af8881b20744b6840d032e2b6a206c7cf032e18bc23184b5081a2bf42d59239119d10361ae85a10c5e0b6c20686550fc61f74478876924560a8421048cf9f821e7481288ce92db1f3c0cb896d094e12d4a738b3a92db20742de85a30f9e065c192862f2176487c3ff896d0b5648e44e7496d8f2a2cec4f9882188c652cc32a481d8f9e065c3178b97166e16ac231923913e20b6c32a87db204a464a3e7c19711c62cd20cbd235097a0c940cb85b5056a0edc40087ff0eea1f3c09d881d104215fc2ca85af094612844b683ed07fe130490c8bab0c5e48045964821856a1ffc3ca84bd253a48bc9df8ade903b0c9415a88030d820edc23184cd24151f3e19282b50ffa410c3dc4197a46a2b8491a91a1097a065c09d87cf0afe128c30290408f9f118c25e862f253a1a44302849f098241743ff87950caa0b6c4e9419788c612f4192862f050219ec866857f0b5e1f3c2b78205217620844c8881d0ffe47d40cb47cf864a0a0433d82ff0f92508439b85690f9d433623184bd064a18bc94e9199040215bc2ba8205217620043ff88f10ebe1e5432a82db140e249c25a90cca3330c94140919905fd0ede19282b50ffa410c40085b50cf60a445a093a7076e2eac9d643b7856a200447885b516824e9c4b584fd25964aac2d783b7282e492a917c70b13bd482e25a920aa43308149d692f1222e16d440291931685482e1ec84f492db1c2c4b6515ba2b61a928ffc963259e275a8fbc10716e147ae2d79238a3831a6c1798336a3430a445a14fc1924227c44f985af1f81466688b88052327133482e519187221b2a8c2d117100a1cec3c883f7099e1a948b3c56d0921453e262914e8e170f64965461185020c949d191490c221c2a8aec57f0b0e179a35ec07500e60bc21f9c2330476164a0cbc4fd10021ffc3fe88f1124a410c811925f07ea0fcc17f8543032e06bc10586bc9f770cdc1a04e77866e0cf2737c0e50689379607093f29bbf13fc9438520998b153c32485bf06e214b264bc33729bd325627e835d286932462de935891c70a4451b48df85b6495a3cdd4c328f91c2e9d191988c231fac2b790632151103e29d81c90e150d3e1038a6a85870a0417f429185220d3c19a840f17620a441a78335081e238c16188df054a2e4c3088bbb07e219e417984fd28624b1c3ce813b25aa49a4a82461185220d3c19a840f11c60b0c46f82a517260fc433c82f30c5e0c7c2d58693247217fc5d8950509fa0b6c13d92d50b420d743cd93970f3a143c5db81c30c21103e3178c91081e0a42648c2c3069e2bdc641c4bd2975) (ReplayFast.packedGroup 6 0x16d492b83b727b2188455191a10c462d8c45d88bf21761ff435f91b9094e0c2a1dbd257249618848de8b5d2342188c5b1859f0fa62cf427e8605149e4f643f79307094e0edc40052578666492a8ded27d2496188492b8333097616d48de8a3ea51b116c5c34ef786563bda93cc69d0c6a29fa3e9c621163a492c31087d3098a2c2a3e9d2792496188493e85b50fa61ff4351831f2342167c25890cb02760fc4303928d060e2a4a94ec59709520d741d5868907b21802946d4a724954a1e2da86a2a3cf0fbc22d91e6a50b08141899110a5031ce491b51e78cf60a04083863b23cd492e925927d8c461884591524ba49649e63108ae2a1db1344876524ba4ae492c8d0862124c612dc8dc87f311e20f841ae83d920463fc429a85371b921b8c58c52638c422c2a92bc6211639492e3108b24a493534c3d852478976408c304868aa48b1fcc8dc51ff87e250ea8d0c62123422c4a8c0d18121d1184631a8610a343468456f47d7a1ea418c3eb51a1a3fe18a48d0922f8fd64094915c5bd29f5486609e8770a3ff48648ff521f8b321ec290cd1a7162d06de0f681b727c54286850917ea423177c2c9520b89824732900c031006a10828ffca3901122a328fac089156d476627b84f5024e030c36446b5866a3c6c2c486b4a39b181c302814b21b2164425251a1a2fe46828e0c43d08a945be31585990a7645ba8d3c33523b146863118b14a333022454151938c524a04a83518d94e6022456751878df61d125aacb4d16ba14e45aa517da65a4c5210fc21f07a121d643a854aa21b541c1ec905ea0bb1a2496f925ea0b30e5c1bc4f7784de47e26fdd381281d32f6049815098ef3ba40b38c19811636525fac3a326912f066db816d1d192eae25e8696970b1d5c3cf4b8384f61f325bfc4c50d461f4c3fe4b7d86660ad20d0c1ef0342425a43cc1d910f12dae089810d0c864aca596c61f0d212ca67ca8de3082e3e3a576d02306ba4b6a359d207062a06b435987f0940b1e44a5749eba1aa18248dc49cd81ae1b324c8c3ab0f6520862d19248903b067c9a145d58b360f643af87a10fb6089c2ea47db875612ac1e747a98b4649240d68dfa8ef714e45e34765868a09bc63b46498d861dea296c6490b7e179c2f2852d04ea0dc41f146fd87e23062371c64528dd15ce102892c8a9304ec0ad4089a2fa02221fed3ef05e10b7618789a4852309dc1a2408987fa0fbc2b98089139a0b741fe83ef011218bc2a482908ae70b741fe85f70cf60b6c18894488a9345fc2d287f110422bb216ec3fd07de0224579864b011211541488463202a0ff416e862f07de0fc425e8b6b0a920d742e085ab294a3fd22a4c3ef07e22dac1b38b6c8a0707d41a243fd8fca0ff4044864b08aa32f21fec3fd0c5e1bf21fec3fd0fca0224317864b050219ec1488455197a1f343b98503192a2df21fec3fd05ba1f942e080890c5e192c140867b0b5648d491c829108aa529465e8ff50f9a1f7482c865506ba0b6c4f843fd8fca192c044845507fa18bc140867b197a15cc2a48b828ae70a4431782810cf61f6a2a4c81d16f90ff616e80890c5e0a0433d8cbd0f9a1bd43b987dd0ece1954328841d05b614d407983fd0a921b8c2b98645235e51bc26091a68dc714ec29c8a068ae7281440e8a0e8a9327b440e89ea87fb0b5431191eb056e4afc74c8f77058a045474242dd81ba02241fe82dc89f746341e842dd89f6171c31782810cf61ea453687e520ba26442b984ff0ac61a1c3f887eb0ed61e54831841d08361954328838b05ba15243b282df0dc603dc06c83da932318bc3d486fd8cf60a0449286fc8fcb118c47147a981121f943d480dd0c5e19ec22e828116511ea6325808908aa13ec3f2845d01ba18bc140867b0b5648e465e87a913212ca664a8bca8fcb037431782810cf60a445bf846319291f6e3e687730a07132c90844fb81ba022427d83ef170a0a44231862f06ce2dfa27dc64b01121154148862f050219ec281892509f61bf63f8911a8a07118c65e45018f2e440227dc67b050218bc06e8089052213ec231864b08aa325480a8bcb124a1e3425e87bd173513ee5c28463103a2dfa1fec3ef15e90f6e19182fe84b70a04191816505fd02261fe8b2909ae0224253935b0b0e4222044c3fd1652530459483fd09ae46bc27d829108c6417459483fd0c5e096c2cc87b10fe21e5481986550a8e151416f84d707fe536419185990f621fac83187f113261dac140867b165a081c2db87b9027652f405883e1074e43842fb85010a061074a1e80d901ee1b6c37080ab21fe02241ed8bf484b70a4419184fb08c641744e984fb0c5e1bf45e081c90b76081c140917f0fe61fc43f5909d1326418c12d46fd8c5e167c8dc88210fe113ee1fe8b2909ae4b941fe8b290dfa135c886862f235e0a442318b1f07b2166c5d5862f0502284c16d83210caa1f743ed87e520861c7c36087b909f60b42886c3fd1652135c9728b2907fa51f42bc9239052218bc58a846306ce2c7a594d17d230e0a44886846301ba2ca482e89d896e7169c5b951878522443406e862f230e45fc2d287f110422c5a8c3cbcb0b4220843f89127164d4436886923507f9443e03b91cca21b0c8c148910d221e0bcc1f083d9066e3f82887c46301ba18bc5ea84b720ba286488d85a50fe220845e3510da11e0ff425e829107c2)) (q (ReplayFast.packedGroup 6 0x2f22a07c5cb18e950360fa81baa81306b44cf53fb835a316238ec27d040a06b4447871d05454fde29c9500a7df19ac9f5c3a5214d4fa61d28558a7c709ec16753dfa21e0fa61d083e8a7b34ecc58553cd87464aaa9ddc5810b12179a69ac2df296e34d29dbcb6116ca14f45a953b391c62d229d6c3a108fd447e1d0911ea74b238c58553a39e224034275901aa72f3c4480a84f320193d3e7a782251a514dde27884ef201117be31484c509521f948d585eea6cb1f9432a535b898e123281bc3f7206d154e2a8855300fd115e32383ff08ad4d66032806908fd411629b8a8e9afb170c322944c95df35f478b45dd8a9a5142003c3970bba001a481c1f1212d236e54888db1205115e025804f08ad225e44b88950055240e48184cd1611240e260890512064d9246ec60f27d5236e54883351522236c0a5935891b7236c2658aee91b7130446d88dd26b5124619591b1208a214a1d7c3af0921483606f920ca6a7013c9a9536f898e13345d353658296155a9adc14b0619325625a8c94a6b352f42c392faa05f16ec61045b98b7208142d4902ea69307ec13b53438b5e083c9378690a30b12cc88d44cf82ce366a18ec4cf07ee461418e82ff0ffa15bc3524379872a0de2996c27d14d54c5631984d50d494c2608391248b170b7c340858b07665162982c68128ba129297bc2df0d020ffc26b864728be52f2976c30f26cd4a162d39284a5c70fc449252c189fa534286ec4fd0b3e43748a543d38d1a0bf21e6c3d30aca0f32955c5050ab543f687e8190a3f745fc304925ea37f23c441051bd86264eb28d3c325260d46862d084b30d15465e27e867b040a540a8b3c5330a5e0d449a54c21864232440e48c2104ad44d60fc81ba9cbf39ac0b68d949b1336240b68e5ea22317cc3524bbda04a43d41fb84cf22ce44d2182c5c106092e26046802a950f46fc2464a7b8d0250ca311c7e5177a116c5c4445d85be0a0ca5b93048843334458143b78b6e166434387f3213a09843dd941b218d0b7e1db842105be11748d091970c45295e6b981851c85130e2618b0085bf0edc8d0842111c6188c8de87f10f2a1f9453d862f2306022452b82df0bfe2a1c26b86b529822a42543ca87076e468421088e30c4646f43f887950fca29ec317918301120b7c2ff8afd0ce62a22543d1a1076e108431088e294f746841db842111c629ec310c4c70c4129ee8d083b70842188c52b82df146a53049558a3c8c470edc210862323f6188c52083b708420b7c31185ff150e44449718a7aa2230b7c31185ff0ce62c7a543c3b70c5e10843f282df2342188c2cb853d0b6e460c3f187a10b9e09849608335236a258a52bc2df0bfe295c3398421150e0eda7fac35d1fe9295e21083b7234e4bb48888a56a5db0edc21091a12556188c1db8421234e261a974cd8f1cc605b47704a87950e022451952e38ce62a548fdc089148144460448aae930f261c52c4a7b94f60224568498781122aca43cc04510f118862319060884318848d08421234e28c456e84ad23721fac87a906323f62a12310ca31234e2a148d082df08424b8c56e83b715b6167c3108ae1040e1704888947d0626115456c895508be041c4c352e5827a48cc2fd848aa5c710841db91a10a7a167c56e83a707b216dc97a50d591e2435296dc3f7027a1242922c7b32489469e8d382dea5ab0224189893e8a3b18ac28e51c58112290a16fd1c505be2b9a969c5ad261147168e284bb076e46842cf88e30f621fc43ca835d0ed653149b7522fa13a42da905ca7d01122b4a8e6c0d107c5471616f8623164d46668cc8ad685bf0edc16f91cd232b18a4917917e85bf0b7c1db862323290b7e8e2920b05bd4b2e51a80dd1511471616f84d30c462c0451a91812399465e1ae917f232e4712960c62315294aaea18860922fd49f619787eea39b0b7c93e82df09820edc51880dd239a2a12389c713153949f62698adaa4c708c405e822ca32b465454a51aba1ea46aa1d3d12715b90b7e1db82df11c60e9a900c62923614766093819121fa0b828cac0dd1481227e06e8a3c874f0e9c16f83b70e27037452343a7874e2a121fac0dd14a10e9e21083f5074e181c8ce8623167d0e9e4aa83b72342167c27e86050e26129c31486770b7a080c34e88010f660e9c8ca471389662b6a2a1c5b515c10b7e2a184b905be10822a1c2df07ea10863118ae485bf12d416f83f5076e18a423191a10c460a3c19986a10ffe200c3b587950d82480481986550a82150c44f91d887eb0edc31491a10b3e0ccc38942df896a188c1db84630c52468487987ff0f2a1ff435f91bd2066200c36084f509ee030c3b5865505be150c2a0880111e20a3c900889f0d8e1b741ae92e308420fd407b524b899a49021dbd27d24c60edc8d0924b2482495e3fe86bf097246e2925c3b7099a498a1dbc621076e2c928dec59f0f61087e2ba821e968b04ec1d384a2876f2d143108aff237a0edc2e091a109fa18842ff909128fa28fc2608af115c6479c58551cba3721fc43b587f30ebe0fc41ae91cb26ee139c20d4b458c4249f48de8b4515c62c2c1f884c7040e1f5451f4b45895a12c45a251bd8c422a4c2ff83b70ce70cd433950a98c6a1a925aec3ef16b930261f8835d095e107a5aec45b083522ee1ae92db24bd1f4e33b8281181242a21dbc7d3249618848de8b5d167a) (ReplayFast.packedGroup 6 0xb7c8d654bd8b2e173a8fdd2070c1240ea4e6c0431399206640f913b10313e064158f29835a47ea3e9c6350fa5345e01b803b007a3ca468b82251f0152ee01c803702c51b9e02186e68a5314a481d54b98be643e297ac3d925e952d627e8924a967166434548c184fa04f44609108a5cb44242ba92e4a0e704f42d38313098e41caa57c5a520e552b60c081791c8d52ae6bb817d1a7949ae74b926b1c7951be01c803702b537a60938de8a507191c941544f89521f52705cfef200e105c705544b90ce022443f544184522022a1dc59f0b4e2052463c86b118e243404488809203169c480470389fa4384381888ea85316840d6940aa82b208418794fea81f0d7481d540989a622226fac29f1be9377e31c8ddea5bb168496e50fb8c16185c87d8452a7f7160c2bd85530bcd4c765fc8c48a1f70e5487d4bf997f202ec05b8bd922164c725fcc0b701162fe218ec63505020c729fbc5050a0e4db27d1c3a31f454fbe1c090fea71b0e1487f535f81fa1b749a3532fa626318a994c0d90d994a560f481e103ce315c6588c7ca48f0e0c8964c63808e01146314e779cee328a8cccb0b11c62772508c505265228444ce853d141d28462828a11265144be2d183130399273608c89cc9f4714147d1504587064e327d1c5e3214d32769238c9c9cef32e42138c1a923b26e44eb831312392ba6667940f1969149e5748526987b182c30b804b009e114a610c57b0c061a4260bcb0b0a0a4a521bcc5050a0e0de25f9c6d325112fbe23487e508d92e262848507006e2e225e8c085017a02825e6c08301412f2e02281df0d8d002e00580a095a7186430182bb180929e6114926c933b14e429b8b1c910726740b2816717dd0746441832d14f20742441c88303a307441a24883910629e6435886d03a2182c30c85090c0629e4334866b142a07f42a8826f04ea01fc0dd813505722ffc4db4a798c0615ec81e8a8303a218642848c8d14f209bc139893f03760c5415c89b694f3141453c8a7327ee2a0250ac60b0a0a180c9f78668933b305c0bc8bf29203081453542dda25e2b5c16e8a1c91ff15ec99748838a0a14240ea8c671106072428288ff120223b2441c99d0a0a14240ea888318cd26760e882f31cee180c2bd903d0c1607445e586690cd60e94569820705e6141428481d50c320974853826f28f60ae44ce85bb03923084a1d8c4c933b14145e2899d294e28525e5c50517962f44044862a9797141428481d518cd2b4e282850903aa319c305860303a214d4334850517a202249fd488383922a3a3bdd19916cd07460e88ccf262607442c1858d0af614145e588830bce1dec5e68a7d05d607242eb8c4d04862eda441cbcb05aa163430c850504ba0ce481c8fa311062f3453e8ad3122f18e42dd83211e89220e0fd8c3d026e0bc430c858d067240e412e86030af640f40e882d50b0617941378275005a0e848779121122e20a4a3788829f4707ec61e813703a2160c30c857b0a0a180c17594b70ef6179413a83a121de512c8904bcb9f460baca14850905da06f4301857b207a2f2c2c686190a0a4d7c19c9039191a0c448228acea6bf16342bd8243282a4d7c18a8c6a98c30724630535f84c2505261ec1d10c16180c333935f18792f465e881c915014d7e28481d10af6160c2f3827304de06ec30c858d067240e430186930bca182c3338c59199e513c9fd8c8d04522faca04943b05d24e1c96a4c3d8ef6333a61acc3518791dee7d18505163a1dec5e64c35986a146c6234bfd97fa333a8dcc59f26be46e2989c5050a124c4aa04d18d17914fee282944916a52ff6633851b194d240643681c912012f2e2828bca9137226c5fe52d5999e32742868c5898bf30ec6234c25a62e30925dbcbc728122862476c58d0c325102315cb5b0392294a0e8c62b0a0a14240ff81d127f60bac4768bb725aa317c64c8505074645a42f1824d18e9317e282850903fe07446334bb78c3214145db8bb114e2280c0e48c5f189a0c840d68ac72386263a9fdc62b0b1a15ec175833911da090c9fd85050a1207fc0e894ab0392319aa55ca730c5616342bd82eb067223b44db824318b206b449f53fb8a0a2f1450a93fb13394b56315866510691c964d1895325aa25da315c5050aaa07fc9e6855b074a0b542c1858d0c3215ec9f085eb04ba0ce441a90391616263c5db8ac714e218ac14082050b7607241908724a9531c2411854a7904253949674883909a1c744415487874a521aa47c1ff2799521e0fe92aaa89f1414a278994a8f71424a065471986e088c61c543ba25e50ec50e512fa25e51be18a8313139151b62c1857b0bd5491e28383629847167c92348b19162304260ad42d177d2fc660a8bf102da308a0e7c1ef039d517e30586030cd551762f18344a247142401d81f5224606ea630cc4d0a1a3182a2cc49709b9514e32782e2a89f268c29c899ca89b1cd495c8952a897240429c8910a8932d6c29c8b64a8834dcc86c4c3b987630ca7d6c4ab17512f2e7d68bcaa8772f2c0d689a4a8531414a1454358c32180c15d54338066078c896542d896612e45c954178a12141ca0b5429941a14dc50a542784fa0c44151542598b231d41128beaa8471414a10c07700ea1562a0dc3d9131d3e8e2828fa2a82f0afc6ee54158a0a514a9aec39d26b93e8e7d1853d0a6e2f427d1c5051f46))) (q (q (ReplayFast.packedGroup 6 0x16942e94813802622542db8011113a1694417867500d601c41f28037007a01bc10c8203062a098413b8d0f1f1a31b41e483bf21bd20367a38dfd05423f0a404c5a522921a1c1e48039006e00ec67182a119fd1ab612e94128a93166491f40618c723d12016d2cf035a418c8a64013802620bc008802d0af200dc01d87bf02c201842a48913104a4bf4187887e8a930584a708315101a4bf44134061802200dc01d87bf002a01bc84b913b00c2219c405885d10be19d410185bb077901860378015212e44ec01b803b0f7e0044030882511de450c47d406184f601bc00a9097227600440168579007a00dc01d87bf0b8e058433a8549104e206440a92fd0392018478c850d1ec515260378015212e0044016857902c201b40358037007601c42a4912129a24bf40e488731a0a3c6411287c88a9300ec89b4013806e00ec3df801100da004c00a806f0a9221144118909062a425c178886511d606b40868e4e8a9300dc01d87bf00da01bc2a482f110562024008884702c2212c01b803b0d5a21844168335065a3482356c06f002a425c03680131f3e3d94162810d1cd51526037806d05e2210c037806d05e201c423f8f9f05b6215c3f28fd2851b0c9c5354011807200ec1468c8f00d60a3497f806f0c3e40f42d7827700222024409881e851b152414682df296e380491c860f0af244a4356428d802201b401e8071107220dc422847f1066118c7fa401180da00ec037828f00220a3442c8f3f053e0bc47cf485980220a3c8c0428d80220a3c036803900de44bc6fb4011851e15248ed8013002218fc30f903d0af21ab4820857b0cfa0054146861d09260544a374843a1ba345a40fc03700761c0a3e4c207205d1c162db941e8a93058445143c18b5617042f34293895e4b9a0b0c3c1052642cc0b0889885271524149870510861f2401e88631f911f2643d884305261524382881f0b2e1f2440985bd007200dc01e82a119ce380c2868859078a4ada43dc84305261524382803b007a3d2c431c35d1021210e14985490f92204c38281ad2329204e421826110111f26149854900d601bc13b803700761f2440487039e4a1c0c68a47c980d60a4c0378277007200ec7928de305423e22382c06b00de09dc01d88e9102a20e41308f2511723e220b0c549052601b40358037007601bc325870505e2058413b87c911d2205441c826105b63dfc78f82291a191f2614987c9102609849dc8808902701bc036864b05e200dc01d8843103e06b416d8f27044e33ea3e4c06b052601bc13b90e90ffe1e54036864b05e20cbc31492bd1086207c16d881282c31c1406e832f0a920f042d79413264609741078161257a21ca382c3c10e0a1f242d788a88f931f24037829300e2192c2af86290a9216f4035827710c621ec42e48b9807200dc11482a119bd21ee01b803b0b2e14f479192eb1a263e1c14d944090c70a4c43147c98526218c12e941304c2202a382c06f052601c4325855f0c52152401c803b02c21f2412e82612826205440688090a7a0ca438293c905360a746ec41618c520f041498039006e23a443d884309fa0ca413e949d0ffa410c42988b902764f940b084bd11a11f262a4885d00de0a4c038864b0abe18a42de80390b2e14f495e85cf25d60ca43e2882d0e9637d4288454987820a4c2de8039007647ac70082b705aa152431487c910c6217440585970a7a098497547c985260cbc06e887b101a53dc439454980720f0470091eb20d216f401b882310ca21f410185490f911c0e1148f8885271c0c149803719fa481c1128d1ca40f0a4c381919599fa00ec79f4cfd806e00ec35b47038e0633f41e092ff26024606036806f225f43741788d16a1bb00e401d829b053a376a68bc03900763cbc1508dee99fb0f04980882e915f12ac8a785f320610f061e0889c8e070f04457870311dd1c1613e928a8e070f044578d17108e0a4c10185bd0cee168c0d6888f0e061c143a5903b006e00ec1df8cfc915f345c1498039007600f497f8c8b1e7e37dc7e488af035a0d7441948af8cee20e447588af053e0a643148417082249fa68bd3010526080c2de83c11c02219c978887e902700ec68b8f1f0a1a194a149c03700761efc89788230c520f0440a84fd21ba4c0440485ab0cee539c2538bab24561ffc408881307e21f9414950dd806e00ec86e512f878200dc01d92ff21bb1efc4124df5853637d2859c61f249d205e0d68816839b0c440e648ab8a6a431a42cd0e910150f0619990b3078212ec45543c1a1660f043f78858a16744f49254f81897242ca1e0d0dd1f0222e21dec3150b4a13f40d683c120760ef490387f30e0e46543d943bd877a0f24a54857687830c542d2879d0f4e1d2c87087090fe208c41e09206a1bb46047c08811225e3e0445790dd062a20ba86ec2030b7a19dc8a590dd0fe623c4a7183bf207620baa71d14b0fd6409487487f30e0e080c2d28231035a20aa8cac3bf046144be7c091811c022044457912f10dd460601b803b0f7d17762df85dc84bf0c4c12f4f81a302538c8ca90690d0a00b42d6885d1f02202a8cad19510c9538e8c08862a9c300e401d8c8f10c1534e16f9056a9a344ec4724e0185be3802a62c03700762c743df8822a98709eca5a50a1a1421a22707c4b10b4a45643444dd19ba238242798e0ea97f20043d081c6a35b) (ReplayFast.packedGroup 6 0x18a4262869c94db12f48e345698ada15a4a77430d82960c32489c7b1098a467a486c7b1098a528a352c21324a6418219ec33d03ea01ba2b8c6350f621e44262867709520fc4244856d0ae21a945c187fc8f63131440186a10c6a13144019287121a1ec451e490d90061fd426284ad24a91ec63d88803098a1e6452047b1a9ce15862b0890d0f621314401928725fe244a4c8c9c5129a20845644913949a18d42a186a4921b1ec4262880324b62b8a2b0c4a7098a200c3fa890d0d4615843438a40921b131440187988f631314401925b0fea1ec43cc928712191ec65bf85610f6124365208a3d25fe28fa484c4fd05420a5c7b6851291f704ac36448f7883a195407982d5057523be33e85bf0b56164a047c08f014d195e977865691db09849fc48eb8cf22642463c3352171230e0178035118d18262cf86091ffd13ee0178035095e0eac2cd84fb118523a607193f291cb0b5433748dd8ed648ea468c6650689232e1758344918f0f641e648c387e250f2304c609006600d428948bba64e0a8437d86e1101522e614e92ae802300449fd48a98022447a453c01126e5228e00888ec91430044a0b45538022154a44ec01125ed162e008858a913300449a9430d80220c323b2c0110ec90b2600882c88aaf00442ab42a580220a9244bc011244122560089438912300449f8488d8022399a445c01127ad0a1e0088286911300449e9488580224f3a440c01126f921fe008911c8617004418542bf80220afa43ec01120d5084600882108fdb00443f6487b802249da43cc0111a1121ce0088cea90e30044851486f802243ba435c0112191219e008907c80570044015407f802201fa432c0110b5a0842431cd1d044a3cfa430c09b0769217e27e8b828c27185c30686130c0a232a42ec0110742446242cd0c1030a05cc72548578996479a404c0471011213e33c92e290970cb491443bd8cea0ef201ec27d0079211e0239044908b0a0c69a484386224cb241ec61b11b920e60198878843f159c10f471391c61c4a0a6c09902990ae69ae82b88e3b0c3c38e48378b0e459a419c5a115d920be2d088ba905b1684a05480b8232202a415c0d92655209e141806e904b135c94143af87f20eba411c2df23a1207e16f92be857b0b7c15e42bb85be0aea312c2df0c49115e26b8456903305a4a21481585be45d2165c2df0595204e33a8a6c902319e441e480f8cf242b2406c2df27b51cfe3f2873e8b9319e42e4480b81ae03da404c0c327dd1f463e88ef31e2a062c6bd47d18fa23fa40b98db68fa305dc0ba8d9c8f4f052c3e847a39d1236cc0b68f108e13059c6a746ad827a490c88445858b0a229a346c5ff0c0a114a2c2c88d0b0a2244266868d10061b0435688a10e1212d444247098032005c00d801d0e120f6491a88968e1301240258e7d1b4e05b427c46ada4ae1a3626690f310a918b6027804b07fe4e12315c17302de35422fec4ed1e09161645384dd2812223480d84ab1111084e34492df2045053600882130299121e21e91de88ff0b7c8404429825e043408984492565102e1138bd08803004483743e580222fd21b2c3f10c6a16d419293e50bfa4b843fe91170d4a121c17f435b832a06c429c81ca869f0e1c01a80c3024e1b1a15cc135073a11fc23b865d26a20aac2008360851b01dc03a855c833f18b422f918280d72d4c0d685a3051e0864464827d040a0c3c0358821282a1e8c3d4879d0f4e048c0f390630e120bf493180d90d9a0df41ad836502c33ccc96c8fc680d701ac5a985a304322d9c17988c9289a01c6187820504fa06b42d187f30fe21fac47887070e36418c81d822d24c6509c15382fd0716079c091932880d714d41878b53035a0a3c10c806b276e51242d585bf0bce09cc0e08f3e80d70c3c102827d0cf62d4c0d685a30c3e294c03586270c8619045998b5b19220c8431585bb0e721cdc8929113296a10a4872406b84fa01ac8a6406f85be0ae2036c7e5274a116c558406187b22a2a01dc61f0a6a14dc3338641151d00e6008804b0b0900de258915927d9005616f8339056e0aec0fa819f0375004e5b0930113cd004600982df002209e4a5b4011802200e42cf801500de081c1468161007621ac00a806100220c4c01b880a80770d3c1f28161118e0054008803b062601b201dc071002a02240308811006f004c16f94b70c1e00dc01d941306721abc2bc8589049101c6037801500c20b541a780110072167c0b0890d10ca081c1908a6b0626208ca629413222a0ce486188f680df129ca5d406d802a00e4008897f229501ae8318c90802b005400880390b3e0f9443787b110e100561f2884f069e21f431781611102018416a806f002a425c00880390b3e13f433a87f30fe223c48898795124a4f0454794190a6a143c32b840b10dd0186911801280730f94439801302c201b40358039006e005401d806f00e21a348909413212e217415b87bf04ba0c8416a82eb278a23a4a0c85b700c22392346c8150d5a0044189885d0d1a3242356d43b00210f9670080128023004c16f80390076415c0088039002600ec15b82eb1212512c461434fa0d2004a01ec311069d004e0098895007a0f64445403d9026203c356806b00e2004c1f2882f007200ec01e880d00222274417801300d601c41f288190f861afc4044819802622542db8011113a)) (q (ReplayFast.packedGroup 6 0xd746f583ab0c0115661fb83f112cd14a62da863522b50d4e39e8852852b25f45c585291569024e97f861f07c240f42bc9151059242cc20482ed03820bbc3bc85810af6410433e8b6b0cb2013c14a94950842342477986431a0a0d4c19c815708a2100498880d30c36024c0d2887a852b187c32c804f207a15ec33e840905de2dac97f83e1059242cc17681c12082055409d87790b023c5434b82950c8634141a9845108024c4430d8157034a21e404980d3067237e47de8f430542274214ac61f207a15e48a882c92082129c4e882950ab1196630f903d0af2454430f903d0af619f420482ef16d6113c16490b305da070482081550276108432c8f148a530c3c2944659889e108497f83e1059219644e88697a552403a32cc42125fe187c1f09041094e1a5c14a92a90ab3108457b8b0f146e2bac1fb87628813187c97f90b30cd619bc32083451a42429a164c2eb0c3e40f42c0857f0af2410497f881f081201bc96482b7050a483c8b890af02aa04040ac8477068a39bc0fe90a7242e0b2443380c90139102617592ff2166375c15d8101068a1024857866f0c86348423b4435a1fa0b92204d0b30c3e0bac6eb87e300520d140fa8e99103e413c81e857b0af24bfc33e85590cb20e942048435242d156617590b3068a07d497f92151a4215626ebc60f050a44d48574da7845234d6286895c9a4301dc03e82769a3701845484d179d5a3b042e58eca9a2b089468d4d139406283494e89f89a1f2b2455c8ac3129a27140d689109a1b279c4bb806b154d34163218d049a1313ac27490089a0b523433347798cfa187c81e857b0b02286c18f87790612408419f82ef16d621623bcc61f207a15e418f93c3145d0ca61948ac7064229c2194c3290ef128be1968327066628ba67fc635059d334622c88f100762082472c53511c914a613e94a7259e14d439c87370cde23c438d82d50a513256478902312a92bd62658af498f71334a4b442199a21082638c0230052085a5e4c4c512b5149e03e807908ed10862938420944f07245134bc5937e09ec5114a53937609ec5104a1b863e0d024cac4cd250d0bee19582fa91eb0a140dd48ed85d60cfa414c0b1015e00842c5c075212d0ec61d8858a8027004c8ed8a428fc706ec1738502854b475427a41f382aa208a009c82924d204ec3e788ed054a476c0aa94d3034e004c5d38b65105a2f22009c8290f9e49a40aa882305aa534c0d388ed23b64f6409d84a7054a18bc00993650f2a1f8c3c688f111ea497c5cd401383e6476c00992c516a520a647681f3054a476c4fc8a0314362834263882913cd23b632581f326ce4bfc15291db11da0a0c934815520a123b64fc8a0313ce28344768a188ca71d2c3ca85110ca6069c16a806e8f131e24880486d841e416a34bcfcd1c120a847a64695a836267a32ac2db0c5e19520f9c2a523b62c0c34b84fd0d2a187c81e859521664bfc8ed867903e624fc53e81ad0756080c2db90e10f3a497c52941f183e2425a0f9c6970d2a187c81e85950af242cc97f91db132a25dc1d581ad16c219e427e886d04064ef463c879d205a2d6c410870d0c8207ca4cac6970d2a187c81e85952082129c85992ff23b6265433c84fd035a0eac488925f17761e7410185b721c129ce32088f1213a20840f9c1f323f926564cf898f11db131c94e46978d2a187c81e85950af242cc97f82a523b6265467f8bc704f62e6c5a983f10cf22ec41ec88ed0f1e1e3484e9205178a19042db81f304c21a5a0f9ca7303e307c40f9866894e7070c84b87bb063e475a476c4c70d111a5e3c7878d0f4248142e891fd17891a568ed8b170d2a1a5c8ed82a5174e0eac2d7820f16ca12bc9ff878f0d124dbc9d246978d2a0a948ed93d90d2e23b4317827b09fa16bc1078a7317462d8433c83ab09560fc49ff874e94e7168431782db0a7a4efc96283d90fc6069c3d0946b205123b65338a5314fa0fc43f284a928cd1a5e10794e704de49c40ab905a8d2b1a548ed82a516051a568ed8b170d2a129c34b81ad0b4623b48ed93d912230fc41d5835d24be417442687a509ce24163b083ca91db476c573484d86ba450492f4697a3b6268c4c791db0d2e24fa414c7e520c11a5e8ed89950c5e09ec15291db130a19e44bb83f10fca325234ad1db0d2a265434b91db134604ec8ed94e7133e0a944c292c712ed1a56a7382a523b620a45cd8bc717921a5c09d869516a637ac2578a730f1a098413d82db0c5e213c63d833918e11a5e82086970c0e499a414c82911da476c0d6813b109a20b45b248ed909a20a409d81ad29ce476c476882d16c123d6263922c91db14f4410879d0b4606b427e94e723b620b4436c679277a4722426d4e7054a476c5d18ba70a7a208447887e3277e299a414c28f256206fc8ed8b25035a539c15291db10522e8c7a984af16c120a62d1853d10421d2c3e288ec854b476c426828f02960a9425e9047246a4d0c034806700ca20a438888f5120a2444436855f05e206b429e82db1e5933fe8ed8a72909b476c0a582a524d2213267ec5b507b2165487588010f421adc2e94cfb84c250044004ceb896a4432671c07b23a5337e8d281c6991f248418989be852b323c14a82991be5323e6eb82971e7531b613e94b497eb01bc142909696ff035c9954aed805e02f487f43bb8b361e841dd87b29563) (q (ReplayFast.packedGroup 6 0x95c04982c90ef2187c81e85950b02410497f90b3035a01ac17f8013256243640df860f209a05845c7915516760d742668f4882c306b42bc8f4b06ba291463c90e902c22ce2035c1ad061e081496786010e7218fc32088f10e0e40ec92f8231077e01ac2dc8b3885ff187c81e85952082129c2bb8a9b156a0d7492f83d90f4a1d2c3b0876f0f8a0f2c1e68b5d0ada2aa4321904d220e3f220b0ca73100100ee01690b312b100b6016801309a642cc97f802d0026024c01d861f207a160486c82790ef2156201dc03b09fa187c81e802d00261de42ca9041094e05841d585bd040623ac3c78801222212220b0c02d23b6004c2629494807700b4009877925fe42cc4ae84d30a521ec43c888ae805b00b454682ff0ef2095c967873b0f2200b401d861f207a15e482084a7162e0eac8a884c1027a1232016c03b05fe095c16487790c3e40f42ca90b309fa058413e92cf005a1cdc313863f109e34320b0ca8505fe095c0d6803b0c3e40f42ca85792082129c82e891109824544563403b85fe0eac33c825705921de430f903d0b2a410425392ff21660d942b084fd035a15dc2da8409153a0fc41ae925f109a20bc3ce845921c2087c01d82211e7a4b5c0b04577894e343c550456185fe0d943bc8a9f121a2b02204c4c507b24a1c1f68cd110010d963bc8257259e1ce4102861f207a165497f836511e20eac33c8409281e2c12204cb41168616d49604365a59e445c402873b0f2209f448684c5229e4a1c8f08b4d0c8600b217fc77904ae0bfc1b2840904fa42cc97f855992ba13f41d5861f207a165482084a70aee18d42b08689091225c44b5855921f20f64321880107da1e8422c8cde8ac31e343c8884f0ac225aa2bbc939126616d4352862722b510268598bc886cb0bfc85992ff129a16d43bc84d3125e18d48ad894285ff42cc4ae861f207a15e417f89530c7e454426086a512850bfe1d582570c3e40f42bc9041094e4bfc859827d05fe267c8a884c1246e04f48f242ff8756095c2db827d2166257427e861f207a165433c820706c9095e164861f207a165497f90b304ae2574490892709fa0eac17f891b0cf2246410385b705020d96855923685ff4bfc16490b304ae249c49080930ef2187c81e8581002643642da860f06ca247a12bc2c904ae273a14accfb2689095e04982c90ef2187c81e85950b024bfc33c83ab04ae004c86c860f052a16d41b289df05fe26aa1b2c61f09a61a948ad863513610a564f189b30c6a53d212bc2c90ef2187c81e85950af2410425392ff2166095c4f18a0713fe243432c863f22a2130435242578592095c14a89fb0592277427e82050cf20b2430f903d0b2a15e42e4878f0d1213048a889af14060a041b242958592270212bc2c90ef2187c81e857904ae270c4dd890d253a2724260915084af0eac33c82c90ef2081412b85b5121a13144ef92872582200212bc2050592187c81e85792082129c12b8a0d13be45441f882951361095e30f904107b20eac33c82c90ef240f42ca84a709fa081413085b7232e15dc87087610d861f041e582570ba20d740e185350a6e279ca0c89e085ff13f410184d321b50a5626087d4843f070496c82ed0cdd024e14a813b0592187c81e85952082129c97f90b308120bfc49189ff13f6087c00980931405087e27e85b513ba37ac1ae882d101e1e3c3af821e85ff102409d87790c3e410425382ff098a1ec42b9c79120550bfe14a82c925fe004c04985731431024e04982c90c3e40f42bd85790cfa0bfa2b9c01308120a5404982c90c3e40f42bd8579216619f409d82ff141a34344e48deb0f1e15cc2e44409852a0b244e743eda0be4a1a14ac61f01264ebc09d82c9207a15e485983ed081213048a88695052a134c3b1897c881342cc049845907da187c820877908120b2434a93af0276129c97f8763075612343c98791222e200c96787e320c214a40098ac08fc72d0c5238a9d21d6004a3b1cb35102e2e2a204c95d12fa41844b543ed88120b2485984cd07da1a560e082ed0a05180613e802d861e00b21f6c3ed1fb2187c82083ed012605549d790b302ae4bfc7aa829b054237b46728dff2536369c70b43ed87da1026049813b0592187c81e857b0af219f4009829505ff18fc8a880ed09b605448d1908c852b004c3bc82c9216634343008295061e0814967873911e209f4a15940f17350a565679429157d024e859861f2082055c204809309820bfc34a87790ec60a548ed84dc8ec7187c82092ff07c2341c0ab84090126130417f869507da42cc0098a89061e256234ac2c921660bb40e0861f207a15e497f892113de26b44f889f313b60f641ae86951a2618fc9e183e1209a0ce47a78f8c8d2b0f642ca90eb19fa16d44008863280114a65348b410a522eb2161c20505850bfe04982ff07db1a6c26e42ffa5fe187c1f090410126130416490b308120bb40e082ef02ae04ec3bc903d0b2a15e425380130d2a18fc9e191610cce45b419c84db0a6a034c433845307da122c3c7879311e21e8488b876305fe32544ae42ff87c21f8c4b38d1b040a4b3c43d82ff050226aa4b3cf4f0ba121ee10282ff0bf2203a3f1ca3d23c6264410282fe8ec715bc2db8a3d23c60bfc4c8469589ba024a32ccbbb178e2edc4884601a1662574164861f207a165482084a725fe004c6868695130a) (ReplayFast.packedGroup 6 0x37cc1bd823703a60d54015820d034a164c13c823d1aa20ee46d58f93049e3dd21dcc5b700c2375433d820710a61ce41dc92c09b17352c0458235268221626a5c23509b6125c0b14d1797923c1a689cee11c960b147694c9fa66e1c0a64ac5cb1fe12fc622a813527e611dc16f83a50cd1220e4418bf095df046c0938e628fbf3a3c72e85cb1d0108d611a84548a7f0bac03743dd9a96362c1628d80846b1d5c689852723be02bc2e3827707d237e4016867f1c621c0c35583dd074a11dc09a815b046a387a1eec757015e149c32593af000a0f746ea8c9f0e062bbc362853f06720e3c01a8df325d2074c3ef8dbd058a3252689c5c70eae0fa4293863f0cfe37d41a2934d0cc60bac97c88e902b6022c68b8e311a26172c74781791b7138d633480e30555387e0ae815b097e028c11e84951c3d2d760668b5c9c6336ac76081791d0138ae70b8d1702ca2d3468485cb1d1d38a6058870888fb01a4032847c9c37386c6f14e278742338c23e4e1b9c36172c7064d9d82ce36726a8d00d1f32172c80e46c58d8a35440b381651a8d387e07885929beb171c28293e915d11c2664f87091aca05b4719470982ce05946aa469fa54a40321dfcdf5077e1c2434f4e17a0f63b5a6bacec502ca3a1a6a4ce45030a35d2523ca471a91382604680a68d4b228424d86a49c07125c25f4e018a66439c0d1907891eb0aec47a82b681e3186430b80f09bff220415d4dfd9c923c4c0be8ea29bf301a403284768d4b052424c86a50c392c5e0218b169beb0efc7164c4f98e6313c69f4df3a3161b8c8c494189a7f34fc0b881651d5537c69cc9418846307f41184ded824e42526f4c57b0b1a09226f3c235047a164a6eac3d91609372e2bd858d048d2f1e2bc94dc82332f1c08c437b872e0dea11fc13d295d08de11f8236853f37546e58df1053e3cd26eacdcb053a0a6c6ea4ddf8622376618a89409b973cac6f382a11f3933860188035005e338258bc047162d36ee0b28eb6823304646dd811d1b95375e1ec89d09b8732f40694dc189ae05426dac3b51aa7008ca084d499b6a05c46a94c7398e605940b58e8a98e738c40b88ec698d705f47204c4f8b9635225efcc9d04822f7c6358c731b4e313a6dfcf9102e239626b8c39721ed358603e82f08ec71d8c10b486b82da05d473f40f181e221aa6aec17b1d2935266a4816502d639fa696c0431a5935466ae816d1c4d352675f81711c5134fe70f816b1cb534de0b2816f02e23aea5e3c121178d31e67208c791ae12d760fe8b5c9a6b00a41ba4d33a70200aa5c7c29d171d34b602280411a7d34a602681ef00fd34266848eac9a4b4144307920e9a27361c75681791cb9342676b81651cb9216642c8d9d1de605b473a46979a121a5a35bcd670d6e38d2687c0bf016a36aa65dc0311975256e0f5895a99fb15846f44cfb9c5605bc75c4cf39e0e36ac0b98fe099db00843b1c02502a11c0e38188590ec52eee0618bba8233048c09081191c7133966948bcd1b55337e1e280a10106368266ccdc102da34da118c049046133560bc8d3285630ac40534cd199a2336405f80b919a9336667980b51ae1334605d80c3016e336264fcea51af605e47254c959c66059c6aa4c79830e3c125e4cdab02da3a025e3c127023636fa5ddc0b71b5527264e48dd2933f0e6c4cf4bb789e23e4a5d6cd871dae05b472e499f819e267a5cac89106a92d367608b4d1e0d2e3e09192ad05c92d762ae8d7d00fd2d360b28e80967345b40ad4b1780823522112c2251a692aa600f80a694e7089c2ac4a699d1e05b46dc4a4782ea05b474549ff82ea05b46e149fb82da33b24e4cdc502da34ea4cfc2b127052646023938c92cf04849af495b87224c821a7c6dd069d253622381149273207c0864927884e233219ec2e70679244e2638b02855b0b7c156861c915f08e4a0348a9808a01046b3487b90f622a40f481db1eb922a643d8f5703be3e0a43dc1dd03d6079c7ac486383360392426c29d062d20f62c9849b1bf5110e2218612902f049ca19480f82622262402c1eb28a9200e11c939c8bdf0fc42f747e3851620f23ead3a516851eee1f8891287cf13141f38ab08ef30b6c0e48cfe8ec7389474b816d1ab51c0e381817f02d205ec69e4703a4d6059c0b28d448a531b0c294816502d635421b2c3651d911b0e361852929551b0e6ab8e1d030e3a8235bc1871da11ab635686b71a5a0f0c69246b7878a0f1c7fc46ad9fe234a41e4900c8d4b0d5444046998e061adc431406b895201aa34ac569294119668d78a8e8c03506454745d1819a4d222e4c4c709560eac356431d827a0c7212fc20504bd16e60168b0a8aef01244544561824a04a40958dca8ab300c498d452982ce52b227bc0790d3112360d6888f193e497a204c937020e25e21dfc1050d3e05940b68d6086cb3b042758ea485ff1e8496842c989e63b0214ac3d912b5095e13087c88463032403f41619dc23ec42798faa81271e5c27b406b898e04f4a3c9232807709ec6ef402da09e4bfc016806b172e2e2c1ec803b04ae1de430f903d0b2a15e40498ab7259e1ce484e87a102c22e6c31f8a5d0b6e09843dd94450ba2070c8fe8b9482c300ec3bc8257005a01ac0498ab7259e445c40292ff172e26545c54093a5fe00b40358b9717160f6401d861f207a165400985b5052a2972035c03b005a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x331c26f93d506c60bec7848b470826389a5a3cff7168e51d2209cf0917723c841f78b7885f73f1417d8fd508263f425dccf091e423c4c5bc8baf17722b1431984fd0b6a45e264bcd1b168f27441888b0c953b04ec6638c971e4a48944b5ce5d16164f644718b47153a3bdc4b54f25998e137c64b8f1f18f60ca419b8fbc9cbb2c2c9ec88e309aa2caa63dcc7b161d2f1672e8bc49ddf14f42da95072326200416a87a1259a0cea6a7c02d1c3d35266a78d491ddd252613c82ba926f263c49b832512910a5614a898a9e474b5c3374f2189763c2278fcf211e3e0c548984f219402270418989229e3f26341878ac496930bac70f42fb968e2a7417d8b489e334e947468a9d062625aa789c4bb14013c265a38a9d0622277268ac2391ba92cf60f592a08e7f1cfc59e4d019a023cdc68a8f849e07022c3524e479d4205ec7234f018bc209bc74a4ef5a66e20fa76ac26f0b5a1efc123936b041a06f2768c07507c52d865b08b1c9d9752fc9434ec784a22c82762c641106d344625b803c9a03340468882291e41340611382231a013ade0b781731a99347e68f8fdd1fc6369c7a0495b897212d45b3412b8256256a755c0cf1c113a8e69083ea9d270e6c1ca83548c3701bc964861b0762128a73dcb5924be2f0a3bdc77b17ad331e26f84e298db331c65f84ef189113862708e92966719ec63646238c462ccc22f845b16c913b6276939689c7138c73d4e9f8cda01ba74dc6050c1a199a749ce9b1d2613a427590029d373c2478784e71e0513962a9866689c313842724e93a01613cc8094e7b9e224054274901a8bfb3f942778ef289db4ddc78684ed1e0d139674d85fd1e15138e73d8e9289c3138427284e31e013a6e27784f120093a56067808e9d273c5427790169cf713842728f0c9ce318445bd41859aee06147234b61a4162d8260bcc172a012f9664e83c907862f92710c4b509562cf234ac4c509520fc434a4d998b824f2a6a9ce7b1d1e146c72b4d3399da354c0738d329ab338846ac816d1d250f4e10283d29a9f353c0b7816d1b31353e73881731a9d329664e838b06fe3292748c629268a0b6c8f94e8da74a2d1a456c8ad06ba2352316c4970c5909c626b93a884d709ac138807e9d171fec42c4e759fd23bcc2758fe09ccf131c57e4e5fa3561e5a72ec28104fa26b272dc327007901c63f98071237d2e862548ba09cb312b459d4e33a74638cc78384e5201d38ce27184f11e29364e2cc90ca907f364c7198e8702da36c20c0c1811ad909461ec8b0e849b20fc12682511b0937f609e87ba9beb1d541b54c21984237ce6f98cc69a97454c66ccbc119b131ae6358e169783352c5e04c6b82e21f7a627c5c727bd08d66278235162e37d46fe85cb18d537ce4508b3e9ad712cc8e54d439a8635aa67ed1dd1be52bd60908cfc8f7712a43dd4529827614a218ec325063923be2668af4913b1414477445788ae2272724c5a123fd39162db941c86b7077c1ad4e41898e4b9244ac2df112938de7698e5702da3612719c17102ea353a716cb3f198d389e5df84bb1691244ea4a84cd122532562ff948a8833106464a4e1f96161c4c9ec4c959ffa32547c74d27a01e407c7cd4d239a46402c69583c51fed348e70f8d230786349a70fc3c707923fb26fecf131daa172c7824df59d223a8c2e58e9a9be707b40ea828500dd37560fa8bf08f5f00c43d74d8d956a12cc5624d79a18a174a6bac5970b3a25725f8c8f503811b0e3618d7502d605c471646c39d3e39140be8f0e85eb0bd47528e4b02fa3c5217ac2f502ca05ac74641a5834a1152148c1530d4906960d28291266e1b0c5f881531af12fc60d286c305224cdc5f887fb1b1705543524bf18d86069490d863f05220ce40af80e117e134fe0a987088d8706948a885830c7e0a4433f83451196198c474437b8d863b02148d1df06f634fc1488157034a35e63fd86a49a7f34fc22a4d4b82ea05c46aa4d3f834a46bc1bd808b24360a442e3833927d606948a88579165a161c31f86690c0a127459f87a294d3055c384429185220e84534901927110a460d2837b14d246bc2e392a701160a42534c37b0b8e29a41d092a494d30dec0458a6886f70dec22a4a47948e35e266cce4b1e2a061c6bd4c7387420faa58bcc731bf90dee1bd82eb034a0dec16f863f235e171c15b866903f24fa235bc1e303ba3c721bdc1a52436056c99f8d3f204246bc1bd85c707c200b419a833920ea4ebc35b8d431b1a345c0308dd71baa0c4414e8ae506ba336235bcd8d023235aca0286b7053a086448e46b799a22c5c77a8d6b19d2501414e855903ba1ada69fc5c707c2056c8b0933f14d30d143328290907704840938dee8d8736ac0c0900e8d4b1b0c29482f59c6605c476442359a7e38da0d2c235034a054c11a81a5026a0bd42e38e2708f60e740aa86ac85eb069411a80e1026a040c16f863f02aa19fc17a935d1076136c6fc86a485eb069411a867f0c7e03845f882f5046e0aaa24cce5f1dd106960d28454877329a478b42919c2e29a45d685cb1a2d074e05b80bb19b906969a785c7034a199429387570522069411a867f0b8e0e9423b84451a9619940e986ab09b60d1424d8de6846f12649f341d38cca0cfa0d2cd8b066a1aac18f87570a4e37e46a5808b046a0234016813b0cfe380c9d78e0909b6126424d81451142) (ReplayFast.packedGroup 6 0x31463680111136058a062c0c51891089664e8be118a6089464441e180d2018c1f140c58c16180c3338505018a1b948b485c71f4600440ab8c0b193a00d42c6857b0a12091c89a8c75191a0bbc9898c6703c240fc02290fb06f231048a2824f044e4e3c5ec4011818a056c0088fa311ad0046067858d05d6175c17682ef0af6090c158806900220f82237cbf9186e02f45ed40c5818a1f84237889b17ca309a44dcc9d115a2284325857b17122cb406a8b3f113632e2237c0c51bba192c5a18445805a2cfa062c0c5005a11147018c44888b0bac0168c9d02ae303462888ad114e3c7a062c5830b1a1864062833921b220d49e18329180d07de28481f703750316062946d0712192c30586030cce20d40ff84452846483c98988670bae4cbc600846e818b2fe461f80c5186d31be17593fc989b01244414c419942327261ccc3f078a2f6a612cc390252321a606cc9d190a0f145f0489b99f23032237cc0b0c96327401a90ff225a1e0c620889b08dd300664e81e118de30946004389993a0e1c1c48cac9817302c9994c27993a2fa665783c517d1226e64e83571135301e3258c9d1926301c98b8c2683c307840ed8c4c9ac3115414a48cd8a3623326afc391023d235658588d50a7223626aed2d5284a25726a7c5830af6353c2f34d5980d2019c9554d4fa91e17aa454cfe109e63f92020c045008222a46c084f31b0535062ec921093bb04740938e4a87eb0fd455247638ec6277230dc681210505a630d817302d235920dec1bd048134966ac8d251ad205e471c4d2582ce05946a0416f9a4a05bc6ae8e3a85930b247614d399b123b62695c07b1ac105be0b781691c4534967718e6502ca3ac25c0c4871105238e58e8b8111c5348e2ad85ec99430dfc1c48ca098ab170426e49998112278a4c8c1df13212606a808bff1421253e0e980b519ed24ee130898084b316f412c42539276253c3e48998849b09347c58f5b04a6361a615c643089a114a53ac58118a918c631486350c6111462ff860508a118c63188a74968732746068c2b262e32e2471c8e3168527d65dc89f495eb2bd4691900707163faa0eac89103a92bd61c68d248ac32bd42b08d2a96672ccc54b49299236247c4948089123134ae76e8123024e373a692c387071e3fca691c38907223fba67dc47308e201fa67ac81d21b1336e29185c4998f0e342364cbd9bae274a5dec13708ed024e8d580929773276c4df808913591d8e22d876297430f84276425795aa268458e8a7f04ae2f3a5c3c6770b7a080c8714b5fa6fe19ba117c59d04c2080c1174b4995fe2cc60448a34930f2e1c4c38b30968f21c4465412f825e4ad21fac3f516c52cce59291c515cd28c606e8a3090c30fbc599435186a221825a0c7390b86391259ac60f0cd5213e3ff87fd293e213a595c53d10412396472940295b3452c8a485a712b92a7609a8d70953318ec140892483e3068c0f84a578afe161c2f248158c0a18343344413902a104c77849fb8cbe3a5c0c48e1c93bb2b642318af09057240c73743d38062473c41540b583a602d46bd423787a612dc5d04197832e118c94640ef81de08da156cdcb055a09020cbc19716c51d8e571845f15b106e60fb81b8813302643b1496b9546117c54c43d39cb22d7a0bdc3d31d3a3bb40bd8e428d871b0c4b542c985923a92361c6970d8525ae34b8f0c912b07e45f8419d833a5032180c3011dda0c0474e817f1ae522162f085db26e120562098e468fab3adc52b44cf8faa05a426747d59d7605cc6b14413882634dc71781771c491cfe330865b0c391b0e78a84e71e0d197e0be81831c79186e7528d7b02fe3bca210c5db1e01104e0b481651ce510260668de7011d0f4e8f88cfa86030c0475c81671b2d0c060b481731abd0bee4ff8d38852b0a5466382fb005a397217dc4df07a6331c14a802d16160bec00986290cee0c2c47194e702762cd43ea8b2b274e2d041fb950709fa3bbc29e8bbd0ffe0c048c988150f3a2494a7889dc85f7331c6a78295852a0bec185842085f7137c17d83d382ba057c99b8f0285f7137c66382fb20263c3c09483d302a634ac05d81910dda1b4c7878d2b01764cdc7438fd50826102477a822720423e5a209cd2b0432028404191611b61101e1078f7687a7058c0458f67107d0ece67a89fb19b50c766cd8e7302da3bc217dc29506162cfa14accc718f60a52143c28705750a5626f82fb1dce0a54759841302b90bee14a815d09be101c26f829502be0f4c6638f1f1e320bac17d83b30cbe36341898bbf17222de418e8a6e8767128424f861b07664aec0538e991d8a5082209d33702ca39a21e9ccc709be0a541e9815d167e101e99b86c287a7057c0ae84a1093e101c1e98b4911290f4e8408f0286c709bc46542fb85d634943378345020215444374295852a137c663836308422cfc80983d305d6207c17d94cc87a72c2c9ec93a51d1a1cfc81b8b2a86c70a5421084df198e2cfc7ea90131e12104c17d94cd1c26039c20b8e871fee109c6e4900085f7038465e8ef4852b331c63d8295198e04ec17d84df12d60bac54e93d5029237fc0a993d506c60f846914295998e2a7417d84df02763c7c1f08c7b1f9a346c4e88b0d052a09f42d283d285f7137c6638e1f05f60bac0a2889511090bee6638c7b05f5104e5bc8aab062227a217dca9d0276)) (q (ReplayFast.packedGroup 6 0x41b2265c5810b12179223ec6450b86380223cc0231c5111be08381c91ca511467b3885888171ac4137820f19ea0d121edcba314c2037455c43d3a5962c0a0efc4d303bd0e262698d9285f70beca024379949a423c550435786ae3e840ba81711a990d5e7418f0a869f1fec71843478ff61c22121c413048627ec69b8e24857f29044eb82db164506060bb89fa82ff06040bf818302ee062c6ab417f8302133c750817f1aed060615f834703023a5a1a3c16b02ea356a15fc4cf1de1097e3038b3482d30c7c0b4424788c633aa062c27b01890916254891081d303a4406424382d6197a05ac09f0169089614083da806b11c401a41f7899611e20cec2330339077e25990bf21f20eac2f98a050911074604d94a0818b0cbc3bc409b8ad615a203ec09b1b6900fe2d3825e806b1144682401180fa004464e83570a0a14240fb8067009a013c6ac8035188630d462388d911ce30ec0dd9331097223f201ac1f7007e00d4008850511aa12d40e8403583ee00440628035084611f201fc01103ee35640258049183a05b45fb4035802235640278ca500964c74026803f00fa327401a8c1b18ca328c661811b03be0d1c28d8df50d7507de03e8c2083a3006400b8011111222fc29c88b2818b30f40088d59009e0134025807d0a0a330c6328ca31cee233203ec01100fa4d6403e8c3d00223564027804d0096141465f8c1f17fa249c653407d91fe1864301861700fa182c062815503a103160fb807d018a08941218225193a00d46248c11199e2fac5fc812107162284602947b051e086494b8bcb2626319a121cad31141089600894871f4631140fdc40d161507de062807d03f6180c34981f683f7142493281fb0a12499412141fb8c320af400894871f46311444d919883ef1864301861700fa182c0ab81d1a60a12fa062c07d0b0615ec06281d10bce090c0fb8dcb019e0fa415f41d1802222c2062c5830af617ac0088c17199632d42758c4880fb01f411281d1018a05640aa8fa31142301440f910b10e503160e8807d15a650d41128fa303f63e8c5698bff286a4fdc65280c50022160c0ab8247011628449698883280d08962bd8603207a228c03e81d1044a05640aa8245180a51ec40f826d015e21ca122c07d114607441128159048a2282112c24515a650d41124267803e501a123cc89188e31f462b8c0f185a2fe41bc81e307a5091600885830c321414a438555106a4f84122947b02b201bc78f8c0c848b004430c8ad305762ffc8cc41d180fa0ce464c860b0b061abc0e84243999e004464e83570c32141496a82bd11362822112c0110b0615ec28341fb98a21742078c0d1074221fa03ec0f1002216342bd850902b2091c0fd8a1700fa0e940dd824483f70d14078815902aa22b40fd93f7188211bc2c6857b048e327401a8cb1265e090c5ef9295044a229c1f085c704ce1c5c38a81290da630a42058be683f707ec2bd858d048e32c45ef8c0d114e15ec2c185e9106a2ba44c542438b1a15ec1218c9d06ae0e22159c12307a507de30c8509069e06fa078c345056620c400888d103ee372c0518157238203c2468c57b0b1a090c2e8815701162e02159c831002214141d282b30689220e00f888326720432418c5830af622b441848b1a79a0e8c76848ad802214142aa8d4f0b0615eca2e85ea9063179c15f41d18666074215fc011193a0d5c45882bf2a01141e2f28980857f0044282917d057d0d3e0fb82ba857f00442828b5483f700442c1857b0a0a17ac2aa8ae921262c720e7c313120100460e7850903f61864008806f24ca163450a8f7728f5004615f801100324fcc0e78c0503f60afc5ff8830857f073c305860303f619a400883a5142a0d3c15f8c20869f186415d806f026a448a15fc1cf180a182c30181fb0cd23e8c2bd903d002214142848507115a11cc09a84bf20b20afc1a748ad839e182c30181fb0cd200441d2886f142907ee17586030af640f40fd88ad13fa37ca456c1fb002219946588159114337a42e841fb85d607ea316c0390baf0ce442c41fb83f6073c316888c8ba332746468ccf17d6369c62c41fb8c5a15ec3018011207a073c0fd81370ba20e840688bbd0562175a2e8c62d039e15ec3018011207a19942c185e50ba2175c6fc88a08c5b073c00886650b064b4c63980110b06073c33292d3262630146678cb51136375c316489b991a30441508c588c5b32741ab8505140e283c63089b28baf12fc450862d02b5073e44d80110c16180c33481cf074215ec2c185e70b1a4a942eb48a78446089c5ee48a18a12141c25f82bf02b5175e12381f70489073e44d860b0c0619a40e782eb0bad073e57485830af617ac0e78b109137234400847e1a3be33621bcc121024e300a1a7c0c5193a312465a8c59182230bc63f81e3069e4cea122c58d0af6091464e83571ab9073e64e8be318b103160e78c628023517c008813318de0de4062815e871330cc62f947112b90de6008837902b204cc30586030cce1f841c483e501be032c44147e180963132372c2eb1e3d0e261f280cb10e50de60088c9d0af60de41c487e1165a054c45688a1167e2fa21c4c01102aa0de664e80c5187203140088cb11bd215ec301903d0b1a186486c88350712327401a8bf905d64c4c78f8c5d184a314c02281d922590316008857b02b237745968e2c8023) (ReplayFast.packedGroup 6 0x33ec8ef81a1138226f448d89bb039216ec10181f70c92249a0d0c1a1041a0c545668ab3039206b40838e4c841b09ec31c84ff12a225144a1884b0cea0fbc5c187208343393c0d081ad08de25120d0ca27155a041c729409984e609d42e0854d1dca17749b08e6f072e33ec69a407d86720cd403e820d04de092454781a106e219142e08533235e1fec34294c1088e02620d0c645235e1fec33f8e6f034207bc0148021004a0f0ca608dc10e12111c9ab83b50d5d0f0e01291af0c8a17043fd826f022a1a1426d8a9307860d1c00884970bbe1784276888d153a4d5a1e1c9c11e3e0b6c69c43718c8a170433f94190a6620dc2a78375069b31c43574249841a0cd43fd8a930a2a41d4137833903923d7c71b82db241a00544dc420d86720cd41069075151e09240e4824b9da63dec0b581751d5222846c24249866a0ce4106907507c2092c3fd824885a707247544249951e141c7b3824884972a3c3fd8507151e121c22385550fd2346c54990110c9e3eaa124c1c91b79083619a8339235e1fec10686e3283239bc012894d04920e541f5420d841a34849cc420d83fa0cd43fd826d041a092ca17886721ce009408682499a36345a106c2d306e219142e191af0ff60cd433f90e70a66009410681ed0a7209241a6807b021a29a469f8600869b07b410682490cfe14e4012802100520cd41a683c3092a0ed21e1c601241a054c3628e3107860efa300d4cd093605721b8c3a307d50b4e1cc939883df07bc456407d866a01f43228a8f0c8e1aa431385ff06720c7c169826f04ea1a4c4a88ad51566080c0e485bb020e249c387899311be271c07486ba85a70cd403e8645151e1aa419c82d30aaa0dc44ce876515910dc658b88a1148d0b4e03e86470bfe0ce419a831f020a48347b3811309ee493c1b8407d866a18048d78a8f063e0ce412d807d05a62a4c0fd8a85219a2a42386cce30d8607ea300c31f066a0ce412d807d05a6483433f86ab081e180425e826723d616bc305815b0c3208e43868ce31a360a7c4dc47658a7614dc565470d99ae0432133d20d09ee40fc133810c8c0310b4446440f866a2a521b8cad10b6e2b54317825d02b62b141b88239056e271c1d488df0e3e1f021b8c0cd15a22b5469084f712a22d74694840f0c010b4e906826f04ea424416983708bd33d9c0ae437184ea09bc906876506e2530424b851f822a099e133815a86e325442d48203241a097455e88b507561edc547837102b6501c010801f129a439a1b8cf6719da111c87342d38b8219fc2d5808f246a182c0ad407d866a2a4c19a82d3151e01f42e1851f28fa0dc46768d1b07c20d3a1b8d0e710560dc46f8451fa35e147c68d83e1069e125c22a84ed0819147e26d91ae80fb0cd419c82d3151e1fec137807d15290266384826f0b8646bc33f8ced013220aca0c85df0c4a17a203ed301246a01f428f82db1a49147e4e189bf052626ea03ec09900fa2272169c51520ea1fec283425b866a012c024804d1afa096c547850710a1096e19c8335063e260442a8d7d04ba147c12d88f9011222da12dc207050218e40e485bb124e1c3c386899320860b4c429804d0092096a28fc2811afa0134024802d0a3e23f431c81c90b76081c493870f0e1a264c82182d310a6096e12d81791acd147e18983110c7e192c1408049040e206c31c8917039216ec493870f0e1a264c3d6904305a6147c429811d0a6a07ac17286690e560b7c36e89fd287e059466a481b8c7e35f4033884110360b7c9098a0b27d219a24c0c04b009212623fbc7f7191e0c5418889468fef2af44c1830f13ed08b62d3927b0fee08b2493c33f068a0c7c89c4911a2d619b2480c56b022923fe0d29212899f190c2e8409b8136133a474c26f27c20d143a98ed491cf493c4ae48e582761eea46cd20d0e11235e2568e4081270fc4262809291ab057c0ae808b241a0efa035c20504fa0c3c03548d1a4e640ca31bc2070c6e072498447b589fa14f43da48cd84fa48da45fc53d25a122ce0838e851ece043c7868ec302ce36ba458c3d915f906d614281b4915b07b45fa48a785be190c175920f0cd211cc2a948a382ce36da450d0210689104e0b88d26848725a45a389da8303104c0c082429137083c8b2815723f122265328ba501122af2442ce8b068115a62d68568881705543844407880e055c20541b5836a01ba441ca9b1cb6276a43fcb49151121ce2688af28807100c1ca936d2096522201dc27b11ca00ea427c62f11bd00de09e827d06221a2c01b87eb0aea533a41ed0d721a520d65af834490630cb44db480d8aea4ffa2fcc207246e17e44754779a9361f0239fcf6719b11c5e073903f22d6455a38ad38f19b11aee6a582f48c370ce481c40118022186a02cc01100b11abe0088d40825f004409744098022102232fc0110e7d187600888848843004421046198022379a30bc0111d29182e0088d328c07004471a45e9802220f2047c011011d179e00888e88853004421443f380220fca2e8c01114f5164e0088b6a8b1b00446fd444b8022112a2c1c01126e103b600880ec8553004415442ab80220aaa2bdc01126a115ae00892b281d7004407540978022025a071c01101c515a600890868a7300442c9451b80221872180c5b52a0e49e20bdc301021e05ea284d22d15c9141e0e48e368a0b0cb4a2244cf909e))) (q (q (ReplayFast.packedGroup 6 0x8b61168253a41a0d1a116c105045a001c88783350076191c3cf81fb067200540ad8d1504a6121c1a34253a1220d9409e89f511620a7a003c007007603ac1298b22883b48dc201c73b0f2225b200ad1eb0029094e0448ae4845b0ce4003810503f6136c3fd822d16022c8c3f088730d860d7c3f3422d88aa1b0c1f0820d96ea4242082c10509ae07ec1068455246a12f45d0420d81d6001c08284d703f60cd422a8987032e22ca0d0d1df20ce1e6a082c7fb020a001c1f081a129921e6c25e8e8d04a61b0a0d0ccd923be107436184bd1d19041613a86bb298209bc9068248800f04141068007299208b407487fb0b8e33640d081fa800f0ce4106822d0ff604142e3800701d2336424b8346800f0b7c1ff84d7089633640038402872f524c1cb84d71fb108b6082820d007603ac19c822d094e10bc4bf94b2885f129c2cc85c704ba0c445b487f30f4232f42db85d2845b171c116841d081f0c443fd83e1078732f468b422da9920f0c1a3813b114208b21e1d4c9022a044c00f8073015a0e5a082c20d081e107419a803b01d608341e1840f08be0c7c253920d020a0a040e787510e4210bc4278b1d04de5304124445f86220c4c217c92904de266458e441da41a53242f4440f878600ec19a87fb081e126418889d2881f09bc24c840b8d0a0c4448e43c386721fec16f867f07861aac2e086a719b2067c201c81f0e1a04321e1c339041a1fec0f780eb007651f407483c304de07ec22a8397062625ec7428e37058a4ba21e1cb1d011251f44718b2f08aa22ca106c335041a0ed643f8ada872f3ba49ee822c841b08340fd422d9d6a3d9c24c420d80760c7c0758139850203ce26384ad027a1f5c42987eb0e761a1c3c88565221103ae01d833904ba0c7c07580f3027208341cb826f045a12b426387d70fd6449a116c935040e0c4c2d3923f24f608b44d687eb034e418c03782790e910e5e12e8a3d069a298c2db8549135a07bc1cb90c7096e29121cbc5350a76506452f434d895a131c3eb87eb16d1083609c81fa833f15ac85241398c7e03cc07583390272067c51e84db2121067e0d2819e827303ac01d825b06720c7c3fd8139147a067c1a6847308e221c41068d951dd20dc60b38eb4827309bc13a8273114e33ec2d2883502710d363fd833901d600ec12d819f08e611c4833887109320836189893081e703ac19c80f3235e08349d48a3d0ff6067c0d2879b05a31c5c66c420d946e03cc8d787fb041a0b44361834d0c8e53046718402869b03a466c42d188aa1fec07982d0841b1fec07980eb00760ce419a831f041a1154168c79b04a7419c66c420da35e097427186c3094e0d7c9a78a3d04de26a413e8311039e531c12940f381d600ec19c84d701e628f40d2819f03f606842a489a883431fec26b80e909ae069438484971741067e12e866f0a6a0d7c51b84ed094e16dc8634139946e067c1898d0681e703ac01d825b0672097418f826f04ea09cc07980990b4a28dc09c819f923234444994139840a0c4c4d492cf10861ce425b8707111e2922079ca37007603ac3fd826f09ae28fc519893108be0c4c7e991df093103ae07580f3246a2902079c33904b600ec075813904de097418f80f30d264c042ff81a1033e07ea0d0ca5d148a24d44d68207061e12320cfc96d0f26445c103813d228e26c414989aa81e70ce412d803b01d604e41378a7f127a29945288a6f098e04f43f284a907e201ac91689b50f1a1e4c3b59117083a48dc0798948827309cc13a826f005a026449e8a6514de26d40358a5081d703ac0168a4081d707ec51e803b06720c7c2cd8a39147e28f429e825d0b6e173c3e287c30e961eb43ca90430a22069c0cf8a330b6e14f432380eb146a135c1ff91af0a3a51a452540eb840e04f491b914704f201bc4d4403b866a00ec50f40998c7e04e203ec8ab0cdd00ee19a807d005a0264075803b034234843fd83eb12822a2c1068315123908366838fcf1dd213ac7ec84870931068603e802d081d00ee075809900fa096c19c8335063e09a4136802d007633ec337835f0a6a06845688ac3138a2a8456484b702c2341c14d89ea834314d41af825d151613b425385b7218e2a5201dc02d04ba06840d2866f0a6a00ec29a825d154a2b742db90c7094e0d7c276403b834a00ec5598aab0b6e083201dc63b020e0fbc1a68ac513822b0433a859904f613f4a61803b10be1d3c3f88a8f0e421dcc47891af05a2144428784c1053645dc217434d83ee1ddc3b987a10d7e487c56685b7297906860168ad115862abc4e286750c762a8456481f707de217c3b940eb813201f4016863f04b60ce419a82df242619a41d2853503fa03ac1368b4719f604d40d282b715a22b0c5578aa1034e07dc56490d50eed03ae03e83390c7e0b7c3349213074a026427b823103fa09dc9bf867f01d607bc19a81a10029083625b90c68343484c01687570816532468d8b3f1f4e3dc41628e7c813301f431f825b067209bc13a8273013204e616f921311ea19a409a8552813309bc12d807d216a0cd419c8099151e41d41398275005a19fc106866f0aa204e490681a1185623cc1a68376834306844e089bd13760724083845b1ca904e613a807d04b60ce433785530c7e19ac09c807d067219bc29a833504b60264547831f020a26e413d872684933d9c28f420d805a) (ReplayFast.packedGroup 6 0x1340248d7d002e224c1b28855003607240c38f7a802f0d1c6be804d0032005c024889300360d940bc8855020e221c6e082d286cb21546be8893009a012c0e48e56868f35f4449833510aa0d1c0268f6a869f09840134347865a2152161c4b916e50ac600385ea853f541c31488d0846f057c6f2816283b7524c7ec41d99ade05d40b88d4680db01b44b541d792fe1a3a0e9c2df1102146a0e0ccab124906ee48c83131369067e262878f100252e424441219df2367c0b68e78823704f44b6873d058502d67708eaf02d63ed204dc8a91de501c67798d9d1d7901a61f8863504f6026a033c19f0882477a032c4d70349018e141853e80a301c495c401da7c24b4c1d188e8803736546bd801b003a1c446bf404f82aa36ca00ec04b1aaa046c0278da3009a361403280670066076400e8da100a2018c69d88bb053e0864370899f101236aa031c04b1aaa054c0e04051809a361400d804b1aaa337411488bb13fa34ea00ec04d1b0a0764019804b1aaa046c0278da3000a0dfc00e8cdd03a608a436388bb07921b4c69d8db3263e05546b2401d803a014469d401d809a36140258d5500ca018c03380690169006e0268d8500963554032806300ce01a40eb8d3b0036074c0608027003a35fc05ac8bb04320ac200ec017115d006e147804b1aaa075c69d880b0dc21b5c36e80310236013c6d1804d1b0a007400289911b720d1c6bf834f0d8e0e7c0268d8503b6009c0908d8f009e368c00d80670376499410c8cdd046e02d49cd86651b5d0d3e0278da3003a0dfc1cf8da0868f0a3c0258d5503ae34ec40586e10df600c408d804f1b4601346c2806500ce00140ec8a79101243fc66e8dab06fe4e1c6d041d7851e012c6aa811b0242363c0278da3009a361400e8069055e35fc0eb805119ba08a441c837f0a55075e0e9805182a601420e0c1651ac90486026804b002a215205ac1d7016a076c6c780270746034431640b58706077405a841725ae368205ac005016a35ec090802f0d8e1b4c87f86e127161b3465d8d7f00120a3c0fc80a104320702168c1dd058a1b9a14fc2a1101509c623f815a804f009c76b42678a464a8a12dc1292321009e0138bad22c23422124c0e722d62282013c027048745ac1a240df9976118c6f640d587364de2013c0e71d5a059c6c380df1bc6035400f802704863e54056807700e6032c7c984f3071a044c211913306c22ca2121c48702623e6c0b5903f1d5908de6878ce51a1e337a118c29d03ba32ea116d0670d2d07be2798fae839f13ac2748fa48343345c279948081d70a2c0a191648133080c1308e4480fb12ec347405180961c2201dc41508d100566c282c51aa9001e0288007002a1fec01680eb00760ce412e831f00fa46bc8a885870b6202640d085290f722c6c39c81c9245d0266337844d0a6a0d7c25286c3027611d45da407d800e005419c86ab09ae01f490681a1022a044c3378027004a01ec03c83751056485c137824880fb005426b8051000e00b4075803b068e04ec3dc873715ca2c34579877503ed0146003863f002a1fec33f805103de0b7c909819f0462001c0f79213002a014403e825b0ff60ce43cd81cf0d5602620f7c007002a1fec11681ee8463125c66c422d84e251f43cd84d70b860b420f7c00700a2005403e867f03de1aac24b8347241a092430c815a83df001c3fd80eb00760ce48d793a920ea0f840e78f671a860c4465e83dd10d631e20e7c6a50c26129203ec587092a4542028c007002a1fec03e80510936235408bc4b9020b12ec56e4051800e00543fd807d0d56532419a825b00760ce433f8051020a06841df8d910132102c0a2861927e902663ab85270c7e19fc16f8669074a11dc09a82b707e6026427b4105a992484c337844d06be128c2768f671b2203ce18889d080a3001c00a87fb066a03ac01d8339072e532402883470c26128a028c31129923d9c02892130cde102c1af826f0785014603e94c901de3d9c188863f0cfe014416f840b04de103a028d2e90c9619a4076851b074a0d7c23b8d17022e014471b8d1303ba2eec278843480a307bc028407da99245442c3873f09410056003802d007603ac140825b06720cd418f801500fa48dc39d8791161a04f456e86fd28ae18e426091af160d01f618f825b007603ac003833506722bdc00ac02d0c7e19fc00a80f3020a01f425b82370a92276c16f81ef242619a40cf81a508e211cc68983eb046213c468b4105805a2c0203ec01501e618fc33f825d020a2cec2cc85b70a92220c03e82df034a11c42398669033e08c412183130931041612e8105039e16dc0d2807c839f2db442b84fd172d041614081cf15fa09742db807d08e211cc438895881e700b4263813d050248dc39d8791045a03cc2844015805a0974137827504e64ea404c84c1002a0414116c4ad09522b92082c281246e1cec3c88739213a1c1c103813d221248b42b690b70386072489d89e116962d644b78311111d0056016826f04ea09cc04c87f7275209743e484db15f633ec9b04007807603ac140833504ba041400381fb002a09bc980841d13ea2bfc04482db166e1c744b44015820a001c1168335067200ec0fd80eb05020f842768161083a22c414f89f523d600541338155069d0a7e16d8afe845b041401d80eb03f608b409d87b90e761e444b68b4915b5)) (q (ReplayFast.packedGroup 6 0x86e811879d0b2e086a0e2d02308da1e143ce85970bea1ea40e2863d043716cc9b4821b22e5071616b88e126a9017e3aa871f0b2e08844848297053a4da431e836d059a0d2402280ab038a017a0a3c14715cd07ce02580951a19051e1f883ab095e20cc1099023117a4b743d2838d09ce1dbc09281470f0613445f74147817e1d641ef412587e212bc1ae8c09024a106a049c3d91405012e04a802d0026051c0fd80930b2e13f40258adb0b6a19dc22983d90756067c3d9875f0f420f3c1d492d1043614f44b9409380962b6c0a38095005a004c0fd85b508a60eac0cf87a1075a2572025c02d274a051c00981f30a561f94025814700260ccc28785071d2227c2025c7e50c5216d41f884a909a62ac40258093053e20043fe85cb213a435c40c922c83e7004c19987cf03e61eec09d926883e7004c0a3802d23b60f9c9b790cf0ffe1dd4400911305be2e6453193b503ee2e745b783dd03e60ce4927893b004d07ce01683e71732051c00991db26de433c400911314c64ed45ce87ff0eea07dc5b782df050607cc1e143e78026051c31487e516fa1ffc3ca91830a3a091a0a3d1db12260f9c28f85390a4614a40098147063e14ea0a3c5230d26181c30294e70b560f9c01691db23ae0c1c81c90b10286051c0aa8591294a00ac19f835509ba4c647fd453b88c618a4980925b10021ffc478876b0f2a4d944e7905515f114e61f3851f0a5714a40168afe8a53004c199890c8a4f17bc16a833f063e2432291c3e7002600b458e862929ea2bf228fc3e7005a4e921f3cadd00262b6c04a802d098a114c28f83e7169e25cc27e85a10b7a080c475878f1002434c2f991b087cf1a4c303801315b60eac22980950c52148c4ae85bd245613f42d083e7100204ec92688ea8a47004c34986072602539c56d84c5012a476c291831f23ae0c1c0df815709ba34bc7ec82291ea9148e009862908a61314818451f963a25c431485a9075613142a1869d170e1ff42fb90d7229d01a62698068823b14f408e92d08a3b134c28e450f80260ccc287451d899a2e2a288c215028e0c22287c2b5100223c4a188ada8a0f0ad440088f1135a29742cb8b2b0a7a4af449a94650a2114062638a8888eb0ffca6c801688a712ac2578adc858318d433b8695058217ba108c023003e028c108442da27e106a116c42908a50746906815a812b47ac17f91db05fe07440ff820f249e320c26e85c70c0e43641f08913012a3c541168bc083f34a6440e81f90a4e19b220bc4c715ba20b45d842ff882e0cdc0e882ff082e10b4573847503fe14042e383e11d8e141a284d4691419141e51784b51fbd140625e9469173510b620b82ff085a2a9c0168b6503a207fc33c83ab07b22d4c2cd84fe885b10b423ac41705fe00b4592442d83a2192c2804417885a42cc0e884bd08ea2b6c33c83ab150a105c4ea827d169e16dc10392c12501105e0e890b308ea2a142d78adf0a7a105a27fc5b7040e1ed220bc1fb07b212f456d85c70cfa0f8409e90111d8215548b085c31e0e105c5e44475a166074427f84748a0307ec24dc3d9093513fe0fd83d928d212f4546808914ba126e263878888eb12f425390b303f607441ec849b15760eac565929d08ea130432c449b897a42cc24d8afe89cb13f41ae89050de5126e10381d10b6e0eac33d90b303f60f642cd84a70b8e0f8465986f30ec20f2c1ae8b1281c7038c076815a891b0f64344929d21ea140456544758a6e4b72218cbf30efd0bfe016843105fe11d455d81ff15460744262929d159511d617f843115fe17240fd443183a20bfc25e8a6d0c0a187c0ff8b13152613344ea85b504fa0cac35188010ffa410c4298b450ed10bfe21881d10a7a07fc17f84cd2a0d0bfe17f8800886310c454f80dd149110c60e881ff048e13340ff41d183a207fe01681fa807307fc01c417982f23b7476d84e71dbd0e8e96983a327c107460e884310d3609bc92794e729be181c44d83368863074421891eb0b820072218d4df00260cda1e6c35d11e21d7c92f9053079907460e88475005a2c740e8848d23b610c42508ab8891b00b458e87e503a228f48478afd19064a7c5b08e91138907460168b1d091a074424d84a1811228f224dc7e5098e418456441d1891a12a41f8802d00262c7431485ef098a28f40e88279058223948b2448d898e00b458e842d094e0eac2468aa1002618a45268331150e04ec938448d92da1e4c88b91eb119a278a244c0e3020511fe4c98cfe88eb10c456d4473926603744b944718b121604065809688df09d420042f785020bda234c4fd0b3e49120e9c0e328c5005e00b81d288bf005c4534287802e0a1a078c01701e1117600b8d608883005c67d442f802e2eca20ec01709c90a5600b8294882f005c305426b802e09aa186c0170619053600b814c881f005c42e440b802e21921f2c01707c9100600b85528763005c1d843dd802e11721e4c0170aad0f0e00b8896877f005c445430b802e0c2a1cbc01710f9084600b821086cb005c3f64347802e21e2169c01710e10b4600b886e83df005c845402b802e00aa03fc01700fd078600b8400839f005c4224179839e07bc7d440998b3a026208ec6530f89041e0b88d6c809b16d46bc404b9cbe13d2024d05f0d39006e003937480330474168401783c2005c024804b0b0a3364a2c8708802f) (ReplayFast.packedGroup 6 0x205430184cb14ae4b249c9815f11420cdc26f87a7167e20fa061c0970529029e13a82ef0672025c13780c3028e382405380c7003e044438140c385de0bac26c81030af6007c05680c2828f09d41778097005a04a40ad92590d75030e14a8155193d025e26c827304de09d4016845f0c86110404b81e105de154420e8e9b018617842ed83950c2e419434690810253056c70181628187190c13a82730882025c177841d0c0e078466290750aa20ce4137845f043e108c01684cb2072030c04d8d0705ba0cbc06c40c38c960ca43728fb71dc63ee47988f611f7e04a4061803303ca0114a2d4097867e09d413984410cde4d842a885df0bb2190c335826f09b2025c3fc8437066e051c181808f04e1051e47986ae812f0cdc04b810b8296137204bc27504e611043378401089a025c19b810b04be43649588591042a00ac7918354812f09cc13a84410cde177c26c85d9012e4d842a8826f088e0ddc479802300521abc10b83030e1103660a3868501b20c54188892e828f24f4516830f13690506641804a81f71fec38140d98376269a06ac509143103061cb840f0cdd0156728822919dd011e199832d150100ee02a803b008d015601d8e6b1d6a05947744047a2c2126201dcee900763f64a49816b04923ad201dc03b1ece00ec99b8ee91d6a059ca658d9480773ba40a08423087a111c7e98fcb0252011c1c1920d1bee00c40a3803b1a3a03040c1805501f503067e98383008e3ba40948d0701b23ba47e98d071f3e37dc09480270182079c57680d5271e1b84a48928f1d6903667cf8df700623f4c1af8fdb298e07ac2359477292100ee0a3920d087a3f4c2238fcb1dd2050401d84ef01163f5c6ca815706e100ee6fb8fd307063ba4094842300763f5c06c8183a9223c8c0fd40d9a26603640ab8eb4828f051c8b68eb4828f31dc9068b38828302ec05b8c191a3903066ca8ee91f3e009c0b3849903b63ad4060824f1ec9030607387311fa63ba40138083013e00bc0f380c1129a3f2c42386d50142086474c8698827f0b9c281806e824b07a406089cc80771e0401d40f5874211da05fc61d07c102ae196833314e1021e1ff822d25e5017e6778cdd02da33da007cae713b212bc1f8835d00be03d400780870836107c10780950b420eac33c80ab0a7a193448480bf11e24ffc92f85ad0532204c5ea40ab81ea02545938b2501ea003c4ec83f1095e02ac6f5813b22ca183c303835d00be021c929841a817f13f43f9874f0d1e09ec5414087841e0254257835d0b420eac1f8853509fa19e43b687670ed623c43af93ff21ea1fc492f925d0af216b46f581a7013e04ec1209165256209e430786f501ca14bc04385370c7229f2043d17f17a5003e07a8095001e2b5c46e89d907e212bc07a8095001e2b5c0558deb02760d7420f80bf0eba1d7c3a587f3010e497a05fc4af1c9102ae1ae878f0f1a1e44478876b0fea497c20f808785421a3a007c0ab0fd61d9c3ad805f001e14344ec81ab0a1600cc13e80f504320eac0df814707e212bc92e8c09024a106c1e580bf05420e4409f86c70da64a240508087285504fe04a89148157017c007850d13b206a4285803301ea086487a83ab015623240c1814709660c440df94af21a61fcc09f814107f207120c1c0ab1192276402f80f5001e418c28681a90a1600cc13e821909fa19e40f981830dea0fe41fd84850906051c1d5827d062206fc17e87f3041607163af86b907960f4436a80bf0141060e46483ab21ea12042f98183096606fc24787f3027e05043af83cb07a20e3c05f81c5251107ce05588c913b2017c07a800f075643d428681a90a1600cc13e821909fa19e424083f703061bd425981bf0856123c3f986d1027e05043af86b907960f4436a80bf2511071636a874d0d721b4428c836c815743d4a39400f83e643d40558209041615d42b389d904fa03d410c805f038a2324462814709660c440df87f30fe223c438d8513054e0a8c1ac8123001e036c06c848e801f003c99241c589fa19e41f8835d095e0914416925f105e417437a842d0f4a109432687610ede0f2c09280bf0862331a0a3c481030502ae4ec8481028e0fc405587eb038902ae0a383f10b420eac46288c907f60fe44ec827d09fa19e4240906321c2060c259831110861a2c17e87f102821c6ca1382a7024603e436d80ab04aa1b3a0a3c9d904fa13f433c81f3028e1bd20f9c9d909021e743f5925f038b060c0dfc4b306221a3a0ccc27d062218520a3d0f50c4e017c27e867909020eac2d090e10a2e051ca39818383e62d9a0a3c5a10cf213f41d590e10b62276487a827d00be14d425983110d1e123c30487f30fe204fc0a088f10e36497c28982a7054623245ad8359024603e429786db0386066405540f581ea34340a389d882fb254c686817d005a268a0bec089127d051e4b285a1035a051c12293b30b7103d64ec84810026114c25f80f5035a051c5b383151e7206fc958813b082e52ba0a3c1ad0b423ca41228bbe81eb25dc4d28d6b131d00de2588036810b134496d405f95ce084c2688ae7095e27640a383f1117a1f9433c83f11066084c25788bd07564b7405f83d9071a408c3ce90f51bd61e943b78c09024a0d7407a808509f613f423687850efa1dfc3c387550da602840c1817d00be071437a827f04360db41a488a50155)))) (q (q (q (ReplayFast.packedGroup 6 0x278c4b88249118105ae3f283f104be05ac45e89d3035a265a12fca0712ba01ac56442499542278c1878970844b067401681fb012a004c0258225147a0924564862115410926044811b12e1089691c859505be00b40ce81fb012a012c1ec803b048a092429e946912da04f43c787930f42175488b85cd126615bc112424984e2239a122c02d033a07ec0098a85098e1232070c0e10555067601681fb033a12f491a94c907c21154276419d833a00b40fd824904be012c31780950b42004c56d8bb928d21f9404482db128e2ae40d693c70cae001c122425f8026012c98087cf097a2b6ca348089157109260ce804b04924c043e784bd15b651a45304249812a0674009804b049248d4a6d8a3d063e51a429e8a211266529c4d54249944624d40a68bb8833b004c0ce87cf1472012c25e8248833b004c025802d033a28e40fd82492992115412f806d11662ab212fc08915bd09268fa8ada833b004c04a84bd156e06744f842458a6a0f020b4c169250d012e0168b0b0096091458e404b8b8e00b458583d9005a2c74585804b04be02541244271823628e2025c04b04bf05040168a93005a02544b084bd25da00ea124c67b1aea00b47108aff15c6258458983ab040a4a748c784e5098205a457885b12111091691a802d2602275404a8aff15c6258458981ad02d506760a6895c8097012c0168a92806b00d40f04169a6de2c2a0a6c30f007504fe1ea8dd109d6139c6e7403d833a00f409f8169027e06740a68a750506436401e930103f6380c361419d829a00f4141813f0bda067415d81372741067609a93a0829b09240a6828300de09d401e813f033a43648a980170489092613a803d029a04fc141842f0c360ce42659203074a09160aa816989da07ea0a6c28305760af40ce861a817b02f4539413f849204fa0a3c2e905ce01fa09fc13f028e0b7c3498169097e0a520a3c13f05060cd433983052616480c19f833d261e18342c882e900fe3a4c0a684da827f04fc3238672827f051c14190d9027e032c122903f0492137466c42498506051c8cd413f850604fc1228283028e436481f816900fe0e54085844e828f083c1248303028e08549c1825591b2056a124c24505be480c81f814702961a4c59f84bf1a9109161748101104505a6141816920a20a0c0b482bb026e4eb20b4c135007a4eb2038c16900e108fe1d584ab07b251840cf422da3ae06f2110d3c31a55087e0aa8294842f232c10b421b93f2299c16d8ba6842f0d14120886d041e4dac40e90d9042e052c4a542179c7e04cc1784213a80a27fc698817105f5082e09993fc830740843d14149982a50b47d6409d8966421200bc13504e6103c04e809708aa0b441d28a57003611540fd8e33026a10ec21984dd0e661a049b18149002e4ff204ec13505a20e94139840f04ea226404b8455013a16ac90685e51756315464a8692813b04d4168809708aa0e941ce8273081e09d444c8159097e0ffc34081550996295c04e8183094a10ec00b86250bcd0826003909883e747b418b41f19dd636ec73641e9a042057a0f2c13d098e1a3c83887eb21ea235a0edc533269614ba0e2c32b153d06a6239894281db338c27640d989fa09f433d83ef0dea0662060c4cd20d900f604b88ca803b03b406c803d2982030400e8aeb160e06a451b401d818203b406c803d298217040ed801d0389076e07680d9005a076c51d82c31635076e06c80c1007a530401685bb03b606a41618af283b703641028097005a290451c83bd119626a20e2c957126206a44af40c181b2231c04b802d11960d14060891d06220c3c4b14183880a0d52076c03d2982170404b854d28a244ec2f6839506ea0f8c014858a803b0d8c00e40d9918e2a34463802d152a025c06c88cb068a03046ec89b881b3231c0168a9501b214d46118a8481b3231c0168a95007a530431f90910b82025c2f68b8d221651dc99c8113170a19bc90782d501b22b74529894301da26ea06cc4bb06ba364424b86c4807b025c1a280d9118e00b401e8a9505aa0bac06081830c7e424426084b303b646840e287eb0bf643d486941db8c7e42442608e0f153d071631f90910982383c25989bb0d66250a0c1cbc5156e26fc55a894701db12e435940d9918e00f431f9091098242e418f8097005a1114465834505aa03043fb80d901da17b429a854d151e148490487ab0bf620f2076c097119600b41a280c105de1114076403d812e00b4465834505de0304222803d01db12fc46a8eab27fa058a01ec03d005a231c04b88cb068a03043fb813d05de18fc26c85ed0cca19842008f1f09da0b240ab80ed1b85030617785c1012e030201ec445005a00f4580863f2122130409e90270ae61cea01ec63f2122130411f85a50d161fac83185a521720c7c04b803d1922232c4d640c19b322e340c180cf07c9025e04b80072171029e06b88b8812f030404b802d097e029c19b814b0389029e053833e838b137c1e440878d02021a0dfc60703e106ee33d8a9883571a0423a411b8646046a0d4c32d0c6d060e1758ed482d7168412241478b1e11c20a1c5c125a5040e33c869481871a0c2c94015802a363a060c275012e030c06082370206057426f8f670d7504460a18336820709d41378aa927e50306053833f04e6030c04b84d904de00b416f88f5266e04d4168846f0182) (ReplayFast.packedGroup 6 0x5a49b788c307b22e9c48790a10b9a13e427a90ed072207820ebd10516160c7c19a89951649073e1b184b315fd05064b0809984c2009c3fd85c7043202640238027028200ec19c84f7039e1c2449c89d5062a0d8a0e7c5c704320264023802702820cdc27b903f021633620a0c33f0b8e4d2406486bd19361f4442c82df085102665858099039e095c0a082e705ee12dc0eb8a3e85ef098452787c916ad0b9e10182610b3a170c1738a4f0b8612dc19383b685cf0c8438282f684af02641898362839f02641a78b0b0c8e19140d281cf061e0c4c4ea82dd05ce33f419081c9032e3da20e7c64501320bcc10c85c704ae4a1451f414181320bcc10182610b3a08642e382dd04ae0c845a082f681330d3c549841d0282073c4ea8363147e1cd43f9909d0132141458c4141869e050421789d4828316dc13083630cea1cd418a87f319160502217c41d0d6a521426d434f800e0d3a04cc5c301320cb451f442d883a19ca215c4cd2091105620a8ada845b46d49b5822c884b1c5417a441f88a201c220ec6470c1e0cd4183814b09b6487220dc14b035102960528f76882f1f9432a41e1831a11aa0c3ce67161104161fc81050605033e06783a103c1017602e829d171e119c4b34107830e041a158c5c10561103e09a840e83b30e9409b807e83a719840e9412183b20482094c6810851004e0098128882b004c44443f580260fd215fc013057d0c0600983008817004c26142578026095a0cbc013032d1016009877a87f7004c73d43f98026256a1fbc0131e3d0526009814887cf004c70143e5802624721efc01323ed0f760098b3e87b7004c33843d3802621da1e8c013120d0f2e009890a8787004c42443c180262eba1ddc01310d10eb60098a768747004c5164379802629921bac01314b10dc60098a9486db004c57943678026275a1b2c01313410d8e0098b2286bf004c56a435980262e421aac01315650d4e00989c68693004c5d2434780262dc219ec013173d0cbe0098b668647004c537430580262802181c013177d0bfe0098a4085f7004c54142f180262b12174c01316f10b9e0098bce85bb004c53f42db80262f5a168c01316190b360098b1a8587004c58f42c180262c9a15ec01317510ab600989b48553004c50e42a3802627da14fc01312550a660098a12852f004c4b142938026263213fc013133509c60098b1484bf004c5e1425980262d8a124c01314a109160098b50847f004c4f2422f802625d2112c013154908460098ae4841b004c31241ff89d23dba0f3c681091107460098c96838f032c2bb841c838b05fc04581d1030103be4dc89d5139602244d440e182be058c07780e08377004c40341a9802612fa0ced09b04b105f60078a0c82d723bc63d414d9fca3fa42748ef2828f0fbc0dd40d589ae03520a1c30b233a052c24a836481c700742e093e102860e8c50582e7028e02943df80e30c8a156a071c2df0cfe42440a684db01c6102c20282a8829b16b410891b305be170433f94c1068e1d4c2c682ad02b5047608e94a68283080c38383bb045d04760d685a3040a0c3c13e87390e6e23c4383871b2076223c9319231054e0e2c0f387ae8237166c11f40858cf20212081cfb11f6610546f740ff8b6a1de42e6402b80560d1c5ca4049809213cc2758dac81ab191c9ea81aa810b0a0419183f72a1602141fb8e60818b04d416940958e560b92025c6410a6100260049290809336a42748da4805b03fc0ad401382820124009869b005a012c389809501aa0de42d581030ffe264c3ca811b01ba26ec9d88e910a6a25ac29680c5151d046e0098a210b9248d456d4103899a43cc92d832b1441035604a804b0026050438987e5096a133408184f501aa149c96540d5828248d406a8d1a8207004c266804b0f2e409490040958096004c0a087130092166c1ec804b002618a401684cd21f2091c40087a1038e14f417f81a9153e071446740498282004c025871300264c04025804901ba025451e40d58096227c00940958092012c00980dd0c52025451c87e506cd012600982df009618a406a84bd0d2215fc2ca80490206130426483bf093a0a141ff811d1559040e314824721f22a7c08188008093035400993010d36012c31488db06f21f9425a804881ab004c980869b0096035451483db1542131431482c12961035606a80130b6a012c31484c507564344229819f153e040e3d088be80d712a403540d580261a6c1e9804a8093346c02485b5152102565188a8480d718a4262810307e217bc13c91ab05aa0aec3b3943680270254035816b0236004c025802d1a1a0354567946903f503560be80950236004c0b58d0d00d6171c02581ff029a03520bec0950236004c0b5817c80d7046c590811b02d6004c0168095246a07ec686819d041a2b3c5cd806b1419083600789f9029a2afa0cec95d001e26120b5c11b002600b49808b610236004c025802d03f62b9ca34918c82370674009804b005a19f404a81fb02d64c042d585c1041a4f1c18f80070d520f042f5853525b2185c08d87e505262574680910f0f3d046e08d895d04e22a7a08dca85044a529c08d89aa844b247c4b6813d04fa0d4a0b5c225033a00b40fd8095075619e4009804b02d6166c1ec82450076126c27f895d061e277a0b5c453075609243f2825f02d651fc83042499542)) (q (ReplayFast.packedGroup 6 0x2a46bd4055800e0cdc00f8ecd007608a467b80b503c6022c0028055061600ec766829b03c608a467b805504b23c4203dc2f713b901560ab81591d4a0acc6e9401f81da02d401d8007063e049c07e80330536078c08d805500f6007c09d9021017e052c1798091000a08a41158081102e1b2c6f687430c960c64056821b098e12b49248cbb19ce055c70a40ad816a00ec07e829b01da046c02a801f017e0bcc09381e320420014019831f000e04ec0a5809101021b2c3a183191bda205c115807b099a494425b8cbb09ba3862048c29f125a246418b89210c6a1d043c59346810303f408d8055003e02fc17980b500760a6c0a581e3024e001c18f825d043a020418c82ad05520a8c3a1874121d218d4269872d0df21bb43ff87d905ca06443ca81b108ce1504328408181fa00ec1158229003e01ec05a829b00aa046c0f180ed000e0c7c0a58091010226dc4d691d90c523f02048c0070222408405a812700760ce44ea82e5012e1cac39684f70dba1bbc08681911392017c5bf81570531020605a803b01fa0a6c02a801f0296001c325808102fa086a040c01f02960244040401f800e098400f40918c5e1a0c07e803b045608a403d80b50536046c09380ed000e0c7c26991a91f8249443cc89670322129c3fe8ce71c321bac0ae90d701161d5409d8111075e27240818f67129a383421183691c09020601d80fd016a0a6c02a89ce80f702d401d80fd0536015408d812701da0ce4906807b003e40840a9815500be060c114829f054212e40c8407ba41a02d401d829b000e03941308337032640840a982f300be08a418b918702c1015619c806f050602fa00fc00706720cdc413805504aa007c0769406803f02d407e8007066e0bcc08d8081015a007c066807a803f02d407e811b000e0cdc1798081015a085486c860f0c0e007c02a87090d06046c05a803b01fa0a6c076920d020604348528dc70e463b0c16489670fca275203dc0b501fa046c003833705e602040568091042a007c02a80050d0603b43848103021a429403d84f70d5e4e7c57a881702ce075a056c03b02b60edc9068229035d0156003833705e6046c05a803b01fa032404580ad01020edc1148cf102b60594906805482371fec4a780ed177602dc5fd81038842348495240018dee1b4c14d82290002028207ec0ed000e0cdc0d187fb1afe107c01e809701fa040c78e8045016a049c01d920d1bb60a744ea811b20ce3d443f2805d0461046e08d8d7e834713dc0d18d7f019240840568ea7003e05940868e50834705b4728903f0237059c753410381da039401280bf256240846bf810309ee043420f410381ca02fc95890211afe068c012809718b605b40ba8e511eaa04542218449041a146a07ec0b70796022c6bf40ed816a00ec0038339043209a413780bf05e6046c00283d1083a049c05b81b301da039413080250852376c14e81f3109a035c3a187450e82394436f86d70dda429408680fd020606447a8807b096a055c279869e81db00ec076829d1bb610a6906841f82da3942076cf1d0d6e02dc09382f3043200ec18b87430e8a1d0439686d70dda0b84081816703220b147538e51207e419c0ab80ec836700ec019829b03c60c5c3a1872d0df21b2c1728161036649b41be864b0a82064c2af8e6f1ef9107601d8d7f05360c5c3a186f902c249b40c98e6f1b090f4601d8ecd05360c5c3a186f902c249b40c98e6f1da50f2e76680bb1a050ede14d83170e861d1437c86d724da028468542a180760a6c37686d30dee0584000926d032602847378d0a835f33bc0b28cf082c30a6c0f181ae820735fc5e68d02817f001c19b40b5867202fc68c8ee107a202d40458d8f02ce3abc9a083391f623b8405f8d19007640840468d8f02ae02dc7d984ef02a637bc0818967054222bc79740bf86723204770800707960f4405a848702c23ec42778fb3017e363c0b394591d5d02d67708fb5016a05d41db43cb86720f2c1e8ce631dc24ba40b290211d5d0f2e19c803b1dc202ec1e881910dda1b4c1e582291e5e07d410c8403a41a2fc21e8c83b241a2bba1e5d28901423abc04183b7a042363a1a1c5910b1216042044327876e0d0c1938884876f0d0c3fd841e83af075c6bd4343868622121a7caf7151600dc4e84343a41a520c85c90c30e2e06a40ae4327a5f20d0a192d40f14710bde9068dd282573b84786812b1e2d0b9e1788303064a0c8a14ccdc51d12398c25b8b8e84ff2a3c14c830f04fd09960cb81fa84c7135c3cd91af0e2d098607292b1066d096625984b913dd095e9e888271c7e534a116d17f230a2b6a0f0c4b7095a2b6a00dc4db003613720ebcdaf09e636aa0c6c3ef0c6613548bc414789fa051a0a0d2f5224d046e3fd808b048102761f884c7289d026620187ca808f011c253830b013202741a44099808e12cc2578258808f050412e8099008e0b742db826304ca0cb4585859b07960f4417983d902360d24882814b07920cd426082db00763b2c21583ed0636096c3a1411b87b2166c179811b066a40d409d81690f1e1d7c3ed809f045a0cea08dc4c707b20f2c16d803b08560fb408d831b031a4cd43a2404782822da43f5902503ae43d40238335161640d409d8aff02d30eac9ad40478282011c5b487f30fd640940eb87f50d8243d43d0875f0b6e098c13285991616) (ReplayFast.packedGroup 6 0x13b40af839b20421f5468f401183f625ec132831300d9003604b81fb0c46115413a800109be02bc0a68dad02e63c2a005c001067d002600080f1067d001e13982750002076419f40058b82088419f40038616052c8aa83c880031fec000800910c602d401d800706720014006801900060cdc008806720ce08cc93740038012000400383390006483419b882300164ac4401815a8017002c00383370296244c78a4003807602d40008863000a003419c8127016e059c0ba8003003e00540ee8dbd0016092a00fcec3202e002e003810b066d000e004800b00064834708400b816a0024000886303ba48346f04003801a05d40b380b7016a049c00480070016371c70c80e71ece25342118e050706007c0c880030de1007e27794591c2900663418681189631a409380b702ce05d40ee8c31199a039c0a89341011a33045f68015005e304c99b8155088e332465484ef248d004609890a51272004200ac29d002a017423284610869005601880df225900360008009001a07d419c8402802300949ce400d816a35ec0938005001200040fa803b043209b411c894f19ba07b46c281dd001a368c4078daf241a34ec14e855900ba4a5c2328094801b02d400081ed1b0a077411c8cdd129e09bc10c8d7b024e00ec0058d3b053a4a5c39580050ab20b941c2837f0c9636e49618da080174834004c00103ea02d401d8339005208641368239006600340b680110ff600244a7805f077207b40f5802f0086277471b8015014e27240058da3003236bc1c89452803304d444c400b805e2cf438086d5001500465fd902122550026019800d02da00a413686bb000208e41378219016a277401d800706721fec4a7870900be07b471b801503ba029c4e48045002236bc6d181dd005e010c1c1842700321b2c004400d805209b435d8033000208e41378219016a27740fa803b000e0ce4625801f19ee1fec017894f0e1235ec04180a10daa1d3436f86e916fe374c01f8f17008a3c340278109001a004477f8383108e0dac0ee851520ee3b4a008ccdb046608ec1f9801106a1013e625842322f60e641338efd07e501161d280c4807f010c0f588051abe3c1c2078f0c8067392c0008029047233bc05d802f04de086405a89dd0076001c3fd80051aaa020c05086d50db21b4c3a386ed032200cc0cd8e5703ba00fa019c001005208ec13686bb0ff61c2411980070066004426e4033816a27747258001005208e467780bb04321fec6aa808301421b4c37681910db21d1c36a8005005e09bc01d8007006600fe365837d05a60cdc179884d1b8a04d41f581a0806707ac0ee8e8f0a4a395a014c7fb016a00a40278e5703ba0114725803319de02ec01789dd007e44b4029937f1d46473474785c707420e547428d530c9e21d2029c70919b2392c68b84f107ce3a2201fc007066e00a40198cef000207d419c8055007e014c7408e8526fe0e44747405599b2034413a8d17078e0f5c8aa8e8880a707d401f879f1d01013e0f68000805300040f680b50052077471b80b5005207740f58f7d18d200040fa80c904ee4e442ec8582805300a405a80011d32013c16281651c6e4084754404f816a000485a828f0672375401481f502da013c0298276809f02cc06480d123b21c2468b84f1009d014e0148043006602d44ee803b014e014c4a7805523b205b402f89c9005e005c3648daf03ae0e449bf83b880ab00a401d8007063e0974498831505f605b40b8924104060672029c275015d00a601980b513ba000419c801f0ff6000405a802903ba07b4769402999ee00bc4a780531e0e010c00080b50076029c6e980291e2e01541c083871dfe3bec1a5839e80ab00bc364828f25b100a67838cf7129e00bc00080b5067214d41c782e30d92457c14783c5002e4e7477d8d2100520d82029c043000207d405a803b067203449bf82771e2e07ac0538dd3002e3c348af839105c500fe1be838d071e01fc74283b9026a2252019c08b1a7e000419c8d14803f218c6894001816a00ec003833901da007c766829b03c600fc02b805b000233dc02a8dd3006601bc72580d7255e344c0728021280d00ce00f8339000e02d4076803f00ae016c0008cf7019a014c01d8ecd053600cc6258f0d02560e341c18f071dfe4cf41a1805920fd01be05a801f0672001c076803f00ae016c0008cf7019a0df4625813100fe040c0fe8f07071e3c5a02ac055003e0ce400380b501da00fc02b805b000233dc0a9808b0e11015600f8339000e02d4076803f00ae016c0008cf7019a014c1be803b1d9a0a6c0199337025a01fc0fe8f1702560e1421f8efe80033b340f1803b053608a4000872b05c20b9432583d105e603743928404807f007c19c805500de0adc1428e6f007e4834689403f803e0ce402a806f050a39bc7698045056e02d476681e300760a6c01980ed126204041148cf7019a00fc0fe839700fe3c1c06383a51af63c3405c88fa807f007c01d833901da01bc14182b71d9a24c41428e6f1da64b2405a81e30536001c18f8f17235a00fc170920d13b900fe0ca87290e561bfc37b81cb06b616ec51582dd007e2a0202ac0b5003e0ce402a83d105e602fa02ac0b5003e3b340f1803b053600cc003822919ee01541e1808b1af60cdc17983190e8602a4365812300f5015602a803b003e3b341148cf70116))) (q (q (ReplayFast.packedGroup 6 0x1a943098113094a4ce42bf80f0814302840fd809322161b0a01fd2fb0302043c0bf4037807e00da052c093014207ec05280b680230d5c0088d42816f109436140a59ece0204a3e4093810251f400e845480ff07ec0f08196807f042401f8d4502ea38f202bc029051624440868f670a22015c05d4037825a0c72014c20f05e608640758029051e4f4478d828300020b2c12b81ed0076009c18b87430dbe002c71f8037011638dc4e4824f1016355201bc20f1e36000410b402980aa00dc04980a5220a050c18f80df0b6201fc31881fb099a1a8c3fe86bf00522b8c8bf836280531ff435f87ff0f2a07ec0149365227a0afa052c09303f6133401b80b703da083c05280af000a06a41ee84dd1ef23e5c1278db08127024c16040ff92262c0c8508ae68127011c88d87f10f2a2c944ec8a43082e2b9a023c4a706160522004c62f04f6195400487dc806f00dc023809301fe052c18583c9094e13045b487f50d8207ec02a83d909ea1f9457340ff808e03fc02a8b0281ff03fc09d8037008e01543b88ae681ff40d4000805501d6090c26e82f4812701545924047806e16640498047063e441481a813b0662298c26984b32195011e0239105206a04ec0e787ef0712298a023c001008e009a049c333006e0ad43fe86bf16d2129c185822c806f00dc02a82c0806f07ec0498131026a03fc81a83db02760c0412387fd21ae00dc56d40ff812604c41ee85b5012604c409a8629063e42ec400875f0b360f6407f803b118616d431490bb0ffe264c2a3854505e6086418d874307b610ac0c783ed04b6047c42783ba826b015416d8349161616d41d584ab033e1e8402383a8826301540a5910506160f2418f84a7098207ec09882db05ba166c1ec8635008e0132098c131065e0bec1ec87e5054a1952098c2470e160912049c05513aa024c15483050262052c1e484c1048e08fa098c09302622752049c9d500aa0bcc10c803b062e1d1436b8135012604fc09c40938b32275402a814b06160f2425384c116d207ec92887f50126279c36087e509e904fe2cc825916d21fcc3f5875f21ea409415a89f90126280c1d58001079e00dc5e880268273441481a825908363f9a09ac05502670ccc418413180aa0aa431485b50546134c868823e825705ac26f812b025b18ac0c2412b89be05ac18e4127958e29c4942898e82474834148411b9c36017a066c05f019a3aaa088c8d30481042601f8177031634f2083c303098e0af2081c3031406263c8fd8bb08203005c8d3405d8bf609e42fa88f68007017400140318b8e00c2002c005000503f62e39348814b02940014035806a000a078c2b10005038e0718002807b00f400140ed8b8e0742073c1c70005007600e800281cb537c00140df8ad2000a06ec4070005035e691800281a7315400140d19daa000a066cb8d000503261358002818b171c1f440bf8b8e13da05dc5c7072500ce01980028173457400140b78d62000a05ac5c7051902ce9dd8002815b100400140a98bba000a053c5c7036d02869d4800281374c0c0014097a13e000a04ad13b0005024626c8002811b171c2ae40838a9a000a040c5c1000501fe2df800280f716b4001406f8aa2000a035c5c70b89017e2f6800280bb00141a0405b88c63a4202cc32d1261015e145828911221f8a02ac33524c20cfc8eb916d22c2240c2eb824c80a704cc0f3404f88c601aa022c4ad03c9010e30781be807f06240834037895605a201ac005213d00ce00293ba805f1a041ee4029874e0842001c00315c1002633a86bf23de1f32001c00300122c82001c00305862c2425b84cd065600a451e4025804a458a014c635244d00260048b1d064e0cd451e802f006200a45484031864e000413194c909ae1e6c8b08157068a0f84069803480530b0c5848327063e00c425b93ab005227b2018c4b703ee215c3b98563237500be0048b1d147a00bc1938335152100be193831f05862c2425b8029005e535c4f9402f961204e41614029864e000446540098942000e54882f30012000c57e90a10585009616a800a804704f401b831104fa159c2b282fd0e7a4fb2005c00b0689007e19381fa803706b406c40198c66218200bc1470ffd0056465800111d9003605888290046076a004c8db030d001e6e8813f1c0e13a46e640058012001c04b81fb000a0004006833307ce39d2004c001038a001c04b81fb000a0004199809b003e1152003c09703f600141378275000217842ed8009000e006c340808f0026483419985fd1fce0f9c07d40078012025c0fd800500020ccc0a64005812e000400284c10412001c1868b32800f00142608209012e00540d4845c800b001404b81fb00024dd400a80170032001c0048a57004a106c1f39021145e419c18e402587fe0004252801f887a03ea00cc019012e07ec00a801700020cfc9ba826f04e609d404d86c3092e28bc901814f1a56501c0f780128033025c0fd8015002e1a04000937508420064009814d061a28ba00cc15504a5005e340800126ea0fe4137888d001a18749068d48802b000419f9375012e07ec0d4800d01e21374271400d84de22342768017018e07a2002c03b04de025c00081fb08aa003433f8209085a004400a84ed0bc622342109337000900561f3817a800b08240098001067e09cc13a81ef000a0abc04b81fb04de) (ReplayFast.packedGroup 6 0x7c003801301d223fc0d2802100aa003435280110bae38fa006c00d0026001c47f80e9004200da00fc007002603a447f81a50042015400f800d006200de3fd80af22c2442c05a82348063004406b8357107e06d41df807e801b004c00380e911fe069401080550b8619142be800100e6003400880a70481007e009800711fe07ec07481a50042015415d82b70c1e03b400f85c3001a029c008401f8026001c15b802103da23fc0fd80e9034a129c026801f050e45849a7803718f203c40008049049e36fa003c02100260b7c14780550cfe191c029801f07fe00c422b85d1035607ec06a94d9089602149a78dc9028a45840ab8279050a0dbc0aa837303aa19d46708cd1007e2094003804101e245b481f856102f201e40ee808d15ea1b2487f8cbb058e1cbc370921f1c160b9407b87f10c9e036c0e0403fa632019c8f48119006e04846968213007e31e404680011b7e21ec523838b0179014e009801503f6015400980a1010202640f0850115122da43f887950ed62a1450f846300ba0fc43178810809b0154050806d01022a3c8b781088043008402690c3064e020402a806101421f94542404d80020084260801300aa014c1ea80652426020405081fb01322a140f0804d16d101964658c4e80a7008426d800100260b7c0298459087210cc23e88cb00c3015404080a103f62a3c04c81e122dd014e02a9213010202840fd8a8508c6018480440218026007c26b806511fe07ec9a787632011004e035801f013e00840098157269e01d426b80531c6101d6035809f0042004c9a78157003e0dea029d2f90015004e035809f00ee135c24b8053000203ec99b801280a701ac029934f003e01d203bc05500a601ac04f80850b6e129c2cd801f00ee2da40fd87f302821e8429a85d304ba09040f680ef28320c443b28a8e8043014c04580af01621fec010409f80d60154042934f003e403425c80f3151501de193915100022f1a035c05500d601dc04f808501561d7c3f9912681570f642cd87db151215244e7409980aa042203bc06b07b2014c9a7807500021fec67940758482009c0f68f75049e36ac05880af0043008403a81bc80d70154042859b069e2b72029c0550d36023c02a8ddf07c9013623190f0809742a498a83748087002c017c13701ea00bc9a68076805f1154026813705da1d5c44c86630cba00bc0d2934d03521a0409780990002010c24b80de8087000417580530d02056c0c0823d09261254204851b0086012c03540998cba198c01781a90d0204bc09b80f5269a02ac04c8d26815704dc01780f50cba198c0d48681025e4d34635404d8cc6197409b802f01ea4d340d48681025e013470b87df082602661f38e2a809b1d5c07e4017802e4c1a017c137005e11ec1ce9395269a1ab402680e901160ee468b85d701c1013609b83fd005f0bac01780cf046d00be05582eb0cc61974026934d1aa24d3456e8bbd005e0e742f3809881570bac02681a500022b740558fe707ba041408b830b0b6a0ba418283c105e213f40c6404d834a4d341ec84550eae2ef4062865d0cc60bac1be8f811c661304065825d201a0f642cd83f9096a013431a8248819738cc1ec8e171aa22edc80884b507ba00bc09485e70fbe049408d40998832046a047c2c1010b0b44042801f011e06949a780cb2011021604781a5010a0d641a3840b06f20f7c1ac83d9269e136c73f8f67021e3afc782816700910216047808505d20dd41aa828106420262042c59b010a0e8c19187bd0f1e1e4c88b85b70bf1021604282f10f7a1e343ba81f70449021631d8084816f0f740d4900c8133081c04c408f811e00c4052c371014a0d8a047c08f016d048e1ee902a81bb0374185411f919600a2086c1a9205604ec46a410b800a232a068c0d100150426050837081e33b3c0ff8f7281db4d3c27040bf8d3a440c31a83ac811f0f64168401f805a0f6401682d10b320154030801f094e023c6eb80ed0d161fac83187c6811f07ec016803111fd007e016805500c2007c05f83ff01aa135c24f813b07b2023a05fc02d00aa01840d280bf03f60b442cc9213247e375a00fc31f003e02fe1ec802c811f375c13e82d101da0be2039c08b02450166005805922da024a02ccf1502b63b2404588a280af0d0402c805502961374039800500b200dc833810900ae470a039d02100b30c242c48581060e0a2c81a868300b2056c0458703021a01cc0474059861248348db870280070c7c001831f021640d490183070516015418f80f100b204cc18a816f021a45ac05f410ba2c20c7c085916d067d042e02a831f021600da084d16d207e02fe05f833a820f0f6c08340f186660cb417d40e18b96009a06fd021006d035e99b8d8a8197084422d836c816f06a41ee934f20190296108808905fd0286050808103f60d34263813d04220fc4254848b21ea1e5c1ec9100814302045988ada812733648b082f4810301545498aff0be22b8a03bc00500bd00fe67483b302e205d4669402d803a07ec02a8005007e00b424b84d70126020433f80030d52002c27680e116ee0332016c03f09ae024c03b802d067d01de00e820d03f619fc35489010ec65262016c03f09ae4be4384803f011600740fd8005012619fc057807700ea1af406580d709da19140ad802d09260aaa01fc08128fa0204052803f0142)) (q (ReplayFast.packedGroup 6 0x89201ac02d0022000400a803d002e0ccc20a83f5009e1eec09e835e804f3a6c0178814802300b4008803f06ce00f40524011805a004400b8001004e00e40a580032562002c41582d5012a16f402188010ffe23c44c980450c6a4f8c0e48034808b0c941244043802e13340608719075900e6013864b002e0044199803907760e8ca7c811d147100e600b8219051e010c39b80388087005c10c828f00861ff48218038808700b44c9871b04f6005c31a83330002133410c828f0e32010c16781c3012a09fc918825e808700b40008017099a0ccc38c86350e361d2c13d864b0cee0b6416b804304e206b4a61882120760a9c1c5841101b6152c98680f880870c3c1b84027802200b40028219051e009c021814b256200ec0058223044e06e47538ecd1a06059c0638d7e8087000400b84cd0666010c3fe9043259e0d7c1d18e910fca089201ac80111e2097c0d683fa80230a5c0168045002e000400885bd099a02fc01a8800808b01141b28017000224c474887e5045d011601480a4806b00b4000807b006a0b34889800505fe148429a805f0166084413883d5096a0f32021c01724b60d8a020c02d007900e601c8370807f00541b3403986ce53e414b4037827a048a018c48107ba0432016c001269e0f6405b802d1f020c2c04784cd201e00ac65b800109da10f468b800b0116058c15c86ac805b00041ec934f005a4834783800b22da3b040ad8167011636aa016c09307ce2d32012c0050216017c94984ec800f001c0834023800e04aa010c007145d007e0038fba803b001c19b401b800e2a5a00cc00709b9005e00382c08027001c4ec400f800e2592006c0070002003400789650052011c2d291270fea1b04009919d01ba181c30785b704a2050492984f48027001c07f400f800e000451784b927562a5a006c001066644f491e4001800e000400c800d07a62c140fd8add02160fc4007801306460c1431a885f09a61ff48794013946e001c00081fb15ba00642588b050216003c03489d08003001c00b802305a2001c02b800100322c1400d85b7008e004c4c7811f001d004e00c83ab160a080c009401b83be0066003800d002e2ad400e802901d6015c000801b00321374121808b19b1006e003800d14b60d6400d8b92803b001c0068b93002e2ad42de8a5b160a0d644be8203077a27bc01e801b87ba49f200bc00d002e2bda00cc10b01a1005e56e921905a100360038b05003e009400680170b4600641918a7114aa216c319801b00a100660038b05001a005c0d68025003e2b7400c8b7b05d200748de4019800e2b74582800d002e06b400f820500320bcc14783f709fa18ec1f780d90fa60c0a00bc0070032007c179800d051e0fdc149898f0c2224c2006c00703f60064012801f05e62c1456e800d021600b4010898f126224dc00b8978805b001c0fd800d02162b74012801f160a0c0c17481010645008600381fb001a042c00c8025003e0bcc189802d14e2295456c86330fd64094010402d800e007c1898b0515ba009401681471ce100b63f894d4801b001c56e8019004a007c58289af140627a41828923001a46f200cc0070062129c00f82f30652009400c80e9005a010c5828add06ba07ec1758037034e0adc74f8337043e4b5c0f84037800e2c142cb851323721e7418181bb204a16d40254031800e00940218294805b006408581fa8033001c012801f05e62c14016830305d20c143198add00320b9c3ff81bb0d4100b6016801f13a209f41888007160a167c03d801f05e62b7408b807d065229ac3f98201101900b600f8007160a165c1688b0f039a2742012c007161e28dc016801f05e60b440038329022e1fbc012402d800e007c1798329081a2b7458282d1005a00dc018885b135e24c408e94f88063007c17982d1005a0fdc0184037800e2c14501898f035a00749674031800e0bcc3088126805b001c168801f05e60ca40fd864307fe0b7c08583b1099e09e40939519126218d493e84a70946127409d84c10921007e00f81fa8057001c26f401f800e2c1454580030616052c1e48add094e4ac41ae802b02160374005882b02060b5404a84c1160a16f416889d11e5224c44c4906d04f6007a015cb0515ba0d740a583c909820c2c2538003005600b403181a723720b42016c007160a0d74081928710021ff447886bf22fe0c1481d82928057015c0008b0515ba0d740a583c906161254340944701d64674303860f005a00ac33393af00ce4fcca6586c4805703ac95892d70222028c045802b0d8a02ec061402da33a183c30380eb288e052c021811503f2199c12092d701161b12012c33701c9008e5128ac705e2045c93e4021800e0ca485e401f8ffe072423f401da0c60662008c07b0152026c04b839526720322004c05f00721c22003c009000e015400e80a48013001c004801d03f50026003801d00aa001c0168009003e2bfc5718a9320e6004200fc007005a0ed4004801f20e60084498808912a90086003800501c5007e5428a1f000e00b4544862f000e00b428080248013001c01681e1004203bc011801f150a287c3f283f10011007e010801f01dd008e571802315250086003802d0769007e1888044802719d42344011800e00140718207013a24c2006c1470e6d001e01d8013000e03a4010800d19b2022c8b0815a801b) (q (ReplayFast.packedGroup 4 0x1425c85a514364942003c02d002a000c01d80070622004a003c02d0016003c008800500361af46958007015e00640a583e300110056002803d003d003e01d8001099a000c00a800f06260c5400d8041002500560168011000a0d04014801c8023000c00080110972005402b80211fcd0056016800b00220004012800305de12e400b8015000a007446a830b041640fc9c78163107e034c0664017805a0bbc00a80910cb602b40e9937a802300b4008864300160bbc04881a907fe005c03780830cca198432f8593010e49d41bb83e708f1005e016801103520ffc00286430016017c05c801707ce442c038802d000a017c0198091003a436414586070556199c067815a802f00b41ff8005002d004601680050352004405c80270056005e252814b003d004600582ef05da00bc0d486610cb600ac016811300021b0c07380230d4a052c00e400780b248340494003806a00440038017000200e401b80030f621e440184037802e0004199803f006e0d4c6fe823e807f005c19983a31bfa092201bc001002e0ccc3d88791000e15c401b4039807200d40088007054600b400b8379066218d400591b105aa1ffc4c993e30386072404a833c807300d40088017000200e41a48adb0546016c1bc403980160b5400b800106c617bc1084037806e) (ReplayFast.packedGroup 1 0x5a0014000834105e60072000c00100222a4c016800f0022000c01e803b13aa0c540064001800e003c0018001005a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30417 : (runProg 6 (evenMask 217) (s30417,get4 s30417 0) p30417).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z709 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z712 := (m.upC 14 0 [15, 10, 46] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z715 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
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
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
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
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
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
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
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
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h23 h38 h39 h58 h64 h78 h80 h87 h91 h94 h96 h102 h103 h106 h112 h114 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s30417 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3884,Z7827,(R u1 Z4 1)⟩,⟨Z1023,(R Z5401 u112 112),Z1023,Z1023⟩,⟨(R u121 Z2123 121),Z6122,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2931 121),Z7150,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z175,Z4418,Z175,Z175⟩,⟨(R u57 Z1248 57),(R Z5507 u91 91),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,(R (R Z6532 u64 64) u128 128),Z2295,Z2295⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z7282 u64 64) u128 128),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u78 Z478 78),Z4708,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1485,(R (R Z5730 u39 39) u103 103),Z1485,Z1485⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6801,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3505,(R Z7474 u80 80),Z3505,Z3505⟩⟩,⟨⟨(R u15 Z720 15),Z5169,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u4 Z1825 4),Z5811,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),Z6965,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3727,Z7635,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4175,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1084,(R (R Z5421 u91 91) u106 106),Z1084,Z1084⟩,⟨(R Z2162 u58 58),(R (R Z6232 u64 64) u128 128),(R Z2162 u58 58),(R Z2162 u58 58)⟩,⟨(R u121 Z2976 121),Z7177,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z249 u14 14),(R (R Z4548 u39 39) u103 103),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1305,(R Z5547 u106 106),Z1305,Z1305⟩,⟨Z2345,Z6634,Z2345,Z2345⟩,⟨(R Z3234 u64 64),(R Z7304 u80 80),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u4 Z557 4),Z5080,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u23 Z1564 23),(R (R Z5749 u39 39) u103 103),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2639,(R (R Z6855 u64 64) u128 128),Z2639,Z2639⟩,⟨Z3574,Z7507,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z849 65),Z5190,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1862 68),Z5833,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 (R u38 Z2759 38) 53),(R (R Z7015 u64 64) u128 128),(R u53 (R u38 Z2759 38) 53),(R u53 (R u38 Z2759 38) 53)⟩,⟨Z3778,Z7707,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4296,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R Z1123 u94 94),(R (R (R Z5462 u39 39) u91 91) u103 103),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2225,(R Z6330 u80 80),Z2225,Z2225⟩,⟨(R u121 Z3027 121),(R Z7196 u80 80),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z351 4),(R Z4581 u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1342,(R (R Z5566 u112 112) u114 114),Z1342,Z1342⟩,⟨Z2401,(R (R Z6688 u64 64) u128 128),Z2401,Z2401⟩,⟨Z3337,(R (R Z7387 u64 64) u128 128),Z3337,Z3337⟩⟩,⟨⟨Z619,(R (R Z5104 u39 39) u103 103),Z619,Z619⟩,⟨(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R (R Z5768 u106 106) u112 112) u114 114),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u94 94) 96) u128 128)⟩,⟨Z2680,Z6906,Z2680,Z2680⟩,⟨Z3599,Z7534,Z3599,Z3599⟩⟩,⟨⟨(R Z916 u114 114),(R Z5333 u112 112),(R Z916 u114 114),(R Z916 u114 114)⟩,⟨(R u38 Z1933 38),(R Z5853 u114 114),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u117 Z2834 117),Z7045,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3826,(R (R (R Z7740 u64 64) u94 94) u128 128),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4352 u91 91),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u23 Z1186 23),(R Z5484 u91 91),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2253,Z6418,Z2253,Z2253⟩,⟨Z3093,Z7245,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z418 65),(R Z4671 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1415 u32 32),(R (R (R Z5713 u39 39) u103 103) u106 106),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2455,Z6740,Z2455,Z2455⟩,⟨Z3417,(R (R (R Z7443 u64 64) u80 80) u128 128),Z3417,Z3417⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),(R (R Z5145 u39 39) u103 103),(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5785 u106 106),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u53 Z2721 53),Z6928,(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3677,(R Z7588 u94 94),Z3677,Z3677⟩⟩,⟨⟨(R u4 Z982 4),(R Z5377 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R (R (R Z2077 u102 102) u103 103) u112 112),(R Z5990 u94 94),(R (R (R Z2077 u102 102) u103 103) u112 112),(R (R (R Z2077 u102 102) u103 103) u112 112)⟩,⟨Z2901,(R (R Z7106 u64 64) u128 128),Z2901,Z2901⟩,⟨Z3861,(R (R Z7786 u64 64) u128 128),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4126,(R (R Z7836 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u53 Z1041 53),(R Z5405 u114 114),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2131 u106 106),Z6140,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2935 121),Z7160,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u1 Z186 1),(R (R Z4524 u39 39) u103 103),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u121 Z1279 121),(R (R Z5534 u39 39) u103 103),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2316,(R Z6562 u94 94),Z2316,Z2316⟩,⟨(R (R Z3180 u58 58) u64 64),(R (R Z7289 u64 64) u128 128),(R (R Z3180 u58 58) u64 64),(R (R Z3180 u58 58) u64 64)⟩⟩,⟨⟨Z517,Z4722,Z517,Z517⟩,⟨(R Z1497 u94 94),(R (R (R Z5734 u39 39) u103 103) u112 112),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6810,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3534,(R Z7479 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R u15 Z724 15),(R Z5173 u112 112),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u4 Z1833 4),Z5815,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),(R Z6982 u94 94),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3733,(R (R (R Z7651 u64 64) u94 94) u128 128),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4188,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1093,(R Z5427 u91 91),Z1093,Z1093⟩,⟨Z2204,Z6274,Z2204,Z2204⟩,⟨(R u57 Z3000 57),Z7182,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u23 (R u15 Z289 15) 23),(R Z4558 u106 106),(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨Z1316,Z5551,Z1316,Z1316⟩,⟨Z2349,(R (R Z6652 u64 64) u128 128),Z2349,Z2349⟩,⟨Z3256,(R (R Z7331 u64 64) u128 128),Z3256,Z3256⟩⟩,⟨⟨(R u4 Z564 4),Z5085,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u23 Z1568 23),(R Z5753 u106 106),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2658,(R (R Z6873 u64 64) u128 128),Z2658,Z2658⟩,⟨Z3581,Z7514,Z3581,Z3581⟩⟩,⟨⟨Z873,(R (R (R Z5316 u39 39) u91 91) u103 103),Z873,Z873⟩,⟨(R u53 (R u38 Z1877 38) 53),Z5837,(R u53 (R u38 Z1877 38) 53),(R u53 (R u38 Z1877 38) 53)⟩,⟨(R u53 (R u38 Z2763 38) 53),Z7024,(R u53 (R u38 Z2763 38) 53),(R u53 (R u38 Z2763 38) 53)⟩,⟨Z3784,Z7720,Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4307,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1127 u94 94),(R (R (R Z5467 u91 91) u106 106) u114 114),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2234,(R (R (R Z6346 u64 64) u80 80) u128 128),Z2234,Z2234⟩,⟨(R u121 Z3039 121),(R Z7200 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4587 u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1355,(R Z5573 u114 114),Z1355,Z1355⟩,⟨Z2407,(R (R Z6700 u64 64) u128 128),Z2407,Z2407⟩,⟨Z3352,(R (R Z7396 u64 64) u128 128),Z3352,Z3352⟩⟩,⟨⟨(R u78 Z634 78),(R Z5108 u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1680,(R (R Z5773 u106 106) u112 112),Z1680,Z1680⟩,⟨Z2689,Z6910,Z2689,Z2689⟩,⟨Z3604,Z7543,Z3604,Z3604⟩⟩,⟨⟨(R u23 Z935 23),Z5339,(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u38 Z1942 38),(R Z5861 u114 114),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨Z2865,(R Z7069 u80 80),Z2865,Z2865⟩,⟨Z3830,(R (R (R Z7747 u64 64) u94 94) u128 128),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4363 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1219 96),(R (R (R Z5488 u91 91) u112 112) u114 114),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2264,(R (R Z6448 u64 64) u128 128),Z2264,Z2264⟩,⟨(R Z3100 u128 128),(R Z7254 u94 94),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4678 u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u96 Z1432 96),(R (R Z5717 u39 39) u103 103),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2461,(R Z6749 u80 80),Z2461,Z2461⟩,⟨Z3425,(R (R (R (R Z7452 u64 64) u80 80) u94 94) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R u15 Z708 15),(R Z5149 u106 106),(R u15 Z708 15),(R u15 Z708 15)⟩,⟨(R Z1787 u39 39),(R Z5789 u112 112),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2726 53),(R Z6935 u80 80),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3708,Z7600,Z3708,Z3708⟩⟩,⟨⟨(R u4 Z989 4),(R Z5383 u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R Z2081 u103 103) u112 112),Z6014,(R (R Z2081 u103 103) u112 112),(R (R Z2081 u103 103) u112 112)⟩,⟨Z2908,Z7123,Z2908,Z2908⟩,⟨Z3868,(R (R Z7795 u64 64) u128 128),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4150 u106 106),(R (R Z7842 u64 64) u128 128),(R u65 Z20 65)⟩,⟨(R u117 Z1059 117),Z5409,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2145,(R (R Z6166 u64 64) u128 128),Z2145,Z2145⟩,⟨(R u121 Z2939 121),(R (R Z7166 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z208 65),(R (R (R Z4532 u39 39) u103 103) u114 114),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1290,(R (R Z5538 u39 39) u103 103),Z1290,Z1290⟩,⟨Z2321,Z6581,Z2321,Z2321⟩,⟨(R Z3205 u128 128),(R Z7295 u80 80),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R Z543 u91 91),Z4728,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1507,(R (R (R Z5739 u39 39) u103 103) u114 114),Z1507,Z1507⟩,⟨(R Z2582 u58 58),Z6824,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3540,(R (R (R Z7485 u64 64) u80 80) u128 128),Z3540,Z3540⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5179 u114 114),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1838 4),(R Z5821 u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2751 117),(R Z6997 u94 94),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3739,Z7675,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z4272 u39 39) u103 103),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1101,(R (R (R (R Z5454 u39 39) u91 91) u103 103) u106 106),Z1101,Z1101⟩,⟨Z2213,(R (R Z6292 u64 64) u128 128),Z2213,Z2213⟩,⟨(R u57 Z3010 57),Z7186,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),(R (R Z4567 u106 106) u114 114),(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1329,Z5556,Z1329,Z1329⟩,⟨Z2354,Z6662,Z2354,Z2354⟩,⟨(R Z3260 u128 128),(R Z7353 u94 94),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R (R Z5091 u39 39) u91 91) u103 103),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u15 Z1572 15),(R Z5759 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2663,Z6884,Z2663,Z2663⟩,⟨Z3586,(R Z7522 u94 94),Z3586,Z3586⟩⟩,⟨⟨Z888,(R (R Z5321 u91 91) u114 114),Z888,Z888⟩,⟨(R u117 Z1914 117),(R (R Z5842 u112 112) u114 114),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2806,Z7031,Z2806,Z2806⟩,⟨Z3792,(R (R Z7726 u64 64) u128 128),Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4316 u91 91),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u23 Z1137 23),(R (R Z5471 u91 91) u106 106),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2238,Z6358,Z2238,Z2238⟩,⟨(R (R Z3073 u58 58) u64 64),(R (R Z7214 u64 64) u128 128),(R (R Z3073 u58 58) u64 64),(R (R Z3073 u58 58) u64 64)⟩⟩,⟨⟨(R u68 Z379 68),Z4634,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1364,Z5582,Z1364,Z1364⟩,⟨(R u15 Z2414 15),(R (R Z6712 u64 64) u128 128),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3359,(R Z7420 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R Z651 u79 79),Z5113,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u65 Z1698 65),(R (R Z5777 u106 106) u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2709,Z6914,Z2709,Z2709⟩,⟨Z3629,(R (R Z7560 u64 64) u128 128),Z3629,Z3629⟩⟩,⟨⟨(R Z967 u91 91),(R (R (R Z5366 u39 39) u103 103) u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u38 Z1949 38),Z5867,(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨Z2882,(R Z7079 u80 80),Z2882,Z2882⟩,⟨Z3839,(R Z7760 u94 94),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4394 u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1224,(R (R Z5493 u91 91) u112 112),Z1224,Z1224⟩,⟨Z2276,Z6477,Z2276,Z2276⟩,⟨(R Z3104 u128 128),Z7261,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z436,(R Z4688 u114 114),Z436,Z436⟩,⟨(R Z1444 u91 91),(R (R Z5722 u39 39) u103 103),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2469,(R (R Z6778 u64 64) u128 128),Z2469,Z2469⟩,⟨Z3472,(R Z7458 u80 80),Z3472,Z3472⟩⟩,⟨⟨(R u15 Z712 15),(R Z5153 u106 106),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1799,Z5794,Z1799,Z1799⟩,⟨(R u53 Z2731 53),(R Z6940 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3716,Z7619,Z3716,Z3716⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5391 u114 114),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u57 Z2089 57),Z6038,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2920 57),(R Z7131 u94 94),(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3876,(R (R Z7807 u64 64) u128 128),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4170,(R (R Z7848 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z1076,Z5414,Z1076,Z1076⟩,⟨Z2154,Z6213,Z2154,Z2154⟩,⟨(R u121 Z2943 121),(R (R Z7171 u64 64) u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4542 u39 39) u103 103),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1296,(R Z5542 u106 106),Z1296,Z1296⟩,⟨Z2334,(R (R Z6598 u64 64) u128 128),Z2334,Z2334⟩,⟨(R Z3209 u94 94),(R Z7299 u80 80),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u4 Z548 4),(R Z5073 u91 91),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1523 u14 14) u32 32),(R (R Z5744 u39 39) u103 103),(R (R Z1523 u14 14) u32 32),(R (R Z1523 u14 14) u32 32)⟩,⟨Z2621,(R (R Z6838 u64 64) u128 128),Z2621,Z2621⟩,⟨Z3563,(R Z7491 u94 94),Z3563,Z3563⟩⟩,⟨⟨Z833,Z5184,Z833,Z833⟩,⟨(R u68 Z1854 68),(R Z5825 u114 114),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2755 53),Z7005,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3762,(R (R Z7684 u64 64) u128 128),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4290 u114 114),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1114,(R (R (R (R Z5458 u39 39) u91 91) u103 103) u114 114),Z1114,Z1114⟩,⟨Z2220,(R (R Z6310 u80 80) u94 94),Z2220,Z2220⟩,⟨(R u57 Z3014 57),(R Z7191 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4574 u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1336 u94 94),Z5562,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u38 Z2362 38),Z6674,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3321,Z7365,Z3321,Z3321⟩⟩,⟨⟨(R Z595 u80 80),(R Z5098 u91 91),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R u96 Z1637 96),(R Z5763 u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2668,Z6898,Z2668,Z2668⟩,⟨Z3594,(R Z7527 u94 94),Z3594,Z3594⟩⟩,⟨⟨Z911,(R (R Z5329 u39 39) u103 103),Z911,Z911⟩,⟨(R u38 Z1926 38),(R Z5848 u112 112),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u53 Z2817 53),(R (R Z7036 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3806,(R Z7736 u94 94),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4342 u91 91) u112 112),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u23 Z1153 23),(R Z5479 u91 91),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2242,(R (R Z6398 u64 64) u128 128),Z2242,Z2242⟩,⟨Z3086,Z7232,Z3086,Z3086⟩⟩,⟨⟨(R u1 Z392 1),(R Z4656 u112 112),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1397,(R (R (R Z5708 u39 39) u103 103) u106 106),Z1397,Z1397⟩,⟨(R (R Z2448 u103 103) u112 112),Z6725,(R (R Z2448 u103 103) u112 112),(R (R Z2448 u103 103) u112 112)⟩,⟨Z3378,(R (R Z7434 u80 80) u94 94),Z3378,Z3378⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z5140 u39 39) u103 103),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u38 Z1718 38),(R Z5781 u106 106),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨(R Z2715 u114 114),Z6921,(R Z2715 u114 114),(R Z2715 u114 114)⟩,⟨Z3647,Z7576,Z3647,Z3647⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z5372 u39 39) u103 103),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u38 Z2044 38),Z5954,(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2892,Z7093,Z2892,Z2892⟩,⟨Z3856,(R (R (R Z7767 u64 64) u94 94) u128 128),Z3856,Z3856⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4404,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1235,(R Z5502 u91 91),Z1235,Z1235⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6494 u94 94),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7269,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z462 u14 14),Z4700,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1470,(R (R (R Z5726 u39 39) u103 103) u114 114),Z1470,Z1470⟩,⟨(R Z2478 u64 64),Z6793,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3491,(R Z7465 u80 80),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z716 15),(R Z5158 u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1815,(R Z5800 u112 112),Z1815,Z1815⟩,⟨(R u117 Z2737 117),(R Z6944 u80 80),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3722,Z7627,Z3722,Z3722⟩⟩,⟨⟨(R u68 Z1012 68),Z5396,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u57 Z2100 57),(R (R Z6098 u64 64) u128 128),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2927 57),Z7142,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3880,(R (R Z7814 u64 64) u128 128),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3885,Z7833,(R u1 Z7 1)⟩,⟨(R u53 (R u23 Z1027 23) 53),(R Z5402 u112 112),(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u121 Z2125 121),Z6126,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2932 121),(R (R Z7151 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z176 1),Z4420,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1268 121),(R Z5508 u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2296,(R Z6533 u94 94),Z2296,Z2296⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7284,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4718,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1487,(R (R Z5731 u39 39) u103 103),Z1487,Z1487⟩,⟨(R u57 (R u53 Z2525 53) 57),(R (R Z6805 u64 64) u128 128),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3527,(R Z7475 u80 80),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z721 15),Z5170,(R u15 Z721 15),(R u15 Z721 15)⟩,⟨(R u4 Z1827 4),Z5812,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),Z6966,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3729,Z7641,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4178,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1087,(R Z5423 u91 91),Z1087,Z1087⟩,⟨Z2189,(R Z6234 u80 80),Z2189,Z2189⟩,⟨(R u121 Z2979 121),(R Z7178 u94 94),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u78 Z262 78),(R (R Z4550 u39 39) u103 103),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1310 u58 58),(R Z5548 u106 106),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2346,Z6638,Z2346,Z2346⟩,⟨(R Z3235 u64 64),(R Z7305 u80 80),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u4 Z560 4),(R Z5081 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u15 Z1565 15),(R (R Z5750 u39 39) u103 103),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨Z2645,Z6860,Z2645,Z2645⟩,⟨Z3575,Z7510,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z851 65),Z5191,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u68 Z1863 68),Z5834,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2760 53),(R (R Z7021 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3780,Z7708,Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4298,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1124 u94 94),(R (R (R Z5463 u39 39) u91 91) u103 103),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2228,(R Z6334 u80 80),Z2228,Z2228⟩,⟨(R u121 Z3028 121),(R Z7197 u80 80),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4582 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1346,(R Z5568 u112 112),Z1346,Z1346⟩,⟨Z2402,Z6694,Z2402,Z2402⟩,⟨Z3339,(R (R Z7391 u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨(R u78 Z631 78),(R Z5105 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R Z5770 u106 106) u112 112),(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2681,(R Z6907 u94 94),Z2681,Z2681⟩,⟨Z3601,Z7536,Z3601,Z3601⟩⟩,⟨⟨Z917,(R Z5334 u114 114),Z917,Z917⟩,⟨(R u38 Z1935 38),(R Z5855 u114 114),(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨(R u117 Z2843 117),Z7050,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3827,(R Z7742 u94 94),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4354 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u23 Z1189 23),(R Z5485 u91 91),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨Z2254,Z6422,Z2254,Z2254⟩,⟨Z3094,(R (R Z7247 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z421 65),(R Z4672 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1419 u32 32),(R (R (R Z5714 u39 39) u103 103) u106 106),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2456,Z6742,Z2456,Z2456⟩,⟨Z3418,(R (R Z7444 u80 80) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u94 94),(R (R Z5146 u39 39) u103 103),(R (R (R u78 Z704 78) u80 80) u94 94),(R (R (R u78 Z704 78) u80 80) u94 94)⟩,⟨(R (R (R Z1763 u102 102) u106 106) u114 114),(R Z5786 u106 106),(R (R (R Z1763 u102 102) u106 106) u114 114),(R (R (R Z1763 u102 102) u106 106) u114 114)⟩,⟨(R u53 Z2722 53),Z6929,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3692,(R Z7589 u94 94),Z3692,Z3692⟩⟩,⟨⟨(R u4 Z984 4),(R Z5378 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R (R (R Z2078 u102 102) u103 103) u112 112),Z6000,(R (R (R Z2078 u102 102) u103 103) u112 112),(R (R (R Z2078 u102 102) u103 103) u112 112)⟩,⟨Z2904,(R (R Z7117 u64 64) u128 128),Z2904,Z2904⟩,⟨Z3862,Z7789,Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4130 u91 91),Z7837,(R u1 Z13 1)⟩,⟨(R u53 Z1043 53),(R Z5406 u114 114),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2138,Z6150,Z2138,Z2138⟩,⟨(R u121 Z2936 121),Z7161,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4526 u39 39) u103 103) u112 112),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u121 Z1280 121),(R (R (R Z5535 u39 39) u103 103) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2318,(R (R (R Z6565 u64 64) u94 94) u128 128),Z2318,Z2318⟩,⟨(R Z3182 u64 64),Z7290,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z523,Z4723,Z523,Z523⟩,⟨(R Z1498 u94 94),(R (R (R Z5735 u39 39) u103 103) u112 112),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2573,(R (R Z6817 u64 64) u128 128),Z2573,Z2573⟩,⟨Z3536,(R Z7480 u80 80),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z725 15),(R Z5174 u112 112),(R u15 Z725 15),(R u15 Z725 15)⟩,⟨(R u4 Z1834 4),(R (R Z5817 u112 112) u114 114),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),Z6986,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3735,(R (R Z7659 u64 64) u128 128),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4254 u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1094,(R Z5428 u91 91),Z1094,Z1094⟩,⟨Z2206,Z6278,Z2206,Z2206⟩,⟨(R u57 Z3001 57),Z7183,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4562 u106 106) u112 112),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1317,(R Z5552 u112 112),Z1317,Z1317⟩,⟨(R u38 Z2350 38),Z6653,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3257,Z7340,Z3257,Z3257⟩⟩,⟨⟨(R u4 Z566 4),Z5086,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u15 Z1569 15),(R (R Z5754 u106 106) u112 112),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2659,Z6878,Z2659,Z2659⟩,⟨Z3582,Z7516,Z3582,Z3582⟩⟩,⟨⟨Z879,(R (R Z5317 u91 91) u106 106),Z879,Z879⟩,⟨(R u53 (R u38 Z1879 38) 53),(R (R Z5838 u112 112) u114 114),(R u53 (R u38 Z1879 38) 53),(R u53 (R u38 Z1879 38) 53)⟩,⟨(R u117 Z2781 117),(R (R Z7026 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3786,(R (R Z7722 u64 64) u128 128),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4310,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1128 u94 94),(R (R Z5468 u91 91) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2235,(R (R (R Z6348 u64 64) u80 80) u128 128),Z2235,Z2235⟩,⟨Z3052,(R (R (R Z7201 u64 64) u80 80) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u68 Z367 68),(R Z4599 u114 114),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1361,(R Z5574 u114 114),Z1361,Z1361⟩,⟨(R u15 Z2408 15),(R (R Z6706 u64 64) u128 128),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨Z3353,(R (R Z7397 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u78 Z635 78),(R Z5109 u114 114),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u65 Z1689 65),(R (R Z5774 u106 106) u114 114),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2691,Z6911,Z2691,Z2691⟩,⟨Z3613,(R (R Z7545 u64 64) u128 128),Z3613,Z3613⟩⟩,⟨⟨Z941,(R (R (R Z5363 u39 39) u103 103) u106 106),Z941,Z941⟩,⟨(R u38 Z1945 38),(R Z5862 u114 114),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨Z2878,(R Z7071 u80 80),Z2878,Z2878⟩,⟨Z3833,(R (R (R Z7753 u64 64) u94 94) u128 128),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4366 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1221,(R (R Z5489 u91 91) u112 112),Z1221,Z1221⟩,⟨Z2266,(R Z6454 u94 94),Z2266,Z2266⟩,⟨(R Z3101 u128 128),(R (R (R Z7256 u64 64) u94 94) u128 128),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4682 u114 114),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u96 Z1433 96),(R (R (R Z5718 u39 39) u103 103) u112 112),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2463,Z6751,Z2463,Z2463⟩,⟨Z3469,(R Z7453 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u15 Z709 15),(R (R Z5150 u106 106) u112 112),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1789,(R Z5790 u114 114),Z1789,Z1789⟩,⟨(R u53 Z2727 53),(R (R Z6936 u80 80) u94 94),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3710,(R (R Z7604 u64 64) u128 128),Z3710,Z3710⟩⟩,⟨⟨(R u4 Z990 4),(R Z5384 u114 114),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R Z2082 u102 102) u112 112),(R (R Z6026 u64 64) u128 128),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨(R Z2909 u128 128),Z7124,(R Z2909 u128 128),(R Z2909 u128 128)⟩,⟨Z3873,Z7803,Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4158,Z7843,(R u65 Z21 65)⟩,⟨(R u117 Z1067 117),Z5410,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2147,(R (R Z6168 u64 64) u128 128),Z2147,Z2147⟩,⟨(R u121 Z2940 121),Z7167,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4536 u39 39) u103 103),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1291,(R (R Z5539 u39 39) u103 103),Z1291,Z1291⟩,⟨Z2322,Z6582,Z2322,Z2322⟩,⟨(R (R Z3206 u94 94) u128 128),(R Z7296 u80 80),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩,⟨⟨(R (R Z544 u79 79) u91 91),Z4730,(R (R Z544 u79 79) u91 91),(R (R Z544 u79 79) u91 91)⟩,⟨Z1509,(R (R (R Z5740 u39 39) u103 103) u114 114),Z1509,Z1509⟩,⟨(R Z2585 u58 58),Z6827,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3543,(R Z7486 u80 80),Z3543,Z3543⟩⟩,⟨⟨Z811,(R Z5181 u114 114),Z811,Z811⟩,⟨(R u68 Z1848 68),(R Z5822 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2752 117),(R Z6998 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3741,(R (R Z7677 u64 64) u128 128),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4274 u106 106),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1103,(R (R (R Z5455 u39 39) u91 91) u103 103),Z1103,Z1103⟩,⟨Z2216,(R Z6294 u80 80),Z2216,Z2216⟩,⟨(R u57 Z3011 57),(R (R Z7187 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z334,(R (R Z4568 u106 106) u114 114),Z334,Z334⟩,⟨Z1330,Z5557,Z1330,Z1330⟩,⟨(R u38 Z2356 38),(R (R Z6669 u64 64) u128 128),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3261 u128 128),(R Z7359 u94 94),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5092 u91 91) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u23 (R u15 Z1573 15) 23),(R Z5760 u106 106),(R u23 (R u15 Z1573 15) 23),(R u23 (R u15 Z1573 15) 23)⟩,⟨Z2665,(R Z6886 u80 80),Z2665,Z2665⟩,⟨Z3589,(R Z7523 u94 94),Z3589,Z3589⟩⟩,⟨⟨Z890,(R Z5323 u91 91),Z890,Z890⟩,⟨(R u117 Z1917 117),(R Z5843 u112 112),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2807 53),(R (R Z7033 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3799,(R (R Z7729 u64 64) u128 128),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R (R Z4326 u39 39) u91 91) u103 103),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u23 Z1146 23),(R (R Z5472 u91 91) u106 106),(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨Z2239,(R Z6362 u94 94),Z2239,Z2239⟩,⟨(R (R Z3074 u58 58) u64 64),(R Z7217 u94 94),(R (R Z3074 u58 58) u64 64),(R (R Z3074 u58 58) u64 64)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4651 u112 112) u114 114),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1367,Z5583,Z1367,Z1367⟩,⟨(R u15 Z2417 15),Z6714,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3373,(R (R (R Z7422 u64 64) u80 80) u128 128),Z3373,Z3373⟩⟩,⟨⟨(R u78 Z683 78),Z5114,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1700 65),(R (R Z5778 u106 106) u114 114),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2710,Z6915,Z2710,Z2710⟩,⟨Z3637,(R (R Z7563 u64 64) u128 128),Z3637,Z3637⟩⟩,⟨⟨(R (R Z968 u87 87) u91 91),(R (R Z5369 u39 39) u103 103),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u38 Z1950 38),Z5868,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R Z2883 u64 64),(R (R (R Z7081 u64 64) u80 80) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3840,(R (R (R Z7762 u64 64) u94 94) u128 128),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4398 u114 114),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u96 Z1226 96),(R (R Z5498 u91 91) u114 114),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2278,Z6486,Z2278,Z2278⟩,⟨Z3105,Z7262,Z3105,Z3105⟩⟩,⟨⟨Z440,(R Z4690 u114 114),Z440,Z440⟩,⟨Z1447,(R (R Z5723 u39 39) u103 103),Z1447,Z1447⟩,⟨Z2472,(R Z6787 u80 80),Z2472,Z2472⟩,⟨Z3477,(R (R (R Z7460 u64 64) u80 80) u128 128),Z3477,Z3477⟩⟩,⟨⟨(R u15 Z713 15),(R Z5154 u106 106),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1805,(R (R Z5796 u112 112) u114 114),Z1805,Z1805⟩,⟨(R u53 Z2732 53),(R Z6941 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3718,Z7620,Z3718,Z3718⟩⟩,⟨⟨(R u68 Z1006 68),Z5393,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u57 Z2091 57),(R Z6042 u80 80),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u57 Z2921 57),(R Z7134 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3877,Z7810,Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4172,(R (R Z7850 u64 64) u128 128),(R u65 Z26 65)⟩,⟨Z1079,Z5416,Z1079,Z1079⟩,⟨(R Z2157 u58 58),Z6218,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R u121 Z2944 121),(R (R Z7172 u64 64) u128 128),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4543 u39 39) u103 103),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1299,(R Z5543 u106 106),Z1299,Z1299⟩,⟨Z2336,(R (R Z6600 u64 64) u128 128),Z2336,Z2336⟩,⟨Z3211,(R Z7301 u80 80),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z551 4),Z5074,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1524 u14 14) u32 32),(R (R Z5745 u39 39) u103 103),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2623,(R Z6843 u94 94),Z2623,Z2623⟩,⟨Z3566,Z7492,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z840 65),Z5185,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1857 68),(R Z5827 u114 114),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 (R u38 Z2756 38) 53),Z7006,(R u53 (R u38 Z2756 38) 53),(R u53 (R u38 Z2756 38) 53)⟩,⟨Z3763,(R (R Z7686 u64 64) u128 128),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4291 u114 114),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1115,(R (R (R Z5459 u39 39) u91 91) u103 103),Z1115,Z1115⟩,⟨Z2221,(R Z6318 u80 80),Z2221,Z2221⟩,⟨(R u57 Z3015 57),(R (R Z7192 u80 80) u94 94),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z345 4),(R Z4578 u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1337 u94 94),Z5563,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u38 Z2365 38),Z6678,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨Z3323,Z7367,Z3323,Z3323⟩⟩,⟨⟨Z599,(R Z5099 u91 91),Z599,Z599⟩,⟨(R u96 (R (R Z1653 u80 80) u94 94) 96),(R Z5764 u106 106),(R u96 (R (R Z1653 u80 80) u94 94) 96),(R u96 (R (R Z1653 u80 80) u94 94) 96)⟩,⟨Z2671,(R (R Z6900 u64 64) u128 128),Z2671,Z2671⟩,⟨Z3595,(R Z7528 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R Z913 u114 114),(R Z5330 u106 106),(R Z913 u114 114),(R Z913 u114 114)⟩,⟨(R u38 Z1928 38),(R Z5849 u112 112),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R Z7038 u80 80),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,⟨Z3808,(R Z7737 u94 94),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R Z4343 u91 91) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u23 Z1155 23),(R (R Z5481 u91 91) u112 112),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2243,(R (R Z6400 u64 64) u128 128),Z2243,Z2243⟩,⟨Z3087,Z7235,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z396 1),(R Z4658 u112 112),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1398,(R (R (R Z5709 u39 39) u103 103) u106 106),Z1398,Z1398⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),Z6728,(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3412,(R Z7438 u80 80),Z3412,Z3412⟩⟩,⟨⟨(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R Z5141 u39 39) u103 103) u112 112),(R (R (R u78 Z699 78) u80 80) u94 94),(R (R (R u78 Z699 78) u80 80) u94 94)⟩,⟨(R u38 Z1724 38),(R Z5782 u106 106),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R Z2716 u114 114),Z6923,(R Z2716 u114 114),(R Z2716 u114 114)⟩,⟨Z3671,(R (R Z7577 u64 64) u128 128),Z3671,Z3671⟩⟩,⟨⟨(R u4 Z976 4),(R Z5374 u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u38 Z2045 38),(R Z5970 u80 80),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2895,(R (R Z7094 u64 64) u128 128),Z2895,Z2895⟩,⟨Z3858,(R (R (R Z7768 u64 64) u94 94) u128 128),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4406,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u57 Z1239 57),(R Z5504 u91 91),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2292 u106 106),Z6517,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7277 u64 64) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z464,Z4702,Z464,Z464⟩,⟨Z1471,(R (R Z5727 u39 39) u103 103),Z1471,Z1471⟩,⟨(R Z2480 u64 64),Z6795,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3493,(R (R (R Z7467 u64 64) u80 80) u128 128),Z3493,Z3493⟩⟩,⟨⟨(R u15 Z717 15),Z5162,(R u15 Z717 15),(R u15 Z717 15)⟩,⟨(R Z1816 u103 103),(R Z5801 u112 112),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u117 Z2738 117),(R (R (R Z6945 u64 64) u80 80) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3724,(R (R Z7631 u64 64) u128 128),Z3724,Z3724⟩⟩,⟨⟨(R u68 Z1013 68),(R (R Z5397 u112 112) u114 114),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u57 Z2102 57),(R (R Z6100 u64 64) u128 128),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2928 57),Z7145,(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3881,(R (R Z7816 u64 64) u128 128),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3886,Z7834,(R u1 Z9 1)⟩,⟨(R u53 Z1032 53),(R Z5403 u114 114),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u121 Z2126 121),(R Z6130 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2933 121),(R (R Z7157 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4516 u39 39) u103 103) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u121 Z1270 121),(R (R (R Z5532 u39 39) u103 103) u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2308,(R Z6546 u94 94),Z2308,Z2308⟩,⟨Z3158,(R (R Z7286 u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z493,Z4720,Z493,Z493⟩,⟨(R Z1495 u94 94),(R (R (R (R Z5732 u39 39) u103 103) u112 112) u114 114),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6808 u94 94),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3530,(R Z7476 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u15 Z722 15),Z5171,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u4 Z1828 4),Z5813,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3730,(R Z7647 u94 94),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4182,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R (R Z5424 u91 91) u112 112),Z1088,Z1088⟩,⟨Z2195,Z6246,Z2195,Z2195⟩,⟨(R (R Z2998 u106 106) u114 114),Z7179,(R (R Z2998 u106 106) u114 114),(R (R Z2998 u106 106) u114 114)⟩⟩,⟨⟨(R u78 Z268 78),(R (R Z4551 u39 39) u103 103),(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1311 u58 58),(R Z5549 u106 106),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2347,Z6646,Z2347,Z2347⟩,⟨Z3237,(R (R (R Z7306 u64 64) u80 80) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u4 Z561 4),(R Z5082 u114 114),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1566,(R (R Z5751 u39 39) u103 103),Z1566,Z1566⟩,⟨Z2646,(R (R Z6862 u64 64) u128 128),Z2646,Z2646⟩,⟨Z3577,(R (R Z7511 u64 64) u128 128),Z3577,Z3577⟩⟩,⟨⟨Z859,Z5192,Z859,Z859⟩,⟨(R u68 Z1864 68),Z5835,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 (R u38 Z2761 38) 53),Z7022,(R u53 (R u38 Z2761 38) 53),(R u53 (R u38 Z2761 38) 53)⟩,⟨Z3782,Z7718,Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4302,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1125,(R (R Z5465 u91 91) u106 106),Z1125,Z1125⟩,⟨Z2230,(R Z6338 u80 80),Z2230,Z2230⟩,⟨(R u121 Z3036 121),(R Z7198 u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4585 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1349,(R Z5570 u112 112),Z1349,Z1349⟩,⟨Z2404,(R (R Z6697 u64 64) u128 128),Z2404,Z2404⟩,⟨Z3341,Z7392,Z3341,Z3341⟩⟩,⟨⟨(R u78 Z632 78),Z5106,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R Z5771 u106 106) u112 112),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1658 u80 80) u94 94) 96) u128 128)⟩,⟨Z2683,Z6908,Z2683,Z2683⟩,⟨Z3602,(R (R Z7538 u64 64) u128 128),Z3602,Z3602⟩⟩,⟨⟨Z919,Z5336,Z919,Z919⟩,⟨(R u38 Z1937 38),(R Z5856 u114 114),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R (R Z2857 u87 87) u103 103),(R (R Z7052 u64 64) u128 128),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,⟨Z3828,(R Z7745 u94 94),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4358 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u23 Z1192 23),(R Z5486 u91 91),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨Z2256,Z6434,Z2256,Z2256⟩,⟨Z3098,(R Z7248 u94 94),Z3098,Z3098⟩⟩,⟨⟨(R u65 Z422 65),(R Z4674 u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1420 u32 32),(R (R (R Z5715 u39 39) u103 103) u106 106),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2458,Z6745,Z2458,Z2458⟩,⟨Z3420,(R (R Z7449 u80 80) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z706 15),(R (R Z5147 u39 39) u103 103),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R (R Z1764 u102 102) u106 106) u114 114),(R Z5787 u106 106),(R (R (R Z1764 u102 102) u106 106) u114 114),(R (R (R Z1764 u102 102) u106 106) u114 114)⟩,⟨(R u53 Z2724 53),(R (R Z6931 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3706,(R (R (R Z7596 u64 64) u94 94) u128 128),Z3706,Z3706⟩⟩,⟨⟨(R u4 Z986 4),(R Z5380 u106 106),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R (R Z2079 u102 102) u103 103),Z6006,(R (R Z2079 u102 102) u103 103),(R (R Z2079 u102 102) u103 103)⟩,⟨(R Z2906 u128 128),Z7120,(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨Z3863,(R (R Z7790 u64 64) u128 128),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4134,(R (R Z7839 u64 64) u128 128),(R u1 Z16 1)⟩,⟨(R u117 Z1056 117),(R Z5407 u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2140,Z6154,Z2140,Z2140⟩,⟨(R u121 Z2937 121),(R (R Z7162 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z206 65),(R (R (R Z4528 u39 39) u103 103) u112 112),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R Z1282 u91 91),(R (R (R Z5536 u39 39) u103 103) u114 114),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2319,(R (R (R Z6566 u64 64) u94 94) u128 128),Z2319,Z2319⟩,⟨(R Z3183 u58 58),(R (R Z7291 u64 64) u128 128),(R Z3183 u58 58),(R Z3183 u58 58)⟩⟩,⟨⟨(R (R Z540 u79 79) u91 91),Z4726,(R (R Z540 u79 79) u91 91),(R (R Z540 u79 79) u91 91)⟩,⟨Z1499,(R (R (R Z5736 u39 39) u103 103) u112 112),Z1499,Z1499⟩,⟨Z2576,Z6818,Z2576,Z2576⟩,⟨Z3538,(R (R (R Z7482 u64 64) u80 80) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u15 Z765 15),(R Z5176 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u4 Z1836 4),(R Z5818 u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),Z6989,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3737,Z7661,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z35,Z4258,Z35,Z35⟩,⟨Z1098,(R Z5429 u91 91),Z1098,Z1098⟩,⟨Z2210,Z6286,Z2210,Z2210⟩,⟨(R u57 Z3002 57),Z7184,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),(R (R Z4564 u106 106) u112 112),(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1322,(R Z5553 u114 114),Z1322,Z1322⟩,⟨Z2351,Z6654,Z2351,Z2351⟩,⟨(R Z3258 u128 128),(R (R Z7342 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z574 68),Z5087,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u23 (R u15 Z1570 15) 23),(R (R Z5755 u106 106) u114 114),(R u23 (R u15 Z1570 15) 23),(R u23 (R u15 Z1570 15) 23)⟩,⟨Z2660,(R (R Z6880 u64 64) u128 128),Z2660,Z2660⟩,⟨Z3583,Z7520,Z3583,Z3583⟩⟩,⟨⟨Z882,(R Z5319 u91 91),Z882,Z882⟩,⟨(R u53 (R u38 Z1881 38) 53),(R (R Z5839 u112 112) u114 114),(R u53 (R u38 Z1881 38) 53),(R u53 (R u38 Z1881 38) 53)⟩,⟨(R u117 Z2783 117),Z7028,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3787,Z7723,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4312,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u23 Z1134 23),(R (R Z5469 u91 91) u106 106),(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2236,Z6350,Z2236,Z2236⟩,⟨Z3060,Z7202,Z3060,Z3060⟩⟩,⟨⟨(R u68 Z372 68),Z4604,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1362,(R Z5575 u114 114),Z1362,Z1362⟩,⟨(R u15 Z2411 15),(R (R Z6708 u64 64) u128 128),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨Z3355,(R (R (R Z7410 u64 64) u80 80) u128 128),Z3355,Z3355⟩⟩,⟨⟨Z644,Z5111,Z644,Z644⟩,⟨(R u65 Z1692 65),(R (R Z5775 u106 106) u114 114),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2697,Z6912,Z2697,Z2697⟩,⟨Z3620,Z7554,Z3620,Z3620⟩⟩,⟨⟨(R (R Z964 u87 87) u91 91),(R (R Z5364 u39 39) u103 103),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u38 Z1946 38),Z5865,(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R Z2880 u64 64),(R Z7076 u80 80),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3835,(R Z7756 u94 94),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4368 u91 91),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u96 Z1222 96),(R (R Z5490 u91 91) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2267,Z6469,Z2267,Z2267⟩,⟨Z3102,Z7257,Z3102,Z3102⟩⟩,⟨⟨(R u65 Z430 65),(R Z4683 u114 114),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 Z1438 96),(R (R (R Z5719 u39 39) u103 103) u114 114),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2465,Z6761,Z2465,Z2465⟩,⟨Z3470,(R Z7456 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z5151 u106 106) u114 114),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R Z1790 u39 39),Z5792,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2728 53),(R Z6937 u80 80),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3712,Z7608,Z3712,Z3712⟩⟩,⟨⟨(R u68 Z999 68),Z5386,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z2083,(R (R Z6028 u64 64) u128 128),Z2083,Z2083⟩,⟨(R Z2910 u128 128),Z7125,(R Z2910 u128 128),(R Z2910 u128 128)⟩,⟨Z3874,Z7805,Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4166 u114 114),(R (R Z7845 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u117 Z1069 117),Z5411,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2149,Z6170,Z2149,Z2149⟩,⟨(R u121 Z2941 121),(R (R Z7169 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4538 u39 39) u103 103),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1293,(R (R Z5540 u39 39) u103 103),Z1293,Z1293⟩,⟨Z2323,Z6585,Z2323,Z2323⟩,⟨(R (R Z3207 u94 94) u128 128),(R (R Z7297 u80 80) u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩,⟨⟨(R (R Z545 u79 79) u91 91),Z4731,(R (R Z545 u79 79) u91 91),(R (R Z545 u79 79) u91 91)⟩,⟨Z1518,(R (R (R Z5741 u39 39) u103 103) u114 114),Z1518,Z1518⟩,⟨Z2613,(R (R Z6828 u64 64) u128 128),Z2613,Z2613⟩,⟨Z3546,(R (R (R Z7487 u64 64) u80 80) u128 128),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z814 1),(R Z5182 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u68 Z1851 68),(R Z5823 u114 114),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2753,(R (R (R Z7000 u64 64) u94 94) u128 128),Z2753,Z2753⟩,⟨Z3756,(R (R Z7681 u64 64) u128 128),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4275 u106 106),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1105,(R (R (R Z5456 u39 39) u91 91) u103 103),Z1105,Z1105⟩,⟨Z2217,(R Z6298 u80 80),Z2217,Z2217⟩,⟨(R u57 Z3012 57),(R Z7189 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4570 u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1334,(R Z5559 u112 112),Z1334,Z1334⟩,⟨(R u38 Z2359 38),(R (R Z6670 u64 64) u128 128),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3263,(R (R (R Z7361 u64 64) u94 94) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u68 Z587 68),(R Z5094 u91 91),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u96 Z1583 96),(R (R Z5761 u106 106) u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2666,Z6888,Z2666,Z2666⟩,⟨Z3591,(R Z7525 u94 94),Z3591,Z3591⟩⟩,⟨⟨Z895,(R Z5325 u91 91),Z895,Z895⟩,⟨(R (R Z1919 u102 102) u103 103),(R Z5845 u112 112),(R (R Z1919 u102 102) u103 103),(R (R Z1919 u102 102) u103 103)⟩,⟨(R u53 Z2808 53),Z7034,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3801,(R (R Z7731 u64 64) u128 128),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R (R Z4328 u39 39) u91 91) u103 103),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u23 Z1147 23),(R (R Z5474 u91 91) u112 112),(R u23 Z1147 23),(R u23 Z1147 23)⟩,⟨Z2240,Z6372,Z2240,Z2240⟩,⟨(R (R Z3075 u58 58) u64 64),Z7222,(R (R Z3075 u58 58) u64 64),(R (R Z3075 u58 58) u64 64)⟩⟩,⟨⟨Z387,(R (R Z4652 u112 112) u114 114),Z387,Z387⟩,⟨Z1394,Z5584,Z1394,Z1394⟩,⟨(R u15 Z2420 15),(R Z6716 u80 80),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3375,(R Z7431 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z685 78),(R (R (R Z5138 u39 39) u103 103) u106 106),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1706,(R Z5779 u106 106),Z1706,Z1706⟩,⟨(R Z2713 u114 114),(R (R Z6916 u64 64) u128 128),(R Z2713 u114 114),(R Z2713 u114 114)⟩,⟨Z3642,(R (R Z7565 u64 64) u128 128),Z3642,Z3642⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R (R Z5370 u39 39) u103 103),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z2030,Z5871,Z2030,Z2030⟩,⟨(R Z2885 u64 64),Z7089,(R Z2885 u64 64),(R Z2885 u64 64)⟩,⟨Z3841,(R Z7763 u94 94),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4400 u114 114),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u96 Z1228 96),(R Z5500 u91 91),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6490 u64 64) u128 128),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z7264 u64 64) u128 128),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z450,(R Z4692 u114 114),Z450,Z450⟩,⟨Z1455,(R (R Z5724 u39 39) u103 103),Z1455,Z1455⟩,⟨(R Z2475 u64 64),(R Z6790 u80 80),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3483,(R Z7461 u80 80),Z3483,Z3483⟩⟩,⟨⟨(R u15 Z714 15),(R Z5155 u106 106),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z1813 u103 103),(R Z5797 u112 112),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2735 53),(R Z6942 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3719,(R (R Z7622 u64 64) u128 128),Z3719,Z3719⟩⟩,⟨⟨(R u68 Z1008 68),Z5394,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u57 Z2093 57),Z6077,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2922 57),(R Z7135 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3878,(R (R Z7811 u64 64) u128 128),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4173,(R (R Z7851 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z1081,Z5417,Z1081,Z1081⟩,⟨(R Z2159 u58 58),Z6226,(R Z2159 u58 58),(R Z2159 u58 58)⟩,⟨(R u121 Z2945 121),(R Z7173 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z225,(R (R Z4546 u39 39) u103 103),Z225,Z225⟩,⟨Z1300,(R (R Z5544 u106 106) u112 112),Z1300,Z1300⟩,⟨Z2342,(R (R Z6626 u64 64) u128 128),Z2342,Z2342⟩,⟨(R Z3232 u64 64),(R Z7302 u80 80),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z5077 u39 39) u103 103),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5747 u39 39) u103 103),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨Z2634,(R (R (R Z6847 u64 64) u94 94) u128 128),Z2634,Z2634⟩,⟨Z3568,(R (R Z7500 u64 64) u128 128),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z843 65),Z5186,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u68 Z1859 68),Z5829,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2757 53),(R (R Z7008 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3775,(R Z7691 u94 94),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4292 u114 114),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1118,(R (R (R Z5460 u39 39) u91 91) u103 103),Z1118,Z1118⟩,⟨Z2222,(R Z6322 u80 80),Z2222,Z2222⟩,⟨Z3024,(R Z7193 u80 80),Z3024,Z3024⟩⟩,⟨⟨(R u4 Z346 4),(R Z4579 u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1339 u94 94),Z5564,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u78 Z2384 78),(R (R Z6685 u64 64) u128 128),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3325,(R (R Z7369 u64 64) u128 128),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z615 15),(R Z5100 u91 91),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R (R u96 (R Z1654 u94 94) 96) u128 128),(R Z5765 u106 106),(R (R u96 (R Z1654 u94 94) 96) u128 128),(R (R u96 (R Z1654 u94 94) 96) u128 128)⟩,⟨Z2677,(R Z6902 u80 80),Z2677,Z2677⟩,⟨Z3596,(R Z7529 u94 94),Z3596,Z3596⟩⟩,⟨⟨(R Z914 u114 114),Z5331,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨(R u38 Z1929 38),(R Z5851 u112 112),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z7040,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,⟨Z3809,(R Z7738 u94 94),Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z4346 u91 91) u114 114),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1182,(R (R Z5482 u91 91) u114 114),Z1182,Z1182⟩,⟨Z2245,(R Z6410 u94 94),Z2245,Z2245⟩,⟨Z3088,(R (R Z7237 u64 64) u128 128),Z3088,Z3088⟩⟩,⟨⟨(R u1 Z405 1),(R Z4660 u112 112),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1403,(R (R (R (R Z5710 u39 39) u103 103) u106 106) u112 112),Z1403,Z1403⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R Z6730 u64 64) u128 128),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3413,(R Z7439 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R Z5142 u39 39) u103 103) u114 114),(R (R (R u78 Z701 78) u80 80) u94 94),(R (R (R u78 Z701 78) u80 80) u94 94)⟩,⟨(R u38 Z1729 38),(R Z5783 u106 106),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2717,Z6924,Z2717,Z2717⟩,⟨Z3674,Z7586,Z3674,Z3674⟩⟩,⟨⟨(R u4 Z978 4),(R (R Z5375 u106 106) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u38 Z2046 38),Z5974,(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2897,Z7098,Z2897,Z2897⟩,⟨Z3859,Z7771,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4410,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u57 Z1242 57),(R Z5505 u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2293 u112 112),Z6526,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7279,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4704,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1472,(R (R Z5728 u39 39) u103 103),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6796 u94 94),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3495,(R Z7468 u80 80),Z3495,Z3495⟩⟩,⟨⟨(R u15 Z718 15),(R Z5165 u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1818,(R Z5805 u114 114),Z1818,Z1818⟩,⟨(R u117 Z2739 117),Z6946,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3725,(R (R Z7632 u64 64) u128 128),Z3725,Z3725⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5398 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2105,(R Z6110 u80 80),Z2105,Z2105⟩,⟨(R (R u57 Z2929 57) u58 58),Z7146,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩,⟨Z3882,(R (R Z7817 u64 64) u128 128),Z3882,Z3882⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R Z3915 u91 91),Z7835,(R u1 Z11 1)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z5404 u114 114),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨(R u121 Z2128 121),Z6134,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2934 121),Z7158,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z181 1),(R (R Z4520 u39 39) u103 103),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u121 Z1271 121),(R (R Z5533 u39 39) u103 103),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2310,(R Z6550 u94 94),Z2310,Z2310⟩,⟨(R (R Z3179 u58 58) u64 64),Z7287,(R (R Z3179 u58 58) u64 64),(R (R Z3179 u58 58) u64 64)⟩⟩,⟨⟨(R u15 Z512 15),Z4721,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1496 u94 94),(R (R (R Z5733 u39 39) u103 103) u112 112),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6809,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3531,(R (R (R Z7478 u64 64) u80 80) u128 128),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z723 15),(R (R Z5172 u112 112) u114 114),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u4 Z1831 4),Z5814,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),(R (R Z6981 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3732,(R Z7650 u94 94),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4186,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1090,(R (R Z5425 u91 91) u114 114),Z1090,Z1090⟩,⟨Z2198,Z6258,Z2198,Z2198⟩,⟨Z2999,Z7180,Z2999,Z2999⟩⟩,⟨⟨(R Z277 u102 102),(R (R Z4552 u39 39) u103 103),(R Z277 u102 102),(R Z277 u102 102)⟩,⟨(R Z1313 u58 58),(R Z5550 u106 106),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2348,(R (R Z6650 u64 64) u128 128),Z2348,Z2348⟩,⟨Z3255,(R (R Z7319 u64 64) u128 128),Z3255,Z3255⟩⟩,⟨⟨(R u4 Z563 4),Z5084,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u23 (R u15 Z1567 15) 23),(R (R Z5752 u39 39) u103 103),(R u23 (R u15 Z1567 15) 23),(R u23 (R u15 Z1567 15) 23)⟩,⟨Z2649,Z6871,Z2649,Z2649⟩,⟨Z3579,(R Z7512 u94 94),Z3579,Z3579⟩⟩,⟨⟨Z864,(R Z5313 u91 91),Z864,Z864⟩,⟨Z1871,Z5836,Z1871,Z1871⟩,⟨(R u53 Z2762 53),Z7023,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3783,Z7719,Z3783,Z3783⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4306,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1126 u94 94),(R (R (R Z5466 u91 91) u106 106) u112 112),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2233,(R Z6342 u80 80),Z2233,Z2233⟩,⟨(R u121 Z3037 121),(R Z7199 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4586 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1350,(R Z5571 u112 112),Z1350,Z1350⟩,⟨(R u15 Z2405 15),(R (R Z6698 u64 64) u128 128),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨Z3351,Z7395,Z3351,Z3351⟩⟩,⟨⟨(R u78 Z633 78),Z5107,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R u1 Z1663 1),(R (R Z5772 u106 106) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2684,Z6909,Z2684,Z2684⟩,⟨Z3603,Z7540,Z3603,Z3603⟩⟩,⟨⟨(R u23 Z928 23),Z5338,(R u23 Z928 23),(R u23 Z928 23)⟩,⟨(R u38 Z1939 38),(R Z5859 u114 114),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨Z2859,(R (R Z7067 u64 64) u128 128),Z2859,Z2859⟩,⟨Z3829,(R Z7746 u94 94),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4362 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1208 u32 32),(R Z5487 u91 91),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2259,(R (R Z6446 u64 64) u128 128),Z2259,Z2259⟩,⟨(R Z3099 u128 128),(R Z7253 u94 94),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4676 u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u96 Z1431 96),(R (R (R Z5716 u39 39) u103 103) u106 106),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2459,(R (R Z6747 u64 64) u128 128),Z2459,Z2459⟩,⟨Z3422,(R (R Z7450 u80 80) u94 94),Z3422,Z3422⟩⟩,⟨⟨(R u15 Z707 15),(R Z5148 u106 106),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1765,(R Z5788 u106 106),Z1765,Z1765⟩,⟨(R u53 Z2725 53),(R Z6933 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3707,Z7597,Z3707,Z3707⟩⟩,⟨⟨(R u4 Z987 4),(R Z5381 u106 106),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R (R Z2080 u102 102) u103 103) u112 112),Z6010,(R (R (R Z2080 u102 102) u103 103) u112 112),(R (R (R Z2080 u102 102) u103 103) u112 112)⟩,⟨(R Z2907 u128 128),Z7122,(R Z2907 u128 128),(R Z2907 u128 128)⟩,⟨Z3866,(R (R Z7793 u64 64) u128 128),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4146 u39 39) u103 103),(R (R Z7841 u64 64) u128 128),(R u1 Z18 1)⟩,⟨(R u117 Z1058 117),Z5408,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2141,Z6162,Z2141,Z2141⟩,⟨(R u121 Z2938 121),Z7164,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z207 65),(R (R (R Z4530 u39 39) u103 103) u114 114),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1288,(R (R Z5537 u39 39) u103 103),Z1288,Z1288⟩,⟨Z2320,(R (R (R Z6568 u64 64) u94 94) u128 128),Z2320,Z2320⟩,⟨(R (R Z3184 u58 58) u64 64),(R (R Z7292 u64 64) u128 128),(R (R Z3184 u58 58) u64 64),(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨(R Z541 u79 79),Z4727,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1505,(R (R (R Z5737 u39 39) u103 103) u112 112),Z1505,Z1505⟩,⟨(R Z2581 u58 58),Z6823,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3539,(R Z7483 u80 80),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z767 15),(R Z5177 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u4 Z1837 4),(R Z5819 u112 112),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2750 117),(R (R Z6991 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3738,(R (R Z7666 u64 64) u128 128),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4270 u39 39) u103 103),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1100,(R Z5430 u91 91),Z1100,Z1100⟩,⟨Z2212,(R (R Z6290 u64 64) u128 128),Z2212,Z2212⟩,⟨(R u57 Z3003 57),Z7185,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),(R (R Z4566 u106 106) u114 114),(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1328,Z5555,Z1328,Z1328⟩,⟨(R u38 Z2353 38),Z6658,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R Z3259 u128 128),(R (R Z7352 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u68 Z580 68),(R Z5088 u91 91),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u23 Z1571 23),(R Z5757 u106 106),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨Z2661,(R (R Z6882 u64 64) u128 128),Z2661,Z2661⟩,⟨Z3585,(R (R Z7521 u64 64) u128 128),Z3585,Z3585⟩⟩,⟨⟨Z885,(R (R Z5320 u91 91) u112 112),Z885,Z885⟩,⟨(R u53 Z1888 53),(R (R Z5841 u112 112) u114 114),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2788 117),(R (R Z7030 u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3789,Z7724,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4314 u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u23 Z1135 23),(R (R Z5470 u91 91) u106 106),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2237,Z6354,Z2237,Z2237⟩,⟨Z3072,(R Z7205 u94 94),Z3072,Z3072⟩⟩,⟨⟨(R u68 Z373 68),(R Z4622 u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1363,(R Z5576 u114 114),Z1363,Z1363⟩,⟨Z2413,(R (R Z6710 u64 64) u128 128),Z2413,Z2413⟩,⟨Z3357,(R Z7417 u80 80),Z3357,Z3357⟩⟩,⟨⟨Z645,Z5112,Z645,Z645⟩,⟨(R u65 Z1694 65),(R (R Z5776 u106 106) u114 114),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2698,Z6913,Z2698,Z2698⟩,⟨Z3621,(R (R Z7556 u64 64) u128 128),Z3621,Z3621⟩⟩,⟨⟨(R Z966 u87 87),(R (R Z5365 u39 39) u103 103),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u38 Z1948 38),Z5866,(R u38 Z1948 38),(R u38 Z1948 38)⟩,⟨(R Z2881 u64 64),(R Z7077 u80 80),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3837,(R (R (R Z7758 u64 64) u94 94) u128 128),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4382 u106 106),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1223 96),(R (R Z5492 u91 91) u112 112),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2268,Z6474,Z2268,Z2268⟩,⟨(R Z3103 u128 128),Z7260,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4686 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1439 96),(R (R Z5721 u39 39) u103 103),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2467,(R (R Z6763 u64 64) u128 128),Z2467,Z2467⟩,⟨Z3471,(R Z7457 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R u15 Z711 15),(R Z5152 u106 106),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1793,Z5793,Z1793,Z1793⟩,⟨(R u53 Z2729 53),(R Z6938 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3713,Z7618,Z3713,Z3713⟩⟩,⟨⟨(R u68 Z1002 68),(R Z5390 u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u57 Z2086 57),Z6034,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2911 u128 128),(R (R Z7127 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩,⟨Z3875,Z7806,Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4168 u114 114),(R (R Z7847 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R Z1070 u87 87),Z5412,(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2151,(R Z6174 u80 80),Z2151,Z2151⟩,⟨(R u121 Z2942 121),Z7170,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4540 u39 39) u103 103),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1294,(R (R Z5541 u39 39) u103 103),Z1294,Z1294⟩,⟨Z2325,(R (R Z6597 u64 64) u128 128),Z2325,Z2325⟩,⟨(R (R Z3208 u94 94) u128 128),(R Z7298 u80 80),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩,⟨⟨Z546,Z4732,Z546,Z546⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R (R Z5742 u39 39) u103 103) u114 114),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2618,Z6831,Z2618,Z2618⟩,⟨Z3550,(R (R (R Z7488 u64 64) u80 80) u128 128),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z817 1),Z5183,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u68 Z1853 68),(R Z5824 u114 114),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2754 53),Z7004,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3758,Z7682,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4286 u112 112),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1108,(R (R (R (R Z5457 u39 39) u91 91) u103 103) u112 112),Z1108,Z1108⟩,⟨Z2219,(R Z6302 u80 80),Z2219,Z2219⟩,⟨(R u57 Z3013 57),(R Z7190 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4572 u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1335 u94 94),(R Z5560 u114 114),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2360,(R (R Z6672 u64 64) u128 128),Z2360,Z2360⟩,⟨Z3317,Z7362,Z3317,Z3317⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5095 u91 91) u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R Z5762 u106 106) u114 114),(R (R (R Z1605 u79 79) u87 87) u91 91),(R (R (R Z1605 u79 79) u87 87) u91 91)⟩,⟨Z2667,Z6893,Z2667,Z2667⟩,⟨Z3593,(R Z7526 u94 94),Z3593,Z3593⟩⟩,⟨⟨Z901,(R Z5326 u91 91),Z901,Z901⟩,⟨(R u38 Z1925 38),(R Z5846 u112 112),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R (R Z7035 u64 64) u128 128),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,⟨Z3803,(R Z7735 u94 94),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4330 u91 91) u106 106),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u23 Z1151 23),(R Z5477 u91 91),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2241,Z6394,Z2241,Z2241⟩,⟨(R Z3076 u58 58),(R (R Z7226 u64 64) u128 128),(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4654 u112 112),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1396,Z5586,Z1396,Z1396⟩,⟨Z2439,Z6718,Z2439,Z2439⟩,⟨Z3376,(R (R (R Z7433 u64 64) u80 80) u128 128),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z5139 u39 39) u103 103),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1712,(R Z5780 u106 106),Z1712,Z1712⟩,⟨(R Z2714 u114 114),(R Z6917 u80 80),(R Z2714 u114 114),(R Z2714 u114 114)⟩,⟨Z3645,Z7567,Z3645,Z3645⟩⟩,⟨⟨Z970,(R (R Z5371 u39 39) u103 103),Z970,Z970⟩,⟨(R u38 Z2042 38),Z5872,(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2891,Z7092,Z2891,Z2891⟩,⟨Z3854,(R (R (R Z7765 u64 64) u94 94) u128 128),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4402,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1231 u87 87),(R Z5501 u91 91),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R (R Z2290 u106 106) u112 112),(R (R Z6492 u64 64) u128 128),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7268,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z461 u14 14),Z4698,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1469,(R (R (R Z5725 u39 39) u103 103) u112 112),Z1469,Z1469⟩,⟨(R Z2477 u64 64),(R (R (R Z6792 u64 64) u80 80) u128 128),(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3489,(R Z7462 u80 80),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z715 15),(R Z5156 u106 106),(R u15 Z715 15),(R u15 Z715 15)⟩,⟨(R Z1814 u103 103),(R Z5798 u112 112),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2736 53),(R Z6943 u80 80),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3721,(R (R Z7626 u64 64) u128 128),Z3721,Z3721⟩⟩,⟨⟨(R u68 Z1010 68),Z5395,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u57 Z2095 57),Z6094,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2926 57),(R (R (R Z7136 u64 64) u94 94) u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3879,Z7812,Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4174,(R (R Z7852 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z1082,(R (R (R Z5420 u39 39) u91 91) u103 103),Z1082,Z1082⟩,⟨(R Z2161 u58 58),(R (R Z6230 u64 64) u128 128),(R Z2161 u58 58),(R Z2161 u58 58)⟩,⟨(R u121 Z2973 121),Z7176,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z228,(R (R Z4547 u39 39) u103 103),Z228,Z228⟩,⟨Z1302,(R (R Z5545 u106 106) u114 114),Z1302,Z1302⟩,⟨Z2344,(R (R Z6628 u64 64) u128 128),Z2344,Z2344⟩,⟨(R Z3233 u64 64),(R Z7303 u80 80),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u4 Z555 4),(R Z5078 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1553,(R (R Z5748 u39 39) u103 103),Z1553,Z1553⟩,⟨Z2635,Z6851,Z2635,Z2635⟩,⟨Z3572,Z7501,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z845 65),Z5189,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1860 68),Z5830,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2758 53),Z7013,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3776,(R (R (R Z7696 u64 64) u94 94) u128 128),Z3776,Z3776⟩⟩⟩,⟨⟨⟨Z88,Z4294,Z88,Z88⟩,⟨Z1121,(R (R (R Z5461 u39 39) u91 91) u103 103),Z1121,Z1121⟩,⟨Z2224,(R Z6326 u80 80),Z2224,Z2224⟩,⟨(R u121 Z3026 121),(R Z7194 u80 80),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4580 u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1340 u94 94),Z5565,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R Z6686 u64 64) u128 128),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3331,Z7385,Z3331,Z3331⟩⟩,⟨⟨Z618,(R Z5101 u91 91),Z618,Z618⟩,⟨(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R Z5766 u106 106),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u94 94) 96) u128 128)⟩,⟨Z2679,Z6904,Z2679,Z2679⟩,⟨Z3598,(R (R (R Z7530 u64 64) u94 94) u128 128),Z3598,Z3598⟩⟩,⟨⟨(R Z915 u114 114),Z5332,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨(R u38 Z1931 38),(R Z5852 u112 112),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u117 Z2833 117),Z7042,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3823,(R Z7739 u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4350 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u23 Z1185 23),(R Z5483 u91 91),(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨Z2248,Z6414,Z2248,Z2248⟩,⟨Z3092,(R Z7238 u94 94),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z415 65),(R Z4670 u112 112),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1404,(R (R (R (R Z5711 u39 39) u103 103) u106 106) u114 114),Z1404,Z1404⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z6736,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3415,(R Z7441 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u94 94),(R (R Z5143 u39 39) u103 103),(R (R (R u78 Z702 78) u80 80) u94 94),(R (R (R u78 Z702 78) u80 80) u94 94)⟩,⟨Z1736,(R Z5784 u106 106),Z1736,Z1736⟩,⟨(R Z2718 u114 114),Z6927,(R Z2718 u114 114),(R Z2718 u114 114)⟩,⟨Z3675,(R (R Z7587 u64 64) u128 128),Z3675,Z3675⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5376 u106 106) u114 114),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z2055 u39 39),Z5982,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2898,Z7099,Z2898,Z2898⟩,⟨Z3860,Z7783,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z4414,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u57 Z1244 57),(R Z5506 u91 91),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2294 u106 106) u112 112),(R (R Z6530 u64 64) u128 128),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7280,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4706,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1473,(R (R Z5729 u39 39) u103 103),Z1473,Z1473⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6800,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3498,(R (R (R Z7473 u64 64) u80 80) u128 128),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z719 15),(R Z5166 u114 114),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨(R u4 Z1822 4),(R Z5806 u114 114),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R (R Z6958 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3726,(R Z7633 u94 94),Z3726,Z3726⟩⟩,⟨⟨(R u68 Z1016 68),(R Z5399 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u121 Z2121 121),Z6114,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2930 121),Z7149,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨Z3883,(R (R Z7826 u64 64) u128 128),Z3883,Z3883⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30417 ok30417)
