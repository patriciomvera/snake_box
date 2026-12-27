import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s17606 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 15234924564) (lf 548875) (lf 548875)) (node (lf 34638710399003) (lf 11811668016) (lf 34638710399003) (lf 34638710399003)) (lf 108203214782563847118798918) (lf 3244369)) (node (node (lf 14026940559) (lf 1044959921408114758) (lf 14026940559) (lf 14026940559)) (lf 5436416069) (lf 893005) (lf 1294366)) (node (node (lf 34636831121423) (lf 990888684574605326) (lf 34636831121423) (lf 34636831121423)) (lf 53331750412365) (lf 16712114405) (lf 139654620758136)) (node (node (lf 12550758563) (lf 1044919782925123610) (lf 12550758563) (lf 12550758563)) (lf 123709622509721) (lf 140204511772894) (lf 131955086458956))) (node (node (node (lf 1646761) (lf 15234220064) (lf 1646761) (lf 1646761)) (node (lf 16912982202) (lf 1044936275599540280) (lf 16912982202) (lf 16912982202)) (lf 108807751488355205487591464) (lf 3391845)) (node (node (lf 7748434236364146507923) (lf 16846094424) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 13893214411) (lf 7449731119) (lf 1523770)) (node (node (lf 2617548835) (lf 738671706910261268) (lf 2617548835) (lf 2617548835)) (lf 123709085556881) (lf 17114783975) (lf 131951999451166)) (node (node (lf 91277957943850287122169870) (lf 120958627545120) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 16913244364) (lf 3244303) (lf 131956697071716))) (node (node (node (lf 1155085) (lf 1022431475763118118) (lf 1155085) (lf 1155085)) (node (lf 12617973936) (lf 120960238354494) (lf 12617973936) (lf 12617973936)) (lf 909421) (lf 3457393)) (node (node (lf 1677910037) (lf 90169349013516) (lf 1677910037) (lf 1677910037)) (lf 130306960662733) (lf 13577312605488510795824) (lf 131955220676686)) (node (node (lf 95668787273890) (lf 14899380244) (lf 95668787273890) (lf 95668787273890)) (lf 1761367) (lf 1121531563521933496) (lf 112161863598126)) (node (node (lf 11216124826914795094032) (lf 747687702258040868) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1144036915261587614) (lf 3440941) (lf 9372026979807314968678))) (node (node (node (lf 927837190414786698) (lf 15235219512) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 1630279) (lf 127557308317776) (lf 1630279) (lf 1630279)) (lf 1958091) (lf 3391869)) (node (node (lf 972878684850667668) (lf 675618013592076302) (lf 972878684850667668) (lf 972878684850667668)) (lf 12322920480632667160590) (lf 2056437) (lf 2080894)) (node (node (lf 11879653543) (lf 1044917583901868054) (lf 11879653543) (lf 11879653543)) (lf 135804653068439) (lf 139104664527069) (lf 117660227125306)) (node (node (lf 4228325415) (lf 96768163708966) (lf 4228325415) (lf 4228325415)) (lf 1876195) (lf 3350935) (lf 1044959917515800588)))) (node (node (node (node (lf 1597579) (lf 1022435872735952918) (lf 1597579) (lf 1597579)) (node (lf 103916399583387) (lf 990906279042613296) (lf 103916399583387) (lf 103916399583387)) (lf 9076870068535266394310) (lf 3178841)) (node (node (lf 936845489248256140) (lf 120960238510160) (lf 936845489248256140) (lf 936845489248256140)) (lf 7047159881) (lf 16980484325) (lf 131951999451166)) (node (node (lf 34636696838159) (lf 120955809021966) (lf 34636696838159) (lf 34636696838159)) (lf 101553310987325458780586000) (lf 8121147495) (lf 8855220868584682405918)) (node (node (lf 4093992973) (lf 14765211674) (lf 4093992973) (lf 4093992973)) (lf 136904298930329) (lf 3514795) (lf 131955220676686))) (node (node (node (lf 1812045835) (lf 2056224) (lf 1812045835) (lf 1812045835)) (node (lf 34638576082975) (lf 12616974396) (lf 34638576082975) (lf 34638576082975)) (lf 136905372803303) (lf 3359079)) (node (node (lf 1245333) (lf 1859806) (lf 1245333) (lf 1245333)) (lf 13893197963) (lf 16175194287) (lf 136351925076026)) (node (node (lf 12013854883) (lf 96766955749396) (lf 12013854883) (lf 12013854883)) (lf 8855446076609906966728) (lf 66527500640313) (lf 9371954882630858309662)) (node (node (lf 97318524477583) (lf 127550328651808) (lf 97318524477583) (lf 97318524477583)) (lf 123710025162911) (lf 3277079) (lf 131956831289446))) (node (node (node (lf 13691363466) (lf 15235072038) (lf 13691363466) (lf 13691363466)) (node (lf 14161584323) (lf 1802302) (lf 14161584323) (lf 14161584323)) (lf 909411) (lf 3391859)) (node (node (lf 2214797333) (lf 103363488743436) (lf 2214797333) (lf 2214797333)) (lf 121509793800333) (lf 132507057660081) (lf 125358687682646)) (node (node (lf 126455515504802) (lf 8559982887014198624278) (lf 126455515504802) (lf 126455515504802)) (lf 12618104419007622332438) (lf 1121530463204868280) (lf 139649654702126)) (node (node (lf 16174686377) (lf 990895283120865316) (lf 16174686377) (lf 16174686377)) (lf 193520556769312) (lf 3309873) (lf 1022395190134030348))) (node (node (node (lf 1140973581) (lf 12617277500) (lf 1140973581) (lf 1140973581)) (node (lf 12027736550504451858498) (lf 15571058792) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 2056395) (lf 3506557)) (node (node (lf 102815008776331) (lf 693632412101591054) (lf 102815008776331) (lf 102815008776331)) (lf 114912858267791) (lf 2056439) (lf 126459138850916)) (node (node (lf 12416524453) (lf 990910675344359446) (lf 12416524453) (lf 12416524453)) (lf 9076798002144061472918) (lf 1139548161054703804) (lf 138550948364346)) (node (node (lf 1396180759832100902) (lf 120957419634726) (lf 1396180759832100902) (lf 1396180759832100902)) (lf 1876069) (lf 3293509) (lf 1044959917650018318)))) (node (node (node (node (lf 106663500726410) (lf 1022407285701640218) (lf 106663500726410) (lf 106663500726410)) (node (lf 9224218816401005428890) (lf 14765391920) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 1908841) (lf 3318163)) (node (node (lf 5570224147) (lf 13959454800) (lf 5570224147) (lf 5570224147)) (lf 15638012103) (lf 8523751535) (lf 1425454)) (node (node (lf 87421510402190) (lf 14765113358) (lf 87421510402190) (lf 87421510402190)) (lf 123709085573325) (lf 8523800663) (lf 8855274911780210950174)) (node (node (lf 4093943821) (lf 120957285204000) (lf 4093943821) (lf 4093943821)) (lf 1117012018962432152) (lf 3227913) (lf 126458199326806))) (node (node (node (lf 11476770955) (lf 124805576114212) (lf 11476770955) (lf 11476770955)) (node (lf 8523341871) (lf 114361826410556) (lf 8523341871) (lf 8523341871)) (lf 136905372803273) (lf 3309929)) (node (node (lf 118207768879251) (lf 6493893502061884063756) (lf 118207768879251) (lf 118207768879251)) (lf 12249124497688531386436) (lf 17114718415) (lf 1671244)) (node (node (lf 11275640994) (lf 882786895388983316) (lf 11275640994) (lf 11275640994)) (lf 8855446076609906933904) (lf 136905775456473) (lf 9150620975343705309214)) (node (node (lf 1071953480082866342) (lf 120960238354464) (lf 1071953480082866342) (lf 1071953480082866342)) (lf 140202699579599) (lf 3178785) (lf 8486529217773582450784))) (node (node (node (lf 9961448981879765196810) (lf 15235153968) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 11953940561512800755778) (lf 8560181070686570725444) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 109412288176133264657432618) (lf 3375481)) (node (node (lf 5972959257) (lf 108861046964236) (lf 5972959257) (lf 5972959257)) (lf 8707800064226900869260) (lf 8892402629997261095088) (lf 138552827412566)) (node (node (lf 3825541159) (lf 120956345647126) (lf 3825541159) (lf 3825541159)) (lf 122610110881991) (lf 2072827) (lf 9371981913024715604014)) (node (node (lf 12550824083) (lf 122056797044772) (lf 12550824083) (lf 12550824083)) (lf 123709890961617) (lf 3408183) (lf 1022407284762116108))) (node (node (node (lf 2214731789) (lf 124808529051710) (lf 2214731789) (lf 2214731789)) (lf 1035945575462789314) (lf 1941613) (lf 3441023)) (node (node (lf 102264984453258) (lf 78069486583822) (lf 102264984453258) (lf 102264984453258)) (lf 131406606491791) (lf 2056419) (lf 131956831289446)) (node (node (lf 15637881001) (lf 14899396630) (lf 15637881001) (lf 15637881001)) (lf 8120901719) (lf 2089087) (lf 9372062984415078187066)) (node (node (lf 466969) (lf 114360350015526) (lf 466969) (lf 466969)) (lf 13134568224772871192612) (lf 3260743) (lf 124804502126612)))) (node (node (node (node (lf 1384593) (lf 1044959918455324698) (lf 1384593) (lf 1384593)) (node (lf 8389107771) (lf 103366441533496) (lf 8389107771) (lf 8389107771)) (lf 62129454243913) (lf 3473761)) (node (node (lf 12013723795) (lf 124809469689944) (lf 12013723795) (lf 12013723795)) (lf 14564335817) (lf 7449927759) (lf 139649654702126)) (node (node (lf 1297054836638023696) (lf 675621310113693716) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 123709085573265) (lf 974935) (lf 9150512888952648220702)) (node (node (lf 26941189316623) (lf 11140382752) (lf 26941189316623) (lf 26941189316623)) (lf 138553499295948) (lf 3195149) (lf 9298167937122211463254))) (node (node (node (lf 13624270987) (lf 1044959919126413348) (lf 13624270987) (lf 13624270987)) (node (lf 12617973936) (lf 127555966140476) (lf 12617973936) (lf 12617973936)) (lf 8855486620552901755048) (lf 3285391)) (node (node (lf 117657945956498) (lf 792710503452639244) (lf 117657945956498) (lf 117657945956498)) (lf 121509793849541) (lf 62129856913457) (lf 139651667968076)) (node (node (lf 15302197413) (lf 9932619796) (lf 15302197413) (lf 15302197413)) (lf 5973368901) (lf 136905641238713) (lf 8855274920576303972398)) (node (node (lf 1071952929991475342) (lf 127558113624096) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 1144037465621446862) (lf 3162407) (lf 9371981942711529554020))) (node (node (node (lf 113811198713999) (lf 1022431476971077688) (lf 113811198713999) (lf 113811198713999)) (node (lf 1026932878649893058) (lf 14765572166) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 1941707) (lf 3473785)) (node (node (lf 14563877015) (lf 14899314700) (lf 14563877015) (lf 14563877015)) (lf 1695823) (lf 974947) (lf 1884262)) (node (node (lf 3825606697) (lf 91269531746326) (lf 3825606697) (lf 3825606697)) (lf 135804250415255) (lf 208915598884972) (lf 112162668904506)) (node (node (lf 3825508373) (lf 14765293604) (lf 3825508373) (lf 3825508373)) (lf 123709958062288) (lf 3391803) (lf 1022425976460066828))) (node (node (node (lf 5436088337) (lf 15235317828) (lf 5436088337) (lf 5436088337)) (lf 4899528773) (lf 925805) (lf 102265185058846)) (node (node (lf 18144022454287) (lf 9529720846) (lf 18144022454287) (lf 18144022454287)) (lf 8781650092566125297806) (lf 1859763) (lf 136355548954736)) (node (node (lf 3959808043) (lf 122056125710362) (lf 3959808043) (lf 3959808043)) (lf 8120901657) (lf 1720444884832075838) (lf 8855365009061525962828)) (node (node (lf 16711622825) (lf 127554489745446) (lf 16711622825) (lf 16711622825)) (lf 9003056068993060733092) (lf 3440975) (lf 124804502372372))))) (node (node (node (node (node (lf 548899) (lf 16845537300) (lf 548899) (lf 548899)) (node (lf 11585104751533025091626) (lf 990899681972748336) (lf 11585104751533025091626) (lf 11585104751533025091626)) (lf 108203214782563847118798886) (lf 3342673)) (node (node (lf 11879456909) (lf 15235334214) (lf 11879456909) (lf 11879456909)) (lf 7047028805) (lf 16175177957) (lf 123155906297886)) (node (node (lf 17044242358287) (lf 96766553096206) (lf 17044242358287) (lf 17044242358287)) (lf 62127843434573) (lf 16980549861) (lf 139654889193596)) (node (node (lf 12550758539) (lf 10335272986) (lf 12550758539) (lf 12550758539)) (lf 136903762043081) (lf 140204511707358) (lf 139651667968076))) (node (node (node (lf 109962438312080) (lf 124809065988128) (lf 109962438312080) (lf 109962438312080)) (node (lf 4228341807) (lf 12348538936) (lf 4228341807) (lf 4228341807)) (lf 108807751488355205353373736) (lf 3424613)) (node (node (lf 10201768082) (lf 1802339) (lf 10201768082) (lf 10201768082)) (lf 13758980291) (lf 16175194343) (lf 123157785346106)) (node (node (lf 11208532131) (lf 990882087907393556) (lf 11208532131) (lf 11208532131)) (lf 132505178579089) (lf 17114783959) (lf 136350046027806)) (node (node (lf 91277957943849737030778894) (lf 1044936275599491104) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 138553499295948) (lf 3162391) (lf 136354743648356))) (node (node (node (lf 1207006482650996746) (lf 1022435873809694758) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 4765294659) (lf 13959299134) (lf 4765294659) (lf 4765294659)) (lf 893027) (lf 3482023)) (node (node (lf 2214797335) (lf 7674638245168773726220) (lf 2214797335) (lf 2214797335)) (lf 121510062301325) (lf 132507192074417) (lf 136353267253326)) (node (node (lf 1035923583082487970) (lf 127553281785876) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 48934106587207) (lf 1121531563521802424) (lf 113261375242286)) (node (node (lf 11879702697) (lf 792723698531827748) (lf 11879702697) (lf 11879702697)) (lf 1843297) (lf 3457325) (lf 9372063008604333998182))) (node (node (node (lf 927837191354318991) (lf 16845832248) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 56630687948871) (lf 14765719640) (lf 56630687948871) (lf 56630687948871)) (lf 1958059) (lf 3416479)) (node (node (lf 1269787) (lf 990874390923231246) (lf 1269787) (lf 1269787)) (lf 114912858300559) (lf 2007267) (lf 125359358771296)) (node (node (lf 12416524455) (lf 10066837526) (lf 12416524455) (lf 12416524455)) (lf 9076798002144061571270) (lf 139104664395965) (lf 126456320278586)) (node (node (lf 4228325399) (lf 101166210285606) (lf 4228325399) (lf 4228325399)) (lf 1892579) (lf 3547567) (lf 15234859020)))) (node (node (node (node (lf 1335443) (lf 1044959918186889238) (lf 1335443) (lf 1335443)) (node (lf 1126003273486450858) (lf 114361021104176) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 9076870068535266394278) (lf 3227993)) (node (node (lf 1543675923) (lf 124809335406672) (lf 1543675923) (lf 1543675923)) (lf 13490512069) (lf 15906676941) (lf 136350046027806)) (node (node (lf 122606218076311) (lf 9529966606) (lf 122606218076311) (lf 122606218076311)) (lf 101553901283135817486237712) (lf 8121147479) (lf 9150368773764572102686)) (node (node (lf 4094042149) (lf 14899429402) (lf 4094042149) (lf 4094042149)) (lf 1117015867454570696) (lf 3383707) (lf 136353267253326))) (node (node (node (lf 1812062219) (lf 1022408385884373028) (lf 1812062219) (lf 1812062219)) (node (lf 69823216705583) (lf 107764756545596) (lf 69823216705583) (lf 69823216705583)) (lf 136904835915977) (lf 3424615)) (node (node (lf 1237015) (lf 2056414) (lf 1237015) (lf 1237015)) (lf 1679437) (lf 17114718439) (lf 138550948364346)) (node (node (lf 8338730055520019054755) (lf 990893083023835156) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8265082710607389065360) (lf 1693419988264484952) (lf 8486529181489698734110)) (node (node (lf 131403519221903) (lf 507936) (lf 131403519221903) (lf 131403519221903)) (lf 140202833862863) (lf 3326231) (lf 136354877866086))) (node (node (node (lf 13691388045) (lf 16845684774) (lf 13691388045) (lf 13691388045)) (node (lf 8338874188302428700867) (lf 127558247841854) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 909355) (lf 3424627)) (node (node (lf 3825410069) (lf 120955674804236) (lf 3825410069) (lf 3825410069)) (lf 130306960629901) (lf 132506789224625) (lf 126458199326806)) (node (node (lf 1384489) (lf 84672461881366) (lf 1384489) (lf 1384489)) (lf 122610110882003) (lf 1024123) (lf 9298185929530488422446)) (node (node (lf 16174686353) (lf 103365099356196) (lf 16174686353) (lf 16174686353)) (lf 123710025212121) (lf 3375413) (lf 1022398488668962828))) (node (node (node (lf 2214731791) (lf 15235252284) (lf 2214731791) (lf 2214731791)) (node (lf 127008023109831) (lf 15571075176) (lf 127008023109831) (lf 127008023109831)) (lf 2056363) (lf 3359103)) (node (node (lf 86871821664394) (lf 990876589946519566) (lf 86871821664394) (lf 86871821664394)) (lf 122609573945487) (lf 2023651) (lf 131956697071716)) (node (node (lf 15637749925) (lf 118757322850326) (lf 15637749925) (lf 15637749925)) (lf 9076798001593970114710) (lf 1139548161054572732) (lf 139650460008506)) (node (node (lf 1396180759831953430) (lf 1044926379994890278) (lf 1396180759831953430) (lf 1396180759831953430)) (lf 57731139018789) (lf 3342661) (lf 15234875406)))) (node (node (node (node (lf 598033) (lf 1022418280818081818) (lf 598033) (lf 598033)) (node (lf 1126002723126591642) (lf 14899609648) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 62129454243941) (lf 3375457)) (node (node (lf 10134659219) (lf 15235416144) (lf 10134659219) (lf 10134659219)) (lf 14027399365) (lf 7584211023) (lf 126455514972206)) (node (node (lf 122056462254230) (lf 1044957168870948878) (lf 122056462254230) (lf 122056462254230)) (lf 132505178595533) (lf 1040503) (lf 9371783745845017919518)) (node (node (lf 11068532865974057386020) (lf 828753594659684384) (lf 11068532865974057386020) (lf 11068532865974057386020)) (lf 9150593986187843141784) (lf 3260681) (lf 131955757547606))) (node (node (node (lf 13624254603) (lf 1022431475628900388) (lf 13624254603) (lf 13624254603)) (node (lf 8523341855) (lf 118759872987196) (lf 8523341855) (lf 8523341855)) (lf 136905372803241) (lf 3359083)) (node (node (lf 118208171548823) (lf 78074720927756) (lf 118208171548823) (lf 118208171548823)) (lf 12249124497688531386380) (lf 17114718383) (lf 123158993305676)) (node (node (lf 125355601207458) (lf 120956211675156) (lf 125355601207458) (lf 125355601207458)) (lf 8855446076609772716176) (lf 136905775456441) (lf 9372062969021915398174)) (node (node (lf 8781442908838841073806) (lf 13959299104) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 122609976598687) (lf 3211553) (lf 9371972933313251541088))) (node (node (node (lf 9961593097067841052682) (lf 1022420481854636088) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 112713432342723) (lf 8560226106682844512324) (lf 112713432342723) (lf 112713432342723)) (lf 1958125) (lf 3408249)) (node (node (lf 5973155865) (lf 114358605185036) (lf 5973155865) (lf 5973155865)) (lf 8707854109071898132620) (lf 1085498367919390896) (lf 139652339056726)) (node (node (lf 7046766631) (lf 122055857274902) (lf 7046766631) (lf 7046766631)) (lf 135804653084887) (lf 2089211) (lf 9372026949020989390894)) (node (node (lf 102266595197074) (lf 1044925280483262500) (lf 102266595197074) (lf 102266595197074)) (lf 1013431976714764496) (lf 3424567) (lf 1022408384273760268))) (node (node (node (lf 3288473613) (lf 1859646) (lf 3288473613) (lf 3288473613)) (lf 1035945575865450695) (lf 7584194661) (lf 3473791)) (node (node (lf 837756402512576650) (lf 120955808776206) (lf 837756402512576650) (lf 837756402512576650)) (lf 8781650092566125297862) (lf 2056403) (lf 136354877866086)) (node (node (lf 1400875) (lf 127553416003606) (lf 1400875) (lf 1400875)) (lf 66526963769431) (lf 1720444884832141422) (lf 9372080998813587701818)) (node (node (lf 991289) (lf 118758396592166) (lf 991289) (lf 991289)) (lf 9003074085041039229124) (lf 3342663) (lf 1022407285298987028)))) (node (node (node (node (lf 1646737) (lf 124805575901216) (lf 1646737) (lf 1646737)) (node (lf 8389107771) (lf 882806686598283320) (lf 8389107771) (lf 8389107771)) (lf 66528037642341) (lf 3490145)) (node (node (lf 14161207443) (lf 1044959922616074328) (lf 14161207443) (lf 14161207443)) (lf 15638077641) (lf 7449927727) (lf 112162668904506)) (node (node (lf 10625756950164884619280) (lf 6789077440436839301140) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 123709085556937) (lf 17114800375) (lf 9298086841542593069086)) (node (node (lf 34637904994319) (lf 936845484885409824) (lf 34637904994319) (lf 34637904994319)) (lf 15034196172) (lf 3244301) (lf 9150621006130030886998))) (node (node (node (lf 11476885643) (lf 11006664740) (lf 11476885643) (lf 11476885643)) (node (lf 1540280) (lf 120959432949822) (lf 1540280) (lf 1540280)) (lf 9150634525732254580904) (lf 3375473)) (node (node (lf 117658348617879) (lf 936825693675978764) (lf 117658348617879) (lf 117658348617879)) (lf 121509793849485) (lf 62129454063665) (lf 117661569302606)) (node (node (lf 1368103) (lf 107762072190996) (lf 1368103) (lf 1368103)) (lf 5973368853) (lf 136905641107641) (lf 9150422825756193669166)) (node (node (lf 1450033) (lf 1802272) (lf 1450033) (lf 1450033)) (lf 1008928926440472734) (lf 3227943) (lf 9372026978707803340900))) (node (node (node (lf 113811198828687) (lf 1022435875017654328) (lf 113811198828687) (lf 113811198828687)) (node (lf 125357748953282) (lf 14899789894) (lf 125357748953282) (lf 125357748953282)) (lf 1941675) (lf 3187075)) (node (node (lf 12416393365) (lf 127552744914956) (lf 12416393365) (lf 12416393365)) (lf 44535523106831) (lf 974931) (lf 1966192)) (node (node (lf 7046832169) (lf 96767089967126) (lf 7046832169) (lf 7046832169)) (lf 122609976631495) (lf 1711436586065690684) (lf 8412634134196832010298)) (node (node (lf 4093943829) (lf 14899511332) (lf 4093943829) (lf 4093943829)) (lf 123709823844560) (lf 3440955) (lf 1022431474018287628))) (node (node (node (lf 5436219409) (lf 16845930564) (lf 5436219409) (lf 5436219409)) (lf 5436416071) (lf 893029) (lf 112160789856286)) (node (node (lf 34636831121435) (lf 738668408375377934) (lf 34636831121435) (lf 34636831121435)) (lf 8781650092566125265038) (lf 1728691) (lf 138554572243056)) (node (node (lf 11745452195) (lf 10335027226) (lf 11745452195) (lf 11745452195)) (lf 103972048137830297584074776) (lf 14093884496544902529086) (lf 9150512914241415659596)) (node (node (lf 16711622809) (lf 101166881374256) (lf 16711622809) (lf 16711622809)) (lf 9003074083391570215076) (lf 3457359) (lf 1022431474555158548))))) (node (node (node (node (node (lf 1204363) (lf 124804636344342) (lf 1204363) (lf 1204363)) (node (lf 11585104750433446215706) (lf 107763951239216) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 108203214782563297027211302) (lf 3490133)) (node (node (lf 14026940557) (lf 16845946950) (lf 14026940557) (lf 14026940557)) (lf 5973352521) (lf 16980517101) (lf 125354929586206)) (node (node (lf 34636696870935) (lf 101164599672846) (lf 34636696870935) (lf 34636696870935)) (lf 62128917192783) (lf 2023543) (lf 6862972508620426952734)) (node (node (lf 837765199679471754) (lf 990906277566218266) (lf 837765199679471754) (lf 837765199679471754)) (lf 136903762043033) (lf 1148555360443678942) (lf 8412724216084984234060))) (node (node (node (lf 1138699) (lf 127558583386144) (lf 1138699) (lf 1138699)) (node (lf 4228341791) (lf 14765457464) (lf 4228341791) (lf 4228341791)) (lf 132506789404901) (lf 3457381)) (node (node (lf 10201768082) (lf 1859804) (lf 10201768082) (lf 10201768082)) (lf 13758980235) (lf 17114734831) (lf 125356808634426)) (node (node (lf 11476967587) (lf 747678906165018644) (lf 11476967587) (lf 11476967587)) (lf 132506252353737) (lf 16577781975) (lf 138549069316126)) (node (node (lf 97318524510375) (lf 12348489760) (lf 97318524510375) (lf 97318524510375)) (lf 123710025162959) (lf 3211543) (lf 138553766936676))) (node (node (node (lf 9664831626) (lf 1044959919260631078) (lf 9664831626) (lf 9664831626)) (node (lf 13356277955) (lf 14496235582) (lf 13356277955) (lf 13356277955)) (lf 893003) (lf 3506545)) (node (node (lf 3825410071) (lf 990888684440387596) (lf 3825410071) (lf 3825410071)) (lf 130306155323533) (lf 132507191877809) (lf 139651802185806)) (node (node (lf 126455112851618) (lf 693636810148102166) (lf 126455112851618) (lf 126455112851618)) (lf 48934106488855) (lf 9187586568371679461560) (lf 123156980039726)) (node (node (lf 11879702673) (lf 96768029491236) (lf 11879702673) (lf 11879702673)) (lf 53332287299617) (lf 3457327) (lf 9372081023002843512934))) (node (node (node (lf 927837191354310794) (lf 1022435875286089788) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12027664488512367419458) (lf 14899937368) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 1859787) (lf 3441021)) (node (node (lf 1270031589404983306) (lf 999881590177972238) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 122609573945543) (lf 2007251) (lf 131956428636256)) (node (node (lf 15637749927) (lf 990906277297782806) (lf 15637749927) (lf 15637749927)) (lf 8191327264458147414166) (lf 139104127525053) (lf 131953878499386)) (node (node (lf 3825524759) (lf 103365233573926) (lf 3825524759) (lf 3825524759)) (lf 1859779) (lf 3178821) (lf 16845471756)))) (node (node (node (node (lf 1597587) (lf 10067140630) (lf 1597587) (lf 1597587)) (node (lf 1126003273486450842) (lf 990910677089189936) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 9076843046387410583718) (lf 3277145)) (node (node (lf 1812111379) (lf 124809469624400) (lf 1812111379) (lf 1812111379)) (lf 14027399367) (lf 16980484301) (lf 138549069316126)) (node (node (lf 122606218076303) (lf 114358739402766) (lf 122606218076303) (lf 122606218076303)) (lf 101553901350691461298454544) (lf 991351) (lf 7600896314765679738910)) (node (node (lf 3288637453) (lf 127553684439066) (lf 3288637453) (lf 3288637453)) (lf 1008925627905540248) (lf 3178761) (lf 8412724217184495861838))) (node (node (node (lf 9597722763) (lf 1022418281489170468) (lf 9597722763) (lf 9597722763)) (node (lf 69823216705567) (lf 108864268189756) (lf 69823216705567) (lf 69823216705567)) (lf 136905372803301) (lf 3457383)) (node (node (lf 5838725143) (lf 15571116136) (lf 5838725143) (lf 5838725143)) (lf 42336231399437) (lf 16040911055) (lf 139650460008506)) (node (node (lf 1351717) (lf 990895282047123476) (lf 1351717) (lf 1351717)) (lf 8855378520966094717072) (lf 1693419988264484920) (lf 9150611968144450551838)) (node (node (lf 131403384938639) (lf 120959432949792) (lf 131403384938639) (lf 131403384938639)) (lf 123710025097375) (lf 3162395) (lf 136355548954736))) (node (node (node (lf 1171471) (lf 96763667529776) (lf 1171471) (lf 1171471)) (node (lf 1613893) (lf 1818686) (lf 1613893) (lf 1613893)) (lf 811051) (lf 3506547)) (node (node (lf 5972893717) (lf 9395748876) (lf 5972893717) (lf 5972893717)) (lf 8707854109071898132676) (lf 1085498367919587536) (lf 131955757547606)) (node (node (lf 2751782949) (lf 828744798566613014) (lf 2751782949) (lf 2751782949)) (lf 119311441748167) (lf 1040507) (lf 9371972905825460846638)) (node (node (lf 1080961229026295952) (lf 882795691482005540) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 123710025212113) (lf 3424565) (lf 1022399588180606988))) (node (node (node (lf 3288473615) (lf 12617474108) (lf 3288473615) (lf 3288473615)) (lf 963883583378350274) (lf 1663147) (lf 3383707)) (node (node (lf 102265185853586) (lf 84671925010446) (lf 102265185853586) (lf 102265185853586)) (lf 122609439694991) (lf 2023635) (lf 136354743648356)) (node (node (lf 12416589993) (lf 14765178902) (lf 12416589993) (lf 12416589993)) (lf 1777753) (lf 1139548160517701820) (lf 9371972912422530613306)) (node (node (lf 1515577) (lf 11140579366) (lf 1515577) (lf 1515577)) (lf 13134568226422340206660) (lf 3162439) (lf 16845488142)))) (node (node (node (node (lf 1188989886728962064) (lf 1022431474957811738) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1548349) (lf 127555160834096) (lf 1548349) (lf 1548349)) (lf 66527500755045) (lf 3408225)) (node (node (lf 10403094675) (lf 13959651408) (lf 10403094675) (lf 10403094675)) (lf 14564270277) (lf 7584210991) (lf 131953073193006)) (node (node (lf 122056462254222) (lf 14899331086) (lf 122056462254222) (lf 122056462254222)) (lf 132505178595529) (lf 7986798679) (lf 8412643126002923978782)) (node (node (lf 1433647) (lf 91263626166304) (lf 1433647) (lf 1433647)) (lf 1117015867454455960) (lf 3293449) (lf 136353804124246))) (node (node (node (lf 10403045515) (lf 1022435873675477028) (lf 10403045515) (lf 10403045515)) (node (lf 69823216607263) (lf 14765490236) (lf 69823216607263) (lf 69823216607263)) (lf 9150666052579048063176) (lf 3391851)) (node (node (lf 86871620378770) (lf 81373255860236) (lf 86871620378770) (lf 86871620378770)) (lf 114912724082885) (lf 16040714415) (lf 125358016593996)) (node (node (lf 125355601207458) (lf 122055723302932) (lf 125355601207458) (lf 125355601207458)) (lf 1728595) (lf 136905775325369) (lf 102266258800686)) (node (node (lf 1071953480082866318) (lf 14496235552) (lf 1071953480082866318) (lf 1071953480082866318)) (lf 140202699579551) (lf 3244321) (lf 9372081019704308629600))) (node (node (node (lf 9961593105863934074890) (lf 124806918291512) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 125907840311491) (lf 14765555780) (lf 125907840311491) (lf 125907840311491)) (lf 1941731) (lf 3424633)) (node (node (lf 10268893333) (lf 118756651761676) (lf 10268893333) (lf 10268893333)) (lf 8707854107422429315212) (lf 1085498367650955440) (lf 1835104)) (node (node (lf 3825541157) (lf 1044917583901622294) (lf 3825541157) (lf 3825541157)) (lf 122610110881943) (lf 2056379) (lf 9372062977818008420398)) (node (node (lf 4094107685) (lf 11006361636) (lf 4094107685) (lf 4094107685)) (lf 123709958095064) (lf 3473719) (lf 1022418279878557708))) (node (node (node (lf 5435957261) (lf 1022431477776384068) (lf 5435957261) (lf 5435957261)) (lf 1035945575865442498) (lf 8389533805) (lf 3539327)) (node (node (lf 1302559) (lf 122055320403982) (lf 1302559) (lf 1302559)) (lf 8191291231262545068174) (lf 2056371) (lf 138553901154406)) (node (node (lf 385067) (lf 84666556350490) (lf 385067) (lf 385067)) (lf 6510288969) (lf 14093884496544902529086) (lf 8412643151291691417676)) (node (node (lf 8120639529) (lf 14765309990) (lf 8120639529) (lf 8120639529)) (lf 9003074085041039229092) (lf 3457357) (lf 1022418280415428628)))) (node (node (node (node (lf 1384601) (lf 124805710135328) (lf 1384601) (lf 1384601)) (node (lf 1024061) (lf 120958627594296) (lf 1024061) (lf 1024061)) (lf 62129454227529) (lf 3514795)) (node (node (lf 12013756563) (lf 14496325720) (lf 12013756563) (lf 12013756563)) (lf 15638143177) (lf 8523735119) (lf 113262180548666)) (node (node (lf 10625756950164884619280) (lf 828743699054985236) (lf 10625756950164884619280) (lf 10625756950164884619280)) (lf 132505178579145) (lf 16712130791) (lf 123155906297886)) (node (node (lf 34637770711055) (lf 120958090608672) (lf 34637770711055) (lf 34637770711055)) (lf 16913268957) (lf 3162383) (lf 136354475212896))) (node (node (node (lf 13624369291) (lf 15235055652) (lf 13624369291) (lf 13624369291)) (node (lf 1540272) (lf 122058944577598) (lf 1540272) (lf 1540272)) (lf 9150666052579047833768) (lf 3408241)) (node (node (lf 117658348609682) (lf 120955674558476) (lf 117658348609682) (lf 117658348609682)) (lf 121510062301381) (lf 13577312605488510992464) (lf 1687630)) (node (node (lf 6912598055) (lf 114359142055956) (lf 6912598055) (lf 6912598055)) (lf 5973254165) (lf 136904835801273) (lf 9371783754641110941742)) (node (node (lf 3288719377) (lf 1818656) (lf 3288719377) (lf 3288719377)) (lf 1144037465621446814) (lf 3309863) (lf 9372063007504822370404))) (node (node (node (lf 783713206245908618) (lf 1044959920468590648) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 125358017388738) (lf 14765654096) (lf 125358017388738) (lf 125358017388738)) (lf 1958115) (lf 3219847)) (node (node (lf 14563877013) (lf 5682272792713718054926) (lf 14563877013) (lf 14563877013)) (lf 12322920481182758551622) (lf 1666398940256026706) (lf 2031736)) (node (node (lf 7046897705) (lf 101165136543766) (lf 7046897705) (lf 7046897705)) (lf 122609976631447) (lf 208915598884924) (lf 8855355991966666555450)) (node (node (lf 169328817668132) (lf 127554355527716) (lf 169328817668132) (lf 169328817668132)) (lf 827491) (lf 3473723) (lf 1022435872064864268))) (node (node (node (lf 9731956877) (lf 1022431477910601798) (lf 9731956877) (lf 9731956877)) (lf 5973286983) (lf 8389501005) (lf 113260301500446)) (node (node (lf 18144022421519) (lf 990883187016384526) (lf 18144022421519) (lf 18144022421519)) (lf 8781650092016033906830) (lf 9224480056518695862450) (lf 139654083887216)) (node (node (lf 12550791339) (lf 96767358402586) (lf 12550791339) (lf 12550791339)) (lf 123709622509769) (lf 1148555360443678942) (lf 9371873843126332932172)) (node (node (lf 136351858360472) (lf 103365904662576) (lf 136351858360472) (lf 136351858360472)) (lf 1892455) (lf 3490127) (lf 1022435872601735188))))) (node (node (node (node (node (lf 1335435) (lf 1022418280549646358) (lf 1335435) (lf 1335435)) (node (lf 103916399648923) (lf 108863462883376) (lf 103916399648923) (lf 103916399648923)) (lf 128108608413863) (lf 3490135)) (node (node (lf 14027202705) (lf 1022435876628267088) (lf 14027202705) (lf 14027202705)) (lf 7047094345) (lf 16175177933) (lf 126454441230366)) (node (node (lf 34636696870927) (lf 103363622961166) (lf 34636696870927) (lf 34636696870927)) (lf 62128917192781) (lf 8523817079) (lf 95668115193886)) (node (node (lf 3288686605) (lf 114359544709146) (lf 3288686605) (lf 3288686605)) (lf 136904298930377) (lf 3416479) (lf 9371954907919625748556))) (node (node (node (lf 1006739467) (lf 1859616) (lf 1006739467) (lf 1006739467)) (node (lf 8523341883) (lf 14899675192) (lf 8523341883) (lf 8523341883)) (lf 136904835916005) (lf 3506533)) (node (node (lf 1220754) (lf 2056412) (lf 1220754) (lf 1220754)) (lf 13893198019) (lf 16175194319) (lf 131953878499386)) (node (node (lf 12013838499) (lf 990888684977258516) (lf 12013838499) (lf 12013838499)) (lf 132506252353681) (lf 2039929) (lf 139648580960286)) (node (node (lf 97318524510351) (lf 12616957984) (lf 97318524510351) (lf 97318524510351)) (lf 140202833862871) (lf 3227927) (lf 139653278580836))) (node (node (node (lf 112159850864778) (lf 11140882470) (lf 112159850864778) (lf 112159850864778)) (node (lf 13624713411) (lf 14899970110) (lf 13624713411) (lf 13624713411)) (lf 892971) (lf 3359091)) (node (node (lf 5972893719) (lf 96766418878476) (lf 5972893719) (lf 5972893719)) (lf 130306960629957) (lf 132507057856689) (lf 1753174)) (node (node (lf 126455515512999) (lf 990876590483390486) (lf 126455515512999) (lf 126455515512999)) (lf 47834326425623) (lf 1121531562716496056) (lf 131953073193006)) (node (node (lf 16174686383) (lf 990893084097576996) (lf 16174686383) (lf 16174686383)) (lf 193520556769360) (lf 3506479) (lf 9372081028500401651824))) (node (node (node (lf 1187857) (lf 124809335242812) (lf 1187857) (lf 1187857)) (node (lf 12027736546106405347394) (lf 1818844) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 1859755) (lf 3473789)) (node (node (lf 102815008776339) (lf 82472901722126) (lf 102815008776339) (lf 102815008776339)) (lf 131405666967751) (lf 2007219) (lf 138553498501216)) (node (node (lf 11879653541) (lf 114359276273686) (lf 11879653541) (lf 11879653541)) (lf 9076770979996205891734) (lf 1139548161054703836) (lf 136351925076026)) (node (node (lf 4228177943) (lf 882796790993633318) (lf 4228177943) (lf 4228177943)) (lf 1859747) (lf 3195205) (lf 1022431474152505358)))) (node (node (node (node (lf 1597603) (lf 16845553686) (lf 1597603) (lf 1597603)) (node (lf 1126003273486385306) (lf 118759067680816) (lf 1126003273486385306) (lf 1126003273486385306)) (lf 9076870067985174806694) (lf 3293529)) (node (node (lf 1812127763) (lf 1044959922079203408) (lf 1812127763) (lf 1812127763)) (lf 14564270279) (lf 7584211047) (lf 139648580960286)) (node (node (lf 122606218043535) (lf 122060555796494) (lf 122606218043535) (lf 122606218043535)) (lf 101553901350691461164236816) (lf 8523800679) (lf 102265185058846)) (node (node (lf 4094042125) (lf 90164114522144) (lf 4094042125) (lf 4094042125)) (lf 1117015867454570648) (lf 3211529) (lf 9371954909019137376334))) (node (node (node (lf 10403029131) (lf 1022420480512458788) (lf 10403029131) (lf 10403029131)) (node (lf 4228243487) (lf 990906279847919676) (lf 4228243487) (lf 4228243487)) (lf 136904835899561) (lf 3228009)) (node (node (lf 10256777031044749778962) (lf 639588115048153100) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 44535388872717) (lf 16040911023) (lf 113263388508236)) (node (node (lf 827429) (lf 103364025614356) (lf 827429) (lf 827429)) (lf 8855446076609906966672) (lf 1693419988264353848) (lf 8855473070163815612446)) (node (node (lf 792729753094504590) (lf 13288128544) (lf 792729753094504590) (lf 792729753094504590)) (lf 140202833862815) (lf 3195163) (lf 139654083887216))) (node (node (node (lf 43433863667727) (lf 124809335144496) (lf 43433863667727) (lf 43433863667727)) (node (lf 6778626117) (lf 7674737355146901635140) (lf 6778626117) (lf 6778626117)) (lf 614443) (lf 3252619)) (node (node (lf 3825475609) (lf 107761535320076) (lf 3825475609) (lf 3825475609)) (lf 8117504253868195217548) (lf 1085498367919587504) (lf 136353804124246)) (node (node (lf 3288670247) (lf 82467533094934) (lf 3288670247) (lf 3288670247)) (lf 119311441748119) (lf 1007675) (lf 9298194936729743179822)) (node (node (lf 12550824099) (lf 120957285416996) (lf 12550824099) (lf 12550824099)) (lf 123710025179345) (lf 3473717) (lf 1022401787203895308))) (node (node (node (lf 5435957263) (lf 16845865020) (lf 5435957263) (lf 5435957263)) (lf 1035941177416278210) (lf 9224444023323630321834) (lf 3408255)) (node (node (lf 102265185853578) (lf 792711602964267022) (lf 102265185853578) (lf 102265185853578)) (lf 122609439662223) (lf 2023603) (lf 139653278580836)) (node (node (lf 15637815465) (lf 1044957169407819798) (lf 15637815465) (lf 15637815465)) (lf 6510288983) (lf 9335178535360133824700) (lf 9372026955618059157562)) (node (node (lf 466985) (lf 108862791794726) (lf 466985) (lf 466985)) (lf 13134568226422340206628) (lf 3227975) (lf 1022401787740766228)))) (node (node (node (node (lf 1253521) (lf 1022435873004388378) (lf 1253521) (lf 1253521)) (node (lf 499771) (lf 990895284463042616) (lf 499771) (lf 499771)) (lf 66528037642343) (lf 3440993)) (node (node (lf 10403111059) (lf 16846028880) (lf 10403111059) (lf 10403111059)) (lf 15638012101) (lf 8523735143) (lf 136351119769646)) (node (node (lf 122056462221454) (lf 127552879132686) (lf 122056462221454) (lf 122056462221454)) (lf 132506252353743) (lf 974951) (lf 8486430102297896402974)) (node (node (lf 34637904994343) (lf 1044926379994693664) (lf 34637904994343) (lf 34637904994343)) (lf 139103322218701) (lf 3326217) (lf 138552827412566))) (node (node (node (lf 11476787339) (lf 124809335046180) (lf 11476787339) (lf 11476787339)) (node (lf 12685090993) (lf 14899707964) (lf 12685090993) (lf 12685090993)) (lf 9150666052579048063144) (lf 3457387)) (node (node (lf 963857191877664914) (lf 82472767504396) (lf 963857191877664914) (lf 963857191877664914)) (lf 114912724082829) (lf 1974385) (lf 131955086458956)) (node (node (lf 15302172834) (lf 1044916484390240276) (lf 15302172834) (lf 15302172834)) (lf 712787) (lf 136905641238745) (lf 8412553062806469427246)) (node (node (lf 1071953480082833550) (lf 14899970080) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 140202699514015) (lf 3277089) (lf 9150621013826612281444))) (node (node (node (lf 96217938927759) (lf 1022424879901212728) (lf 96217938927759) (lf 96217938927759)) (node (lf 112163609419970) (lf 8560226107782356140102) (lf 112163609419970) (lf 112163609419970)) (lf 2056429) (lf 3449251)) (node (node (lf 12416393367) (lf 14765096972) (lf 12416393367) (lf 12416393367)) (lf 8707854109071898083468) (lf 1085497268139327664) (lf 1867876)) (node (node (lf 7046766629) (lf 10066591766) (lf 7046766629) (lf 7046766629)) (lf 119311441649815) (lf 2072701) (lf 7600977394952135344186)) (node (node (lf 4094107669) (lf 107763145932836) (lf 4094107669) (lf 4094107669)) (lf 123709958095056) (lf 3359035) (lf 124803965501452))) (node (node (node (lf 3288604689) (lf 1044959921273897028) (lf 3288604689) (lf 3288604689)) (lf 1646665) (lf 7584194637) (lf 95668115193886)) (node (node (lf 18144022454295) (lf 1044913185855111182) (lf 18144022454295) (lf 18144022454295)) (lf 8781587041621250719886) (lf 1859795) (lf 139653412798566)) (node (node (lf 483371) (lf 120956614082586) (lf 483371) (lf 483371)) (lf 8120967257) (lf 1720444884832141374) (lf 8486430127586663841868)) (node (node (lf 8120639513) (lf 14899527718) (lf 8120639513) (lf 8120639513)) (lf 8707908163813707907236) (lf 3490125) (lf 1022420479438716948)))) (node (node (node (node (lf 1646745) (lf 124806918242336) (lf 1646745) (lf 1646745)) (node (lf 16980091067) (lf 122058139222072) (lf 16980091067) (lf 16980091067)) (lf 66528037642313) (lf 3375461)) (node (node (lf 14161240211) (lf 15235481688) (lf 14161240211) (lf 14161240211)) (lf 5302231115) (lf 8523735087) (lf 117660227125306)) (node (node (lf 1297089471455625232) (lf 120956211429396) (lf 1297089471455625232) (lf 1297089471455625232)) (lf 132506252353741) (lf 16712130775) (lf 126454441230366)) (node (node (lf 91277957943850287122169894) (lf 11811553312) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 138553499295948) (lf 3211535) (lf 126459138850916))) (node (node (node (lf 7453250302387237781643) (lf 1022418281623388198) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1507504) (lf 13288128574) (lf 1507504) (lf 1507504)) (lf 9150666052578913616040) (lf 3441009)) (node (node (lf 1253401) (lf 9395503116) (lf 1253401) (lf 1253401)) (lf 114912724033677) (lf 13577312605488510992432) (lf 123159127523406)) (node (node (lf 10847144907794660253730) (lf 14765162516) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 186922882973764) (lf 1121531563521933528) (lf 7600977388355065577518)) (node (node (lf 7583703087) (lf 15570108448) (lf 7583703087) (lf 7583703087)) (lf 1144037465621381278) (lf 3375405) (lf 9372081021903331885156))) (node (node (node (lf 927828394321764490) (lf 12348842040) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 125358017413317) (lf 14899871824) (lf 125358017413317) (lf 125358017413317)) (lf 2056431) (lf 3375485)) (node (node (lf 14564139161) (lf 675618011578810382) (lf 14564139161) (lf 14564139161)) (lf 12322920481182758518798) (lf 2023669) (lf 2064508)) (node (node (lf 11342766245) (lf 103364159832086) (lf 11342766245) (lf 11342766245)) (lf 122609976533143) (lf 1711436586065690684) (lf 113262180548666)) (node (node (lf 169328817668116) (lf 990888686185218086) (lf 169328817668116) (lf 169328817668116)) (lf 843875) (lf 3522875) (lf 124809469067276))) (node (node (node (lf 11879456911) (lf 1022435875957178438) (lf 11879456911) (lf 11879456911)) (lf 7047028807) (lf 1024109) (lf 117658348077086)) (node (node (lf 34636831121431) (lf 91268994875406) (lf 34636831121431) (lf 34636831121431)) (lf 1712209) (lf 16980582645) (lf 138555109113976)) (node (node (lf 11745452171) (lf 103364428267546) (lf 11745452171) (lf 11745452171)) (lf 136904298930391) (lf 140204511772910) (lf 123158993305676)) (node (node (lf 1531963) (lf 120958090723376) (lf 1531963) (lf 1531963)) (lf 57731273252903) (lf 3178833) (lf 1044959918052671508))))))
set_option maxRecDepth 524288 in
private def p17606 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x101a58fc02f008916062a985808aff154c2bf45858aa61612095c3e70255092e1f2824a881f0f8c20743f587c20fd21fcc3e107f110361f1840c88170f8c205440987c61022105c555041508362aa820c841f155410742118aaa084253ac54b14e90fde1f083f687f70f841fd456f8aa215ba2b6c5510ad9159e2a885669617152c58543f389060fca587c18f03162302050c05d006e00e601c846e807f13f4050803e961b269c51883c5146500fe2338465007e2b12171c08105c600e402f4b0b8a9e1da2584c501085a14fa583c47b025e064a4c8c90b033227b22a4c9ad07d62642154c00905522c7a2a3c54709be1522555c95107b52a8e1478295049525461c38b0c91e7036406b8542909725dc4a8810311e5178e253831309a50c562538431062a13322efc5df0bc6212a330c3df0936145c55146158c2a1982551c13d0805175e2a585d6951b13941a7854294370f7430f85cb07de077420881ed0a81156e2a5855a9263146c30548ab8b9e170e32185c29143272c49781d9143115762a5855c912f05e410148858852128c26745d78ab62aac2eb45fb8c8617ea43dc1d309f9218e2a781790446080a425c6750a1d20a60ee86258c4a190c2e745c18c46195c2e0480f8b8a1772401c93103b2286a3f6ca8d09b91f960a688448f4b2c9400a462b894e0c5c266460b894a15fa300c4a3081517fe28f837f0a7d17e625481c7099d0fce1f083f28b3b18ac32b85f887e7140421683f28b23190c31244f5875a0f62234c64f0b22005222fcb0700290c365858b09161e10cc22f8aa309a61e9421483e909ea13c423584b7061a14f40e5802301b2071c09c8469152e04aa274c6230cae1992234c80f10c6050c425430d912e1384274882900f2149c2a188a1050a03441e2830d0c0217fc327865b0c1616741bd834108d209c4006824510f60cf454e880288d30d042a9846908be22141a2880f1156035c011808300fe1f943f682f7004e0f0407a8052964f035c0114b0b85b22a8c22f84d31612154c27484e103962bfc5478543070a0e245854b138c12168e32d85a2961b0e2401146498cc6192426e4aa3961e2c2458684e909c22a8c54785428b4f2c4c2d34b259622163a591c5b5023d2a8e5518b0d864e0c8c5864aa388662c7458683131545212e0f2884a9643022c0574aa38aa6008c1c28b0a8b3304645518598963f09c417e4b1d87122c6e19380228ba7195c2e9464b8cae192c26e4b198b622c5e32d859c962b046c3058b138c9e16d2588c65d0b312c3e58484e908be138426784cd0a822c3c58947a5961213a422f84e116221e9421684cf099a1504589c16d15e92c26274845f09c210c426682990a7d1e9658487a5043a21ba588cb0909d2138443781fb0a86218c06e81d710052c3e27484e10a7e037c2a04b0d8732229a585c3b9115517462ec85d0961315541104b078b22193c3004b05846e133a581c08100452c0606f802281df071c11f40ed81de00140764aff839607240114afd895206d257dc1d1039e2b22549c55315252be62a98521095615fa571c51915c52b6656c857e8bfb18742fe4af787d6276a57ac08700452bce2f185de95e31754316c6430c592bbe1d78a6c95db153c113820295d7153c11282028baf175c574c54d04052b9e543865e950b1554542456b843e15aa30ac6630c292b9603f805e95c702b40f54ae184c6100256fc10d006a03aa542ca85041515a6242856895070a5c011456b8aaa15ac2b684e7150516b632d85ac95bb16dc2c9c5930029160e2aa858295b7121c2664ad989de082a56bc4910ae518de25484d288a318dc228457d8a4615f22c3c5870cc12b562aa817d041d2b4e0be846e8af315342bc4ad1894a160a30dc5130aed16262c4861a871f025c05e438b8716007c1c742138aaa084a1b4c5550a4616021b2c36909da0d922bac49f0a9a144c1188574959f0aa415380108a1f153428784970ae910161ef8404959b0f8c256826b0a4a103a565c16502be0fd2319c3e307ce050a2c5c58b0c661142564c2a505460042563c00d01d52b161f283e700212b0e28885729583199c2fac6430be92afe1cb848d0ad92af62898572957710dc31d4ab989222ade2a68574956b0f84281848907e92ace02d8ab182fa06d2557c1bf098119ae555866a955b195c31546358c6a11422b9c54d0ae52aae336865e8b8b190c2e24aa980ca018c0028017016d2a9e0a084af0289164e31c8592954b0914137413382be04ca551c65d0b652a6e1a5835309f9101e2038291153504ce09181329543058c01140a3812a028a54fc095153b036c0514a9b828a003c13849bf937e12ec4d94a9982be048c0a24a9782c2051a2f6c65b0bd92a562a9851b152712cc2bf4a918aa212242818568951f07e40fd80228af7153428982330af5157e14d80228887110c2af865f0b16175c3238203089a1372221c443088e13741018a8d8c96195c2ed4a8b8126029a544c01707192a1e33685d6865f184c1e343298652006c1974a8589ce15a21f8c3dd08f60fc2541c45b04152a061b783c694ff0f841f94a7d8b4e193c2d04a7b852a14fa309c4370c2529e627f8a778aa215aa53ac47f043a156a539c66f0bb3198c2ec4a718aa215a21f8c12f07e129be18083c68c6b198c31a4a6d8aa6160a21bc66d0cd510d621a8021086d) (ReplayFast.packedGroup 6 0xf841f38c389023216442b82af0fa91fbe409881103b21fba62bc0c3015d227e456889f0a52218262ac3e107c61bc420a86ea98a70f8c1f3814498a30f841f3816b0269313e43c833d113d31361758bc298970f841f2825a9893227c44983c5104d311e15e825985260962622c3e107c61be637686f908261bca621c0db015131061498085057e0cca61fc14503612f760428bdc987b02141954c3b8862133261cc169026930de1f581dc9037207c40d81d90fe130d61f083e31867007c00e843898630a6c2658c2f810e0cc22b7c5030add30b6229845b03692f2e06c8bca9857091412d4c2982c6051206ac09301aa02e2613c123026130960e781810415308e1fd816b14fd308606e80a297eb146c2bf43c986ee141c5fa83c8983f1324262846e983b128c21484cc98372dcc2b944d795fe135626b845309a9190e1ef8642983313fc2b44b598ab22d642954c178a32165a60ac5230b012d7e24983df082e2d7a609c0d701753046314865e981f199c31884bc964711a45914c0d882212f2605c41b0a5530265fc83ee86772adc225820283bf1734311864b03be0cec2974c078a4a1022602c42509461332601c3ab0cb529ee12f829714f530060b5813897ff0a5c12c4bfd82ee080a5fdc3ad07ad1886310863c87db106c1f64bf98c42194a5fbc2190ab52fd6309857295772aec2b94bf388ea15625f8c3ff14d12fbe219802297db02e45f5c09b013213f216bc02d00fa0112167c45308c20b42165c2d708b20b3a15dc2cb057611ba5f4c3ff027d2f9e06b816303f90d261c58395003a0d2421e4be588b611b416945ab890610ea17dc5f30b550bd617a82fa94cb0f145324be3887a00741c94be1810e0cca5efc01707252f76161833297b702141984bd988a611841694a6b897629aa5ebc02100320cc25eac41304a12f4e13f846897a30274017820701e12f3e04e84fc824f049c09a4bcd82be05025e5c35701712f2629e81fc978f00bc0234bc5804e014c021859f9622167a02ac02700a92f0e016807d00bd2ba622885dd15d12f0626c8bbf956e29cc1014bbd82ce04d25ddc02b00a52ee6142888e908721fc42183ff11352ede2ca861108452ed65ac855c8c9f0a2c3274bb38c4619c25d8c0dd01512ebe0e88210975b01f40254bab893e2ada478c10311e1181e1ef86069753055c2c94ba782fa2a4c2778212974b083410784ef08c615fa5d1c17d04252e8604b80b6834305d40d04b9f88c6084a135c4ad0a4a09ac2044b9d853a10fa5cdc12f07dd186e119861a8aef08d42bb462f843218ba5c3c21f170a2e1c5384b998a12192a5cbc12f03b92e5610384fc9707160453684ef17051036280840c9727146c2c04b91967e06d21a4c525081d02b6056826306912bc628b813d0cc22bc40f44b8f87be145c32541838306083a163c2c708dd068602784a103412b7656e8118971b00741ca4b8b81b202ea39cc22f044a1ce25c4c163028d2e1e229845b0c812e1626f84e70afe2e0e231820a9703005c1994b7f802e0e525bec48b04b5117e143815d0617117c1854b7b8cde161c2ac4b79806e01925bbc0310089103628e840c849313f4124825696eb14845b7c4ab0b092b2e00381d2881b109c204840d08a612bc5658b6f02812dce335855a96e3049c0984b6f82460fd25b6c24504d92dae59d830116672ccc33446078c0e13725b4c39716892d9e1c3842b0a7d2d9607b896296c71224281856696c3028417b4b5f8c8614ac4dac6290ca126be4da89af068a255a5a3c489168d2d7601a805c96b713fc596829d0a852d662c3865296af025c5aac0d701692d4e006826e96a305c421c417b836a06dc0bd8144969f05f41054b4d825e286a2e4c03500c907062ca85c90381195632a8a6a9697258c1a28a449693168c2c64b478a0629fa44bc51f003a0e142a388970a852d162468566968700d402f4b4186220a841794b3f838a070c0114b3d896629b2313c33f0c0a189a59dc47d0ab12ce610f8a90966f02040314b35891a29c22bec4b10af92cce2c483c6966312c41d58584965f262c07b897091cf23e407f88e6965b13fc2a04b1d82de10e2570c26f001a02d256cc09701692a361bb852a912f140421c466d82ce04c2331c16f0879197607e89bc8cb7146c25885848caf01fc03142f588c20bd232aca270a522992327c24504e1193620a852a8887152c2214647864a2c72321c51515c119062a98ad88c7313b4546462f8a9e225a30dc54d0c350fb61ee83ec88030f7c20045778a9a15da201c3df0805188633186208b2f19b42cb46298cda18a22f8c6390be11876327862e8b77193c2dd45ef8c9e17ba303c61d0c0d181630e86048bef18742fb44518c861142318c6430c81188e32b86548b9b195c2e645eb8cae188a2f0c5e10bd5180e2f086028be717842f946118c2218c22e4c6110b9116f630885bc8bcf19742f345af8cba16ba2dcc65b0b71137632684dc8b2f191c26e40158b2e00522cac5950029163e2c780148b1b163400a4b2b8cea2ada101c54f040508162a782048ab3152c2ac43ef87ba0fba551c3e5154524c62a989308c17154c305460187c618022f1c4870bc50c362a8830c95a3154c56845698aa215a22c1c4b30b0515f62a9857c9653020c0224acb87c22b2a559c4b515652afe2a88abe964b1274561440782ca)) (q (ReplayFast.packedGroup 6 0x5dc5bd4d37827a176c2e981e89a6b19c455b4d338032015c0bd4adb86262b6a698cbeb017934be2fc8d2d835e05940bd442589061092695c095014e07441064d29827a100a693c50715ad34962488ac29a47071c2f14d2187c610d44564d1f88e606fc5cd85c18b822c1a68ec1bb1a3707b411f4637838e18da5dfc22b093e05e45df433988360f74283854d0ce619c42c886230672192a68bcd170c3d15b6242856c9a332a1c30f4425884a133a68bc4a1053e162a68ac57f0b0212c41dd437980fa04520fbc37903ee14ba689c66f0b0e29d25d5c22b17551ec620d87b09a2311cc2284d0f82c20732281ca33147214a450c43f58a060fd2573c17715cd343624f8b729a1724fc5318d09867a29525e0c13d0809080e2a785d904050cee2ed8671067511362268bc09a0f045c089803500c12b4e2548ad29a0b28cc515833d125d340e14a839481e700ec0794d01876a1602101c2030c9133ae243831319d533fe1898cfd85420b4212fc29304bd2d265a480ae887f332414e843e99df12ac2044659852a097a2c2c5230966161230cc6310c31189e24483fa89b70ddc677841b0c4e164426d86590a5516161da85848c4f093c3138cee97330f7c5cc4203889a080a1f6c33707d933ee00f832c99f30fac1284a0d8a02283267bc4b505f133d628e840888870a7c22843ed8a32110a19cc52b06720fb20efc50d03bd100e24784170a12100a679cb43036921ee2458a7e8c0b0034007887a89bb0c0c64f433f867e181426e4cf187be12642284cef849e0fb221fc01d087d188631084bc99d312c46744ced852a095a674c2a119d133ae15082d281e72f3c07946018a4a1802674c31105f1339e018804699cb020c0254ce388a611841664ac780122b1a123c24704ad0fe60188b2885171404213840d07ea0fe414582450916095a670c50b06e214ba58fc085163d1f1620987c48c5318a431d4b6188c6119c2368b60816f036405b4cdf882e1ee266ecbcf01d5336e0d88ae50371073e0e78cd10425308e611843d14fd28361fd8c230261249e5068927067a280a66cc02f0091335e0bc813d03d2067c66ac5c50ba923364ea819111992b9e2ad8ae715d5334e20d852c99a3001c00580ea97f311ec20d852d17f22e6a5b9cb73156d2c6e1928b1a97ef2fdc573862e97fb085c5fe452d83e614342964349853a0d225f7c43117dd111e23a844696f7144c5bd4cb1851232c2667c50718352f8e14e8be2978311245e04897803e225a666c4910af132f606b8cbc974301bc5d042678506099a636c0c718d92f160348bc497d3054c5f44b678a3a2d9a662c29507212dbe2908b6e98e303646624c2b879e31c25e4c17117910fb623983ec8c8712643214c058906301202ac06900a92c860608b2091330a2c615407d80fa22625b6c2951895115e1458b6c861b115c1864aa585162a925bdc227177d111e5bd8578888311042238bbe9997013c2508235156e19cc2e285fb0346113c1704b6f876a2dba664c29d07292c060b68b00998f05bc21f4cc586b202e2661c0850095330614c8390997f0a341728272997b07f428f80b89977008400f8141001602e265cc50107e921d603f806110ea00e20d6c17f035a00e265bc08105d632d60868b42996712d417b4cb182ba034e0698468814b32340524caf81062c7a656c07f16b932ae04282c3178d157e0408060807b05bc2af403b807a00ec2374bcd82462f32654c0810655329e25382a10ba3121c23741eb83d617441014ca58a46182a651c1a7194301fc0504c9f853e0ac25b4c4ff16d118e627284ed0a850d961b2851f0c720d8a5efc28d04dd06de00d8bde835f06dc23181ae8adf12242b74c9d8852151a5becb7d05a5326e0e38afc96bf14541b88b5e993301141654c9789da139429f460d8b2618341bd403384da00cc1384bcf813e2f3a64ac02700d2010a08ec3c50239324e1478022974300ac5d04c7380f2030c6394c4d821e3132648c5930b6e046a62fc08518bd320e175808100bd1e9601480750f4a320a647c2fb04d1323600280449793037c5e44c8b828a2a9c2044297852e096a644c2c9008d321e06f853d053a0e42642c2bf0655320e03a82af00853206014804298ff09ec1324c7d804e01a40294c7b8906133a63cc097017131de0498bca98eb12c4536457d821615f2639c0f715b90c6618c8950806712b42054031806200cc237457d86aa15f2638c29901b20d541c64c27833a01420afc15f184d2e8616d805284cf090c1ff82668afb03645d043b1876215f20d3c1a7035611ba637c10b174131b61a280ae98d703641aa80b681370d7404d80b698bb0bbc1364a8980362a2243bc17102d20fd243ac037034e0182429c28b05de2db22afc0870abd208e01a8ac4902b205c1e288148feb0f1442d47f38fe620b442981db0fe91fc603587e6819b1fc40668822907321d443b8281111d1f9662e87e510711ff606880c90ff931a603e802d00b9319e1f083e71779319606e839498c70a5412d47f398c61fdc0ea87f298c7075c0ec882e98c302040168c5f8586011a62ec15702a620aa43ac287050621d262dc07100f21f6a62cc2c904b9315644783c5113522660168060911b22341e288988ff71ff41e287fa988b22b461cc3e107c630e204ac095014d30e66228c5510af105c20d86e89027) (ReplayFast.packedGroup 6 0x1efc3e3474d87c20f8c3a8875308261d32420c43b09d6138c29f8ccb108135d622e84671ae935f622e846709f22d3c6bac2370361332e1f383e10876115422e84cf039204d46c084e30ad235f2420c7bd11592036420887c8f7b1ef41f083e30f5a20343e04bb997720a24143888697732ee444d4c4787c20f946234841911e0ffc4204bb5976a22b261ac3e307ce30a25dac84907fe220a3dfc3e107c61efa562c8ad10f20fac41e47b381ce03a4562443b88761ecc6658171186a2a0c29e8c430ff11ee609787ba8ee70f846bf87728f6710ec3d981fb0f6b072c5f747b3887610c43d9845d08aa134c1938a8e8f6711743dc846707c60f9c0b8814503622ed41f087b3082207b422a84e3046e29c43da821d10512ed63dc83e307ce05c40a2845d08ce0f840d88d87038e2ed2628c19710a11ee662887b918a20f8c1f38171028a0f84424883d027a04bc3a647b987c20f8c6ba87b89b0f10ec29e8c489afb21ac6be883c88770f8c1f081710876007c0fe4d19908e34645fe4d85853a34da6c1c1711add34de0b78d369b03117422a8b049afb08746be4c4f88ba115426947f9989e20020a1c3e307ce07240e381428f8b20c442a81d90ff11efe3e287be9aff35f410b882e9afb04bc3df483583b220d26bdc83d10a206343f14d79907a21840ec880099bf05943194ccb87c20f8c00d801908711f0e1f183e519951ef61f187bd0836104c3e147bd87c20f8c66f87bc9aef12ec4284d75825e20f2455c177025e2c1c45581dc9ae7150c14e8b1c9047025c41149c9853a10e20ebc1d703b227226b8c2990661347e0ba8d1e9adf0a6c69b4d6d80e235ae064811896070a6458148d993b6284c0c688d8981f26ec53183c514b9296e130852e88fb11f420b8c0f1675193652f8a5b05b6245217ec4b105420bf2284c5090c99331624e8cc49ad3104c3b14b4589fe2d12179c28f05320bca6b3c42919e935961478bcb06ae00341364d6382c60502050c1a701413586041808717c933565718cd5034531be06b8c6e833f126c0cf4d5f82da073269fc05d16ba060a67bc2a119ed29ce28c8d3e8f23145c3c8489d97fa29cc44e4d1187ba344269bc3e307c210ea0cfc22310c604f4407819e9a4305c40fe4baf92be03f448349a5814e02545d74905920a257407e89a499ff0b7c3874ccb852209ba5d9c39d14cd2bb626684cf010e0caa574ca0507d62712018c0310089180621b857484c30ddc36a413b89461804204813b04c1291e2838d271766302a487ca470202243a130c26119952b0628886ce8883086c220473b844e1cea540c54d093a0a7c57447ed8a9a1fb4576473188261cc230ac473049e2b0459d4559860a156430a8a8095832b0426e4c11839a08fa268c4a9038e13425acc50908ea105c5ac440388ea100c608855899f30ebc2c04cef85be1a8219cc3391a4d3386080891099a70a3c138465b876e196a662c5070ae52ed614d8b508bf70bcc17b805b07790b862fd82e09737009c0284b7f817602d428f8bea96e713fc2b34b6f83a2084a573c08305952b4e55a815f08150cee151833a936b0f8469048a38aaa2b4a0e7c28319f106060c081ce913b14445b9485f890e33fa423c47b173520a623d8b9b025e20a2406c4150f751e5e683807f022d1e4669b88628c9302e4002809700c204522e3c29906550fd623f8ae6865b007c19642df87ea0cdc16f86c6891312cc57743f587ea153c2e38665171e12241b88bb48b8f08642ae44898c92171a1fac2df0a4e0fd424483f507be171c16f88a30f221e5c1b8889d07962dd437a479187ea171c45183df07ba0b7c293879106e222741e58b3d16ea1e7c4da801d01be03640a3885f101a079442349b5998a0e4414e8b468f230fd42e383df0c930b7c57c879089131b541c5837711390fd6286854f0c92194c1fa86d506ee07cc29743f58a9e1434324865319c2153c28685970b96192432982df0f2e26d43648489152207cc296821508220fd40ee49b585be171c2a7850d0c96176c4da86cd094a2bbc33f822517f926d62a7850d0c92194c669461784461c222c2c01b16fd0cb600b832c85bf171c291860b0db6171c2fe86d50b0a1a0411285230a1a0ec454986bd0d220c140278179136a0b7c36c45858b0a2dbc34889b50db117f629183a70b01171e0ef86e08957124c18284bc85bf12841bb83c705be185c208862315190b7e255840b19de04ec13081a305be17f42e349b58a1a105c69489b5151935761268411168d34062918d00976b14340f98219176a14ba6adc305098135660388adc888711f42214d57860a0c1c3ba4bfb862e2fea212c4251531355631b86909aa70a242344d47863e351a56dc4a715b5354618283c69a9f12142fc4b7b82ee2dea6a0cbc9047d2dce24e8ab68883089c220855b1a822dca6a6cd4501be0f525bdc49116f5352e29284af0815352600c801703f9351e24386369a8b0f5466083d69a87071c11e433f87ba093c19f41a1837e068212ac48b1592004412a82cc96e711045b94d418cbe112c5438aec980f12bc60343f5825a0fd2670c1f319c134fe19b864a9a7b026405e4ae784362b9a212c4a30849077e10b81de85ab114c5ec82d505260cc269dc017039911363488231145227540ed893886770c7412982cc83bf07cc11385070a9e0cec22681de9a73))) (q (q (ReplayFast.packedGroup 6 0x2ec1b08bea85e3195c1788ca086570b8c031805f06620cac01b84a90ba110ae07b80ae86bb058c06b8c3516fe045440b8141028a2a9c28e8beb01720d7c1ae84fd180e074c215817d1721205e61a80d702c6002c0948cbd01720d7427e459d80d2163216ec4010b3a0b7240ac48d09fe151c11b8a70901b01c4640480985020a1c52847fb833606644f44193920223f40cb890882eb11e40ba81bf03251fe60f98b968feb031c05747f189fe1044209853f0a3a1d8a3f6c17d03611fae241842d19711fa61ab8bcb001a09c23f3ca4111960abc51d47e599ca08f23f0c46d05a11f7e23a822317ed1f765fe812f150e286a3edc9fd118e06444e247d982f2067a2c5c47b0b15175e1838a5c8947128c6b3421b8436175a3ebcad70cd62fca223c4910466111a274c24f09d111062898440897f124425f47d5890a2dca274ca7509d20fc23e9c5130fd91f460f981dc8f9f29bc309c61319891f3661b83f08f97127460d47c9843a333a3d1c10312a51e6e4ba88f1129d156623a85588a9315244dc458b87ba162c2df8b068b83211c10b85c08ee7093c1f845df8bbe2ff22d3c07f1a1d164e2d381188a53000412687f885f70b942c9411f904e004e009800100e201ac08f852918b61f2418787bf0fc21f4c3a987d904860ffc3b987cd0f461f3c04780f70f361f2c13482fb18ad1f2e3a987d906820d143ef87dd079e0a6406e838c8f3714a403887730f9a004c62d806b0f92047c3df87d3061e1f843a987d907fe1e8c3e780f70002090c03387cb0f360d143ee82991602319c3ea81d90fa11e8e65b87de8f37323c590477380e214a403587c9104601c429487cf023e319c2948071023e01ac3e487bf0fa61f440008c5b061e1f841f587530fb20ffc1f083e30fae03ec395810f0fbd14a603585290fd51d4e174859387c60f945ef45298ea6047a187c29b163909961218264823f01dc428400190f22db400040a384f6164a012c27f0b25000643c83e107ca0a5c000814b061e0f841f38135186a1f92000c30f10f222946238bb9104e0004443802501b6028c40b8c7315162022012c001106621fc012882710f22294623888700f2226c3fe8bd3023d0c2607a8b54804b21e44528c471891000643c88a5188e209c18488270a5221e44528c471772009406883e107ca163c00a8b110be6097443c88a5188e20cc41383c510fa22341e180d109d613dc15582c90fb620540218c9500021f9c411810d06de0d9c3b983ba8c0703d4609452990f222946238827061214a22a2c07f196914a64528879188e2ee441380d10fe9047e2da811f104d0c2603387f118b600b46444025904e21e44528c47111e01e462a80d117720f841f285290fc2163c00a84691622180c2da811b01ea312c12e801b0556010c64a8309004a1fa416c805e8a5321e462888a4861f21e445283e107ca1e8c3cd830f18b21f82187c879114a1e8c3cd84eb09c615144138cdf188e2ee41f083e504ba0aac16487dd0fb61f5429483c500f20c3a3d1c3e107ce052c3d1815d02ae04d441647a382960f8c1f3885d02a20514422430f87c20f8c00a8603061e1eac20987a28feb2c8c413479b8f36209c0388cdf10f222946238bb916451e6e4138879114a311c62a87f50ff61e6c42d887907c20f9c6258021026a20d23cdc82710f222946238c5500e213ac271854519be13dc1f183c510b214a40ae8815106621f45e9859b06de222c62587e70042208c6298367101a1e6a419c84910f120564138879114a311c03888151066212443e483380520f841f28bd30b36332c02147f5904e01c466f8879114a311c1f083e51896097444c801f0556028c40a80290086166c3fa8bd310fe0f1443e47f5906605743fa4a8382e22a0a419c15d02ae216440988329ad303e45d04cdf81a2033c42d4633829618cc3f247f180f21fc266bc1df0d3d332e155825c98cb1334622488b87c20f9412e888b05560b2464a87da963b0f841f18b1c81a709f40694b1d89962c72628c3e107ca3162456c89f0f5a21ce4568d77112521261f08898908311741f0845507c610d469b84d2905f023c057482b853231923e3c0850586012a3e0c26106f51efe0b081a90c651dce16c826480072fa41ff800304d11d4e0168b288e9b06e43dc81b48287117422a81430e9a337c267474d8e9a11542fc863702ca35ba3a6c4eb09c630d43a98540887710ec430887303c20f8c1f3874d08761dcc45687bd88ba119c1f083e30ea606c40e384350f7713ac1f083e309c635cc2a047b987c60f9c0b081448ee710ec275845509c610442fc85410f791d4e1f183e702ca05123a8c5b102311d360a48848887710ec4568c35087611741f0845507c61efc3a8874d099e1f0409e88130f7220aa3a6c7510f7e1d340f6846709f20f8c0dd820b0ea61f043b785170936088c66b47539082037c22a843b08ba133414c8afe8ea31efc3a884f90e9a119c105816d0376138c22a8a711082037c0f683e118ce1dcc0fe87530f761dbc10c88aa8ea71154420843b08ba13340e58299151d1d463df84e308aa1d345388c35087611741f083e7099e1ef43a8875303f235f409a876f04321ee441747bf87c2138c22a874d14e21efc23384f907c6082c3e382191ad21db23e3c86b0e9b10ec4568c351aea08dc21d8d810e9a212462888728ea3) (ReplayFast.packedGroup 6 0x1acc18186be855b08c43484239972e18941f8418984722a440c486d7025e272a0c4c14d0db613fc5388b35152208f40f88a77042e06ec11c87e508e2116c20286a512a6082c4d2854d092213bc53d847b0a7e104425f863d0a6206440c4883b13ae18d415686b48a63233c46a833d116911ee1e183d106fe0f2c11d8c870a6211ec46088cf11a622fc45a8157050201e40648b2288f706444ed440589fe08e40f88a71047a085c23d81bb08e210144a98491097e18ec21b8abc880b08f427f814d14e2114c23881bb17ea1014356453193ba064446d447b89fe29dc538845b15222cd4208847b0a7e1fc4277820a88f719645d883cb15ee24ec0ed89d6837305140dc442d84621cda202c8470bd61a9c31f84be87d7006c01081cc86b725f44c384bb131907c627f8b3503e10c5602d8c2c84732a4409c81f904710c2e4a9876e852f1cf4119870483e30e6c53b41e982be04e40e181b082ab055433785d917fa1d6410f884882eb144c0f4415582ea05543c181bd89622fd20cfc47b1699061628e81f082eb144c0a68ab90f0105563bf814d09fe055410b817717fa177454385c3030a1de423c81bd0efa2a5428d873f169a06fc0ba8775025a2ad4213819f0eed06f60a68b7b0ef106160aa8185029a1e043c1830509262a540de874083e3109c56941bd88f22ff42ee8631155d05560aa818512a61d620c2c49d0af105560a687790eae33344a9414d829a06f44e08a7d1832085468c8bfd082217742ed85470b2217340f687cc829b0a5c2988431110a306424287d514fa06f40a6818502aa13fc11f81c7039607c41858d0711e62bfa185c7d5029a0f2c1cd41f18faa24c40aa81f107960efa0f8c14d1832221424287d514fa06f40c2829707d230045d881f0852f12143ea814d052e06f41f481c90272221460c8a7d030a19645d8880313a90a5e4428c19090a1f5453e81bd029a08fc0c2c3e90cb22ec429384b703f22f2411b81390bf213545c483d10b8e019c0408925025e274c4c789211386273447d828302b603240cc81c082ab121460c84a702aa2f245824155890a0554315814d07361f520aac1bd176229f449c83e9180227540ec8a22829b06f41f48a7d1832087c24284b70aa20aac0a682d9062a178c1898adb1a4608dc57f8c01017e0614000885510622084438801302aa0a041854185894e329c1fc885f052e00240078184829b2da40de83e914fa3064442821f090a13fc2a883eb086230042168bc90a6608dc2028931149a0efc1dc80f506b627b44d58a4501a2275451f8a01029a09f403b8adc86b70d6c13787c30c0910ce006800f03a510b61f5843116d213fc216843315fe08fa219c9310772147c1c28542885b29f4526440588662bd40a343eb96d206f453e8c19126210142168b2d0a8e147c1dc83eb004200741c643eb87d204e41f5442d83f207ec11b84d5063b0c74191802287d728f452583eb13a1101649887d516d206f41f48a7d18320af426a81c9046e205409c8b2d1762147c1dc81f1926a27440ec8a1e837b270453e8bfd0a4e12dc4428c19042a27042ef8485085a17e449885dd0c5a06f4579867514fa07c4287869283e3149c25b8885183208544e085df090a10b42fc89310bba18b40de851315e619d45d541bd8dee1a6428b849b027a1e443ec81bd0cc210140f781f104fe2eda2efc5df12621e9a2efc8850f3e29f42ef89c1983224de10f86a0900724dc1f58802926f24dc0ec8a20932b0fac1418bb68b8f135426784a70b8d24964e0899513d6279c492815707d60a0c0648bb694fb2afc1138a7c95eb10c40e38637064629ba53ecabf046608c460c821f110a19e453e8690957f24c460c821f0ed624c4242888504462afc21886990952071c31b8d2d15af02045374abf844624c424285f90e9129f62548d4f038e10c46998a6f951e08fa528c93f1762298a51dc3a907a9280e1938325151e151c265823e8803056459143438a162ab43118b9908020d0c29549e9843e0e6c2b649b983a2039c106497189362f02286c1f30a1a14ba0a0c14102c605942a04953970e1b824a7ccdb006a06e248ac01f17011fd617283b884af0afc12b47c1818e0dec58987f488bf01e4297852b0f82117a30cc493060a1862484c3e10a0213f2480c0c900ee163247ec51d084e14042a048f1851a0ba465448859832121428e8429110a08dc59648e7843e2afa471ca7d18f9234614d83328c330f1c30c84bc8c030a8c12545bf82ea18042df48b7916e23541a288d0919b020c0e648cb83da151a455c53d04810abe4628a09055e280a446c8c9031a272a39dc2310e7513ce0a38b8902ca151a272c4f709da13cc2728d3091170a6457a485991ce0424080895688d711ac42c4887867a00022e0c1770b8121fe10b88aa8f23088c3c8426584f209923f4c28f0fd1169e0d485a690f3146c67c485b80d22e6a19dc48706750b5623082d490b3116c5b044438a96110a26ec47709b9028e03c80a290a30abc406484990922a44352812f13aa04e40b4823982ce08e2424ca291522309409b89d5119a062c5008caf041a083c273845b14e120d64de8a4d02022452419c96d122203f44dd482d81f2238a411c0f712d9205e26f84e506cd1f0606880cf0a5d197648a865d12e119ae3358d248ba30d545c54361962a1f0205ac0d7016a)) (q (ReplayFast.packedGroup 6 0x1fec0c944059aae1e346ab83030f090d7625b862a806700cc1ae43f1896e0fc420283050d5d18ae42b86f88c4f0a3c139461398f2045a092c125026d17ee2398c09181500de0038037187d0c96192879c8bf3032456e45eb850609fc52745d58fde03ec3e245c781b231e22e0cc6702ce0bd65b884fc854f2d1c14e82a680f70bd403d44ab94ae09e4529435d86ba2464062891c889f113c48942f580ee12aa03dc4ab00f601cc45d427185ea0a3c138410991ee04244aa459d8b3a1cb420b872a821304244d4441d883a107c20c87b68b731c64386871508361702158cc69076e01f2081c2b10205167620d873085f300ac02942a7887a10d40b5862684e312c417c82f5054e09c22cbc079050e2c8a25cc079023616d42db846901462022140c079050105ee259817a8067032425c400f8262003c09180328b23009c07e81bf00a10a061408b2280ab167458b80548acf267c48180fd12b514c64cf80f712b5146642c890b135603f44b14327864e0d9a287c07500f222fa256c4ad0f390d7606580c90182253219ac35d06690b864be88c710a22812158c2b105c2040407f88dc895712ac0388079118512ae45c8075133501a625588ef00d222e2001c27f0005040e4bd88f90206255a25fc90d01fa259a25cc0cf0186246a256c4170f6112ae038806b116106ce4c389b301ee259a01cc17f007206ca250c005017111c60368073115d115e4b980fd122d113e07e896e80a7014c58b875088930214199443386be02f2205c5f9038e30b2204c28f06ae03641c9440385021e921efc45508ca0b421aec15302ba264a19ac99702a2268a028c11916320142193c10b06c5060e0c18010864b1eb418383050ef50c6610b85c11a3a20a2170c94512ea03f447442b18562041c07d810511bd0ac63cd80f901ee2382044c2b1011203dc47242b192f2022447a42af92060b6c50342858fb62c3c446404f827a098c027425d827a100a11cc0b301c108a631f84aa844f0a4c199421b875631d2102ca03064a0c9c3238a8f039208fa101c4770c6217d41588d5d0979074e0bb821a809f013c2508ae319aa175422782e0835f0494098419f811e0a1413087c0830b05740658bd282ab0afc66140038b7217b4001414d810a0a4c64241418c263542044c0f90f45015e00e8d3a8093012402b851b16b613fc2a18a95045205345fa858108a62dcc1e58a89071a007460840578312087c35082290d8e06240bb86e1042a0cdc02b86d907be1f4a02bc1890092015c27f84790dc2144419b82150a3a23f436b854f011104a64e78a1d03b224ca056c4b50bf5015e0c4821f029a1a9c0a682290d9a05343d78519029a062410a8049043e0cdc11382030cde015c28787a880af089c28e88fd165a104429840498452062410a814d03da01242b2835d00ae02b437e86cd02ee0cdc3e983dd07be1bac09486f0815b2a5457c86f10f221a5202cc3370a3202b202bc35d031201242b2823703f608a410f821502aa06140f6814102ee153c27f8551033e01645bd86d30dee1a6419b851907be2e3c2cb85db0b962bac10281dd0d1e038c0968056833f21fc4148413097234e437b418588f213fc28e8129030a1b4c36482270b21061619b8519030a0f742248d390ddd06160bb854f0fa6165c0cf86ee81130f740444057835e2ad41fd8057150505561ae8189046e07b41148215152a2be434881418a9e06fc111879110c621343658a730bb504a627f8427030a103453f84ad08ad01260c481ed0452087c10a84ff0ace2d8c2298471091a2fd4024833509da292430282390d5a1a7c352854d025e14441ee8597143502262cb8b4c80b3171c3524049831213fc2b38b63091a11540fd8229043e154412e86590a6a13f4094804900b20e3414c81410fce055202cc18909fe159c246821f0aa2115412e853509fa10cc0fc8b630a7a114c5fa847108b608dc0fd81ed045208540a6838700b217ac0d881410d22022431a85910d6902261c384fd0252012432c802301122c0c15781bf0db502260448319097d05060c484ff0ace123410f845317ea18ac3024129800e074a02cc453081610240948aa104da050402c8c2c8bd704a40a2425d831213fc2b38b6304ba154410f848d0bd60c2a31ac7630eba1d6c20988288c57062427f856708a62fd45b181ed043e08543158239844e08e4377462b8d4a08e612782388b8f1bbc37486c902ee0f7c2e346058d72089c34d425d89fe14fc28e825d0617310c685425d83122d8c27f8567091a097422d8453046e07e4007814503622fd431d862b061516fe28d86050b0110b6055884b01ee03f4475430b8312087c10a814d0ec610b40c4821f029a0c2c3b684130c6910b6216812f0b7d18ae111862a8c77062410f86e10d4205345fe8af30cea333436d46358312087c10a814d0eda1cf468f830a8b7f1d9439a85bf0ed517ae29985ea8c57089c3a4462580fe008a302c3bd037a0eea2f5c24d17fe000430241d3800a074a1aec937031108a60a686db0312087c350835d03432a541d88d010d021af434882290342203c5fe435d831208545bd86e0835f06bc1ae81108bbf28ac12f8a308b8f0cdc3e94591842e1f72078cbcf09fa2b2c0784579966a0e6a298c7a11a321d9225fc6e10d8e1af444e86a088f7299452f4405860e0c0436043f18dca) (ReplayFast.packedGroup 6 0x2e521c8c555040e1ecc27e43799642168c2d88d6a85fb297c5358a1283130624488425b96c60a5412d865885d318841f742cf8e760b3c1118770859f1cec3aa41b188a6116c0d842a983be1a820eac92d1256075449142a395761302138cb2f137904260408b5c808f0a746118434806700cc63a80330212011c59e8b8b0b8e0de2023c4ab096e00cc0848047167a020c31f81cc836f0a7433140478b22042425b84ab008e09c40db8033054631d45e142a380662dd425b864708ad09c60198a66808f12ac084803316ea12dc02382fd05ae09c40dbc2c30acd011e255810900662dd40db82cf05320a8c31382e705d20aa40238ce907150a8e16782990066042425581b70b222dd459e8c6905fa12c415142fd806612ac5ba85910d350b3e255803316ea12dc1eb86e685470bf41548046836f06dc04283d6821304245c5810901b212ac20f838b19820e4414a82cf15dd042620f84ab00662dd42c88b3d071619d4084806300ba12c42988b408213042420f84ab07160e5c1e880330b222dd41b68ce90c4e16fa084c033083e164459e84ab071617ac5ba83d70622351405f8d4d078612dc323869b021224144de841902ba0a8c59145eb87ae0c4459b4591895600cc59e8c750cea341a20fc591171600cc63a85ea8833107c20c86f28bd712ac2f584b700662cf431f8675039916fe5ba864d0a3216fa2f5c03316ea2cf42c884ab096e0e2c33a864700c619242b385ea8c93351467d83d68bd7115c34d45bf8e361c645ac871688e311c42c04591895600cc59e838b0cea086c68380d90c91159e14c83d10df914de67c847194da13bc5cf406988e201a225fc3d1065112ee2c8896c811302244c544ab80662e4a227c299059505ee11d816d0c79027e5d789a6806705ec019809f075e03b20bdc09f07560ebc019857d19a205ec14042cd92b603fc50042818a321a020bdcaf9196a15142e48019096605f461f409f871600cc0bd83af01da00cc140802f02f60f2c1e783af0a36154c04f853b089e0b3466e444f813e14f42274457866a115c2b384bb0955027e019817b075e0f3c1e58281097e00bc28d82cd0aa6027c29b8cdc813f00cc0bd83af079e0f2c14084bf013e146c5c28540813f00bc28d855317a22b1c0758bf5013e338c4848c62897f0a0466c8032889f00cc0bd83cf07960a045e380830d7d0a06019857d02f60f3c1d783ab17ea12cc2e483cb17b2146422741bd80022c8c140827910f905ee0bd84b7151206f2151c06b00e222ca0bdc2a302f614f425c8032854716fc28d857f00920a8c1cf851b076e15fc5ec8692897332bc11f417b82f616fa027c22f009d12ae25f89b282f700cc28d857f02f60a8c0248caf0d910a8e024867a82f70edc02483990d25019625c8c910bd612aa02fcaf902f500ce34183af17161a0c01983af07562f0c396403380661a0c1e783cb05960a541d583af00ca0a9433a805f0d5d096e165848d16c60b4c151825a8d5f0e4406c8683075e1cb2032c683075e2e2c3418033079e0f2c165829507560ebc1528a9500ca1cb2341c4b707162a2434181bd837a35c2341c38b0d0616fa34fc2a119651a0e1c5851b151200cc5498683056201242bf86af151e0a5434f43f187e22852364c39d0d7d1abe1c5851b0afe044406c838d052a2d6c34fc39d19c51a0e1c5851b006601242bf867b873a2f6232dc4e309f213dc01f447180ee11c231dc2d70221165e4b9895b0976259a1f8c9e107fe281a100c1e703ca288a0f0c96312b207844ae4189978a235a019c03307960ebc33d403380660e2c10081890745080610084b715120ccc3658596840312dc5448333071600cc32d839b14f20fc45d28985145e2904100863b0ed21a742ac869e8cf71b2c34045d78a7a1afa2cbc67b0bae1a0a298c00919a506ce19a835b01ee06cc29884bb12e500ce5d88032820b165c4bd8957020a26aa31ac63513522554082897a8d47231c46d84bb11a5165e2cb898301fe252a2cbc0fb16c900ce01986af07960e2a065c35d14c102de37c892880671abc1c583af07560f0c39584b70e1a339434086c915ca195c0d48009000a2be467680b70c8e08dc01980cb0c6a1a8c2cb815313e91b261c583af0d911cb6081868081430bb4050472b896e1abc386838b07560ebc33a863f0d7e0a7401180d9085a113a38ac0df047d1c3614c83cf0dfb24541c946f9928612ec49e46f781f2242a373cbe30d7d164606188d70b222442372c15915b91afe52e8a11097629a2357c6bf07960f3c1d586af089e1b2e5c5842c8d932e2c201444f889e297235fc6af0b7d1ad65748a1486670a6419946af875e196c1cd84b706521a4e1f88a5c8c57084c110442d885a26ea298c53112f910b641189888807100c216882d1095064e31581930d2627fa19ac9bf133d0aee5bb82ba81970cd406546a3930a03dc4b246358c6a260407b89608d371a1c33f867d16be1a2a232c45b0fc10b1e5b682c6859b2db416642a5859600241528b7c806f00dc02f444f8cfa0c0c33d4109889e0422166c45508ca0b320c1cc251372060a34ac4670e991a4e0ce89de8bd712e42f58c908c7f008431f46758036005c1c84647853a10f431fc01d0721100e21689468197247c45e89a1136225dc4d680cb080518f606f81fc8c771b9c10c86a28c6b03ec07f89488c57)))) (q (q (q (ReplayFast.packedGroup 6 0x5f464d424b85260a3412541af8d5606bc37f42a786ee1f3a13cc337067d09ae5f7853e84d3055c4ca426580d60be212dc08519cd0926342868b082a1a1a0ecc73305be1c4a0d5c1ab0e0106de16f87048143129c18980a10bc506be0ef870283570b7c35641a581020caa081c4a91a5d01ce081899d00e622f2081c07700e2231207ec295089d03ce000828304f22202018c04900620e7445240a199460bda018c0a1006103c652c8bf113e902de54b84ba814302841c2838315fd028607980b70706147c01880a1042a0db407e84d505fe03c435984e90dc503f605b83830a3e00c4050804907460db429e8c0114a228940ec89d881e7012436f40f196661572065c6b909d21bba050c30d0a02120c0508877085d02de01885bf09aa0c8c1c18a6e806300c436d40a5893a12040bb8bfd15022bcc26c8b2a81431fac28083f316e20922023c001049a20e4412888f103231cc4054031808e00c463383e107c612dc11b87bb136a1074050800107c20f8c25b8341107a218441389b51126055c0678013095a0c1c13486471151028625b87bb053213ac27b839501b203c424c8753083e0daa018c0b7014a00c402384b70092087c07880a116c6175c1358a6706aa0ecc076835d0c6a1a02050c4b5009216142a8856501960d441d980a10d3e0e6a065c39b0542069c67b40b7814a03cc1a980b7008e12dc0248a9301e102de05280f3016e0d441aa8031008e12dc0248b6301e210fc60380cb195e0b5c08883be819712dc5b1843f06da096c06584b7064a03f45238404816f12dc02380a5009203c410f855101e6158c54d856506a20db41cd81030b22301c05b4141995e18ea05bc4790daa02dc1ae861882070d441a9834b053a06dc08184af081e0ae40d282c6820705bc0db8cc70a4a0bd41fd40f394ce0e6c052804901e6011c2b28551096e03c40d381ab0b4e158c60a821f00620ae436a81031a962d1c0658305016d040e02384b7053a06dc66383490a4a0fec1a685c081e702942b18047182a087c0248031037612dc1b680f3028203b40d78265054e340c06c810284cb297c41a86d5060a16e20d7c0a5096e011c02480f1182a0db460383570205050608b856706b20d3c20c40f3814a15942b18049096e011c0788c15043e15441b68cc9036e036429284af022e03cc081c103028104de64a859f10b503f617e8265060a1df2078c3eb00ae0e52052c047046e2ecc1aa839d12da28940f18a4880f703ec526406989fe0e52018c4b7008e0a64617803100d201ec024821f072a007405283b301d902960768087022e016c0e6407b80d2011c25b8299185e0e74533841f07660a02034c29901b217ac1aa8bb2806312dc0238299185e2f8415082d90556021c03d80f100d215445b18b4505961234135839500ae12d40d380310ace040c0524069842a011c0dd84b7053230bc07883b105fe12dc1b680fd083e0ecc081806881fb044c138806980d21a32078c0f100f712dc0238299185e2f8415082d905562f7416082bd073a15442b18049072a007402b80d9034e12d42b3810308de06940d78acd07f603f4052406988ea156c33386690c62162426083c709221ca2023c07b096e011c439829900d22f741f083e7026e35ea023c4b700d201ec5b684e308aa0f8c1ad804685fb0c1c13241b39322065c0cd88fe81fb10d42458046816f1b1436181df0d3901ee6a0807b053219642f840a58b3a19f203dc53b0cb20d0403d80fd01ea165c2c280a5016e030459085a90b460cd42d8866300ee046207ec59700f61a0419a80fd01fe0b5c485407b80f62ec407a83410b2e02dc59085a30b621a8c6b6833480f70bf40348353069601ec0d9839d0ac60fba134c58f002a179c2f982688cfb236c5e2891684d3090c5ea82688cc7282c50a8079050e16345d48153138a057c4f0465980d20d6e024839c83670cd41a081b306b6165c061808f0b2602ba215c08f0855191e1a8888280d3191c0348715199119264ed81d91281107e175841e8c8f1afc03482990be31c541ca42cb96c610fa12dc25b0595175e5ce843502ca2b32034c0690b7f14f411f406980d2012436441b3836614ee1aa82fc82831b54345868f028219f229bc3af0a6d10ae061842a8933117434a42578526095a23ec169026104ee292813a85bb126416e42e7891e11f2132c78f06061e1a034c8a500d203c61aa8a6680d30e0c56b80f100d2147c1c1834104ca0b9c29d823e85cf100c1f7834b0bad099616c84b7114e25b45d8893f09562c840428c4108920b142d48a55006217c4173826514b10a5e11a822d052d01a625b838317b6107c28f85bf0b020d5403445bf81e216fa2ebc90f136d16fe1df8a6687df0fbc07640f1847e037c323823f01e20e0c5478049010214f436440f181e208fc06f85bf01e2175c11f40f181e22c7c2b34535822e025c00840f1847e037c14c83950a7614d42b38649022e0d3c1c888a7114a03c2324c57d00d1191e664839505321afa310c07700f228222f5c0490729029606e80a48b7f332435f442f8a0210bc2a04591968e2ad414a8b8d16e1159e0888355022914c61d98a668957235c49f8911095625b225dca2512da07944fa44ab91c62c82034c069137612ec50844579402256c0f189fa883f02046b8441987de1544078435986a60d6408b43ef8aaa) (ReplayFast.packedGroup 6 0x6e65d381bd037105d6330813d0822232c0ba424799fe1c8a120c1df0db9084620c86da83d30004253845b08da07a20fac45b08c613320dccaf9096605f40dc8ab083d30bb417b41d381e6084a0dec545082a2d0a0c8c00d014d0046612801083170e3c28c415197e619942a5848f082e0d0a0a1c2190d4104965498690823f15c414b41158a0e2b02079c4e705b903360008539016902fe12c84d480a30ad4123404b81a20d82023c535022901160358050807f04940f4402f88fe074a000c8a51152011c01f80010f8e319c0c84013810e0332000c03f0026062c022802f046e011c4158c670316000412683e1113e2b14376402f807e319c022804705f603cc02580bf005e08dc0e3821f028618cc07684ab01ea047c2568add0481033614c8b00817f011402382fb01e600fc3e38c6709d613c401782370392071c0a18633019a222c05f80d9023e196c12082eb0a662cda066c18b00020f8c44f86f310020cf4421404b808e1f1c00980450002093427584f709c600bc27e839f10be0e441df404783160844022c03f03160c3c6c2801318921b5201fc03f0316117422a84cf188900fe0c583e307c2129421a401380260f34454402f83163112009c4ff0026310c04a8a8b08921ee40c580a9003e34dc0234013805e11542718a7107b2012c1cb84eb08ba004c2bf843b02a2319c10f823701da043424c869104621f12009c0cd08aa138c53883d9078613ac22e83e307ca0114633803f043e08dc40d857f0f8a175412483ad075209d40878013031600041268499059e18140de81f5102109260c583e107c619e43428249063100fe22a84e314e2011463384eb08ba13dc27c84f1007e1efc11b80470afe1f143de82ad0875012e1cb818b009500be017834c82a3144422440478316117422a84cd02a230e4023402f885e00ba108c45d08aa3192022c18b000211741f0845507c6134c21a8c3911360cf43ff402f842232bc224802f031635240224211849e119c27c8211031611741f0845507ce0b1c5de87f318ca062c420801f02de062c0fe42c7831611741f0845507c6134c21a84c710e60b1a257c01f15b1093e127834d869a0e82224c18b08ba0f8422a83e309a610d4456424f831611741f0845507c613f465784d3086a21cc36d4241895e207a0a8c15102ba054c41f415190ba0544422418b89b22ec4261818b18ce09020c8c86b0fc6064441e424190d620040ed883c8317130c12084c3049e204c0c5424f89860904127844905861442224c4c30482204c26c853d10e6313c000824d07c22b14375418b90ce213c0c58836849f229429284d909d6138c2a0824f0532115422e84cf07a21124288424f8a4a21cc22e845509a6093a292c4c311561362261c4c3114914464098d7a849f00041f086eb049e1ada261c4d9006213ac27184c301ba310c288852480630dfc0184525871a0a742a044c389d6138c29285290986149411f45298a4a13ac27185290a8114ce07a8adc8a531364294845d07c211541f18c6702d6134c4e445299af2149628883e307ca13640188cd30a7a204c000824d07c230d45da8ac50dd1144626c84ff879622a227ec46709f218aa274c35f0175136627184eb0a86310c29444c790ca221c3fb40cd8ffa0332261c30f0a8112d61c58084895f20740f28804895b12b440f80c5100912b606180cf100d12ae08580ec894b117422a84cf047e360c2694103985a040a22cc4a508b10bb617684a705d6328c269448d94860f14522444583920c720f0c1e103c611120dcc1c30371122e39c86170e2102f600280bc820f041c08080fb11d9012e0258ce5082911ee1758b36840327b410089628077130c263803a88e70b0c194446f858630f222cc4d50b56134a227c85f0542193c05043bf877632941df41b78e121cbc3c88710830706dc11881d88023060c074801087230e44110402582a60092222c1e713c510fe0be8afc836706cc50089e1033a240a217c0a9014e005c646441f969e07321c2c149028e001c00c806087070e141c18022833f0f140cf42bb81060aea20ec0df071908a6556844504510dce31183730a19106628987d685d311cc174440f8a22103a20acd49047d103e24f8231171e34d2202c51318350fee16f879487e72a7c11d43ef85be1e2a1efc41b0bf50f1e20d8318872b035c5f6436b8a0214fa1aec3b718e90d6631484bc85bb13bc2a1426384c60b7218ac05b062a040a1abc61302290d4e22c846109990d461ad838a869f358c11d434d800209341ef41b7836e1c2a1a5c47b137901ee03d89bc848f0a4c1234349805200ac459433585c613242628ca284b30c4c2538c7b04b10cae0e38cac864b021c26588d0864714e429984fc820f25ec47c810713550626262818884cb03e413242fd983e0ca2042c0850da90be6068896a84b70dbc367413185f20462042c23d010a08ec06b816d01aa02e4005813113b228d40ed893e8197032c381408594ce02141de811107720bac60741898992096a042c08514ce042c1de4085812a299c1de83b901ea043416c80850556062458f8c0e810b303c04283b905b20ef408680f50fea298c4b68a59068a12aa042c085181d0be606880c312d10bd610b86a485831a4411882c08597087438142c78df60864353405380d6014a042c085178d0b06117868e8573)) (q (ReplayFast.packedGroup 6 0x17c3488af9033a051c4f04093933e283c17683c50da9023604680e3009a044411f8093153902364cf892900d603d46b58929011a00ac07a85b10b5a039200ecd1b003902fe1758902803b007400c802113f62a840b4817113c2271450a8121133e04fc05f81551416079c5038245055628441648a050d6a090c12885e90bca16f42f68be904ce065416c807d055d09165058171017e052c00c8bc712fa091406180c912b62a2c494424580f2163458b8d690599079e4fd8171027e02fc4cf8155141601e40a5853301860344064895b141e31dc4944155827e0084176815508de28420aac9fb027e055401082ed01ea267c0f38bdd1421079e16c816902e21ad450280bf0032008400e8aa113c228540a582ed096e178c5e382f1175a25f44818bbb0b4217bc30e846904ce108c06180d1140e149c4ad8409141d02fe50a82ed050e0a0c13f8a0b140a281c0a68c41048a02fa09fc9fb133e231c0b489c50032008400e8aa113c204840b8814b01ea280409f890303ce256c17bc10f14250bce4be82eb821a284a0f3ca010032008400e8aa103ce278209fc07113c22854013819d184e16842dd813f03ce0ff41f8895b0fd2283c0688d52834b0bac0d242f180e201ac16688c685db28441768a0f0796284a176ca1106da011a166cbad120503ee166823f01f60c22171c2eb079a0a4c0d240fb812e25f407d8a0085bb0b5c48142cf892a105c1ac8d28840b132c1ed40a186fe012410280a0858f0dfc10b422f890e129c11785e2814302841ed42bb96d22aac4a880a082472a640918aa719e90406080819b00890ad61cc840284e70dfc0194217808e0f520a1c143042e1da2138c2b90c6e0b8c112426f808e0f4a116c2310a263432074c0e900921b74024821103b21b1c4a98b3911ce1ac41b883370a9a0cfc36b4211970e03a2103c6d7025e0f7a0ecc1150da6142c380411f89221f22084c04707a204241c0837d023d060e14e835305e505461e5804680f701ec4c5410982a2011c08483cb0cea18fc1088b3d0c7a3042084c04702a2042431f83cb07a2060c1038c25176218f40ec4207846e2ec40c081d98cda1924513418389aa05ce643823e823f2bfc6a084d68213054402383cb023e042456881d882130f2c0848675171605ca084cb3d0211047e02383cb02a215c40c1811f1499060e2ab8d47074105ce163827082a3011c1bf812b02a200cc3704151883204ae09586da82730ab434c82230d5904ae0238389070e0f4457f85bf09ad047e08f818282131c9c1fa876a81cf1d9416f87ac81130fbc3af4047808e022405283af15a20e5c1d783d90092039c67786dc814b0224023839702121b84095854d014a1af435884851672087c36b8d43150a12041ee87730d2205cc68b4109808e1b8436d810902571a840ef812580921b72084c0490dba2ce45fc86d681cf12241d78d010a6e31d40738035065a02e408b40a5862e13d2044c0890d420294024804681d31a8402480a585be1b72044c047170e011c04480e90d021a84370822d072e1ac424280490dba085c05285070d7a2efc18b8d5481d3011c044839712a61ac434080490dba141c59c821f0dae15a43b984e70c3e2d3c21b85770d21022602380890dc2012436e86810db61a84693822d0cde17645fe40898092254c59c86db0dba0ce436b404781420f3415d8ad101420aec044804709120f345ba8b931a02086c08480810abe341c00280e9017104261e68357022e03a600f801d01ae10f411d81f3042a195435486970446042201ac0350abd011e24483cd16ea2e0c43c8d010a6e33e4103820918ea2b4407484df09da157c1ab801f003a0cb4139843d028e0af4300887b008e04e4095408981420ad404441098dfe0fb4354408985ba042415d80a1079a022409283cd167a2dd436e826f0d2104961e68b750aa6146c60182cf07420c8418d8a8f024a0d92044cb3d16ea0bb40a88b3701121a3434386890d16097433b415196ea0ec4138868d0d0e1a2433f81510d150bb66018b3701121a3434486790fbe19da16ec10901420f3423882ba84df1b6436d825d0dbd04961378125001a2d52084c0ed01420aec1e68583021217f41c7865d0d010b3e2728c13017634f42a3890918650aee15d86de858f2d7432e42638a2a098a15dc0a104220ad618f83a08543025c56c8b55112d084610886e0807708dc1054001800200ea14bc001072909d600082fc84b30004191424f80020cd20c4c001031109260008bec8073000401c40b5800202d2119c00105e1069600081a4845f00041fc42258002228a0d6c001035906e60008874834f000465341758002069a092c89715c102861d086df01421b7c1ec83af074e1a0436381250d42089410c83ec824b0f641d386c707561af41d7868115f2060436c804f0249028605086a108821b82050c6e107b202841d686bd03720f641d486c7066e152c11781750db508be3358bf282eb121c6a38c1d0d22103c36c40a18dc2028435e849d02ea06e636e8d13198905d634084470af608cc36d86730ce2121c6a38c1d0c5a174c34881750db1028634083d90aaa1b8405084470db5049609286910a3606e2050c3ad074a000424383c1045e0a8465384a70bc6028460282bb11321192117c001090e0f0422784a70576178a0f9c3fb0ec106f611781f315e1) (ReplayFast.packedGroup 6 0x9c04788c900aa28cc13e89a701a20f0c5868a35002e025c15e8d04802f28d4586886f002e0b8c682409794320c940438a390a0605742ca86111a0a097c11383e9096e108a047c04b14322a2c1aa8a3306be28b413e89a701a2010402a83c3161a313451a8907058632ac4bf80f90dca27f41928a39196216846828bbb05b20532013c04b134e010405980268097023c025809715160d545868b551a0a003412b404b812e0d54519835f145a09f44d380d10682010443780f50216043c1d983a912fe28a4483804b146a00ac58682c308e604040c489fc812f2a2c1aa8a3306be28b413e89a701a20d04020809701ea042c08783a912fe28a448383490096040458689fd0152341204bc355134e023c5868b5712fe1a0407c8b55120e0014641408f86aa015651a80470da9010603c807100d628c44648c4d120d009e50c835514660d7c516827d134e03441a080f50752012c3728b0d13fa00f456e815d1471007e06a892e802f241c4d38a19003a009c07a80f9013e28dc4bf804113ca066404b8c6b1466241c0ac89a7019e01dc56c8433003e005c516827d011e070402a83c3161a12dc08e4041812e31ac51989a7003a01040ac807715b210cc51680d3011e166c1e18b0d192a0aac1428915084a04ca013c027008200740678045032a06644f28bcd0509058654883a2825f01e40358a351462318448340fb9432078c514408f84fa023a054c16d0526021c59340a582c2222a049c00d18b9003e35e82070126003c36f86dd053e124c23b8bf30cce19942fa86310b9a0acc260818f031a1f42007c0a50dc2024c36f8093096e0aac1d0854d0d7a0a7c249820708ee185459d86d70cce17d431882b30982061c67884430db222241948427001d029604982ab0742081c15584b7025e029404980fb0dfe146c35e820704e6124c23b82ab096e297419680a91a16093412f8c9f0a0217dc29f8645181903ee05286bd0926081c23b82431676199c2fa863109ba12f412684110dba09cc1858546814b024c35e80a50daa09845b586de814b02941d3803314c60dc436340a5840e024c59e8b750d2211dc05282cf0de9029617386d88127084402486dd01f6081c15584b702ee077c052809314bd077e2b780e903be1a820bbc6bd053e124c103821f040605da10fc6d50d7a136c15386ee825f0ca452e40fb81f6012435e8211042a124c380821f1a721aa207dc207055612dc0978329112a224410886d50d7a081c07d81778ce63314370412f840e04bc0a884b70556297c25f8046825f085402486bd053e124c1038211043e2d8c0bb81df025e1a920efc1df078e1bba0bbc6a90dda153c0bb8d110b16173c0dd8d1b172d090e15584b70652081c52e40fb853e124c23b85f50c621144159818701f5029619484bf0149081e18186bc83ef25440238aaa825f106c09782e882f726e4008413b88321b4402486cf01d2335a090c0a507a503a610f8a91009203a436a81210db903a65c3856b014a05ec074412192a604842838377040d04864a9821f0092090c15588e70daa1b6c2b484e7169e1a4424f8a910a9a1b7436b850707920ddc1ee8573024219c403c86230c962a340fb8a5b0a12117c19b841102ba0a1c36c86c702762b72121c243048a09440f2804684a3087c2b686da848b27a436d4243848603a44f442438092087c54889530f5a141c2a687930f421e041b88278845f0ea410b40a795162ec405480a706ce007c5a940e381c61b52007c5010a3a2d9c47e85ff051610340fc800e83d313541ed81cb039225420f3c3af042d07960f381e50dc20e9c1b441e583ca0f441e78a6683cb079411781e907020df4283836d09ae104429586530ca2161c21b8b3b0d62351c2ba8690845f05ec36f41e982f607941b6850d0dbe1b6c329858717e505ee0f3837f02f5079e67781e586fe1b720bdc21f02f608f20e7c0d91115067e4ec8bcd13e902fe0d38313045e02fc232417196ee2f9209bc8d7026e24420b4c4910545055606182f8827f25644f7834513e504861978572823b0b64198411993ca079450c410d84b2348207dc4931ab5039628b897081c7098412d40bf913207a2049c3cb0149023e06780770801023624689aa809b26ac37b8982802b0f0c1218157002a17cc2f081cf060e0c041348c7f0a4e0d041c5401d933e03ec340804d12060bcc0268903017e282c4cf8093118e01c40718b11003a283c046895b018603d4176808f101a0aac4788a070b2631b205fc09301c62c4400e8a0f011a256c0268903133e03d417680bf12fa0b840cf8341068a284c4298a06817f013405f40e3809a240c071802d0b660074507899f011a256c06180f51422317c50580790239038e2d9899f118e01c44cf808d12b6030c07a8118803b267c00e8a0b011a256c07a80c301c616cc03c811881c716bc046895b009a240c509810d12fa023c07a8093118e00a40724093809a0b7200ec08d12b60134481801d1606037c4fd81e31401023602682f712050136046897d009a267c610892900d603d40498341142615f41bc895a8127013450882ed06a1014e2c98b20809b01341a0808d12fa284c085895b133e283c068806b01ea04642d884570b462a7c5908928809b02344be899f1422024c5058cab118e009c50780d101ea014c5098a01009a007417682d90772))) (q (q (ReplayFast.packedGroup 6 0x6740ab819e802301f400840e580fa2eca06ec07d035d035e03e814281ab01f416540d380fa19ea020c07d0081033e03e8b0a819701f43a740c980fa1bfa062c07d0dbd030603e86f4817f01f437d40b780fa1e62058c07d044102be03e874a814f01f41d040a580fa0e7a037c06f03a9028e1ea888b07ad027e03e8724813b2cdc1ed409b81b2045a048c167024d01b624d8179032a07fc2a5848b027a145c10c862f03d606dc3ec85dd0bb603140ac85c50c5a2e3c0d1866101ca0244036834704fe2d2204cc519012f172408240938a36039a01cc24f166e00e4641408f8cea012a02cc60700b1022e1ce807d824a01f407482a880fb084437040798d62003c36d4039895200e203aca4903362442026c1070099005e06b801680e3056c0a789f8807305fc01c81ad036901be0eb89c703b6285a034c48705a10196000823e80ab02840fd81f900aa2c6c643804a80ab07ec58d81e88097011c1ed4049999e1b72016c51b06d500962c083b71a2900461108024800324c40e581c9002200b41ad8000808305441ce4029875e1b5200ac3d1008d000600080110475000602080010392012400a81cf0b8e03643da80b903ea02643154015802212ec00a804b0022071c0248bcd0fd61a4406582310251005602a81cb03920104008802d00020c340e380fd19d600a406c801505020ee43cb4015890e01840dc84c50029015602080110972339416b802901b204443964029890e072457f8029052a338c61d404b8082072c0e480110002071c06a80dd1926128c05b40418022151c2658c0f0396072436a802d92a2011c1028546802307240e5804103ee072c5478431008207d41a981fb046e00040e38049005a082c10784e709de13ec04e8c7904d62a8c0088d3f073a010e4198680805b08dc016404183f608dc00081c900922c6c445831d07460212000c1c90396012428f8383000208dc54781fb086209ac64b84e700820a3440b800d028608341938b568083147c0e581c9070600040fd826b09ce2a3c2188237014201240fa820b02862c3436a40018392072c1c1830d0a8e2fbc02080010086025411c4043812a038405880ea8083012411d82210392072c1c1854709962fbc64e80f30c72147c58480a1061a071c02482130082010c1d9846b05de02fc1af839d056a303c38e4043814e08e436a82c1011901061a586d4805b01240124029807a222c2a3402783c20802012c1430019005601682a4801b00340128b0d0029009600a83c305fe00345198079125e341419e8a35057a05842ef401f82b6007200ac055001b00344af8079125e03044368869002a0f0c4d3801f004e009408d85b10b462c841a0833703de305c50c85cb190e07740ab8a38804b00540148041004a28c2020c027002a269c00f83c3001a257c03c892f018209ec1438a2d1472046c2d885a316420d040204029804e00544d3801f078600344af8079125e03046484027934e00344af80ff14510056006895f002a269c51b80f712fe027c07a802705ae28d41ce804b15220e6c0f88ac70ac216146318cfd196900560138a31001a257c03c892f0052008413b8295051e0a740348b2106820e2c0218027134e28e45168a2b146200344af8079125e030403789e50246272c0ab801500c901be0a985f880d328c403c892f0b4616c40218d6b134d010e03a806f11920b5c4834029946a012c1ce806901be01f2013c9a70116009c4bf800d12be03dc51a87c7119200a403c892f018201c41a08a890716166402182ab07463064199408b811e0d04006895f00f224bc04580c1012602bc2d185b1134e025c6b688c8812f32ac51a4093801a027c65b8a36811f0a6420e807d801a03ec4af4079946e01e40a88a3480f30fcc4bf8bb1146628dc4d3800d12be28d436a8b0d0f8e23240388341068a28b4172828d032209b2038c42b0b4a2c4440682ab0735012e2bc839c808300344af8c87080e046200fc079003e28c2013c071025e2322012c3d11469007e038806b003e232448383111759007e437807700e201ac4fe88c9120e2eb403e82b7058a05d2006c00d146d005e05a84e709be026c0b18b5509d204340058c8a801b269c00b800d003e28cc586823b18de25fc5148603012e180c0688907005604044fe816d010e2c9c0228195033a32ec4f2401f803e043c2e8401f8afa25fc4d389070056007c516804b125e03240128a29020227f40098a3105b60992012c9a7003e28b42be897f120e03e406c80271451007e06c800d0786005c147838c801b005c4d38041004a28b40478c6f12fe180c02a800d120e024c064801e8127046c2d88b170125025e0878680811f01544d38a19019e00945168017008215f44bf808f023616c458b800d120e024e5dd82d91ac90036147810f18ba0034635408f8afa25fc1478017134e03d407c8c6b0126241a012c055004a03d42e84025804a286402a857d12fe012c49789a701920364020811b114216c42da8b17030a30ac51c8a31053a05ac13d8ba100461b94483807f13f9009602a857d12fe012c49789a70192036400b80410c06046c2d885b7162e30ac6438a3114722e84051802502b6241c0a589e513fa18940d48cba8097005c06a40278056269c50c80cf04ca011408082db033a27f451880a513c9005e4d3804106aa0d7c5168a8b0096) (ReplayFast.packedGroup 6 0x74405c403380ce004c0118bb1038e00040e481cb1a0e054431e80190252057c25d40318282004a016c0230026071c0e48317079e073c3cb402380ce071c0238a4900330ab4370401380261a040e380390032054434081e500ae027402740138d02071c0e481cb0042008c02c847b009a004c28c40238116008c60786d480471a040e38001071601641aa808b106632b4216401b81b215f40514013895e2c9c11d400b802608ea001c9310006002c00d80330d99006e498800300161b3428d8a93003600740df86908037146c0058003152624c40028021001a08ec0fc81cd010e001400d821d016d006e0458c0e8017002c00d8031005a146c5498af909e60dbc09e89f280170014001800b0a362be454981f9028e14f42bf84b10c4e006c04580f08017002c11d401b8006006c57c893100661ea200dc041005a000c28d8a9315f2154c00d8023003a08fc29c8037052e065c02140378a720a5c279813e8047146c018857f0962001461880368037151c28d853f00822be4018802d0afe12c45498b93126207ec0fc84f3007600740d980710036008c040808d032e27cc4f883c51331006e158801b04ee018c07a810f135e22dc0aa8d588077139c258846315f2001401d876307d630bc111808c808300c40018b9315f232fc0208c0e8063001436a402d8a362a4c0028745000600c4019851b15262be402d806d00d61044209802d0ab202ba036c559019501ae18282630452190a02dc51b152615fc258874280872d2c51f40318a362a4c498874680072e4c1da80310086000c387404397260ed428d8a9312622be40d08003013e1c24036872e8007146c5498b930afe12c41da80030131002e010823e800700c40588b9306aa0ed40188553000a022c36a823b16aa02d40fc80cd0016140409a823b181e003411e800305ea02a42a44031972600c41aa83b50a3615fc231893115f20a8402d81d28063001457c893117260ed402180310302146c2bf84b108c6114c5498021029208fc039821309ce13ec29f8367052201aa039c0050b92022c0c988330e0d010e5c983b50a3615fc2588a93000a2e942e4808b008501ae29f836716a22a94506405d849630ba02bc317074a0f5a017c22b005e0372010c0210092071c348849f0a2615cc337858714ea0312024c0210db6015c10a8491018a11d402440578042015c2488215018a11d42024057804208dc0dd8215017e29d423f85130cce306c2e1844b092e2c1c3d488fd0dd5008637080570d02015c02e8021194a0062010c0210a4615fc02b805d0762195c072807300ee1b52010c05d00ae008202ec06b152500660e580190656017405e810480ef039402b855308a6118c23084b104660134657808b181e021c16a827480e714642be804c80af015c033c0070021017e266829315d9015e680823700ce2a541f5805700be05bc57c84390a0223341ae8c2f17ea034c052851b152a154c54b82490975019e680835d0022005c36a8a930116019a02fc38d0a8d0166340803980f60cac41a4037981e01041a540358396129c1d6826f03062c0411d402783ca08ba010c057003202ec6568104800f005c3054005806a001459e848915f2086c2a981c70042040c0138039190603bc0d88007185100d60028a93002e12cc5fa8489048e001454980170a0a12cc5fa8af90bfa086c04980cf03e6022419b803505be01643d540358ec62d7c3b34021800a12242598af90436006c010803700bd009e00284b317ea2be4269845909aa05940d840058bfa009c1d7858115a22be410d8073042e00141e886270d221bc409e86c10c9a0e144fb4005842e0f5c002809b06ad001601a855f0226001463840278bfa086c013860b0d0201dc5548096804f01cc57c85fd0436009c39040738bfa00cc0398217075e1a02039c5fd006601f410d80f500e601341c7883280ef03d403b407d843603d403981510b0201de026801701d901ce023809c80b72d5c5b78b54809f26ec6708a48804f1e4c3a38789009e1ea200cc18b0099005e00b806b0436148401384b302fa122400c818100b5009e035821b0a42146c2918073075e079c2e38d071a92009a039c06b0436148c1c785c90501005e035821b09de2e8c29b8017009a1a02035c51b0a46022c1c580e314c5019e1f58057072630bc6074027847e2a5c0134017802e1724109405b828a253a00cc019038633ca022c317075a0482015c00100b60c54214840a803f00c400f8a62802f05f45bc40038a3e14fc28084e1192e151c5458003015600ac68589f51132005c1b14003815600ac28f853f1516138453183410a8e01141e18c0f14ce0dd4035835f14d2342c49f801d14b2054c1498901000606940cc8910808b147c29f8a8b0a02298c06883410a4e29a4685828902a622641bd8a590c1a183c304806700e61844022407380ee18840398927057e097a035cc0f0152342449f404582a6298c144854702da0d0429383ff000610840ca84b70399007e01583c301ea303c53383b3018e02ac1a089bb003e30c400e80770262014c2d8893f0b4620bc04a8988803f147c2a3853f14d2205c144828d151e019c043801f15b900ae4b6802b14761b52015ca63078603d46078a671376042c1d9810f06be03444c48a4912222964015827d1376040400e8c3114d201ac0228add032a)) (q (ReplayFast.packedGroup 5 0x3e34084470189002e00780030015003e350803904821b82005c4790dc2031408f86dc800f054400581bb000e0f6c0dd81e502e5001e35f80068017054465b800b003203d41d68025001e2c7c03a8136804b004465b800b03760094348815100e900663408cb702a2013a005ccb702a2002c0278680801732dc0a883c300520ea4008800b05fe00ec0008021003227fa01dc1d908f205a4370400b803a042c1e18029079e002c11b8547007a025407040398006004201bc0010479000e25b8002806b011436d402b80561b6a019c0550db500c603286da805f09c436d402d81421b6a013c1090db5000600086da804b10fc36d402389a21b6a010c2b90db5006e11286da802f006c36d400d89521b6a004c4830db5001e26a86da800b001c001c00d0d22000c01180170042001400b85810db6008c1dd81bf003a0124004402395f2340436d8023013e1c8c12e871e80472be401180c10192105c0de40238db2097436e40219662009200dc001047d00561d482c68027002411e400d802e2a4a004c00b000a022c00889b902f63094000800b06ba00140068ac90012021c5eb805d09f6107a004c011184a26e4006817b0012002c00286d504aa004c1298d2b002a05c4105809100de2c046074015810635845ec864080272b9c64c400d801600041ae8078801708ec0b6800b004e0034009808b002a34ac5a7893f16e2076c4ec401581ae0032009c00b004e022c348800b149204e45248c2502f60d3c00489f5033a244403f853100c1002e11d8011001626e4612816d0002004c25a808514ce07ec20e8a891116324c1dc83eb159e02b2009c0110476002c6958c25002611f400a844d0dc100560fd816d038a2d3c59f8aab12a2139c277829b0a7d004e008817b00122ca411d816d001626e407a80011a9a0eb40098d5f032a2b5456f81fd0c7a012c19682ab026d004e043808e8017022c02380df002a0544053816d06ae01fc15d863c8003006c01180a514ce002c03380010036008401180a5096a339436a801301ea0d046078a5d13760d54287896d1762030c029893e8017019c000801b0042008c05284b50026132c26484c5001608ec53383b300be0c2a011c067003600840e380230476111400680db01aa0044612866d0899008e00080670036008400981c70d22008c016803101662bfc19d817b0d4200bc0d54031805a121c00d802100620b4c5f2801115f6082a016c01b0115008e00d802100ce000404584b48037004c0088555005a006c0198bfb006a0eb405381130412069a00dc02d0046004c0138011039203642508aff16520a5414e81f506a601a4053801b0426) (q (ReplayFast.packedGroup 3 0x1b0c53a83730cc9004e6898003000a004c5618b25093e1a4401586bc8027000c00580050a2611fc10e87cb045a1aec0158690801f000c005801703da00142b88037042a004c08a847f0ab6199432f8623086e1b1c36e8b25001e14ba009c003006204ac019400f8d7a0db401a400b800600040058011001e00b411e86d50116007a007c00500061b7453a821d0cca197c2e68623086e1fe43e8852d0aea1b5c09684110d2200241fb801b00a2008a005c0050d02344c30d40058022001437040038016000c09d8d250cde161c5f980c48007000c008400b8016003c00a86d50116007c009400f8022003c001c0030dc1) (ReplayFast.packedGroup 2 0xc50002003c002857100160ef407240018022000c000800f0d02009c0098691001a00bc01087ed00120b5c11f803f00662f9c00e88d9000e0412009c003000a003c013800b00021a0424f8235047e00cc08a8d13156d003e00586c70022000c0008013000a003c36a8d1315862c9424f86911566))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17606 : (runProg 6 (evenMask 217) (s17606,get4 s17606 0) p17606).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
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
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6397 := (m.poolC false [17, 63] [48] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6445 := (m.poolC false [18, 63] [48] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h26 h27 h45 h46 h47 h64 h78 h80 h86 h90 h91 h95 h96 h106 h109 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u2 := (R (R (R (R Z4017 u14 14) u45 45) u78 78) u109 109)
  have u66 := (R (R (R (R Z4018 u14 14) u45 45) u78 78) u109 109)
  have u3 := (R (R (R (R Z4019 u14 14) u45 45) u78 78) u109 109)
  have u67 := (R (R (R (R Z4020 u14 14) u45 45) u78 78) u109 109)
  have u22 := (R (R (R (R (R Z4760 u14 14) u45 45) u78 78) u86 86) u109 109)
  have u42 := (R (R (R (R (R Z4860 u14 14) u45 45) u78 78) u106 106) u109 109)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u57 (R u42 (R u26 Z2956 26) 42) 57)
  have good : Claims4 f s17606 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R Z6166 u64 64) u128 128),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1450,(R (R (R Z7659 u64 64) u95 95) u128 128),Z1450,Z1450⟩,Z2634,Z3691⟩,⟨⟨(R u68 Z367 68),Z6646,(R u68 Z367 68),(R u68 Z367 68)⟩,(R u4 Z1831 4),(R u53 (R u22 Z2763 22) 53),(R (R (R (R Z4743 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨Z713,(R Z6978 u46 46),Z713,Z713⟩,Z2032,(R u121 Z2974 121),(R (R Z4902 u14 14) u78 78)⟩,⟨⟨(R u117 Z1067 117),(R Z7368 u95 95),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2275,(R (R Z3260 u95 95) u128 128),(R (R Z5683 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z6314 u80 80) u95 95),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z7703 u95 95),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,Z2691,Z3776⟩,⟨⟨Z436,(R (R Z6688 u64 64) u128 128),Z436,Z436⟩,(R u117 Z1900 117),(R u53 Z2822 53),(R (R (R (R Z4818 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R u1 Z814 1),(R Z7086 u95 95),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2071,(R u121 Z3036 121),(R (R Z5032 u45 45) u109 109)⟩,⟨⟨Z1153,(R (R Z7440 u46 46) u80 80),Z1153,Z1153⟩,(R (R (R Z2399 u78 78) u106 106) u109 109),Z3385,(R (R Z5824 u45 45) u109 109)⟩⟩,⟨⟨⟨Z228,Z6426,Z228,Z228⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R Z7783 u46 46) u95 95),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u53 Z2721 53),Z3829⟩,⟨⟨(R u4 Z548 4),(R (R Z6805 u64 64) u128 128),(R u4 Z548 4),(R u4 Z548 4)⟩,Z1964,(R Z2883 u64 64),(R (R Z4855 u14 14) u78 78)⟩,⟨⟨(R (R Z964 u67 67) u91 91),(R (R (R Z7171 u47 47) u64 64) u128 128),(R (R Z964 u67 67) u91 91),(R (R Z964 u67 67) u91 91)⟩,Z2189,(R Z3100 u128 128),(R (R Z5250 u45 45) u109 109)⟩,⟨⟨(R Z1207 u32 32),(R Z7492 u95 95),(R Z1207 u32 32),(R Z1207 u32 32)⟩,(R Z2453 u109 109),Z3530,Z5865⟩⟩,⟨⟨⟨(R Z330 u67 67),(R (R Z6530 u64 64) u128 128),(R Z330 u67 67),(R Z330 u67 67)⟩,⟨Z1765,(R (R Z7842 u64 64) u128 128),Z1765,Z1765⟩,(R u117 Z2744 117),Z3874⟩,⟨⟨(R Z595 u80 80),(R Z6908 u95 95),(R Z595 u80 80),(R Z595 u80 80)⟩,(R Z2003 u47 47),(R u121 Z2931 121),(R (R (R (R Z4882 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R u68 Z1002 68),(R Z7263 u95 95),(R u68 Z1002 68),(R u68 Z1002 68)⟩,Z2234,Z3201,(R (R Z5551 u45 45) u109 109)⟩,⟨⟨(R u27 Z1346 27),(R (R Z7577 u64 64) u128 128),(R u27 Z1346 27),(R u27 Z1346 27)⟩,(R u121 (R u117 Z2538 117) 121),Z3613,Z6022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6214,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1481,(R Z7674 u46 46),Z1481,Z1481⟩,Z2660,Z3725⟩,⟨⟨(R Z384 u80 80),(R Z6657 u46 46),(R Z384 u80 80),(R Z384 u80 80)⟩,(R u4 Z1838 4),(R u117 Z2784 117),(R (R Z4747 u14 14) u78 78)⟩,⟨⟨Z722,(R (R Z7005 u46 46) u95 95),Z722,Z722⟩,Z2052,(R u57 Z3001 57),Z4933⟩,⟨⟨(R u22 Z1084 22),(R (R (R Z7394 u46 46) u64 64) u128 128),(R u22 Z1084 22),(R u22 Z1084 22)⟩,Z2287,Z3337,(R (R Z5728 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z6348 u64 64) u80 80) u128 128),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1567,(R (R (R Z7740 u64 64) u95 95) u128 128),Z1567,Z1567⟩,Z2697,Z3784⟩,⟨⟨(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106),(R (R (R Z6706 u47 47) u64 64) u128 128),(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z492 u66 66) u78 78) u90 90) u106 106)⟩,(R u117 Z1913 117),(R u117 Z2836 117),(R (R Z4823 u14 14) u78 78)⟩,⟨⟨(R u65 Z851 65),(R (R Z7117 u64 64) u128 128),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2077,Z3072,Z5041⟩,⟨⟨Z1161,(R (R Z7459 u80 80) u95 95),Z1161,Z1161⟩,Z2434,Z3427,(R (R Z5828 u45 45) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z279 u66 66) u78 78) u86 86),(R (R Z6446 u64 64) u128 128),(R (R (R Z279 u66 66) u78 78) u86 86),(R (R (R Z279 u66 66) u78 78) u86 86)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z7793 u46 46) u64 64) u95 95) u128 128),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u53 Z2726 53),Z3835⟩,⟨⟨(R u4 Z557 4),(R (R Z6847 u64 64) u128 128),(R u4 Z557 4),(R u4 Z557 4)⟩,Z1968,Z2901,(R (R Z4870 u14 14) u78 78)⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z7186,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,(R Z2215 u47 47),(R Z3104 u128 128),(R (R Z5291 u45 45) u109 109)⟩,⟨⟨(R u96 Z1226 96),(R Z7527 u46 46),(R u96 Z1226 96),(R u96 Z1226 96)⟩,(R (R (R Z2477 u46 46) u47 47) u64 64),Z3550,Z5954⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z6565 u64 64) u128 128),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1789 u3 3),(R (R (R Z7851 u46 46) u64 64) u128 128),(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u117 Z2749 117),Z3878⟩,⟨⟨Z639,(R Z6923 u95 95),Z639,Z639⟩,Z2010,(R u121 Z2935 121),(R (R Z4889 u14 14) u78 78)⟩,⟨⟨(R u68 Z1010 68),(R Z7283 u46 46),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2240,(R Z3206 u128 128),(R (R Z5564 u45 45) u109 109)⟩,⟨⟨(R u27 (R Z1363 u25 25) 27),(R (R Z7601 u46 46) u95 95),(R u27 (R Z1363 u25 25) 27),(R u27 (R Z1363 u25 25) 27)⟩,Z2560,Z3639,Z6094⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z6238,(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1498,(R (R (R Z7684 u46 46) u64 64) u128 128),Z1498,Z1498⟩,Z2666,Z3756⟩,⟨⟨(R u1 Z402 1),(R (R Z6669 u64 64) u128 128),(R u1 Z402 1),(R u1 Z402 1)⟩,(R u68 Z1854 68),(R u53 Z2808 53),(R (R (R (R Z4776 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R (R Z752 u80 80) u95 95),(R (R (R Z7033 u46 46) u64 64) u128 128),(R (R Z752 u80 80) u95 95),(R (R Z752 u80 80) u95 95)⟩,Z2058,(R u57 Z3011 57),Z4975⟩,⟨⟨(R u22 Z1093 22),(R (R Z7407 u46 46) u80 80),(R u22 Z1093 22),(R u22 Z1093 22)⟩,(R Z2292 u106 106),Z3353,(R (R Z5791 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z6366 u95 95),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u27 Z1571 27),(R (R Z7758 u64 64) u128 128),(R u27 Z1571 27),(R u27 Z1571 27)⟩,Z2709,Z3799⟩,⟨⟨Z523,Z6719,Z523,Z523⟩,(R Z1945 u46 46),(R u117 Z2846 117),(R (R (R (R Z4841 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R (R (R Z911 u66 66) u86 86) u90 90),(R Z7137 u95 95),(R (R (R Z911 u66 66) u86 86) u90 90),(R (R (R Z911 u66 66) u86 86) u90 90)⟩,Z2081,Z3086,Z5048⟩,⟨⟨(R Z1177 u95 95),(R (R Z7475 u46 46) u80 80),(R Z1177 u95 95),(R Z1177 u95 95)⟩,Z2444,Z3469,Z5838⟩⟩,⟨⟨⟨(R Z302 u3 3),(R (R Z6490 u64 64) u128 128),(R Z302 u3 3),(R Z302 u3 3)⟩,⟨(R Z1735 u2 2),Z7801,(R Z1735 u2 2),(R Z1735 u2 2)⟩,(R u53 Z2736 53),Z3858⟩,⟨⟨(R u4 Z564 4),(R (R Z6868 u64 64) u128 128),(R u4 Z564 4),(R u4 Z564 4)⟩,Z1973,Z2908,(R (R Z4874 u14 14) u78 78)⟩,⟨⟨(R u4 Z978 4),(R (R Z7198 u46 46) u80 80),(R u4 Z978 4),(R u4 Z978 4)⟩,Z2220,(R u121 (R u117 Z3136 117) 121),Z5306⟩,⟨⟨(R u121 Z1280 121),(R (R Z7536 u47 47) u95 95),(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2491,Z3574,Z5974⟩⟩,⟨⟨⟨(R u4 Z345 4),(R Z6578 u95 95),(R u4 Z345 4),(R u4 Z345 4)⟩,(R Z1815 u67 67),Z2753,Z3883⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z6937 u80 80) u95 95),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,Z2023,(R u121 Z2939 121),(R (R Z4894 u14 14) u78 78)⟩,⟨⟨(R u68 Z1016 68),(R (R (R Z7291 u47 47) u64 64) u128 128),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R u42 Z2245 42),Z3211,Z5585⟩,⟨⟨(R u27 (R u26 Z1397 26) 27),(R (R Z7622 u64 64) u128 128),(R u27 (R u26 Z1397 26) 27),(R u27 (R u26 Z1397 26) 27)⟩,(R Z2585 u58 58),Z3647,(R Z6110 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u68 Z169 68),Z6286,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u26 Z1507 26),(R (R Z7696 u64 64) u128 128),(R u26 Z1507 26),(R u26 Z1507 26)⟩,Z2672,Z3761⟩,⟨⟨(R u65 Z427 65),(R Z6678 u47 47),(R u65 Z427 65),(R u65 Z427 65)⟩,(R u68 Z1862 68),(R u53 Z2818 53),(R (R Z4783 u14 14) u78 78)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z7038 u80 80),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,Z2065,(R u57 (R u27 Z3015 27) 57),Z5009⟩,⟨⟨Z1135,(R (R (R Z7422 u64 64) u80 80) u128 128),Z1135,Z1135⟩,(R (R Z2395 u106 106) u109 109),Z3373,Z5800⟩⟩,⟨⟨⟨(R u65 Z214 65),Z6394,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z7768 u64 64) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,Z2715,Z3823⟩,⟨⟨(R (R Z543 u67 67) u91 91),(R Z6781 u80 80),(R (R Z543 u67 67) u91 91),(R (R Z543 u67 67) u91 91)⟩,Z1955,Z2866,(R (R Z4848 u14 14) u78 78)⟩,⟨⟨(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z7144 u64 64) u95 95) u128 128),(R (R (R Z916 u66 66) u86 86) u90 90),(R (R (R Z916 u66 66) u86 86) u90 90)⟩,(R u42 Z2138 42),Z3093,Z5231⟩,⟨⟨(R Z1181 u95 95),(R (R Z7484 u46 46) u80 80),(R Z1181 u95 95),(R Z1181 u95 95)⟩,(R Z2448 u109 109),Z3498,Z5856⟩⟩,⟨⟨⟨Z317,Z6510,Z317,Z317⟩,⟨(R Z1761 u66 66),(R (R (R Z7829 u46 46) u64 64) u128 128),(R Z1761 u66 66),(R Z1761 u66 66)⟩,(R u117 Z2740 117),Z3862⟩,⟨⟨(R u68 Z581 68),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u68 Z581 68),(R u68 Z581 68)⟩,Z1977,(R u57 Z2920 57),(R (R (R (R Z4878 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R u4 Z987 4),(R (R Z7226 u64 64) u128 128),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2225,(R (R (R Z3179 u46 46) u58 58) u64 64),(R (R Z5524 u45 45) u109 109)⟩,⟨⟨(R u26 Z1302 26),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u26 Z1302 26),(R u26 Z1302 26)⟩,(R (R Z2505 u80 80) u128 128),Z3591,Z6002⟩⟩,⟨⟨⟨(R u4 Z352 4),(R (R Z6626 u64 64) u128 128),(R u4 Z352 4),(R u4 Z352 4)⟩,(R u4 Z1822 4),(R u53 (R u22 Z2757 22) 53),(R (R Z4737 u14 14) u78 78)⟩,⟨⟨Z707,(R (R (R Z6945 u64 64) u80 80) u128 128),Z707,Z707⟩,Z2027,(R u121 Z2943 121),(R (R Z4898 u14 14) u78 78)⟩,⟨⟨(R u53 Z1038 53),(R (R Z7304 u47 47) u80 80),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R u42 Z2258 42),(R (R Z3235 u47 47) u64 64),Z5659⟩,⟨⟨(R u96 Z1438 96),(R (R Z7632 u64 64) u128 128),(R u96 Z1438 96),(R u96 Z1438 96)⟩,Z2610,Z3683,(R Z6134 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R Z6168 u64 64) u128 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1469 u25 25),(R Z7663 u46 46),(R Z1469 u25 25),(R Z1469 u25 25)⟩,Z2635,Z3696⟩,⟨⟨(R u68 Z372 68),(R (R Z6650 u64 64) u128 128),(R u68 Z372 68),(R u68 Z372 68)⟩,(R u4 Z1834 4),(R u117 Z2780 117),(R (R Z4744 u14 14) u78 78)⟩,⟨⟨Z716,(R (R Z6981 u64 64) u128 128),Z716,Z716⟩,Z2033,(R u121 Z2977 121),(R (R Z4903 u14 14) u78 78)⟩,⟨⟨(R u117 Z1069 117),(R (R (R Z7369 u64 64) u95 95) u128 128),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2276,(R (R Z3261 u95 95) u128 128),(R (R Z5686 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R Z6330 u80 80),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u27 Z1564 27),(R (R (R Z7704 u64 64) u95 95) u128 128),(R u27 Z1564 27),(R u27 Z1564 27)⟩,Z2692,Z3778⟩,⟨⟨(R (R (R Z487 u66 66) u78 78) u90 90),(R (R (R Z6697 u46 46) u64 64) u128 128),(R (R (R Z487 u66 66) u78 78) u90 90),(R (R (R Z487 u66 66) u78 78) u90 90)⟩,(R u117 Z1903 117),(R u117 Z2833 117),(R (R Z4819 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),(R Z7091 u46 46),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2072,(R u121 Z3037 121),(R (R Z5033 u45 45) u109 109)⟩,⟨⟨Z1155,(R Z7442 u80 80),Z1155,Z1155⟩,(R (R Z2400 u78 78) u106 106),Z3422,(R (R Z5825 u45 45) u109 109)⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),Z6430,(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨(R u1 Z1663 1),(R (R (R Z7786 u64 64) u95 95) u128 128),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2722 53),Z3830⟩,⟨⟨(R u4 Z551 4),Z6823,(R u4 Z551 4),(R u4 Z551 4)⟩,Z1965,Z2892,(R (R Z4856 u14 14) u78 78)⟩,⟨⟨(R Z966 u67 67),(R (R Z7172 u64 64) u128 128),(R Z966 u67 67),(R Z966 u67 67)⟩,Z2191,(R Z3101 u128 128),(R (R Z5260 u45 45) u109 109)⟩,⟨⟨(R u96 Z1213 96),(R Z7503 u95 95),(R u96 Z1213 96),(R u96 Z1213 96)⟩,Z2454,Z3531,Z5867⟩⟩,⟨⟨⟨(R Z332 u67 67),(R (R Z6532 u64 64) u128 128),(R Z332 u67 67),(R Z332 u67 67)⟩,⟨Z1782,(R (R (R Z7845 u46 46) u64 64) u128 128),Z1782,Z1782⟩,(R u117 Z2745 117),Z3875⟩,⟨⟨Z599,(R Z6913 u46 46),Z599,Z599⟩,Z2007,(R u121 Z2932 121),(R (R Z4883 u14 14) u78 78)⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z7264 u64 64) u95 95) u128 128),(R u68 Z1004 68),(R u68 Z1004 68)⟩,Z2236,Z3203,(R (R Z5561 u45 45) u109 109)⟩,⟨⟨(R u27 Z1347 27),(R (R Z7587 u64 64) u128 128),(R u27 Z1347 27),(R u27 Z1347 27)⟩,(R u121 (R u117 Z2544 117) 121),Z3620,(R (R Z6026 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6226,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1495 u95 95),(R (R Z7677 u64 64) u128 128),(R Z1495 u95 95),(R Z1495 u95 95)⟩,Z2661,Z3727⟩,⟨⟨(R u1 Z389 1),(R Z6658 u46 46),(R u1 Z389 1),(R u1 Z389 1)⟩,(R u68 Z1848 68),(R u117 Z2785 117),(R (R Z4748 u14 14) u78 78)⟩,⟨⟨Z744,(R (R (R Z7008 u64 64) u95 95) u128 128),Z744,Z744⟩,Z2053,(R u57 Z3002 57),Z4934⟩,⟨⟨(R u22 Z1087 22),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u22 Z1087 22),(R u22 Z1087 22)⟩,(R Z2289 u106 106),Z3341,(R (R Z5729 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u1 Z186 1),Z6350,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1568,(R (R Z7747 u64 64) u128 128),Z1568,Z1568⟩,Z2700,Z3787⟩,⟨⟨Z493,(R (R (R Z6708 u47 47) u64 64) u128 128),Z493,Z493⟩,Z1924,(R u117 Z2843 117),(R (R Z4824 u14 14) u78 78)⟩,⟨⟨Z859,(R Z7124 u46 46),Z859,Z859⟩,Z2078,(R (R Z3073 u58 58) u64 64),Z5042⟩,⟨⟨Z1165,(R (R (R (R Z7460 u64 64) u80 80) u95 95) u128 128),Z1165,Z1165⟩,Z2435,Z3430,(R (R Z5829 u45 45) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z280 u66 66) u78 78) u86 86),(R (R Z6448 u64 64) u128 128),(R (R (R Z280 u66 66) u78 78) u86 86),(R (R (R Z280 u66 66) u78 78) u86 86)⟩,⟨Z1706,(R (R Z7794 u47 47) u95 95),Z1706,Z1706⟩,(R u53 Z2729 53),Z3837⟩,⟨⟨(R u4 Z560 4),(R (R Z6852 u46 46) u95 95),(R u4 Z560 4),(R u4 Z560 4)⟩,Z1970,Z2904,(R (R Z4871 u14 14) u78 78)⟩,⟨⟨Z970,(R (R Z7187 u64 64) u128 128),Z970,Z970⟩,Z2216,(R u57 (R u53 Z3110 53) 57),Z5301⟩,⟨⟨(R u96 Z1228 96),(R (R Z7530 u64 64) u128 128),(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2481,Z3563,Z5958⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z6566 u64 64) u128 128),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1808,(R (R (R Z7852 u47 47) u64 64) u128 128),Z1808,Z1808⟩,(R u117 Z2750 117),Z3880⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z6928 u46 46),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,Z2012,(R u121 Z2936 121),(R (R Z4890 u14 14) u78 78)⟩,⟨⟨(R u68 Z1012 68),(R (R Z7286 u64 64) u128 128),(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2241,(R Z3207 u128 128),(R (R Z5565 u45 45) u109 109)⟩,⟨⟨(R u27 (R Z1367 u25 25) 27),(R Z7603 u95 95),(R u27 (R Z1367 u25 25) 27),(R u27 (R Z1367 u25 25) 27)⟩,Z2576,Z3641,(R (R Z6098 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),Z6250,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R Z1499 u95 95),(R (R (R Z7686 u47 47) u64 64) u128 128),(R Z1499 u95 95),(R Z1499 u95 95)⟩,Z2667,Z3758⟩,⟨⟨(R u65 Z415 65),(R (R Z6670 u64 64) u128 128),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u68 Z1857 68),(R u53 Z2809 53),(R (R Z4779 u14 14) u78 78)⟩,⟨⟨(R (R Z754 u80 80) u95 95),(R Z7034 u47 47),(R (R Z754 u80 80) u95 95),(R (R Z754 u80 80) u95 95)⟩,Z2059,(R u57 (R u27 Z3012 27) 57),Z4978⟩,⟨⟨(R u22 Z1098 22),(R Z7412 u80 80),(R u22 Z1098 22),(R u22 Z1098 22)⟩,Z2293,Z3355,(R (R Z5792 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z208 65),Z6378,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u27 Z1572 27),(R (R Z7762 u64 64) u128 128),(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2710,Z3801⟩,⟨⟨Z526,(R (R Z6730 u64 64) u128 128),Z526,Z526⟩,(R Z1948 u46 46),(R u117 Z2847 117),(R (R Z4842 u14 14) u78 78)⟩,⟨⟨(R (R Z913 u66 66) u86 86),(R (R Z7141 u46 46) u95 95),(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,Z2082,Z3087,Z5055⟩,⟨⟨Z1178,(R (R (R Z7478 u64 64) u80 80) u128 128),Z1178,Z1178⟩,Z2445,Z3470,Z5842⟩⟩,⟨⟨⟨(R Z303 u3 3),Z6494,(R Z303 u3 3),(R Z303 u3 3)⟩,⟨Z1739,Z7806,Z1739,Z1739⟩,(R u117 Z2737 117),Z3859⟩,⟨⟨(R u4 Z566 4),(R (R Z6873 u64 64) u128 128),(R u4 Z566 4),(R u4 Z566 4)⟩,Z1974,(R Z2909 u128 128),(R (R Z4875 u14 14) u78 78)⟩,⟨⟨(R u4 Z980 4),(R (R Z7199 u47 47) u80 80),(R u4 Z980 4),(R u4 Z980 4)⟩,Z2221,(R u121 (R u117 Z3142 117) 121),Z5309⟩,⟨⟨(R (R Z1282 u90 90) u91 91),(R Z7537 u95 95),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,(R Z2502 u80 80),Z3575,Z5978⟩⟩,⟨⟨⟨(R u4 Z346 4),(R (R (R Z6598 u64 64) u95 95) u128 128),(R u4 Z346 4),(R u4 Z346 4)⟩,(R Z1816 u67 67),(R u53 Z2754 53),Z3884⟩,⟨⟨(R Z651 u109 109),(R (R Z6942 u46 46) u80 80),(R Z651 u109 109),(R Z651 u109 109)⟩,Z2024,(R u121 Z2940 121),(R (R Z4895 u14 14) u78 78)⟩,⟨⟨Z1023,(R (R Z7292 u64 64) u128 128),Z1023,Z1023⟩,Z2248,(R (R Z3232 u47 47) u64 64),Z5586⟩,⟨⟨(R u27 (R u26 Z1398 26) 27),(R (R Z7626 u64 64) u128 128),(R u27 (R u26 Z1398 26) 27),(R u27 (R u26 Z1398 26) 27)⟩,Z2607,Z3651,Z6114⟩⟩⟩,⟨⟨⟨⟨(R u68 Z170 68),(R Z6294 u80 80),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u22 Z1509 22),(R Z7697 u95 95),(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2677,Z3762⟩,⟨⟨(R u65 Z428 65),Z6682,(R u65 Z428 65),(R u65 Z428 65)⟩,(R u68 Z1863 68),(R u53 Z2819 53),(R (R Z4814 u14 14) u78 78)⟩,⟨⟨(R Z780 u14 14),Z7042,(R Z780 u14 14),(R Z780 u14 14)⟩,Z2067,(R u121 Z3026 121),Z5010⟩,⟨⟨Z1137,(R Z7428 u80 80),Z1137,Z1137⟩,(R (R (R Z2396 u78 78) u106 106) u109 109),Z3375,Z5808⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z6397 u64 64) u128 128),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R Z7772 u46 46) u95 95),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1655 u80 80) u95 95) 96) u128 128)⟩,Z2716,Z3826⟩,⟨⟨(R (R Z544 u67 67) u91 91),(R Z6787 u80 80),(R (R Z544 u67 67) u91 91),(R (R Z544 u67 67) u91 91)⟩,Z1959,Z2878,(R (R Z4850 u14 14) u78 78)⟩,⟨⟨Z917,(R (R Z7151 u64 64) u128 128),Z917,Z917⟩,(R u42 Z2140 42),Z3094,Z5232⟩,⟨⟨Z1182,(R (R (R (R Z7485 u46 46) u64 64) u80 80) u128 128),Z1182,Z1182⟩,(R Z2449 u109 109),Z3501,Z5859⟩⟩,⟨⟨⟨Z327,Z6514,Z327,Z327⟩,⟨(R (R Z1762 u66 66) u106 106),(R (R (R Z7831 u47 47) u64 64) u128 128),(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,(R u117 Z2741 117),Z3866⟩,⟨⟨(R u68 Z586 68),(R (R Z6883 u64 64) u128 128),(R u68 Z586 68),(R u68 Z586 68)⟩,Z1984,(R u57 Z2921 57),(R (R (R (R Z4879 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R u4 Z989 4),(R (R Z7237 u64 64) u128 128),(R u4 Z989 4),(R u4 Z989 4)⟩,Z2226,(R (R Z3180 u58 58) u64 64),Z5526⟩,⟨⟨(R u26 Z1305 26),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u26 Z1305 26),(R u26 Z1305 26)⟩,(R (R Z2506 u80 80) u128 128),Z3593,Z6006⟩⟩,⟨⟨⟨(R u4 Z353 4),(R (R Z6628 u64 64) u128 128),(R u4 Z353 4),(R u4 Z353 4)⟩,(R u4 Z1825 4),(R u53 (R u22 Z2760 22) 53),(R (R Z4739 u14 14) u78 78)⟩,⟨⟨Z708,(R Z6950 u95 95),Z708,Z708⟩,Z2028,(R u121 Z2944 121),(R (R Z4899 u14 14) u78 78)⟩,⟨⟨(R u117 Z1062 117),(R (R (R Z7306 u64 64) u80 80) u128 128),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2267,(R Z3237 u47 47),Z5660⟩,⟨⟨(R u96 Z1439 96),(R (R Z7642 u64 64) u128 128),(R u96 Z1439 96),(R u96 Z1439 96)⟩,Z2611,Z3684,Z6146⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),(R Z6174 u80 80),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1472 u25 25),(R (R Z7666 u64 64) u128 128),(R Z1472 u25 25),(R Z1472 u25 25)⟩,Z2639,Z3713⟩,⟨⟨(R u68 Z373 68),(R (R Z6652 u64 64) u128 128),(R u68 Z373 68),(R u68 Z373 68)⟩,(R u4 Z1836 4),(R u117 Z2781 117),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨Z717,(R (R Z6991 u64 64) u128 128),Z717,Z717⟩,Z2038,Z2999,Z4923⟩,⟨⟨(R Z1070 u86 86),(R Z7384 u46 46),(R Z1070 u86 86),(R Z1070 u86 86)⟩,Z2278,(R Z3263 u95 95),Z5687⟩⟩,⟨⟨⟨Z175,(R Z6342 u80 80),Z175,Z175⟩,⟨(R u27 Z1565 27),(R (R (R Z7729 u46 46) u64 64) u128 128),(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2693,Z3780⟩,⟨⟨(R (R (R Z490 u66 66) u90 90) u106 106),(R (R (R Z6698 u46 46) u64 64) u128 128),(R (R (R Z490 u66 66) u90 90) u106 106),(R (R (R Z490 u66 66) u90 90) u106 106)⟩,(R u117 Z1907 117),(R u117 Z2834 117),(R (R Z4820 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z7098 u95 95),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2073,(R u121 Z3039 121),(R (R Z5034 u45 45) u109 109)⟩,⟨⟨Z1156,(R (R (R Z7443 u64 64) u80 80) u128 128),Z1156,Z1156⟩,Z2432,Z3424,(R (R Z5826 u45 45) u109 109)⟩⟩,⟨⟨⟨(R (R (R Z275 u66 66) u78 78) u86 86),Z6442,(R (R (R Z275 u66 66) u78 78) u86 86),(R (R (R Z275 u66 66) u78 78) u86 86)⟩,⟨(R u65 Z1689 65),(R (R (R Z7790 u64 64) u95 95) u128 128),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2724 53),Z3831⟩,⟨⟨(R u4 Z554 4),(R Z6825 u46 46),(R u4 Z554 4),(R u4 Z554 4)⟩,Z1966,Z2895,(R (R Z4858 u14 14) u78 78)⟩,⟨⟨(R (R Z967 u67 67) u91 91),(R Z7179 u95 95),(R (R Z967 u67 67) u91 91),(R (R Z967 u67 67) u91 91)⟩,Z2198,Z3102,(R (R Z5285 u45 45) u109 109)⟩,⟨⟨(R u96 Z1216 96),(R (R Z7511 u64 64) u128 128),(R u96 Z1216 96),(R u96 Z1216 96)⟩,Z2472,Z3540,Z5868⟩⟩,⟨⟨⟨(R Z333 u67 67),Z6550,(R Z333 u67 67),(R Z333 u67 67)⟩,⟨(R Z1787 u3 3),(R (R (R Z7847 u47 47) u64 64) u128 128),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u117 Z2747 117),Z3876⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z6914 u47 47),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,Z2008,(R u121 Z2933 121),(R (R Z4885 u14 14) u78 78)⟩,⟨⟨(R u68 Z1006 68),(R Z7279 u46 46),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2237,Z3204,(R (R Z5562 u45 45) u109 109)⟩,⟨⟨(R u27 Z1349 27),(R (R Z7596 u64 64) u128 128),(R u27 Z1349 27),(R u27 Z1349 27)⟩,(R u121 (R u117 Z2550 117) 121),Z3632,(R (R Z6028 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z6229 u64 64) u128 128),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1496 u95 95),(R Z7678 u46 46),(R Z1496 u95 95),(R Z1496 u95 95)⟩,Z2663,Z3729⟩,⟨⟨(R u1 Z392 1),(R Z6662 u47 47),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u68 Z1851 68),(R u117 Z2787 117),(R (R Z4749 u14 14) u78 78)⟩,⟨⟨Z746,(R (R Z7026 u64 64) u128 128),Z746,Z746⟩,Z2055,(R u57 (R u27 Z3003 27) 57),Z4968⟩,⟨⟨(R u22 Z1088 22),(R (R Z7397 u64 64) u128 128),(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R Z2290 u106 106),Z3351,Z5732⟩⟩,⟨⟨⟨(R u65 Z202 65),Z6358,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1569,(R (R Z7753 u64 64) u128 128),Z1569,Z1569⟩,Z2703,Z3789⟩,⟨⟨(R u27 Z512 27),(R (R Z6710 u64 64) u128 128),(R u27 Z512 27),(R u27 Z512 27)⟩,Z1931,(R u117 Z2844 117),(R (R Z4825 u14 14) u78 78)⟩,⟨⟨Z864,(R Z7133 u46 46),Z864,Z864⟩,Z2079,(R (R Z3074 u58 58) u64 64),Z5044⟩,⟨⟨Z1174,(R (R Z7464 u46 46) u80 80),Z1174,Z1174⟩,Z2436,Z3441,(R (R Z5832 u45 45) u109 109)⟩⟩,⟨⟨⟨Z281,(R Z6457 u95 95),Z281,Z281⟩,⟨Z1712,(R (R (R (R Z7795 u47 47) u64 64) u95 95) u128 128),Z1712,Z1712⟩,(R u53 Z2732 53),Z3840⟩,⟨⟨(R u4 Z561 4),(R (R (R Z6855 u64 64) u95 95) u128 128),(R u4 Z561 4),(R u4 Z561 4)⟩,Z1971,(R Z2906 u128 128),(R (R Z4872 u14 14) u78 78)⟩,⟨⟨(R u4 Z973 4),(R Z7191 u80 80),(R u4 Z973 4),(R u4 Z973 4)⟩,Z2217,(R u57 (R u53 Z3116 53) 57),Z5302⟩,⟨⟨(R Z1231 u86 86),(R Z7531 u95 95),(R Z1231 u86 86),(R Z1231 u86 86)⟩,Z2482,Z3566,Z5962⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z6567 u64 64) u128 128),(R u4 Z340 4),(R u4 Z340 4)⟩,(R Z1813 u67 67),(R u117 Z2751 117),Z3881⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z6931 u64 64) u128 128),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,Z2018,(R u121 Z2937 121),(R (R Z4891 u14 14) u78 78)⟩,⟨⟨(R u68 Z1013 68),(R (R (R Z7289 u46 46) u64 64) u128 128),(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2242,(R Z3208 u128 128),Z5576⟩,⟨⟨Z1394,(R (R (R Z7604 u64 64) u95 95) u128 128),Z1394,Z1394⟩,(R Z2581 u58 58),Z3642,(R (R Z6100 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),Z6270,(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨Z1500,(R (R Z7687 u64 64) u128 128),Z1500,Z1500⟩,Z2668,Z3759⟩,⟨⟨(R u65 Z418 65),(R (R Z6671 u64 64) u128 128),(R u65 Z418 65),(R u65 Z418 65)⟩,(R u68 Z1859 68),(R u53 Z2810 53),(R (R Z4780 u14 14) u78 78)⟩,⟨⟨(R (R Z755 u80 80) u95 95),(R (R (R Z7035 u47 47) u64 64) u128 128),(R (R Z755 u80 80) u95 95),(R (R Z755 u80 80) u95 95)⟩,Z2062,(R u57 Z3013 57),Z5006⟩,⟨⟨Z1129,(R (R Z7414 u80 80) u95 95),Z1129,Z1129⟩,(R Z2294 u106 106),Z3357,(R (R Z5793 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z212 65),Z6382,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1573,(R (R (R Z7765 u46 46) u64 64) u128 128),Z1573,Z1573⟩,Z2713,Z3803⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R (R Z6747 u64 64) u128 128),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,Z1951,(R u117 Z2848 117),(R (R Z4843 u14 14) u78 78)⟩,⟨⟨(R (R Z914 u66 66) u90 90),(R (R Z7142 u47 47) u95 95),(R (R Z914 u66 66) u90 90),(R (R Z914 u66 66) u90 90)⟩,Z2083,Z3088,(R (R Z5227 u45 45) u109 109)⟩,⟨⟨(R Z1179 u95 95),(R (R (R Z7482 u64 64) u80 80) u128 128),(R Z1179 u95 95),(R Z1179 u95 95)⟩,Z2446,Z3471,Z5852⟩⟩,⟨⟨⟨(R Z304 u3 3),(R Z6498 u95 95),(R Z304 u3 3),(R Z304 u3 3)⟩,⟨Z1744,(R (R (R Z7814 u46 46) u64 64) u128 128),Z1744,Z1744⟩,(R u117 Z2738 117),Z3860⟩,⟨⟨(R u68 Z574 68),(R (R Z6877 u64 64) u128 128),(R u68 Z574 68),(R u68 Z574 68)⟩,Z1975,(R Z2910 u128 128),(R (R (R (R Z4876 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R u4 Z984 4),(R Z7200 u80 80),(R u4 Z984 4),(R u4 Z984 4)⟩,Z2222,(R u121 (R u117 Z3149 117) 121),Z5311⟩,⟨⟨(R u26 Z1299 26),(R (R (R Z7538 u64 64) u95 95) u128 128),(R u26 Z1299 26),(R u26 Z1299 26)⟩,(R (R Z2503 u80 80) u128 128),Z3577,Z5986⟩⟩,⟨⟨⟨(R u4 Z347 4),Z6606,(R u4 Z347 4),(R u4 Z347 4)⟩,(R Z1817 u67 67),(R u53 Z2755 53),Z3886⟩,⟨⟨Z705,(R (R Z6943 u47 47) u80 80),Z705,Z705⟩,Z2025,(R u121 Z2941 121),(R (R Z4896 u14 14) u78 78)⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),(R (R Z7298 u80 80) u95 95),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,(R u42 Z2253 42),(R Z3233 u64 64),Z5657⟩,⟨⟨(R u26 Z1409 26),(R (R (R Z7629 u46 46) u64 64) u128 128),(R u26 Z1409 26),(R u26 Z1409 26)⟩,Z2608,Z3675,Z6126⟩⟩⟩,⟨⟨⟨⟨(R u68 Z171 68),(R Z6298 u80 80),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u26 (R u22 Z1518 22) 26),(R (R Z7701 u46 46) u95 95),(R u26 (R u22 Z1518 22) 26),(R u26 (R u22 Z1518 22) 26)⟩,Z2678,Z3763⟩,⟨⟨(R u65 Z430 65),(R (R Z6685 u64 64) u128 128),(R u65 Z430 65),(R u65 Z430 65)⟩,(R u68 Z1864 68),(R u53 Z2820 53),(R (R Z4815 u14 14) u78 78)⟩,⟨⟨(R Z783 u32 32),(R Z7071 u80 80),(R Z783 u32 32),(R Z783 u32 32)⟩,Z2068,(R u121 Z3027 121),(R (R Z5029 u45 45) u109 109)⟩,⟨⟨Z1146,(R (R Z7430 u46 46) u80 80),Z1146,Z1146⟩,(R (R (R Z2397 u78 78) u106 106) u109 109),Z3382,(R (R Z5820 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z6398 u64 64) u128 128),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R Z7773 u47 47) u95 95),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1656 u80 80) u95 95) 96) u128 128)⟩,Z2717,Z3827⟩,⟨⟨(R (R Z545 u67 67) u91 91),(R (R Z6789 u46 46) u80 80),(R (R Z545 u67 67) u91 91),(R (R Z545 u67 67) u91 91)⟩,Z1961,(R Z2880 u64 64),(R (R (R (R Z4851 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R u27 Z935 27),(R (R Z7162 u64 64) u128 128),(R u27 Z935 27),(R u27 Z935 27)⟩,(R u42 Z2151 42),Z3098,Z5234⟩,⟨⟨(R u22 Z1185 22),(R (R (R (R Z7487 u47 47) u64 64) u80 80) u128 128),(R u22 Z1185 22),(R u22 Z1185 22)⟩,(R Z2450 u109 109),Z3505,Z5861⟩⟩,⟨⟨⟨(R Z328 u67 67),Z6526,(R Z328 u67 67),(R Z328 u67 67)⟩,⟨(R (R Z1763 u66 66) u106 106),(R (R (R Z7839 u46 46) u64 64) u128 128),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,(R u117 Z2742 117),Z3868⟩,⟨⟨(R u68 Z587 68),Z6901,(R u68 Z587 68),(R u68 Z587 68)⟩,(R Z1998 u47 47),(R (R u57 (R Z2929 u25 25) 57) u58 58),(R (R (R (R Z4880 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R u4 Z990 4),(R (R Z7247 u64 64) u128 128),(R u4 Z990 4),(R u4 Z990 4)⟩,Z2228,(R (R (R Z3181 u46 46) u58 58) u64 64),Z5528⟩,⟨⟨(R (R u26 (R Z1310 u25 25) 26) u58 58),(R (R Z7566 u64 64) u128 128),(R (R u26 (R Z1310 u25 25) 26) u58 58),(R (R u26 (R Z1310 u25 25) 26) u58 58)⟩,(R u57 (R u53 Z2512 53) 57),Z3594,Z6010⟩⟩,⟨⟨⟨(R u68 Z361 68),Z6630,(R u68 Z361 68),(R u68 Z361 68)⟩,(R u4 Z1827 4),(R u53 Z2761 53),(R (R Z4740 u14 14) u78 78)⟩,⟨⟨Z710,(R Z6967 u46 46),Z710,Z710⟩,Z2029,(R u121 Z2945 121),(R (R Z4900 u14 14) u78 78)⟩,⟨⟨(R u117 Z1064 117),(R (R Z7342 u64 64) u128 128),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2273,(R Z3258 u128 128),Z5662⟩,⟨⟨(R (R Z1444 u90 90) u91 91),(R (R Z7651 u64 64) u128 128),(R (R Z1444 u90 90) u91 91),(R (R Z1444 u90 90) u91 91)⟩,Z2613,Z3686,Z6150⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z6190,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1479,(R (R Z7672 u64 64) u128 128),Z1479,Z1479⟩,Z2649,Z3722⟩,⟨⟨(R u68 Z379 68),Z6654,(R u68 Z379 68),(R u68 Z379 68)⟩,(R u4 Z1837 4),(R u117 Z2782 117),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨Z719,(R (R Z7000 u64 64) u128 128),Z719,Z719⟩,Z2044,(R u57 Z3000 57),(R (R Z4929 u45 45) u109 109)⟩,⟨⟨(R u22 Z1079 22),(R (R Z7387 u64 64) u128 128),(R u22 Z1079 22),(R u22 Z1079 22)⟩,Z2285,Z3331,Z5692⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z6346 u64 64) u80 80) u128 128),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u27 Z1566 27),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u27 Z1566 27),(R u27 Z1566 27)⟩,Z2694,Z3782⟩,⟨⟨(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106),(R (R (R Z6700 u46 46) u64 64) u128 128),(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106),(R (R (R (R Z491 u66 66) u78 78) u90 90) u106 106)⟩,(R u117 Z1909 117),(R u117 Z2835 117),(R (R Z4822 u14 14) u78 78)⟩,⟨⟨(R u65 Z845 65),(R Z7114 u46 46),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2076,Z3052,(R (R Z5035 u45 45) u109 109)⟩,⟨⟨Z1158,(R (R (R Z7452 u64 64) u80 80) u128 128),Z1158,Z1158⟩,Z2433,Z3425,(R (R Z5827 u45 45) u109 109)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),(R (R Z6445 u64 64) u128 128),(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨(R u65 Z1692 65),(R (R (R Z7791 u46 46) u47 47) u95 95),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2725 53),Z3833⟩,⟨⟨(R u4 Z555 4),(R (R Z6828 u64 64) u128 128),(R u4 Z555 4),(R u4 Z555 4)⟩,Z1967,Z2898,(R (R (R (R Z4868 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R (R Z968 u67 67) u91 91),(R Z7184 u46 46),(R (R Z968 u67 67) u91 91),(R (R Z968 u67 67) u91 91)⟩,Z2204,(R Z3103 u128 128),(R (R Z5288 u45 45) u109 109)⟩,⟨⟨(R u96 Z1217 96),(R Z7518 u46 46),(R u96 Z1217 96),(R u96 Z1217 96)⟩,(R (R (R Z2475 u46 46) u47 47) u64 64),Z3542,Z5871⟩⟩,⟨⟨⟨Z334,(R Z6554 u46 46),Z334,Z334⟩,⟨(R Z1788 u3 3),(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u117 Z2748 117),Z3877⟩,⟨⟨Z637,(R (R Z6916 u64 64) u128 128),Z637,Z637⟩,Z2009,(R u121 Z2934 121),(R (R Z4887 u14 14) u78 78)⟩,⟨⟨(R u68 Z1008 68),(R (R Z7282 u64 64) u128 128),(R u68 Z1008 68),(R u68 Z1008 68)⟩,Z2239,(R Z3205 u128 128),(R (R Z5563 u45 45) u109 109)⟩,⟨⟨(R u27 Z1358 27),(R Z7597 u95 95),(R u27 Z1358 27),(R u27 Z1358 27)⟩,(R u121 (R u117 Z2551 117) 121),Z3633,Z6078⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z6232 u64 64) u128 128),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1497 u95 95),(R (R Z7681 u64 64) u128 128),(R Z1497 u95 95),(R Z1497 u95 95)⟩,Z2665,Z3730⟩,⟨⟨(R u1 Z398 1),Z6666,(R u1 Z398 1),(R u1 Z398 1)⟩,(R u68 Z1853 68),(R u53 Z2807 53),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨Z749,(R (R Z7031 u46 46) u47 47),Z749,Z749⟩,Z2056,(R u57 Z3010 57),(R (R Z4971 u45 45) u109 109)⟩,⟨⟨(R u22 Z1090 22),(R (R Z7402 u80 80) u95 95),(R u22 Z1090 22),(R u22 Z1090 22)⟩,(R Z2291 u106 106),Z3352,Z5737⟩⟩,⟨⟨⟨(R u65 Z206 65),Z6362,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u27 Z1570 27),(R Z7755 u46 46),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2707,Z3795⟩,⟨⟨(R Z515 u3 3),(R Z6716 u80 80),(R Z515 u3 3),(R Z515 u3 3)⟩,Z1937,(R u117 Z2845 117),(R (R Z4838 u14 14) u78 78)⟩,⟨⟨(R u26 (R u22 Z882 22) 26),(R (R Z7136 u64 64) u128 128),(R u26 (R u22 Z882 22) 26),(R u26 (R u22 Z882 22) 26)⟩,Z2080,(R (R Z3075 u58 58) u64 64),Z5047⟩,⟨⟨(R Z1176 u95 95),(R (R (R Z7473 u64 64) u80 80) u128 128),(R Z1176 u95 95),(R Z1176 u95 95)⟩,Z2437,Z3443,(R (R Z5834 u45 45) u109 109)⟩⟩,⟨⟨⟨Z301,(R Z6478 u46 46),Z301,Z301⟩,⟨(R u42 Z1729 42),Z7797,(R u42 Z1729 42),(R u42 Z1729 42)⟩,(R u53 Z2735 53),Z3854⟩,⟨⟨(R u4 Z563 4),(R (R Z6862 u64 64) u128 128),(R u4 Z563 4),(R u4 Z563 4)⟩,Z1972,(R Z2907 u128 128),(R (R Z4873 u14 14) u78 78)⟩,⟨⟨(R u4 Z976 4),(R (R Z7193 u80 80) u95 95),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2219,(R u57 (R u53 Z3123 53) 57),Z5305⟩,⟨⟨(R u121 Z1279 121),(R (R Z7535 u46 46) u95 95),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2485,Z3568,Z5966⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z6568 u64 64) u128 128),(R u4 Z341 4),(R u4 Z341 4)⟩,(R Z1814 u67 67),(R u117 Z2752 117),Z3882⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z6934 u80 80),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,Z2021,(R u121 Z2938 121),(R (R Z4893 u14 14) u78 78)⟩,⟨⟨(R u68 Z1015 68),(R Z7290 u47 47),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R u42 Z2243 42),Z3209,Z5583⟩,⟨⟨(R u27 (R u26 Z1396 26) 27),(R (R Z7617 u64 64) u128 128),(R u27 (R u26 Z1396 26) 27),(R u27 (R u26 Z1396 26) 27)⟩,(R Z2582 u58 58),Z3645,Z6106⟩⟩⟩,⟨⟨⟨⟨(R u68 Z168 68),Z6274,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u26 (R u22 Z1505 22) 26),(R Z7693 u46 46),(R u26 (R u22 Z1505 22) 26),(R u26 (R u22 Z1505 22) 26)⟩,Z2671,Z3760⟩,⟨⟨(R u65 Z424 65),(R (R Z6672 u64 64) u128 128),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u68 Z1860 68),(R u53 Z2817 53),(R (R Z4781 u14 14) u78 78)⟩,⟨⟨(R (R Z756 u80 80) u95 95),(R (R Z7036 u64 64) u128 128),(R (R Z756 u80 80) u95 95),(R (R Z756 u80 80) u95 95)⟩,Z2064,(R u57 (R u27 Z3014 27) 57),Z5007⟩,⟨⟨Z1134,(R Z7421 u80 80),Z1134,Z1134⟩,Z2388,Z3359,(R (R Z5794 u45 45) u109 109)⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z6386 u46 46),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u96 Z1643 96),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2714,Z3806⟩,⟨⟨(R Z541 u67 67),(R (R Z6763 u64 64) u128 128),(R Z541 u67 67),(R Z541 u67 67)⟩,Z1954,Z2859,(R (R Z4845 u14 14) u78 78)⟩,⟨⟨(R (R (R Z915 u66 66) u86 86) u90 90),(R Z7143 u95 95),(R (R (R Z915 u66 66) u86 86) u90 90),(R (R (R Z915 u66 66) u86 86) u90 90)⟩,(R u57 (R u42 Z2086 42) 57),Z3092,Z5229⟩,⟨⟨(R Z1180 u95 95),(R (R (R Z7483 u46 46) u47 47) u80 80),(R Z1180 u95 95),(R Z1180 u95 95)⟩,Z2447,Z3472,Z5854⟩⟩,⟨⟨⟨Z315,Z6502,Z315,Z315⟩,⟨(R (R Z1760 u66 66) u106 106),Z7821,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,(R u117 Z2739 117),Z3861⟩,⟨⟨(R u68 Z580 68),(R (R (R Z6880 u46 46) u64 64) u128 128),(R u68 Z580 68),(R u68 Z580 68)⟩,Z1976,(R Z2911 u128 128),(R (R (R (R Z4877 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R u4 Z986 4),(R (R (R Z7201 u64 64) u80 80) u128 128),(R u4 Z986 4),(R u4 Z986 4)⟩,Z2224,Z3158,Z5521⟩,⟨⟨(R u26 Z1300 26),(R (R Z7545 u64 64) u128 128),(R u26 Z1300 26),(R u26 Z1300 26)⟩,(R (R Z2504 u80 80) u128 128),Z3589,(R Z5994 u95 95)⟩⟩,⟨⟨⟨(R u4 Z351 4),Z6622,(R u4 Z351 4),(R u4 Z351 4)⟩,Z1818,(R u53 Z2756 53),(R (R Z4734 u14 14) u78 78)⟩,⟨⟨Z706,(R Z6944 u80 80),Z706,Z706⟩,Z2026,(R u121 Z2942 121),(R (R Z4897 u14 14) u78 78)⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),(R (R Z7303 u46 46) u80 80),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,(R u42 Z2254 42),(R (R Z3234 u47 47) u64 64),Z5658⟩,⟨⟨(R u26 Z1410 26),(R (R (R Z7631 u47 47) u64 64) u128 128),(R u26 Z1410 26),(R u26 Z1410 26)⟩,Z2609,Z3677,Z6130⟩⟩⟩,⟨⟨⟨⟨(R u68 Z172 68),(R Z6306 u80 80),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u96 Z1530 96),(R (R Z7702 u47 47) u95 95),(R u96 Z1530 96),(R u96 Z1530 96)⟩,Z2683,Z3775⟩,⟨⟨(R u65 Z431 65),(R (R Z6686 u64 64) u128 128),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u53 Z1874 53),(R u53 Z2821 53),(R (R Z4817 u14 14) u78 78)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z7078 u46 46) u80 80),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,Z2070,(R u121 Z3028 121),(R (R Z5031 u45 45) u109 109)⟩,⟨⟨Z1151,(R (R (R Z7433 u64 64) u80 80) u128 128),Z1151,Z1151⟩,(R (R Z2398 u78 78) u109 109),Z3384,(R (R Z5823 u45 45) u109 109)⟩⟩,⟨⟨⟨Z225,Z6406,Z225,Z225⟩,⟨(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R (R Z7781 u64 64) u95 95) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128),(R (R u96 (R (R Z1657 u80 80) u95 95) 96) u128 128)⟩,Z2718,Z3828⟩,⟨⟨Z546,(R (R (R Z6792 u64 64) u80 80) u128 128),Z546,Z546⟩,Z1963,(R Z2881 u64 64),(R (R Z4852 u14 14) u78 78)⟩,⟨⟨(R Z940 u3 3),(R (R (R Z7169 u46 46) u64 64) u128 128),(R Z940 u3 3),(R Z940 u3 3)⟩,(R (R (R u42 Z2157 42) u46 46) u58 58),(R Z3099 u128 128),Z5247⟩,⟨⟨(R u22 Z1186 22),(R (R (R Z7488 u64 64) u80 80) u128 128),(R u22 Z1186 22),(R u22 Z1186 22)⟩,(R Z2451 u109 109),Z3527,Z5862⟩⟩,⟨⟨⟨(R Z329 u67 67),(R (R Z6529 u64 64) u128 128),(R Z329 u67 67),(R Z329 u67 67)⟩,⟨(R (R Z1764 u66 66) u106 106),(R (R (R Z7841 u47 47) u64 64) u128 128),(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,(R u117 Z2743 117),Z3873⟩,⟨⟨(R u68 Z592 68),(R Z6902 u80 80),(R u68 Z592 68),(R u68 Z592 68)⟩,(R Z2002 u47 47),(R u121 Z2930 121),(R (R (R (R Z4881 u14 14) u45 45) u78 78) u109 109)⟩,⟨⟨(R u68 Z999 68),(R (R Z7256 u64 64) u128 128),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2233,(R (R Z3183 u46 46) u58 58),(R (R Z5534 u45 45) u109 109)⟩,⟨⟨(R (R u26 (R Z1311 u25 25) 26) u58 58),(R Z7574 u46 46),(R (R u26 (R Z1311 u25 25) 26) u58 58),(R (R u26 (R Z1311 u25 25) 26) u58 58)⟩,(R u57 (R u53 Z2518 53) 57),Z3596,(R Z6018 u47 47)⟩⟩,⟨⟨⟨(R u68 Z366 68),Z6634,(R u68 Z366 68),(R u68 Z366 68)⟩,(R u4 Z1828 4),(R u53 (R u22 Z2762 22) 53),(R (R Z4742 u14 14) u78 78)⟩,⟨⟨Z711,(R (R Z6970 u64 64) u128 128),Z711,Z711⟩,Z2030,(R u121 Z2973 121),(R (R Z4901 u14 14) u78 78)⟩,⟨⟨(R u117 Z1065 117),(R (R Z7361 u64 64) u128 128),(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2274,(R (R Z3259 u95 95) u128 128),(R (R Z5680 u45 45) u109 109)⟩,⟨⟨Z1447,(R (R Z7656 u46 46) u95 95),Z1447,Z1447⟩,Z2623,Z3689,Z6162⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17606 ok17606)
