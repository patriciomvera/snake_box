import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s34394 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3473749) (lf 90117) (lf 90117)) (node (lf 6641602578041397330052) (lf 126450682986524) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5973286983) (lf 1035947768579670106) (lf 5973286983) (lf 5973286983)) (node (lf 1859787) (lf 846761402273316884) (lf 1859787) (lf 1859787))) (node (node (lf 7379454317793767374980) (lf 3416479) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 9371909854331165917228) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912858300559) (lf 1022405086409916438) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056403) (lf 936852086921494554) (lf 2056403) (lf 2056403))) (node (node (lf 1543675923) (lf 1035930177937129530) (lf 1543675923) (lf 1543675923)) (node (lf 103916265447573) (lf 8043708259921224646714) (lf 103916265447573) (lf 103916265447573)) (node (lf 972895731106496662) (lf 1022431476434206768) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 14093884496544902529086) (lf 891816092124102704) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1269787) (lf 1144039658738401380) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 9372081008709192351820) (lf 8523341883) (lf 8523341883)) (node (lf 128108474179749) (lf 846761401736445964) (lf 128108474179749) (lf 128108474179749)) (node (lf 3277089) (lf 140750776680518) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1335431) (lf 3539291) (lf 1335431) (lf 1335431)) (node (lf 3288670245) (lf 125351842578460) (lf 3288670245) (lf 3288670245)) (node (lf 15638077641) (lf 1022398488668962828) (lf 15638077641) (lf 15638077641)) (node (lf 15906676941) (lf 1153018271562596372) (lf 15906676941) (lf 15906676941))) (node (node (lf 1155085) (lf 112159112134684) (lf 1155085) (lf 1155085)) (node (lf 4228259855) (lf 837768492375031860) (lf 4228259855) (lf 4228259855)) (node (lf 62127843418129) (lf 124807187480602) (lf 62127843418129) (lf 62127843418129)) (node (lf 16980549861) (lf 8560081971703559094304) (lf 16980549861) (lf 16980549861))) (node (node (lf 1220629) (lf 1144026464464650316) (lf 1220629) (lf 1220629)) (node (lf 12819308695) (lf 9298122885732774887482) (lf 12819308695) (lf 12819308695)) (node (lf 12765696389844703002698) (lf 127558584074344) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3260675) (lf 1153035865627951152) (lf 3260675) (lf 3260675))) (node (node (lf 15944730714125) (lf 927836086473162780) (lf 15944730714125) (lf 15944730714125)) (node (lf 4765294659) (lf 9298140911126400680014) (lf 4765294659) (lf 4765294659)) (node (lf 135805324288167) (lf 855787292689154060) (lf 135805324288167) (lf 135805324288167)) (lf 3359023))) (node (node (node (lf 1613957) (lf 3457383) (lf 1613957) (lf 1613957)) (node (lf 1400875) (lf 837764094328520748) (lf 1400875) (lf 1400875)) (node (lf 14698504387) (lf 124803965763596) (lf 14698504387) (lf 14698504387)) (node (lf 17114718439) (lf 1153025968144105492) (lf 17114718439) (lf 17114718439))) (node (node (lf 918828891447050372) (lf 9060614172) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7583703057) (lf 9298086853637220974644) (lf 7583703057) (lf 7583703057)) (node (lf 6107619411) (lf 1022435873407041568) (lf 6107619411) (lf 6107619411)) (node (lf 7986815065) (lf 1153025968949411872) (lf 7986815065) (lf 7986815065))) (node (node (lf 10256777027746147745798) (lf 125353251864660) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 466997) (lf 9372080998813587701818) (lf 466997) (lf 466997)) (node (lf 69825364418639) (lf 1022435875957178438) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 972885284268736580) (lf 3260685) (lf 3260685))) (node (node (lf 87971266216078) (lf 98963563118620) (lf 87971266216078) (lf 87971266216078)) (node (lf 97926681115941660810297348) (lf 1026940568519524436) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454227529) (lf 6493920524759159963662) (lf 62129454227529) (lf 62129454227529)) (lf 3522875))) (node (node (node (lf 598057) (lf 3391859) (lf 598057) (lf 598057)) (node (lf 59926403915789) (lf 7896134299634698403884) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027432077) (lf 1022435872199081998) (lf 14027432077) (lf 14027432077)) (node (lf 974947) (lf 891816090379272214) (lf 974947) (lf 974947))) (node (node (lf 5435957261) (lf 1144008872278605868) (lf 5435957261) (lf 5435957261)) (node (lf 12148170899) (lf 9371972909123995729972) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 140752723410980) (lf 52232775721031) (lf 52232775721031)) (node (lf 2072701) (lf 6789194543922755797030) (lf 2072701) (lf 2072701))) (node (node (lf 2214797333) (lf 1144031961552699399) (lf 2214797333) (lf 2214797333)) (node (lf 9224227824150620029098) (lf 8486466156383682871372) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 827491) (lf 140753059471464) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 8560262132181328658494) (lf 3211543) (lf 3211543))) (node (node (lf 8338730055520019054755) (lf 981896874993221660) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217821735768226848774) (lf 8486484176279750525014) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 909411) (lf 1153022669206519822) (lf 909411) (lf 909411)) (lf 3260743)))) (node (node (node (node (lf 548871) (lf 3424599) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 981902372551442460) (lf 1368103) (lf 1368103)) (node (lf 7047028805) (lf 1144034160576168026) (lf 7047028805) (lf 7047028805)) (node (lf 1941613) (lf 846764700808249364) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3539325) (lf 5033271307) (lf 5033271307)) (node (lf 130303739076749) (lf 9298140892434703007788) (lf 130303739076749) (lf 130303739076749)) (node (lf 113813078204559) (lf 1022424877619511318) (lf 113813078204559) (lf 113813078204559)) (node (lf 9224480056518695862450) (lf 1153025968546758682) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3422773267) (lf 112159112200268) (lf 3422773267) (lf 3422773267)) (node (lf 134702591025301) (lf 9371873833230728282170) (lf 134702591025301) (lf 134702591025301)) (node (lf 1108003719927611542) (lf 140754334122032) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 141304358953151) (lf 1044938479454978096) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 50031738724379) (lf 1144040757645852677) (lf 50031738724379) (lf 50031738724379)) (node (lf 17114325179) (lf 1035941170838667342) (lf 17114325179) (lf 17114325179)) (node (lf 8707908163813707907236) (lf 846764700271378444) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3227941) (lf 140751447769168) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1597579) (lf 3318163) (lf 1597579) (lf 1597579)) (node (lf 7046832169) (lf 1135033558256893980) (lf 7046832169) (lf 7046832169)) (node (lf 5302231115) (lf 1022407284762116108) (lf 5302231115) (lf 5302231115)) (node (lf 15906480301) (lf 8560117993903508357140) (lf 15906480301) (lf 15906480301))) (node (node (lf 42334217707533) (lf 5637373959) (lf 42334217707533) (lf 42334217707533)) (node (lf 11142328850567661961254) (lf 837768494254080052) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 12396716465226540187664) (lf 1022435873004388378) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1040503) (lf 7969822190140798730272) (lf 1040503) (lf 1040503))) (node (node (lf 46731190542357) (lf 113255335444487) (lf 46731190542357) (lf 46731190542357)) (node (lf 16577405079) (lf 981886980865081402) (lf 16577405079) (lf 16577405079)) (node (lf 104576584825607806998102042) (lf 1022424880303865918) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3514795) (lf 140749300285488) (lf 3514795) (lf 3514795))) (node (node (lf 1279038238836817932) (lf 1026915279751708700) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624713411) (lf 9371972923417646891086) (lf 13624713411) (lf 13624713411)) (node (lf 9076870068535266394278) (lf 1044938477039058956) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3522863))) (node (node (node (lf 581639) (lf 3391851) (lf 581639) (lf 581639)) (node (lf 352291) (lf 8486340038001930223660) (lf 352291) (lf 352291)) (node (lf 44535388921925) (lf 1022398488803180558) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129856913489) (lf 936830092662407188) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 9961593089371192508422) (lf 139646432673799) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 11879678096) (lf 1026919677798547508) (lf 11879678096) (lf 11879678096)) (node (lf 14698569923) (lf 140754333990944) (lf 14698569923) (lf 14698569923)) (node (lf 1693418338862825560) (lf 1153040262600785952) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 118207768879251) (lf 8926396500) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622761) (lf 8412643151291691417676) (lf 12416622761) (lf 12416622761)) (node (lf 1576329145188270158) (lf 1022435876628267088) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3211535) (lf 108864268386374) (lf 3211535) (lf 3211535))) (node (node (lf 104463940632718) (lf 927843783054671900) (lf 104463940632718) (lf 104463940632718)) (node (lf 918844288368394372) (lf 1144034160575987796) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 7584161833) (lf 846759202847375374) (lf 7584161833) (lf 7584161833)) (lf 3473729))) (node (node (node (lf 1384583) (lf 3252619) (lf 1384583) (lf 1384583)) (node (lf 11068532859376786292748) (lf 9371873825534146887724) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 8707800064226900869260) (lf 1022408384810631188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 811059) (lf 1153025968278323222) (lf 811059) (lf 811059))) (node (node (lf 9731956877) (lf 1026919680013271092) (lf 9731956877) (lf 9731956877)) (node (lf 12550824099) (lf 1144013269855240244) (lf 12550824099) (lf 12550824099)) (node (lf 65426915254295) (lf 124807187578918) (lf 65426915254295) (lf 65426915254295)) (node (lf 208915598884972) (lf 8560118003799113007142) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 5972959257) (lf 119854284357639) (lf 5972959257) (lf 5972959257)) (node (lf 9224227823600260169882) (lf 8486484170782192386124) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892579) (lf 7305550241306580729868) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 7674737355146901635140) (lf 3326231) (lf 3326231))) (node (node (lf 55528894341157) (lf 1144026463994478620) (lf 55528894341157) (lf 55528894341157)) (node (lf 118211393151171) (lf 9298185951520720978006) (lf 118211393151171) (lf 118211393151171)) (node (lf 811051) (lf 1153025967741452302) (lf 811051) (lf 811051)) (lf 3457357)))) (node (node (node (node (lf 548899) (lf 3227993) (lf 548899) (lf 548899)) (node (lf 15503532199) (lf 1135024762163740700) (lf 15503532199) (lf 15503532199)) (node (lf 13490512069) (lf 1135032458745348196) (lf 13490512069) (lf 13490512069)) (node (lf 7584194605) (lf 7231862348601457147924) (lf 7584194605) (lf 7584194605))) (node (node (lf 10403029131) (lf 3441023) (lf 10403029131) (lf 10403029131)) (node (lf 8707655931444491223180) (lf 9298185928430976794668) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8781587041621250719886) (lf 124804636852246) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 958549) (lf 7969732118148251156512) (lf 958549) (lf 958549))) (node (node (lf 12013707411) (lf 1035940073407561804) (lf 12013707411) (lf 12013707411)) (node (lf 134702322458773) (lf 1035930175722389562) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 1022431476971077688) (lf 5973385289) (lf 5973385289)) (node (lf 1153061709118554302) (lf 8560145030894435418160) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 14698111123) (lf 139646433361927) (lf 14698111123) (lf 14698111123)) (node (lf 4228325409) (lf 8043744299713359953998) (lf 4228325409) (lf 4228325409)) (node (lf 65428391796839) (lf 7231862344203410636812) (lf 65428391796839) (lf 65428391796839)) (lf 3227943))) (node (node (node (lf 7158066364012550996100) (lf 3391845) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12416524455) (lf 1144052852273938460) (lf 12416524455) (lf 12416524455)) (node (lf 6107521091) (lf 792710508485935116) (lf 6107521091) (lf 6107521091)) (node (lf 7584211023) (lf 936852086518841364) (lf 7584211023) (lf 7584211023))) (node (node (lf 81000834017446539126980612) (lf 119852807454725) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11142328850567259275278) (lf 918833285667848244) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 14027448465) (lf 1022407286104293408) (lf 14027448465) (lf 14027448465)) (node (lf 8523800663) (lf 936852087324147744) (lf 8523800663) (lf 8523800663))) (node (node (lf 83418980840614172431630340) (lf 113258758275150) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16577257623) (lf 1026922977138868282) (lf 16577257623) (lf 16577257623)) (node (lf 1794253) (lf 1022425980218163268) (lf 1794253) (lf 1794253)) (node (lf 3211529) (lf 8560145035292481929272) (lf 3211529) (lf 3211529))) (node (node (lf 12819112091) (lf 837768490630152220) (lf 12819112091) (lf 12819112091)) (node (lf 8338874188302428700867) (lf 1144027563506401358) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 62129454243941) (lf 8560145011103226118156) (lf 62129454243941) (lf 62129454243941)) (lf 3424565))) (node (node (node (lf 1630343) (lf 3375473) (lf 1630343) (lf 1630343)) (node (lf 12550774955) (lf 7600977387255553949740) (lf 12550774955) (lf 12550774955)) (node (lf 12248998395249496195084) (lf 1022407284896333838) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 111225344864161882050265136) (lf 6789122477532624715798) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 927820697673220230) (lf 981879285692973100) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 3959857203) (lf 8043744285419708792884) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369429) (lf 124807187562532) (lf 48933972369429) (lf 48933972369429)) (node (lf 1024123) (lf 1153012775078117412) (lf 1024123) (lf 1024123))) (node (node (lf 14429642899) (lf 1026938371845161046) (lf 14429642899) (lf 14429642899)) (node (lf 32439015923739) (lf 963882476215369804) (lf 32439015923739) (lf 32439015923739)) (node (lf 2105553) (lf 140752723771472) (lf 2105553) (lf 2105553)) (node (lf 3424531) (lf 118759873036376) (lf 3424531) (lf 3424531))) (node (node (lf 1297054836503805968) (lf 1026922976333217820) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 1026932878649892996) (lf 1144039658134208596) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1049465172316979368) (lf 7674566188674247294990) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3178821))) (node (node (node (lf 1384581) (lf 3449251) (lf 1384581) (lf 1384581)) (node (lf 97318390292621) (lf 1035922479140995116) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523139599) (lf 1022424877485293588) (lf 44535523139599) (lf 44535523139599)) (node (lf 2007267) (lf 1153049058022850582) (lf 2007267) (lf 2007267))) (node (node (lf 10805715085) (lf 1144013269854748677) (lf 10805715085) (lf 10805715085)) (node (lf 29140480991253) (lf 8043699252721969889338) (lf 29140480991253) (lf 29140480991253)) (node (lf 103367511405016791359471638) (lf 140752723427366) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 17249050861) (lf 846777896827027504) (lf 17249050861) (lf 17249050861))) (node (node (lf 12416393367) (lf 1035953265466703877) (lf 12416393367) (lf 12416393367)) (node (lf 139100905971885) (lf 8486529206778466173004) (lf 139100905971885) (lf 139100905971885)) (node (lf 59930430971941) (lf 6051198665889813790732) (lf 59930430971941) (lf 59930430971941)) (node (lf 3375389) (lf 936856480941473860) (lf 3375389) (lf 3375389))) (node (node (lf 88255274414894044227608580) (lf 1026933971449659420) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 7896134315035445444742) (lf 9371981935014948159574) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1958125) (lf 1153030365788028942) (lf 1958125) (lf 1958125)) (lf 3490127)))) (node (node (node (node (lf 1335429) (lf 3391835) (lf 1335429) (lf 1335429)) (node (lf 2751782949) (lf 119854284357660) (lf 2751782949) (lf 2751782949)) (node (lf 14027399365) (lf 1144040757645934694) (lf 14027399365) (lf 14027399365)) (node (lf 8389501005) (lf 7010555462912068419604) (lf 8389501005) (lf 8389501005))) (node (node (lf 11476787339) (lf 94566925828124) (lf 11476787339) (lf 11476787339)) (node (lf 3288686631) (lf 1135001672419770412) (lf 3288686631) (lf 3288686631)) (node (lf 1712209) (lf 1022405086678351898) (lf 1712209) (lf 1712209)) (node (lf 8389566517) (lf 7010555469509138186272) (lf 8389566517) (lf 8389566517))) (node (node (lf 14161207443) (lf 112157702848519) (lf 14161207443) (lf 14161207443)) (node (lf 9002839869819446395028) (lf 8043744288718243676218) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384921) (lf 140754334187576) (lf 14564384921) (lf 14564384921)) (node (lf 3162371) (lf 891809489551409200) (lf 3162371) (lf 3162371))) (node (node (lf 120409073868939) (lf 1144052852273938439) (lf 120409073868939) (lf 120409073868939)) (node (lf 175926021652512) (lf 9298122896727891165262) (lf 175926021652512) (lf 175926021652512)) (node (lf 108203214782563297027211302) (lf 1153018271025725452) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3440941))) (node (node (node (lf 565253) (lf 3539301) (lf 565253) (lf 565253)) (node (lf 15637749925) (lf 810742498443296812) (lf 15637749925) (lf 15637749925)) (node (lf 13758980235) (lf 1022424876948422668) (lf 13758980235) (lf 13758980235)) (node (lf 909415) (lf 140750106034196) (lf 909415) (lf 909415))) (node (node (lf 112711552868493) (lf 125353251864604) (lf 112711552868493) (lf 112711552868493)) (node (lf 7583703085) (lf 927840484922605620) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 124807187529760) (lf 1728595) (lf 1728595)) (node (lf 2089207) (lf 140750106132512) (lf 2089207) (lf 2089207))) (node (node (lf 98966046916740) (lf 1144027563506122757) (lf 98966046916740) (lf 98966046916740)) (node (lf 1107986675349635222) (lf 9298194943326812946490) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 16913219788) (lf 1044959921273897028) (lf 16913219788) (lf 16913219788)) (node (lf 3326217) (lf 1153040264211398712) (lf 3326217) (lf 3326217))) (node (node (lf 10403111055) (lf 963869282075574300) (lf 10403111055) (lf 10403111055)) (node (lf 55530505183301) (lf 1035945568885194836) (lf 55530505183301) (lf 55530505183301)) (node (lf 7584161895) (lf 1153035863212032012) (lf 7584161895) (lf 7584161895)) (lf 3391803))) (node (node (node (lf 335889) (lf 3482023) (lf 335889) (lf 335889)) (node (lf 1417261) (lf 8486421102795223040044) (lf 1417261) (lf 1417261)) (node (lf 114912724082829) (lf 1022424877082640398) (lf 114912724082829) (lf 114912724082829)) (node (lf 974965) (lf 1153012774138593302) (lf 974965) (lf 974965))) (node (node (lf 3288473615) (lf 1035922481221517356) (lf 3288473615) (lf 3288473615)) (node (lf 11289668610479358230546) (lf 8486484157588052852788) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 12544308436063486623764) (lf 936838890701586468) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2072827) (lf 7674701308757696561188) (lf 2072827) (lf 2072827))) (node (node (lf 1677910037) (lf 117655261069319) (lf 1677910037) (lf 1677910037)) (node (lf 11585104749883086422042) (lf 112157702914124) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14564335777) (lf 140752723837016) (lf 14564335777) (lf 14564335777)) (node (lf 3277077) (lf 882809986878046270) (lf 3277077) (lf 3277077))) (node (node (lf 2617548835) (lf 1144016568389681180) (lf 2617548835) (lf 2617548835)) (node (lf 56630687948871) (lf 138546787516500) (lf 56630687948871) (lf 56630687948871)) (node (lf 909421) (lf 846773496498749454) (lf 909421) (lf 909421)) (lf 3293509))) (node (node (node (lf 1646737) (lf 3187075) (lf 1646737) (lf 1646737)) (node (lf 103915728511141) (lf 8043744281021662281772) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784527) (lf 124804502634516) (lf 52232238784527) (lf 52232238784527)) (node (lf 2023651) (lf 846773497304055834) (lf 2023651) (lf 2023651))) (node (node (lf 14027071633) (lf 918836583665713157) (lf 14027071633) (lf 14027071633)) (node (lf 11363716796102272647188) (lf 9298077849736501100602) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804250415303) (lf 103365905178672) (lf 135804250415303) (lf 135804250415303)) (node (lf 16980484285) (lf 8560118009296671146032) (lf 16980484285) (lf 16980484285))) (node (node (lf 14563877013) (lf 1135032459349426276) (lf 14563877013) (lf 14563877013)) (node (lf 138551150198956) (lf 1035940071998275660) (lf 138551150198956) (lf 138551150198956)) (node (lf 107598678076771388835266596) (lf 8559955859918876213260) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522845) (lf 1153040265016705092) (lf 3522845) (lf 3522845))) (node (node (lf 99517413531813) (lf 1144027563506122780) (lf 99517413531813) (lf 99517413531813)) (node (lf 8486466157489704943750) (lf 8486529214475047567450) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941675) (lf 5903633724897170210836) (lf 1941675) (lf 1941675)) (lf 3260753))))) (node (node (node (node (node (lf 90119) (lf 3490133) (lf 90119) (lf 90119)) (node (lf 8412490009117514285188) (lf 7516880924) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7047028807) (lf 9298194960918998990938) (lf 7047028807) (lf 7047028807)) (node (lf 1859755) (lf 7010456383720266088468) (lf 1859755) (lf 1859755))) (node (node (lf 1006739467) (lf 3441021) (lf 1006739467) (lf 1006739467)) (node (lf 130304007577741) (lf 8412697176895033917484) (lf 130304007577741) (lf 130304007577741)) (node (lf 131405666967751) (lf 1022407285433204758) (lf 131405666967751) (lf 131405666967751)) (node (lf 1859795) (lf 972880883940524058) (lf 1859795) (lf 1859795))) (node (node (lf 1812111379) (lf 102263507779642) (lf 1812111379) (lf 1812111379)) (node (lf 134702859493557) (lf 8486430117691059191866) (lf 134702859493557) (lf 134702859493557)) (node (lf 1108004270019068054) (lf 1044959919931719728) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 14093884496544902398014) (lf 936852088397889584) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 32437539397651) (lf 126451354222597) (lf 32437539397651) (lf 32437539397651)) (node (lf 1040447) (lf 963883575726997582) (lf 1040447) (lf 1040447)) (node (lf 134705543946405) (lf 7010456379322219577356) (lf 134705543946405) (lf 134705543946405)) (node (lf 3326241) (lf 972891875030270032) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1597575) (lf 3162463) (lf 1597575) (lf 1597575)) (node (lf 3825541157) (lf 1135032458745249820) (lf 3825541157) (lf 3825541157)) (node (lf 15638143177) (lf 1022399588180606988) (lf 15638143177) (lf 15638143177)) (node (lf 15906676909) (lf 846777894947979284) (lf 15906676909) (lf 15906676909))) (node (node (lf 24740957888523) (lf 113258623778844) (lf 24740957888523) (lf 24740957888523)) (node (lf 4228210703) (lf 7896044232040197341236) (lf 4228210703) (lf 4228210703)) (node (lf 12396716465226540220488) (lf 1022424877887946778) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 16980549813) (lf 1153018272367902752) (lf 16980549813) (lf 16980549813))) (node (node (lf 46731190509587) (lf 1144026463994478599) (lf 46731190509587) (lf 46731190509587)) (node (lf 16577454265) (lf 9371909862027747311674) (lf 16577454265) (lf 16577454265)) (node (lf 12765696389844703002650) (lf 17181409379) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326211) (lf 8560262124484747264048) (lf 3326211) (lf 3326211))) (node (node (lf 18143888187405) (lf 94563637493788) (lf 18143888187405) (lf 18143888187405)) (node (lf 5033746499) (lf 9371927887421373104206) (lf 5033746499) (lf 5033746499)) (node (lf 128108608413863) (lf 936852085981970444) (lf 128108608413863) (lf 128108608413863)) (lf 3408175))) (node (node (node (lf 122887) (lf 3506535) (lf 122887) (lf 122887)) (node (lf 368683) (lf 7896044227642150830124) (lf 368683) (lf 368683)) (node (lf 14698504331) (lf 1044959917515800588) (lf 14698504331) (lf 14698504331)) (node (lf 16040911055) (lf 1153029266679037972) (lf 16040911055) (lf 16040911055))) (node (node (lf 918828891648401540) (lf 138547391594524) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318323159184) (lf 9371873829932193398836) (lf 97318323159184) (lf 97318323159184)) (node (lf 14698602707) (lf 124805307940896) (lf 14698602707) (lf 14698602707)) (node (lf 7986815033) (lf 1153029267484344352) (lf 7986815033) (lf 7986815033))) (node (node (lf 1252047977019793414) (lf 125353386082388) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 3825639465) (lf 927853679062138956) (lf 3825639465) (lf 3825639465)) (node (lf 1576312102422495310) (lf 124807858077766) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3293453) (lf 1044942878306795588) (lf 3293453) (lf 3293453))) (node (node (lf 104464343318678) (lf 1135006070465789980) (lf 104464343318678) (lf 104464343318678)) (node (lf 97926681115943860034904068) (lf 1035947767908483156) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 7047258185) (lf 7010429358823966933006) (lf 7047258185) (lf 7047258185)) (lf 3350935))) (node (node (node (lf 79791760605869320014184452) (lf 3424627) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 11068262641749675245580) (lf 8043708252224643252268) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 130306155323533) (lf 124804099981326) (lf 130306155323533) (lf 130306155323533)) (node (lf 974931) (lf 972880883672088598) (lf 974931) (lf 974931))) (node (node (lf 3288604689) (lf 1144008872412823596) (lf 3288604689) (lf 3288604689)) (node (lf 1532083) (lf 9298194940028278063156) (lf 1532083) (lf 1532083)) (node (lf 65427317923927) (lf 140754334023716) (lf 65427317923927) (lf 65427317923927)) (node (lf 1711436586065756268) (lf 846773498109362214) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3825410069) (lf 1026940570734198874) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029082) (lf 963882477960216652) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843875) (lf 140754334580840) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 1153040264614051902) (lf 3227927) (lf 3227927))) (node (node (lf 1351717) (lf 1035940071326973980) (lf 1351717) (lf 1351717)) (node (lf 118211393167559) (lf 981902374027870294) (lf 118211393167559) (lf 118211393167559)) (node (lf 909387) (lf 140750105985038) (lf 909387) (lf 909387)) (lf 3342663)))) (node (node (node (node (lf 155659) (lf 3490135) (lf 155659) (lf 155659)) (node (lf 6912548903) (lf 1026938369496236060) (lf 6912548903) (lf 6912548903)) (node (lf 5973352521) (lf 9372081016405773746266) (lf 5973352521) (lf 5973352521)) (node (lf 7584194661) (lf 7010483405318030360596) (lf 7584194661) (lf 7584194661))) (node (node (lf 1812062219) (lf 3359103) (lf 1812062219) (lf 1812062219)) (node (lf 130304812884109) (lf 9371927868729675431980) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405532684431) (lf 1022425977131155478) (lf 131405532684431) (lf 131405532684431)) (node (lf 2007157) (lf 1153035864151556122) (lf 2007157) (lf 2007157))) (node (node (lf 82814444134824463330082835) (lf 963882479503720524) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 103915996881045) (lf 963872580610719802) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 124807187726392) (lf 1777753) (lf 1777753)) (node (lf 1153061709118619886) (lf 140750106263600) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10404224881745549475850) (lf 138547391594608) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 17114325179) (lf 113257214541902) (lf 17114325179) (lf 17114325179)) (node (lf 9003056068993060733092) (lf 7010483400919983849484) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3260709) (lf 140751984640088) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1335443) (lf 3342687) (lf 1335443) (lf 1335443)) (node (lf 7046897705) (lf 1144040757645852700) (lf 7046897705) (lf 7046897705)) (node (lf 5167996995) (lf 1022408384273760268) (lf 5167996995) (lf 5167996995)) (node (lf 1957999) (lf 1153022669609173012) (lf 1957999) (lf 1957999))) (node (node (lf 42334217805837) (lf 9060384796) (lf 42334217805837) (lf 42334217805837)) (node (lf 11142328842870677880846) (lf 9297996781644673400884) (lf 11142328842870677880846) (lf 11142328842870677880846)) (node (lf 12396716465226405969936) (lf 124804905287706) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 974951) (lf 1153022670414479392) (lf 974951) (lf 974951))) (node (node (lf 46732801187861) (lf 963883579015348302) (lf 46732801187861) (lf 46732801187861)) (node (lf 12819259559) (lf 9298140900131284402234) (lf 12819259559) (lf 12819259559)) (node (lf 14698569883) (lf 1022431477373730878) (lf 14698569883) (lf 14698569883)) (node (lf 3547567) (lf 1153049059767681072) (lf 3547567) (lf 3547567))) (node (node (lf 1279039888305586188) (lf 94565516541980) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 14161584323) (lf 1035941171509903438) (lf 14161584323) (lf 14161584323)) (node (lf 9076843046387410583718) (lf 140750105968652) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3277107))) (node (node (node (lf 1171591) (lf 3457387) (lf 1171591) (lf 1171591)) (node (lf 483371) (lf 837764096207568940) (lf 483371) (lf 483371)) (node (lf 44535388921869) (lf 1022399588314824718) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454063665) (lf 1153035863748902932) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9731956875) (lf 139647037456412) (lf 9731956875) (lf 9731956875)) (node (lf 11879645328) (lf 98963563380788) (lf 11879645328) (lf 11879645328)) (node (lf 14698569875) (lf 1022408385884373028) (lf 14698569875) (lf 14698569875)) (node (lf 1693418338862825528) (lf 140748226543648) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 1253527) (lf 138547391594580) (lf 1253527) (lf 1253527)) (node (lf 12416622745) (lf 927853680941187148) (lf 12416622745) (lf 12416622745)) (node (lf 1777873) (lf 124808529166416) (lf 1777873) (lf 1777873)) (node (lf 3244303) (lf 140750777450566) (lf 3244303) (lf 3244303))) (node (node (lf 1318945) (lf 102260219002908) (lf 1318945) (lf 1318945)) (node (lf 8412634141899923931268) (lf 1035953265466703956) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608659625) (lf 1153003977508569102) (lf 128108608659625) (lf 128108608659625)) (lf 3522881))) (node (node (node (lf 1646727) (lf 3375481) (lf 1646727) (lf 1646727)) (node (lf 11068532857727317475340) (lf 963864884029325356) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1695823) (lf 1022413882368851988) (lf 1695823) (lf 1695823)) (node (lf 679987) (lf 1153029266813255702) (lf 679987) (lf 679987))) (node (node (lf 10805715087) (lf 1035926877187244037) (lf 10805715087) (lf 10805715087)) (node (lf 12550824083) (lf 9372080995515052818484) (lf 12550824083) (lf 12550824083)) (node (lf 52232641372183) (lf 1022424878693253158) (lf 52232641372183) (lf 52232641372183)) (node (lf 1711436586065756268) (lf 140750106181670) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5973155865) (lf 1144034160575987717) (lf 5973155865) (lf 5973155865)) (node (lf 103916399665325) (lf 981896876469731404) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859779) (lf 7674485122781442850828) (lf 1859779) (lf 1859779)) (node (lf 3162395) (lf 891820484667686980) (lf 3162395) (lf 3162395))) (node (node (lf 88253503491431971867082756) (lf 113255335444508) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 127007486173379) (lf 9371972927815693402198) (lf 127007486173379) (lf 127007486173379)) (node (lf 1007659) (lf 7305793436785970806798) (lf 1007659) (lf 1007659)) (lf 3490125)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 1144031961552699420) (lf 15503515811) (lf 15503515811)) (node (lf 14027399367) (lf 1144039658134306916) (lf 14027399367) (lf 14027399367)) (node (lf 8389501029) (lf 6494001592850987663380) (lf 8389501029) (lf 8389501029))) (node (node (lf 11476770955) (lf 3473791) (lf 11476770955) (lf 11476770955)) (node (lf 8707709976289488486540) (lf 9371972904725949218860) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1071971074416656526) (lf 1044959918186889238) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 958517) (lf 6494001599448057430048) (lf 958517) (lf 958517))) (node (node (lf 14161191059) (lf 1035940073541779532) (lf 14161191059) (lf 14161191059)) (node (lf 6936804533563976614036) (lf 102262098264122) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385241) (lf 1022435875017654328) (lf 5973385241) (lf 5973385241)) (node (lf 1148555360443678910) (lf 1153025970023153712) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 12550627467) (lf 139647037456496) (lf 12550627467) (lf 12550627467)) (node (lf 4228259873) (lf 8412679181188222074958) (lf 4228259873) (lf 4228259873)) (node (lf 57731273252903) (lf 846773496364531724) (lf 57731273252903) (lf 57731273252903)) (lf 3309863))) (node (node (node (lf 106501) (lf 3424613) (lf 106501) (lf 106501)) (node (lf 15637749927) (lf 7600869300864496861228) (lf 15637749927) (lf 15637749927)) (node (lf 13893214411) (lf 1022418279878557708) (lf 13893214411) (lf 13893214411)) (node (lf 925807) (lf 972880883537870868) (lf 925807) (lf 925807))) (node (node (lf 81000834017453136398098436) (lf 119855693643804) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1450033) (lf 7896125296833490157620) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 1022408385615937568) (lf 14027432137) (lf 14027432137)) (node (lf 7986798679) (lf 972880884343177248) (lf 7986798679) (lf 7986798679))) (node (node (lf 810731505810817156) (lf 1135020364117164037) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 855785096216887446) (lf 9298185936127558189114) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 2072795) (lf 1022431477776384068) (lf 2072795) (lf 2072795)) (node (lf 3227913) (lf 1153025970560024632) (lf 3227913) (lf 3227913))) (node (node (lf 10805764239) (lf 918833285130780700) (lf 10805764239) (lf 10805764239)) (node (lf 1613893) (lf 9372081009808703979598) (lf 1613893) (lf 1613893)) (node (lf 7047274597) (lf 1153025967607234572) (lf 7047274597) (lf 7047274597)) (lf 3473717))) (node (node (node (lf 139271) (lf 3408241) (lf 139271) (lf 139271)) (node (lf 11611234443) (lf 918828887621337132) (lf 11611234443) (lf 11611234443)) (node (lf 12249124497688531386380) (lf 1022408384407977998) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 13577312605488510795824) (lf 7969714098252183502870) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1187857) (lf 1026915281966759980) (lf 1187857) (lf 1187857)) (node (lf 3557187619) (lf 963869283820683316) (lf 3557187619) (lf 3557187619)) (node (lf 48933972254741) (lf 1022424878559035428) (lf 48933972254741) (lf 48933972254741)) (node (lf 1040507) (lf 846773497975144484) (lf 1040507) (lf 1040507))) (node (node (lf 14429642899) (lf 1035945568885194757) (lf 14429642899) (lf 14429642899)) (node (lf 11585104751532957909034) (lf 981896874993287244) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1712289) (lf 124809066037336) (lf 1712289) (lf 1712289)) (node (lf 3178773) (lf 140751985410136) (lf 3178773) (lf 3178773))) (node (node (lf 1319065) (lf 1035930175722176540) (lf 1319065) (lf 1319065)) (node (lf 1630279) (lf 126451354222676) (lf 1630279) (lf 1630279)) (node (lf 1049465172316979368) (lf 1153009475066789902) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3195205))) (node (node (node (lf 1646725) (lf 3473785) (lf 1646725) (lf 1646725)) (node (lf 103915460059301) (lf 94565516869676) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784583) (lf 1022425976996937748) (lf 52232238784583) (lf 52232238784583)) (node (lf 2007251) (lf 846764701210902554) (lf 2007251) (lf 2007251))) (node (node (lf 11879456909) (lf 1144013270325116980) (lf 11879456909) (lf 11879456909)) (node (lf 31339638464533) (lf 8412634134196832010298) (lf 31339638464533) (lf 31339638464533)) (node (lf 103367511432038939215052822) (lf 1022418282294476848) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141304224653501) (lf 7010591507102250238000) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14563877015) (lf 1035953267547095140) (lf 14563877015) (lf 14563877015)) (node (lf 103916332548268) (lf 1026932872743518284) (lf 103916332548268) (lf 103916332548268)) (node (lf 57731139018789) (lf 846758103201513484) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391773) (lf 8560226106682844512324) (lf 3391773) (lf 3391773))) (node (node (lf 99517413499043) (lf 1035941170838618140) (lf 99517413499043) (lf 99517413499043)) (node (lf 8486430125394151096454) (lf 1135024762163953750) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941731) (lf 1153035863346249742) (lf 1941731) (lf 1941731)) (lf 3178833)))) (node (node (node (node (lf 1597573) (lf 3440987) (lf 1597573) (lf 1597573)) (node (lf 3288670247) (lf 1135026961187029020) (lf 3288670247) (lf 3288670247)) (node (lf 14564270277) (lf 9372081023002843512934) (lf 14564270277) (lf 14564270277)) (node (lf 8389500973) (lf 7231916391796985692180) (lf 8389500973) (lf 8389500973))) (node (node (lf 11476885643) (lf 94560953008135) (lf 11476885643) (lf 11476885643)) (node (lf 4228259883) (lf 1144008871808729132) (lf 4228259883) (lf 4228259883)) (node (lf 62127843434573) (lf 1022407285701640218) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852564565) (lf 7674638256163890004000) (lf 7852564565) (lf 7852564565))) (node (node (lf 12013756563) (lf 1135019265209892940) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 8412679170193105797178) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311374549144) (lf 124807724630084) (lf 119311374549144) (lf 119311374549144)) (node (lf 3187075) (lf 8560181059691454447664) (lf 3187075) (lf 3187075))) (node (node (lf 981886983751221386) (lf 1144052852877934716) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 175926021586976) (lf 9371909873022863589454) (lf 175926021586976) (lf 175926021586976)) (node (lf 131407277777095) (lf 846777894411108364) (lf 131407277777095) (lf 131407277777095)) (lf 3457325))) (node (node (node (lf 1155205) (lf 3359079) (lf 1155205) (lf 1155205)) (node (lf 12416589993) (lf 9371756731943835041836) (lf 12416589993) (lf 12416589993)) (node (lf 13893198019) (lf 1022425976460066828) (lf 13893198019) (lf 13893198019)) (node (lf 8523735119) (lf 7305766418486741418004) (lf 8523735119) (lf 8523735119))) (node (node (lf 774698310208405636) (lf 126450682527749) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 401425) (lf 7896134304032744914996) (lf 401425) (lf 401425)) (node (lf 5839167571) (lf 1022424878290599968) (lf 5839167571) (lf 5839167571)) (node (lf 16577781975) (lf 7305766425083811184672) (lf 16577781975) (lf 16577781975))) (node (node (lf 98966248267908) (lf 1144027563506122759) (lf 98966248267908) (lf 98966248267908)) (node (lf 1107989974287171734) (lf 9371981919621785370682) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 52232909938767) (lf 140752723673156) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 140749837156408) (lf 3178765) (lf 3178765))) (node (node (lf 12819062935) (lf 981883680853491740) (lf 12819062935) (lf 12819062935)) (node (lf 55531042086981) (lf 117655261069396) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243913) (lf 1153040261258608652) (lf 62129454243913) (lf 62129454243913)) (lf 3440955))) (node (node (node (lf 598033) (lf 3506545) (lf 598033) (lf 598033)) (node (lf 26941055131685) (lf 918828889500385324) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980237) (lf 1022425976594284558) (lf 13758980237) (lf 13758980237)) (node (lf 958563) (lf 846773497035620374) (lf 958563) (lf 958563))) (node (node (lf 5435957263) (lf 94566926385196) (lf 5435957263) (lf 5435957263)) (node (lf 1482931) (lf 981883682330198068) (lf 1482931) (lf 1482931)) (node (lf 102762974708232082422267924) (lf 1022435873675477028) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2089211) (lf 1153025969217847332) (lf 2089211) (lf 2089211))) (node (node (lf 2214797335) (lf 117656804786262) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 1135019264605585484) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17248755873) (lf 127558583386206) (lf 17248755873) (lf 17248755873)) (node (lf 3293461) (lf 1153029269497610302) (lf 3293461) (lf 3293461))) (node (node (lf 3422871587) (lf 927853678659469340) (lf 3422871587) (lf 3422871587)) (node (lf 98530627489893313900199942) (lf 139646433362004) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893027) (lf 7674638246268285353998) (lf 893027) (lf 893027)) (lf 3342661))) (node (node (node (lf 1384601) (lf 3219847) (lf 1384601) (lf 1384601)) (node (lf 97318390243469) (lf 8412679162496524402732) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104501263) (lf 1044959918052671508) (lf 52232104501263) (lf 52232104501263)) (node (lf 2023635) (lf 1153018271965249562) (lf 2023635) (lf 2023635))) (node (node (lf 14027202705) (lf 918836583665713159) (lf 14027202705) (lf 14027202705)) (node (lf 11363716797751741415444) (lf 9371864826031473524794) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 119311441649815) (lf 138001327194160) (lf 119311441649815) (lf 119311441649815)) (node (lf 9445872513900345131196) (lf 1153022671488221232) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12416458905) (lf 1144039658134208517) (lf 12416458905) (lf 12416458905)) (node (lf 138551150149804) (lf 9298194953222417596492) (lf 138551150149804) (lf 138551150149804)) (node (lf 130307766132901) (lf 1153002877862707212) (lf 130307766132901) (lf 130307766132901)) (node (lf 3178785) (lf 1153049061109858372) (lf 3178785) (lf 3178785))) (node (node (lf 125905692598437) (lf 117653516222492) (lf 125905692598437) (lf 125905692598437)) (node (lf 1646665) (lf 1026940569324912730) (lf 1646665) (lf 1646665)) (node (lf 1958115) (lf 6789077440436839301140) (lf 1958115) (lf 1958115)) (lf 3342673))))) (node (node (node (node (node (lf 155655) (lf 3539285) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 138546787287068) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5436416069) (lf 9371981937213971415130) (lf 5436416069) (lf 5436416069)) (node (lf 1663147) (lf 1153006176934510612) (lf 1663147) (lf 1663147))) (node (node (lf 1812045835) (lf 3473789) (lf 1812045835) (lf 1812045835)) (node (lf 103915460010125) (lf 8486484153190006341676) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858267791) (lf 1022408384944848918) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859763) (lf 1044938477978583066) (lf 1859763) (lf 1859763))) (node (node (lf 3422724115) (lf 1135009369605242938) (lf 3422724115) (lf 3422724115)) (node (lf 101716973625493) (lf 927843785336537146) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076770979996205891734) (lf 140749300326448) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 14093884496544365527102) (lf 972880885416919088) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 50029725442067) (lf 1135033558256893957) (lf 50029725442067) (lf 50029725442067)) (node (lf 8523341883) (lf 981897974504915022) (lf 8523341883) (lf 8523341883)) (node (lf 9003074085041039229124) (lf 1153006176397639692) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178789) (lf 8560262142076933308496) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1204363) (lf 3244383) (lf 1204363) (lf 1204363)) (node (lf 7046766629) (lf 1144039658134208540) (lf 7046766629) (lf 7046766629)) (node (lf 8560262142083443769540) (lf 1022401787203895308) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16980484301) (lf 7010591491709087449108) (lf 16980484301) (lf 16980484301))) (node (node (lf 42334217674763) (lf 113258757996572) (lf 42334217674763) (lf 42334217674763)) (node (lf 4228177935) (lf 8043618184630142189620) (lf 4228177935) (lf 4228177935)) (node (lf 12396576851988690042896) (lf 1022425977399590938) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443547829) (lf 846777895753285664) (lf 16443547829) (lf 16443547829))) (node (node (lf 46732801122323) (lf 113255335444485) (lf 46732801122323) (lf 46732801122323)) (node (lf 12416508055) (lf 8412697184591615311930) (lf 12416508055) (lf 12416508055)) (node (lf 12765696389844702937114) (lf 17181728956) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3416479) (lf 1153040263674527792) (lf 3416479) (lf 3416479))) (node (node (lf 1279039888305635348) (lf 963864884028997660) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 97322144410151951708749891) (lf 1026933972255146062) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 131407143297191) (lf 972880883000999948) (lf 131407143297191) (lf 131407143297191)) (lf 3440943))) (node (node (node (lf 188423) (lf 3539303) (lf 188423) (lf 188423)) (node (lf 3020251171) (lf 8043618180232095678508) (lf 3020251171) (lf 3020251171)) (node (lf 8043708269824413548682) (lf 140752723214348) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 17114718415) (lf 891794096388620308) (lf 17114718415) (lf 17114718415))) (node (node (lf 1171471) (lf 138547525812252) (lf 1171471) (lf 1171471)) (node (lf 11879678120) (lf 963869282075836468) (lf 11879678120) (lf 11879678120)) (node (lf 14430134467) (lf 1044959918857977888) (lf 14430134467) (lf 14430134467)) (node (lf 7986683961) (lf 1153030366995988512) (lf 7986683961) (lf 7986683961))) (node (node (lf 1252047976952643590) (lf 126450682986501) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 466985) (lf 7896134317226884448332) (lf 466985) (lf 466985)) (node (lf 1576329145188302934) (lf 1044959921408114758) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3326221) (lf 140750643232836) (lf 3326221) (lf 3326221))) (node (node (lf 104464343318670) (lf 1144013269854748700) (lf 104464343318670) (lf 104464343318670)) (node (lf 125907840311491) (lf 119854284357716) (lf 125907840311491) (lf 125907840311491)) (node (lf 7047258153) (lf 666610816484802574) (lf 7047258153) (lf 7047258153)) (lf 3375425))) (node (node (node (lf 1187975) (lf 3473779) (lf 1187975) (lf 1187975)) (node (lf 11068532859376786292772) (lf 927836088755142700) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 13758931085) (lf 1044959917650018318) (lf 13758931085) (lf 13758931085)) (node (lf 974899) (lf 103364160110614) (lf 974899) (lf 974899))) (node (node (lf 5436088337) (lf 927840488210939956) (lf 5436088337) (lf 5436088337)) (node (lf 1466531) (lf 9371981916323250487348) (lf 1466531) (lf 1466531)) (node (lf 52232775720983) (lf 1022413883576811558) (lf 52232775720983) (lf 52232775720983)) (node (lf 1711436586065756268) (lf 8560081975002093977638) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 5972893717) (lf 1035947767908483077) (lf 5972893717) (lf 5972893717)) (node (lf 9224227824150619963546) (lf 9298122895628379537484) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 811075) (lf 5903597691702104670220) (lf 811075) (lf 811075)) (node (lf 3277079) (lf 140750239809598) (lf 3277079) (lf 3277079))) (node (node (lf 55528357404707) (lf 112157702848540) (lf 55528357404707) (lf 55528357404707)) (node (lf 127007486189767) (lf 9298140915524447191126) (lf 127007486189767) (lf 127007486189767)) (node (lf 909355) (lf 7231979438893234110478) (lf 909355) (lf 909355)) (lf 3375437)))) (node (node (node (node (lf 548875) (lf 3178841) (lf 548875) (lf 548875)) (node (lf 10847144904496058220550) (lf 1035945568885194780) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7047094345) (lf 9298194966416557129828) (lf 7047094345) (lf 7047094345)) (node (lf 8389533805) (lf 7969714097152671875092) (lf 8389533805) (lf 8389533805))) (node (node (lf 5033385995) (lf 3383707) (lf 5033385995) (lf 5033385995)) (node (lf 6936768500368374268044) (lf 8486529189186280128556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1071971074416656582) (lf 1022431474689376278) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1024117) (lf 1153040262198132762) (lf 1024117) (lf 1024117))) (node (node (lf 10134659219) (lf 1026932874152804428) (lf 10134659219) (lf 10134659219)) (node (lf 134702859460773) (lf 981886979388637242) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973401685) (lf 1022424879901212728) (lf 5973401685) (lf 5973401685)) (node (lf 9445881521099734106302) (lf 7969849220534656024624) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 10404368996933625331722) (lf 139646433361925) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 2089151) (lf 1135020364117213262) (lf 2089151) (lf 2089151)) (node (lf 9003074083391570215076) (lf 7674566187574735667212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3309861) (lf 140753058463838) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597587) (lf 3514795) (lf 1597587) (lf 1597587)) (node (lf 11342766245) (lf 138546787516444) (lf 11342766245) (lf 11342766245)) (node (lf 6107537483) (lf 792710506875322380) (lf 6107537483) (lf 6107537483)) (node (lf 7584211047) (lf 855787293226024980) (lf 7584211047) (lf 7584211047))) (node (node (lf 80999653353768227677749252) (lf 117656670355484) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11142328850567661961230) (lf 9371783757939645825076) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 14027448525) (lf 1044959918455324698) (lf 14027448525) (lf 14027448525)) (node (lf 974935) (lf 855787294031331360) (lf 974935) (lf 974935))) (node (node (lf 83417800140907063963435012) (lf 1035941170838618117) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819259543) (lf 9371927876426256826426) (lf 12819259543) (lf 12819259543)) (node (lf 14698504347) (lf 124807321206846) (lf 14698504347) (lf 14698504347)) (node (lf 3383707) (lf 855787295641944120) (lf 3383707) (lf 3383707))) (node (node (lf 10805797015) (lf 1135001672419213340) (lf 10805797015) (lf 10805797015)) (node (lf 13624729795) (lf 9298194954321929224270) (lf 13624729795) (lf 13624729795)) (node (lf 9076870067985174806694) (lf 7674701295563557027852) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3309875))) (node (node (node (lf 1237127) (lf 3539307) (lf 1237127) (lf 1237127)) (node (lf 352267) (lf 9297996777246626889772) (lf 352267) (lf 352267)) (node (lf 44535388872717) (lf 1022401787338113038) (lf 44535388872717) (lf 44535388872717)) (node (lf 13577312605488510992464) (lf 140747421237268) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 13892722831) (lf 837764097616855084) (lf 13892722831) (lf 13892722831)) (node (lf 97318323159184) (lf 1135006070466052148) (lf 97318323159184) (lf 97318323159184)) (node (lf 981902380672499858) (lf 1022413883442593828) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1693418338862694456) (lf 1153049058693939232) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 14429659287) (lf 138547525812308) (lf 14429659287) (lf 14429659287)) (node (lf 101716906541208) (lf 9298086866831360507980) (lf 101716906541208) (lf 101716906541208)) (node (lf 2105561) (lf 1044959922079203408) (lf 2105561) (lf 2105561)) (node (lf 3260687) (lf 972891881338503248) (lf 3260687) (lf 3260687))) (node (node (lf 2214830105) (lf 963872580610506780) (lf 2214830105) (lf 2214830105)) (node (lf 1026930679425286276) (lf 125351842578516) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108541542600) (lf 6493974567954688507918) (lf 128108541542600) (lf 128108541542600)) (lf 3547567))) (node (node (node (lf 1187973) (lf 3408249) (lf 1187973) (lf 1187973)) (node (lf 11068532859376786243596) (lf 981879282807242796) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 44535523139655) (lf 1022418280415428628) (lf 44535523139655) (lf 44535523139655)) (node (lf 111830139851395718072385586) (lf 1153035863883120662) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 11879456911) (lf 98964972896308) (lf 11879456911) (lf 11879456911)) (node (lf 1482805) (lf 918836584202731578) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151174) (lf 1022425978204897318) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 208915598835820) (lf 1153025969352065062) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10268893333) (lf 1144034161046044762) (lf 10268893333) (lf 10268893333)) (node (lf 139100906021045) (lf 9298140910026889052236) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859747) (lf 639588119208902668) (lf 1859747) (lf 1859747)) (node (lf 3195163) (lf 8560181070686570725444) (lf 3195163) (lf 3195163))) (node (node (lf 88255274378863047984037892) (lf 963883575726948380) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 127008023044291) (lf 1035945569556414550) (lf 127008023044291) (lf 127008023044291)) (node (lf 614443) (lf 7674728318260832927758) (lf 614443) (lf 614443)) (lf 3539277)))) (node (node (node (node (lf 1138821) (lf 3342681) (lf 1138821) (lf 1138821)) (node (lf 1035920284480454790) (lf 1026940568519524380) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14564270279) (lf 9372081021903331885156) (lf 14564270279) (lf 14564270279)) (node (lf 7315693645) (lf 7010510426915794632724) (lf 7315693645) (lf 7315693645))) (node (node (lf 13624254603) (lf 3506559) (lf 13624254603) (lf 13624254603)) (node (lf 8707709974640019669132) (lf 1035922479812231212) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1071971074416623758) (lf 140752723296278) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8389566565) (lf 1153012774809681952) (lf 8389566565) (lf 8389566565))) (node (node (lf 10403111059) (lf 112157702848517) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424759972) (lf 1135009369000935482) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691760790363645214744) (lf 1044959920468590648) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 17249067261) (lf 8560172052492199690288) (lf 17249067261) (lf 17249067261))) (node (node (lf 14698111115) (lf 1144052852273938437) (lf 14698111115) (lf 14698111115)) (node (lf 3825606689) (lf 8486466157483194499150) (lf 3825606689) (lf 3825606689)) (node (lf 108203214782563847118798918) (lf 7674638245168773726220) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3375405))) (node (node (node (lf 172037) (lf 3457381) (lf 172037) (lf 172037)) (node (lf 11879653541) (lf 8043591158634331406380) (lf 11879653541) (lf 11879653541)) (node (lf 13758980291) (lf 124807187365900) (lf 13758980291) (lf 13758980291)) (node (lf 8523735143) (lf 103364025892884) (lf 8523735143) (lf 8523735143))) (node (node (lf 95117487743115) (lf 119852807454727) (lf 95117487743115) (lf 95117487743115)) (node (lf 3288703017) (lf 8043699249423435006004) (lf 3288703017) (lf 3288703017)) (node (lf 14027432081) (lf 1022413883174158368) (lf 14027432081) (lf 14027432081)) (node (lf 17114783975) (lf 103364831199264) (lf 17114783975) (lf 17114783975))) (node (node (lf 83572884127876) (lf 1135020364721520718) (lf 83572884127876) (lf 83572884127876)) (node (lf 1107989974287270054) (lf 9371972912422530613306) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 16980336845) (lf 1022435875822960708) (lf 16980336845) (lf 16980336845)) (node (lf 3260681) (lf 1153029269094957112) (lf 3260681) (lf 3260681))) (node (node (lf 12819112087) (lf 927840484519739420) (lf 12819112087) (lf 12819112087)) (node (lf 55531042021443) (lf 981902372551442516) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273498697) (lf 1153029266142167052) (lf 57731273498697) (lf 57731273498697)) (lf 3522869))) (node (node (node (lf 335877) (lf 3441009) (lf 335877) (lf 335877)) (node (lf 12550758563) (lf 7896125292435443646508) (lf 12550758563) (lf 12550758563)) (node (lf 12249124496039062568972) (lf 1022413881966198798) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 13577312605488242360368) (lf 1153009475603660822) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1140973581) (lf 1026915282100977708) (lf 1140973581) (lf 1140973581)) (node (lf 3959840803) (lf 9298122882434240004148) (lf 3959840803) (lf 3959840803)) (node (lf 64327403610133) (lf 1022425978070679588) (lf 64327403610133) (lf 64327403610133)) (node (lf 1007707) (lf 1153018272636338212) (lf 1007707) (lf 1007707))) (node (node (lf 1761431) (lf 1035945571099918422) (lf 1761431) (lf 1761431)) (node (lf 11585104751532957909018) (lf 1026932871938080844) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 2105505) (lf 1044959922616074328) (lf 2105505) (lf 2105505)) (node (lf 3195157) (lf 17181409374) (lf 3195157) (lf 3195157))) (node (node (lf 1319057) (lf 102262098051100) (lf 1319057) (lf 1319057)) (node (lf 56630687899719) (lf 1135033558256894036) (lf 56630687899719) (lf 56630687899719)) (node (lf 128108541313192) (lf 7674584203072756809742) (lf 128108541313192) (lf 128108541313192)) (lf 3227973))) (node (node (node (lf 1253521) (lf 3506553) (lf 1253521) (lf 1253521)) (node (lf 95119232770189) (lf 1135001672419541036) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 1022431474555158548) (lf 44535523106831) (lf 44535523106831)) (node (lf 2007219) (lf 7010483408616565243930) (lf 2007219) (lf 2007219))) (node (node (lf 14026940557) (lf 1144013269854748679) (lf 14026940557) (lf 14026940557)) (node (lf 11363716797751741530148) (lf 8486421110491804434490) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 103367511432038389123694614) (lf 103365904982064) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 17249050813) (lf 7674674293757002055728) (lf 17249050813) (lf 17249050813))) (node (node (lf 10805780629) (lf 1035953267681312868) (lf 10805780629) (lf 10805780629)) (node (lf 1135011022429913260) (lf 9298185946023162839116) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 107598678076773038304280644) (lf 7010429357724455305228) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440925) (lf 1153035866970128452) (lf 3440925) (lf 3440925))) (node (node (lf 125905692565667) (lf 113257214492700) (lf 125905692565667) (lf 125905692565667)) (node (lf 8486466154191170060422) (lf 1144031961552912470) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056429) (lf 972855591146553358) (lf 2056429) (lf 2056429)) (lf 3211601)))) (node (node (node (node (lf 1138823) (lf 3473755) (lf 1138823) (lf 1138823)) (node (lf 3825541159) (lf 1144034160575987740) (lf 3825541159) (lf 3825541159)) (node (lf 15638012101) (lf 1144052852273938544) (lf 15638012101) (lf 15638012101)) (node (lf 7315497005) (lf 7674638249566820237332) (lf 7315497005) (lf 7315497005))) (node (node (lf 13624369291) (lf 98965106622492) (lf 13624369291) (lf 13624369291)) (node (lf 4228259879) (lf 9372080991117006307372) (lf 4228259879) (lf 4228259879)) (node (lf 44535523155985) (lf 1022413882771505178) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852564533) (lf 7969786161343779700768) (lf 7852564533) (lf 7852564533))) (node (node (lf 14161240211) (lf 1135019265344110668) (lf 14161240211) (lf 14161240211)) (node (lf 12819308723) (lf 8486466146488078221370) (lf 12819308723) (lf 12819308723)) (node (lf 1794139) (lf 124808529936464) (lf 1794139) (lf 1794139)) (node (lf 3195139) (lf 1153030368069730352) (lf 3195139) (lf 3195139))) (node (node (lf 18143888236565) (lf 810742494416699420) (lf 18143888236565) (lf 18143888236565)) (node (lf 175925618933792) (lf 8486484171881704013902) (lf 175925618933792) (lf 175925618933792)) (node (lf 131407277777063) (lf 7010591487311040937996) (lf 131407277777063) (lf 131407277777063)) (lf 3506477))) (node (node (node (lf 1220741) (lf 3408231) (lf 1220741) (lf 1220741)) (node (lf 15637815465) (lf 7527109346167288709164) (lf 15637815465) (lf 15637815465)) (node (lf 14698537163) (lf 1022431474018287628) (lf 14698537163) (lf 14698537163)) (node (lf 1040495) (lf 7674701299961603538964) (lf 1040495) (lf 1040495))) (node (node (lf 918813498284261508) (lf 126452897726492) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 925745) (lf 8043708256622689763380) (lf 925745) (lf 925745)) (node (lf 6107603027) (lf 1022425977802244128) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 7674701306558673305632) (lf 2023655) (lf 2023655))) (node (node (lf 1237015) (lf 119852807913477) (lf 1237015) (lf 1237015)) (node (lf 1107989973884518550) (lf 1135009369001164858) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 69825364451415) (lf 140754334285892) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 1153049060304551992) (lf 3195149) (lf 3195149))) (node (node (lf 12819062927) (lf 1026919677798285340) (lf 12819062927) (lf 12819062927)) (node (lf 97926090784102505085681668) (lf 1135024762163740756) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274537) (lf 140746884366348) (lf 7047274537) (lf 7047274537)) (lf 3473723))) (node (node (node (lf 335897) (lf 3539313) (lf 335897) (lf 335897)) (node (lf 24741897609229) (lf 9371864818334892130348) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027432133) (lf 936826794463068174) (lf 14027432133) (lf 14027432133)) (node (lf 958547) (lf 1153018271696814102) (lf 958547) (lf 958547))) (node (node (lf 2214731789) (lf 1135001673023848492) (lf 2214731789) (lf 2214731789)) (node (lf 12550840499) (lf 9298140896832749518900) (lf 12550840499) (lf 12550840499)) (node (lf 12544308434414017740820) (lf 124805576376356) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2056411) (lf 1153035864822644772) (lf 2056411) (lf 2056411))) (node (node (lf 3825410071) (lf 1144031961552699397) (lf 3825410071) (lf 3825410071)) (node (lf 105016045559963) (lf 1144026463994544204) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248690337) (lf 17181728862) (lf 17248690337) (lf 17248690337)) (node (lf 3326229) (lf 891817186132803646) (lf 3326229) (lf 3326229))) (node (node (lf 11208532131) (lf 112155823800348) (lf 11208532131) (lf 11208532131)) (node (lf 98531217785703672605851654) (lf 1144052852273938516) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893003) (lf 8560081961807954444302) (lf 893003) (lf 893003)) (lf 3162439))) (node (node (node (lf 1646745) (lf 3375485) (lf 1646745) (lf 1646745)) (node (lf 130304007577765) (lf 963864885774172204) (lf 130304007577765) (lf 130304007577765)) (node (lf 100949364644899552838074382) (lf 140752723279892) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2023603) (lf 846777895350632474) (lf 2023603) (lf 2023603))) (node (node (lf 7674638256168252850316) (lf 1026922978548154426) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 101716973740197) (lf 927843783457488954) (lf 101716973740197) (lf 101716973740197)) (node (lf 135804250415255) (lf 1022424879364341808) (lf 135804250415255) (lf 135804250415255)) (node (lf 2089087) (lf 855787295105073200) (lf 2089087) (lf 2089087))) (node (node (lf 14563942553) (lf 1144039658604183652) (lf 14563942553) (lf 14563942553)) (node (lf 1564735) (lf 1135019264605814860) (lf 1564735) (lf 1564735)) (node (lf 134705812644037) (lf 846759202713157644) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211553) (lf 1153035867104346182) (lf 3211553) (lf 3211553))) (node (node (lf 125906229469349) (lf 119852807913500) (lf 125906229469349) (lf 125906229469349)) (node (lf 4899528773) (lf 9298185953719744233562) (lf 4899528773) (lf 4899528773)) (node (lf 1958091) (lf 7969669061156398088212) (lf 1958091) (lf 1958091)) (lf 3375445))))) (node (node (node (node (node (lf 286727) (lf 3359063) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 139646433132572) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5973286981) (lf 1135026961187209306) (lf 5973286981) (lf 5973286981)) (node (lf 9224444023323630321834) (lf 6789122476433113088020) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2885787659) (lf 3506557) (lf 2885787659) (lf 2885787659)) (node (lf 130304812884133) (lf 981879284283686956) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967695) (lf 124807187447830) (lf 131405666967695) (lf 131405666967695)) (node (lf 1728691) (lf 140750106083354) (lf 1728691) (lf 1728691))) (node (node (lf 1812127763) (lf 1144016568860000314) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025317) (lf 9298086856935755857978) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108004270018969750) (lf 140752723509296) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 115457101795695841518534718) (lf 103365904941104) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 32437539397643) (lf 1135033558256893959) (lf 32437539397643) (lf 32437539397643)) (node (lf 1564859) (lf 1026933971449708622) (lf 1564859) (lf 1564859)) (node (lf 9003074085041039229092) (lf 6493974566855176880140) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3195173) (lf 1153040265822011472) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1335435) (lf 3277151) (lf 1335435) (lf 1335435)) (node (lf 3825606697) (lf 126451354222620) (lf 3825606697) (lf 3825606697)) (node (lf 1663051) (lf 1022405085738827788) (lf 1663051) (lf 1663051)) (node (lf 16980484269) (lf 7969822183543728963604) (lf 16980484269) (lf 16980484269))) (node (node (lf 24740957921293) (lf 5637373957) (lf 24740957921293) (lf 24740957921293)) (node (lf 11142112670088564097038) (lf 8486340042399976734772) (lf 11142112670088564097038) (lf 11142112670088564097038)) (node (lf 12396716465226540220432) (lf 1022431474957811738) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 2023543) (lf 7010591498306157215776) (lf 2023543) (lf 2023543))) (node (node (lf 29139004497941) (lf 113258623828046) (lf 29139004497941) (lf 29139004497941)) (node (lf 16577405095) (lf 8486484160886587736122) (lf 16577405095) (lf 16577405095)) (node (lf 12765696388194831515674) (lf 17181925564) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3449251) (lf 1044931877553291312) (lf 3449251) (lf 3449251))) (node (node (lf 1279039888305635340) (lf 981879282806915100) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 13356277955) (lf 9298185947122674466894) (lf 13356277955) (lf 13356277955)) (node (lf 9076870068535266394310) (lf 103363489021964) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3457327))) (node (node (node (lf 319495) (lf 3359083) (lf 319495) (lf 319495)) (node (lf 3959791659) (lf 8412553061706957799468) (lf 3959791659) (lf 3959791659)) (node (lf 1679437) (lf 140754333827084) (lf 1679437) (lf 1679437)) (node (lf 139654017630414) (lf 1153030366190682132) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 5301739535) (lf 139646903238684) (lf 5301739535) (lf 5301739535)) (node (lf 97318323159184) (lf 981883680853753908) (lf 97318323159184) (lf 97318323159184)) (node (lf 14430134419) (lf 140752723378208) (lf 14430134419) (lf 14430134419)) (node (lf 7047159865) (lf 1153035864554209312) (lf 7047159865) (lf 7047159865))) (node (node (lf 10268893331) (lf 126450682986503) (lf 10268893331) (lf 10268893331)) (node (lf 466969) (lf 8043708269816829296716) (lf 466969) (lf 466969)) (node (lf 1576329145188302926) (lf 140752723689542) (lf 1576329145188302926) (lf 1576329145188302926)) (node (lf 3162383) (lf 972886383780364358) (lf 3162383) (lf 3162383))) (node (node (lf 104464343285902) (lf 918836583665713180) (lf 104464343285902) (lf 104464343285902)) (node (lf 125907840344261) (lf 1135026961187029076) (lf 125907840344261) (lf 125907840344261)) (node (lf 7584161865) (lf 6124994650483552600078) (lf 7584161865) (lf 7584161865)) (lf 3408193))) (node (node (node (lf 1253511) (lf 3539315) (lf 1253511) (lf 1253511)) (node (lf 90673421184014633310388236) (lf 9298086849239174463532) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 15906480269) (lf 1022405086275698708) (lf 15906480269) (lf 15906480269)) (node (lf 811091) (lf 140750106050582) (lf 811091) (lf 811091))) (node (node (lf 5436219409) (lf 98964972666932) (lf 5436219409) (lf 5436219409)) (node (lf 1466515) (lf 1135006070466281524) (lf 1466515) (lf 1466515)) (node (lf 48934106488855) (lf 1022418281623388198) (lf 48934106488855) (lf 48934106488855)) (node (lf 208915598884980) (lf 1153018272770555942) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 3825475609) (lf 1035947767908483079) (lf 3825475609) (lf 3825475609)) (node (lf 9224218816401005428890) (lf 9371909871923351961676) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876195) (lf 7010402336126691033100) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 1153049060707205182) (lf 3293463) (lf 3293463))) (node (node (lf 55528894308389) (lf 1135019264605519900) (lf 55528894308389) (lf 55528894308389)) (node (lf 127008023060679) (lf 9371927891819419615318) (lf 127008023060679) (lf 127008023060679)) (node (lf 811083) (lf 7674701296663068655630) (lf 811083) (lf 811083)) (lf 3440973)))) (node (node (node (node (lf 286739) (lf 3211609) (lf 286739) (lf 286739)) (node (lf 11342766243) (lf 117655261069340) (lf 11342766243) (lf 11342766243)) (node (lf 7047159881) (lf 9371981942711529554020) (lf 7047159881) (lf 7047159881)) (node (lf 7584194637) (lf 1153009475469443092) (lf 7584194637) (lf 7584194637))) (node (node (lf 9597722763) (lf 3408255) (lf 9597722763) (lf 9597722763)) (node (lf 8707709976289488486564) (lf 1026915280557473836) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 936862535504150670) (lf 1022435872735952918) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 958565) (lf 1153049058291286042) (lf 958565) (lf 958565))) (node (node (lf 10403094675) (lf 1035940071326973957) (lf 10403094675) (lf 10403094675)) (node (lf 134702859460757) (lf 1026922976333430842) (lf 134702859460757) (lf 134702859460757)) (node (lf 5973401673) (lf 1022425979412856888) (lf 5973401673) (lf 5973401673)) (node (lf 1153061709118619838) (lf 855780692532379696) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 12550627475) (lf 139646903238768) (lf 12550627475) (lf 12550627475)) (node (lf 4228325425) (lf 1144027563506171982) (lf 4228325425) (lf 4228325425)) (node (lf 1892455) (lf 1153009474932572172) (lf 1892455) (lf 1892455)) (lf 3162407))) (node (node (node (lf 1597603) (lf 3375461) (lf 1597603) (lf 1597603)) (node (lf 11879653543) (lf 139646433361948) (lf 11879653543) (lf 11879653543)) (node (lf 6107553867) (lf 1022413881831981068) (lf 6107553867) (lf 6107553867)) (node (lf 8523751535) (lf 882808890990297108) (lf 8523751535) (lf 8523751535))) (node (node (lf 81000833945388945089052676) (lf 117656804573212) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11142328850567661928462) (lf 7600977391653600460852) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 14027448521) (lf 140752723329050) (lf 14027448521) (lf 14027448521)) (node (lf 8523800679) (lf 882808891795603488) (lf 8523800679) (lf 8523800679))) (node (node (lf 83418980732527781374738436) (lf 113258624057422) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819161239) (lf 8486529196882861523002) (lf 12819161239) (lf 12819161239)) (node (lf 1126020317460381850) (lf 140752723623998) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178761) (lf 140750106329144) (lf 3178761) (lf 3178761))) (node (node (lf 10805797007) (lf 1144008871808172060) (lf 10805797007) (lf 10805797007)) (node (lf 14161600707) (lf 1135020364117442638) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 855760901323079692) (lf 1908841) (lf 1908841)) (lf 3375413))) (node (node (node (lf 1368199) (lf 3285391) (lf 1368199) (lf 1368199)) (node (lf 11611234467) (lf 9371783753541599313964) (lf 11611234467) (lf 11611234467)) (node (lf 12249124497688531386436) (lf 1022405085873045518) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 13577312605488510992432) (lf 1153049057888632852) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13892706443) (lf 94566926155820) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 1144013269855010868) (lf 1466419) (lf 1466419)) (node (lf 48933972369477) (lf 1022418281489170468) (lf 48933972369477) (lf 48933972369477)) (node (lf 1693417238545760312) (lf 8560036937906308562980) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1237139) (lf 139646903238740) (lf 1237139) (lf 1237139)) (node (lf 1531963) (lf 9371873843126332932172) (lf 1531963) (lf 1531963)) (node (lf 1777825) (lf 140751447810128) (lf 1777825) (lf 1777825)) (node (lf 3326223) (lf 140751448539216) (lf 3326223) (lf 3326223))) (node (node (lf 2214830097) (lf 981886979388424220) (lf 2214830097) (lf 2214830097)) (node (lf 1026932878448541828) (lf 1135032458745249876) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108541542568) (lf 7010483402019495477262) (lf 128108541542568) (lf 128108541542568)) (lf 3490115))) (node (node (node (lf 1253509) (lf 3424633) (lf 1253509) (lf 1253509)) (node (lf 97318390292645) (lf 1026915279752036396) (lf 97318390292645) (lf 97318390292645)) (node (lf 52232238784587) (lf 124807187431444) (lf 52232238784587) (lf 52232238784587)) (node (lf 2023669) (lf 140747555454998) (lf 2023669) (lf 2023669))) (node (node (lf 14026940559) (lf 1135006071070359604) (lf 14026940559) (lf 14026940559)) (node (lf 31339638579221) (lf 7896125300132025040954) (lf 31339638579221) (lf 31339638579221)) (node (lf 103367511432038939215151126) (lf 1044959919260631078) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 17249050869) (lf 891803991993270310) (lf 17249050869) (lf 17249050869))) (node (node (lf 10805780631) (lf 1144034160575987719) (lf 10805780631) (lf 10805780631)) (node (lf 139100906021037) (lf 9371927886321861476428) (lf 139100906021037) (lf 139100906021037)) (node (lf 1876069) (lf 1152999579327774732) (lf 1876069) (lf 1876069)) (node (lf 3277083) (lf 7969930296323065118788) (lf 3277083) (lf 3277083))) (node (node (lf 88255274414891845003001860) (lf 981897974504865820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 127008023109831) (lf 9298194958719975735382) (lf 127008023109831) (lf 127008023109831)) (node (lf 109412288176133264657432618) (lf 882783598598979598) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3457359)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 1384489) (lf 1035947767908483100) (lf 1384489) (lf 1384489)) (node (lf 15638012103) (lf 1135033558256975974) (lf 15638012103) (lf 15638012103)) (node (lf 7315693613) (lf 846773496901402644) (lf 7315693613) (lf 7315693613))) (node (node (lf 10403045515) (lf 3539327) (lf 10403045515) (lf 10403045515)) (node (lf 8707709976289488437388) (lf 9371981911925203976236) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1071970524325265550) (lf 140754333909014) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389566549) (lf 846773497706709024) (lf 8389566549) (lf 8389566549))) (node (node (lf 12013723795) (lf 112159112429644) (lf 12013723795) (lf 12013723795)) (node (lf 9002857885867424759956) (lf 1144016568389894202) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14564384969) (lf 140752723574840) (lf 14564384969) (lf 14564384969)) (node (lf 17249059068) (lf 1153029268558086192) (lf 17249059068) (lf 17249059068))) (node (node (lf 14698373275) (lf 1144052852743716988) (lf 14698373275) (lf 14698373275)) (node (lf 175926021652528) (lf 963883577471844430) (lf 175926021652528) (lf 175926021652528)) (node (lf 108203214782563847118798886) (lf 8560081960708442816524) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3391789))) (node (node (node (lf 303109) (lf 3506533) (lf 303109) (lf 303109)) (node (lf 12416524453) (lf 8412526040109193527340) (lf 12416524453) (lf 12416524453)) (node (lf 14698520779) (lf 1022421578413490188) (lf 14698520779) (lf 14698520779)) (node (lf 7449927759) (lf 1044938477575929876) (lf 7449927759) (lf 7449927759))) (node (node (lf 112711552835723) (lf 119855827861532) (lf 112711552835723) (lf 112711552835723)) (node (lf 401453) (lf 9371864822732938641460) (lf 401453) (lf 401453)) (node (lf 941365585509941392) (lf 1022418281220735008) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17114783959) (lf 1044938478381236256) (lf 17114783959) (lf 17114783959))) (node (node (lf 810731505810817156) (lf 1135020364117164039) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1107989974287270038) (lf 1035930176393625658) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 2072781) (lf 124807723860036) (lf 2072781) (lf 2072781)) (node (lf 3293449) (lf 1153035866164822072) (lf 3293449) (lf 3293449))) (node (node (lf 12819112079) (lf 98961684070428) (lf 12819112079) (lf 12819112079)) (node (lf 46734412161093) (lf 1026938369496236116) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273498665) (lf 1153030365653811212) (lf 57731273498665) (lf 57731273498665)) (lf 3359035))) (node (node (node (lf 204817) (lf 3457393) (lf 204817) (lf 204817)) (node (lf 12550758539) (lf 8043699245025388494892) (lf 12550758539) (lf 12550758539)) (node (lf 12249124497688531337228) (lf 1022418280012775438) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 13577312604388730732592) (lf 1153011674626949142) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214731791) (lf 1035922479140667397) (lf 2214731791) (lf 2214731791)) (node (lf 3959840787) (lf 9371909858729212428340) (lf 3959840787) (lf 3959840787)) (node (lf 12544308436063486623812) (lf 936838889090973732) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1007675) (lf 140750106165284) (lf 1007675) (lf 1007675))) (node (node (lf 1253401) (lf 117655261069317) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957843482) (lf 1035940071327039564) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 17248755921) (lf 140751984681048) (lf 17248755921) (lf 17248755921)) (node (lf 3227925) (lf 140753059151976) (lf 3227925) (lf 3227925))) (node (node (lf 1335331) (lf 1135009369000722460) (lf 1335331) (lf 1335331)) (node (lf 47834057990211) (lf 1144040757645852756) (lf 47834057990211) (lf 47834057990211)) (node (lf 128108407095464) (lf 1153012773601722382) (lf 128108407095464) (lf 128108407095464)) (lf 3260741))) (node (node (node (lf 1384593) (lf 3539321) (lf 1384593) (lf 1384593)) (node (lf 103915460059277) (lf 1144008871808499756) (lf 103915460059277) (lf 103915460059277)) (node (lf 61029271347279) (lf 1022435872601735188) (lf 61029271347279) (lf 61029271347279)) (node (lf 2056439) (lf 1153009475872096282) (lf 2056439) (lf 2056439))) (node (node (lf 11879587985) (lf 1144013270459334708) (lf 11879587985) (lf 11879587985)) (node (lf 11363716797751741530132) (lf 918836586081779770) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 119311441748167) (lf 124807187660848) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980549821) (lf 7969822198936891752496) (lf 16980549821) (lf 16980549821))) (node (node (lf 12416393365) (lf 125353251962980) (lf 12416393365) (lf 12416393365)) (node (lf 138551150198964) (lf 9371972922318135263308) (lf 138551150198964) (lf 138551150198964)) (node (lf 107598678076773038304280612) (lf 7231790286609372577804) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3490077) (lf 8560262135479863541828) (lf 3490077) (lf 3490077))) (node (node (lf 125906229436579) (lf 1135020364117164060) (lf 125906229436579) (lf 125906229436579)) (node (lf 8486466157489772093574) (lf 9372081014206750490710) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941707) (lf 140747018584078) (lf 1941707) (lf 1941707)) (lf 3244369)))) (node (node (node (node (lf 1204359) (lf 3490139) (lf 1204359) (lf 1204359)) (node (lf 7046766631) (lf 1035953265466703900) (lf 7046766631) (lf 7046766631)) (node (lf 14564335817) (lf 1022395190134030348) (lf 14564335817) (lf 14564335817)) (node (lf 16980484325) (lf 8560081965106489327636) (lf 16980484325) (lf 16980484325))) (node (node (lf 7453250302387237781643) (lf 102263641554972) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288653839) (lf 7527109350565335220276) (lf 3288653839) (lf 3288653839)) (node (lf 62127843418185) (lf 1022418280818081818) (lf 62127843418185) (lf 62127843418185)) (node (lf 7852433461) (lf 792721501656055840) (lf 7852433461) (lf 7852433461))) (node (node (lf 7748434236364146507923) (lf 1144026463994478597) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819308711) (lf 963872582355566650) (lf 12819308711) (lf 12819308711)) (node (lf 52232909840411) (lf 124809066807384) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 8560226095687728234544) (lf 3227907) (lf 3227907))) (node (node (lf 18143888236557) (lf 918828887084204060) (lf 18143888236557) (lf 18143888236557)) (node (lf 1597507) (lf 981897975981359182) (lf 1597507) (lf 1597507)) (node (lf 135805324288199) (lf 1153022669072302092) (lf 135805324288199) (lf 135805324288199)) (lf 3522861))) (node (node (node (lf 1351813) (lf 3424615) (lf 1351813) (lf 1351813)) (node (lf 15637881001) (lf 7600896322462261133356) (lf 15637881001) (lf 15637881001)) (node (lf 13893197963) (lf 1022435872064864268) (lf 13893197963) (lf 13893197963)) (node (lf 909391) (lf 8560145015501272629268) (lf 909391) (lf 909391))) (node (node (lf 7527046280383705464964) (lf 8926396444) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 7583703085) (lf 927840486801653812) (lf 7583703085) (lf 7583703085)) (node (lf 5704933395) (lf 1022431475360464928) (lf 5704933395) (lf 5704933395)) (node (lf 2023639) (lf 855771896439357472) (lf 2023639) (lf 2023639))) (node (node (lf 1252013892092182534) (lf 119852807913479) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 1515577) (lf 1144016568390123578) (lf 1515577) (lf 1515577)) (node (lf 69825364451407) (lf 1022431477910601798) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 140750240579646) (lf 3244301) (lf 3244301))) (node (node (lf 12819030159) (lf 1035926877187244060) (lf 12819030159) (lf 12819030159)) (node (lf 97926681079912863791333380) (lf 1144031961552699476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7584161893) (lf 1153049057351761932) (lf 7584161893) (lf 7584161893)) (lf 3506491))) (node (node (node (lf 598041) (lf 3359091) (lf 598041) (lf 598041)) (node (lf 26941055082509) (lf 927836086876094508) (lf 26941055082509) (lf 26941055082509)) (node (lf 114912724033677) (lf 1022431474152505358) (lf 114912724033677) (lf 114912724033677)) (node (lf 958515) (lf 1153022669743390742) (lf 958515) (lf 958515))) (node (node (lf 3288473613) (lf 1135001673158066220) (lf 3288473613) (lf 3288473613)) (node (lf 12148170915) (lf 9371927873127721943092) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1044959919126413348) (lf 1761367) (lf 1761367)) (node (lf 2056379) (lf 1153049058962374692) (lf 2056379) (lf 2056379))) (node (node (lf 5972893719) (lf 1144031962022789206) (lf 5972893719) (lf 5972893719)) (node (lf 103916399648923) (lf 8043744298613848326220) (lf 103916399648923) (lf 103916399648923)) (node (lf 140751985574048) (lf 17181925470) (lf 140751985574048) (lf 140751985574048)) (node (lf 3162391) (lf 1153035866567475262) (lf 3162391) (lf 3162391))) (node (node (lf 11476983971) (lf 963882476215304220) (lf 11476983971) (lf 11476983971)) (node (lf 98531217821732469624815622) (lf 8412697199984778100822) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 1153018271159943182) (lf 892971) (lf 892971)) (lf 3227975))) (node (node (node (lf 1646761) (lf 3391869) (lf 1646761) (lf 1646761)) (node (lf 103915728511117) (lf 9298122878036193493036) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912858300615) (lf 140754333892628) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056419) (lf 1153022670011826202) (lf 2056419) (lf 2056419))) (node (node (lf 1204243) (lf 1035930177802911802) (lf 1204243) (lf 1204243)) (node (lf 103916265447589) (lf 7896134307331279798330) (lf 103916265447589) (lf 103916265447589)) (node (lf 1108004270019068102) (lf 936845486160740400) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 14093884496544902529118) (lf 882808892869345328) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 14564139161) (lf 1144039658134208519) (lf 14564139161) (lf 14564139161)) (node (lf 516155) (lf 1144026463994773580) (lf 516155) (lf 516155)) (node (lf 134705812644005) (lf 1153003977374351372) (lf 134705812644005) (lf 134705812644005)) (node (lf 3244321) (lf 972886377472131142) (lf 3244321) (lf 3244321))) (node (node (lf 125906229502117) (lf 125351037141020) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416071) (lf 9371972930014716657754) (lf 5436416071) (lf 5436416071)) (node (lf 1958059) (lf 1153003977911222292) (lf 1958059) (lf 1958059)) (lf 3424597))))))
set_option maxRecDepth 524288 in
private def p34394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x431405950d580da01c41614d79807a00ec0208d790ae635da869cfcf0f89434612182a8a19f216441a471b80861c6a866c6350b291cce434873300c51e0e3fd81d10f861e0a855c4a92156018a409c063102607aa865c6950c26158418c81e30aee1b94864c83310e2220a863c80d0ebf21e43af50b582f642d2430c88110c219b285ec1d1217a1d8a407c80f0eab21ec3aa50c5a1761cc2800c10102811cf6800873ca1870134027833c90c721c4431866c902321a440850c18ef61d1e43c8746a17f204485ec8690efd429685e90a517c942f629e8541174142ee43d873ca173055419c50b782fa42d607b8080a16701340278338a1631cf443d8760a15f1ff426c48138f0e1cc239ac0630e6a204a855d0ab0e6542b640890ab90d21fda3c4c8690f1126064be8981010142a67ca8396a14f05fc040481f8d6214f42608523103e20b43df889506ae179438350a58a7e2e62851c24706ad05ae0ae816b09dd3f5e7cc86971fad42861ab87c10a51427e11081eaa13b186c37447c18f821f34410509b8db61ad4320870c901321c440447f1905a1fc282dc62f0a7a1ac482d509981f602027eac6d703123f5284bc7cd0f81210642c88409117222c3db87018da61c043328352a12b3f3c43e45f58bea17c41c68f8ea1271b7c37d867506c140962b19024a1230f642ca508f8b62193a846c5cf211708ec1a6508981560eec22a5087911a1f12842c2b70735420e20e80808ed721e43b550818e6a018a83fc4c109dd41f62d185d2a0f7067c13450798c5e1bfa425c84b0bdd21fe35b870a88831b7c34382e905d6110429747258e4a21fa83bc49b0ca5419e171902c9fb306048394fcba0ce202240bc88d102d066636f819908863f2c7ec47058da61c127ecc6df04ae06641b3481990fe22043e3472d8da2222c447872d0e4a21f440c8fd8a0eb095c0c99047870e411a839c6df05c60e1c1b150718bfe41ba164c15503850b161648077058941be36f83891f1d41b636f83890e2541ae36f81971f4541a635f81550679141e0aa85018a0e19ec280506790e2224221dc43f087600c2832c6d30d5e18d438045998ac61662831c5690c860fbc35d85aca0c310cc81c505f8c321bb634b86eca0bb15a42b68214a0b73e7c37f48478e5a211c2f746eb8dd641662f7887d111a211a3cec7eb105a1e72394c729103d1b8e29f86d320ae1b8c43e872d102e222c7dc50578a7e10bc31d86d30cb2197437f8fcd0a414156440881888831104018501d84a210e636f82e3203910d621c84350061414e37f8fcd9f9a2062828c36f0c4e0a3a827c0a10521413615f864ea09720fc44850498ad615b401850478dbe0b8c1b450458d62150437f47e990b21fa2821c611093610a40558452a0831264249503f8c9e40f643f888110a51c6e38d8747019140ee7c98850a07318a47f750378c5e40d63698700a0670afc32950319d8239040d18db2a05f159c3118feea05b1afc0aa8336a057403c44547a98d0e1422395c72b0f51402e369900a8f4b1e9441fc871107d40a612582a8a04f090c15c82a8909321242f7502587b21662811c295204303cc165500b84860e0c15b870720160aa280fc5ef103a2164425501d870e0d827e2cfc50e0d406e26186bf02aa142237fc6d30dfd405e2908453202e205a80cc88b202f22343f2501582fe0d32809c24b057a0aa2808c817201f223443e47a790b21e9a806c6d304960e14158870720171e9c42c88928e6b213c39a500985ce1a2408c8336a00f0e9c1f9459d809e167410a5005807e08b40ee8204817700ec13f80baa0071d54800c87b0ef93ffe08981110d11015602c8055010a02b27fec2dd06c13fee16d83369ff3104c24184b69fef07741014313862e0c4c35282390ba50eb602883ad08660fc27fac04f049e08527f9c22f045a0a3a7f8ccbd07fe32fa7f7c6df04a2181a144c03b0512118c05f4fed809e08c40404133821e04ca7f5c10f02ee04ca7f4c051082e02027f3cecd0c963b1a7f2c27f05993f8e1428fde9fc33f7c05e8629051d3f7e01d80ba8f0f21ec3c34001801a000c000806307b61cbc3eec8790fb912ce25980809fbb1cb47edc87d0dd53f6629185250cba3f5e2ee86ea9fab0d6433585268e4f07a43934fd38db2187c35086fa9f5f108404045db8bb61bac43e872d0f6e217c1a985e90cd9176e2ed85df0cda0d4c43188710f751f9e08681388e4f0eec34d80ab0ac215e441987270f321f9c7d785ed08a93f460c8819500613f3e44687b69f9b1c944474fcb8d0e14ba7c8cf910a5d3f261f480309f5f18747d74fc78da60e1431e824b0e0a3f167d883569f57158434e86171f553f0e0aa85029f83072c06281c49f7f0b7418d45858ace16127dec76310d21d2a7ddc6bf0d113ee6369863b085e1bfc33185208f971cac3e54fb785c61a221e2c3c500613ed634c861b0dc93ece36f82e306c13ec644787b991021ee27d7c0ab04d53eb616883529f5707a42bc4fa9883a17527d3c6d3102e2064396872510fa223c37185d90dfd3e963a388790fe53e8e261852e9f431b4c31e82430e023e7e2f7888f109322044244f9d8d1a18643724f9b8d260d043664f998daa12f42904f97856e18f41c183970e023e563e28f93911a222a7c8c4c9099600c27c7c6b90e25173e03a807b059917362e6807f0b9d) (ReplayFast.packedGroup 6 0x18a8a0c50d09d944fe3478574a27b21c489dc6c92273201c43543c78c420f1c2c2511f8c3e447a82dc3bb20b544de392886c8dd710a437551358962157a899c23f0ba144c634785b30d9544be11f85d4a25b205440d512b82ee04da894c5b3202f185480b505ba0b63f5a893c1ff0629449644790551fad3cee79d8f8ca247186c372488da0aa1c94446512182821d7c391511f8d42161288ec4ad0866123288dc5752233135c88bc803106d440630c86e4a1af404437350b5849642d2866c50d1f15428630c90a12197404437250b58dca428e84a835690ff191443f50a18982427e2168520a13b0f4c2ca46eb8da2092c3755091885e148282dc4d7204f1ffc40d5017877615d2807c23d0ba940361218828891f17f42474f3b9e761b1c7c5500b874e0fd2800c7190e453f8628686c89faf10b47cc4fd58066435a7e1c6d121953ee636b90a09f5b1b4c82d4f978daa405a2edc6d10bb53e462168fd4903f1b5c40f488d8da23f5a440c6dd1f2121ee01d8fe090f31b4c7cb48718d664242437c63d201521a631e900c90cf14fc7dc48658ac6440242fc6bf1f85216636b8fac90af0114800484f8ac64332426c23b2169212e369900e90771b5c8514833806e427a418c6d1213920b6319902686af1b5c1ab45758ac215d2096c035025916562b1859483db00dc0f641ef806e07ba0f5c03703d50efe01c83be877b00e41de43c180720f02058c033016102b601980ac815f00cc05740b3806602ca0a0c045028105160228144828701140a1413f808a04fa098c0350261032602180c8841b011c10643c380720f0a0f8c03703e104be01a812e87bb01241ee43df80920f7a1edc04907b50f8602483e08e071b4c38145978ac6165a3cbc8810f2d1dce4408772905722044184739911a1ce2403c88d10751fe644688068e43213c39047d7909e1f5a3c5c84f0f151d0642787408e9b213c3a647e1909e1fe23efc84f0fc11c7e434871e8fab21a43ea479190d21e423b1c8690ec51d5e43487568f9b21a43ef47b58f9a1ed23cfc7cd0f3d1de63e68778874b20b41d2480b905a202a401c82d10051fae41687ea8eef20b43bb482990b2212a411c85910ad042e438810a902b21c443747b190e21ec23ffc8710ffd1fee43888328f871f0c41547db8f861f6a3f1c7c310291f4e3e187fa8f9f1f0c3f1473790521cda3c9c8290f251e36414878c8e3b21ec38e47ad90f61f4a3b6c87b0ed91c6643c87188f5721e4411478f90f21e3a336c8670cd91d46432866c8e73217c33645ef909a17ba1d2c7cf07490b663d582d88e6f1eb416c410b8ea2042a031c73900c51cc639b80628e5f1cc403147238e5e018a009c72300251c8639080128e3f1c7c009471d8e3a004a88ac3bb0c2a1a6c22a80a1052a078c2bc4fc5870a18f4369818904963f121a9c6d706a50d6e36b835a86ab1b5c1aa43598dae0d62374c6d10dd13e763688f9c8e0f1b4c38345258daa1492294c6d50a51148636a85208a471b5429145278daa149a2bbc5610aed15e62b085788e4f18743934e498ad6392243fc6db10fd1676117859c817703cc05d500780a2401a828c25120a1411631d90449f471b747d14ffd8dbe3ff27fbc22d1fed3fae01e8fea826700f4099428981ea0a227f1c0911fc50856027821487eb01441fa43f980a20fe21f9c05107e50fc602883f087ef01441fb470f8db61c3a386c6db0e191c4636d87108e171b6c38547138db61c4a7c7c6db1f1d080e01f820286d31b7c1b4452f8dba14ba060c03b018102f601d80bc83c315b40f043b18ad60ec209cc03d027104d601e813481a3012c06845ad8ad216b23f3c03d0fcd02fe01d80be818700ec0614137807a04da09dc03d0275161e2b385868b17159c2c545ab8ad216aa2d4c5690b51169e2b485a6840300fc1004205807e0812103c03f040d0f2e02083ca879301041e443cf80820f3a1e6c04107990f4602083d086c31b7c1b043638dbe0d8a1b2c6df06c90d9e36f83669f6b1b447da45898ace16222c6c5670b191bee36c86faa1f71b4487d4e45807e391282ec04f20b91c6638c8012a227018c09687550e6144467958f250d8e3bea887c2bd056e2a62886c3f50ad60ebc344510b8d12047c88251098c06095c12a8689220f13142638030a20b180c300809f2091440e75c8f2f072a3c2a880c6350b2d43fe30b81e904c943f6171838720d143ee36a86d3181543e60288500a1ef15842b18c0ca1eb1abc3588beea1e706dc2af4eed9bd20a7c77650f19cf6067c6cc4ebb9c56067473f4e49882a106c1d84e4580d200841024e3b9b8638f423a8e3a9b8b39246e284751c89373e75d8dcf08ea3af23dbc6d10f6d43be7c9882ea1db092c1c2863d1fbb1b447ee4fdb8da23f6a875c6950c261b9636886e48f3721643cd50e99dae38e41798f2ea10f10bc7cc47a1a10e1e82873cf9507311b9e36886e69f5b092c7d650e59c1e06846c74e779c1e363c0d08e76a01f130429e85229fbb1b94445d00f11151fbe42c87ee9ce714f437f4d819b0236240d08e729b0306740d18d808f6f3f743db50e391121f2c1cb50e189ee1a2286fc1e921bd20d616882f48f670bd441a88590f65437e34e85610c2e0adc121857704ca20cc4388798a1a30adc86850dd8f4e1ef286dc88d0f41436610c8ceea18b431403150d780c6)) (q (ReplayFast.packedGroup 6 0x7a496853078b6218b48265305832e41ca966d2cd0d914c0e36491390b294c061708fff06354bfe81a85e506a54bf63d8881510c60bdc26886cca5f71b2c97cc81510a94bde15f8264906b0d0441a504d8c2241321a8c5e906a2218297ac1d30a32157a979c6c709ad4bc642387948ea320a43a852efa43240d289ac1d522694bb6867881ca5d715d422792e98fd620da973c62f25cb0e0493352e38702091c93150d3a1a60e5a970c6db0d724a1a42dc7eb10b54b7e15f8396a5bb091c1a952db8d7a1a2296cc64125af0e347c752c7a58e224a96ac2dd1f7e0c540bb8134905720ac429524ba4962242969c5bf25a315dc96686caa59f16fc2ba52cd905621b28add15b10e5475686791d4a5970a5c14981f304a600c2964c5b10ae94b1e411864ea58b183437452c39f261bfa8cdc623233546d636f91b4a51b4a341e44149805600940a49220a5833ffc95a51fb85e607aa1d6c3f507e20eb48fd52bf8232045c34447cd81b602bc39f87cd08ea0f6a95ed2b10e454aee26992b9820204c295bc5f10bfa11a222dc46708b6181a3c1c0e50f0612923aec3fd074204bc3ae83bca56b05d409a52b38c46161a958c75f027d4abe01980e10e454ab62cf84f907e94aae0bd80eb21054aa60d1812ea54f040c0ce812ea54b079c1e052a38d4a1632950c7cf0ed1125626983a10779123e2478494a53f190438947db8fb61d128f6c07b23d94a6e35c929a87ef105c1fb475d8fb61d7238dc08b0e354a760868134a5370e3438752998c1a40fa157c4030e65093630691a28493103432582a9055e092412680db20011ea635c87150e1d118e35f81550f5241a222cc8230f910cee22c84630c0d0cce19d867d06654a5e0b28101252b139c0a052938b6607ba948c48501a14a3e08d809106be066a946c4ad07e14a2e08d8688a5130404097528785b61a22188c23900563ffc188875b8afe08123a1c05f00b601840f5878d0eb61d0c942c12d001602b2941c10f02694a062c083cca4ff1afc281527d88ba0f2293dc091017949e6097875324ef1d7c42b52758ea61e3c10652738ebe05023a4c083019202bc85d8748a4e304b48fe8140a4df0b9c0184e119c221d2a936c57d07991c067c98fcf0e0149ae3e387c50f723e4c38052698d0a19e419c52678dae499441487bd11261c02932c6610cd2498e81a92619f620d4a92fc09324bb03d405e525b887a14ba7e4d107244213fc0a88fc8a4b308d4102503fa07e1b9292bc43b23f5495611b8202a4a7056c91d81070e9649463b18140a1070104841524f88160394855524d8d5221e2925c8150d9545ce29e9172a49321ac7c992478c7a40d2922c5d92069490e3328352a483041c09f523f81b2035c74d523d82ee0c041a6523b8116032291cc0e501b63732708c763027d129e01a8039006e3842251c4a300b6129a91bc6130c7a092c7ee523588163532919c1d9041948c63c68730a45f32342728d4aa45b092c1ab522b80ee01d41a65229898212ec5e447a18f420e5a913c6910d262b3a912c6390b29488e3e18768a443441c281521f8d5e4194825884ea43b1a1c281521b84960ab2805c4112015486640a8890a42f07640f5521584f6080a909c0ed0585482e128920b23c53eee36f82e31f7548460bc813aa41f09441b2520d97b62dfc5748c130e4e2a6a905c67506cd482681586e8a40f10a4806520585d60d9a901d02b0dcd480607880c2a3ff190c10985aca3fb1d543b051fb8c86181a8fcc0e9018547de351836d05ba1bec2fc8366a3eb04ac17b51f38d1a1b9a8f8c69722454776171838923ba1c328dcc615237147be1688354a3db01d416551eb885a11528f4c12b09b9479e40b8770a3cb44241b051e38c4e0dbc37d51e184120aba8efc895110e1c1438185d90cb21b92386c6b907121c328eec5ff06d1476e1258fb8a3b3189c37d51d780ea04d28eac1e30aed474e32186bb07de169a8e8c12b145d473e0f4869d0aed473631e8704a3971a5c37351c98d461bea8e3c33f066d47163558862a3870b9410a51c18d4a1a228dfc6ab0d99466630c9198a37b184c30d8a8ea37712f429151b9877615e28dbc1ff063546d616e91091ff946ce217863f08f946c62b783bea35f3f3429251278d4a449a8d6c4ad0866459e3219166a35718848d4c6a50b09469e2f38520a34b023c018481f8312207a8d1c6990dc9468628684eea33f143426b519d8c3609928cdc1ff0b0d466630d8a5aa32f0b741b1472d8e5a1c0a806c63f201946562d785a8a3271a6437351918e7221f28c7c7330e95463626084bd1775462e03c83caa3130adc7834287850e181a8a0c4bb2281461e3aa872ea30b07fc8c1c6230b1946062ee86e4a2ff0b441ac517d8a160cfc366517b8976135a8bcc25106c145de16e8688a2eb1ffc40a886309b20bbc36651738d521a347d351718e4a1b928b7c6950dc945b61288ffca2d7024c7ef515d897a45728b4c777034d459e1f7848ca2cb0eac1e451638d6a19043854fa79f4e14842ee85e322c31b9481586fea2bb1a5c4468fa70a42223c8ae515f8f9a1fda8aec5e30dfd456e8678574a2b316bc1e985a6a2af142c3645155a0561b928a9c803110d45461d383f0a29f1b9484a8354a29b0eec26b844f22971fa440051498d1e1304286905aa28f108c2d35145a0aa14828a1c3bd0fb6) (ReplayFast.packedGroup 6 0x33be24e937719dd4f4606e93cf810a02b29e6cd0b27970e5467b52598ace15b492c53c9826a0c5a9e3c0e701b2317a94ed29d062d4f1618b8204a53b0cdc0b6c16d25394f0e63782f319a14f063138671093a1bec2aa8cb8a77f01ec0fc813a98c7159c2b485cd18c54ef61d0915ea777118405e53b98ace15ac8c34ccb844a087c6655231a46207c29dac40d081234ca409c1d910254ebe637819d19414eae0bb928298c7189c338849d0df6155463153a781ba039461e52858eaa4a12631c627093a180c631828f052a408611d9020a6db009409a518788ca0f3a631c6270ce2127437d855118c5408e01a803918e1318e9ac8305093a318c13d8cb918d633be6488d2098d730d40d18c6e98c7189c301849d05264d6418290230ce21bec2b3856b0a6e15341e78c6326de3474072842519de347c9ac8305046e00fc1a5808120ba31ac01a8ce5016a412407f82ed02d24db408a9385230e05a409884d31a354dbe00e8065017931ae2fd8601091a31aa9b6c5fb0c0212349ac830505da08dc01f86830d0a0d2c04080d301d202d482480ff023e0c949db8ce526da31ae6358c78a6db00d48408759025a04c4269937898c719e434184ff0bf618042468c67197e32f4660936f18c6330a811c6270ce2127437d86030aa24db4811828f27470c149ac50238c4e127433886fb0aa24db40bb860304760d341829022a6db19e434185690ad64e9c1f983f9082a4eac3138603093a4ebc14985690ad64e9c1f98411082a0fec03c83f927624e8c04893b719ca137c65c8d1d26da03949da8c6ea76f011c0218c52a74715a42b583f300f24e8a9dac03502c21cd439984d327671dfc9bc81d0a763023c06853af8ad215ac9d383f3275b01fc03c82caa7570c9428153a78bf618049d3823b09264ea607682caa74f189c24e8603274e0a4a677cd1d081a102c6aa4ce599ca340c10d8cee99cb08a410f8ce4a74f17ec3008493274b03a404793a38a6e02f29d0d081273f1e040e853958eca0502635c56918f631d46358c690c9631cc239859317554e060ce8caaa6f332ec0ce8ca2995f32fc0ce8ca6893b1bd424e8cc706e232bc91593950dea4d9c29b8c7d26f24dfe6488d60a6f3068c9bf927b18894db66aa8c77195206746484cdd80fa3372696c231042932462b3856926f1127637a854f06e232bc0bd855326b20dbc33c85fb0c02159c2b585370a660f3c9b3870b1ab23244696848d093a352c6998c751a7e134c2708bb5177e14fc5c14d2d8ad215ac1fa8cdd80fe0d32648c68310bd12762b3856b079e17ec33c870b0c021a0c24684ff26da12746a38c6388e613845c1449d8ace15ac1e784a718f2350c66e8165009212742738c91036a06cc6968c6308ea2bf41c08b8e893b102c5a88ac5176e2e0c0f3849d0e694db69c0936d1a6e134c63c536d88e613849b6538198e6134c698536d8ace2aec5a289ed26da2e4a657ccaf0a9e4e0437a8d5926ee1b1c6b0539982ea04ea9c6c15f09ca431e0a090c70a29457e270915e995f32bc9c0c6f51a2d4de69bc8a1f8b7216fc50f4cafa73232bc9c083710dea31f49ab938d04fe068c6224caf995e4e629cec0d5210132be0b386f5195d4e6e0878138995f0dc412c8537027604e403a8025021e02f46578c45033e037404280ad0e7b1cf40e853998dea331a9cbc41926d54e562b38569047e174c03e834ca6b3159c2b69358a7034ddc9c053939f9e1eba9c8c02501794e3e24283f2a71b0d049b1538ba00a49a29c4c15b02814e1e3eb8764a70b01240228c8aa7070e5467e53818dea35829bfc19d195d4df633c86830a054dee6b08d590d8e345a9bcc5670ad2289c2d98a20a6ef159c2b485cca6eb0d642f68526a6e7159c2b682390409446e30a83bb22354dc669d84d31ab14dbe65d84d319814db609583bb18e14dae2b3856b07994da61198334a16719e434290b2a6a300f49a8536782ee04ea9b2c5670ad2280c50085b113fd4d8e2b38569138226fc2d889bca6c334541ca8d02a6bf159c2b5841b07994d760bf8081047608dc148535b832a06448245359846e08129abccc71a2e0e5468353559a86354c2738c90a6a708bc10a5351821e0244824534f8c5e466e3549034a0fb1a948cd4de1882e41f26e5c0451bc2372a39ac7350a29457e205847307b6457c252534d8c46161283ec23320f94d2e1d383cca69305cc27d9347882a146a6f4c43d092537869a38dd3008e375c19783251bd237841c78ddf045e03dc1655347808e375c19783251bd20e446f053458efa1d54096534383ba08029a0c2e30d7a0cda1b0c2e904aa0d8299fc58d04721612967c68f259d4cf6026804b03914cee0cb8441032e4ce41b444418d0e110299cc60504aa095c4405337898214a299ac3bb25d54cce0bd834ca5874b0c435533186da4722997c3910d9921c62b18870a65b4044293532ba0aa4242994c6e520224242993d123207a4132992c6e5264744dc36453218b2a1b241e9850b09fd44f631885630b7244f298fc6451f1d4c76403887ca0db2214411864c8887191483644418a5e110c2205155a2aa40d298dc3ef0d7613fa739c6b11ce54c668aa9044a62f084c19c53158d7a3eda989d06b032e18141b453118b7e1b227dbc6df1f6d4c3e84b889720694c3621b8fa2a617065c92d5309842a0cd2968c6170682))) (q (q (ReplayFast.packedGroup 6 0x9400f8017005600b467b8cfb21b205fc211944d09be441c0a086890eca49b43ef8eff07420f7c2c785d3286e506286ccf011e0a03fc1988e5b00ba139c0a087610f5a1d5485d80551da608647718327044a3c24173930128ba3bfc1d090d900c2017495d84d32549517602c802d19ee33ec20e83cd079215f42238fff0d12385c08e8e7908ca364ca2dc1a128614c0602a8ed304323b8c19382251e120cc472d805d005a33dc67d82ed26021a941848e1725763bfca2bc41d079901561988e5b00ba03fc01680550d7a0c9c35f8ee3043e3c24a268f050b063c0427381410ec21d543d6945705da0c1470b92bb28b34a0477f545780c2085c01582050ade160477f83a10782134c86cd3671c2d160e20b83f485fb515c782405599f633dc17390d900aa1a2410b82fd0662396c02e80ff202a3c1409f802b042e08142c18eff28af1da43f183311cb6018402e93d91c2e134c78384e50a2901561988e5b00ba085c07f802b0ce6044c263811d1c2e39e409f87610eaa01547829457269a0bb4096819d283a3a5a9a6c201269a0812a2bc17f28ab106c28d405580ba0cc472d80ff027e1d843aa802500aa0bb495d812d1dfe0674a298e9680ab01741988e5b01fe04fc3af877b0ec242ec02c8217004a00ac100820504b2188c2c280551d2e06740e84055a8a60154a285453834251466c9944f81e2512e23280bca1b3512c86c544d82fe5132a25ccf719f60c4470b802d05da0bf41a584c725023bfca258f05289b108c28d544b8662396c02e80ff288b4aeca21d2b10ea5436667b8cfb0622385c17383311cb6085c07f802b040a15fc2c086891dfe047473c944302fe05ec7828e9709a6067486c5443842e0d32198c21719ee33ec1988ef1064a0ca4771821f04323c24a1e8ed28663510c67b8cfb043a088c1158ee31da63c241989444a89303c405e5447833a3a5aa22d3ed257d510e0869443022e0c5c35294471e120bb470b8217288a175aa21d4471e12510c10b8cf719f60c9435e8ee3287a08647695443a8863c24a23c21f04563b8c1928ef0a8870bb40868e1700c2017410b80ff004a33dc67d9447257e1a94a2185d2a88f043408b866f06520c5aa22c06100ba03fc012944380f2105c2108423083a3c047818f051dfe134c09887590fae1254a20c447089a50fe05e8d92a87b046401592bf05fa1d6aa1dc4d328730f2477f543785b64702a1ac3a708220f22a19c0e1089a02baa18c085015d50be35b93faa85b0ffc1ed542b82b642f40a053df847e020286cc15927be4362a14c0d5089a11e43a454278106035406454258202509409882ed2456440aa12c7530ebe4362a11c08f01d202f2a10c46b090a3c041d0941f89d60f6a2abc5571e150c76191831d0d113ef67de923a8e231914388541d8ab63c2aa0dc4050949506611f834ca82f043c9f242af80920abaa0ac017003e0202a09c015003a0202183cfff02690bf618382fd0d1150461ff847309494a1685d9284a81f0ea41e5540d88ca0f228a1c0490742450aa05c6430b515026180912aa54f0584953409381260254303525182024942a03c5810795501623c80c8a50310749405343845a4d0aa01c4750191318e01a8c62a80300d40b2840b18c54ffe1d0859307b902c6041844d01614ff60748fde890f00ec0788080890312042438606a7f7191438953f986fe21629fbc381048e1c02244c4890916181a9fac3fb00f21f4424a844701794fce08182f302594fc612f80b0a7df00bc1f5821484db01ec03e85a30ba9098e13185df04d942fe0e890bf0a294fb62bf9004a7d71e4c10653e982b6041c85e813ea7cf04bc407c80f0a294f960bc8134a7c708640ec81eea7c308fc11b8586a7bf47f4097500383a2400c0974faf81f63eba9eec215004e03428d8c421096e174422391b0a7b700e42039080a4fb106493e53d986124d9a9ebc28f052a03cc05e53d589ce324a7f9cff304294f0e04b9048a4a7035c9294d0ba786342a9e9c0d718bd4f2e3258cbea6cb134c9b253c582da32029e0cc6702ca33029dac5b917954d8e3a680c8a463056486cc101027d408e33c8685036e06cc19e4cef8ad216fc2d98b7907762f4a665d3b51a7210146a64ca19996436466f4c8782d2058463b4c63a1021d64097449d893a318c9e093cd19421a1424e8c870ce24ddc9e08c6304f60c5467793af1a1648449b14ca1990e4f0424e8cef186b32840cf8c34990f12743018627190e408c14a82350525408e643807727a5321e6318c8700ca4f4c033801f0c4e19c424e86030d0a159c2b6829527920812643c5670c4e19c424e8c630c061a142b693c5190e01d40799230990f189c24e8c870c06408c04093cb27a714dc93d53cb8c4e127463185670ce24ddc30186850ada0a54102831702f2342c9b1cd210d8e347a811c03f00760a52643d3772782318c3138671093a180c34285670ada01ac039807900fa01fc1fd93cb278a321c8119231852a08149418316a04709ec9a886850ce20c546908d0b27864d8a643d3c504b23484685822b02ce4f4c13d809124f64d44668904908ca118481193c3022a346c68e8c870ae603940229230a7a74a0c63553c58c061a142b3856d0ce20a4c147935127894f2e9e08c63093a342c9e5849d278233bc9d7807d18c619c43428ca1033e30d413d83150275) (ReplayFast.packedGroup 6 0x1d74782940d1dfe4974781840521021d949c484df289a1534881525d81ea118492f887a8ebb134ca1d875b88ca3bfa198c1471da6385c0128331075a396c3ad8e97033a068c73c8d930eba3c147fa92810816101c7818eff08ba4972940c159238301148d8c03500aa51b28a1c765027d3fd606980e524f61184781475d82b203fc3ae944502fe1d84778875505e604c23aec159282a1534a12475b9c2e0cc41d68e5b028e3b4c3ad9415200603e478180d302b2011401a805501fe102c840875902620bb417993331de11d6e70b814706620eb472d875b1b2605640228ed3006a015407f817d02f63c1477882f302621d643c5875d03e2485c2b78ee328ca3784780475d80aa029c840840b052f154c781428d851a17e414b475b82b23b4c02a80ff004a007c24380f11fbe05f40bd887b04b23c1477882f302621d4c3ac875f0f16485c7718ff50b464a5c78043ad803e045473c819d03423a5c6c9816f090d0cc603c83fb082e1084211841d1e023c0c7828eff02ca0c4472d81150662511c73c431188463c140b284171e020fec07f946306210cc601a8055004a045473c81a11b2606cc05e8dd9088e450a0a3ce17006a0154012801f0662396c08a8e79075a051c74b816f0eb646c43ae81a11b26121c07881b3017a1184a2984171bb2111c7818eff1e02450e06d9142a36300b49408eff09a6400ea0e8f048ebb385c1988e5b0eb60c4c0a38e9702de0eb402a80ff004a007c00b93f518c63bfc06980811fd210847808f030eba0384223943e8eb733dc67d816502c63c14778943d0af713f4a264313805a01240238f011dc6054c20b85a307e9051e01694590662396c00f80170af60c4c7818421028e0202189c3311cb6045473c8e1701ca1d6c782817308460c4a3adc0e5033a058407f875a8af7385c1988e5b022a39e40ce8161075a03fc03c807501a615ec78183131e0a1d6e26990028627385c0b083311cb633dc67d83ad022e385c01a805500564d2428d8f0109be13f402492bf287a3c1c391875b062611cc3ee858f07c115ee06981151cf206740b0805501fe03bc6ec804318c60ede26985571e090eb61988e5b005a0fec8d88f0127ea3bfc20384051e0a3c0c0b984fb282a12c41f843319c2e03fc01283311e02105c9fa8eff075a101c2028f051e0615fc74b946928de05642038f0501fe00b42028f03082e15fc74b9469288a1d943a68761255a016c012802b19ee33ec1db8d93051215ec235847f090648ec3038e7904ea047408d82012382080a2bdc0171fd2105c016857a876f020c1db5469880a3c0c02d815901de03d46ec8d930346020c1db92a98efa07421dbc1a300b642ec3aa80af076e4aa22bfc17d01f250521d6c3311e02385c0ac8045006a01541d694690afd51b6391946b8ebe51122bfc159008a00d402a8017005a3fa4a2287650afe4202a22c0ff027d15fe0be8e97082e039406b8f031bb212142bdc51907e10eb61988f0127ea3bfc70b802b1e0a51142bf820128d615ec2b784d3082e0564022803500aa03fc012802d19ee33eca3683c30fa21eb43af872f28e209d405e83ad28e7137c0a054719b26038406a8f0328df4a446ec546d804a111c05e8d93089a3c0c2a88f0aa8d70564022803500aa51a607f80d325794aee03a848701f2364c2268f028aff51142bf856f1c2e0cc478093f51dfe134c0ac8045006a0154012801705da0b840ff92bb062e1d643eb90810786034c2238fe9017e05ec6c980dd1d2d51169fa8eff1c2e056407f802b040a0bb4a22546781c23c0a1e0c15901fe00ac1d084d328ca4aec17682050ade0f04a3187d0a8cb03fc3a994638ebe4a52198c33123630ff49fa8efe8663385c0ac803506623c149fa8eff2362517e2758f06a3630e84211804500aa03fc00f80170282517c3b087650b1e1eb43ef908107b6034c235808102fa3a5c07291b11e05518695083dea7eb00b49404331805600b4a2c92970ec21d540ac9345257615bc1768204862305640228055004a108420e8f031dfe4abc9fa8d9280ab0cc472d80551de208ac7848311082e3c042118f0509ce107477f83a108423c0c030805d01fe05043b287df07b643662398f0686230154778822b1e12088c769821d1dc6085c67b8cfb21b2044c188866f25b5436602a8ef1043a3b8c10b802b21b208529c3d10724fd4d1626983a1252e4e1c1e050d9805a015477882231da608ac78492811dfe385c10e8ee30662396c2d18f01268a3c141a190d8a68b00b402a8ef104463b4c1158f0925023bfc10e8ee30b463c041d0802b042e4d142d0858f0eb6385c1988e5b00b233dc67d94610a3605f474b94650d120474a3154658662396c02c811b28c739e49f4c19d27d151861988e5b00c2017407f84df28bf0f7c3e78769028151760be8486a68b0154778822b1e12085c17083170d4a175a96dc02b042a0b9c96d530184ea116c05e50d989ce018402e92bb09a6203a17ed34503a10156012801f002e00ac0168cf719f601547698219044a3b8c784832721b2168c2c191071bc250dc17e92a582fe506217eccfb19ee015476982191dc60c9c17380250056005c00f802d044a3c2486c85a30b06441c3448de10afa3bfc07f83311cb6017426f82fd0281436678080551da608647718327044a3c2417383311cb6018402e821701fe)) (q (ReplayFast.packedGroup 6 0x103c1888e17006a015407f82751e02139c24a8e9707823bfc14b80d322410f0612e8f0500be3c242078e1707823b4c2b99344852f0a5c02f8f0904ba3c14188857f1c2d168693992ae8aff01142078055004a512c6c99277255d12567848f05081e00940d18487092a364c2128079289509d672d805f1e120974782840f0622385c13a84111dfe134c2bd857d89ca3c1a2bdc51524ee203213ac25d004a007c00b802b270e09d224ac03500aa00b40ce81a31cf2364c7fa875d0e6909d672d8275005a0fc4022805f1e120974782840f0622385c01a8055004a007c00b87652102034c04084951e0612146ec80d50aaf4eec6c9449581ca3a5c0bd83ad8d8e3bc213ace5b0622511212ec31100be3c2470b803500aa03fc12e8e9704ea3c0420a85571e0603942068495075a134472d449580be3c242ab8f03081a097474b80e504ea3c0420a83111c2e00d402a802d092a0fc4235857b1cb604540b98e79282a03346ec8043231e48ea2bdc0e52381135602a80ff09a3011495e449581ca13ec72d804527410cc6077929084eb0c4402f8f091c2e00d402a83311e06107c13a8e5b022a05cc73c941501a603bc1578dd905131d2c91d847b1e0d09d60128e1704ba3a5c1988f03090e107c18880ff003e005c0158cf719f6125406980dd01ae02046c9813f1bb205fc3b08ef10eaa04b417682f31da60a24100827509024ec224ace1700be3c242018049062246c2243c1a31b260f2e07a93ba8663097474b833102e60f2c72d43319c2e00d4024805f1e12100c02a831104ba3a5c072872f0f5a42043ac80ff004a00ac198941508363bfc1d09441077e15bc2b983cb1da6396c102811505da39e40ce812c8797012402a805f1e12100c1888e17006a0394a3643318092015402f8f0908060c4470b803504ba3a5c07287230ebe0abc3bf80790662396ca2f88568663097474b83111c2e0eb40e8425d9e0e0f2c78083311cb6017c784825d1e0610340be83111c2e13ac239848708363bfc1d083db0f9e1da442b448788e613ac0228055003e005c24380811b26034c07592af000237643a3940287970cc472d804500be3c2412e8f03081a05f41888055003e005c20a84870102364c06980eb255e37643a38083280a3c1a198c17d003e005c1988f01082a0ee60ea80808663017c784825d1e060c4470b8313822a39e401a805521b206cc6ec80db055e1d2c91d43119c2e05840b290031d2d097620f857e828f054c28d405f9c2e007c02f814702c2059474b92811e09051e02f83130622051c7698e17006a015400f801704ba3c1421192811d2e0cc4040851b01a603a407a84df1bb23c0c85e88571cb6045427d8e791e02022c1ff918f28050cc60b9817f1cb63bc417980ff04c3510c096425d80be0c4470b805501fe00b4044812f0ea61d643c787d704ba111c2328eff080e12541e183bd1e0215bc00884171bc2174c771858f0419097670b83110626017c01680892722015407f80d301ea5004781408989a63bfc20e940c80bf385c18883131b26022412e805f1e0a059426880ff025e1d64337805507960984a0a8f0501ba038406a8e971e0637640b7833107723c02268c05501fe0fec210946718c50f2e07f8165025e1d64189805501a609869ed8eff0afa175a02fc0ff005a108c9368eff00be396c0ac812f0ea61d7c0ac944480bf108c189805501fe007c00b81730102034c02f8c6307fa4d24780405f822a39e404280170846007c0b9808100be05840b18e971de215fc95d80eb289a3c0c6ec84df09f63c041d087cc84bb385c67b8cfb04ba05640b281631cb63c14778857b257d09766c980890622385c07f801f002e00b4097826101a6037407080d51d2e3c0c6ec84210afe0204782816f07723c04242825d06610ee672d87530ebe4a5a198c01f002e00b4242814907e109866c98089062203fc70b831300aa00b463183fb04c2111c198840728710cc670b83111b2602241308447062603fc02a8c6307f604bc3a9875f005a3c14a1c83fb005a33dc67d83fd1e024ab495f94451cb50bc622383fb0ade0ee41e58efe84c30c4c07f805518c60fec09787590e82007c00b802d19ee33ec0578085010639e46ec8115023a046c72d868904c23c149568f0107fe3c0c2bf80ef1d2e02040bf8ef1072206f477e426181fe015463183fb025e00b4a0094651e063c04242825d8b3e0fca044c3130622051c7698e17006a015407f802d19f233d467b8cfb06623c140b284d309aa134477f841d079a0f242be844708ba3c0c070840b21021cbc3998fd50eb242ec3fb826104ba04b405782f1010a022473c811d02361a243538751095618c42524313808a0c4c72d43318622051c76983311c2d13f695f84fd0a350cc6211802d19ee33ec1988e5b02e6146c2a7934909fa152c74b8f01257e3c1c781816124da11cc1ff8eff089a1e0a198c15901fe0cc409682ed05e64a947784331a8d61d4a188c1471da6385c19881290256497c3ad8d93034239e408a811d0236396c8018311008a00d402a802d19ee33ec269943b1dfe11741e68f030ade15f4070840b0d12420439787650f0e4f8c77185a10d7e4a5c2c18f008eb7009400f80f1017a4a0478284d30eb54a06211945ca4bf04a401a805501fe00940168e97033a068c73c8d93022a3fd472d80450622) (q (ReplayFast.packedGroup 6 0x3bfc784926d09f90a260a381111cb6043470b81151cf2017c01282891dc608b41198f09061206740d08e971b2649741898f028613044472d810d1c2e017c1448ee304623bc41168ed305e608cc7848147022a39e402a93f30ea61d643ee878b1e0e155c024847b061237622abc3e107b600449494289851237640248309828e044472d810d1c2e00d408a8e7900aa06cc74b819d27423a5c02f8077004a039406e85571e050a260888e5b0512035c74b81b5054a3bf2144c1111cb6045473c8049028e043470b803500aa1ccc14441478222396c0868e1700be01ec03f8165028e3c12088c11100be01fc26f807b06121d6e28d8f048afb0fc4a0583f48917047494543098afa044214bc0830611044608882970aa63a5a243c05f00fe00b4269943b08ba3bfa184c0d5015d0446781811102b2385c0ae8ef1052e3a5c18480ff02890c2602f823f1e1208dc76982311dc601fc01687670f1a0c2477f857327c60bb49cc4309a7320f241e68309076f18842c34111808a017c03b805501fe009401683b71c2e044408985a1090e05043b2875f21024abc01b8d931fbe4efc7694487805a0edc70b81110226168402f807700aa03fc01280e101b6364c6ec8fdf2846096422381410ece1d843c687ad090e3b8c11682331da63c24a258eff0ae60efc0f6c01103d9121e07f8cfb01b637640708d9319ee0edc70b81410eca1f7c3b3878d00be01dc0128fdf04b201ec02a848708d6512c77f84d51e02122c9808ed3242e0bb409d44d5874250b2243c05f00ee4ec21dbc05f00ee0edc24380e101b6364c9d88dd8892b11cca164487876e01142438765006a01542bf90811dfe017c03f802d081a0ffc7848f0107e6172ca2b43b7806a011402f8055005a12543c583b70afe420477f840d1e1208cc11c823f1dc63b4c77881d905e607bc2b79456876f036c6ec80e11b26016c24a878b0fbe0a5c74b805f00ee0094a258eff076e135477143b780be01dc0128fdf04b211ac67b8cfb076e3b4c11c93011e12122c9ff8f00876f017c03b8055004a07643ad81ed1de215cc1db475b85e6485c12c8fde89ab017c11882331de23c243639002892b1d94243c0ff02810ede11f8f08852f011402a80ff005a056c14b8e79023a046c0878e17006a0edc78180e50b4244821dbc2971cf2043c70b815b01fe009424393890ec21d5409783b70eb50a5e07f93890eca1f7c24a8dd9052e3c0c26a805b0f9a1e0c3adc75b1dfd1f3602f8077004a03423c1d4211e0d1356022815b01fe4e243b284d528550a5e022815b01fe4e243b284d50ec242ec02f807f00aa00b4072857f1dfe50346c98297079115fe01c84052101135602f807700aa0094016819d033e385c6c981110226512c05e8eff08c200e478180e509a9125607f93890eca056c022805f00ee0154012802d01ae12540ce819f1c2e364c0888113289602f477f846100723c0c26ac5a12101125607f878280bf125474b805f021e39e426a8f030afe3c1467c80f51b26067c0bc90bd0f9a37640868e5b01fe1e0c26f851a8f07035ca15457fa17a125474b87cd1bb2035c26a8f0300be043472d815b021e39e4022805501fe00b43c18f0124fa3bfc01c840727b61c8c3b287470afd436623583f08f07125474b87cd1bb2035c02f810d1cb6056c022805501fe4a543b293db0f063bfa85ec4951d2e1f346ec80d709aa3c0c02f810d1cb6056c022805501fe104c20f84191e023c1477f929527b61d923e6c4d51e0603bc3e68d931feb1184a1147cd80be043472d84951d2e056c0878e7901ba067c3e681d099f3007c00b8179083e02023e6c7831dfe00e402f810d1cb6125474b815b008a01543bf87810e664f6c1fd8f0502f250523c1c4d51e061d6e016927c89ab125474b805f021a396c089811100aa03fc012802d0b4213446c984d500723bfc3ad80e928951d6e02f84951d2e03940868e5b02b6043c73c80ff1bb21d6c7808e110e791d6e26a80391dfe00b420883c909aa00e477f80ff00aa017c0868e5b092a3a5c01681110226168426884651b251356016805f0222044c2d084951d2e03940868e5b02b613523a8c41501011cf604594028b430fec20683ff1e12168478044d1806603940ad84d08b4333dc67d840508163bfc782926d255a1a222bfd23b028211ac26f83f0892b15547854311a896364a14bc447286109d639e80ae80bf053c02f425d89a63bfc20894350eba1174a338d9280bf097478283111c2e03fc72d827500be3bfc269857d24f1017e13a8e5b00be3c2412e8f050622385c07f857d052e3a5c93c840f0b4215f4022857f092916862be8045006a015407f84191e060394890457f881e00d402a802d28761d74223845d1b263c0c06e92af055e1f7439f87f7015e12ac00685b907bd1256207857d008a015407f802d1e021044a1a875d08ba364c2d08f028783111c2524297804a51441e08f01082209d472d804500be3c2412e8f05081e0c4470b803500aa03fc01686c71de205eca0a80d301d61cbc6318dd921760a5a1e0c2751cb6011402f8f0904ba3c1420783111c2e015407f8025005a0f0494b87610ebe1d54097944b1b264abc781841908ba50ea1e0c40f006a015407f802d00f2034c07880eb055e318c6c98dd90e7e0a5ea1d8083088e02ba13ace5b008a017c784825d1e0a) (ReplayFast.packedGroup 6 0x1ae483785f50bfe411c0c7837b0d4a4b3c98484cd205a0bfc2c3858d083a44ba984c6a5005e0eac951933f05fe4c221e2c1f7078950162c6933f040117be21685ef1052425c40e8f90a28b39cc260853d228a223aa01cdab1d0e500604880c0a7ff41344238850a3ab16fc347860b258e4d3c159889323aa0a3a9e4c2dd27914ff6351836105ba45b41b193c9a792043c7df9255062d4f2616e92d5040601ec11b93c8a7e716bc32753f1857a4b1a9f3c5bf08bd453e875887d1f9e3e4c34a8613229e0d5c33285e520694f8e30b878ea48b067c1cd507b8e4a3e4c92286e48f1f0adc83d9084854f092c2bb85750d961b241a28347080e07ac3c287870f1e1cbc15d839b01ae486c15386390419117e319845ea7bb084c0f044b583e6078221dc6bd02aa0fbc8b3850923fe131c21d44b3896a12ca9edc23f0bad4b1e317860b269e16fc96353d99626280c0c48bc4a7a30adc87fc24321fd1c3638685ff0eb94efe261885ea77709447d9508f857a423a9dac6330c7a2f6a9d8c6150c2e294a9c3c6d30c7a092c1c288290f7a20741ad866b0a4d4bc615c824325e209a297dd2fb0c9d424e313825121254d2e90c934e9f6b090c15c8fb521fe1e7c44451a3a346425442c5345978610bc5c452dd85a24b7296dc5bf276949460ac9250a4af15a492b51e58dbe47927cfc6d31f3d4b4634e92d0a49f05a492751098dbe4422886c05122193e5e2168f96816710140594e11881638428bdc69722f513f630684fc88bf183422f5265820e50aa2f5d05d25b5051e354814689a3041c268414980de05221a8c5eb06a117862f09264a0b71a6c82d533382c64fca39ec0db0e794c7e06f93f0a61f036ca02530188124ffa967c567286d4a560af92948163036c05852c981da4f723a4c0d50e914aae11f92aaa3f7088c8fd51318d5644c21d2c56507493e960798fa49dc7105c7714783882e1e0a95dc421201d4ab620e9406a53f106ca0652178432485a949c60b259d4a460cf93d090e318dc438520b86de482a8ffc6bd23fd485611a9214a47f036c91f523981ce48e28ccc60d233146f630691bc90cb1abc432485782b2215a427c6af109d4a3604793fca51705d49414dcb8086372a944c41126954a0607493b0a4fb0e3498f52798d6a4a7a8c2c6a5230945462089150a00f10448034ff7807e3fda7cfc5631f3e419293bc2bd24b949d615e90e304991d761c48fb285c30b843ae52738346388a41ac693106949b615e8396a4bf05949f3525d86fe434c9fc520384120cd28e4c3712391470618c816d067146c69019034a3531c94373517786de40728b0c38103124c3c1ab513d8f820d6286ccfcd0e0d42f64208596a14f0e0c31e900384961c0443e9035111e1ee41a9865f0dcd3ebe11d90a69f4b08d413d82cc9f0705dc7c143cd87920edc1e647db81ea030a1e1c41f0a3502ce070844d07861f6c0594f83a7b20c1a7bfc04502be1cca77fc2012352080a771c5a307e53b4e2fb84929c2311e42524df581e60a2267dc0d5010611e4a028fa5094933e607a846124f533de11e8fae901f027404d86068f9b111ca1a47838b36120c1f9475d85be00c23adc2d127f24e4c17b47458dbe45da2d0c34121d644dc89845578852113a27ec2bf2246121e81e865288bf0af432743ad88260fca189d23b020e3842188c7470ebe0324005813e861318cc15642f18c164b22144c0911fbd0976359850d2279051e3469160813f094c04f41199bea3e0c23a8f7e822f3e4c822411183d23b4a05fc405074211cca0f408982b24a2202fc3c9286a0ea4246405580be01fc03d808909be1d6c04484df028e044472d810d1c2e00d408a8e7900be01fc02a802d017e045c243943b1e06111c3ae8d9301c2516c39f87450e661f4c02484a521b23c0205fc401017e3c0208bc089022e3c042708f06822f0224016811700be01fc26f83f50422017c03f802d0112137c1fa86bd0af9045e01681111cb6017c03f808909be0fd42c78147021a385c02a80ff046608e411f8ee31da63bc40ec82f324ea04c2044c1470222396c0868e1700be03fc1448f01017e045c7848239047e0c247698ef11e0a0bcc044880f0261022602f81171e1208cc771804705123c041848f05017e051c0888e5b021a385c01a81151cf201fc02a802d04ba0224a1d872f1b26111c85d945a822f017c08b8f05023208dc1d6411982323bfc17881171e0a0a2478080bf028e044472d810d1c2e00d408a8e7900be01fc02a802d1da60c4412e943b088e11946c9945b0e7e1d5c39993f3008e3bc41188ee28623046477f82f1022e3c141448f01017e051c0888e5b021a385c07f93e685e3044472d810d1c2e045473c805f00ee00940d083108233044472d8153022e3c140888e5b021a385c26983b30b5e0a24780805f00fe00b408c857d0cde1b1c77882371da6162c2b98bb68233045c782805f04620eb208bc28906123c0205fc1111cb6045c08c805f00fe00b42d08f03017e3c2420784091e0a3bfc27d928c817f00b40888e5b0232045c2d08f0300b6051c0868e17022a39e402f807700aa03fc0128233047208fc7718ed31de20bcc1848f05090e04c43ac87410f16485c9f1825905e2516c2038d931dfe117c05f430982224d2472d42898222396c02f807b00fe00b467b8cfb051210041fe84031e0a))))) (q (q (q (ReplayFast.packedGroup 6 0x18741344e15870e45b26e1d01f287d367630e8828876308ec16141f583ea0ec41c4930722da367412887151d4e0b8c35c83691c764e6c09593fb1b860d047124dc3a4560b8c0c980d11b8638540e3833d03a608c41a64e15864a0a7c70a4ea7857a2b9a71dc2bd1459373e5738ad5158209745714d9d871236726d8c25105ba0dac1b34d9da60e45b4128871505c61ae49dd8369273649e483793fb0c5617ec77991ed04fe4eb4845900f066a08bc1658215259203ec07b802f07e63674a2882e3066e04549cd81810dbe065c81684cd0d121a2ca1c8ea71c7636c46e74ea7a8422eba6d8c12b03462b9c2dc8db09b3b36747988ea728d13bce9cd8e191de633748978f1128d204ac57385b915c53bce779945102562b9c5718ac104ba40b456a4ea79c4a068c2aa8ea6a8d328b42dc8a28a2db0dac8b65467885e14a283bc63120ed51962dc864ea60f0e249835339895a124a983d3072879110699c844106cd0f162d786a5078951461a089c2a60f4c1c0cb9450a8c7191483753078e2a0b14887871528a20d7493c927d280e3e3c2e6862b1e224c1ca2fcc110b66305a983c5bf260d514638a9450a8a70da42ff86050e2619ec297545186f60b74838c38920e20da2a20c8230ca550fe25e942c87630ec48bb8716a22b433c3f49114a5a7182c969542d885a149aa12c0930179507630585bf252620ac32753fd81e6030a1d4c3a9079d451e319864e876307d41d89146878b18842c283c50b0d07de0fb8030a6d302ac6c95189a3123a5a8e0d40528820f228c4cd93033e39e28a3c2c5070e2a6477e50f78c22090c41682650412078c8e043b187620db438b50df80c61f4c2524fb38b0e162c20883a70c420f22714c6ad0a1a1b3254cc2b7057a2a6a1d8c6f506f507d654c81f50e2a50fa0faca9906fa4eec54c81f5076250fa1f6c05107da00c21d8c37d1f66095c171836327fa0d840c783b11c520b8c8168d2d21f938a616290df21ee1ab48c4854d057a3c121d8c5ff058a0df435e90c31c5240b41d890f78a1a437a714c6bd19ba48ac9ed85a70b520844192834d00de074c01881c707d603421d8c6bd06fa0cdc0a581ad0762387e28d9347228d2a660fa86f5253a2a641b5825106fa49e417186b924fa411c7c78181032e18ac70f8c07182e30445d7842f0d5616cc9b49425053a165a70fc1972736060417185cd0d2243dc2df8e1f285a508270fcae314520af41a0812b1c3e38a498ad1ed211543de5fe8ba7181a0af42dc94249d4317f42974a99858a443c171837d24fa49e47c790f70b9a17fc31583690302065c7508a99180e30445d786170daa12f42178243203e149a750c37b0a9a155498385bf0c161a6c3278f231d4221541c887fb1df215d418084d31c3d4c1e87b8bfd174e2a44a0e8c0ca5a309745f4529d8dea1c5a914c5b11835479630585b1260e20ac8e74807900e21428c4cae91536304c60c85b325a10ec61d8838f07223a7286fcbf517d62b5c5408ef78b7e437a754c5b9181d0ec677b83931d5107d61be81f50e2a1bd429b854d0a6615449dd83b09f6f12f429346a7809a012c0e343b186fa0d8430f86a11f6e0b747fe83630bfe181412b818f25aa00fc8c4867b0d4e1afc35e92f90d22123491483b3267e0ec40358030a3134b5401f82dd058a3ff430285ff0ace1d1486191e5099a0eac1d78585091a16bc94e833f262a0b1454d945123114c5634893150d9e14345408b9b16ce0afc24d8f02a62b21cc411863328a54be6a1a8585244f105c99f4fb78c3e1a841be8361280a51048b283b3244e159c98a8fb31f763edc2ff86a700be48a6162922917ea2f9c5cd8bf1085e4be2914d2290d5a143426b880310ea1b341c78f04a62b159c98a545d81f60b328e8d1d115d1514e826945314ba126c53452f98ac64be42dc862d17ce2a0436a94598c22090c9ff5453857a1952a28cbb1181214ec5fa52f98c5a16e4286825d0d924be4534544da45603427cbc6110156126c7cb544783a6070aa22c3c9267f4cfc2ea8584a887146c0b9817f06655106a02807f083a08042c341f583ea50fe1be8717287b3ecc2ff8f8ea8771aac31685b90b2e44e4365541f8c2209a20fac71706fa507c12881f5032e4cf41b48555267619f40e2801500da110c06841f5a83e0dac0fa54378c4609e42c3858d083a403a0fac2510c461c5c1be927905c61ae4837927d208e06040fa81fb0ce61a2ca1c8563286e301c5d78ae70daa12f421786ab0a4e206c8ba850b0a1a217c5f954399452300c5d68ae3097a10bc095852710361ffc26c850b0a1a217c5f7543786fa188c17187170d7207d40fd868b04a2411c0c0862b24fa50842dc942da85a0af4a12542d8d562b741a086cb10e621042cb8871041243f45f254258d5606041be842f284a4da42cb8209054a0cd419e814b0372422c6ee5369897a4da2a12c37d284a0cd4a15ccdd225d509625e86ab030208242cb9369907a415429341fb8b0e163420e8fa9225e4da20fac1f503f6085419a833d02960d32a10cac117421a7c25e82bd068216e435586cb10e621b441190550c9e1774293541f8e2e0df493c941f032e4cf41bd933b0d4a01cc0388041007e17542c5541f8e2e0df4a03541d848616e430886d5085e4ffaa06c07b046204d418c425d8d22097297cd2f92099501e93c86df05c6) (ReplayFast.packedGroup 6 0x205471482c10ffe221441187a710fa1b449f3845f057a171c2e486530a92083441287390faa1b041df84d6841b51e42a480db104a0aac3c881db04191f46a36946f0c52096422380550d2e1834372887d102e220c3ff8885104612f42938523084e178c218842f0fa20d041a293e708be0af42e386c70ca6135c24c83b3077e11a43ec87ad0a9a15543c687f503e212940728e9d1f4a3a42160c60d0dca220c40a8885104621042dc86ab0b2a4a6432686c90582457a3e8c4470d2e183437288890f96220c40a87ff110a208c714948127ce117c2e386c109ae0efc93b87d0a90338a422386cd0a220af4329947f873a0394a3c547d8b721aac3654a3f948629248e98a3ea8f718842c45479894a51c62a487ab0fe551be02a851d0dc214e2a36c18120e30b8c838542b8b72117a3d2d42b0f4951ae1c4943c94b3294452a91d314b150e61c682c8a8570df493c482d8d4a188c416542184a21d72a0ec40d231d4f861c881a4a7af3ffc09c5375a0aa50fa88bd1170af1467e0c4837480ab467c29b8054a45b06741cc50bd9042425c1bac37f245907d685e887280ab07d41ba8055167e467c2998b7f145e47e4604530782aa0702974c7210ec94b4697491eaa4ef1eac2a451f986fe092c8fc525d8a16217a8fcc1891fc2479e3e08356a33f0dd438b4f0989861a222e7c637108d01561ba87170b9e015429b8533232a1a4455b89c51e122b7a7d4c6911f5146561a09276a13b41543dc8ef18a4e3a162f683569c531a447144e5b8976467a571c63115c533d61dd929280ab173c1ba871703ea0af4742854d0a6e14cc2aa85510dea427416280551e063c1474b850d0a22144c67a91951c2e05b409a8e5b00ea0d2c022814301863bc43af8d93068a4aba8cac055033a068c73c8d9321a702440cd4cf5848e1b5c4f48a1d085a0dfc3198cf4a13b1a4452e89af15163c260c491e69d0b0b6c38b86a30db2189c24e83710a6e14cc41690d3062e0c540fc909d232a4974348818923f216fc7848e8523da4a0a869c82d067e434a967c8171f9e4dd2869d19521a649765b7930717fd434e0c4837f0496434a8fccb7723cf0dfc1ad519593d24c1c512513d8766048426e509d8b9a175c35e807d060d3f860c4943e9f531ab47f04e3f8cca0bda711c0e524c9173e1ba87170dea173a6e7c48b03352aae3cd82688b9f0dd40fa8aab149e0afc38b8dcf155a14dc57d89d9025602ac7d4813b0272173c02a4dcf86ea07d45558a4f057e1c5c36c86a305b614dc57d89d9015614cc2aa8b2d097a388c19f8317062a04840b68dcf1c7e2cd40c081fd038247e49098d929c4712f457d8a4f13b202ac16d82bf1c46373c59a85671c7e06047d4816d0386070419191f91b350c8e1918f829f53385c9fe8d729c7f50fc8f381a89c4702ac090831b03c6098c3ca879b102e1f24a1f819d07392aae1ba87170dea2aaa6e7c69107764a4c88b84dc95c7126c326482b8c6216fc30583bb09364a4c415864c955707d41ba8aab155a27640958341057a2b8c7118ef123da04ea571d367262a385a555c3750e2e189c36c81f50d460dc429b8afb057a20b49838b34905b0b6c8c2907d259e449c9f086bd1f511b6e89e943e88c707fc8db802927ad0dd60fa87150db620b41ba8b3d15ce0d04887925c86eb0dd41c6927d1f1e49e4162910f0c56118c5558b39068216e4778942b1e1120b65718b3d071a20b2571c38d28da20b6162910f06fe0de477e47a58c661e9c411882d1c7e413236dc1f50e2a1b6c84e86d70f4a2b9c1a082d1071a49e460b93f90ac61aac97e87ba8f4b07d438a86db213a0e3493e8f8f24f218ac231c46315c60d048ca44638d5616e41bf824b057a118c19f83411b9e0554199820905521e942cb44638d5616e4348943b0d9649dc104887308c6373a8cad27715c5427659e8aab0d220d04319838d24fa49e45838b3904ba16e4355943b16421b2c104887308c7118c420909c8db71b6ca374f618f4e208c154864f1c7f08248ca46db8e2a1ae41c6927d05b617d47c792790bfa1b6c5d78c1706fe092c5168ef31822173471f8357030206246038fa30a9a5082779c2db0d4a07fc0fd4e3f8f7620543de88410b6644c4438833f205a2fca36dc715071a3e3c315927905b649f435c869106fe092c15e947128ee0d5c0c081890db614c4601946b28711b6e1c68f8f0c5617f493c927d0d721c5436d92cf0b9a3bcc7d1854d0aaa4b440e185bf283a05b47b084d31c7d51de3de8fcf0f4e1f14154839728eb082419f8334a8e31a444fb8a2904ba51ac5084dc38b5e41f225ac2df09690d6e25e863304961b5c307943f1b861984334835aa8df1c5459e946d8d220e3493e82db24f22c1c59c825d164251ae834902d04120cfca1d54698a1a13621adc6d71036208443190970bd20d6a97ec69125f9514620d83c8a8732e845f2825d180550865f98c17182214342d98f60a5a330349688ba6a67312f421785269b8710b46e153078c663a9a25ac24f096910ce2199338851b00fc01d828c99eb184467a8f0510924ffc36387c7072d413e24984271051112e22586528b0f4a8c8278586a59f461483e92cf0756413a8d0c6ad2341434e8698356a36f461483e904f883a0f22798c6a5236d3bce5fe8c0716da18cc15e8ea78776507271dc2fb0352078c8274e258156)) (q (ReplayFast.packedGroup 6 0x1f2c1ba83530cd20a9c1bc82c50f1e14c48cc838d1f1e4fec77e862b056e20a452d842914c91e3e5438a190c361e3a153c6970dce220c3ff824b10fa3f3c1a9866b0f220b5433282cf06ea06049fc88890f96205444287a7219e3f0435c834f0dc20a9c298838d0bea3e3c2ff862b0aaa0714062942324360ac4159820905220a4c19a82ff06ed0a9e12c86b912d22b6c1c685f524f23bcc6008bfb0b66184c153506ba0fa0de2375c6190c7e1baa7e0c6b90d2e1b9c43e8a3f1f9e2214368824b27f20d4c334838d24f21c4c9fd85f10c563f04414861b0c2627044d58ef314413f0621789f49e0f18fc4144e9180aa00441bf8e909d3b11cc2ca4e918d2e183437288890f9621f47e788850f4e0e347c7862b057a0dd490d839b03023f0271dd23b02ce50725fcc18926712eae0ff837896d31b2426792929553091c15f883b248a507a51fcfcf102e12f40c48ef08d87067426c45ad809e01442d645a18c0a0a4217dc62d28c9004600880550d2e1b4436182fb1496186c89188850f361ae44ea838d27f62c142d08b29056e090c712853115ed16862179279166e158c80642fb8d2e1b444ea86e7110a220c42087ff0f62205435c838d1f1e49e42f8862b166e158c3558a3f15520d0409585a125fa1b2c17d8b310cd616bc0f184dd0766162251fcb370d563bcc16d8b31226216cc19f92030b2d1b0e00880550d8624443708a3f06f651aa51fc38924f20b748e58883102a1b8451f8c01287a501c5fd91310b660cfc7d4902d17c528fe1c4927905ba472c43e88171106205437084bd24fa41c4a1e8181280e149c2178bab174a44c42d9833f1f5240b45cb4913868238a240cc2b714711e9615b8a868d87004402a8389122245b412886970dce220c43e88870f62205440b87770d8645b471487a50d720b8c83893fb030247b4845833702aa2f8c99c8b968d870d0435c82e327f60da40c086c28f4b45b412886b905c64fec1b4818120de17c436187a514324ce44fa47a5825638ea361cadb26722afa2b2c3bb09b90b061218e2480230154306801105820d0436185650dda14c44118aa50f4a4f9c22f8dc31649159630685650ddb221437445658d8614c41a08565104650ac37093e7071249e440c45658aca221496245658a62208c2b246c38c1a1b0c37688851046183415e863308be194c2dc86b9071a49e49fd8af509362c0a3d2c6b9148a208ca158b270c821e92361c60d0dda22143618911832e41c2361c8230c1a50ac41182bd0c66194c1c4927916d2126c35c93fb17391596a15838922da49e456c42d9871245b2160c01100aa0b042b286c30a621a5c522912305b2220c1be881528fa49e459346c38aca14c434b92c5110a220c411881527ce117ca3e8b250b5e2c9c83e9279154a0df493a45658c1a1a5c2b286c30dd222144418823102a51f4298837d24f21b849f38819a87a501c5fc45658aca14c41be916d24f21a5c9628883111220543e58e2928fa2f8415e82e320e250bc1ce819303960554816944d038d0b66891881925bd0b06008805505821a5c16c8e2928fa1b0c1be9279164e2c743e8c4c30a9a217a361c2bd0d2e183487186e48583183434b86e91106222440a87cb28fa1b0c936837d05811b0e34b860d0dd2220c40a947d1c522214411856506fa49e415e86330ca6126c35c906f27f617f45ce906b1729159630686e911121f2c93642d98c1a1a5c8b8886c858349e45b4891312224cea0edd0c103a1004602a946f058200440ed4275810a03740cf8274820b03842e390de80230d1c1a283410d2e12f430686e511061ffc3c8844710fa205c44288230f4e1b449f3845f057a18cc08285af0b8e16e436386c30ca6149c26b84d90766040c008820d965e46ac55341db8582076ca3782c500aa1a5c30686e5088e083415e8883102a51f471486e105b20de478342d9830218cc306888510460af4329845f0b8e16bc44487cb0f4e1e6c2b2847905b22c741c682c903960e722b2c2bd147e51e412180e1283d0b06a37805505821a5c25e860d0dca111c43e8817020a51b429341058c6612f42f6810485830154223946d04190926081812c841b18cc34b860d0dca21f440b84bd0a4e148c2f685e7086210bc10641dba8de01543e882c103b60d1c1a283410d2e12f430686e510fa2214411888328561ffc3c887a70da24f9c22f82bd0c6616bc2e386c70d86194c26c81030fea004635a85af0c8216a4104863324f20b641be804301b60924398856500221cdc39c47f5965e41f455342fd8206058417e4791806a00e426e42c180aa1a5c30686e511062054714887d110a208c0ed942b030222243e588170ffe1e9c9f3845f057a18cc2d785c70ca61fd43c882c10ab611e416c943916391fd622384bd0d2e421c29084310fea0e74072819d094a13743fb87d5077d1fd64e489d323a627323c8c629058211ac23c82d9163a2cbc0aa885f0a0219cc803858485b3190435a92790b520df48f042c1888e51fa0edc6970c1a1b9443e8817097a149c29185ed0bc6179c218842f058212f422386970c1a1b9443e88170a4e17b42f181058bce10c421783410d2e183437288830ffe221441187a710fa1b449f3845f057a171c36386c30ca6135c26c8739077e04143d687d705b21fd40ed84a501b60aaa160c447041b1a5c30686e51106) (q (ReplayFast.packedGroup 6 0x4552387c6fd0d6e0e34387955f80222c42aaec62b0c7a4b5c59d555b804e00ac0cd555987de4be2409c2191025555e13f8df4aaab1a24245852b0335106e20d8041009603b47d755539e4a38842698f16aaa33b0c76484d31c1d456e89885b322b5553e1c98f32aa9b13e4247554b81e60b32aa4d01707764b423dac7b510ee38a2aa3c0c12802095c1b34137804a01d409b55458e421dbc0c55543898214ec84850c5a18a4a42916d22d05ed55062168828a49f493c1cc54eb8ace53aa2e7c6d50b9d54fe1c5933a877f10241df53f187064fc2708c0db1c2105260338148a2d31ac48b451b98d3646e2a6ec6af29b94b7e30192dea02f1a6c80b53dd85ca4f728e7c617239d424e1b79092a557012c955512f884644ba95ec047257945d634991748b4f16bc2d985a718311ece30b91cf03d21ecaa9ec12b0eb517a640d882110c6425c2f48358aa6301f4a98553ba2961152a9cc049008a13c2a9bc4bd09762f9aa9ac61f0b0d54ce5be85bf16e94c6e261843d2636152c8b3553180ea12daa97c3b30b5e447aa96c4990abd49c60809270aa571ee4a94c24b06a541de3079076aa47548c5435527935e47244e255259516472456f550d8d765432a91d1c915b5500e0559402aa4341f45fe551f8c5e19326cec63b1b3941ee436907b10d5431e0af90c68f1f18643c7551d8ac21854a8dc6d70c7a54661258828aa17060492d53118d1e4c42892d1250e0d4caea85853f265546bea85853f235d472631391c8aa2f425c44b87bf0e52130429e87072a2b178c29455138b7221c2a88c6670a4d543e0c4942caa1b0fbc2844abf8c762afaa85c63b0a7e1c1a8b4c63b0a821c1a13ed1690f7d09be137827d0c0d5426285855eaa0f16e442745858d2216120fbc6a503ed541681590eaa9ff007ca7f55038f6e0d4a966c69107764b32757c6911d5d540630686e4a9ff019c09b54fd85ba0c6c08792d4a6eb4dd444754fb8f9e004aa7cc24b29c153de84a8352a59b16fc9669292a9eb4e6c09c82eb06c53ff61b68ffd0bf24cc26cec4291b3944a63489128a9e716e42ca50798d5241e2a78c63d29df212c7e68e72a9db1a8c1b691b4901f203c0cd51a78daa1bfc44891a7111d53ae2b485cd1ac153a671c939b1d0d430635e90c08b0b12ec2c254e781225122a72d1070a094e4e9c982f8a15f1ab48575263870a18f41259262a15f1a4425d850d0e7242baa71cfcd0a45409e26c90270a412da62df85610d521b4c34888931122433c40a8b6910c5538631f8429108d3c1e2178f06a9bf17fc14952ff9f263f3c97f54dd8c6a1662a6dd0550e4a46068c08fb6a9b30d8410a54d7a01a2212a6ac8872325428e85186e6a2b31ab428684bb1012205427691591f514b2611792c8a9a73e4ca5f526f85ca49baa68cf531eae1b1c79754cfa4461512a66d3f70f29532630e83812991532e1a0924ca993091ca6041f78b0e07daa63cf930f29531635494bea98700fc01e831aa98318ec2149266a97f0e0c9234f9f8c6a3e7aa5ed1250e0552ee3948895206952e6060940104ae411aa5bc0ab155552d60c0943ea967224c3cd9244a96350d42835053a0a63f5a89ec623227952be31e93f70f2a4912a56d34f21de33d28a4c53d229152ae16b82d50e321e140f550878a7e421a8d3c86320aa469a336c6d30cd9423679c82bf211a3c92430c6d70f7221828aec53d22b952a631e8700a94f1b0c1cd54a5a94a223c92354a58f720dd2a51c62f0c1a4552a50d04b0b314bf61c086a90da60d0416885e125fa1eeca50466d8bc219b443190972943224497f45e18bd21782a4fc5b3226244e4432549d857a3c4a995d32b111d526e0e381c3012e0342a4cc6a9236318f41c191b0a92f3d4c7a284d31c7152562818501098a0fcaa49d2810381524611782c28b9f158c21785ce9c4f1434713548f8b72523615e9298a9171adc387545387121c3a02ac05506d13fee1c5819728a5201625d850d100921867e088609c7f04f47fd48058d220d0409584d9100a200c3da88751c7d3fee19f8ffa84c304040ac8260a9130c547c1831a9b9f203c6e75487871a40b271fce3f0d9945e61b79178a90b1e7c4105483951e16cc54a5147857a451a7a6c6f51e99520620d83d0a8ff187c2c65479857a18cc3294587808200fc2c641f783ee161aa34c6910776446467a505b897a416a757c4bb28d136266c48eb1089a3aba17ec19d05f951be8e5887d1f9e51960c08374a89b0dfc7e086eaa34312ec8d0543d84a23002555c61b22460adc1218aab110950e60a984c7023d4bce80b83bb25e547162b191c48b0b14347d4858509ad4a8e35f90b8a27b07fc951913d1e6150763da88889cfb0e5473e54078e364ce296fc67905c60e1c82381932186063c82452758d7e44220b8c171211549b638d943ea48b090c15b8e248a27144428993a0a407038c11493a0a3c33f3c7e051998c021a228b8c38726750156128837a8023015437080110e2d457e25e81890a4d430632185a69f8317a4334835286cb0da41b282dd06f50efe2b983be9f1f10343994ef38776155a748c12b11e530060cb904691ef23dc1c388f326762b7a2c2c5af0766161238dc181208d0a9e06d84a50e361fca008c05500223a441bf82a68f1f10a441442a79f821ae41a786970da21b8412586e7110a21f4444879b1f9e) (ReplayFast.packedGroup 6 0x33d45d7830d0d521c0c84a8892a65340f418685610d462d6c5c686150852546a5b4d03d0d462c54186851d0d162da28bed4d310f940f6354917c96d32cf459590790b7e2da481e8893112219ac86787ff25e614c457c52d1a7e22df2921c6730cde13fa277c50d097613ba90cc6a920f24864988523787021c0a2f2c3810bc9477e079927a9f333e6439491dea31f0384855515d8302109c7db4bcb97960c322f2c7050e061794921512384963c1a2b2c4bd0ac943b6339866f0a1142861dd92d123714256214951c9f1b17347c64ea1a1d60c3274ec6b122b92f2e1c0868b246d2dd64479055210d2c3e25e932892ff2bd48804943a75a03ec25b45c1857a18cc368860b0ac20dfc12590eb110a21f444487a7104620a47e787cb2052486ca3c914706ea0e5c1cd821f01b611c42e0923b02ce463a2e7ce9d0c990c3618686a516ea1a2c337897f17962c3c4a18bc127be2f441c482d914de090c22185ce92870c343528bcb161e25fc4a189412a7e2f441c18b750d161aa431e9154979725fc18686a516ea1a2c5e590ed17a12f2e18686a5049625fc5ba868b1d422f0493e838d0b9f2e1c372887d0b9e49e45e54ea1a12a06043398ea125ad42565ba897f1db70dd484a86e892ff1a941868b750c1a2f32186c97f10fa3e4ca62830c981f0824850497f96ea1a2c373497b882e08e42eb430d981e4b641868b750d4a0e1c59a946f16ea092c352830d06fa1b44345867312f6186482f950310fa19a4a708ba924b62ffc8fc8a2492f72dd4352830d06fa1a2c3398b7712f62ffc21b852e92f71b9c43e8a3f144913c6a1f901120bd0c3689186a5166a28945ba91cb1106092c43e8fcf101225ec4bf86a305da19d4339866f00220dd41bf81810312061c79f835317fe0c0c18683790cd6199492d8337205a3ccc76d8259175204f45f58345295614341eb84f0a2472dd4352868b22da0044a478303061e2a4c89188850c362aac4118a93056e289460982c5228e38842d781a32222153c751548f95260adc1628f0a981f303c9efc6a916ea45f634591b0911718f412583851116472a607c68b265e1a946078b7522fa304a992c3e90a1145f631c948ea05740b48be885e9f8b0e0471fd03517d340ac8e54ba78d5618342dc932489df1a2c3378809102a13bc71f86cc96eb1a9435193df182a2dd45998381294e473444888090ffe288c5e786a90d1619cc3378fc524c63f1c5fe866b030214bc92d85fd174e558442f8be90a1a456427683d918195586285854d0a9e1b0c76554a78d461a945118b7516664f7c60a8381179e1aa434586732aca2fa442f850b0c7a092c931870124d619ac60887fd2ac20af4a5355658d461a945118b7516664f7c60a83810d5219cc40f854117fa2e9c92d81812abb5574a5f55618d461a945ba8b3327be3054aafc381269e55767d88374a90f18ec29f86fe96eb1a9435193df182a1aa451194bf11261e6ca438bfd032e14c46d88b75248a2a42a43c6a50d464f7c60a86a9297e224440a880907062f3c33a866f097a4cac5d3948717d214f48d08e29027a0cfc1c38336a90f19d43398387205a055487e830306925434a6c50d98a7a43644254901885e24029efc6a30d4a2f3c997c6fd2497004494d50a1867e0ce282dd2191f51045e08b886aa07b1aa4925907896772f342d98bd296732214411845e966f2f6435186a5179e16fc305866f27f62e34318868b0cea49e45ea86ab057a451c97d8855067e20fc438948717792cbe5958b151666416c57c4b279fae4bb48dc4b1d891a2c4620a83f496070af483b4af5a07a51e2524c341072d274e21093de804f009c588420d86821a4c3654027841a009c29b8af4920318ec8a2470f8c5e4512013c027163a12ec106850d0d221c3c26b83b307762cbc30f86a1223e16142d7887310462cdc30791468e1f08343878533164d1c3e3fe8817004e2c747eb95430a7a1c3c58148ff857e41da387d27d1675083659c870f041a557a387c20d25362cea1dcc53b214108361068af51622417c43e8f93004e2c7435894be841b274c5888027163a1ac459b850d0d2e12ec30686e511061ffc40a84d909ae3ea4988812b076616bc106402787722c9c58880270e1e2cec29f955d210e1ca444a87f58d521bfa1dcd32f277d009e0138b0285cb1c14446888e804f49f459d8b11004e14dcab04027804e0df493e8b3b15ea2cdc307934f27e2224c41187f4804f055435f802705ca41a2013c1550d7e009c118902d05cb1a1c9978502804f240447f815520ba085417281df1492406c28080270a2e0ee2013c1550056009c0cd81c294931afc0aa8337067e240447f927d16760f8c1dc81c7019a02040bf85030d521a0443c94bf0912292444986270c46208c59c8b3727ce2cba1dcc6bf02aa0cdc0bd83b8aac31aa434891b116714cbe59b854d2aca2bd4307854f0a2e142caae95610e1e14cc59d932f164d559659b853716721834ab0532f962212f4354869115ea559499783bb165e187c350933ea65f1aa43488ec309ae1ff44018f9310ea4cbc81a556596220ecc26b94d30ff943de3549052954f4efc29c47f58e1e2cecab08b37165e1a8435482bd070652fc8a38893112e16bc3cd87a70f960e5c19f8341154e1fd435f82db21ee2922ab1c3e3091d55863878b3b167255741c186a90d1a)))) (q (q (ReplayFast.packedGroup 6 0x1c94187860b10e60ed64119146861f43ac60e42b1861a16fc0c8830f076a2dfc2d98c1917b616bc5b48bf523a60ac45d8426784860adc13343b587a20ed4186830f0c261b442df85af03221584352866f17b6302400890eb110a21f440b84db0b4e16a422a92891fee0b1454c84be89b7190c5d8842f2672448c8068181167e36c454d44bf9e2e15cc76a4455861a0c3c2df819117b60ed460490eb10fa205c309867108aa2cfc76d8189145d11566d8915d20710536339866f0a32053428143d1861a16cc2df819118310ed60c8830d0b7e19cc18784370c2614bc0c081971db62cfa1d4c6ad22810c3e0c886a3061a16fc60e430381da5242158c429061a0eec223861303221a9433990eb10562da44428883219e1fa43ff84551de60384181928907520f3c1e88e4905610c0e18691b9006e405c2e285c3032200441dd82ed0d163d14181830f1e6a390c97983470d8e12fc7bc854f1d86068c46491128563490c5fa419580221c2a0c8c6a9061a1fe443783b50a8218ec0c8819507021aa481a8891102a224c3d384db0ce614bc2138531061a1a8c34586750cde1c7492e93bf02aa1b342a781c1067e031419c820904960ac238ed51d16c9065633984db076a064429786050a821a8c6008b210d46136c33985310a5e18146008af90e3a1aa4186925d259a2cf20c8c4db0ce60ed429885410d520c342b086a30d16065c0c8819510022be459086150852497480d886907a6213c0134869920a406c1f6821307063e8425a8a4c90031aa431d8381206a223c3dc94648ff3136c35186730ff2200481e8875032e261c5b28b4d15f24c6c1c0886916f5261e29884da90eb496c29784371699200638e86a9061a1a2c43a880111bf45f482f487587761aa431785bf25263a9c41790cf1f2621cc81a838f0d9520063fc8383061a136c38e86a3123a2fcc5d7931b182d1fe638e830d0a1a20041c088df0ff20c3438e850d10020e0446f84db0a621a8c43a8b7c91bf1aa44c3487590020e0426d86730a620c3434588df1696542c8a7480189b619cc38e85310d520c34351868b100221d40cb925b169a237c5a5487595f2237c57b48018a1a2cbc9668baf26162cf23fcc71d09761434354830d0d1618541dd911b09ae170c2e288010ffa200c86787e91f261fe443a91b9206a54e471480370bc60d1c22a918f089d247648e906490d30c342d986a90d1619cc337886896d31434597c3bb20be454c8bd4987a6964c4226dc9871796136a4c3c4db130e2da435183b50a7a1c7431e84bd0d520c342b08385206a224c4478bf30c162cbca8d4b69930e136c339925d16d218f41da853f0d460e04354830d206a224440a9311175d213e354884e96d3261c0aa90ed07a619cc92e84db061a1a8c345950d0d5218f45b4824b22c228a25b4c5b326052cbe28f909c91bf184c2df90eb0b5718bc3548885110621f441188151f26193c365838f269d136e186863d11be136c1c185aa89b7261c1da853d0d5252fc4488815061a4fc435184db17e5261e18686a327e2301a46fc3b50d521a8c46f903d165652fc29e8891164220546ce48df8c7a0c341be85ab19e9213e2d9913b109d21bea8294be90d3487c83283d3112213fc40a91568e3b0c34351903d165d1c661c191548b571aa4a829034876b1aa41da84ef8c7a1bfa26dc3871b390ed6186950516d2237c35486a309de1c6426d863d04960ed4286853110de2f921dac66f0d460c345b484ef0702473444886a9102a18f43ff88930f4e1bf434586750d921b342d785c30b8a0cfc1a383b5041216ac19c871726923cea26dc6a909de0e048e68891102a1ffc44987a716d20c3434586750ce619bc0aa925d0d921b342e185c5067e0d1c19c863d04120ed61c088692052010c15d8fc724c60424045866b05aa0ed401a803909b50ed6397871d076a135a38cd02b09de0e048e68891102a1ffc44987a716d2237c354830d0d460bb434586750ce619bc4c38985212a2fbc0aa925d0d921b342e185c5067e0d1c31e83390496082415482b1057642043918fc724c61d640c08109011619ac16a930d0e32300c1da9161025a136a84ac6a3205626144c384ef0702473444888151012224c3d38b690d521b4c18685610d1619d433784bb1f5238a48d0886302d6170c2e2833f027a0b5c31e8339027e092c104876505520aec840502b89de0e048e68891102a2da446f86a9061a1a8c34586730b6618d43648fa924ba14c45f2824b10df458450844ef96d21aa435186750cde0e0c8e68891102a33d41c3916d09de367453f886f28ea21e26cec68b0cea19cc8154cf5861a1a8c9f88b3c96d30c343518b2fa7e22f6248ed0ef2251237e81e86a90da60c343518673165e2da40cb8db124b618f437f8893212a237c67a891d123645c267ac6a90c7a1bfc44990cf0ac233d46ce48df832e36c446e88df22e1367636982431b3a2eba84ac56116b64ec453a920717192da63518538965f40f418686a50d4619cc5b4909525a22be45958b2f2292142c42f8b20a5a31a8c81e830d16d242541c092d10d521c0c44990cf19ea52f4603509596d240f4354830d0ac21a8c5ad8b15178e185421683810e06546c4494b698d5219cc5b483810e06223c3dc909528ca496a84ad0950d4640f4968830ca12b1aa438188932652433c81e830d0d46) (ReplayFast.packedGroup 6 0x1afc86188cf032246d4a76830125be49d482387a104121d140c991070426028c0eb8181098e12e48b6833f09be0d3c7e3888510fa1e9c40b83c5140e28744d7869709e24ce412182b7155618e43a482aa878b3f1c43e88171106205417684b300222f2434686ab226250b43658bd1078a2d72259cfc7110e1ddc43e88170a72111c2598e6f0e6e39340d28e4b14e207344128fbb8ec6050a737ce6d1f7639ba7e3d1cb106229da7ddc88510fa210440b8a71104e1f8431c8fbb094611cc2ccc6ab0b313eee15e82c51cb929c62a4854508de149a39bc6d10202056442b87670ec21cdc3aa813123961a5c8e288828147060425c916d14e2028c43e4a7194e2472c7dd8c1a94e329c44188bd4814745b440b80a318364cbc5ea40a381462f0c5eb852708864d12051c69721b6205c26f801129162a5c6028a2b056e090c55591bb1f6e4ce405380a30a92178c413936305553eee008948a8f4343f41c3906704621e841a648658e2e157a3d0d0fd03220e1c8b69067067e08243d088649f4f155429c81c70c521224964928105213b763b281429da72b3c5eb8a7717b647945e84a959e423b7412f8db884ab095410a405580aa0d8a53ac5f11da523466228c7d0346331a467c38720ce0cfc468801921fa08c410a927905c601bc1a6916d119e01b41d8819129860db40c0803d04124c4c43287a112da231c4cb8011056e1a44a6d8aab1c421f1c46cc1a307391e8631e8383056e1e8486848cf929e493446748d1803243f41c3906704620b8c0aa8369042a18140e1806d002a072406883ef22ce15642804865870e419c19f90fd041221947dd85fb25be4b5c46c88e090cb21941c39067067e43f410486bf05c6430c53a80112916238493a88d1208d29d653b92790f5229c45398a750d1a50ea468c193070e419c19f90fd04121afc17190c30d220044a4588e1220e084c54b943b1535219687e838720ce08c417186a910ca01bc467834d0d22530c1b691b111b9219646886a909720e1c833833f21fa082435f82e32186055493a90470302064c883821303ba2194a5f405f883a017a432c893111e210482a8a9514e250b4a4f886514a629bc2d783b6952b224440a889310821aa434886cd0d96142c2d7850107a63ecca6e8a8d05b22a52468c38720ce0cfc87e82090d7e0b8c861931311a229b493a8691208e064c8838213150a50ec54348d98ad2159c96f88d3293e23627c0c4c122e52dd65ba94869efb37cc23d8f7c974f1a345d34df79f123e0423a8df68feb18ec3fa46b58c821ad42d64fa180ce01ac28d4f3b885e45122d5c60d0d1a16ac3744f31a326507417c4f098c360e0c90492469e0b01340288508926324c449780309d430b6c0c88379062d3a160958eae9c931a5c8d84da18c322d626cec01117b133d637e80111715303e0088b1297970e4c79f447f88263fe425b847f0c0d1d46028875084fb02ac13e883a96fb0e0496e48018c7a20025bdc6b12a2d2cde34f91f4965f0cd40dd8338949b068c6d049878982519a4a6c41307e918de359863692531b748cc852e924b12ec358866c90eb10fc067849690df0e0429e86b10982062429495171d0921a60c4917e909f0e34a4548138dae1b94442887d23c2448a3dbc5610c26416487545db8f6e0d6222bc6670cb6198433485da88a3115c2ee84508ba715a42b385d290033f74400865f24c1200681a86591fb9179630a916e85d31ca444a8821212e179212ac2e904aa0da23fccf93102e130429e95151ce518de31b90248e3b130429e86b11f4d1b3e34f812b05f11a9609c939b24091a8e7c990368d170dac6d882dd1e624eac89345c3812200c22e0c6dd1e11169e0e18097038d13b60c8803f007a0c6226dc19129110f76116940c876b1bd478242b189da41fc1ee92a1027d0646158932f03210b6630585bf05b10c3e0238812861b208c9f342b1861a0c3c30982b1076a2c4c2d386e8876b0ed4187830d0c261ba42d38bc5061e0c3430986e910fa169c26d85610a6212fc5ac45a7910a208c18793e706190ed626d830f061a0ac434583b50c7e2c4c2df948c876b184c3688561076a1ba226dc2b10322136c93e8afc89b70c3c0c8830d24fa249449485c117150c3e3518191071a2cda16cc2bd0c664bea158c1910d460c3c26d819105b20ac4187868b0a62280c5ac94b714e50ac6351830f03220ac426dc94b129a54fa187c4db061e0644186866f0c261b442b08bc521d62214221838b171645b4217900d14e5136e3518bd9061f064418685610d46182c2df863305622f1c36a82d914ea090c9ff842f24fa2e32158c633061a16fc345948c83230644187830d05621a8c5ee90eb110a208c22f8bda897f1b5ca7c425b8aee096c32744558be212321e8c6ab26410ed68918884861f0c3425f83d10562064418783b517e90c3e18684bf0c260ac40c886a30d1619cc92e84db061e11543648b3f0cca092c1bf94f70dd10c3e4368725061d136e158830d097e0ed630984db076a221226dcea1097f0f441588191061a1a8c34586750ce619bc60e8bf70c1612fc5a0925d02aa18cc125914706fe0af442a8851102a436c3678c0f055112fe18686a30322307430583d117ee0ac425f8855228d12fe158881508ab1a2c33a86730cde49740aa8387238e1b3a1e8c30d0d4606441588fa910da)) (q (ReplayFast.packedGroup 6 0x154c65d4fe583ae08c40d18cf9187113c60eb84f11872144eaab8d1a89e308c48bd90bb1fca144c62c808309e202b2289cfe50a26075c8bd87550096025c0d78cbb02c24a14096825901fe43548244fe59fca075a289c1d70a263f9606e80d5197606bc62c451385da4d646698231212a34e4112917b21763f94056800b211645bc8bd8755006a055c0bf817b025e34d42898cba9fcb08c4278c2591fc9075e8899067197645ec85d8ca309e230e40d0917f19fa040c3aa812d00ae075c9e75113a2f642ec65184f1187206848bf911319f945fe06f91b5279d444e8338cbb05da05ec8455067994613c461c823122f642ec9488259236a33f47f2c23b28b913c6651810322de08c48bd8755199632ec9bc8161025a0bb49ac8cd31fca13c411290951a713f9611885690ad60fec02d90951a72438c201917f1a621d941f9874d08d6121491d8c589997154c11844f1846203d468d84f120ce33f2278c035197605840718733276508c609086830d0a15b42b5823119d63f9467e91bd19760e4c694829f18b2012c8df84f10076023c889803089e346fc8de823119d63f9467e821b008e332c01a8c39236a13c28dfcfe519fa08c467591bd19760e4c694829f037a31628dec5551a7546d62b3856d04b2097c92a8cd283af09640eb4fe59fca32ec07b914984760b2a7f2cfe5187208c4675918f008e332c01a81612292068c669821927413f9611d80f31fca346a8ccc1a303a1463e69980e701b6038467e8c59187202ec68d423184624172665c3fb199545fe64485690ad60fec66590951a72100c69883f509be215a8a0c3fb0cf21a1433f85690ce234d4200937d2281332e2b385692266332a8bdd17b064234a433c85fb0e260e0c116517b8ec245ea8bec4df0ad215ac27284eb1a6a2c44698517ba46232228b9c047043e1cba8b7c047008a33ac1928c888de7082419f86f2a2cf16cc69c50e387f6438c201915da03634c28abc6850ce22f3c18b9258a2a7038c06c838f197634a40db8c588177023c05d514fa7464d6463882ed034605840965149979e346a8a0d10d1a6144ee1ca8cbaa25f035c0718c5484af08cc12b512989da23ca891c03d0ada15ac04b810f0061444e0df811ea1fb159c2b58537079d43b68768cbca1df43bc207840d1a9143be91a8d54a1db32cc2c98cc499e333c46b050e38812103c69a4cf199e2164c6a343678c061a142b3856d0ce24f241b350db86024d9a670cd611a7615cc6704193831e064c82450c5884641fa859c16d1d21425611f8256a0ff08f42e9506784fe0ec263ed37118f941666138cb504be32c281ec29f196540e60088bc8a05708bc82e502584660852666c223044e333280dc5690ad613ec1fa4ff9a1c643aa748c5690ada4d4c9344d17a45230522cbc6b30b2d29c6067849287db34fc698844d187508b61f685671a2e00445e883ed1a2e1c5c24e801114e208b419f85690c161a3c7488bd70c5a1aac97d422d8ace15a42e6822c9a0f3384683825f18893f7633c86830d0a19fc33881b50362442a7d3c62d264d3aa62b3856b28ad34be0088bdc845b0fb41168d1794e253aa116c3ed045a345c2df8d2f1a060044748c2bf14ed34be11682c49a2f159c0088bd094e316fc2b385691d511cde3258d0684ab2efc5c7853b179108b624e822d21660fb438b82550e6e043401e8d1714e23a446928cc704fe0e4469781bf03764412748c1ad0366441413f8d2494e3345c9ab8d07036a0e3c69747378ad215b49349353057a341a12ac6850ce20c642b385691ac2338468b8c7d05e60952116c6790d0a159c11690050672053c2b68567045a081c80292590e6e0a143798e6e8e6f00fc8598567045a19e4342900506720cd439b81bf22091cde3428679165d08b601f90b30d0a159c2b6867114e20c5c1168235242a080c39b810d2752441433c86850ad215b410a8b2e8e6f180c2f985690ada1cda116ce910de608b482e4e9194e239be9e68cb894e329c45e7c5670ada09e411a820294e34a74538935720ba1bce33c86850de529c611686790d0a0ce419a81b526ad1e8666293cb19691cde7f9926887db4ddc2cc8567182615a41f68c188de70cd40da83388b3300445ed44f1997630e465180dd02c24312259c11527850fb62d98d60878b3a4446342d9a3a22f6a12bc4210ba5095657085b315c907ee5758a3102562f720fac5d5225e10842af41d781ee0ec20a6c60d0dc5028e87e838720ce08c40aa86bf05c6430c46780a302fe07ec0c9818f03ae53640bd834b00fa4b7c98986df10be05340e392210a025254262927503ba07d424292f50de63e9c1bd41fb870e419c0bb817f119e43f411886bf05c6430c0aa836904aa50e412b81d683eb0fcc24481c683af1afc10983ed29c9028e46792df21fa0e1c8338231067e082435f82e321864c4c1a68191236a53b417f874524ea411c0c9910704261e8405181d703221afc0fa82d90bea07ea16ccbdd0d2250ec60e41f585b2522c60a86390d5616cc0fa913085b300445e786ab0d1e0b646ce41d78d7e0e1c171931321fa08248338231069a233c86194ed25be06443a291b524ea411c0c9910704261e8405182ff22da0cfc0aa81d725ae17d431581fb237a1ba44428883108220542cc83d30a02142c34691be83af0e1c0aa82e3262643f48338231069a) (q (ReplayFast.packedGroup 6 0x1804341935f021e1194061849d13ee155429784ff0e1627bc4f68f8104591746005800307a618042fd80c50932124433c86830ace15ac1e7935f13d6111c27f89ed0a1a1d2461f45b58976137208accb70d8e3312005c00b018a000c2fd86010a264d7c9cb85b7092217442da816d0a0a001408a45c39ac21cdc6a845b5800603142db85b50ba218049cb85fb0922170c001939726be1d0c0d08c3f187a1bcc620474380064e5c9af8c7518f231dc379c4750b6117462db935f0cf21a0c27f45c39876068463945b78ace4a222dac003272e329c0628ca508ea32943008003272e17ec248935f195219e434184ff195616c627081148a274ee4001400b8a26002a2bac3850459144e06280030bf618042b493970926401c2898005800a352c23a8d428a27000c9af8569200e1a0c33c84ff035a141408ac00321fa0452282d3550a0a13842728c8a8a0b35042758c8e822b159c2b48b93172a2e6430986950dca221486785b30ae9002e0058043018a000c33c85fb0c021a0c2b385691986319c01a9397092632fc80380db08f232f47f8935f198213fc0b284e117262e542af8cb90dea2e64309869521d6221486785750b6216dc855410f8ace15ac04884652316512a007c04d022a07aa005c003000f043c9b5807d0269001623c847b1a7d000e005800318e214146519417000a05b48a04005800a144c6994005800631c42828ca3282e003c69d8007000631c41188c591a6e11e42fd84990c02124c69a810f000a072c33c86830ace15a409e8503172624ac5ca81c70b6a4d441be85151872004448e8cfa8b6b20343af81428a0b000c638816d0a09144e2a88d3a8a0b34dc2828d35191245f40838d3b0aa234cc20590c700221bf494e8d1a801f000c0078c708a0b153469d44f18cf21a0c02680510a090fee02591a487eb0a441bd43038be619c486d86fa84bf0bb43f34257a6da3f7a118c04b2245075e2b4856b1299003e0ad800782da3222002cd37000631c401e85fb0c0215a42b584df22fa13846448d31009a0fe453890488007075c686800319fa46f489d4003800a000c0038c390346002e8de8cba800f075c68680070de6095a003c0050006144c9bc400583ae34340908227044633f48ab8cd28007001c69981d71a1a058c0018c890202002c61c800f025a00140738e9119f9003e0eb8d0d0ace15b417682f319a6346c14282068017000c6448101000e34cc0eb8d0d02c6159c0708005025a0bb4179938b19a5001608080451a66075c6868163006a15a42b587530eb21d7c84083fb07fe34c4a3983f48007001c69981d71a1a058c09080350d0a15a4338823100061d64181800518b2010c39787870016334c18c82f3025a003c0f789bf26ee459a0f5c56d0ad600ec2e1400b800e34cc18180350462075c6868163000a3164021872f2176000c3ac804d0242159c2b6856b007e455c67e825f05da04b407f800b020600c46518091187202b412c8ff703d5097e0eb812122ae33f42b3900503d70a7c6754005800e34cc18180030eb208c402681d71a1a058c01a85670ada13c467e800519a600fc2598ca3020604b4176900526e6081c68d8ceb1a7209641429173187242ec3a1400580061d642788cfd000e34cc1818231009a075c6868163006a0bcc999812d1946001400784b30e5e00ec3c38c3904be07aa278c1d71a1a04848ab8cd3266606e4651430381b6039462c81b31975000e003918f0005095e8158cea8007001c699823103ae34340b180352102011c675800300fe4172001c035000e34cc11881d71a1a058c840804318b2012469880030e821f842b4856b07e611ac25484a5088e095c05694231871095e0218c59008e33ac12c82bf060633f2118c3fb08160ffc8ae8d34800f075c68681210d0a19c4003831922ae33f41ca9066800f075c686800719764e0c2788ca30206075c68681630ba204b43ac878b0242455c66985690ada4d4c1628ceb04b2485a003c1d71a1a15a42b680070de64d4c67540079066334c2788ca30206075c68681630ba204b43ac874119fa001c61c825f0e85001e00384610fb5001e67e883319a613c4651810303ae34340b185d1025a1d643c58755046215a412c81f1242e47ec6758007137e16d412b8d388b6b075c6868163006a16d48a9872e906713c4651810303ae34340b185d1025a1d643a081210ace15b48ab820719fa09643a18c39050a346a3a1c08501be02b22e8c4f11946075c686823102c6048401a86790d061a1433f85670ad215b42b5867105e6334c68d803f22ae08149b98e45040e40141428cfd00fe34e412c8ceb1872037c02393cf0e7e1ccc15790e31a624e3c88544f1a0ce075c6868163024213c407180dd01ae33f461c8c5922ae00ecaab804b0966342c69b8c8922fa49c2278c1d71a1a058c01a85690ada0e5468d8cfd179e555c9a98cd3187233ac17981d9058a09643a1830e8463159c2b48217045634e421085d083af45ec85d823109e233f46658cbb1fca038c84a816103ae1e1c3aa83931a52346c1ae914f05123f8c12c849d19a60ddc1768833001e04b28a7c1d709e233f46658cbb1a360e4c694835d01c63f940b0917b0eaa42ec30185f3187246d4056928500160bb48a7829106e5444e30a92eaa12b03d40778c3918b246d404180ac89e308c42788fe520cf) (ReplayFast.packedGroup 6 0x42108c3b074208c46108c4109d6518442b41bf81ba13fc00593a702ee310c06b8c1f205630ac2108c3b0b26144c02584b3037d144e00085670ad200fc4b98573185106fe27f80dd0016035c60f902b18564e9c0bb8c43084230ec2c981bf0cf217ec30186850ad230dc1b480270e2615d227fc00b01ca13fc2d880bb1a3913fe06b8ff509fe002c0bb80d32292318463286c718ad13fe06b8ff509fe316c000800b02ee31942b68567242a31442b9803b01a615a420f85b70a26314c2c9897509a116de20f85b70002035c7fa84ff18b60e84005817718ca15b42b3921518a200ec069804d02e602041178c530b261cc43ec83bf088e12da398c1d900b24faa2dbcff509fe17ec30084968a27013c268405d80ae016c02e44ff8cf21a0c0eb84ff0a96140a27fc0d700163fd4000817718ca15b42b3921518a215cc209901b18c2319400084ff09a605b462444ff8ace15a496d8bcc89a33ebc7484421890a15a42b583ac82ef108483f405d80ba0502031c3a107b501763b287df07b5002e07180e5225e20347fa8d0080070ffc840400180064d7c00185670ad6515c00185670ad6461c00040078ace15b46729215194100060008177043e001c2db800b00ba000410b905c80bb017402c82170ace15b46348c2b1942068c9ac820305da09640314177800216dc379935905fe3482031d2852551001e00085b700064e5c00585670ad6461c9d1817725123284941832500c61344621800709fd13469d18ca1064a01641128c291726320c64d82af833e4992031cd55044a336a000c5b700064e5c877800b0ace15ac0008d4900c6461c0bb8c3f250632a4268816d191d018e0008c671a82002c00193971a9203946aa85670ad6321c63b8035055e1dfc1e7846518da30fa000c0030ace15ac3a48003272e002c6198003272e43bc2db873118ce00043c9800b02d20cfc645851314e231c4397806321761f4c6318c8918e64eac6524c89a72e327c0bb936b19124a0c03c807f0956192c1658c9c993f31d42398c7898e31e4c0058169067e29c403187d318e1322e001939721de16dc6338793001605a42b3856b006a018c39987d30efe31b48c38c7180064e5c61e8c3b28223102636d199001500063c9800b02d20cfc00193970082159c2b5936b079e01ac03e8465274e29c4397806321761f4c2528d3f187a318c6448ca7034602bc14b800118be139c2598c8c98c7067ca184a71806a00dc0198a7118411e4e3c98325270930e60ce8c389867034c2d893a7011e512a398c0030ace4a240058003272e3534072816921de35140248513188600cc00393a08b6f000c2b3856b0e6216dc6199187188530e60818c629867000c39885b70ace15ac1e78465187e1b1c61947318c06159c2f985690ada085c39882290456089410f8cf3199e339c1018bcf1fe51cc668a82270446340c66f90b322ad16de005873100064e5c87785b7000e002c06e80030ace15ac9b583cf251201e403f84471a8a01247ea936104b20b32003c00b0006068c0cf8c7b000e32b22dbc00b000630e42db81a3033e31b40038c9e8b6f000c9cb8c391a22002c06e80330e6243bc2db8d0f00920abc3fb85670ad64dac1e7807900fe111c7ea84ab04b20afc1668cf29873002c06e80330e62000c2b3856b18e21b1c63b936b079e4a2403e84471a824a0c1578ca90e7e067c61c4c8998ea4a0c6534c718016068c6484c678b6e000a62cc23f210530e60578297010a31841188ca897274e8c6508cd509ce0c946414a7198524e8c619494d93f628041ec89ea9067102c25290ad0a29203607180dd185d1e860b4815b191d1e4e024804719d91e2e347915a8e6305a40b38d128de7085c82e8ca08b6303949e944ff995a35346498e231aaa4f546a2425f9952097c656441ba056408a12fc6c7193d002e27f85550015045608390c68017002c00185670ad6313ca2b9397198a16c46588225006e012c0208cbf081a106c9af8cc10de632d408a80e70e621e247bf8c81021a41240479059064a32cc12f92168e6308c464c873f0ace15ac8c383cf184e111c042931e8de715ac65f86f301c2309c2b391868de716c4815841b1966011c6628cbf081a32c411280370de61cc43c98cb3198a08942b3928921da48ca379d35f1982057c9e2441b998a32fc2068c670de6309c070878b0f42058c0b28cb7083633023d0c5b1196240ac6598047198a089401b80410ace15ac39790bb0f4232643a4945a8f4340ac659804b0ada15ac04b84b30062320407f92bc8f171bcc66285b10c06159c2f985690f42416414894828e93111c1e74743a05619e4342833c8de71194a1145b1998a16c465b935f0d8e33022d8d35905fe32e227fc0030de64d7c33c85fb0c021a0c2b3928909fe12346a38d511ab2357423985b08e6f15b42b5804b011e00c43418685036606bc08f46f3a72e000a005c0030ad2002c235900726d6106400245d19a9a11d46a2449182b249c2087ccf112a9002e005810f00064e5c2b3856b0006515c06285fb0c0216dc2488d450ace15a42e8410f8016031400185fb0c02159c2b483d3021e3aa49cb84911a9a17464f985b313e1043e1e9800b018a17ec30084990922043c00185670ad6515c2b489f30ace27c42d98cc4821f18041e985fb018a1264248800b0006174407886790bf6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8c1c583c4854700ec0208de5089a359a14dc3bf11da262c30c88e50d321b4431f806d00e6239c22384b7078a0054068807105463174880888510fa1e3c25f82cb1206376c1c4829b1bcd0a8e47683bf1316186447286990da201b403988e7088e12dc47782a1054623cca708fda91e701b403882cb19fd23be1df898b0c3201b403988e7088e12dc1e288e5007a00ec8d18903071622fc6d68f5f1c7a068c2aa8ebc91db01b403988e7088e12dc1e2801501a200fc24d88ed19ae33646ea88ef071a3b62477c60f05420a8c83b94e110a123b6476806d007a01c416582bd1c3923b6472806d00e20bcc47682cb057a3bd2476c06f00e20d32474c2b921fd239e93e83c585fa263c1df899711ca093443e8fcf27f20f12472c2fd11e649f4472801500da034447682bd00e20b2c17e88f3003601cc4738ddf22c63ca423d83f31e39239e17e801111cd0a361bb828c909b130429344d180da00ec01f80710bfe2132029c0531bda37bc2398dea87f7064497043bf87f623a44a083fb11d20bf4038806f00da01cc4c0853312c622e429b890d0bae25dc01d84d1058e234c1df82b9015625cc2dc8d9689a31b84036803f00e20b2c82891f909a123a60368071059623a21e2c2fd078a241a474c68f11d20af415b88ee8bdf1b542f748ef807e22fc46d8b9320a223b44818949068254f21dfc3bf22c523a61df83fb0a6e23a403880730bae1f644a483bb122d23a61df80411e2d1f662df8f2a877f0bf438a8011129d0bf617e83fb0d5252fc449888f112e1e6c3dc87cb07061f644bb83bf11de240c5c9824b11b620ec9f188be877f1f64036807105960bf401f905111b6532c1df88ec8fb301b403882cb05fa0fec3ec803f27e23094268905111a6532c1df88e8984b4fc41c186a9297e225c3e5888f0f72224c3cd82fd07f646544748b9311a62aa445c43bf86da0efa611c60b070618f4847903b20c923be3548903184223b217ec7d913160af417e4609834239ea17ecc230fb2182417e88dd0d521f644c5863d27e2532ca5f897911de224c0c888230b0d0bf63ec806f00e20a3417e890506d623bc1a683411df5182603680710595161e01f80410b0e162c30493f298471bf438b4c2185a2498a60fc2d10d52498a406c34121510bf6354863d0fb200f401d803f00820e1412592630e0249ac923865f059e0b44435888f11de1ee48c284ed06ae25e4461833f072e0e6436582bb033e0bf4406452d8a5a066a5c9c06d00e20dc4165828c8c9f182c01e80410c9e15cc70d4b0f807e0104a3d4a71890e54024bac06d007600fc038862904a2213616582908fb30e0c34687d90c1a18bc354915490030e0c12588008fb31f644a4480d8b5e35e46b847d9a3961f3e43e8f932989188619f8ff88b1b00fc02086210b191e4e85487048f0b18bc32747499e2e11346cc47438c5e413239bc61d21111cc64bc85bf13151c6621691448b83011489045b78c12184c306858712ed16c62a6870a8b271a5c3068b0e8aeb18a414845599ae638240cf8e008a2723cc16d912889ff0de41df44d191fa0fec48243c5929e01bc01e807100e623cc1a683c50682233c4af851b1c4d133e34d911a89671afc0c882db0b8110861dd8faa87f71a84a9a43bf83220b6ca6142cda106461416641ed8ae607b41df40ef81de0fea20dc22f27510fee2098485096d0f7e019804327390ec606d857e846348440c8830682ef224440a8f9a80bb18bc306871880af185499a405380a63dc423a8f6a80a711ec23c8f688027002c0098c810aaa3252009c0130aa6004c02e80d300a605dc1ef805704620ec21efc03b0e6d08c6009805d00a605dc0bd86850ace15b43388057242a09fc18d908a83af00041d98c7c82ef3a44029801300ba00ec39b805680a7004c2b3856900a615542a780c78b9a4dea029c0132516004c02992b480af4f1c62a80db1a01014e9d1833f0026017401d805700b6034c00083b30cf217ec30086830c0615a42b5801f004a03fc05e8fdf093a436c43d884d0aaa14c42a780530926140c0e4870b07f20df411684250a0a16bc0a087650fbe031c86384cf0d5205dc5cc932b17c905de354869720f61b2a063c0011a82031c6a4405381a6017430193a3004a436c43d902b00a5031e05f8d5280a7408c009c05d00161a0c34285670ada0fec64c81070462002c1fd8c99020e0f7c0058c9900ba00ec06985670ada06fc62780d9011632d490a8177196240ac009805103ae104c268937c802700040058cbd0742331402980391966076400987cf018e4c021fdc00b00ba0fec67c8cbe87f7002c06d80e7189e32d40de874287bf017401283ca846332fc06d80e7189e32d40df928d242a047c12c8231001632c48158cb300ae0bb490b92b10f0908c69b38e90837f00ec2b6856b07f50176005805d0aa61544663405d80ba037c06a80e1001632fc62f841b1a0101760058c2700ba30ec0df8c3d01b6039c60f841b185d06fe2ac937d03ad017661181bf188213ac610810100020e840058c2700ba11cc2a98c3c837f308c28980010742308c0df8c3d01b6307c1188c25020e3104239805c837f002c2a98c268017016c00080dd01ae002c27f93a7183e05dc8158c431856108461d83a10b2606fc61184b3184a041c2ba83df25424e222bac4211876144e2758c408967) (ReplayFast.packedGroup 6 0x1ffc3d887910cd60be22bcc695004e15e44b8868b11d61a6401b8039006a464c79888830cd61ffc26e89448d2b15e44b8869511d641f42d7894f110a208c22f8982929f472c4a24695806e00d434c93f905a24e4a309c65d0dcd15e630990eb219200dc01c86950af1252e93e898883271a5c4a24015802a064a4a4c0151fb91d4600a8750888300542204941802a49ba49ac0151fa124be00a9170924f005496f4921802a4cea21dc01508750b8600a82e0923700547d74917802a33da486c01526b5242600a935c920f00549654905802a495a481c0151f9123f600a922091e7005488348ef802a4422476c0152215239e00a9104886b005421a48e5802a4122440c0151101238600a8fec91bb00547f44031802a00c2040c0150101230e31e88c291b70adc52a48d99e063c0423a8dd891a70d741bb4445813a1112467c4c909860fe220fc015083e4262466c61912fd1f6631987d88007012400141ed844a07b2187c037061d231e30a8ef291871ac486c43dd83220f723dbc60b0f6d22fe9b2800091731a0411843b180860ec2459c6911cb5159634d8564915b1854aa443fd8c2a4282031c3fd00c50b9e1739438862b064418a431b83220c6a18bc191062d228e33d930891431a3c979489983224f223ecc61125e1118e31184628f6f18b484747b383223f0a3c7c69d0f651d160c894fc8e631b54783464f8c224bda310c68f25a516de67780008b1b064496a458b802a108c11e90b683b7076c987458983224fb22c3c27b1be9000e0728002851b1134146451382b2040427583b9272913fe0b481670d9913b67eb92ed202d0c660c8831888b3000461b844d1a55110e00a926f20d10f6e00a89d2878b13ac93243bf944628c49f88a2c87731d343ef80c9001a0f6a1cfc447073e0f22186c0dd01ca36e217ec7db017a0a0c04942a380f201dc2ea429b8666470c19b42958a62508a146c0dd18c50996202840d1ed908c60bc8230832b150490c41118c22090c97b40739c72068c6d54071805200b40cd406f80de3b041c78eaa80df0e54aa7406d8c52094c05b82908083057c0a0403f8f7e425c39488890a4e1774374403b81463004266401b8d2e432c7db40198be217fc14a40158076005446d801905464b5a00ac01b022206540c885b70076005402088cd1206461437488fd007b0c34442401b857a0dfc0ca824b022206442db801b21d61b9432f86972a521ef44118949128218cc2c3403b84b2005408883bf09fd006e088887d11123f3c3e58353072e0b3c19f84ec803300540ca811103220bf401f8041120e0dfc00d88e1056e00644be858b131e16bc3198587264e214c32f952a8037065400d861905fa0054483837f045a0444037806d008201c4039918513021a5446390b5031225b4259895f16d2253a00dc2fd02220644037806d00e201cc490858d1302006415e898e80330bf400a890706fe065408882ed0c42144a00ac1950222064417e806f00da00f401f807100e60b747df84ed06d60cfc86a801511c2231c30d82b704860064490858d13021a54372888511121e6c41187cb04d209944c7863311b2193a00cc111032200f401f8fbf05fa0054463819506d6238400bd2450f3622147ce401582221ae40c8803d007e3efc1b582dd032a1b442218ffb119e005444c88bf114622cc45682430d1a18cc21783b90f6e22842c688b8802b005c08882dd0d72110c1468389003201c493c9071042a0cf40d68014802f233c08882dd1ff60a3435c8191007a00fc7df836b21aa00ec00b801b185e13343a2428d8222064401e803f1f7e0dac15b82bd11b5005600a806d01a204440c8803d007e3efc1b590d5051a068c74c8dcd054a3a4a146cdc11c260a9470c4195822206441df82fd007a00ec01f89970536246c2c481951f7e0dac46e88c30c3a090c15b80ab248a30b4618879529c20f120cac3bf120a0dfc08882db09da0cfc1df8191051a237415b898b0c6606542c38459072d0a3608883bf00820a322c4c3bf0222010486a828da30a0a321e2d27d12690a6e1df811103221634146c98b032b0af41df897905fa01b403880730bae0b2c3ec8011129504461df829b0f1e16bc088891b161e1cc2088c78f0b5e0a6c1e282fd007e0104088828d121a162c2c489090cde17c40ca428d8536044448b85bf0f1d04463c785af161e0a3408888db0b7e234a088c78f0b5e2c3c47281110c661a641e2803b0082093427e887d1f6a12647e792b727f241bc47e4111851a1e3c2d78b0f00da01c416588e5077e00fc4bb82b706f604423c7c06d00e20b2c14d88e505fa01bc4738917051a236c15b834d06821e3c4a448e780da01c416588e5077e0bf403782bd0e920d344a583410f1f004477d428d80da01c416583bf12ea0a323a4cb39049913466ee8f11054a3b9214dc4d111ce0a6c17e8011124d1346036803b008201c4268878f05961d223c7c8e705360af449744d191ce0a6c49782bd00da01c416588e700da01cc22384b71e410a8e2f884d085370a6c151837d0f1e01b403988e7088e12dc1e2801501a200ec00d804124f20fcc029844d1ada11cc6b4478f86fa0f144738019003601c4039847908ea0a9493c821507e63bba151c8ed05360efc4c58619078a239401d80412346240c1518479071636bc2268f588547005403688e701a2)) (q (ReplayFast.packedGroup 6 0xa0c30345f18be2537a61dc38b038d2dc62df85b916e10a1e61d8c3e84e709cc1434c5f85e60c3a62ec2db06310e3e62e838f072a3afa62ecf0f07223a7a2d0c5f70b410a6e1c6829a98b71834836824c981b16e42df8c0c98a7447c2118c5298af00d401c80331aed30f661e8c56987f30fc6fc815d1c0d30f60718c3c98af30f407380df1b1909961ff826485371ae414d4c5581ca01140ad857f273d31460228c5098a717542e6823928fd195e0718656986730cc32b4c3b82c230ea619c0e71865314602380431b8d310e027822f010131060b181651e7130fe0b1816102b23942076c04b01d90a3673d8d99051a3c5a39ecddf0e7a3c7261ecc3d01ba03946ca4c3d9b0e038474d40d5987a035407080db1ac903566c680d51ba130f606e80e501ae35aa61dc16702b637ea32bd23f2472376a32ac23504760c622ecc6570bb2195261cc60d0d1a40fa61bc15d1bfd1f5e0b087d6986703646e84c3180a210440404c2f820e4e323ebc16502b2394a3acc15b02d237f2004c161254e30e43ac80090fae0ef2044c85723fa0222615c75f246130a62bf8edc82fb1a0433b816f02fa140a613c5f30c0211a2612cc25184e08a410d8ee8984f3094770821f1df1309610e822b044e3b925f5c22b1f1d0f86273929525420f825c9c6a10c3e489c88f4a9389362a4a2accd810ab1144e0cf819d1af511ee23d851296d30ffc23985128627057c1894b399b7611347bc4b0f9bee11e42398df08c1318246cc4ae1847a237255fd163004d16a62d491fe87a316e41e84a939522224a2d4c3e5042602042d4823f06692a4630788230fd2113ca97864c951f1a7c8f443db832215a435e928681f305ec07c83da8b3b119493d458182d242fa137c1dd0b3a013c20e85811fee09bc21a940e951b2fac3938b66827f4ba409f4a839c0639d40d18d8294f714f47eb4a6f8342067c70540ed81da0202526c5a70335291e3178abe946f0134027833293a74cf40e481c301d602024d4c04f046602024cbc4b1095e02024c7c5f70be2012c028849693171a6c34f8ae0931314f429f89ec92ff25fc75649859b4e38d40d18eb4930739ec745864b1d1d260601c8037006636424bac18929dd25b6a09941503352356123861d0bdd0d9e46a8a47070e0d9a46ac9a912ea2a4c4c08a6f12da23524c0ca6f152225d44458a928e3b1aa4106436792ea2a4c35483671522392453743678e3a291c4d4897515260e041b38a7b103e23521b3c6bf0e3a291c4d48975152629bc97e8a3706ce23562998a828e3b1c743468693152228dc1b689808e3b25d45498983152223540518a7b0e3a2484541498393020db451b834112ea2a4c3548383297e225c3e58397057a2a3a4c0c97515261aa4171836106c60e0ca5f88970f9622644d48a3706823cb41cc922b1fd60a244bfca4d1c5925f634886c292eb25d437e897c92eb25d4523838921362a3c16285cd12fe2a324bac37f071a25d24bfc5b9057a3caa4bec01114dd25e634b918092ef092c1c2835692eb2a3c162949c92e716e43a44367832225b4523836d06ce0b7428e86d901461a2426d8971040600bc01584cc92e3136c0c8807b046e0c1c18b496d897a0e040c4909d111e4d3c54742eb85d6063c1b149658d1e1fec40a85770d96078c19f831492c70eec88c91b89093184436a82430c660ae4329885320aa5444424490fa882224a225c62f048e0afc1c093f7121e499c428844a924b1a7c168892492bf08e411f831892a71874819494f8c6a15e217fc381206a3ec48f7420185fe0802387c42d0e1d252e19f8209165d251659b812b27c124b60c4883a86ab19ac1aa490f848e18bc15f94cd283d23ae8f3933890271bf496c881311764a6c46bc01117a922ee1c687a890274b6445d853b25361bf40088bd30c1a1a34409802701462ee245dd29b24fa4b6437e80111711204e1bf881290eb10b4996910090e300445c646138312184a3bac24b0c660af43068f610f7a2214a94865f2a010aa61bf82a88c270dd484b803f1112184a3b8c5a71281115e35e86430b5a418c1f78155042621d447985088553115c12586d10c1a18cc15e86e9110a21f444487a7104620a47e787cb06120aa4a3c914706ea0e6c1cb80db08e2087c71d46a58daa550232ec0c1018600948eb45798702400a17cc037006a0be2135c033007210b4307953b04d506a60198035031215e43ba81a886b3074c0ea808084cf21c482590448327099c4b281930a662612133c8bb006600d413385df0bba1974013818903521dc440b8fcf0a4e19ac1ac465d84ce1a9432e88d68d4b23ac35282668eeb1dd425e87ff0f211a961288193130a0dbc0198039006a1a947178d7308ca243c307898291d7099c2ee85d90326261436c8039000200cc01a819105ba197446b8db122da06041be81a90ee2205c7c985270972198c2608689206a254c35b89888cbb18444c1426784ce1a444a245798cbe19740198035031206a4967877084cf00cc01a826703521dd43ff894504d712f43c8426784ce24b44a581810312009c0c98985006600dc839904701460dbc12089530c7a0e0c46b826b0d6214f4a63870684cf062401382672a86028c4a94267832626140198039103a1fa48f58537121d064e2bc88d70c3600cc01b81930dca22143cd82668d2b1ba4808954285f3) (q (ReplayFast.packedGroup 6 0xddc7aa442b8d620e0421590a50e060ba44498891111e225c437879b102a1ee43e58c0715522a2442c8bc71f5216bc2df952088571c5c2158541208a3d54449889106ee0de486787ff102a14c424f847117b238a425d8fa9114216bc83e8c1088e3411444983810bc2183c238449f96b63ea42d7907d2a6510ae5d786b10a622d343078933126e0e0481b88970f96223c3dc8893104617846e882d505ae0af4a3c83752a36451c1cd83970942127c0c3842b0456073480044718702208c3d3824b057a51e4a8d8471061117de35185f70c1a18bc39681478a82051a396c6b11c922bf22fbcb050bee2c4a351c6a307021ac4396868d2946375a351c3810d621a8c3468dd90c76455471f86191bb714c45ac4dd991162e2a6ebcbc5173e18ec71f472d8d62062429e872c930f14ec4c34859a14a216456e4dd5825642ba6e8d26317653736a89931d0dd11dd61bf87748bb7201c17d4525a1ae14921aac3551de114960c485db0bba14926dcc4c10a7636e48484dc7835e124a2edc6e510fa205c0c485250a4617b433585da9b8310341534db98e5253526dbc2c51a0a1f6247fc8ff10b6410a6dac42f203e550a6d7c63d1fb253ba6d3cda7248936b61c389208e37223c82a871b0a5136a631e871b29dd369ea6394be9b2f0db480e4d959a5a0cf26c9c63d228936462df91ce9243065c99e89209b1b3d4c73384e51ea92176a118ca28f2f214c42e87b90f2e1f2c5544d8b85a21a4c2f4c6d70bd1261e0c489869b0f1304a874d85857a360e2dc8c388d474b1435886a310f935e63688697097646448e54213a816430410983eb126935d616d833c9ae71a3499191f28a27144c8724d2b86fe3ee2655d3af1971328671c8caf1d7121661c28d2b10b1327637a8558950743c475144efa96613ba4bbc97722d129be5418a6f1b1606746ba42df86ee0de416f81f30631243634186791219323e37a898492ef3ec44bb4c6999763a8a5f4c983191e067c65047718d4e1dc2486c685121a24a22fbcbe92089119e2338c9d0185119e2338caa886f1b742fb85fd086e509251bca37129126a63ac87d71c1909b620b826d1351309e00083b3184d30fe01a80331ae5106620c91648afb23842be420f8cf61a1c1074bcb883a26a2096c16502591e2e5e58f0a867730fc6c943179cfa39e217ec2cf062d0a0e3c5802681f703ec17e828322d60cea2f8c5f118d103d607a927a9aef06449434d7192824c5a6b6c3110ef530ae615877a9ad71aa496186ca9ad31a3c3654d678c5e414a6b2d2fd15a135765af844b14f1356631794ee8b6b452c2da4d53849e00c26a6c1f309b5352e2b0860b1f5919b634982d1070219b26a3d28d01821f6c04a84929a8b39346de81a31d950a6e96b81550c820a6a6a1c38321ce52fa6a0c2290442086c7674689aa9a1a2269fc17f211534ee300890d1f4522367cc888d0bc6223c3824d39809601442474d37842600c269ac4bd204d23ae0c488ea8ee31dc419b4d33838e0d740e04d3186fe54a2433d0570dce21f440b8f9310cd34ae7d892369a3b347471546758c1a2002243c60d090e4b12150c67506690a76776829d0542375a1dcc3ff077134a67208db303423a22304c6091c41076e04581da98bf37fc72f8e6b1cae39642028c5e9a3b068c6cf4cbb997638821dcc85707721d9268dcdb50346390a68ace47034636da689c107271125264a0833683b703940ed452d836e2522157c0dd055d027604e852c85f31a7c17c444b8c1e112a688c159257133de0788cf68eb305843ac4201846e080245cc67b11710ac633582b0914718cc7b042cd8d0e228a0fac23f03e908f611e82cc921f0e54487420f841e0ce2655c0931955343e1b8928c9a1b05b40e04d01a2ca50d42844ca986ba33ba037c06f19523c4a344c48f21c20d7e30085fb0925005636f835f002a1a22658cf7b19623c5a655ccab1fbd115668085a108a92626686898913de15045044d0d9426287429d89f89a0740dc81d87849a03168414885ff09192c762b585690c0217ec58e4cff8c1a051a196c1c5065a0702279c6b10dfe3f2c279443f887e027a67ec60b0c220d9a67dc24d226e3e6a67bd391256933c66779102992b32547514b0f961e3df46fb4cef86f20ddc142831899db036c5b44ceb81b6039c6ef4ce7a4f60702672c0df01c23c82039c0731d7132f665e8c8e994739dc2898ca31c09337e6bf81a31bfd336e306860f13cd3366111821d1da1335e5d6842f180529c63068a7099ab05840ad8dfe99a70d3c0c54ccba1ba486a663c54d253532f665081a3193d32ee0d18d98996f3a8c6e9829f1d2932ce7638db90346392a658c64b1ee932be0ce8e86995718a413b860699533a8c1c88efa994f40f46274ca5834236aa651c1a31b0930ce7388e5d0c9639b232bc657186532866cc8dbf0c9636e233ec67d023d327e7108e4f0c96392a64ec0bd0516024a64dc27f27f9326615e830898eb32bc63a436586ca0de264ace21033a39ea647cfe71d45322e74b8e170346364a644c2dd2a8d318e6318eb699070d741bc4c7785b60c5a170c2e1062d31b603f8c6c98e701e403a851a98e3108c2ea8c6d80f6146a632d281038917462e88c6498d33fbc6e74c678c1a1a52631cda9034638da311c623267d03b611e80ec987f0e546cd448b89160d74407428384e2) (ReplayFast.packedGroup 6 0x378c1538e868afb0de48c283768867074c0ea8d390c861af429c8433223a033c0db81b307d60f944a0894911c20cf2161c193007e0a5416187170abe14e46398c6d18e21dd4165857d235641f4a2a8465221e05e4634457d86ee405488142c38d7a190c69c87170abe14e46398c6d1c3e10cc88e82cb029605fc0bc80cf07d61dc44a081bd19e2328a14ac193007e0b0c422857d0e2e14c41bf86dd10de496c339867b0d061324960885d1a52220414a8583091d217638b85310afa21bc92d84b90ce643cc6f48a75091e18ac97c83d3111643d481a8891102a209442e488b97ee2e0460e8bdd1a2e305428684ce910314c46948f67052a29d424792f9104921be0d881ad035e539c247900b1ebe3d946d98f631cd23d6c272844d16c915f60e981d5087a34e432186bd1bd2123406781b703660fac1f28a3706b208fc2be485da43e2fbc7d48bd4908b064c01f82c310c9112622488b2858f092c1ab87bb212e205444b82c710872fdc7d48bdc907b306c2dc8c1c904b3034a2f42c7a1ea491a161c54f0a621edc58e87170586496c26488b91622217424742c398da31cc38b8c710a16060493d9417058643d4aae42c38dae2fdc60d8b81183a2f7425d856328d232f41618c15058e41f457547b7887a34e432186bd1c3e37a4246814b02fe033c1f58d710f6d202e1bb880a838b07140e1816d052a29ba405d27b273625fa3dbc93511011dd63ba880b1836467c60a8c1d0f7a208c3db480b849618f487a91608eeb302c5fe8c071846300a395cb6d06fe43d46018c070dd70af430785b91a0512861bf824b233e12845fb863d0d52458233ac2bd0c1e228a250c7bf0e5206245bd84a08b53228c44944a19b0e2e0201fc19324fa00fa174c24b06fe3262167c14b288d0aee8cf8bc8807f00fc346842b167e2c8c58b860d0d5a143437288830ffe205475788b31c524c44090812b07660cfc59a8aad230a3a8201fc6d1007e1bac15d8c1917ea2f6c2b186b323960b0c6bc888315d20b3c3ff88151d5e38a47d48121067e16cc18c8c771756304a15dc68d258a22243e5887d1f9e220c3ff88851046183415e837f1db6117c69882fb072e0e6c3358bd70d8e1b0a01fc19305d21af4321846b094216a43468991131a2f6c125837f097614348e5803f2146220c44487ff102a45643e58eaf11661b0c7d48e290a8e04a4204839b068a0aec41245a98d7a1dd2174c6750e5618f42d4853105d112864ae84a08b5320044458da0819b070c0a5925b0992190c35e86a724b6071434384cb019e03342d480308fe3190c860848d0b5e126462d44a189422fd2375c6eb0cea1cae4458bba8dd71ac48534669839e073486f403f8982062401f83568ccf00445c742bb85761cca330c637054a46ca2f4c6670cc219a42f485268a4b143425d897c890f0e144bb42c385a237520c9c2c30326121c29244f587b2544c41e884320aa1fc4405852908fa13d40c080c5027a0722292d29b0dfa004458a4487890e1bac5d78bf30a4a301a375c6eb17322f943189195233e092c15e837f15aa0b6c1c686b928ed1bae96c8633057a0dfc3759195071a1ae44379513107a21143dc872b0f9634c48098397059e51d2437c37f04962e84560919f05b651da375cbad19ae300c26081890a76476a243c48716422cf458386fd162a004412e8abe890f4a6c24386fd0d2b00445de4487890e4cbc5ec4487a5361bf496c80110c660e3496b85fb17aa2e34a89919507b216e415e837f108a20fc566872b10aa0fec90d85d9119e11e47ae41938586064c37e848724962c2a243d29b0dfa121c0088bba890f1bf496c86330022121c3718bb8890f18cc6c28b9483270b0c0c9929b0dfa303c1c692d724f218ac6c2802683270b0c375929b03261bf434a848710b300445e2469590b22e7a0c9d2d910de1a34a8088851082183434a951312ce064c154486f8d1a540443e8fcf110a208c306919f173a16e48a345958b722e9c270859490b313040c4803f233d1bae161929b0586216437e801125b21a345e98b8b0ac61bac6ed4859a5b24a6c30686fd00221cb46e68193128e0aa2396c6331b0a2e22371c5630da2183434685b90d565404442884110461654326846d2a311a8e357894e8c274b1444288412a2517de7a48f4709ca3982238cfcd20f10ba64ba888b17890b0e161847105d22c8c5f38189173610bc5fb8bf50c1a006c5df42e98bee2f948528b2117322ef417490868bef17dc5f18867172d17de306867516321b8c57f447188e22fd45fb8b2312ba12864b082a888e310ac5f98b9916420e049a7888f0f7211c42988b6488571a34a4c42c3858610ac5d98b410942302c292c9871042425c8cf44a1885630745a08bb3094214c45c044a18c1e126ca3c8851093f3f3c1bf8fc1097d11c624d860f06fe51e47e084bf10a110ae2158b3f0c1a1ab437488830ffe205458b850d1d5e38a47d493111f36048419f85af166a2ab48358c76885710ac238849f0c1a1a544b5896f0551127e60484878a761a3429244718c262e8a215c47108561a345ed91cb10fa3f3c298944d16fd10ae23884870a6210aa243c63109360af42434471976224ec49c82a88857248c48f82a8858717dc38b842b160e150459e9079112220542388b151f5214342d785bf1f162ccc6368c7320fa0b0c8878f2888e3)))) (q (q (ReplayFast.packedGroup 6 0x1e8c3948111283e0c24814884d03b2020ca1382190bce10c43a587890e3e07bc16b812302161a6c43184e909b10ed60b591c923f214dc0cac195156d0b1e0c98011047300fc094819304710ac6a429244847305ac0c4853716ba42f46c341958d5a13040c48d8b1b0e08e45bf4193807e04a40b58189058d061e216819311a905ae0b58533181214cc0c3816b17c60e04492853716d60654a579522832b2f8c2868691070214dc5b58195295e2a1a0cacbe3124a2b6c35884bb06e215542a68eb3049618f4aae87010ffa1b0a0c3c16b0a662f120b5c1870a6e14cc0b582b1032a143454582bf058a0ed20cac16b030e14cc15886ad0c5e0e040ca90350b72416a1dac2e9047a3c94061854f1b323a8c634819f05fb505c73d42e98a9a0ed20b5c18702d614cc8e485370aaa00441b882e916be0e0430786a927e20af46818dc317bd0ba631786b1070240d4449888f112e1e9c3dc87cb057a0dd493182e9072e0604062833f038205b417e44038ffe44f2158cd5d17cd05ae0c3816b0a6635945f342ad8e4e2ffa0b5c1870a660ab425d853702d60ac2197d39b24f601ca11ecc732269061e0c385331769061e0c38533179218bc3588381206a224c447889705b61e6c3dc87cb155229b41b882bd27e20e5c5e0833f224d061e2998bc90d62061a0cac381269e224c44788970f361ee43e58aa9047a2a1435e8643032905ae359816b07021baa158c6ad0562465456f42b182d619b456c83810d7a190c9a78893032b092c33a416b8cda2ad2094c03f117604a40b58b3f02d604a401f819505620cbc57f83d78a7e0e868438729112a1fd2197c03f025205ac0ca890116090ac60ca8b0b12022bf20cac533165105ae094803f02d62c245918b17097614cc596853b2122206c3ff881511660ecc28686ad1f524c442d7911f166905ae094819502d62bfc585853f08e2421a0b5c4c10a7a1aa43178e73111e4154848862f1ce6223c82a8891102a20243ff84c10a7a2bf4348850d1c520ea47d4884b1166469c0b58403074216e40c282b0832b04a401f832f032a14c458c419587ae189482288910ffe205429a8b0d0a1a065421e8b2487af14c4580432f807e04a4242832f0c5e41141eb8892890b14cc58043d78fd214cc5868af10852126c09f88c71649096e308868f0b7e096c6a5432f96462bbc161c6a9057a52fc81d9076825300fc45d8129007d095612a8bc9177e29dc5ae84c11f2d0aee2428e24855b2b7c16883410f6a2cda14ac3bb0b6a231a0c3c62f158e0e0416892ff0f5e1f141614183a27251f209fc49b152104a629982ad025214dc2cc8183030e0a548fc82bb027e549215dc12b0d3e0d043ad4187865e2d3a0c1cb8f177e2f244c38821212e0aea094c533055a060c31e838504961aa4923888f20aa061c5fc812917c5061e8b08bc483070e145cb881f173d04fe922861d093e1e52094c6910d520e1425d84870a8214348b481870306224444787ff10122184757879107524684a9c82d502520f5c09f42ad8a6e0ab221ec6a10b090ab62998633087a0ab2242c79d2085112656391c914d910f61c2824b0c660af4935870107361ff4428843d0c1e530497384670ca62e142248b90887b10f41ed8b5f0a4a557a233c189085a064c9c3443d96a60f6e0c4955e855b0a5430782bd065e126c24f88510ca216bc24f87e50496155c1d9911f055a47e44638bfe855b2f241568bd0865f2e8c8fc8b8e865b060415e837f06ea1ef47e787a70f8a404c4a5839685ff29a49228b4e858f0e0c35494a485870e0435482d10d260d0491682fe855b15842f7429584962d3c5b78b6703121304217853b1a5508f65548a568473465455b421384964b920fac5ef0327196c2f4403f832649f401f40cd8a7a414a01fc03f019a2d040c981f5167a03340c9803f1642084c0138447070618f4358846b057a52fc44987a7104614c459588c3228a17b42ee82ad228e51e42dd82a684270e0c58a863d0d62190c88e83d30a622cac29e8707112220241d441f596822c843588af903ea009c59e83830dd507d63218b21168218f458a838315f20714595843d0d622cf430794bf1126208ca3c84990926123438b9423286a14343db8b38838b1ac429e9124819b064c93e80cc81f73ae46d5819f1d0d03360c9823d095a00fc066837f049612846058c0716da1cac9a782bd0c1e190c35e85a8819b08f42a98193047a00fc1bf87170dba12bc25680cd01f6071410992bb03ea17342ea91030afa01ec11c837722ca0b6c18c928324b5084e10980731d7236ac7ab8d250242067c41282c329d241f4162421386fe0de41bb907d104a36fc766819f058d07160e2903127564a0c8f6806e81f71c5c25784ad01ea1f6ca11925b038a0cb40e0867308320c840b6862319de38e42e68825195e3b32066c37f0e2e1b7425784ad096215a432186bd0b5a033407d8213052a0b0c8f689168587440c1918072852b1b741bc837707b6132c264852b236e328c2eb807b0269084e32186bd0b5a502c8608213065e12140e040fb8dba071429583db101503363218569087a1b7407a942301f6119c06681c10642440a11ec03f05860a540c9871708661dd40c9829506fe14e422381d303aa34e4235854f108a0de41bb857d20fa07fc11e900b08ca1152422cf531e7e3d3c20590f30362) (ReplayFast.packedGroup 6 0x445e140cda4f22af45ce8973173d005e08880cd002e017c08281c51766307431f8bf70daa0af470a8a9d058a18441218d051b69041608880cd02c62ecc5fb853b085e04120b1c111019a058c5cc8383034a12f45de41a58d524caa0b1c0cd00be058c1bd8dae82c709446d441478c36130415f8831110a21f444388890f36208c40b87770f962134a1685ed0bc6193c134904d0ca60894053840d21be07340d281630739049e8c992c515d10446066801700be051c09381fb0222069c54082b70486186c41888850e620b1468241a7834e07ee70a8a69106238545348243056e0644442879b1046467417f81e31762117c9f385af076e2ea20a3c05f002e03340a381fb15ae2e6c5fa860d049a221410c824104a21cc41bd8d228433093443e8817280e2efa0fdc1fb1586319c57441fb9b721a645d88633057a29c412688890f96220c40a84990d5a0d047cd839d0a16072c2af4147828e03320d4c3d90cc1033600b805f019a36b460590a5035107668b682c51e2506a61c183871ec9033600b805f019a10ac6d68be7174638545458bc923e2221444188091792208c54582b70c361b4460482c528f23414806846f08da0ea20c9ca9916fe0b0454d40cd819a017c6d68adf17ce2f248e5812b11061ffc75740cd802e017c1c38dad019a064c1bd83831e7d064e1289047031e2b445da813902560e0c72040cd819a36b4822888f0e4a064c8e58ac6832707ec82240cd819a0dec98281a8819b094460081d8802f017c06680170326071469742098562427a0e2c51d214a38540e289010c760e0c382888f20aa421c5de41cf870642120e2c51d214a2e6453384c10c7a39cc1c18243056e224c44788970f3641543e5839b0a421774134819f29dd064e00b81930022199c5df81a7aa861ca444391f28327005c02f80cd024f219c70a8f8114c21aa47844017819a017c00b8d2f05ba38546d68ba117ca429482288930f4e2a24358863b0706434443c8209067e0e1c1998335027a1af4601826707b21b1c279401780be033409380111c2a2f24008853102d6005c53b41278d52049c02f8193038a36b47848a788327064c5c8892b125d064e3588dad1e12298a093c0cd0223385402f40cd80be033409381111a5e0dec28e90a5034e2b540c98ac0834f1474852837b034e064ca658a7e834f0dec6d78b9883271304822842f111e41547ec8528824f017c0888d2f019a094428e90a503262b540938ac08327033428e90a50326069c31d8251208e06045de90871036208439487b10ef22254a4387050cca25120d3c42f04a2130438d9044832703345cc834104a2411c0c087f910d638a45c6412789824114217871a8223017c066819300222b3c8c9887d102e199caa1811081bf0d0429386630cd608347cd82f505ee103c11281270e6a073c0d380df0739064e02f80cd028f219c0c98f8115750336066837b0332051c5448add2996302a0a3c199207206a431d8193146a2b4430d814683f7223c392919283532e4453186b11e1106660cb853103321104060855529fe1562066c251019a300456e8c0b17422f948228891102a0d047148bc6819b033429881fb207214c40d441fb819a14c45d181d9957a2e44358869923610336a1e9039019a50f40d4c1a9038b4114447868d235106a656881938d325262066d43d17222af45a38f9d11061ffc066416b80222d72082caeb0d2607ec5ee850d1a6903367428b8481072d1c0558a6280bf04a493e803f810604a401f853702d600fc094808300be04140668a430a6e2bbc05586d30a662c642168b1f14860afc6db416b8a66017c5278afb01562cb457d842d0daa293c59f82bf058a1f642b18c2d004e190c6a340cd820a00fc094808300be14dc299816b019a2c4c1c18b290c7a0712066c6b10c5e369c06641778b7e0d9a0b5c2c515e228f415b853d1e51041601f81290106017c0828b2314862c7c35482bf297e090c44985370f3638945774105810606a401f81290106017c29b86b108d614cc0b58b29231a04120b5c6b1297e224c3cd862f02d64914066c6b1148a0334520416b858a2bb451e82b70a1a0ba2082c53d020a2bdc2778a4a820b18bca5f8893111e1e6c3d3882320aa427c1c188f911f628f415b90d110f2184412187430ca608741a38105283d017e0b58b230d52017c8e48aa3068205dc58f405f8d522c7c1c182bd27e252fc58d88970f962924551853706e241f48c2855108c617fc02f4177a97e0e0c15e90a882d705dc8e48533032605ac5568805162d064e5528805161905de0c981a902d71aa429e816b162618f4829853715ed05ae31384c10a7a1aa4a5f8891111e1ffc40a9055213e05ac0c8853715da16149f88af282d714f4260888f20aa427c0b5853702ed064e0c981a980222c5a0c9c6a9032614dc2998b2915e24fc41c182bd0c1e2c946e18d0283271aa40b594bf112220542998913154905de54f850d070605dc923416b962652fc5508383057a2032091c6b10a7a359a041c12924fa064c01f812902d6020c5fa8111024614dc5408b67032b0afc0854123a392465456b411180222efa085c2471c4a1e5440b8fcf1f21020e0c9803f025205ac163823923f205ac1da853708d629740ca8b7f12460bb415f8247035213040c486d70c660dfc1ba8a3f213a1eec3df87950ffa)) (q (ReplayFast.packedGroup 6 0x2f145da8b532086406482241a7950e28d452b836714da29e424d869f02560a52041cabd14c62e7c0418b8502560afc0d2ce2127fa35ea0ccc2bf20860aec3f28241102e501a0b1c25517b5052e90682552a6e052c0b195430a7620747cb879b16ee23a455b4163951a2b5a0a5c98b14762a0452e83670256126c14a414780be005c0b1814b20e645dc29b855528024e6c1c381468297005c06f805f22ee058c0cc80110a6e052a09bc1370a7e14f45cb4137973e15045f140c1818204dc06141638dea005a0a5c59904aa199a06fc01700be029c6cb836d032214dc1c39075087241cc7fe82eb06c217e42ff86050aa2226469c848d03ee0fac97c40a7802e017c06f8537014e0e1c171843920e617e437d866f047a0cbc0e981ad0389029e02f80170296037c0b181a503961aa405341a5834a0b1429b907501820e1c0378feb070640c20d2c53720ea03041c382cf02760e0c6944163a0ea0b8c1c3814b0a6e037c0b1818f034a07540e981af035a04cc0d381c50cde0b1454c86f90351071619e833719ba23820d4c5530a9e123c80592f92aa63b4a0d3c2e30d7a4d0486194190199069606f814b0a6e058c9cd80df029614dc1628a9920ea0304634419395162b7c5b782ad1791058e1628a9920ea03041c382cf027618220a7c2b714b5052e06f836f2126482c29b81b1047a0cba088cd9b24e63a9206fd1770a6e0e1c83a80c10dea10e483985ff0c0a0b1408880df153253d40a3c38312fd04462ae8dc681bf53d464540a7a97e225c3e583831a860e6c0e782bd068228e200bc05524fa005a02ac01700be006c02a8387014e1c5c8b6910f07060762053c387124243ec8b6899b183a2a7460582bf0c221c5c1628d0501be2e040538c1b107a0bec42a88151085029e25683871242190c053911d0866168c20b94430abd037e055842d0fb10156215805480bb1a34354805c80ab017c00b80550035029e35e9075124e0e1c0c886df019a04441a5900880ab1c5c1c3916d08d60e1c49082c515323ca402a8fc71106205444288230f36341406f861b048649148ce8269006e029c0a38bf51322064c2568f2117b6128c7d48e290fee0d1c5f541478c361e6c1218269014e467401b924510461e9c368863308be51e4414840d0a3e12943f987470f56509c2a482ab008e051a06fd075070e2a6c471860d08be0bec2d78a97019a04440c782ce80ab2a646048a8b0a8e18cc3468827187213f455587e10b8e02ac05384a48037006c02f8055070e052c38b8bf315aa0d0406f414b870e248438b8387029614f41c18f6482970e1c56e8341180e037e1c182bd1e664c54789405580be005c00d8d2f17ee266c4978c0b09820b8c1c3805503022bac34986ad068226644ca846b183a037c41e8c1b0d9650ec439886d10ee082c15e8841104641543e592250bb250b41ce83d50cd1037e60e82e3070e01540c79075133608b432180df019a053c9158cdd22564f6ca0c85cb057a418493d835923da31a2093c2d91d5d006e215801a81bf063c83a82e3070e1af40669341066a168c0a581b90422265c247401b824e220c40a801b17ea2ba41a08e2917b5006e02f801702c6049c4428823045a11ac306838705c601540c0801b11ea23c456b868d028e130451d8875156e418432182bd05f62b9200dc05f070e0b8c02a81810c1a005c38b8163024e22243e588870eee21f440b8883102a1ec434c81a712c225741a0947d17e2069400d80de834f0e1c17180550302049c43e8817109a06941a08883102a1a64714947d17ad06962f18427070e0b8c02a818f20ea08b436f86430d7a1fc40a785ad07d609449dd803104e64f720b1c16311ee1a6412681a511060e1c40a8921180a0d04a3e41a5870e0b8c83a86bd218601540c787490b5e03320b1c993125e30220a7c37b058a2a6478541118d7a41d4860940b019a0f94108818f029e274a066c6bd2182502c1f58d36802f017c00b80cd02224a6c1c5916d24f224440b18be517322fbc5f98a7f0daa10bc31885630b7251620b1c6fd1b3a0e2c93c916d034a16e4488838b24f2058c162910f034e14ec1ec8f2707ee3c620d3c6fd10e1069637e88d682c7300c5d08c07151218b42dc9513100e4132088c0172536033400b805f071649e448886fd02221a541c59279098206945d78ae7182e10bc29d816307b218fc29d842f103a20843f788410f9611f40d48637053e29220d2c6ad09820e2c93c86fd0c6600445c6842f0a7613d45ea4163a8da14a2088cc0317422f9456e8c070d5a16e4a8991390419041631885b90b9d033600b805f071603340b1916d25361b441c592790dfa04140888b9717da29f421791f30ac6186ca6b4163802e4a6c02f8017019a0e2c93c86fd020a04445cb8ad312ae2564217869923260044441887d110e22243d88815102e1ddc3e5946d01bd04463469501110a208c008942b17710416082868d19ea435caa141058c1a18cc34686e5110a21f442088170d5a130483881810a46165440940cd871649e448880cd17c20414568916d14f21a345f185b91f4d041693c8be112e62f8a066c0cd2536244437e885912220e2c08892790dfa18c415e8c390b720412088c38b22da49e44888b9d14c618e43468b9f0b724c9a066c38b1222033494d838b24f2244437e88590c1a1bb44209513020b) (q (ReplayFast.packedGroup 6 0x50c95084d4866b1afc0aa855f0a02140c20983f30d0e169485c4211802e0a54051832b2ab601c435f81550032027436c80910546434c0a3849d0236131c28b8519217214241f985a50422505407980b9088a09b4881432b802e1afc0aa809d03824e9419a40d98b8233ac06c8f20862f0cec12c831700e60a1c0de832b1b960e8413c8c69072a32da1d0ccd91852317a19dcd1b1d850cd600c8017022e328a179c53724010a8e29b9400852b14cc04e42439e7a393c1798ede84133aac73f819f1b3d027604e80170412090c14a81d3002e006407b854f0a022b84a684295802e082415182870486006400b84df052a01cc7d280f300e6328475c8e671c723b5c67c859d008a215c1118f4f1e8a1d94072857e85ff3d4c71c8e671e8a3a1c269811485ef01cc71c8eb91942399c42b927b0b3a33e43b284471e8a3d3c3f0840501ca12aa151c2ff002d0a5617b83172aae3cba121c0170412090a095ce2b1e723cdc79a8c4109a633ac0954243802e055412180170032137c2a78553052a4e6461f8083035e3cbc7858e671ea638e47a78ceb044e0404205815c852b153c151854f0a0201442a981d5052a14e422380df06fa06dc7aa8de31e9e11e4422432f89a64f6218bcd1d1d550bfe158921124fd090e00c824322050bde75d8eaa85eb33e403940d981b237ca0aec15d0b810ba66538cb4859f327c42b8c32858f3b1c7078ec51ba6395458783b88583120c32342b18ce61a0433d868327ad0a7614e82a59e263b9c1528dde855b3a340cf8dba85571afc13393bf0a061a043418272854706c406f429f8b46409214dc76300810a567d18d3b086d0a2e20784071e8509ce35f80a31b9d07ee3ac81fa803300643e8801684db09dc145860684d300c44799324828f140402888fc819f0fa40678489049e051a133c66f0ce6140a132c4792475096e31e90650d5e528212ac05107ce08441ac42438412005a11cc6270c4a5002105c4f921c104fe35381550d7e04fa0fdc7d71352057c6fc416982d2090c7c284091edd07de13685a3054506a6269851482d3102c12d414791e6240c33e8030827f169c11c41119d66051c74140df8d7e07ea04ec155002d006600b81550a9a005c10580190aaa508c9b781c100871afc12a4019802e028c00c401b96964b1c5a440198a9a082c00b94b1002e055400d8717008612742a680170a021bbc37886f50db2155410586bf10be045c26284c7193a0274407955b0be200649d68235040a4d342cd94448087006c2a680170a021c5c37786f10dea1b642a8855504161afc42f811709721a1c3418c9d00ea315c0b481a92aaa556c0fb80970b4e501406a804306fa081c1628c8b153204445978cdd27b6318c6a0864b0d5242ac06f932b027d04466f0831f18c61b1c088420b8036082a12dc405081a3dda12ac091014608e2121c407081e3dca11ec0910336007c11c41a983523aca11cd55b11fa05440cd421998d632e2021c04500863722105c5370e2d0826051837683f7055490e902c82d305a470481651d6507de20584051e8105a60b481611c6507660aa9492839f30d465c4147833e369203ace31028e01d20e2cda31d02067c03a41a99c66068c6d241a7849e23ca0c9c59b0c8d05260d38316828f068c6d1412b88161cd208bc13b027248440a440df857a206200dc01724fa0e340aa86b70036526c2ad81d30a061a1c0e2401b871a49e493e81550d6e01e403b9495202a0a6a00bc01b002e4a6a068cf5109ce3992060c66f28a5029e8ee805e802f006c38a801681073a1c6528e3880eb1bd4758401b8036051c03a8537007e14cc05391771fa6020c06f8192810700fc053814722ee034429b8533148e020c060811715a62aec47f8ab2822f451438c842f155d0306060811681a3051c03a85371fa600fc29980a722ee020c06080d1025638e49b382c52732440a0d3c19f067506661a086a91a85058e1c181cf1f2a491a0abc6330659052e7a68f86827f2a1c5b58bfb0e4e2f12093c05f002e0e2c38a8710824713842758e6281a31aa4068842f0c7614fca438893111e433c411905502462b24565825b1589048e29084c1231a36445db40d197162ae477b8b86818303440604117946a298c536811714f1037e0a58ba915862d3c5348727171d034629f863b12020342060ca5114be28cc530842d0d261434095853d1a6901d600b853700be051c29980df22ee020c03a842f018218ec29f914501a20e845dd88ff16a1034652a90f714d503060b1814b018203445fa819916cd0346aa1881b0ffe2054093819912262ada060c42f1502297454d95430c6204fc40e407580be005c06f9177028e14cc29b80830dee1be436f81a70352048c9cc939b058a030409d813926ce01f403d807502ae00b40158025022612dc06883c907e2470410385eb187a2a546e589810bae30941328be9215506a65618b9b100a2e3a0d3c1f714d1020e04181a703b206a40fd88ff156a045c5af41fb95b62f8c08bc6a90a1a045c7cd41d9981223fc5b741a7951607640d3408394c62e7c5c28b9101060afc2869211034b0b14792412383ee048c09b918d04122d2a091c62f03f6048c5a28aaf0a7a04ac7264123857e048c0558abb025606920fdcb830e322d0a0fbca6514a2297c0918a6083b318ec5438a5714f210a454990448353) (ReplayFast.packedGroup 6 0x312402a810109a6497a005c001076631f45c14007800e02ea004cb7116e5001e003816d001240847484009808e001c9a880090c0617cc14793a31cdd002694681c0800f011c33c86830d0a159c2b4856d0ce2039c0078cab125214e422380070b9a485418d81711a16096c4de4007801e32ac737800b001e093c0008325040e001c6488d55198a31ec0048cac840f003c2fd86010ace15a413641eba6ee4dfa0d5c0010ace15a42e68c910b86355463d84d31405039e11e8047049e180c2b385f30ad215b4009826701ce48546fa82592042081a073c0471cde011c1338d2526ee1a1404881ab0636039c0fc85fb03d619e438b8713044214e405c81bd0d0619e42818001076615a42b5835f07f210941a59414844319c448641ab8c064d640d542079a163fcc12a41df8ace15a459d41aba45621ea023c0470177309c338890d0a71011e1109351008e02ec686404782da081c86d826903824a0422386830cf2140c0d581df0016093c00080390bf61a1433f85690ad619c4235911d0b06443403f905d008e1c8c86f825f0ebe32fc6468d49245e344a134c6830cf21a14338892903910886301868504422f3caab827f06f60d941338321063108862af822104d21a140078cef0c061a141b483890e2d09a611086790d0a099c65483368443157c13486830cf2003c281856d035217ec2b385690b9a1c5c389835d037a017c69686f3044109a6134826684db44cc20b8321091a3192134c6790bf61c5c190871284cf1a14341811f037e070211dc23b247908de1808236818f159c2b480c684b7000466885731a4103d607380f4840f159c2b682850616081a07ac6030be60a4400083b30ace03d2004c4d3001108de30185f326b20fd2073c001076617cc2b682371dfd002e0058cbf01ce32d212accd1061e33a2119cd1f1a4222fc6374221849e08ca0efc1df199a088466741ab8f4206aa127c001080a101c6a4423d990e4f02119c0010072195c17493b7190e4e8210ac17901e609fc12b421199864e0463c420fa1521c0a100cc4d189e067462441df999a33ca0e4c65d093a14e20d5ccc102be3202023c047008a32120d4c285040104ae00f8067026903d66708d0706cd036632a954a819f01ac03485d2817b167c2e6409fa3fa344204ec2ad1d91026e6ca8336812f0ccc9a08214812b009409c40939d2e385c0ce8e7881071afc19c40198136005c00c8097012a05ec66e908b02aa1afc91588e126ce0d3411b80a30126153c42f868720d206c40db80830df20dcc14885a1013e093c0a3409b802e006404b809502f6337491588e126ce028c04983770a9e217c3438083036241a2049c097012a154c0bd94190a9e005c35f8cdd02aa026c29b8d0102d24d9c1a68237094e508c10b908b0032137c0498c9f196230cc167815902021da42e087e319d606a47c34093802e02540aa809702f6422c0788cdd11c20d340348237013a026c29b942303920df400c82f3093a1b643139449012618ac42780a103960cfc1cc87c70f8a1dcc7c981ab23360b6204dc017012a025c0bd834d046e4d9c00c80a328320ddc04d409d814603c40d8809124f60a24067802d0885026e05186bf02aa137c2a793bf04ce140411e8fb325123d4c14582fe81331aa497786cc812f026c36c8095012e05fc00b85170a6614dc915834d02aa028c034809d01321be437b8373093a24242ff824f04a609cc479831d0385026600b8019012a026404b409da846339a04dc017012a028c1bb8097003202660aa922b254a34fc26f92110a963d3c17b809d1e15025e05e80950032005c91581550d7e028c28085030d021a0c158855f01360cc404b80990ab20ddc37c853708fd026e00c8017012a1afc0aa8503056248ac66e80bd0382071c06c93bf0a72028caad855f013612da06cc53711a601ca067c53100da066a05ec017017a02440aa86bf01464efc06c40bd817a005c0aa86bf03b20b9c0e085010a0606fc025928d28461a0431480ce81b3556c0a340bd802e1f9c158927e813b192c7ab4095802e03d404a81b10a9e037a04ac0f50a9e005c00c809d0d7e055408b80f5012a02f417380a30a0e037c281805107c6020c0db835906e610fc1078268817b153c179849d0c4e11ac29980a30d7e055436c84df0a0e099c281805107c6033c29b91d90aa61a1c8b283591b96326c14290b9042e08cc253812b02d202f40ef8983193e30cc08180d883bf077c7258f751d160cbc7c341df9b9633ac855409581ea153c04a411b84b62de204ac019002e1afc0aa8117012a03d4051809d0a02140c29b8687098a50d485c82551dc60fcc88f807f200a08540ef808306e61be49d68290817b310461b4095802e03d400c809d0a9e075442786bf02aa1b6413385010a0614dc3438683017a480485c809523b20954323826c81eb005c35f8155022e006404e80a30db2137c14a832b00e2556c3b881bd042214dc04d945101ea01cc2a583730dee32cc34480d5062d03d6051955b0d7e434c9b7927b01ea046c03b843b042a42e204dc5370d7e055436c855f0a0e44d40a3937d01ea01cc04d86f908fd084600c832b002e1afc0aa8295014601c43b881bd022e0a1c04e86d909be084403983730df214dc37b849d1b9e0cd42a594511966035419d82c7062e082a163c0d519660b1c5878cdf1a2a))))) (q (q (q (ReplayFast.packedGroup 6 0x16bc2df81aa813b2a9c023c017005e011c29884ad00aa286450489fd143a27bc30686972631011e02a81a9008e1f3c374404780aa00bc24c89e9145e281c01dc6971199005e04e8017146200bc06784ad140a0f5c4fb4017813a00bc24c8047019e12b401d8017029a028429f86a91f8a028c4e440a18a3a028c050414d940605344f5403b940e28bc34b860d15ea00ea023c09d0a3a00bc29c84ad1312095400b820b1e76011a12aca07145e164c4fc420b93d63a744f6409d8a3a00bc2a8809d019e12b423081c700aa082c42f813f097218f41be819f0a7e2c1c1ed8bae833f3b2c6de8705033e538a105cb4117ba2ecc0c490bd17f10006000820a849f00046a6423d800235da11dc001091508de0008dce846700041374231800225c2116c0011171088600084b28433000411842158002136a109c001064508460008f8284130004240420780020c1a100c001091107ae000831c83bf000495f41d780024b020e7c00108b507260008ffe837f0004303409d88560272082c3932aa1027601780cf08c212b42a88499038e015434686e7110a208c08281810312144c07d809d16122cfc86d86310c1a0824363864c820b1a34373887d102e2214411810526723edc5d885dd28f104165c7842f037d033e28e853880f30eb4280402f805e219437e8079019e157a03cc02f020a01e42af410590ca1bf401794630716157c93c80110d1a27ac5018a010c1a4b1431886ab0b72221444192991082208c40a82b3020a0e3ca3e411d857a18f425e87051126223c3d3882320aa0c248dd85210bba451c6e09478814307241724047941e05344f6403baa0228ba017c0470a62219437e802f0076157c05086fd002224f449f8b0d05522f1201dc02f10ca1bf402385310abe00ec050c011178d00ee000838b003245b437e868d0bea4b5c83883fb0bfe17f40c7803b075611a40508011155629b204dc68b178100be43280470a62073c0eb8001088e00641c582dd24f245b435c80a30bea0fec838946b023a443c16284cd005e0b341d783ab0136173441281b91e4e3c8c78f8f151e36195c9de41cf90ca011c29881cf03af017c1c6813e839f000435c86fd0712157c9fd907124f206048f9887d102e00641fd84b90a4e10bc008872d1715054e0a9814683930df409fc13f0591071e0518054837f149c25c885e835746ac5ff41a98c1a18644f240e793aa18bc0734187a8e212a205bc0b70a71060e0c4818682e3551c2ac4139a36e0f3a03ec139027600b403e83c882a30b6c19c411f83120d52087c6ab0b72176c91240d98306036207ac6331046210430785630b72165c17d82990d49036635580d881cf273c4e387191399036631694f2816f4efc02a4047816e011c2af40cf80222812023c7170dfa14e44888046818f208c58140b78a72157c05b93bf00bd02ee000837d05b6070c2d39554816f244438b407b9b62322203cc7170dfa011e00888a91396229c50182a91409005e317863b13e900560088a06802718f4109400f8e2a1662005c6a118a5002620083e0800f1a6c4b14001800e153c00380010aaa13c40678051009e01342b48008800f00040678051009e013433c86830ad23c14003854b0aa20026282810e800f17ec000804b0c02014424b86830cf23c14067804d0ace15a4003854d0a0a25444aa892b0b661742003c0010d0619e4782806700d6146c2af400582e20cf2000c0010aa234940028015000200142a88d250aa61544003800906064d5a004c23726ad001e69283cb004a50249ab40058002152c2a8800a800300042b38569000a15340038c27001e004c86280091ac1004e2a6854f1a4a436c9ab40099aa231142db844d0011003e00380050a9a153c46881ea800f001c002854d1a49001e002854d0a9e001c86d821526ad001e3428007193609fc29b80d906f5001e2a6854f0ada001c0d49356800f15342b485670b9a170c0f5854f000e4a341af8013002e0a8c0078c83038d001e2a685fb0cf216c4003401798ea084423c8200802715a42b385cd00020ecc6708ba4800f08b435485690ace173424e8d61000e3924412400b80020ecc63e94eb000f159c2b492db03bd00162f98671000a127429b800b0aaa480437d80070026005611d90b2802717cc33886fb093a48042fd86790e1600041d986830ad215ac00981ad002a06bc0eb8503007e0d7c4ee83f9129a0fb2009c5fb0cf21c2c116849d2402180c3428013002e14b40eb836913ba272c1c08458802f480430186850a5a06cc1b488e702a2017a009c6790ce2127490086830d0a19fc28188ed03d612749008007008e005a005c005093a00041d986850ace17cc2b4856d0016157c37a85cd00f205b4009928327364eac03d8eff0629004e00985690ace17340e78c911aaa33146ad8c93195a139493240798ad2159c2e682190465011e34286552425002e2998537093a0724a0080c300f201dc2e9855f0dea32ac1194005800a02ea003c5670ad2031c2e680f4800b001400385551a49001600385fb0aaa19e438586010d06180c0058005001e14bc29c80b704fe011c0d540b7836a0d92023c0b711ca054402a400b8aaa436c06340058d0619e428185fb0e160014aab80550355001634186790a0617ec385824f00021a142b4856b023e06fc1af83f90a0a002c0028c611896) (ReplayFast.packedGroup 6 0x1bc437a90390462010c5948b6b0d5218f4125955d0e0206043ca81c1248a508c9d48907150d010e00c84c502aa14041be86bf05b6085411884c7032218bc03c81ff049e23cc12981170382010c48382b3258e0cb45924079858a044415e80930cba4622038c019007e05542808533027e1afc16d81910a6e1b648e4855f058a1f6c07781c10036025463486f90476436c16085a52545009e00c82db070e0db48bc94b905d60d841b1858d11320b140fe801b191605b49d5809680370af43d24013802e22ec038801b002e14dc03c809d002627944ea86a907ae0e04a5e89f50a7a283c283943507de289c5c9891d1441004e00b85370036027400989c707021aa434883d7269e276c449888f1082009c28383d307de541c4f14027938e0e0425e89df0a7a35641a8811c802718bc00b85330a6e006c04e84bd085a183c8a280a102aa140400983d3057a0f5c08789c907de009a050c6a901ce0e04225869125fa40dca5689a5137222445058371019d027650189dd139602741c0844b0d52217c0aa89a30ce612e4280862726564fc44f5955913fd027650189dd0e1e27ea03cc0710036005c00a89d9145e01e403dd195138901e6517853713b227a45038105144a1a8434886d905da4724a9382bf00f2137c0aa86bf0abe0b1405d87db06b6397475182af1b3101e651782bf142614340d240718036005c29b80710dea005405190730d52060431e94ef297e277c9ba89fa80eb268ca6589b680e3006c00b853700e227a44ee80a313be14f4866407182461b540518387212601c43548075140627048c68a0f14f6143440d8d5722e901d6216862f228a2694a6589b880e3424c5178a07138a284c4d783410a1a423200dc0170a6e14cc36c80190322006c38a91c90abe458c3ed803100be1adca45887f2a62081c6518071037601e2018c36d0e19006e00c80170a6e14cc36c807b013a189c8e483710aa205ac6cb803f10be055409f86bf05b6131c262850106fa093c1188215236e0f3c1e9897b006205a412981170382010c14980d5056647b49418c7700ea323c62b8c6303f60c7c29f8c510036437c21d821f16e2046a04ec07b0032064400b85370a661b6404e803f01421bc437a81550d7e0b6c2808231042a0b1408881c1284603d2050c0170a6e02742af87db093200fc26f807b0032064429986d9014212f40a3885f02aa04fc35f8419098a14041be80ef012a070437c823b0c56120c3c182c1033e447c2c7853f00360adc52c4147807e157c3ed801914ba2dfc57d82bf0d7e0b6c1628157150502865ae8aed16b2294c317861107020afc3cb8652813b01ec00c80170a6e0db4644809d02d60b1405080f5a312034615e814e81430b140c094f101460e1c46d83831df9027600c809d002d01ee050807b007e006400b85370a661b64068862723920dc40aa86bf05b6093c118814704a6045c0e08181055618ac07a8010822f508c9d4829281a3028403d803f0032064400b85370a661b6406886f10aa21bd40aa813f0d7e0b6c2808231042a0b14a1a811102920702068c03f0032064429b85330abe217c0aa813f0d7e1064262850106fa03bc0e0818101a250fc2ef860f0c3a2084525909706ad0446a1a955b046e080c77f95590325034624c842d0db20604a1f881d0fd2034430f911f0f0608da068c44f08a60eec0558366814301ec00b85370a66028437886f5022200fc00c86d901a2055435f82db0382093c118814728464ea4129829281a300fc00c818100e246dc0688117085a2c5c9da824b03e9044629985370dea04442a8803f0db20b140aa813f0a020704a1a8149a846327410981491b1104460c08111007e045e31e80f58d52217c09f84b906fa52eca1640a1802e14cc03d80192392157c24c81110c7a03d405093d882232f6c53b8195162d03d621680f50c7a1aa4050955d16250286216860f0142119c52040f597b6212453b4095805e045c04a407b8032005c29b82dd06da03d425e809d0aa200440a68db100f604446c082c502e207142059189187a05b4348850d07ae1aa415e84a90fee1d8c0d48891111e1ffc82a84dd287e11340c280411af906a61b1837d248d05360c0943f0e522254a624123870e3ff207ac019002e0db429b809d0de241cc00c836d013a1b640c0818f0e8a03d480e80191912028c1628bbb14d60af49b440f5885a213440e879b1046364c5ed924501ea2c0c53b8bd70cce09440f98904813b0db48e4933123ee027408bc2c52756440a082c691085a0eec2df952d2225034630786151799033e16d8402816f278450c89cf13fa112c97e94ad134e26ec4168a148143183c055895310b6114a04ecca1047201ca04ac0fb19421f6c1e591c9012900be17a8ca0802f00bc2a8929b002d011e2fb812301a1005e04e8047002e286c5028531146200bc2a88499145a18bc66d8691277e24bc50889d70a1a0e04764934f121e026204ec047002e00bc2a88055003202dc29884ad08c2302c5d08c070c76217c05186bf05b6131c595955f057a0cb42898a8323da04d2023c017005e154424c8047013a117429880a1143227f450e860d0c5e4b14442887d10463e4c329951f269e16bc2dc85bf142e285435d91ab022e0412050c02f002e0274298845d00321a342568499293230245d1860d0c62540444288230c9a)) (q (ReplayFast.packedGroup 6 0x491457b40f5831209f2077c2b7135503a652681c2818b16cc898833f0f65027615e860d0dae18cc125837f01d21b9432d865f013a34c406287bd104620a4a3c8427208103a612586330dae221443e87a710463f3c18494791f82031424c904e81cf18a40df8253034d035625e842d229903262328cf681870adc00040af858a000204fc2cb00010246182934280530064517400d85da027a001c10d256900060008e5d00063c942a7854b02da3c847108029192a06e40068dde805302440018f250a9e3a8c0008e5d02da38840b0854b1e42039479481d10ef61e043ee87e10052145c27d8f1d08e6135424a9411073e3c5a048c4df0053000c792854f0a963c840008e5d02da38840068ddf0372325475180e502c207443c087e10122023c074802908d64a02048c0011cba000c792854f0a963c840b68e21001a377c0dc8c951d4603940b081d10efa42ec0b99455051900a6a11944b088e506c78b400d9d463ca400680291cf501be02f80551ffa0062014c0011cba06ec061806e801b05840ce81da8007000472e804d0a16005c2a98f290006138478e816d000239740d68e7b1e42102c794816f0a16388401a8165020600346cc80f10366372c6ef8ceb08f248ec3a587570e66085c0148c312aa604ba006c035000239740d68e7b1e523c840b78ce5034207540d98dcb1bbe11e491d94290e963c5c39982171861000e0008e5d009a142c00b81ad1cf600340008e5d009a142c00b85531e42102c79481b31b96377c675847901160a9c064874b0e9e1d5c40887d30f8612a42a4860f0c5e000c710803502ca1ccc28a82490d221aa42e4834325f500360008e5d009a142c00b85531e42102c794800d0366377c23c81ad1cf60a9c2239449004a4ad4014400d80023974026850b002e000c0d6860880070244000c13d001a0004790854b0006005c02580a101a9000e00680011e42152c7928f2909ca005c05088ae8003000c000800d0256005a001c0031bbe00040068ea3282e05e47948e7b08f2494c26f84eb268e3c72001c001001a3a8c072804b015e4a34a1180e9002e4844232941702f236c478b8f291cf6000c02f8c55078a085c3a88f1c8007003405780012846119478b80390096005c90881911a124f940e480ff02f203a4751815b09be145c27c8141282a3c743b28217000502be0258001001a366405780e7150502be0258001001a3a8c072849902b607443be90bb01de50cc0578f17088e50d478e8f290abe0f1417e40ef801a021473d80e7a82e005a000c00d1d4603940ad8e21000232ec05ecc2b03a10006710800d1d46039405e8f2527d200347948ea31cf6000426f84eb1e3a039c0de8f1307223bec0bf934681cf00347948e7b1d4603940ad8ddf08f2039c6b681d081cf003400084df027a03567858d3300bd00060068f291d4603940ad813d1a12215c3b287690ebe1f843e1877b03a23c2c06a8f1d01ce377c23c85490a860e0c28e8f13251e0d7400c805f03220002073d28d284603a43148277037a0804a4d40d596d20354a0840bd801a1264a84400d8aa63c840068e7b020e153c7948f2509ca102c86380410ec21d9485d876d0e9a02f4710955301ce3664a278465011e50d439e40e7820e339404281a1279e062c2488259069e0bb41b98f0a817b153c7928f2909ca003473d810700821d943a685531e4205d409580bd1b32339407380eb04ca377a073c40b02be011427280410ebe4abc10b87650fc2039c2268f171862420c78e8f2b08e616f400440e7842e50442558f1d0b92237479540bd8a9e3c940068e7b020e3ca427285531e4234240ba813b0322075c95a802500821d943ef87610f5a1d9c3c680f12892513c12b84471e2e461412c80bf1e3a02f4795911103da0c1476a40d59bbe111ca1140cfa446215a006d28b1c42003478b85531e42153c7948f2509ca102c0d78ddf19d611ec42b8f1d0eca50d43f084471c2100361d9928b001a153caa9400d835e154c79080d5019e10146ef8ceb094a1fdc3f987d50e8e0ef400680c881ab06bc6ef84791e51033e223844d29ce3662061c321064a06e4152409182da3972014c0f11c42024473d81031e52154c2a78f211e4a00640b2840b05da00a40988c2f0ea639743a381b31bbe33ac1324029aaa6512c23280290272030a048c1af1bbe3ca467c8f2108f233ac048944f29ce111c710854f035a3c94aa98e5d02ca139441940cd847e2372029c0531b8a134c08c40bb8e2a522a053c0190aaa153c280805f014e47dc02a40b789fe0d1c1cc409f813e215a050c04d21f102761bf8ccb1a6102661b68018812f430402880cc812b1f843b74093812a242c049409593be00645b1809516ca472452a82b913be0b14785836d00bd0256370809500aa277a04ad29b0e2a2d9404a8aef0716277c00c91f322da221452a88230c362d8c15f82fb24f22d8204acb6524fa2d1431f92d70c822d843718b62812715542a6801680f31a4c1a0809880e31aa43568a128087094c6a9403f844a3b5a013c40f0b01005e00b88bb0027004c00b85370a661b640138a1d143227844fe803f139e4bf41c0844b137602dc1b889a6807f14cc4fe8a1901460e1c17191791412269c28682bf058a0e0c78640278026005c29b85330db2006416d8027007e217c0aa86bf027e131c262837d00e2) (q (ReplayFast.packedGroup 6 0x4e45ae915f13d104e60b480850bbe055c16880330d3a053c2b086d5097a0eec39c86c1027105a60ab882f02d246e40a74085810a12f40a7408582ae0b4434e85610daa05ac042873882d7055c41781692372281ca8787c110d105a63d782d116ba1b3c4f4408582ae3f3c43489e902ae3f3c43480330ac21b542168615108e281c1dd91b907fa2c9c0038837081e138c3f5844f01c2192423b818680af055c00c8a0713d226bc21088390f3e4f42019c15b0066055c34e85610daa10b40a784bd04d60eec45684ed202e133c4178837102e200ca1f8565151e0214092805709c2138c1d2873905a20b4c464954480af055c019814f097a22b4276869d085a015c0709017105e205ca1f883710060eec547849b02d24f3c93b873a82d3053c25e8157202e20dc40184cf006620bc36a856502d21a742b0878f0d8a1ce20b4c1e90cca0bbc3104033829e00cc0adc01913d100ce0ab9017106e200c2b28125115a20bc40b943f010a0eec25e8a8f1f9e13b4267842d0d3a015c20586150ac21b5446480330ede4fe40c5403381c200cc3f08741095202b423b8473108e0e94122872082af00644e24117897a0eec2b2816509ad01d64dd94cb134d00c64d994cb133d003e03a81510062003c1c180230302028c073c8c31775003e0188075070e003c7fe407580620064501403180620dbca1080e700ea00649f88a0681cf028403a803106de3f4c08b4075823600c603a8031003201d438a80af134501d6073814f01ce006403a4117803227fa073c11701ce0d9c091836d02a2060422389ff0142500a0a8c0a123ed045e08b8151029e0db429b8b5d14ee281c64480ab014236aa0a8c715025500c638a8030829f006450341178c5e182c354868f0b7e0af497d878510aa045c1b682dd12c90536714912d14f503662dc850707a6487c06c80df86fa0cfc06f414982620062057c2bf015d051e2df820c827f0d044dd413d8726000203dc07b13b104ee4e392fd013904e634d911709ad04c635f823c82570af405741178682045a091c5370139045e00c89b6813b2d6404e8b5d022e2d6c0918aed0252294c9f894cb16aa039c5584129813a2d741c18b59269e048c576811716b60dbc1288627013a2d741c18b59025247545aa4129912e1f2c0918aed013a2d741c18b59057a1a2c5248ab0824702740914117813a2d7408b8aed13ba028c04e86e100a9027694d871516b602745a88b5924fa2d0c30992d916ad02760948b5b16b2027431892d70146190457686e316ad04a638a884e813b2d0c43f871516b60274a318aec813b2d64322809c82472d7408bc11716b620043068b58822f04a409186a9184252fc558888f0f72045c5aa85bf16b104a635483811122491a091c6a9070220541068ab10d522d6481b85ab11262d6c411874314a6046e05091c8822f0e0408b85330045045e4ee8189125a0d5c529824106e2118a04dc4b5008d008e04d8bc900462c341bf824b0c7a1aa42bc870118422f1c3ca853713fa2d4c92280a10891026e0118b0d127a24fc5e282a911762f1a011c9fd0032008c5e486a9297e223c3928117178e3c24875809b14d9045e0118bc90d5252fc449879b022e29b4922853716a5045e0118bc900321a2c5e093f11789008e00c82dd0322046c45d8bc7022e2ed435b80230eb9046e4fe801902360db40e3411b823627f208ec01b015d046e1c4811b01322f1a08dc117176a50bc5c28bc524f218fc15e8d831785045e08b84df0dc201544fe4117978a49f45c2861325b22f0a088c65f0cb24b8a07cca03057a46544db80f9140a1c548e480ae81f318b46c140e786da3f4c050c5550a9a005a00ec01d01cd010e00e8042802700740094017803a005a04fc01d01f1020600e835880d700741704069803a265a033c01d18b1019600e841e80a700742c54051803a10ea027c01d1235013600e9082809700744824047803a23ca011c01d11dd008600e8434803f020400ec02100a6007400c804b00a2019c247892b12b6007c032806902520db416582bd11b100860298019003e012c0288067091e0074026812900420db40234021803a3e8200fc01d00a60154029804f00310076050806b0ab60144033804b091e007c00e802100462c3c04f893080d7012c026811b0381019e03385530d4d019e091811100a6019c032806900d604c44b6811706ba047425b85370256015208ec05300320644028804d131e15442a586fb023904c6029819700be04ae2a580a0824706c4088c5530221047628080548237014c00c801f003a028c110819a82330e2c094411780ce0194025804d00d201ac61d896c8223013402581c0809f013c02686b9071a35d206ac61501a9014e08888c50a6622dc08b8111118a0144011804b009a01ac2a9854f0a6e123c455812b0a020f2445288af0a76014a08bc1170096013408c889f071a232c354955d0302070208cc387022f045c08888c5003e007499e85330335045e49088b70d4e019408c88cb07060144025806911820b2c15e8f131e1e157429f8116823304443d488c48223044446086e10e2e027a08bc48f11490446460868d0d6a22f435585b900d201ac2ea862d0c1a0194027804b009a0b2c15e809f0e924bec2688709113a0cfc0a8409f80ca01a415e809e821f1c548b1410d858a2a6400041059496) (ReplayFast.packedGroup 6 0x399c0068e3902b200d402293a10e4601cc650875f251a00640de885722da137c02f400d8072021c02b80390006399c0358e87001a034c07b80eb01e200046f18dab007e3d4c0af840b009a11ac23a8f4b22a23d1402c87610eca42ec1ef82b5016101660358e87007e3d4c0018e6702be4902026c0030626399a024cf530006399c0838f551b1a11e47de8040807f153c01c400d8072153c7a9840b0006399c022800d02be00fc6d592af0ebe01ac9208e86807f003401c8f530006399c0af806b1d0e041c0648f45007e378c1d89142807f01ac02b803900064a340db920f1b1a017c01b400d9ea600e40ba821700b200346d580c91e8a00fc22380491eae23747a593bd1ea9012611580491e5d00fe67b8038801b085c01c8175001a111c2268f4500fa02cc0268305007e3d5a006c0591ea6102c0018e6700d63a1c083800d0956363414d87f6801b01647a980031cce01ac7438107007205d47aa8d8d008217243b292b51eae1f8400680cd28223d2a035d28b0071015e01c8d27256a044c0989398809308a4112821f1e163b5c775827b012100e600b81790006399c75c8f551a4e023401c84df026a505c10c802d01fe3a1c27c938924ca3d2c3b280fb0fbe152c94f8f4f1e8a11cc26a40399d72023400b8f5502f2000c7338eb91a4e04d4a0b8219005a009407f8e8700723d2c1e284eb01f64e241e58765253e3d3c3ef80bf1e8900e620a80571621000e05d8f53269202ec7a980d51e9e3d2c1ff804900063ae404680c102e60554693851b28aa108c7a28f57007201ac9d0816702c23cbc71c8329042101ae115821f00d5035605d8f5302e605541e140c182aa000c06081bb253601ba05dc0030a16005a046c0dd017636aa035c06b1e5d000e0aa81ad0a9e3d540d981b50006154c7438e3902063d4c0b28de31e9e102c06d847924760a9c3a5874f088e1d5c3e984a901aa0064097808d292e50d424740d585da465c02f812c801b3cbc10e82270456088c0598eeb1e163d5c76b800d1e8902be12c80ae81673cbc11180b31dad031e1118f2e818305b465040bb9a4e039407180d71e9e3c2c6f19423251a18a41388209250102ce7978d27043a089c1158eeb1e163d5c9fa8232815b11d403dc1af1bc501ae1928eea80a710042038f4b074e3d12006c589076608d469380f700a63d4c03d8e39292e01ac797817b019a3d2c19381df1cce139c006834c80f7162411a8d27022617aa035c053067e009401683b3046a01aca4b934304f601ec043c5531e9d01ee6d581dd040a15bc9a18259003202ca02bc6bb0a3500ee02b803b011a02b41618a308077015c04380a122c601ec05d803b145102ee043808d00ae111c29c807b015a16e434886310c1e2b8c12e8855142220fc40a86b709860f42056c08700ae00ec03dca050d1a233202bc8bb002b015c0468087002a004c29980a11f123f4c056853f1056285200ac0151fa601ea02bc6f700ad01ee512882b140d015e02b854b0aa6005a02bc5330dea0234043807b021e015c500800f01f2272a02bc82b021e015c05d80c70f91015e663814b0a1a015a05dc6f501760df415e8001072e0b141a091c9286e26f203dc533011a10a431880871f12262426f80ad1056030450e8a2515221f2440e9339030201ec2a78ec702aa0764736830d24c901ee00b81cb00f626bc15f839b01be0e7203dc11b23c601ea060c82b085218c404283d711262a4450a40ad804614fc50340138a96004a049c03d134d023604980ad011a27dc4fc811b01aa26d2056c08d117627da046c633015a16fc04689f0815b021c307864d10a61c947ce408d810e1a3427e89a10c1e16bc83e89b515ea0932043c08d0936021c060849b110a021c4fc80ad22c627cc411942a818300444f5408d815a126c04640878936021c056c49b13ee02b44da80c101ab1aa401e8085134222443d88815041a16bc2df89f10d424acc0f18835139202848f140c18936005494d89f8815b126c4fb811b012700f44d04087810e023682f89ea810f21f47c9808587064d3a01ec259014202ba00ac715002900ce5128033143900de5078085006e00f2042c0371176284a031c6170d1e0e0412386350b6641947cf93f7243e223c1d1882f0f7244fc2bb883b06a6018c0f2808d05ae53ea01bca0f006e26e460f89cc80af283c02b8a130e2a0af400082c5239226e48ca89cd0182478a02bc0a10706283c15e800108d614dc04989430c1e41dc24d8d4f10a23d7c25f8387139900f65088a13258a1c94429942b25b2283201bc0371422183440089cc806f273408d89a5089614dc04940138aa6004a019c157006600a401b803d049900ce29b8032806f00645184033829e00cc01b801913b100de0ad83bb085a015c0ab8251010a207440d87290ffe221c04385e5006e28c2042c05704a249b40ad403786de189c88a40338066055c042857301aa1ff401b8b5d13d2021e25e8a8e806f03543fe87e5006602142b9815703ce15c401b82d100ae096434e842d029e12f48f58a8f022e135c22780e1081e232439790bb279e02b404386da81ab053c0ab82d10d3a158436a84bd0e7200cc0428139102e3f847eb842d0ae216bc12588470b2228ac0b48a1323a627e423b86c101a905a626f807082733f3c40b8b5d13d221a42f6915e810b02142f68169102e)))) (q (q (ReplayFast.packedGroup 6 0x11602280518236021a022c0450082005c039805f039600a400985370236006c0288b1315ee292c21687370fda1e7c082405180a2296c8fc8a7280a30e0426f824700d6027448a891911d62d2c028806316f1011600b80730082072c01485370236006c00a8367008a2dcc0358b3080e702847fe81b102a101ae1c080f4808b046c00a803d06cd00a6050811b0219006e2998029002a02845ff801b165a287400c805f05da14dca928b6f048e008c604869b0776287415f82bb1c4a2e8c3cc84570ff60bc4602401b8052006c00c8a1c8053011400d80a10a6600641c3909300e9006e0508533023614dc7fe836d02a232240c781b1002e00a4162801b27ca322a022c63d00d614cc0118537023601141c080150d5240d44498891111e225c86787e90f36208c3ff87b90f961a441c0807d00e6091c1a9866b0f2202245fd896914322dac1dd85c501562284a6484d7249e1142044caa9012501f603e8cfd057a1e1203ecbfb202e2daa035c0450702005400c86a9206a224440a8533137628540a38a18808b01142998019139d011600a811b0a6e14cc5228af100462c9459482bf1d4d0056050801502360b1406180a1002a046c299811d00d6011405080150c3e4cc408d853700fa296c8fc8a4a80fb028400a811b025501ae0508015023601ac0958a7280d7028430f8015266201ac0578b1280d701140508533004614dc04e81830312187c00a933100d618d4317863b17a62e2c22b838101cd01ae03e8bda808b0054020c11b00530b14020806a802b00640508fd301120dbc29b800b002a04a44f492fd138d005601480130a6e1a8400a808b286a123ca1180452566115420e91ed01d9011601480a1008a3f4a045c02901423f4c3509183008b09e402240898052021e1628045857a01aa014c029008a00644ea8a0325fa002a041c0a3134901160508fd306de14cc00780290a6e016400c804514320d040a680a3141d01f615f81230046042c58b407b8d5240d444787b906a60b5441d810916fa224c3d3926b27ee21ac08880b70f2a178415b921b10f2058c045834501ae07443bd877d0e8e1dac3c3923b031a532439882750c2e07bc131407382ee2a1a035c0a1000100ee00c805f0076063c0a8805480cf020c030c3490696007a02dc3790005016600c800a80a7026402f4025804a00ac35f8152801701644dd800b136a014c4e283d7136d002e02989c500b626c403089b900ce26cc03589b70702115c4df8073002e145c48e86bf02aa26f4680800a80e7014c03089b908ae26fc4e289b70a9e1a4406c89c080d7019c02c853880cf01844dc805b1362014c4e28537235a270c35189be80c301644dd8053138a14f47c089c30a6e26cc4db842d14f61a44286881b1a6a202413091a080b72704030888f0e4a016a030c053010a271202dc05b00a6028402c89bb138a14dc4d989b7010a00f4447899d20aa52d4905405ba58a270a02cc9b700a6271402c86a90a62237c4d940598a66270a02bc3770005014e99789b6809f2f2c0338338809b0b14020800080930344000404593ca00f44cf4041857a03ba006c673001900fe34d81168077049c08c401d8d02007201cc66f054100d635f8218805f19dc3408502801b19ec10340098032334c1b940038012000c0468eb8800700240018de301b6021a001c00900b6034c01c8f530006399c006802f035e023c7438d8d2896525c08a402f801236ac07080868013000c00480391b19002600480391ea6000c733800d1c72040401790c7006a085c01d8009005e01643fb803900060034a4b801702f6154c7aa8f4f007e378c0758c31035e029a01fc0391ea6003471c80031cce11ec70887cd1e9500d6004802f00723d4c0018e67001a38e40808159006a0114391875f008100ee004802f0006399c0068e39020200d4797815d00723d4c0018e67001a38e40ac80b3292e15ea017c0391ea6000c733800d1c7204040ac840b080e103c0298f4f1e8a3d5c017809f02821d843aa803b21d21444688403b88ba4ab2004c0391ea6000c733800d1c72013c7a580090ec64a5a004c00d1c72000c73381590efe1fdc00481d11d710026043800900763a1a004c0391ea6013c7a58401001a00fc02694970006399c71c810102b200d40228f55009211cc6f184a9008200243b285b921023d5c95580b28077126401c8f53009e3d2c20080ad094a12a401d81af091d013e01c8f53001a38e401f804d292e000c7339435088e11946d5804f00ae3a1c02c873f052e01ea02cc0031cce00349288e3880af0404a2d90b10081013e01c8016809b000c733800d011238e201fc0390006363201cc0031cce003471c81590a9e3ae404680bd007200fc7a540398a9e00347aa802f1e9e01cc01c80611d7202340018e671c7204040ac847309d62da40a08de30eca508c3f083c0807f00342a78ca100e600e420a803f0b0e03cc02780c71dad00fe01c854f1d7200043c5910304360c7c77540398a9e3ae404680031cce003471c8159006a011401c8de3009a00bc0398ca11e9e00fc7aa847921be42ac22382bd23be3c2a026c54f1d7202340018e67001a38e40ac8035008a01349d040398072013601f854b1e9d00fe2a78eb9011a000c733800d1c7205641ff84051e963d141d380bd0a9e003494f80728073153c75c808d0006) (ReplayFast.packedGroup 6 0x4e01180070032002409884c702aa004416d85170082146400f805301060a1413c81f3008e032c00980fc801300640298023000e0044041800d02aa1afc16d8681005e142400a8319010e4a8c13c81f9003a0024044829e8013004c00440158046001c0aa802f0a2e0064029801101060034002854f00c231fc66481a3002a311a006c25902aa1afc26f82db03220bb41858301001a4a8c010802f02f2145c09a802d005603fc14f83cd1a7a325c6718d191ac6051411185730ece1e340f840218432075c00b4015817200a2006c501045a1422004ccbd0019000e01a8d451ba639546768e0e8003000c0508001009900160118dad0029000601182510872001413c80a100020af400640059c2a0064051807104a2411c0c0943d00b200140048021004e003431980250dfe00c444784270e4a40bc1268084806318f437f8891111e225c40a90550f964cdc03e88b1116a04fc1c1868d03321c7405b8f9b041e143c901402780e6284c50483830d260d040cc863d111a1e4c03c8d6b01c6009a010c00d0c5601c4010802507060af41a0820e804b015c67d850d140d00860398cff1425002670a8019287a028c4c480a104a2411c0c790750146003415e800123da4eb4117841b188601a4247913503ee4fbc04b8b10800b0944823818f1c2a00641c380a3287a10e402c82e30dbe07840028989001a028415e8001050200948f693ad009604cc845900f286e287c121400584a2411c1718e15070e10e400680a1000a0a740d78008800b028400c802500421af40028b2e804350dc01040258cde001401c4021943e3e3200ac0150005006e257801a801b028494d802123e621f47e78025145e00540068011233e2cfa012c42b0043028401080a3008a00cc0248381004a1aa4381888f0f724154018803d023e016a019c84f00410096018803d0066014429f8024806700c401e927d0092008422b803b0d5e028c022824b0c7a458402d40318042130c36e814900b50086010802580460122010c6fd000e016a00ec0810a2e001a005c1f30015005600c8221000d00460518006801f06440f5831f0135002e26380210039000e01180310006003c01b808500ae1aa41c0824b0c7a52fc03d8891111e01d440a87b927f2002c83e85af1f5201aa007c00f0062000c02b806b25fa002c042907d00ea091c1c0863d00f5003e00180570d5200c41c085af001e00cc60f800b05b6088403e806b002221cc43590cf1f26405c832948700be019c8d680628023055434785af1ad21b2419f850b25463784280400f8142000c02b86a900620e0400a800f230a492420e8003001e0b6c2d780570d52009409884c702aa01040084025801e000c16d85af0d7e015c3548155002205f40ea804e8023005c035850b0d221b22001c023007e00440018a2521d6221441193e7145d000e0018025006d00460088030807f028400a4011a3e6004443e403193aa00c401189d880630174037401184960e14a5440038d5a015c503850d0006002c83e85af1ae5000e503801105da000c01880251426015c128868b00160d045038e2910da300482390550e4a28740c08978804b028c02b868d140e0044007918504420b6c83e83b3083a287425e86e711061ffc26b84dd0a16048400b895f0101008e050929a801b003400b8019001a00fc28580a100aa2a2c00384df00461a348f98003110621f41b587ff1f9e055435f8025039a022c0988c971abe533c0a1408b965a12e43618374804b33247658e55043215140678e0e801b001c01f91f31106205400c81d303220b6c0aa80290a9e217c01780250a0200340208417078e0f9c5ff80c51809015650e8007207209640518014800f001c02a4089800e0b7a043c00719dd021600383be8107001c1bc407d800e286a03ac007135901ce0038a1080df001c4eb406b800e2812033c0071451018e00389f680bf001c4f3405b800e28b202bc007146101460038bae8093001c60e4045800e2cf201fc007181500f60038c068077001c60b4033800e288a018c00706ed00a600385388037145c1f195630366140200ac00700b5003e003805680133d9409e8eca800f028494d853700a600cc0148007001200640058c1f139500260038009007600a4005801b00660054354834125fa2dd40a689d1139200dc30a83bb08ae0a0a004c007006600a400c813b0015001e014803306de001c01d8030800f00a400c836f006600a400a800b000e532c1b340078052002c00d851d001e10b41b780330c2a0eec003881d10361ca486787e90ffe0be444a8fab202e113c8f5803f010a226c20685c501c20f5c85540078052002c00d851d001e0dbc0198a7b0106421ca1f83bb0c2a10b425e81e9007a10841fe8007106e02a405287eb1006113c2b2840b024a12a404a8008806700a400d851d002a0064019403b8052006200fc03b003d01060ea808100770f7403340359a2a3b12014c0290142004c29b811b00360054022854f2902014402082c5009210b401d86a900a60e0c01a8181235e017a01ac6d9260e343c01a8ca280bf5004a0b8c3d19660cec8188405089a06f40dd84a91b1e35fc6b787f3039a0c42029c0a1000500ee0208051014201142a78029002614dc08d801b0a3a017c029806f00764cc40a88c89037a4f9453a81371309012616280a10091)) (q (ReplayFast.packedGroup 2 0x5c020802907ce006c0298011010613140218647039d003602980230022020c16585748007014c01180110106001c00c80090262131c0068155000a0b6c27b85170a32010400f80e90026317400780cb016a000c03680288007034c03b851909be01940148cb31a8a00d422380032822335466f8fbb0fed) (q (ReplayFast.packedGroup 1 0x554002801905b6002409884c7098a010c0018501002e0754020807f08261044014800f256e002c006400f800a008c00381550a02006416d8131098e) (ReplayFast.packedGroup 0 0x80a100a6008c0088083000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34394 : (runProg 6 (evenMask 217) (s34394,get4 s34394 0) p34394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z238 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3979 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4011 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4515 := (m.poolC true [38, 41] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h23 h30 h32 h46 h60 h64 h78 h79 h87 h91 h96 h106 h110 h111 h112 h120 h124
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u27 := (R u91 Z1341 91)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s34394 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z911,(R (R Z4863 u78 78) u106 106),Z911,Z911⟩,⟨(R u4 Z1827 4),(R Z5828 u120 120),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2747 117),(R Z7058 u30 30),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z174 68),Z3875,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1117,Z5164,Z1117,Z1117⟩,⟨Z2007,Z6174,Z2007,Z2007⟩,⟨(R u121 Z2940 121),(R Z7356 u30 30),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4404,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1326,Z5534,Z1326,Z1326⟩,⟨(R Z2237 u111 111),Z6470,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3233 u64 64),(R Z7645 u30 30),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z599,Z4692,Z599,Z599⟩,⟨(R u32 Z1557 32),Z5707,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2602,(R Z6769 u30 30),Z2602,Z2602⟩,⟨Z3472,(R (R Z7831 u64 64) u111 111),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3741,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u4 Z982 4),(R (R Z4890 u78 78) u120 120),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u68 Z1863 68),Z5958,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2785 117),(R Z7117 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z228,(R Z4002 u78 78),Z228,Z228⟩,⟨(R u23 Z1137 23),(R Z5330 u106 106),(R u23 Z1137 23),(R u23 Z1137 23)⟩,⟨Z2046,(R Z6254 u30 30),Z2046,Z2046⟩,⟨(R u121 Z2977 121),Z7432,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z440,Z4510,Z440,Z440⟩,⟨(R u91 Z1373 91),Z5557,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2316 u46 46),(R Z6562 u30 30),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3323,(R Z7677 u64 64),Z3323,Z3323⟩⟩,⟨⟨Z657,(R Z4757 u78 78),Z657,Z657⟩,⟨(R u1 Z1663 1),Z5730,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2648,(R Z6839 u30 30),Z2648,Z2648⟩,Z3536⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3789,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1023,(R Z5105 u106 106),Z1023,Z1023⟩,⟨(R u117 Z1914 117),(R Z6018 u111 111),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2843 117),(R Z7144 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z279 u78 78),(R (R Z4036 u78 78) u120 120),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u32 Z1202 32),Z5371,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u57 Z2095 57),Z6330,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u60 Z3060 60),(R Z7460 u64 64),(R u60 Z3060 60),(R u60 Z3060 60)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4566 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z5586,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨Z2418,Z6634,Z2418,Z2418⟩,⟨Z3376,(R Z7743 u30 30),Z3376,Z3376⟩⟩,⟨⟨(R (R u79 Z753 79) u111 111),(R (R Z4795 u78 78) u120 120),(R (R u79 Z753 79) u111 111),(R (R u79 Z753 79) u111 111)⟩,⟨Z1736,(R Z5762 u106 106),Z1736,Z1736⟩,⟨Z2678,Z6889,Z2678,Z2678⟩,Z3596⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3835,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1095,Z5139,Z1095,Z1095⟩,⟨(R u110 Z1965 110),Z6082,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u57 Z2920 57),(R Z7250 u30 30),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z347 4),Z4186,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1271 121),Z5407,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,(R Z6398 u64 64),Z2194,Z2194⟩,⟨Z3158,Z7567,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z557 4),Z4619,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1495,Z5675,Z1495,Z1495⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6710 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,Z7789,Z3424,Z3424⟩⟩,⟨⟨Z859,(R Z4841 u78 78),Z859,Z859⟩,⟨Z1790,Z5791,Z1790,Z1790⟩,⟨(R u53 Z2726 53),(R Z6991 u64 64),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3647⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3719,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R Z4868 u78 78),Z917,Z917⟩,⟨(R u4 Z1834 4),(R Z5834 u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2753,(R Z7072 u30 30),Z2753,Z2753⟩⟩,⟨⟨(R u1 Z182 1),Z3879,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1121,Z5170,Z1121,Z1121⟩,⟨Z2016,Z6202,Z2016,Z2016⟩,⟨(R u121 Z2945 121),(R Z7369 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4474 u106 106),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1330,Z5541,Z1330,Z1330⟩,⟨(R Z2241 u111 111),(R Z6492 u64 64),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3244,(R Z7650 u30 30),Z3244,Z3244⟩⟩,⟨⟨Z609,Z4705,Z609,Z609⟩,⟨(R u91 Z1592 91),(R Z5712 u106 106),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2609,(R Z6783 u30 30),Z2609,Z2609⟩,⟨Z3491,(R (R Z7841 u64 64) u111 111),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3756,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u4 Z989 4),(R Z4896 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1874 53),Z5974,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2789 117),Z7126,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z244,(R (R Z4011 u78 78) u106 106),Z244,Z244⟩,⟨(R u23 Z1151 23),(R Z5336 u120 120),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z2055 u48 48),Z6274,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u60 (R u57 Z3000 57) 60),Z7439,(R u60 (R u57 Z3000 57) 60),(R u60 (R u57 Z3000 57) 60)⟩⟩,⟨⟨Z453,(R Z4515 u106 106),Z453,Z453⟩,⟨(R u91 Z1377 91),(R Z5562 u120 120),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2321,Z6570,Z2321,Z2321⟩,⟨Z3337,(R (R Z7686 u64 64) u111 111),Z3337,Z3337⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4762 u78 78),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z5742,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2661,(R Z6846 u30 30),Z2661,Z2661⟩,Z3543⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3803,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u53 (R u23 Z1036 23) 53),Z5110,(R u53 (R u23 Z1036 23) 53),(R u53 (R u23 Z1036 23) 53)⟩,⟨Z1925,Z6030,Z1925,Z1925⟩,⟨Z2865,(R Z7160 u111 111),Z2865,Z2865⟩⟩,⟨⟨(R Z303 u15 15),(R Z4047 u78 78),(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R Z5376 u106 106),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R u121 Z2126 121),(R Z6348 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7482 u64 64),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z523,(R (R Z4574 u106 106) u120 120),Z523,Z523⟩,⟨(R u91 Z1422 91),Z5657,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2426 u15 15) u48 48),Z6654,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3384,(R (R Z7751 u30 30) u111 111),Z3384,Z3384⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),(R Z4815 u78 78),(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨(R Z1760 u106 106),(R Z5767 u106 106),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u60 Z2684 60),(R Z6907 u30 30),(R u60 Z2684 60),(R u60 Z2684 60)⟩,Z3617⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3854,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R Z1100 u30 30),Z5147,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1973,Z6118,Z1973,Z1973⟩,⟨(R u57 Z2927 57),(R Z7264 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4290,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 Z1279 121),(R Z5414 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2199,(R Z6410 u30 30),Z2199,Z2199⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),Z7586,(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4635 u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1499,Z5682,Z1499,Z1499⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6724,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,Z7797,Z3430,Z3430⟩⟩,⟨⟨Z882,(R Z4848 u78 78),Z882,Z882⟩,⟨Z1802,Z5805,Z1802,Z1802⟩,⟨(R u53 Z2732 53),(R Z7008 u64 64),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3727,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u91 Z952 91),(R Z4874 u78 78),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u68 Z1848 68),(R Z5858 u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2757 53),Z7087,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z206 65),Z3883,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1125,Z5181,Z1125,Z1125⟩,⟨Z2026,(R Z6222 u111 111),Z2026,Z2026⟩,⟨(R u60 (R u57 Z2949 57) 60),Z7406,(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R u65 Z421 65),Z4494,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1334,(R Z5546 u106 106),Z1334,Z1334⟩,⟨(R u60 Z2256 60),Z6510,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨(R Z3261 u111 111),Z7658,(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u79 Z638 79),(R Z4719 u120 120),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u32 Z1612 32),Z5717,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2618,Z6798,Z2618,Z2618⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3776,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1004 68),(R Z4903 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u53 Z1888 53),Z5983,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2809 53),(R Z7131 u30 30),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z251,(R Z4017 u78 78),Z251,Z251⟩,⟨(R u23 Z1155 23),(R Z5353 u106 106),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R u112 Z2065 112),Z6294,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u57 Z3011 57),(R Z7447 u30 30),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z464,(R Z4540 u120 120),Z464,Z464⟩,⟨(R u91 Z1387 91),(R Z5573 u120 120),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u112 (R u110 Z2376 110) 112),Z6602,(R u112 (R u110 Z2376 110) 112),(R u112 (R u110 Z2376 110) 112)⟩,⟨Z3352,Z7703,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z734 79),(R Z4785 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨Z1706,(R Z5749 u120 120),Z1706,Z1706⟩,⟨Z2667,Z6854,Z2667,Z2667⟩,Z3566⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3826,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1058 117),Z5127,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z1946 u46 46),Z6046,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2882,Z7191,Z2882,Z2882⟩⟩,⟨⟨(R Z330 u87 87),Z4158,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R u57 Z1242 57),Z5382,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2140,(R Z6362 u30 30),Z2140,Z2140⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7500 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z532 79),Z4600,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1464,(R Z5663 u106 106),Z1464,Z1464⟩,⟨(R u112 (R u110 Z2494 110) 112),(R Z6670 u64 64),(R u112 (R u110 Z2494 110) 112),(R u112 (R u110 Z2494 110) 112)⟩,⟨Z3405,(R (R Z7760 u30 30) u111 111),Z3405,Z3405⟩⟩,⟨⟨(R (R Z780 u15 15) u48 48),(R Z4820 u78 78),(R (R Z780 u15 15) u48 48),(R (R Z780 u15 15) u48 48)⟩,⟨(R Z1764 u106 106),(R Z5778 u106 106),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2715 u120 120),Z6940,(R Z2715 u120 120),(R Z2715 u120 120)⟩,Z3632⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3861,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1105,(R Z5152 u106 106),Z1105,Z1105⟩,⟨Z1981,Z6138,Z1981,Z1981⟩,⟨(R u121 Z2932 121),(R Z7292 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u68 Z371 68),Z4309,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1296,Z5524,Z1296,Z1296⟩,⟨Z2213,(R Z6446 u64 64),Z2213,Z2213⟩,⟨(R u110 Z3198 110),(R Z7633 u30 30),(R u110 Z3198 110),(R u110 Z3198 110)⟩⟩,⟨⟨(R u68 Z580 68),Z4673,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1544,Z5693,Z1544,Z1544⟩,⟨Z2573,Z6734,Z2573,Z2573⟩,⟨Z3451,(R Z7805 u111 111),Z3451,Z3451⟩⟩,⟨⟨Z890,(R Z4853 u78 78),Z890,Z890⟩,⟨Z1813,Z5810,Z1813,Z1813⟩,⟨(R u117 Z2737 117),(R Z7021 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3735,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z973 4),(R (R Z4879 u78 78) u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1857 68),(R Z5865 u120 120),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2761 53),Z7109,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z3978 u78 78),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u23 Z1130 23),(R Z5188 u120 120),(R u23 Z1130 23),(R u23 Z1130 23)⟩,⟨Z2030,Z6234,Z2030,Z2030⟩,⟨(R u57 Z2953 57),Z7425,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4499 u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1338,Z5551,Z1338,Z1338⟩,⟨(R u112 Z2275 112),(R Z6532 u64 64),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3317,(R Z7670 u111 111),Z3317,Z3317⟩⟩,⟨⟨Z645,Z4731,Z645,Z645⟩,⟨(R (R u32 (R Z1629 u30 30) 32) u64 64),Z5723,(R (R u32 (R Z1629 u30 30) 32) u64 64),(R (R u32 (R Z1629 u30 30) 32) u64 64)⟩,⟨Z2639,(R Z6828 u64 64),Z2639,Z2639⟩,Z3530⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3783,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1012 68),(R Z5084 u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u117 Z1907 117),Z5998,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 (R u23 Z2819 23) 53),(R (R Z7136 u30 30) u64 64),(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩⟩,⟨⟨Z270,(R Z4026 u78 78),Z270,Z270⟩,⟨(R u23 Z1186 23),(R Z5363 u106 106),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2083,(R Z6310 u30 30),Z2083,Z2083⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7452 u30 30) u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4549,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u91 Z1391 91),Z5579,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u110 (R (R Z2399 u78 78) u106 106) 110),Z6622,(R u110 (R (R Z2399 u78 78) u106 106) 110),(R u110 (R (R Z2399 u78 78) u106 106) 110)⟩,⟨Z3359,(R Z7726 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),(R Z4790 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1724,(R Z5756 u106 106),Z1724,Z1724⟩,⟨(R u60 Z2671 60),(R Z6873 u64 64),(R u60 Z2671 60),(R u60 Z2671 60)⟩,Z3591⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3830,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1076,Z5133,Z1076,Z1076⟩,⟨Z1954,Z6070,Z1954,Z1954⟩,⟨(R u57 Z2914 57),(R Z7226 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z340 4),Z4170,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1256 u27 27),Z5392,(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨(R Z2159 u46 46),Z6379,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7533,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4607 u120 120),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1472 u30 30),(R (R Z5668 u106 106) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u112 Z2498 112),(R Z6686 u64 64),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3417,(R Z7773 u111 111),Z3417,Z3417⟩⟩,⟨⟨(R u1 Z814 1),(R Z4825 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1782,(R (R Z5784 u106 106) u120 120),Z1782,Z1782⟩,⟨(R u53 Z2721 53),(R Z6972 u30 30),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3639⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3866,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1113,Z5157,Z1113,Z1113⟩,⟨Z1986,(R Z6158 u111 111),Z1986,Z1986⟩,⟨(R u121 Z2936 121),(R Z7333 u30 30),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z378 68),Z4373,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R Z1313 u30 30),Z5530,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2223,(R Z6455 u30 30),Z2223,Z2223⟩,⟨(R u110 Z3204 110),Z7641,(R u110 Z3204 110),(R u110 Z3204 110)⟩⟩,⟨⟨(R u68 Z587 68),Z4686,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5698 u120 120),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2585,Z6746,Z2585,Z2585⟩,⟨Z3458,(R Z7811 u64 64),Z3458,Z3458⟩⟩,⟨⟨Z901,(R Z4858 u78 78),Z901,Z901⟩,⟨Z1817,Z5823,Z1817,Z1817⟩,⟨(R u117 Z2741 117),Z7038,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3713,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z913,(R (R (R Z4864 u78 78) u106 106) u120 120),Z913,Z913⟩,⟨(R u4 Z1828 4),Z5830,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2748 117),Z7059,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u1 Z176 1),Z3876,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1118,Z5166,Z1118,Z1118⟩,⟨Z2009,Z6178,Z2009,Z2009⟩,⟨(R u121 Z2942 121),(R Z7357 u30 30),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4406 u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1327,Z5537,Z1327,Z1327⟩,⟨(R Z2238 u111 111),Z6486,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R Z3234 u64 64),(R Z7646 u30 30),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z605,(R Z4693 u120 120),Z605,Z605⟩,⟨(R u32 (R u23 Z1562 23) 32),(R Z5708 u106 106),(R u32 (R u23 Z1562 23) 32),(R u32 (R u23 Z1562 23) 32)⟩,⟨Z2606,Z6770,Z2606,Z2606⟩,⟨Z3475,(R Z7834 u111 111),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u4 Z984 4),(R Z4892 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u68 Z1864 68),Z5962,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2786 117),(R Z7118 u30 30),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z236,(R Z4006 u78 78),Z236,Z236⟩,⟨(R u23 Z1143 23),Z5331,(R u23 Z1143 23),(R u23 Z1143 23)⟩,⟨(R Z2051 u48 48),Z6262,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2979 121),(R Z7433 u64 64),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z447,Z4511,Z447,Z447⟩,⟨(R u91 Z1374 91),Z5558,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2318 u46 46),(R (R Z6565 u30 30) u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3327,Z7680,Z3327,Z3327⟩⟩,⟨⟨Z663,(R (R Z4758 u78 78) u106 106),Z663,Z663⟩,⟨(R u1 Z1672 1),Z5731,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2649,(R Z6842 u30 30),Z2649,Z2649⟩,Z3538⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3791,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 (R u23 Z1027 23) 53),Z5106,(R u53 (R u23 Z1027 23) 53),(R u53 (R u23 Z1027 23) 53)⟩,⟨(R u117 Z1917 117),Z6022,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2844 117),(R Z7151 u64 64),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4042 u78 78),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R (R Z1229 u87 87) u96 96),Z5372,(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨(R u121 Z2121 121),(R Z6338 u111 111),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u60 Z3061 60),(R Z7467 u64 64),(R u60 Z3061 60),(R u60 Z3061 60)⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R Z4568 u106 106),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u60 Z1409 60),(R Z5653 u106 106),(R u60 Z1409 60),(R u60 Z1409 60)⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6642 u111 111),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3378,(R Z7746 u30 30),Z3378,Z3378⟩⟩,⟨⟨(R (R u79 Z754 79) u111 111),(R Z4797 u78 78),(R (R u79 Z754 79) u111 111),(R (R u79 Z754 79) u111 111)⟩,⟨Z1738,(R Z5763 u106 106),Z1738,Z1738⟩,⟨(R u60 Z2680 60),Z6892,(R u60 Z2680 60),(R u60 Z2680 60)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3837,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R Z1097 u30 30),Z5140,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1966,(R Z6090 u111 111),Z1966,Z1966⟩,⟨(R u57 Z2921 57),(R Z7252 u30 30),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4188,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5410,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2195,(R Z6400 u64 64),Z2195,Z2195⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7568 u30 30),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z560 4),Z4626,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1496,(R Z5676 u120 120),Z1496,Z1496⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6712 u64 64),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,(R Z7790 u64 64),Z3425,Z3425⟩⟩,⟨⟨Z864,(R Z4844 u78 78),Z864,Z864⟩,⟨Z1796,(R Z5792 u120 120),Z1796,Z1796⟩,⟨(R u53 Z2728 53),(R (R Z7000 u30 30) u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3722,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u23 Z924 23),(R Z4870 u78 78),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u4 Z1836 4),Z5837,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2754 53),Z7073,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u1 Z186 1),Z3880,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1122,Z5171,Z1122,Z1122⟩,⟨Z2022,Z6206,Z2022,Z2022⟩,⟨Z2946,(R Z7387 u64 64),Z2946,Z2946⟩⟩,⟨⟨Z410,Z4480,Z410,Z410⟩,⟨Z1331,(R Z5542 u106 106),Z1331,Z1331⟩,⟨Z2242,(R Z6494 u30 30),Z2242,Z2242⟩,⟨(R Z3258 u111 111),(R (R Z7651 u30 30) u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z620 u15 15),(R Z4714 u120 120),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u79 Z1595 79),(R (R Z5713 u106 106) u120 120),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2610,Z6784,Z2610,Z2610⟩,⟨Z3493,(R (R Z7847 u64 64) u111 111),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3757,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z990 4),(R Z4897 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1877 53),Z5978,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨Z2806,(R Z7127 u64 64),Z2806,Z2806⟩⟩,⟨⟨Z248,(R (R Z4012 u78 78) u106 106),Z248,Z248⟩,⟨(R u23 Z1152 23),Z5338,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z2056 u48 48),(R Z6282 u111 111),(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u60 (R u57 Z3001 57) 60),(R Z7443 u64 64),(R u60 (R u57 Z3001 57) 60),(R u60 (R u57 Z3001 57) 60)⟩⟩,⟨⟨Z459,Z4520,Z459,Z459⟩,⟨(R u91 Z1378 91),Z5564,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u110 Z2328 110),Z6578,(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨Z3339,(R Z7687 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4764 u78 78) u120 120),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1694 65),(R Z5743 u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2663,(R (R Z6847 u30 30) u64 64),Z2663,Z2663⟩,Z3559⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3806,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u53 (R u23 Z1038 23) 53),(R Z5111 u120 120),(R u53 (R u23 Z1038 23) 53),(R u53 (R u23 Z1038 23) 53)⟩,⟨Z1928,Z6034,Z1928,Z1928⟩,⟨Z2878,(R Z7162 u64 64),Z2878,Z2878⟩⟩,⟨⟨(R u79 Z309 79),(R Z4048 u78 78),(R u79 Z309 79),(R u79 Z309 79)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R Z5378 u106 106) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R u121 Z2128 121),Z6350,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u60 Z3074 60) u64 64),(R (R Z7487 u64 64) u111 111),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z525 79) 91),(R Z4582 u106 106),(R u91 (R u79 Z525 79) 91),(R u91 (R u79 Z525 79) 91)⟩,⟨(R u91 Z1423 91),(R Z5659 u120 120),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u112 (R u110 Z2491 110) 112),(R Z6662 u111 111),(R u112 (R u110 Z2491 110) 112),(R u112 (R u110 Z2491 110) 112)⟩,⟨Z3385,(R (R Z7753 u30 30) u64 64),Z3385,Z3385⟩⟩,⟨⟨Z758,(R (R Z4816 u78 78) u106 106),Z758,Z758⟩,⟨Z1761,(R Z5774 u106 106),Z1761,Z1761⟩,⟨Z2696,(R Z6916 u64 64),Z2696,Z2696⟩,Z3619⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3858,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1101 u30 30),(R Z5148 u106 106),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1977,Z6122,Z1977,Z1977⟩,⟨(R u57 Z2928 57),(R Z7271 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4293,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1280 121),Z5417,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2207,Z6418,Z2207,Z2207⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z7596 u30 30) u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u4 Z566 4),Z4645,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1531,(R Z5683 u120 120),Z1531,Z1531⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6725,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3441,(R Z7800 u111 111),Z3441,Z3441⟩⟩,⟨⟨Z885,(R (R Z4849 u78 78) u106 106),Z885,Z885⟩,⟨Z1803,Z5806,Z1803,Z1803⟩,⟨(R u53 Z2734 53),Z7009,(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3729,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u91 Z958 91),(R Z4875 u78 78),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R u68 Z1851 68),(R Z5859 u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2758 53),Z7095,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u65 Z207 65),Z3884,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1126,Z5182,Z1126,Z1126⟩,⟨(R Z2027 u111 111),Z6226,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7411,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R u65 Z422 65),Z4496,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1335,(R (R Z5547 u106 106) u120 120),Z1335,Z1335⟩,⟨(R u60 Z2258 60),Z6514,(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨(R Z3263 u111 111),(R Z7659 u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u79 Z639 79),(R Z4720 u120 120),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨(R u32 Z1614 32),Z5719,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2623,(R Z6819 u30 30),Z2623,Z2623⟩,Z3505⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3778,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1006 68),Z5077,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1900 117),Z5986,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 (R u23 Z2810 23) 53),(R Z7132 u30 30),(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩⟩,⟨⟨Z254,(R Z4018 u78 78),Z254,Z254⟩,⟨Z1182,Z5354,Z1182,Z1182⟩,⟨(R u112 Z2067 112),Z6298,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u57 Z3013 57),(R Z7448 u30 30),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z487 u78 78),Z4545,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u91 Z1388 91),Z5575,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u112 (R u110 Z2377 110) 112),Z6606,(R u112 (R u110 Z2377 110) 112),(R u112 (R u110 Z2377 110) 112)⟩,⟨Z3353,(R Z7704 u64 64),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z736 79),(R Z4787 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨Z1712,Z5752,Z1712,Z1712⟩,⟨(R u60 Z2668 60),(R Z6855 u64 64),(R u60 Z2668 60),(R u60 Z2668 60)⟩,Z3568⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3827,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u117 Z1059 117),(R Z5128 u106 106),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R Z1948 u46 46),Z6050,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R Z2883 u64 64),Z7197,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z334,Z4166,Z334,Z334⟩,⟨(R u57 Z1244 57),(R Z5386 u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2151,Z6370,Z2151,Z2151⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7502 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u91 Z535 91),Z4601,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R Z1469 u30 30),(R Z5664 u106 106),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u112 (R u110 Z2495 110) 112),(R Z6678 u111 111),(R u112 (R u110 Z2495 110) 112),(R u112 (R u110 Z2495 110) 112)⟩,⟨Z3412,(R (R Z7762 u30 30) u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u112 (R u79 Z791 79) 112),(R Z4821 u78 78),(R u112 (R u79 Z791 79) 112),(R u112 (R u79 Z791 79) 112)⟩,⟨Z1765,(R (R Z5779 u106 106) u120 120),Z1765,Z1765⟩,⟨(R Z2716 u124 124),(R Z6945 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3862,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1107,(R (R Z5153 u106 106) u120 120),Z1107,Z1107⟩,⟨Z1982,Z6142,Z1982,Z1982⟩,⟨(R u121 Z2933 121),(R Z7297 u30 30),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u68 Z372 68),Z4310,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1302,Z5526,Z1302,Z1302⟩,⟨Z2214,Z6450,Z2214,Z2214⟩,⟨Z3199,Z7634,Z3199,Z3199⟩⟩,⟨⟨(R u68 Z581 68),Z4674,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5694 u120 120),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2576,(R Z6738 u30 30),Z2576,Z2576⟩,⟨Z3452,Z7806,Z3452,Z3452⟩⟩,⟨⟨Z895,(R Z4854 u78 78),Z895,Z895⟩,⟨Z1814,(R Z5812 u120 120),Z1814,Z1814⟩,⟨(R u117 Z2738 117),(R Z7026 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3737,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z976 4),(R Z4881 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u68 Z1859 68),Z5868,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2762 53),Z7110,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z3979 u78 78),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u23 Z1131 23),(R Z5189 u120 120),(R u23 Z1131 23),(R u23 Z1131 23)⟩,⟨Z2033,Z6238,Z2033,Z2033⟩,⟨(R u57 Z2954 57),Z7428,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4506,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,Z5553,Z1339,Z1339⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6538 u30 30),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3318,Z7671,Z3318,Z3318⟩⟩,⟨⟨(R Z650 u78 78),Z4732,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z5724,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨Z2645,(R Z6829 u30 30),Z2645,Z2645⟩,Z3531⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3784,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1013 68),Z5087,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u117 Z1909 117),Z6002,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2820 53),Z7138,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z275 u78 78),(R Z4029 u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u32 (R u23 Z1190 23) 32),Z5364,(R u32 (R u23 Z1190 23) 32),(R u32 (R u23 Z1190 23) 32)⟩,⟨(R u57 Z2086 57),Z6318,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3039 121),Z7454,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4551,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u91 Z1392 91),Z5580,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2412,(R Z6626 u64 64),Z2412,Z2412⟩,⟨Z3372,(R (R Z7731 u64 64) u111 111),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),(R Z4791 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1729,(R (R Z5757 u106 106) u120 120),Z1729,Z1729⟩,⟨Z2672,(R Z6877 u64 64),Z2672,Z2672⟩,Z3593⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3831,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1077,(R Z5134 u120 120),Z1077,Z1077⟩,⟨(R u110 Z1959 110),Z6074,(R u110 Z1959 110),(R u110 Z1959 110)⟩,⟨(R u57 Z2916 57),(R Z7228 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4174 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5393 u120 120),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2160,Z6382,Z2160,Z2160⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7538 u64 64),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4608 u120 120),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,(R Z5670 u106 106),Z1473,Z1473⟩,⟨(R u112 Z2499 112),(R Z6702 u111 111),(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3418,(R Z7775 u64 64),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z825 1),(R Z4838 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1787,(R (R Z5785 u106 106) u120 120),Z1787,Z1787⟩,⟨(R u53 Z2722 53),Z6976,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3868,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1114,Z5159,Z1114,Z1114⟩,⟨Z1995,Z6162,Z1995,Z1995⟩,⟨(R u121 Z2937 121),(R Z7342 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z379 68),Z4375,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1314 u30 30),Z5531,(R Z1314 u30 30),(R Z1314 u30 30)⟩,⟨Z2224,(R Z6456 u30 30),Z2224,Z2224⟩,⟨Z3206,(R Z7642 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u68 Z589 68),Z4689,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5700,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2599,(R Z6747 u64 64),Z2599,Z2599⟩,⟨Z3469,(R Z7817 u64 64),Z3469,Z3469⟩⟩,⟨⟨Z903,(R (R Z4859 u78 78) u106 106),Z903,Z903⟩,⟨Z1818,(R Z5824 u120 120),Z1818,Z1818⟩,⟨(R u117 Z2742 117),Z7042,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3715,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,(R (R Z4866 u78 78) u106 106),Z914,Z914⟩,⟨(R u4 Z1831 4),Z5831,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2751 117),(R Z7067 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u1 Z180 1),Z3877,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1119,Z5167,Z1119,Z1119⟩,⟨Z2010,Z6182,Z2010,Z2010⟩,⟨(R u121 Z2943 121),(R Z7360 u30 30),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u1 Z395 1),Z4414,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1328,(R Z5538 u120 120),Z1328,Z1328⟩,⟨Z2239,(R Z6489 u64 64),Z2239,Z2239⟩,⟨(R Z3235 u64 64),(R Z7647 u30 30),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z606,Z4701,Z606,Z606⟩,⟨(R u23 Z1568 23),(R Z5709 u106 106),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨Z2607,(R Z6778 u64 64),Z2607,Z2607⟩,⟨Z3488,Z7835,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3753,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u4 Z986 4),(R Z4893 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1865,Z5966,Z1865,Z1865⟩,⟨(R u117 Z2787 117),Z7119,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z238,(R Z4008 u78 78),Z238,Z238⟩,⟨(R u23 Z1146 23),Z5332,(R u23 Z1146 23),(R u23 Z1146 23)⟩,⟨(R Z2052 u48 48),Z6266,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2981 121),(R Z7434 u30 30),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z450,(R Z4513 u106 106),Z450,Z450⟩,⟨(R u91 Z1375 91),Z5560,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R Z2319 u46 46),(R (R Z6566 u30 30) u64 64),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3331,(R Z7681 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4759 u78 78),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1680,(R Z5739 u120 120),Z1680,Z1680⟩,⟨Z2658,(R Z6843 u30 30),Z2658,Z2658⟩,Z3539⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3792,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1030 53),Z5107,(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1919,(R Z6026 u64 64),Z1919,Z1919⟩,⟨(R u117 Z2846 117),(R Z7155 u111 111),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z281,(R Z4044 u78 78),Z281,Z281⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z5373 u106 106),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨(R u121 Z2123 121),Z6342,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u60 Z3062 60),(R Z7473 u64 64),(R u60 Z3062 60),(R u60 Z3062 60)⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4569 u106 106),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z5654,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨(R (R Z2424 u15 15) u48 48),Z6646,(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3380,(R (R Z7747 u30 30) u64 64),Z3380,Z3380⟩⟩,⟨⟨(R (R u79 Z755 79) u111 111),(R Z4798 u78 78),(R (R u79 Z755 79) u111 111),(R (R u79 Z755 79) u111 111)⟩,⟨Z1744,(R (R Z5764 u106 106) u120 120),Z1744,Z1744⟩,⟨(R u60 Z2681 60),(R Z6898 u111 111),(R u60 Z2681 60),(R u60 Z2681 60)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3839,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1098 u30 30),(R Z5144 u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u110 Z1968 110),Z6094,(R u110 Z1968 110),(R u110 Z1968 110)⟩,⟨(R u57 Z2922 57),(R (R Z7254 u30 30) u111 111),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z352 4),Z4270,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5411,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2196,Z6402,Z2196,Z2196⟩,⟨(R (R Z3180 u30 30) u64 64),Z7576,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4629,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1497,Z5678,Z1497,Z1497⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6716,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3427,(R (R Z7795 u64 64) u111 111),Z3427,Z3427⟩⟩,⟨⟨Z871,(R (R Z4845 u78 78) u120 120),Z871,Z871⟩,⟨Z1797,Z5794,Z1797,Z1797⟩,⟨(R u53 Z2729 53),Z7001,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3725,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u27 27),(R Z4871 u78 78),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u4 Z1837 4),Z5855,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2755 53),Z7077,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u1 Z193 1),Z3881,(R u1 Z193 1),(R u1 Z193 1)⟩,⟨Z1123,Z5178,Z1123,Z1123⟩,⟨(R Z2024 u111 111),Z6210,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u60 (R u57 Z2947 57) 60),(R Z7391 u64 64),(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨(R u65 Z415 65),Z4490,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1332,(R Z5543 u106 106),Z1332,Z1332⟩,⟨(R u60 Z2245 60),Z6502,(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3259,Z7655,Z3259,Z3259⟩⟩,⟨⟨(R Z621 u15 15),(R Z4717 u120 120),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u91 (R u79 Z1598 79) 91),(R Z5715 u106 106),(R u91 (R u79 Z1598 79) 91),(R u91 (R u79 Z1598 79) 91)⟩,⟨Z2611,Z6787,Z2611,Z2611⟩,⟨Z3495,(R (R Z7852 u64 64) u111 111),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3763,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z999 68),(R (R Z4899 u78 78) u120 120),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u53 Z1879 53),Z5981,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2807 53),(R Z7128 u30 30),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z249,(R Z4014 u78 78),Z249,Z249⟩,⟨(R u23 Z1153 23),Z5339,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨(R u112 Z2058 112),Z6286,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u60 (R u57 Z3002 57) 60),(R Z7444 u30 30),(R u60 (R u57 Z3002 57) 60),(R u60 (R u57 Z3002 57) 60)⟩⟩,⟨⟨Z461,Z4533,Z461,Z461⟩,⟨(R u91 Z1379 91),Z5565,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u110 Z2330 110),(R Z6590 u111 111),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3341,(R Z7688 u30 30),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z732 79),(R Z4766 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R u65 Z1698 65),Z5745,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2665,Z6850,Z2665,Z2665⟩,Z3560⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3809,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 (R u23 Z1039 23) 53),Z5113,(R u53 (R u23 Z1039 23) 53),(R u53 (R u23 Z1039 23) 53)⟩,⟨Z1937,Z6038,Z1937,Z1937⟩,⟨(R Z2880 u64 64),(R (R Z7171 u64 64) u111 111),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u79 Z316 79),Z4134,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5380 u106 106),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2131 u106 106),Z6354,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7488 u64 64),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨(R u79 Z526 79),(R Z4584 u106 106),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5661,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R u112 (R u110 Z2492 110) 112),Z6666,(R u112 (R u110 Z2492 110) 112),(R u112 (R u110 Z2492 110) 112)⟩,⟨Z3386,(R Z7754 u30 30),Z3386,Z3386⟩⟩,⟨⟨(R u32 Z770 32),(R Z4817 u78 78),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R Z1762 u106 106),(R (R Z5775 u106 106) u120 120),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R Z2713 u120 120) u124 124),Z6934,(R (R Z2713 u120 120) u124 124),(R (R Z2713 u120 120) u124 124)⟩,Z3620⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3859,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1102 u30 30),(R Z5149 u106 106),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1978,Z6126,Z1978,Z1978⟩,⟨(R u57 Z2929 57),(R Z7282 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4298 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1288,(R Z5522 u106 106),Z1288,Z1288⟩,⟨Z2210,Z6422,Z2210,Z2210⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R Z7604 u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4646,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1533,Z5685,Z1533,Z1533⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6728 u111 111),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3443,Z7801,Z3443,Z3443⟩⟩,⟨⟨Z887,(R Z4850 u78 78),Z887,Z887⟩,⟨Z1805,(R Z5807 u120 120),Z1805,Z1805⟩,⟨(R u53 Z2735 53),Z7010,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3679⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3732,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z966 u87 87),(R Z4877 u78 78),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u68 Z1853 68),Z5862,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2759 53),Z7098,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u65 Z208 65),Z3885,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1127,(R Z5183 u120 120),Z1127,Z1127⟩,⟨(R Z2028 u111 111),(R Z6230 u64 64),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z2951 57),(R Z7422 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4497 u120 120),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1336,(R Z5549 u106 106),Z1336,Z1336⟩,⟨(R Z2264 u48 48),Z6526,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨(R u112 Z3293 112),Z7665,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u79 Z640 79),Z4729,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨(R u32 Z1623 32),Z5720,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2634,Z6823,Z2634,Z2634⟩,Z3527⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3780,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1008 68),Z5080,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1903 117),(R Z5990 u30 30),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2817 53),(R (R Z7134 u30 30) u111 111),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z257,(R Z4019 u78 78),Z257,Z257⟩,⟨(R u23 Z1183 23),Z5355,(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨(R u112 Z2071 112),Z6302,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z3036 121),(R (R Z7450 u30 30) u111 111),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4546,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u91 Z1389 91),Z5576,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u110 Z2382 110),Z6610,(R u110 Z2382 110),(R u110 Z2382 110)⟩,⟨Z3355,(R Z7711 u64 64),Z3355,Z3355⟩⟩,⟨⟨(R u79 Z737 79),(R Z4788 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨Z1720,(R Z5753 u106 106),Z1720,Z1720⟩,⟨Z2669,(R Z6862 u64 64),Z2669,Z2669⟩,Z3570⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3828,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u117 Z1067 117),Z5129,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1949 u46 46),Z6054,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R Z2884 u64 64),(R Z7201 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u4 Z335 4),Z4168,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1253 57),Z5388,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2152,Z6374,Z2152,Z2152⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7511 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u91 (R u79 Z538 79) 91),Z4604,(R u91 (R u79 Z538 79) 91),(R u91 (R u79 Z538 79) 91)⟩,⟨(R Z1470 u30 30),(R Z5666 u106 106),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u112 (R u110 Z2496 110) 112),Z6682,(R u112 (R u110 Z2496 110) 112),(R u112 (R u110 Z2496 110) 112)⟩,⟨Z3413,(R (R (R Z7767 u30 30) u64 64) u111 111),Z3413,Z3413⟩⟩,⟨⟨(R u112 (R u79 Z793 79) 112),(R (R Z4822 u78 78) u120 120),(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨Z1773,(R Z5781 u106 106),Z1773,Z1773⟩,⟨(R (R Z2717 u120 120) u124 124),Z6953,(R (R Z2717 u120 120) u124 124),(R (R Z2717 u120 120) u124 124)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3863,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1108,(R Z5155 u106 106),Z1108,Z1108⟩,⟨Z1984,Z6146,Z1984,Z1984⟩,⟨(R u121 Z2934 121),Z7298,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u68 Z373 68),Z4311,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1310 u30 30),Z5527,(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2215,(R Z6453 u30 30),Z2215,Z2215⟩,⟨(R u110 Z3200 110),Z7637,(R u110 Z3200 110),(R u110 Z3200 110)⟩⟩,⟨⟨(R u68 Z583 68),Z4676,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1548 u96 96),Z5696,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨Z2581,Z6739,Z2581,Z2581⟩,⟨Z3454,(R Z7807 u64 64),Z3454,Z3454⟩⟩,⟨⟨Z897,(R (R Z4855 u78 78) u120 120),Z897,Z897⟩,⟨Z1815,(R Z5813 u120 120),Z1815,Z1815⟩,⟨(R u117 Z2739 117),(R Z7028 u111 111),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3738,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z978 4),(R Z4882 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u68 Z1860 68),(R Z5871 u120 120),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2763 53),Z7112,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u65 Z219 65),(R Z3988 u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u23 Z1134 23),Z5192,(R u23 Z1134 23),(R u23 Z1134 23)⟩,⟨Z2034,Z6246,Z2034,Z2034⟩,⟨(R u57 Z2955 57),Z7429,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4508,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u91 Z1368 91),Z5554,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2295,(R Z6546 u30 30),Z2295,Z2295⟩,⟨Z3319,(R Z7672 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z653,(R Z4752 u78 78),Z653,Z653⟩,⟨(R (R u32 (R Z1632 u30 30) 32) u64 64),Z5727,(R (R u32 (R Z1632 u30 30) 32) u64 64),(R (R u32 (R Z1632 u30 30) 32) u64 64)⟩,⟨Z2646,Z6830,Z2646,Z2646⟩,Z3533⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3786,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1015 68),Z5103,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u117 Z1911 117),Z6006,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 (R u23 Z2821 23) 53),Z7139,(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩⟩,⟨⟨(R Z276 u78 78),(R Z4032 u78 78),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u32 (R u23 Z1191 23) 32),Z5365,(R u32 (R u23 Z1191 23) 32),(R u32 (R u23 Z1191 23) 32)⟩,⟨(R u57 Z2089 57),Z6322,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7455,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z493,(R Z4557 u106 106),Z493,Z493⟩,⟨(R u91 Z1393 91),(R Z5582 u120 120),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2413,(R Z6628 u64 64),Z2413,Z2413⟩,⟨Z3373,(R Z7732 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z745 79),(R Z4793 u78 78),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1734,(R Z5759 u106 106),Z1734,Z1734⟩,⟨(R u60 Z2675 60),(R (R Z6882 u64 64) u111 111),(R u60 Z2675 60),(R u60 Z2675 60)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3832,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1082,Z5137,Z1082,Z1082⟩,⟨(R u110 Z1961 110),Z6077,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u57 Z2917 57),(R Z7237 u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4182,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1268 121),Z5395,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2161 u46 46),(R Z6390 u111 111),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7556 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4617,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1476,(R Z5671 u106 106),Z1476,Z1476⟩,⟨(R u112 Z2500 112),(R (R Z6706 u64 64) u111 111),(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3420,(R Z7779 u111 111),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4839 u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1788,(R Z5788 u106 106),Z1788,Z1788⟩,⟨(R u53 Z2724 53),Z6980,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3873,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1115,(R Z5161 u120 120),Z1115,Z1115⟩,⟨Z2003,(R Z6166 u64 64),Z2003,Z2003⟩,⟨(R u121 Z2938 121),(R Z7343 u30 30),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z384,Z4398,Z384,Z384⟩,⟨Z1316,(R Z5532 u106 106),Z1316,Z1316⟩,⟨Z2225,Z6462,Z2225,Z2225⟩,⟨Z3211,(R Z7643 u30 30),Z3211,Z3211⟩⟩,⟨⟨(R u68 Z590 68),Z4690,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1553,(R Z5703 u120 120),Z1553,Z1553⟩,⟨Z2600,(R Z6754 u30 30),Z2600,Z2600⟩,⟨Z3470,(R Z7822 u64 64),Z3470,Z3470⟩⟩,⟨⟨Z905,(R (R Z4860 u78 78) u106 106),Z905,Z905⟩,⟨(R u4 Z1822 4),Z5826,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2744 117),Z7048,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3707⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3716,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z915,(R (R Z4867 u78 78) u106 106),Z915,Z915⟩,⟨(R u4 Z1833 4),(R Z5833 u120 120),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2752 117),Z7071,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u1 Z181 1),Z3878,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1120,(R Z5168 u120 120),Z1120,Z1120⟩,⟨Z2013,(R Z6194 u30 30),Z2013,Z2013⟩,⟨(R u121 Z2944 121),(R (R Z7361 u30 30) u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z398 1),Z4418,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1329,Z5540,Z1329,Z1329⟩,⟨(R Z2240 u111 111),(R Z6490 u64 64),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3237,(R (R Z7649 u30 30) u111 111),Z3237,Z3237⟩⟩,⟨⟨Z607,Z4703,Z607,Z607⟩,⟨(R u91 (R u79 Z1591 79) 91),(R Z5711 u106 106),(R u91 (R u79 Z1591 79) 91),(R u91 (R u79 Z1591 79) 91)⟩,⟨Z2608,Z6781,Z2608,Z2608⟩,⟨Z3489,(R Z7836 u64 64),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3754,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u4 Z987 4),(R (R Z4894 u78 78) u120 120),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1871,Z5970,Z1871,Z1871⟩,⟨(R u117 Z2788 117),Z7123,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z242,(R (R Z4009 u78 78) u106 106),Z242,Z242⟩,⟨(R u23 Z1150 23),Z5335,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z2054 u48 48),Z6270,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨Z2999,Z7435,Z2999,Z2999⟩⟩,⟨⟨Z452,(R Z4514 u106 106),Z452,Z452⟩,⟨(R u91 Z1376 91),Z5561,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R Z2320 u46 46),(R (R Z6568 u30 30) u64 64),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3333,(R Z7685 u111 111),Z3333,Z3333⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4760 u78 78),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u65 Z1689 65),Z5741,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2660,(R (R Z6845 u30 30) u111 111),Z2660,Z2660⟩,Z3540⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3801,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1032 53),Z5109,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1924,(R Z6028 u64 64),Z1924,Z1924⟩,⟨(R (R Z2857 u87 87) u120 120),(R Z7157 u64 64),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u23 Z291 23),(R Z4046 u78 78),(R u23 Z291 23),(R u23 Z291 23)⟩,⟨(R (R Z1231 u87 87) u120 120),(R Z5374 u106 106),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨(R u121 Z2125 121),(R Z6346 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u60 Z3072 60),(R Z7478 u64 64),(R u60 Z3072 60),(R u60 Z3072 60)⟩⟩,⟨⟨(R u91 Z522 91),(R Z4571 u106 106),(R u91 Z522 91),(R u91 Z522 91)⟩,⟨(R u60 (R u32 Z1413 32) 60),Z5655,(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R (R Z2425 u15 15) u48 48),(R Z6650 u64 64),(R (R Z2425 u15 15) u48 48),(R (R Z2425 u15 15) u48 48)⟩,⟨Z3382,(R Z7749 u30 30),Z3382,Z3382⟩⟩,⟨⟨(R (R u79 Z756 79) u111 111),(R Z4814 u78 78),(R (R u79 Z756 79) u111 111),(R (R u79 Z756 79) u111 111)⟩,⟨Z1750,(R Z5766 u106 106),Z1750,Z1750⟩,⟨(R u60 Z2683 60),Z6904,(R u60 Z2683 60),(R u60 Z2683 60)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3841,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1099,Z5146,Z1099,Z1099⟩,⟨(R u110 Z1970 110),Z6110,(R u110 Z1970 110),(R u110 Z1970 110)⟩,⟨(R u57 Z2926 57),(R (R Z7256 u30 30) u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u4 Z353 4),(R Z4274 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5413 u120 120),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2198,Z6406,Z2198,Z2198⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z7577 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4631,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1498,Z5679,Z1498,Z1498⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6722,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,(R Z7796 u64 64),Z3428,Z3428⟩⟩,⟨⟨Z879,(R Z4847 u78 78),Z879,Z879⟩,⟨Z1799,Z5795,Z1799,Z1799⟩,⟨(R u53 Z2731 53),Z7003,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3674⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3726,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z945 91),(R (R Z4872 u78 78) u120 120),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R u4 Z1838 4),Z5856,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2756 53),(R Z7081 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z202 65),Z3882,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1124,(R Z5179 u120 120),Z1124,Z1124⟩,⟨(R Z2025 u111 111),Z6214,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7397 u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨(R u65 Z418 65),Z4493,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1333,(R Z5545 u106 106),Z1333,Z1333⟩,⟨(R u60 Z2250 60),Z6506,(R u60 Z2250 60),(R u60 Z2250 60)⟩,⟨(R Z3260 u111 111),(R Z7657 u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u79 Z637 79),(R Z4718 u120 120),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨(R u32 Z1611 32),(R Z5716 u106 106),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2613,(R Z6792 u64 64),Z2613,Z2613⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3775,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1002 68),(R (R Z4900 u78 78) u120 120),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u53 Z1885 53),Z5982,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2808 53),(R Z7129 u30 30),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z250,(R Z4016 u78 78),Z250,Z250⟩,⟨(R u23 Z1154 23),Z5352,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R u112 Z2061 112),(R Z6290 u64 64),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u57 Z3010 57),(R Z7445 u30 30),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z462,(R Z4538 u120 120),Z462,Z462⟩,⟨(R u91 Z1384 91),Z5572,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2347 u111 111),(R Z6598 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3351,(R (R Z7696 u30 30) u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z733 79),(R Z4767 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R u65 Z1700 65),(R Z5748 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,(R Z6853 u111 111),Z2666,Z2666⟩,Z3563⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3823,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1056 117),Z5114,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1945 u46 46),Z6042,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R Z2881 u64 64),(R Z7172 u64 64),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u79 Z322 79),(R Z4150 u106 106),(R u79 Z322 79),(R u79 Z322 79)⟩,⟨Z1235,(R Z5381 u106 106),Z1235,Z1235⟩,⟨Z2138,Z6358,Z2138,Z2138⟩,⟨(R (R u60 Z3078 60) u64 64),Z7499,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u91 (R u79 Z531 79) 91),(R Z4586 u106 106),(R u91 (R u79 Z531 79) 91),(R u91 (R u79 Z531 79) 91)⟩,⟨Z1447,Z5662,Z1447,Z1447⟩,⟨(R u112 (R u110 Z2493 110) 112),(R Z6669 u64 64),(R u112 (R u110 Z2493 110) 112),(R u112 (R u110 Z2493 110) 112)⟩,⟨Z3390,(R (R Z7758 u30 30) u64 64),Z3390,Z3390⟩⟩,⟨⟨(R u32 Z772 32),(R Z4818 u78 78),(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R Z1763 u106 106),(R Z5777 u106 106),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R (R Z2714 u120 120) u124 124),Z6937,(R (R Z2714 u120 120) u124 124),(R (R Z2714 u120 120) u124 124)⟩,Z3629⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3860,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1103,(R Z5151 u106 106),Z1103,Z1103⟩,⟨Z1979,(R Z6130 u30 30),Z1979,Z1979⟩,⟨(R u121 Z2930 121),(R (R Z7291 u64 64) u111 111),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z367 68),Z4306,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1291,Z5523,Z1291,Z1291⟩,⟨Z2212,Z6442,Z2212,Z2212⟩,⟨(R u110 Z3196 110),(R Z7615 u111 111),(R u110 Z3196 110),(R u110 Z3196 110)⟩⟩,⟨⟨(R u68 Z577 68),Z4647,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1535,Z5686,Z1535,Z1535⟩,⟨Z2560,(R Z6730 u64 64),Z2560,Z2560⟩,⟨Z3446,Z7803,Z3446,Z3446⟩⟩,⟨⟨Z888,(R Z4851 u78 78),Z888,Z888⟩,⟨Z1808,Z5809,Z1808,Z1808⟩,⟨(R u53 Z2736 53),(R Z7013 u111 111),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z970,(R Z4878 u78 78),Z970,Z970⟩,⟨(R u68 Z1854 68),(R Z5864 u120 120),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2760 53),(R Z7108 u30 30),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u65 Z212 65),Z3886,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1128,Z5186,Z1128,Z1128⟩,⟨(R Z2029 u111 111),(R Z6232 u64 64),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z2952 57),(R Z7424 u30 30),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4498 u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1337,(R Z5550 u106 106),Z1337,Z1337⟩,⟨(R u112 Z2273 112),(R Z6530 u64 64),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7666 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨(R u79 Z641 79),Z4730,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5721 u120 120),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨Z2635,Z6827,Z2635,Z2635⟩,Z3528⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3782,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1010 68),Z5082,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u117 Z1905 117),Z5994,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2818 53),(R Z7135 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z264,(R Z4020 u78 78),Z264,Z264⟩,⟨(R u32 (R u23 Z1184 23) 32),Z5362,(R u32 (R u23 Z1184 23) 32),(R u32 (R u23 Z1184 23) 32)⟩,⟨(R Z2079 u120 120),Z6306,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z3037 121),(R Z7451 u30 30),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4547,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u91 Z1390 91),(R Z5577 u120 120),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u112 (R u110 Z2388 110) 112),(R Z6618 u111 111),(R u112 (R u110 Z2388 110) 112),(R u112 (R u110 Z2388 110) 112)⟩,⟨Z3357,(R Z7722 u64 64),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z739 79),(R (R Z4789 u78 78) u106 106),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1723,(R Z5755 u106 106),Z1723,Z1723⟩,⟨Z2670,(R Z6868 u64 64),Z2670,Z2670⟩,Z3589⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3829,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u117 Z1069 117),Z5130,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1950 u46 46),Z6058,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R Z2885 u64 64),(R Z7214 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u4 Z339 4),Z4169,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1254 57),Z5389,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2157 u46 46),Z6377,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7530 u30 30) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z546,(R Z4605 u120 120),Z546,Z546⟩,⟨(R Z1471 u30 30),(R Z5667 u106 106),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u112 Z2497 112),(R Z6685 u64 64),(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3415,(R (R Z7768 u30 30) u64 64),Z3415,Z3415⟩⟩,⟨⟨Z811,(R Z4824 u78 78),Z811,Z811⟩,⟨Z1776,(R Z5782 u106 106),Z1776,Z1776⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6970 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3864,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1110,(R Z5156 u106 106),Z1110,Z1110⟩,⟨Z1985,Z6150,Z1985,Z1985⟩,⟨(R u121 Z2935 121),(R Z7306 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z377 68),Z4312,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1311 u30 30),(R Z5528 u120 120),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2217,(R Z6454 u30 30),Z2217,Z2217⟩,⟨(R u110 Z3203 110),Z7638,(R u110 Z3203 110),(R u110 Z3203 110)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4678 u120 120),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5697,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2582,Z6740,Z2582,Z2582⟩,⟨Z3456,Z7810,Z3456,Z3456⟩⟩,⟨⟨Z899,(R Z4857 u78 78),Z899,Z899⟩,⟨Z1816,Z5816,Z1816,Z1816⟩,⟨(R u117 Z2740 117),(R (R Z7035 u64 64) u111 111),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3739,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u4 Z980 4),(R Z4889 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u68 Z1862 68),Z5954,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2784 117),Z7116,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z225,(R Z3996 u78 78),Z225,Z225⟩,⟨(R u23 Z1135 23),Z5328,(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨Z2042,Z6250,Z2042,Z2042⟩,⟨(R u57 Z2956 57),(R Z7431 u111 111),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z436,Z4509,Z436,Z436⟩,⟨(R u91 Z1372 91),(R Z5555 u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2310,(R Z6550 u30 30),Z2310,Z2310⟩,⟨Z3321,Z7676,Z3321,Z3321⟩⟩,⟨⟨Z654,(R Z4756 u78 78),Z654,Z654⟩,⟨Z1659,(R Z5728 u120 120),Z1659,Z1659⟩,⟨Z2647,(R Z6838 u64 64),Z2647,Z2647⟩,Z3534⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3787,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1016 68),Z5104,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u117 Z1913 117),Z6010,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 (R u23 Z2822 23) 53),Z7143,(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩⟩,⟨⟨Z277,(R (R Z4034 u78 78) u120 120),Z277,Z277⟩,⟨(R u32 Z1197 32),(R Z5369 u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u57 Z2093 57),Z6326,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7458 u111 111),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),(R Z4559 u106 106),(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨Z1394,(R Z5583 u120 120),Z1394,Z1394⟩,⟨Z2415,Z6630,Z2415,Z2415⟩,⟨Z3375,(R (R Z7740 u30 30) u64 64),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z748 79),(R Z4794 u78 78),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1735,(R Z5760 u106 106),Z1735,Z1735⟩,⟨(R u60 Z2677 60),(R Z6883 u64 64),(R u60 Z2677 60),(R u60 Z2677 60)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3833,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1088,(R Z5138 u106 106),Z1088,Z1088⟩,⟨Z1963,Z6078,Z1963,Z1963⟩,⟨(R u57 Z2918 57),(R Z7247 u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4184,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1270 121),Z5396,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6394,Z2189,Z2189⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7566 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4618,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1479,Z5672,Z1479,Z1479⟩,⟨(R u112 (R Z2505 u111 111) 112),(R (R Z6708 u64 64) u111 111),(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3422,(R Z7786 u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z849 65),(R Z4840 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1789,Z5790,Z1789,Z1789⟩,⟨(R u53 Z2725 53),(R Z6981 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3874,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1116,Z5163,Z1116,Z1116⟩,⟨Z2004,(R Z6168 u64 64),Z2004,Z2004⟩,⟨(R u121 Z2939 121),(R Z7352 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z387,Z4402,Z387,Z387⟩,⟨Z1325,Z5533,Z1325,Z1325⟩,⟨(R Z2236 u111 111),Z6469,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3232 u64 64),(R Z7644 u30 30),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4691,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u32 (R u23 Z1555 23) 32),(R Z5704 u120 120),(R u32 (R u23 Z1555 23) 32),(R u32 (R u23 Z1555 23) 32)⟩,⟨Z2601,(R Z6763 u64 64),Z2601,Z2601⟩,⟨Z3471,(R Z7824 u111 111),Z3471,Z3471⟩⟩,⟨⟨Z908,(R (R Z4862 u78 78) u106 106),Z908,Z908⟩,⟨(R u4 Z1825 4),Z5827,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2745 117),(R Z7052 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3710⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34394 ok34394)
