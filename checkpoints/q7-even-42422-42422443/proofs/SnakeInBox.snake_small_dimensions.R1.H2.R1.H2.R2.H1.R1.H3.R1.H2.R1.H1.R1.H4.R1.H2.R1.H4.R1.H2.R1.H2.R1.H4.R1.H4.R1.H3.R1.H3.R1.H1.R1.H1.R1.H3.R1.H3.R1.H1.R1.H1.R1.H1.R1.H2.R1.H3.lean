import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s36033 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162439) (lf 120958896783386) (lf 90117)) (node (lf 6641602578041397330052) (lf 138546787336220) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8412670172896167501956) (lf 9372080995515052818484) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 62129454243913) (lf 103364025933844) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2885787659) (lf 3391859) (lf 990896383437815856) (lf 2885787659)) (node (lf 97318390292645) (lf 927836086473179180) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 954865382027067450) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114718439) (lf 140752723574840) (lf 17114718439) (lf 17114718439))) (node (node (lf 12013707411) (lf 1135023663390621780) (lf 990906280384790596) (lf 12013707411)) (node (lf 1482805) (lf 98959670804526) (lf 1482805) (lf 1482805)) (node (lf 14295916739) (lf 954876378217087054) (lf 14295916739) (lf 14295916739)) (node (lf 141304224653533) (lf 990893082486964236) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 85231410240267290920763402) (lf 918833285130780700) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 138551150198964) (lf 125351037190190) (lf 138551150198964) (lf 138551150198964)) (node (lf 138553297895628) (lf 125351842578522) (lf 138553297895628) (lf 138553297895628)) (node (lf 3490077) (lf 846777894947979284) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1204363) (lf 3342673) (lf 7674593222366639472676) (lf 1204363)) (node (lf 126455112851590) (lf 774706000950558750) (lf 126455112851590) (lf 126455112851590)) (node (lf 7896134315035445444742) (lf 113256140750902) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909387) (lf 1022418280818081818) (lf 909387) (lf 909387))) (node (node (lf 42333143965709) (lf 3359103) (lf 990910677089189936) (lf 42333143965709)) (node (lf 6936768500368374268044) (lf 837764092583657516) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1695823) (lf 1026922976333529146) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 17181925564) (lf 974947) (lf 974947))) (node (node (lf 83418980732527781374738436) (lf 126451354222597) (lf 1153040265822011472) (lf 83418980732527781374738436)) (node (lf 846777897163571364) (lf 6442893358) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 117112149942421) (lf 1026933972255146062) (lf 117112149942421) (lf 117112149942421)) (node (lf 17249067261) (lf 1044956069225103372) (lf 17249067261) (lf 17249067261))) (node (node (lf 2080595991) (lf 6040240156) (lf 2080595991) (lf 2080595991)) (node (lf 34638576148511) (lf 1144040757645852718) (lf 34638576148511) (lf 34638576148511)) (node (lf 6107553823) (lf 139646433362016) (lf 6107553823) (lf 6107553823)) (node (lf 3375405) (lf 1153030366190682132) (lf 3375405) (lf 3375405)))) (node (node (node (lf 188423) (lf 3539291) (lf 1153049058962374692) (lf 188423)) (node (lf 15637749927) (lf 837756399626174494) (lf 15637749927) (lf 15637749927)) (node (lf 13490512069) (lf 6443188278) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 1022413883576811558) (lf 1859755) (lf 1859755))) (node (node (lf 81605370651179753903570950) (lf 139646432673799) (lf 140752253812792) (lf 81605370651179753903570950)) (node (lf 91277957880799342247591950) (lf 9371864818334892130348) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1071971074416656582) (lf 8412643151291691417676) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 7852564565) (lf 140752723689542) (lf 7852564565) (lf 7852564565))) (node (node (lf 118207768879251) (lf 1026907583170199580) (lf 118207768879251) (lf 118207768879251)) (node (lf 3825655861) (lf 927853678659469358) (lf 3825655861) (lf 3825655861)) (node (lf 5839052823) (lf 1135023662652194900) (lf 5839052823) (lf 5839052823)) (node (lf 3227913) (lf 7674638246268285353998) (lf 3227913) (lf 3227913))) (node (node (lf 10604445840) (lf 1144016568389681180) (lf 10604445840) (lf 10604445840)) (node (lf 175926021652528) (lf 9371783757939645825076) (lf 175926021652528) (lf 175926021652528)) (node (lf 59930430971941) (lf 1022401787203895308) (lf 59930430971941) (lf 59930430971941)) (node (lf 3506485) (lf 990888685111476246) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1187975) (lf 3539303) (lf 990906278371524646) (lf 1187975)) (node (lf 12550774955) (lf 86867861782558) (lf 12550774955) (lf 12550774955)) (node (lf 6107521035) (lf 7600977394952135344186) (lf 6107521035) (lf 6107521035)) (node (lf 16980484325) (lf 1022421580829409328) (lf 16980484325) (lf 16980484325))) (node (node (lf 9731956877) (lf 1144013270325116980) (lf 140751985410136) (lf 9731956877)) (node (lf 11879678120) (lf 1035922479141044268) (lf 11879678120) (lf 11879678120)) (node (lf 114912858316945) (lf 9371909871923351961676) (lf 114912858316945) (lf 114912858316945)) (node (lf 17181638840) (lf 7010402336126691033100) (lf 17181638840) (lf 17181638840))) (node (node (lf 12416393367) (lf 1135001672419213340) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559963) (lf 963886874261880878) (lf 105016045559963) (lf 105016045559963)) (node (lf 12691792317210438467608) (lf 1035945568885276758) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3227925) (lf 140752253468686) (lf 3227925) (lf 3227925))) (node (node (lf 8338730055520019054755) (lf 1144027563506122780) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042086981) (lf 963869282344288308) (lf 55531042086981) (lf 55531042086981)) (node (lf 57731273252903) (lf 1022408384407977998) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 1153049058022850582) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3293511) (lf 1153025968546758682) (lf 548871)) (node (lf 8412526040113757855876) (lf 7516979228) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 98530627489893313900199942) (lf 102261024309302) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13282160193960214593576) (lf 1044959918052671508) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 10403029131) (lf 3252619) (lf 7674728336952530599984) (lf 10403029131)) (node (lf 95119232770189) (lf 94564442816556) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306960662733) (lf 9298113878533520130106) (lf 130306960662733) (lf 130306960662733)) (node (lf 62129856913489) (lf 124807724630084) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14161207443) (lf 1035945568885194757) (lf 1153040265016705092) (lf 14161207443)) (node (lf 11363716797751741530132) (lf 963869282075574318) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1744981) (lf 8486466157483194499150) (lf 1744981) (lf 1744981)) (node (lf 1153060609606910172) (lf 120958896668684) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 102815008776331) (lf 98962086723612) (lf 102815008776331) (lf 102815008776331)) (node (lf 1564735) (lf 139646433181742) (lf 1564735) (lf 1564735)) (node (lf 8523620443) (lf 1135033558256894042) (lf 8523620443) (lf 8523620443)) (node (lf 3178789) (lf 882808890990297108) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1597587) (lf 3490133) (lf 990888686051000356) (lf 1597587)) (node (lf 3288670247) (lf 927828389891784734) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489704943750) (lf 1135020364117164086) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 614443) (lf 1022431474957811738) (lf 614443) (lf 614443))) (node (node (lf 81000834017446539126980612) (lf 3473791) (lf 855787295641944120) (lf 81000834017446539126980612)) (node (lf 8707709974640019669132) (lf 94565516623916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 44535523106831) (lf 1144016568389992506) (lf 44535523106831) (lf 44535523106831)) (node (lf 679987) (lf 140754334236734) (lf 679987) (lf 679987))) (node (node (lf 117110136316053) (lf 1144040758250029158) (lf 140752254074968) (lf 117110136316053)) (node (lf 846777897163456660) (lf 138546787041326) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 121510330671253) (lf 1144027563506401358) (lf 121510330671253) (lf 121510330671253)) (node (lf 3227907) (lf 7010429358823966933006) (lf 3227907) (lf 3227907))) (node (node (lf 2080563215) (lf 7516635164) (lf 2080563215) (lf 2080563215)) (node (lf 69823216705567) (lf 927840484519755828) (lf 69823216705567) (lf 69823216705567)) (node (lf 12913288357932064948254) (lf 9371981942711529554020) (lf 12913288357932064948254) (lf 12913288357932064948254)) (node (lf 3522861) (lf 1153040261795479572) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1237127) (lf 3490145) (lf 8560081975002093977638) (lf 1237127)) (node (lf 12416589993) (lf 918821191845249054) (lf 12416589993) (lf 12416589993)) (node (lf 14027399365) (lf 125351037239350) (lf 14027399365) (lf 14027399365)) (node (lf 9224444023323630321834) (lf 138001327112230) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 113810124955787) (lf 1035922479140667397) (lf 972881985733853246) (lf 113810124955787)) (node (lf 1450033) (lf 927836088755142700) (lf 1450033) (lf 1450033)) (node (lf 1071971074416623758) (lf 954875277229064268) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 8523800663) (lf 140752723771472) (lf 8523800663) (lf 8523800663))) (node (node (lf 7895918115861830975622) (lf 1144001175226662940) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 3825639449) (lf 112156629106734) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 1035944470044786772) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178765) (lf 990893082621181966) (lf 3178765) (lf 3178765))) (node (node (lf 10604445840) (lf 1026932871938015260) (lf 10604445840) (lf 10604445840)) (node (lf 97322144410151951708749891) (lf 918833286070501428) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598678076773038304280612) (lf 1022418279878557708) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3424567) (lf 990893083158052886) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1187973) (lf 3342697) (lf 7010591507102250238000) (lf 1187973)) (node (lf 1417261) (lf 1035914782559698974) (lf 1417261) (lf 1417261)) (node (lf 13893198019) (lf 8486421110491804434490) (lf 13893198019) (lf 13893198019)) (node (lf 16980484269) (lf 1022435874480783408) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187981) (lf 139646903238710) (lf 7674728344649111994430) (lf 1187981)) (node (lf 1466419) (lf 1026915279752134700) (lf 1466419) (lf 1466419)) (node (lf 114912791199888) (lf 1135019264605634636) (lf 114912791199888) (lf 114912791199888)) (node (lf 1040507) (lf 846758103201513484) (lf 1040507) (lf 1040507))) (node (node (lf 14563877013) (lf 102258474074140) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276699) (lf 1035944469373550638) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564384921) (lf 1026938370301657174) (lf 14564384921) (lf 14564384921)) (node (lf 3162391) (lf 990876590349172756) (lf 3162391) (lf 3162391))) (node (node (lf 55528894341157) (lf 116555749425180) (lf 55528894341157) (lf 55528894341157)) (node (lf 97926681115943859833552900) (lf 9371909858729212428340) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 131407277777095) (lf 124807187382286) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473729) (lf 990883187821690906) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 286739) (lf 3440973) (lf 1153030366593335322) (lf 286739)) (node (lf 88858040197222780681601030) (lf 1135032458745249820) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 98531217821735768159698950) (lf 1144016568389681206) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15638241481) (lf 103364160151574) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624270987) (lf 3219847) (lf 1153029268558086192) (lf 13624270987)) (node (lf 130304007577765) (lf 1135001672419229740) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886822541) (lf 963872582355566650) (lf 130305886822541) (lf 130305886822541)) (node (lf 111225344864161882050265136) (lf 124808529936464) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 1220629) (lf 139646433181703) (lf 990906280519008326) (lf 1220629)) (node (lf 101716973740181) (lf 1135006070465789998) (lf 101716973740181) (lf 101716973740181)) (node (lf 12544308436063486623764) (lf 113256140849230) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 2089087) (lf 1153025967607234572) (lf 2089087) (lf 2089087))) (node (node (lf 102264984453258) (lf 98963563118620) (lf 102264984453258) (lf 102264984453258)) (node (lf 8523341883) (lf 138546787385390) (lf 8523341883) (lf 8523341883)) (node (lf 6510272543) (lf 1144052852273938522) (lf 6510272543) (lf 6510272543)) (node (lf 3309861) (lf 1044938477575929876) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3277145) (lf 120958896865316) (lf 172037)) (node (lf 3825541157) (lf 7600869293167915466782) (lf 3825541157) (lf 3825541157)) (node (lf 5973286983) (lf 116554675683382) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 1022413883442593828) (lf 2056429) (lf 2056429))) (node (node (lf 774698310208405636) (lf 98959536390149) (lf 1044938479991849016) (lf 774698310208405636)) (node (lf 34637904994343) (lf 837764095133827116) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302181903) (lf 1035930176393625658) (lf 5302181903) (lf 5302181903)) (node (lf 2056371) (lf 124809335308356) (lf 2056371) (lf 2056371))) (node (node (lf 954862087049461892) (lf 774706000279355420) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772698647) (lf 963872580610506798) (lf 31339772698647) (lf 31339772698647)) (node (lf 990909030104334484) (lf 1026937269984641108) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 3416479) (lf 6125012664882062114830) (lf 3416479) (lf 3416479))) (node (node (lf 12819095707) (lf 927843783054671900) (lf 12819095707) (lf 12819095707)) (node (lf 17047216314) (lf 98963563135028) (lf 17047216314) (lf 17047216314)) (node (lf 843875) (lf 1144040757645934694) (lf 843875) (lf 843875)) (node (lf 3457327) (lf 990876590483390486) (lf 3457327) (lf 3457327)))) (node (node (node (lf 204805) (lf 3424613) (lf 990893084231794726) (lf 204805)) (node (lf 1400875) (lf 927828391100006430) (lf 1400875) (lf 1400875)) (node (lf 15638077641) (lf 125351842578486) (lf 15638077641) (lf 15638077641)) (node (lf 7584194637) (lf 1022431475763118118) (lf 7584194637) (lf 7584194637))) (node (node (lf 927828394254614662) (lf 102258474074119) (lf 120959433932868) (lf 927828394254614662)) (node (lf 3288719401) (lf 954857685445673004) (lf 3288719401) (lf 3288719401)) (node (lf 62127843434573) (lf 954875278705459276) (lf 62127843434573) (lf 62127843434573)) (node (lf 7986667575) (lf 140754334449752) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910037) (lf 837764092583575580) (lf 1677910037) (lf 1677910037)) (node (lf 101716906541208) (lf 963883575726948398) (lf 101716906541208) (lf 101716906541208)) (node (lf 118761685827734) (lf 1144030862041284692) (lf 118761685827734) (lf 118761685827734)) (node (lf 3162383) (lf 140750105985038) (lf 3162383) (lf 3162383))) (node (node (lf 2885984291) (lf 954876376337989660) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 927840485727911988) (lf 13624729795) (lf 13624729795)) (node (lf 130307766132901) (lf 1022425976460066828) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277113) (lf 140750106050582) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1646737) (lf 3285391) (lf 891816092124102704) (lf 1646737)) (node (lf 26941055082509) (lf 9371972897029367824414) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921869) (lf 7896134307331279798330) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523751535) (lf 140752723509296) (lf 8523751535) (lf 8523751535))) (node (node (lf 1712273) (lf 102263641997370) (lf 8560226103384309628990) (lf 1712273)) (node (lf 3959873587) (lf 1026915280557473836) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 1144026463994642508) (lf 5839167571) (lf 5839167571)) (node (lf 2089211) (lf 846766899294666764) (lf 2089211) (lf 2089211))) (node (node (lf 1269787) (lf 6040174620) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 117653784674350) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107586587) (lf 1135024762163953750) (lf 6107586587) (lf 6107586587)) (node (lf 3293463) (lf 990882087907393556) (lf 3293463) (lf 3293463))) (node (node (lf 88255274414894044026257412) (lf 1035945568885194780) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 125908377182403) (lf 1144013269855060020) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071984270166999238) (lf 1022431474152505358) (lf 1071984270166999238) (lf 1071984270166999238)) (node (lf 3424579) (lf 990888685379911706) (lf 3424579) (lf 3424579))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 1153040262198132762) (lf 1204357)) (node (lf 127004935774371) (lf 1144040757645852700) (lf 127004935774371) (lf 127004935774371)) (node (lf 118211393151171) (lf 1135019264605519926) (lf 118211393151171) (lf 118211393151171)) (node (lf 893027) (lf 1022425977131155478) (lf 893027) (lf 893027))) (node (node (lf 1155085) (lf 3441021) (lf 1153030368069730352) (lf 1155085)) (node (lf 103915460010125) (lf 7896017206044386557996) (lf 103915460010125) (lf 103915460010125)) (node (lf 8707800064226900869260) (lf 1035930175722438714) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 974965) (lf 127555966140515) (lf 974965) (lf 974965))) (node (node (lf 46731190542357) (lf 9060614240) (lf 140752253927494) (lf 46731190542357)) (node (lf 103916265447589) (lf 113254932594734) (lf 103916265447589) (lf 103916265447589)) (node (lf 119311307530437) (lf 1026933971449806926) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153061709118554302) (lf 990906276626694156) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1279038238836817932) (lf 112155286749212) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 4228243487) (lf 1135032458745249838) (lf 4228243487) (lf 4228243487)) (node (lf 6107619407) (lf 126451354222688) (lf 6107619407) (lf 6107619407)) (node (lf 3227943) (lf 990896381558767636) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1220741) (lf 3391835) (lf 1153035864822644772) (lf 1220741)) (node (lf 7046897705) (lf 86867861487646) (lf 7046897705) (lf 7046897705)) (node (lf 7047028805) (lf 117653784674358) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 1022424878559035428) (lf 2056431) (lf 2056431))) (node (node (lf 918828891648401540) (lf 113258757996572) (lf 1153025970560024632) (lf 918828891648401540)) (node (lf 61026184060943) (lf 9297996777246626889772) (lf 61026184060943) (lf 61026184060943)) (node (lf 114912858267791) (lf 1144016568390123578) (lf 114912858267791) (lf 114912858267791)) (node (lf 137454121795762) (lf 1022431477910601798) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 84022336846697872777953286) (lf 837756396002066460) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 93696104730989123407855654) (lf 1035930175722176558) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 5973401671) (lf 1144030862041104468) (lf 5973401671) (lf 5973401671)) (node (lf 3547567) (lf 990883187016384526) (lf 3547567) (lf 3547567))) (node (node (lf 87421577519247) (lf 102261024309276) (lf 87421577519247) (lf 87421577519247)) (node (lf 175926021652528) (lf 837768492777685044) (lf 175926021652528) (lf 175926021652528)) (node (lf 1892579) (lf 16845865059) (lf 1892579) (lf 1892579)) (node (lf 3375413) (lf 990883187553255446) (lf 3375413) (lf 3375413)))) (node (node (node (lf 335897) (lf 3359079) (lf 140750106181670) (lf 335897)) (node (lf 3959808043) (lf 9371900839435329765406) (lf 3959808043) (lf 3959808043)) (node (lf 5167996995) (lf 1144040757645852726) (lf 5167996995) (lf 5167996995)) (node (lf 7315693613) (lf 1022418282294476848) (lf 7315693613) (lf 7315693613))) (node (node (lf 5435957263) (lf 126450682675205) (lf 120960239239248) (lf 5435957263)) (node (lf 7583703085) (lf 963864884700430380) (lf 7583703085) (lf 7583703085)) (node (lf 101553310987325458780586000) (lf 963882476886474828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248755897) (lf 17181925596) (lf 17248755897) (lf 17248755897))) (node (node (lf 5972893717) (lf 94564040146972) (lf 5972893717) (lf 5972893717)) (node (lf 11585104751532957843482) (lf 1035941170838618158) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 12691792317210438565960) (lf 117655261102166) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3293455) (lf 1153030365788028942) (lf 3293455) (lf 3293455))) (node (node (lf 12013838499) (lf 1026933971449659420) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 954862083089530932) (lf 1613893) (lf 1613893)) (node (lf 1044961022799544484) (lf 140752723214348) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3440955) (lf 990900779739562006) (lf 3440955) (lf 3440955)))) (node (node (node (lf 7379454317793767374980) (lf 3457393) (lf 1044938479454978096) (lf 7379454317793767374980)) (node (lf 90673421184014633310388236) (lf 810742494416715820) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124496039062568972) (lf 927843785336537146) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927759) (lf 138001327259704) (lf 7449927759) (lf 7449927759))) (node (node (lf 1812111379) (lf 963883579015348302) (lf 140752253861950) (lf 1812111379)) (node (lf 12148170899) (lf 9298194935630231552044) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1135019264605814860) (lf 6107619411) (lf 6107619411)) (node (lf 1711436586065756268) (lf 7674638245168773726220) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 50031738724379) (lf 138546786975772) (lf 50031738724379) (lf 50031738724379)) (node (lf 139100906021037) (lf 117655261069358) (lf 139100906021037) (lf 139100906021037)) (node (lf 138553297895628) (lf 126450683084890) (lf 138553297895628) (lf 138553297895628)) (node (lf 3277083) (lf 7010555462912068419604) (lf 3277083) (lf 3277083))) (node (node (lf 125906229436579) (lf 6443188252) (lf 125906229436579) (lf 125906229436579)) (node (lf 7822338331541218279556) (lf 9298194940028278063156) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1908841) (lf 140754333843470) (lf 1908841) (lf 1908841)) (node (lf 3227973) (lf 1153022670011826202) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90119) (lf 3211591) (lf 140750106083354) (lf 90119)) (node (lf 8412490009117514285188) (lf 139646433181724) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1630279) (lf 927843783054671926) (lf 1630279) (lf 1630279)) (node (lf 62129454243881) (lf 124807187431444) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1812062219) (lf 3424627) (lf 8560145030894435418160) (lf 1812062219)) (node (lf 103915728511147) (lf 954857684640055340) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510062301381) (lf 8412670162993851039802) (lf 121510062301381) (lf 121510062301381)) (node (lf 16040911055) (lf 104466221916222) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161191059) (lf 1144030862041055237) (lf 8560226106682844512324) (lf 14161191059)) (node (lf 31339638464533) (lf 837768490630152238) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295916691) (lf 963883575995449422) (lf 14295916691) (lf 14295916691)) (node (lf 141304224653501) (lf 855787292689154060) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 85232590831888008332066826) (lf 927840484519739420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 138551150198956) (lf 126450683035694) (lf 138551150198956) (lf 138551150198956)) (node (lf 138553297895628) (lf 1135032458745249882) (lf 138553297895628) (lf 138553297895628)) (node (lf 3522845) (lf 990893083023835156) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3375445) (lf 1153012775078117412) (lf 1335435)) (node (lf 126455045701766) (lf 774706003769131038) (lf 126455045701766) (lf 126455045701766)) (node (lf 8486430125394151096454) (lf 1026933971449659446) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909355) (lf 103364428587034) (lf 909355) (lf 909355))) (node (node (lf 42334217805837) (lf 3383707) (lf 1153040263674527792) (lf 42334217805837)) (node (lf 8707709976289488486564) (lf 927836086473244716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5436465227) (lf 1035930175722487866) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 1022424880303865918) (lf 974931) (lf 974931))) (node (node (lf 83418980840614172431630340) (lf 1135033558256893957) (lf 140752254009424) (lf 83418980840614172431630340)) (node (lf 846777897163571348) (lf 125351036895278) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 121510599237829) (lf 1035941171509903438) (lf 121510599237829) (lf 121510599237829)) (node (lf 17249059068) (lf 140752253452300) (lf 17249059068) (lf 17249059068))) (node (node (lf 34636696870927) (lf 6442893340) (lf 34636696870927) (lf 34636696870927)) (node (lf 69823216705591) (lf 138546787516462) (lf 69823216705591) (lf 69823216705591)) (node (lf 8523571231) (lf 1144052852273938528) (lf 8523571231) (lf 8523571231)) (node (lf 3391789) (lf 990906277163565076) (lf 3391789) (lf 3391789)))) (node (node (node (lf 319495) (lf 3162463) (lf 846773498109362214) (lf 319495)) (node (lf 11879653541) (lf 9371783745845017919518) (lf 11879653541) (lf 11879653541)) (node (lf 14027399367) (lf 7516930102) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 1022418281623388198) (lf 2056395) (lf 2056395))) (node (node (lf 81605370723237347941498886) (lf 139647037456412) (lf 1153049060304551992) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 927836087278747692) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 936862535504150670) (lf 8486430127586663841868) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 7852564533) (lf 140754334302278) (lf 7852564533) (lf 7852564533))) (node (node (lf 118208171548823) (lf 1035914782559158300) (lf 118208171548823) (lf 118208171548823)) (node (lf 31339772813353) (lf 954875276826345518) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311441748167) (lf 1144030862041153620) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260681) (lf 990888684574605326) (lf 3260681) (lf 3260681))) (node (node (lf 10604445840) (lf 927853678659469340) (lf 10604445840) (lf 10604445840)) (node (lf 21475295280) (lf 7600977391653600460852) (lf 21475295280) (lf 21475295280)) (node (lf 64328477483045) (lf 1022407284762116108) (lf 64328477483045) (lf 64328477483045)) (node (lf 3522869) (lf 1153018271696814102) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1253511) (lf 3178857) (lf 1153035864956862502) (lf 1253511)) (node (lf 11611234443) (lf 86868935524382) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 7822338323837052616762) (lf 13893214411) (lf 13893214411)) (node (lf 15906676941) (lf 1022424879364341808) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187983) (lf 126450682740741) (lf 127558114312296) (lf 1187983)) (node (lf 11879678096) (lf 94565516918828) (lf 11879678096) (lf 11879678096)) (node (lf 114912791199944) (lf 112156629221452) (lf 114912791199944) (lf 114912791199944)) (node (lf 15571026104) (lf 990869992742436876) (lf 15571026104) (lf 15571026104))) (node (node (lf 14563877015) (lf 1144008871808172060) (lf 14563877015) (lf 14563877015)) (node (lf 103916399648939) (lf 116554273030190) (lf 103916399648939) (lf 103916399648939)) (node (lf 12691792317210304249880) (lf 117655261151318) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3277077) (lf 1153049057485979662) (lf 3277077) (lf 3277077))) (node (node (lf 1351717) (lf 116554273030172) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 963869282746941492) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563847118798918) (lf 1022413881966198798) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375425) (lf 846766900234190874) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 990899680496353306) (lf 155659)) (node (lf 1368103) (lf 138546787385372) (lf 1368103) (lf 1368103)) (node (lf 98531217785703672605851654) (lf 1026922976333217846) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257893) (lf 1022401787874983958) (lf 15638257893) (lf 15638257893))) (node (node (lf 11476770955) (lf 3309943) (lf 7969876242132420296752) (lf 11476770955)) (node (lf 103915460059277) (lf 1026915279751725100) (lf 103915460059277) (lf 103915460059277)) (node (lf 121510062301325) (lf 9371900854828492554298) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129454063665) (lf 138001864163396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 12013756563) (lf 9060483162) (lf 1044956072983199812) (lf 12013756563)) (node (lf 11363716796102272647188) (lf 98962086723630) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 48933972254741) (lf 963883577471844430) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153060609606910140) (lf 140750105968652) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 86871821664394) (lf 98962489376796) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228341815) (lf 125351037239342) (lf 4228341815) (lf 4228341815)) (node (lf 6510305311) (lf 1144040757645852762) (lf 6510305311) (lf 6510305311)) (node (lf 3195173) (lf 936852086518841364) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597603) (lf 3178841) (lf 1153018272636338212) (lf 1597603)) (node (lf 3825541159) (lf 86867458768926) (lf 3825541159) (lf 3825541159)) (node (lf 1646665) (lf 1144027563506122806) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 1022435873004388378) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81000834017453136398098436) (lf 3506559) (lf 936852088934760504) (lf 81000834017453136398098436)) (node (lf 8707709976289488437388) (lf 1135001672419295276) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449747535) (lf 8486529196882861523002) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 1022425980218163268) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 810731505810817156) (lf 138546787516421) (lf 140753059414120) (lf 810731505810817156)) (node (lf 34638441930791) (lf 139646432886830) (lf 34638441930791) (lf 34638441930791)) (node (lf 990910679573217476) (lf 963886874932985940) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 3260675) (lf 990873291411587086) (lf 3260675) (lf 3260675))) (node (node (lf 4228112407) (lf 138546787041308) (lf 4228112407) (lf 4228112407)) (node (lf 69823216672815) (lf 98962086740020) (lf 69823216672815) (lf 69823216672815)) (node (lf 6510288977) (lf 1135032458745348196) (lf 6510288977) (lf 6510288977)) (node (lf 3359023) (lf 1044956069761974292) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1368199) (lf 3514795) (lf 1153018272770555942) (lf 1368199)) (node (lf 15637815465) (lf 9371864810638310735902) (lf 15637815465) (lf 15637815465)) (node (lf 14564270277) (lf 7516979254) (lf 14564270277) (lf 14564270277)) (node (lf 1941613) (lf 1022421580158320678) (lf 1941613) (lf 1941613))) (node (node (lf 711647915559436422) (lf 8925921326) (lf 120959031279678) (lf 711647915559436422)) (node (lf 26941189365801) (lf 9298086849239174463532) (lf 26941189365801) (lf 26941189365801)) (node (lf 1071970524325265550) (lf 954875277631717452) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523800631) (lf 140754334384208) (lf 8523800631) (lf 8523800631))) (node (node (lf 963853893275631750) (lf 94561087356956) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 1035940071326973998) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 118761685926086) (lf 9298194957620464107604) (lf 118761685926086) (lf 118761685926086)) (node (lf 3195149) (lf 855787292823371790) (lf 3195149) (lf 3195149))) (node (node (lf 1245328) (lf 1035940071326973980) (lf 1245328) (lf 1245328)) (node (lf 13356277955) (lf 918833286473154612) (lf 13356277955) (lf 13356277955)) (node (lf 107598382910851810972958756) (lf 103363489062924) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3473719) (lf 855787293360242710) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1253509) (lf 3359083) (lf 1153022671488221232) (lf 1253509)) (node (lf 26941055131685) (lf 86868935573534) (lf 26941055131685) (lf 26941055131685)) (node (lf 13893197963) (lf 918836586081779770) (lf 13893197963) (lf 13893197963)) (node (lf 15906480301) (lf 124809335144496) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 139646432886791) (lf 1153030369009254462) (lf 11879456909)) (node (lf 3691421747) (lf 94565516967980) (lf 3691421747) (lf 3691421747)) (node (lf 114912791167120) (lf 1144026463994593356) (lf 114912791167120) (lf 114912791167120)) (node (lf 1007707) (lf 1153002877862707212) (lf 1007707) (lf 1007707))) (node (node (lf 1515673) (lf 113254932529180) (lf 1515673) (lf 1515673)) (node (lf 9224227824150620029098) (lf 116555749425198) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14564368585) (lf 9371972927815693402198) (lf 14564368585) (lf 14564368585)) (node (lf 3211543) (lf 1153006176934510612) (lf 3211543) (lf 3211543))) (node (node (lf 88253503491431971867082756) (lf 1144030862041055260) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 97926681115943860034904068) (lf 98962489688116) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 131407277777063) (lf 1022421578547707918) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522881) (lf 1153012774407028762) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 548899) (lf 3457357) (lf 990906277566218266) (lf 548899)) (node (lf 88859811084653856798556166) (lf 1144039658134208540) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393167559) (lf 954875276826345526) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638241449) (lf 124807187447830) (lf 15638241449) (lf 15638241449))) (node (node (lf 11476885643) (lf 3375485) (lf 7674737344151785357360) (lf 11476885643)) (node (lf 103915728511117) (lf 1144008871808188460) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306960629901) (lf 9298122885732774887482) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577312605488510795824) (lf 118759873077336) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 29139004465171) (lf 126450683084805) (lf 8560226107782356140102) (lf 29139004465171)) (node (lf 103915996995749) (lf 1144013269854748718) (lf 103915996995749) (lf 103915996995749)) (node (lf 12544308434414017740820) (lf 113257214591054) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 14093884496544902529086) (lf 990899679556829196) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 15944730714125) (lf 1135006070465789980) (lf 15944730714125) (lf 15944730714125)) (node (lf 4228309039) (lf 139646433230894) (lf 4228309039) (lf 4228309039)) (node (lf 8523620431) (lf 125351842578528) (lf 8523620431) (lf 8523620431)) (node (lf 3326245) (lf 140750106034196) (lf 3326245) (lf 3326245)))) (node (node (node (lf 303109) (lf 3293529) (lf 1044938478649671716) (lf 303109)) (node (lf 7046766629) (lf 810734800788160542) (lf 7046766629) (lf 7046766629)) (node (lf 7047028807) (lf 116555749425206) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 1022418281489170468) (lf 1941707) (lf 1941707))) (node (node (lf 918813498284261508) (lf 98959536390151) (lf 140750106329144) (lf 918813498284261508)) (node (lf 26941189316623) (lf 8412553061706957799468) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 9298194943326812946490) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859795) (lf 1044959921273897028) (lf 1859795) (lf 1859795))) (node (node (lf 954862087250813060) (lf 86864505847836) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 34638307680295) (lf 102260621656110) (lf 34638307680295) (lf 34638307680295)) (node (lf 990910679573102740) (lf 1035944469373599828) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 3449251) (lf 7010456380421731205134) (lf 3449251) (lf 3449251))) (node (node (lf 10671546511) (lf 954865381221548060) (lf 10671546511) (lf 10671546511)) (node (lf 139650796044446) (lf 1135006070465806388) (lf 139650796044446) (lf 139650796044446)) (node (lf 811075) (lf 9372081023002843512934) (lf 811075) (lf 811075)) (node (lf 3178801) (lf 1153006177068728342) (lf 3178801) (lf 3178801)))) (node (node (node (lf 204817) (lf 3457381) (lf 855787294433984550) (lf 204817)) (node (lf 3154485291) (lf 954849988461625374) (lf 3154485291) (lf 3154485291)) (node (lf 15638143177) (lf 1144039658134208566) (lf 15638143177) (lf 15638143177)) (node (lf 7584194605) (lf 124809335062566) (lf 7584194605) (lf 7584194605))) (node (node (lf 1187857) (lf 102263641554990) (lf 140750643232836) (lf 1187857)) (node (lf 3288719377) (lf 954857686519414828) (lf 3288719377) (lf 3288719377)) (node (lf 62128917192783) (lf 9298113888429124780108) (lf 62128917192783) (lf 62128917192783)) (node (lf 13798732086115580952630) (lf 127558584336488) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 3825410071) (lf 918828887084204060) (lf 3825410071) (lf 3825410071)) (node (lf 1531963) (lf 113255738097710) (lf 1531963) (lf 1531963)) (node (lf 118211594469526) (lf 9372081013107238862932) (lf 118211594469526) (lf 118211594469526)) (node (lf 3211535) (lf 990896381156114446) (lf 3211535) (lf 3211535))) (node (node (lf 87650737709102135901454371) (lf 963883575726948380) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 14161600707) (lf 927840486801653812) (lf 14161600707) (lf 14161600707)) (node (lf 128108474179749) (lf 1022431474018287628) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309881) (lf 7674701301061115166742) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1384601) (lf 3375473) (lf 936852088397889584) (lf 1384601)) (node (lf 59926403915789) (lf 1134993975838375966) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388872717) (lf 927843783860142138) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584211023) (lf 140754334122032) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027202705) (lf 1035940071326973957) (lf 1153035866567475262) (lf 14027202705)) (node (lf 3691405347) (lf 9298185928430976794668) (lf 3691405347) (lf 3691405347)) (node (lf 6107603027) (lf 9298185946023162839116) (lf 6107603027) (lf 6107603027)) (node (lf 2056379) (lf 7010510422517748121612) (lf 2056379) (lf 2056379))) (node (node (lf 32437673631771) (lf 6442827804) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227823600260169882) (lf 117654187327534) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 6107521051) (lf 1144031961552912470) (lf 6107521051) (lf 6107521051)) (node (lf 3326231) (lf 7010510426915794632724) (lf 3326231) (lf 3326231))) (node (node (lf 88255274414894044227608580) (lf 117655261069340) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 117111747322053) (lf 98963563479092) (lf 117111747322053) (lf 117111747322053)) (node (lf 1071984270166999206) (lf 124809334865934) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3490115) (lf 1153018271965249562) (lf 3490115) (lf 3490115))))) (node (node (node (node (lf 1138823) (lf 3211601) (lf 1044956070164627482) (lf 1138823)) (node (lf 92370185240710) (lf 138546787516444) (lf 92370185240710) (lf 92370185240710)) (node (lf 127007486173379) (lf 1144026463994478646) (lf 127007486173379) (lf 127007486173379)) (node (lf 893003) (lf 1022435872735952918) (lf 893003) (lf 893003))) (node (node (lf 15944059559947) (lf 3473789) (lf 990906279042613296) (lf 15944059559947)) (node (lf 130304812884133) (lf 810742496966901804) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854109071898132620) (lf 102262098313274) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 958563) (lf 127558584074344) (lf 958563) (lf 958563))) (node (node (lf 46732801155093) (lf 139646433230855) (lf 1153049061244076102) (lf 46732801155093)) (node (lf 103916265447573) (lf 116553870131246) (lf 103916265447573) (lf 103916265447573)) (node (lf 119311307530389) (lf 113257214640206) (lf 119311307530389) (lf 119311307530389)) (node (lf 140754603163838) (lf 1153035863212032012) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 156132597465100) (lf 113254932594716) (lf 156132597465100) (lf 156132597465100)) (node (lf 8523341871) (lf 1144039658134208558) (lf 8523341871) (lf 8523341871)) (node (lf 8523571287) (lf 1135033558256894048) (lf 8523571287) (lf 8523571287)) (node (lf 3260711) (lf 1153025968144105492) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1351813) (lf 3440987) (lf 1153040262869221412) (lf 1351813)) (node (lf 11342766245) (lf 1134993975837900830) (lf 11342766245) (lf 11342766245)) (node (lf 5973352521) (lf 117654187327542) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 124809335046180) (lf 1958091) (lf 1958091))) (node (node (lf 1171471) (lf 9060483100) (lf 990906279579484216) (lf 1171471)) (node (lf 34637770711055) (lf 7822338316140471222316) (lf 34637770711055) (lf 34637770711055)) (node (lf 131405666967695) (lf 9372080998813587701818) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389566565) (lf 1022435875957178438) (lf 8389566565) (lf 8389566565))) (node (node (lf 84023517438318590189256710) (lf 927828389891653660) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 93696104730989123407855638) (lf 102262098051118) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7986683991) (lf 1026937269984690260) (lf 7986683991) (lf 7986683991)) (node (lf 3383707) (lf 1153012773601722382) (lf 3383707) (lf 3383707))) (node (node (lf 105014032031895) (lf 1026922976333217820) (lf 105014032031895) (lf 105014032031895)) (node (lf 175926021652528) (lf 837768493180338228) (lf 175926021652528) (lf 175926021652528)) (node (lf 1859779) (lf 124807724097604) (lf 1859779) (lf 1859779)) (node (lf 3391797) (lf 846773497035620374) (lf 3391797) (lf 3391797)))) (node (node (node (lf 598041) (lf 3408231) (lf 7674701309857208188966) (lf 598041)) (node (lf 3959775267) (lf 963857187716382750) (lf 3959775267) (lf 3959775267)) (node (lf 6107537483) (lf 138546787516470) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 103365904982064) (lf 8389501005) (lf 8389501005))) (node (node (lf 3288473613) (lf 139646903238702) (lf 1044949475376562256) (lf 3288473613)) (node (lf 7583703057) (lf 9371909854331165917228) (lf 7583703057) (lf 7583703057)) (node (lf 101553901283135817486237712) (lf 8486466156383682871372) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 15638143161) (lf 140753059471464) (lf 15638143161) (lf 15638143161))) (node (node (lf 5973155865) (lf 94564442800156) (lf 5973155865) (lf 5973155865)) (node (lf 11585104749883086422042) (lf 113257214492718) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 103971162662587912732344344) (lf 1135024762163773526) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3326223) (lf 990906276760911886) (lf 3326223) (lf 3326223))) (node (node (lf 11476983971) (lf 1035941170838618140) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 954862083492184116) (lf 55530505150531) (lf 55530505150531)) (node (lf 1062975421309026468) (lf 1022398488803180558) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3473723) (lf 990906277297782806) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138699) (lf 3482023) (lf 140750106263600) (lf 1138699)) (node (lf 11068532859376786292748) (lf 94561624244268) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 114912724082829) (lf 9298086856935755857978) (lf 114912724082829) (lf 114912724082829)) (node (lf 7449927727) (lf 1022421581366280248) (lf 7449927727) (lf 7449927727))) (node (node (lf 1812127763) (lf 1035941170838618117) (lf 1153049060707205182) (lf 1812127763)) (node (lf 12550824099) (lf 9371981911925203976236) (lf 12550824099) (lf 12550824099)) (node (lf 5839151171) (lf 1144026463994773580) (lf 5839151171) (lf 5839151171)) (node (lf 208915598884980) (lf 990888684440387596) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 50031738740763) (lf 139646432821276) (lf 50031738740763) (lf 50031738740763)) (node (lf 139100905971885) (lf 1135024762163740718) (lf 139100905971885) (lf 139100905971885)) (node (lf 14832795852) (lf 7516979290) (lf 14832795852) (lf 14832795852)) (node (lf 3375389) (lf 7674638249566820237332) (lf 3375389) (lf 3375389))) (node (node (lf 99517413531813) (lf 125351037190172) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 9371981916323250487348) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243941) (lf 1022408384810631188) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260741) (lf 855787293628678170) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155655) (lf 3227975) (lf 7674701303260138422298) (lf 155655)) (node (lf 8412526037914533249156) (lf 125351037239324) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 56630687899719) (lf 954865381221548086) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227529) (lf 1022424877485293588) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 2885902347) (lf 3506547) (lf 1153025970023153712) (lf 2885902347)) (node (lf 97318390292621) (lf 963864884029014060) (lf 97318390292621) (lf 97318390292621)) (node (lf 130306155323589) (lf 8486457139288823463994) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114718415) (lf 124807321976894) (lf 17114718415) (lf 17114718415))) (node (node (lf 10403111059) (lf 1144030862041055239) (lf 1153035866970128452) (lf 10403111059)) (node (lf 11363446580124630417428) (lf 927840484519739438) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 14430134467) (lf 963883576398102606) (lf 14430134467) (lf 14430134467)) (node (lf 141304224522429) (lf 936852085981970444) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 85232590957988797898440714) (lf 954862082686615580) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1135011022429913260) (lf 7516930094) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510305367) (lf 1144039658134208602) (lf 6510305367) (lf 6510305367)) (node (lf 3359011) (lf 1153022669609173012) (lf 3359011) (lf 3359011)))) (node (node (node (lf 1597579) (lf 3424597) (lf 846773497975144484) (lf 1597579)) (node (lf 1384489) (lf 9371720695450234617886) (lf 1384489) (lf 1384489)) (node (lf 8486466154191170060422) (lf 1035941170838618166) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 1022424877887946778) (lf 811083) (lf 811083))) (node (node (lf 80999653353768227677749252) (lf 3408255) (lf 140752253747248) (lf 80999653353768227677749252)) (node (lf 8707655931444491223180) (lf 94564040228908) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 44535523139599) (lf 102262098362426) (lf 44535523139599) (lf 44535523139599)) (node (lf 974899) (lf 124809335259198) (lf 974899) (lf 974899))) (node (node (lf 83418980840616371656237060) (lf 1144040757645852677) (lf 1153049061915164752) (lf 83418980840616371656237060)) (node (lf 828761849185206420) (lf 126450682740782) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 121510599237781) (lf 9298194954321929224270) (lf 121510599237781) (lf 121510599237781)) (node (lf 3162371) (lf 1153049057351761932) (lf 3162371) (lf 3162371))) (node (node (lf 2080595983) (lf 125351036895260) (lf 2080595983) (lf 2080595983)) (node (lf 34638576082975) (lf 139646433361966) (lf 34638576082975) (lf 34638576082975)) (node (lf 8523538511) (lf 1035953266137808996) (lf 8523538511) (lf 8523538511)) (node (lf 3440941) (lf 1153035863748902932) (lf 3440941) (lf 3440941)))) (node (node (node (lf 581639) (lf 3318163) (lf 7010555472807673069606) (lf 581639)) (node (lf 12416524453) (lf 7822338308443889827870) (lf 12416524453) (lf 12416524453)) (node (lf 14564270279) (lf 138546787336246) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 103365233893414) (lf 2056363) (lf 2056363))) (node (node (lf 81605370723245044590043142) (lf 1035914782559158277) (lf 882809993186279486) (lf 81605370723245044590043142)) (node (lf 91277957943850287122137102) (lf 927836087681400876) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8781587041621250719886) (lf 927853680941187148) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 7852433461) (lf 124809335406672) (lf 7852433461) (lf 7852433461))) (node (node (lf 118208171532435) (lf 86868935032860) (lf 118208171532435) (lf 118208171532435)) (node (lf 3825655849) (lf 963882476215304238) (lf 3825655849) (lf 3825655849)) (node (lf 119311441748119) (lf 1026937270790029396) (lf 119311441748119) (lf 119311441748119)) (node (lf 3293449) (lf 8560081961807954444302) (lf 3293449) (lf 3293449))) (node (node (lf 1294488) (lf 954875276826345500) (lf 1294488) (lf 1294488)) (node (lf 1597507) (lf 7822338320538517733428) (lf 1597507) (lf 1597507)) (node (lf 57731139018789) (lf 1022408384273760268) (lf 57731139018789) (lf 57731139018789)) (node (lf 3359031) (lf 846777895082197014) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1384583) (lf 3228009) (lf 140752253665318) (lf 1384583)) (node (lf 12550758563) (lf 1144001175227154462) (lf 12550758563) (lf 12550758563)) (node (lf 13758980291) (lf 7896125300132025040954) (lf 13758980291) (lf 13758980291)) (node (lf 15906676909) (lf 1022425978875985968) (lf 15906676909) (lf 15906676909))) (node (node (lf 11879456911) (lf 9060614198) (lf 17181671612) (lf 11879456911)) (node (lf 11879645328) (lf 1135001672419590188) (lf 11879645328) (lf 11879645328)) (node (lf 941365585509941392) (lf 1035940071327088716) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 140753059381432) (lf 1152999579327774732) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 1253525) (lf 98959536537628) (lf 1253525) (lf 1253525)) (node (lf 103916399648923) (lf 116554675683374) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564384981) (lf 1135024762163822678) (lf 14564384981) (lf 14564384981)) (node (lf 3293461) (lf 990874391325884436) (lf 3293461) (lf 3293461))) (node (node (lf 55528894275619) (lf 116554675683356) (lf 55528894275619) (lf 55528894275619)) (node (lf 97926681079912863791333380) (lf 963869283820683316) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563847118798886) (lf 1022418280012775438) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3408193) (lf 990882088310046746) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286731) (lf 3375437) (lf 1153029267081691162) (lf 286731)) (node (lf 56628540153895) (lf 139646433230876) (lf 56628540153895) (lf 56628540153895)) (node (lf 98531217821732469624815622) (lf 102262098051126) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 1022413882503069718) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624254603) (lf 3449251) (lf 990899681972748336) (lf 13624254603)) (node (lf 103915728511141) (lf 1035922479140683820) (lf 103915728511141) (lf 103915728511141)) (node (lf 130306155323533) (lf 963872580879171642) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577312605488510992464) (lf 108864268427334) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 14161240211) (lf 126450683035653) (lf 140752253911108) (lf 14161240211)) (node (lf 103916265447603) (lf 1035926877187244078) (lf 103916265447603) (lf 103916265447603)) (node (lf 12544308436063486623812) (lf 9298122896727891165262) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1153060609606779068) (lf 7674701295563557027852) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 102265185853586) (lf 1026919677798285340) (lf 102265185853586) (lf 102265185853586)) (node (lf 4228341807) (lf 126450683084846) (lf 4228341807) (lf 4228341807)) (node (lf 6510272591) (lf 138546787516506) (lf 6510272591) (lf 6510272591)) (node (lf 3227941) (lf 972880883537870868) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3211609) (lf 855787294299766820) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 86867861422110) (lf 7046766631) (lf 7046766631)) (node (lf 4899528773) (lf 963886874261880886) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 124809334964250) (lf 1958125) (lf 1958125))) (node (node (lf 112711552835723) (lf 3539327) (lf 972880885953790008) (lf 112711552835723)) (node (lf 26941189349415) (lf 1144008871808253996) (lf 26941189349415) (lf 26941189349415)) (node (lf 5436465167) (lf 1026922977138868282) (lf 5436465167) (lf 5436465167)) (node (lf 2056419) (lf 1022431477776384068) (lf 2056419) (lf 2056419))) (node (node (lf 954846693886673028) (lf 138546787516423) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638441930775) (lf 918836583665713198) (lf 34638441930775) (lf 34638441930775)) (node (lf 990910679573217428) (lf 9371909876321398472788) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 3293443) (lf 1153002877996924942) (lf 3293443) (lf 3293443))) (node (node (lf 10671579287) (lf 139646432886812) (lf 10671579287) (lf 10671579287)) (node (lf 140200551866527) (lf 98962489393204) (lf 140200551866527) (lf 140200551866527)) (node (lf 193520556769360) (lf 1144039658134306916) (lf 193520556769360) (lf 193520556769360)) (node (lf 3408175) (lf 140752253517844) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1630343) (lf 3375461) (lf 846777896155938854) (lf 1630343)) (node (lf 15637881001) (lf 7822347315643144585246) (lf 15637881001) (lf 15637881001)) (node (lf 15638012101) (lf 138546787385398) (lf 15638012101) (lf 15638012101)) (node (lf 7584194661) (lf 1022424878693253158) (lf 7584194661) (lf 7584194661))) (node (node (lf 7600770206283894702214) (lf 9060139054) (lf 1044939579771912254) (lf 7600770206283894702214)) (node (lf 3288719405) (lf 9371873825534146887724) (lf 3288719405) (lf 3288719405)) (node (lf 1712209) (lf 8412670172889455689804) (lf 1712209) (lf 1712209)) (node (lf 7986798679) (lf 124809335472216) (lf 7986798679) (lf 7986798679))) (node (node (lf 963857191877664902) (lf 810742494416699420) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 12416622761) (lf 112157702848558) (lf 12416622761) (lf 12416622761)) (node (lf 118761685926038) (lf 9371981933915436531796) (lf 118761685926038) (lf 118761685926038)) (node (lf 3244301) (lf 936852086116188174) (lf 3244301) (lf 3244301))) (node (node (lf 1335331) (lf 112157702848540) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 918833287546896436) (lf 13624713411) (lf 13624713411)) (node (lf 107598678076771388835266596) (lf 124807187365900) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3522871) (lf 936852086653059094) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1253521) (lf 3391851) (lf 855787295105073200) (lf 1253521)) (node (lf 26941055131661) (lf 1134993975838244894) (lf 26941055131661) (lf 26941055131661)) (node (lf 927853687049044106) (lf 9298077849736501100602) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1957999) (lf 1044959919931719728) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 139647037456438) (lf 7969930293024530235454) (lf 14026940557)) (node (lf 3959857203) (lf 1135001672419639340) (lf 3959857203) (lf 3959857203)) (node (lf 114912656949392) (lf 1026932871938179148) (lf 114912656949392) (lf 114912656949392)) (node (lf 1007675) (lf 1153003977374351372) (lf 1007675) (lf 1007675))) (node (node (lf 1777817) (lf 116553870065692) (lf 1777817) (lf 1777817)) (node (lf 9224227824150620029082) (lf 1135023662652096558) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14564368537) (lf 1035945569556414550) (lf 14564368537) (lf 14564368537)) (node (lf 3227927) (lf 846766899831537684) (lf 3227927) (lf 3227927))) (node (node (lf 88255274378863047984037892) (lf 117653784674332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 117111747289283) (lf 98963563429940) (lf 117111747289283) (lf 117111747289283)) (node (lf 128108608413863) (lf 1022424877082640398) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 846773497304055834) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 1153035864151556122) (lf 77978150488493595035746308)) (node (lf 88859811120682653817520134) (lf 126451354222620) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 127007486189767) (lf 963882476215304246) (lf 127007486189767) (lf 127007486189767)) (node (lf 1049465172316979368) (lf 1022421579084578838) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 13624369291) (lf 3391869) (lf 990900781484392496) (lf 13624369291)) (node (lf 130304812916909) (lf 7527082324569524437036) (lf 130304812916909) (lf 130304812916909)) (node (lf 8707854109071898132676) (lf 9371909862027747311674) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577312605488242360368) (lf 138003206340696) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 46732801122323) (lf 7516979205) (lf 1153035867104346182) (lf 46732801122323)) (node (lf 103915996995733) (lf 102258474139694) (lf 103915996995733) (lf 103915996995733)) (node (lf 12544308436063486509076) (lf 1135020364117262414) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 141304358887615) (lf 990900779068473356) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 156132597514260) (lf 1144013269854748700) (lf 156132597514260) (lf 156132597514260)) (node (lf 4228309023) (lf 1035953265466703918) (lf 4228309023) (lf 4228309023)) (node (lf 6510207007) (lf 1135032458745249888) (lf 6510207007) (lf 6510207007)) (node (lf 3162407) (lf 7674701299961603538964) (lf 3162407) (lf 3162407)))) (node (node (node (lf 565253) (lf 3342681) (lf 140750106165284) (lf 565253)) (node (lf 3825606697) (lf 9371756724247253647390) (lf 3825606697) (lf 3825606697)) (node (lf 5436416069) (lf 1135023662652096566) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 103365099675684) (lf 1941675) (lf 1941675))) (node (node (lf 7527046280383705464964) (lf 102263641554972) (lf 7674701319752812838968) (lf 7527046280383705464964)) (node (lf 61026184060967) (lf 8486340038001930223660) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858300559) (lf 9371981919621785370682) (lf 114912858300559) (lf 114912858300559)) (node (lf 1859763) (lf 140752723673156) (lf 1859763) (lf 1859763))) (node (node (lf 1237015) (lf 810734797835190300) (lf 1237015) (lf 1237015)) (node (lf 34638307581975) (lf 102261024309294) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 116555749474388) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 990876589946519566) (lf 3482023) (lf 3482023))) (node (node (lf 12819095703) (lf 963872580610506780) (lf 12819095703) (lf 12819095703)) (node (lf 17047216286) (lf 1144013269854765108) (lf 17047216286) (lf 17047216286)) (node (lf 811043) (lf 1144052852273938544) (lf 811043) (lf 811043)) (node (lf 3244337) (lf 846767999477399574) (lf 3244337) (lf 3244337)))) (node (node (node (lf 335889) (lf 3506533) (lf 120958896881702) (lf 335889)) (node (lf 3020251171) (lf 954849988864278558) (lf 3020251171) (lf 3020251171)) (node (lf 1663051) (lf 126451354222646) (lf 1663051) (lf 1663051)) (node (lf 8389501029) (lf 140752723427366) (lf 8389501029) (lf 8389501029))) (node (node (lf 1140973581) (lf 117656804573230) (lf 936857586761334854) (lf 1140973581)) (node (lf 7583703087) (lf 9371900847131911159852) (lf 7583703087) (lf 7583703087)) (node (lf 62127843418185) (lf 9371900864724097204300) (lf 62127843418185) (lf 62127843418185)) (node (lf 17248887001) (lf 17181671523) (lf 17248887001) (lf 17248887001))) (node (node (lf 5972893719) (lf 927836086473162780) (lf 5972893719) (lf 5972893719)) (node (lf 11585104751532957909034) (lf 113256140750894) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1777753) (lf 117654187360342) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 1153025967741452302) (lf 3244303) (lf 3244303))) (node (node (lf 11208532131) (lf 113255738097692) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 9298086853637220974644) (lf 14161633475) (lf 14161633475)) (node (lf 1062977070778040516) (lf 1022435872064864268) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3359035) (lf 990896381692985366) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1646745) (lf 3408241) (lf 972880885416919088) (lf 1646745)) (node (lf 11068262641749675245580) (lf 1144001175227334686) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12249124497688531386436) (lf 927843784262795322) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584210991) (lf 103366441852984) (lf 7584210991) (lf 7584210991))) (node (node (lf 1204243) (lf 1144026463994478597) (lf 990910678028714046) (lf 1204243)) (node (lf 12550840499) (lf 9371972904725949218860) (lf 12550840499) (lf 12550840499)) (node (lf 5704933443) (lf 9298194953222417596492) (lf 5704933443) (lf 5704933443)) (node (lf 2072701) (lf 846773496364531724) (lf 2072701) (lf 2072701))) (node (node (lf 50029859676187) (lf 126450682675228) (lf 50029859676187) (lf 50029859676187)) (node (lf 103916399665325) (lf 1026938369496236078) (lf 103916399665325) (lf 103916399665325)) (node (lf 12765696388194831515674) (lf 9372081014206750490710) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162395) (lf 1153012774004375572) (lf 3162395) (lf 3162395))) (node (node (lf 99517413499043) (lf 1135024762163740700) (lf 99517413499043) (lf 99517413499043)) (node (lf 125907840344261) (lf 1144013269855109172) (lf 125907840344261) (lf 125907840344261)) (node (lf 1044962122311188646) (lf 1044959917650018318) (lf 1044962122311188646) (lf 1044962122311188646)) (node (lf 3178821) (lf 846777895350632474) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3244369) (lf 140752253567002) (lf 1204359)) (node (lf 1035920284480454790) (lf 139646433361948) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023044291) (lf 963883575726948406) (lf 127008023044291) (lf 127008023044291)) (node (lf 892971) (lf 124809334931478) (lf 892971) (lf 892971))) (node (node (lf 42333143932939) (lf 3506557) (lf 8560226095687728234544) (lf 42333143932939)) (node (lf 130303739076749) (lf 810742498443296812) (lf 130303739076749) (lf 130303739076749)) (node (lf 8707854107422429315212) (lf 1135009369000984634) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 17181409379) (lf 958547) (lf 958547))) (node (node (lf 46732801187861) (lf 139647037456480) (lf 990910679236673616) (lf 46732801187861)) (node (lf 101716973625493) (lf 117653515976750) (lf 101716973625493) (lf 101716973625493)) (node (lf 121510330785989) (lf 1135020364117311566) (lf 121510330785989) (lf 121510330785989)) (node (lf 1153061709118554302) (lf 990910674673270796) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1302559) (lf 116553870131228) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 126451354222638) (lf 8523341855) (lf 8523341855)) (node (lf 6107619359) (lf 1144040757645852768) (lf 6107619359) (lf 6107619359)) (node (lf 3309863) (lf 990899680093700116) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1613957) (lf 3473755) (lf 1044956070835716132) (lf 1613957)) (node (lf 11879653543) (lf 1144001175226859550) (lf 11879653543) (lf 11879653543)) (node (lf 7047094345) (lf 117655261069366) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 1044959919126413348) (lf 1958059) (lf 1958059))) (node (node (lf 43432789811215) (lf 126450682527749) (lf 1153035866164822072) (lf 43432789811215)) (node (lf 91276186993368266130636814) (lf 7896125292435443646508) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 113813078204559) (lf 7822347340931912024140) (lf 113813078204559) (lf 113813078204559)) (node (lf 8389566549) (lf 124809335324742) (lf 8389566549) (lf 8389566549))) (node (node (lf 84023517546404981246148614) (lf 86867458637852) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 93696104730988573316399126) (lf 1135009369000722478) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 5973401623) (lf 1035944469373648980) (lf 5973401623) (lf 5973401623)) (node (lf 3178761) (lf 846773496498749454) (lf 3178761) (lf 3178761))) (node (node (lf 105014031999119) (lf 102262098051100) (lf 105014031999119) (lf 105014031999119)) (node (lf 21475344440) (lf 8486340042399976734772) (lf 21475344440) (lf 21475344440)) (node (lf 1859747) (lf 1022395190134030348) (lf 1859747) (lf 1859747)) (node (lf 3424565) (lf 7010555464011580047382) (lf 3424565) (lf 3424565)))) (node (node (node (lf 598057) (lf 3424615) (lf 990896382766727206) (lf 598057)) (node (lf 3959775243) (lf 963857188119035934) (lf 3959775243) (lf 3959775243)) (node (lf 6107553867) (lf 139646433361974) (lf 6107553867) (lf 6107553867)) (node (lf 8389500973) (lf 124807187660848) (lf 8389500973) (lf 8389500973))) (node (node (lf 5435957261) (lf 139647037456430) (lf 140751448539216) (lf 5435957261)) (node (lf 91882494582086001678942224) (lf 94564443177004) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 101553901350691461298454544) (lf 963882477960216652) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17181769944) (lf 6124958620587021942796) (lf 17181769944) (lf 17181769944))) (node (node (lf 10268893333) (lf 1035922479140667420) (lf 10268893333) (lf 10268893333)) (node (lf 94905178124557991190806554) (lf 1135020364117164078) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691792317210438565912) (lf 1144031961552732246) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 3178773) (lf 1153035863346249742) (lf 3178773) (lf 3178773))) (node (node (lf 12013854883) (lf 113257214492700) (lf 12013854883) (lf 12013854883)) (node (lf 55531042021443) (lf 954862084565925940) (lf 55531042021443) (lf 55531042021443)) (node (lf 1892455) (lf 1022399588314824718) (lf 1892455) (lf 1892455)) (node (lf 3506491) (lf 1153035863883120662) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1006739467) (lf 3539313) (lf 7674701315354766327856) (lf 1006739467)) (node (lf 11068532857727317475340) (lf 837764092583591980) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121509793849541) (lf 9371873833230728282170) (lf 121509793849541) (lf 121509793849541)) (node (lf 8523735087) (lf 1022424879901212728) (lf 8523735087) (lf 8523735087))) (node (node (lf 10134659219) (lf 116557293027412) (lf 990900782826569796) (lf 10134659219)) (node (lf 12550824083) (lf 1135001672419770412) (lf 12550824083) (lf 12550824083)) (node (lf 6107586627) (lf 954876376740692046) (lf 6107586627) (lf 6107586627)) (node (lf 208915598884972) (lf 1153018271025725452) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 50031738707987) (lf 98959670804508) (lf 50031738707987) (lf 50031738707987)) (node (lf 103916332548268) (lf 1144031961552699438) (lf 103916332548268) (lf 103916332548268)) (node (lf 16913244372) (lf 138546787385434) (lf 16913244372) (lf 16913244372)) (node (lf 3440925) (lf 990888684977258516) (lf 3440925) (lf 3440925))) (node (node (lf 125905692598437) (lf 126450683035676) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 1135006070466281524) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498697) (lf 792714904921833492) (lf 57731273498697) (lf 57731273498697)) (node (lf 3293509) (lf 936852086921494554) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286727) (lf 3260743) (lf 990896381961420826) (lf 286727)) (node (lf 8412526040113556504708) (lf 126450683084828) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687948871) (lf 102260621656118) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282128667113555558440) (lf 124809334915092) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9597722763) (lf 3539315) (lf 7305793455477668479024) (lf 9597722763)) (node (lf 103915460059301) (lf 94564040163372) (lf 103915460059301) (lf 103915460059301)) (node (lf 114912724033677) (lf 954865383100809274) (lf 114912724033677) (lf 114912724033677)) (node (lf 139654017630414) (lf 107764756799556) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 12013723795) (lf 117656804655190) (lf 8560262135479863541828) (lf 12013723795)) (node (lf 11363716797751741530148) (lf 954862082686615598) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 14430134419) (lf 8412679181188222074958) (lf 14430134419) (lf 14430134419)) (node (lf 139104127525053) (lf 972880883000999948) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 102815008776339) (lf 963869282075574300) (lf 102815008776339) (lf 102815008776339)) (node (lf 138551150149804) (lf 138546787336238) (lf 138551150149804) (lf 138551150149804)) (node (lf 6510305359) (lf 126451354222682) (lf 6510305359) (lf 6510305359)) (node (lf 3424547) (lf 855787293226024980) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1335443) (lf 3473749) (lf 7010555471708161441828) (lf 1335443)) (node (lf 2751782949) (lf 86865042849822) (lf 2751782949) (lf 2751782949)) (node (lf 8486466157489772093574) (lf 113257214492726) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811051) (lf 1022425977399590938) (lf 811051) (lf 811051))) (node (node (lf 81000833945388945089052676) (lf 3441023) (lf 1153049059767681072) (lf 81000833945388945089052676)) (node (lf 8707709976289488486540) (lf 94564442882092) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 5436465223) (lf 1135009369001033786) (lf 5436465223) (lf 5436465223)) (node (lf 811059) (lf 138003474792510) (lf 811059) (lf 811059))) (node (node (lf 117110136283283) (lf 1144040758115811430) (lf 1044956074325377112) (lf 117110136283283)) (node (lf 846776247694688404) (lf 7516635182) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 119311307415701) (lf 1135020364117442638) (lf 119311307415701) (lf 119311307415701)) (node (lf 3195139) (lf 6124985643284297842702) (lf 3195139) (lf 3195139))) (node (node (lf 34636696838159) (lf 126450682740764) (lf 34636696838159) (lf 34636696838159)) (node (lf 69823216705583) (lf 1144052852273938478) (lf 69823216705583) (lf 69823216705583)) (node (lf 8523538463) (lf 9298194966416557129828) (lf 8523538463) (lf 8523538463)) (node (lf 3457325) (lf 990910675210141716) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1171591) (lf 3342687) (lf 990888686185218086) (lf 1171591)) (node (lf 15637749925) (lf 7896125284738862252062) (lf 15637749925) (lf 15637749925)) (node (lf 15638012103) (lf 139646433181750) (lf 15638012103) (lf 15638012103)) (node (lf 1663147) (lf 124807187578918) (lf 1663147) (lf 1663147))) (node (node (lf 113810124972175) (lf 954857684640038917) (lf 936853188714823742) (lf 113810124972175)) (node (lf 91277957943849737030778894) (lf 8412643133699505373228) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1071971074416656526) (lf 9371873843126332932172) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 8523800679) (lf 1044959922079203408) (lf 8523800679) (lf 8523800679))) (node (node (lf 711652314142883974) (lf 1134993975837704220) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825655833) (lf 112156226453550) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 9371972926716181774420) (lf 119311441649815) (lf 119311441649815)) (node (lf 3326217) (lf 1153018271159943182) (lf 3326217) (lf 3326217))) (node (node (lf 1294480) (lf 112156629106716) (lf 1294480) (lf 1294480)) (node (lf 4765294659) (lf 7896125296833490157620) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280644) (lf 1022413881831981068) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3408183) (lf 7674674279463350894614) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1646727) (lf 3309929) (lf 846777896827027504) (lf 1646727)) (node (lf 12550758539) (lf 1026907583170740254) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 918836585008037946) (lf 13758980235) (lf 13758980235)) (node (lf 16980484301) (lf 1022431476434206768) (lf 16980484301) (lf 16980484301))) (node (node (lf 14026940559) (lf 138547525812278) (lf 140753059151976) (lf 14026940559)) (node (lf 97318323159184) (lf 1144008871808548908) (lf 97318323159184) (lf 97318323159184)) (node (lf 941365585509941392) (lf 112157702963276) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1024123) (lf 6051198665889813790732) (lf 1024123) (lf 1024123))) (node (node (lf 12416393365) (lf 3624255516) (lf 12416393365) (lf 12416393365)) (node (lf 103916399583387) (lf 1026937269984591918) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564384969) (lf 1144031961552781398) (lf 14564384969) (lf 14564384969)) (node (lf 3326229) (lf 1153003977911222292) (lf 3326229) (lf 3326229))) (node (node (lf 55528894308389) (lf 1035944469373550620) (lf 55528894308389) (lf 55528894308389)) (node (lf 97926681115941660810297348) (lf 9298122882434240004148) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 108203214782563297027211302) (lf 103363623280654) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3440961) (lf 7010510430214329516058) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 548875) (lf 3391821) (lf 990900780007997466) (lf 548875)) (node (lf 56628540203047) (lf 125351842578460) (lf 56628540203047) (lf 56628540203047)) (node (lf 98531217821735768226848774) (lf 1135009369000722486) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15638257833) (lf 1022418280549646358) (lf 15638257833) (lf 15638257833))) (node (node (lf 10403045515) (lf 3187075) (lf 8560172052492199690288) (lf 10403045515)) (node (lf 97318390243469) (lf 94565516558380) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793800333) (lf 963872581281824826) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577312605488510992432) (lf 114361826566224) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7748434236364146507923) (lf 139646433181701) (lf 1153049061109858372) (lf 7748434236364146507923)) (node (lf 101716973740197) (lf 98963563118638) (lf 101716973740197) (lf 101716973740197)) (node (lf 12544182333624451366932) (lf 9371909873022863589454) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 1139548160517701820) (lf 990896381021896716) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 102265185853578) (lf 1035926877187244060) (lf 102265185853578) (lf 102265185853578)) (node (lf 4228341791) (lf 7516979246) (lf 4228341791) (lf 4228341791)) (node (lf 8523620439) (lf 139646433362010) (lf 8523620439) (lf 8523620439)) (node (lf 3260709) (lf 120958896734228) (lf 3260709) (lf 3260709)))) (node (node (node (lf 106501) (lf 3227993) (lf 936852087592583204) (lf 106501)) (node (lf 3288670245) (lf 1144001175226794014) (lf 3288670245) (lf 3288670245)) (node (lf 5436416071) (lf 116554273030198) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 1044959918455324698) (lf 1941731) (lf 1941731))) (node (node (lf 112711552868493) (lf 126452897726469) (lf 120958897029176) (lf 112711552868493)) (node (lf 26941189349391) (lf 837764094731173932) (lf 26941189349391) (lf 26941189349391)) (node (lf 5302214671) (lf 9298185936127558189114) (lf 5302214671) (lf 5302214671)) (node (lf 2056403) (lf 1022435875822960708) (lf 2056403) (lf 2056403))) (node (node (lf 7822230218758660702340) (lf 138547525812336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 65425170178103) (lf 927843783054671918) (lf 65425170178103) (lf 65425170178103)) (node (lf 972894631594852500) (lf 116554675732564) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 3326211) (lf 1153003977508569102) (lf 3326211) (lf 3326211))) (node (node (lf 10671579279) (lf 918836583665713180) (lf 10671579279) (lf 10671579279)) (node (lf 12819316894) (lf 1035926877187260468) (lf 12819316894) (lf 12819316894)) (node (lf 827491) (lf 1135033558256975974) (lf 827491) (lf 827491)) (node (lf 3440943) (lf 1153049057888632852) (lf 3440943) (lf 3440943)))) (node (node (node (lf 204807) (lf 3391845) (lf 7674674288259443916838) (lf 204807)) (node (lf 8560118009301034123428) (lf 7896134291938117009438) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564335817) (lf 139646433230902) (lf 14564335817) (lf 14564335817)) (node (lf 8389533805) (lf 1022425978204897318) (lf 8389533805) (lf 8389533805))) (node (node (lf 927820697673220230) (lf 102258474074117) (lf 140750240579646) (lf 927820697673220230)) (node (lf 62125695688749) (lf 954857685043019820) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412365) (lf 8486457149184428113996) (lf 53331750412365) (lf 53331750412365)) (node (lf 7986798647) (lf 1044959922616074328) (lf 7986798647) (lf 7986798647))) (node (node (lf 1253401) (lf 94561624227868) (lf 1253401) (lf 1253401)) (node (lf 12416622745) (lf 1135019264605519918) (lf 12416622745) (lf 12416622745)) (node (lf 972895731106496662) (lf 1135023662652325972) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3260685) (lf 120958896685070) (lf 3260685) (lf 3260685))) (node (node (lf 2617548835) (lf 1144026463994478620) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 9371864822732938641460) (lf 14161584323) (lf 14161584323)) (node (lf 130307766132933) (lf 1022424876948422668) (lf 130307766132933) (lf 130307766132933)) (node (lf 3178809) (lf 120958896750614) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1384593) (lf 3457387) (lf 882808892869345328) (lf 1384593)) (node (lf 24741897609229) (lf 1144001175227203614) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 9371864826031473524794) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 140749300326448) (lf 7584211047) (lf 7584211047))) (node (node (lf 1450129) (lf 102263641866298) (lf 990906279982137406) (lf 1450129)) (node (lf 3557187619) (lf 1144008871808598060) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 112157703012428) (lf 1728595) (lf 1728595)) (node (lf 2072827) (lf 990876589812301836) (lf 2072827) (lf 2072827))) (node (node (lf 14564139161) (lf 117653515911196) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150619963546) (lf 1144030862041055278) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 977398781112287384) (lf 9371981935014948159574) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3277079) (lf 7231862348601457147924) (lf 3277079) (lf 3277079))) (node (node (lf 88255274414891845003001860) (lf 117654187327516) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125907840311491) (lf 1135006070466101300) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1022425976594284558) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359043) (lf 7010555466210603302938) (lf 3359043) (lf 3359043))))) (node (node (node (node (lf 1138821) (lf 3539277) (lf 990910675612794906) (lf 1138821)) (node (lf 88859811120685952419553286) (lf 1135033558256893980) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023060679) (lf 112157702848566) (lf 127008023060679) (lf 127008023060679)) (node (lf 909421) (lf 1022424877619511318) (lf 909421) (lf 909421))) (node (node (lf 7453250302387237781643) (lf 3416479) (lf 8560181059691454447664) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 7600869300864496861228) (lf 130304007577741) (lf 130304007577741)) (node (lf 8117504253868195217548) (lf 102261024571450) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 13577312604388730732592) (lf 14765490275) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 29139004497941) (lf 7516979207) (lf 1153040265150922822) (lf 29139004497941)) (node (lf 99517816152213) (lf 112155286749230) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510599237843) (lf 1144027563506221134) (lf 121510599237843) (lf 121510599237843)) (node (lf 140754603163886) (lf 1153030365653811212) (lf 140754603163886) (lf 140754603163886))) (node (node (lf 156132597514252) (lf 102258474139676) (lf 156132597514252) (lf 156132597514252)) (node (lf 8523341879) (lf 125351842578478) (lf 8523341879) (lf 8523341879)) (node (lf 8523620383) (lf 1144039658134208608) (lf 8523620383) (lf 8523620383)) (node (lf 3211559) (lf 7969849205141493235732) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1155205) (lf 3359067) (lf 7674701308757696561188) (lf 1155205)) (node (lf 7046832169) (lf 918821190502891550) (lf 7046832169) (lf 7046832169)) (node (lf 5973286981) (lf 1144030862041055286) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 124807187562532) (lf 1958115) (lf 1958115))) (node (node (lf 918828891447050372) (lf 112159246352412) (lf 990896383974686776) (lf 918828891447050372)) (node (lf 34637904994319) (lf 837764096207568940) (lf 34637904994319) (lf 34637904994319)) (node (lf 131405666967751) (lf 1135009369001164858) (lf 131405666967751) (lf 131405666967751)) (node (lf 1728691) (lf 140754334285892) (lf 1728691) (lf 1728691))) (node (node (lf 47832447049751) (lf 86865042718748) (lf 47832447049751) (lf 47832447049751)) (node (lf 65425170161703) (lf 1026922976333217838) (lf 65425170161703) (lf 65425170161703)) (node (lf 5973401683) (lf 1135023662652145748) (lf 5973401683) (lf 5973401683)) (node (lf 3514795) (lf 846767998940528654) (lf 3514795) (lf 3514795))) (node (node (lf 12819095695) (lf 102260621656092) (lf 12819095695) (lf 12819095695)) (node (lf 4228325425) (lf 7527109350565335220276) (lf 4228325425) (lf 4228325425)) (node (lf 1876195) (lf 124805710831654) (lf 1876195) (lf 1876195)) (node (lf 3309873) (lf 7674593214670058078230) (lf 3309873) (lf 3309873)))) (node (node (node (lf 598033) (lf 3539301) (lf 1044938478783889446) (lf 598033)) (node (lf 3959791659) (lf 954849989938020382) (lf 3959791659) (lf 3959791659)) (node (lf 5302231115) (lf 1135033558256894006) (lf 5302231115) (lf 5302231115)) (node (lf 7315693645) (lf 828759095103651888) (lf 7315693645) (lf 7315693645))) (node (node (lf 3288473615) (lf 6040174597) (lf 140750777450566) (lf 3288473615)) (node (lf 62125695672361) (lf 963864884297777196) (lf 62125695672361) (lf 62125695672361)) (node (lf 62128917192781) (lf 963882476483821644) (lf 62128917192781) (lf 62128917192781)) (node (lf 17248886969) (lf 17181728988) (lf 17248886969) (lf 17248886969))) (node (node (lf 3825410069) (lf 963864884028997660) (lf 3825410069) (lf 3825410069)) (node (lf 11585104751532957909018) (lf 1026933971449659438) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332287348821) (lf 1035945568885227606) (lf 53332287348821) (lf 53332287348821)) (node (lf 3260687) (lf 990900779202691086) (lf 3260687) (lf 3260687))) (node (node (lf 11476967587) (lf 113256140750876) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 9371873829932193398836) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1062977070778040484) (lf 124809334849548) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3391803) (lf 1153025968278323222) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1646761) (lf 3441009) (lf 120958896963632) (lf 1646761)) (node (lf 11068532859376786292772) (lf 9372080983420424912926) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12249124497688531386380) (lf 8486430117691059191866) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735143) (lf 124807187726392) (lf 8523735143) (lf 8523735143))) (node (node (lf 1543675923) (lf 1144026463994478599) (lf 1153040264614051902) (lf 1543675923)) (node (lf 12148170915) (lf 1035922479812231212) (lf 12148170915) (lf 12148170915)) (node (lf 5704933395) (lf 9371981929517390020684) (lf 5704933395) (lf 5704933395)) (node (lf 1711436586065756268) (lf 7010555458514021908492) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 32437539397651) (lf 7516569628) (lf 32437539397651) (lf 32437539397651)) (node (lf 139100906021045) (lf 1035945568885194798) (lf 139100906021045) (lf 139100906021045)) (node (lf 139103053717709) (lf 125351037239386) (lf 139103053717709) (lf 139103053717709)) (node (lf 3244315) (lf 846773496901402644) (lf 3244315) (lf 3244315))) (node (node (lf 125905692565667) (lf 1144031961552699420) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377247941) (lf 9371972909123995729972) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071983720075411622) (lf 140752723230734) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3195205) (lf 990893083426488346) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1335431) (lf 3260753) (lf 1153049058291286042) (lf 1335431)) (node (lf 1035920284480454790) (lf 1144052852273938460) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 127008023109831) (lf 113255738097718) (lf 127008023109831) (lf 127008023109831)) (node (lf 909411) (lf 1022408385213284378) (lf 909411) (lf 909411))) (node (node (lf 24740957921293) (lf 3539325) (lf 1153035865627951152) (lf 24740957921293)) (node (lf 130304812884109) (lf 9371756731943835041836) (lf 130304812884109) (lf 130304812884109)) (node (lf 8707854109071898083468) (lf 1144016568389943354) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 958515) (lf 17181728956) (lf 958515) (lf 958515))) (node (node (lf 83417800140907063963435012) (lf 1035953265466703877) (lf 8560262142076933308496) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 6040240174) (lf 103915996881045) (lf 103915996881045)) (node (lf 121510330785941) (lf 1144027563506270286) (lf 121510330785941) (lf 121510330785941)) (node (lf 140204511707326) (lf 1153040261258608652) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 17044242358287) (lf 117653515976732) (lf 17044242358287) (lf 17044242358287)) (node (lf 34638576148527) (lf 1135033558256893998) (lf 34638576148527) (lf 34638576148527)) (node (lf 8523571279) (lf 138546787516512) (lf 8523571279) (lf 8523571279)) (node (lf 3326247) (lf 990900779605344276) (lf 3326247) (lf 3326247)))) (node (node (node (lf 122887) (lf 3490139) (lf 140752253648932) (lf 122887)) (node (lf 12416524455) (lf 837756398552432670) (lf 12416524455) (lf 12416524455)) (node (lf 7047159881) (lf 1144031961552699446) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 140752723410980) (lf 1859787) (lf 1859787))) (node (node (lf 81604190059559036492267526) (lf 139646432673797) (lf 990910677626060856) (lf 81604190059559036492267526)) (node (lf 91277957943850287122169894) (lf 918828888023990316) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405532684431) (lf 7896134317226884448332) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566517) (lf 1044959921408114758) (lf 8389566517) (lf 8389566517))) (node (node (lf 84023517546408279848181766) (lf 86867861291036) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1515577) (lf 1144016568389681198) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 116555749523540) (lf 48934106488855) (lf 48934106488855)) (node (lf 3211529) (lf 7010555459613533536270) (lf 3211529) (lf 3211529))) (node (node (lf 855771350710796430) (lf 1135009369000722460) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 21475344432) (lf 837768494254080052) (lf 21475344432) (lf 21475344432)) (node (lf 1876069) (lf 1022398488668962828) (lf 1876069) (lf 1876069)) (node (lf 3473717) (lf 7674638250666331865110) (lf 3473717) (lf 3473717)))) (node (node (node (lf 79791760605869320014184452) (lf 3457383) (lf 1153025969352065062) (lf 79791760605869320014184452)) (node (lf 11611234467) (lf 9371909846634584522782) (lf 11611234467) (lf 11611234467)) (node (lf 6107521091) (lf 1144052852273938486) (lf 6107521091) (lf 6107521091)) (node (lf 7315497005) (lf 138001327194160) (lf 7315497005) (lf 7315497005))) (node (node (lf 5436219409) (lf 1035926877187244037) (lf 120960776110168) (lf 5436219409)) (node (lf 97318323159184) (lf 1026915279752085548) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912858317001) (lf 9298122895628379537484) (lf 114912858317001) (lf 114912858317001)) (node (lf 17181769912) (lf 6493893502061884063756) (lf 17181769912) (lf 17181769912))) (node (node (lf 1253527) (lf 94565516541980) (lf 1253527) (lf 1253527)) (node (lf 105016045559987) (lf 1144027563506122798) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691760790363645214744) (lf 1026938369496318038) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3195157) (lf 1153040261392826382) (lf 3195157) (lf 3195157))) (node (node (lf 12013887651) (lf 1135020364117164060) (lf 12013887651) (lf 12013887651)) (node (lf 55530505183301) (lf 9371900851529957670964) (lf 55530505183301) (lf 55530505183301)) (node (lf 65427989127207) (lf 1022401787338113038) (lf 65427989127207) (lf 65427989127207)) (node (lf 3522875) (lf 140752253534230) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1812045835) (lf 3359091) (lf 7969849220534656024624) (lf 1812045835)) (node (lf 11068532859376786243596) (lf 918828887084220460) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 112713566560397) (lf 954865381624414266) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449731119) (lf 124809335210040) (lf 7449731119) (lf 7449731119))) (node (node (lf 10403094675) (lf 1035944469373550597) (lf 7969930296323065118788) (lf 10403094675)) (node (lf 837768498751226002) (lf 1144008871808729132) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14430150867) (lf 954876377143345230) (lf 14430150867) (lf 14430150867)) (node (lf 1711436586065756268) (lf 846777894411108364) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 50031738707979) (lf 837768490630152220) (lf 50031738707979) (lf 50031738707979)) (node (lf 1135011022429913260) (lf 6443188270) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 16913244364) (lf 139646433230938) (lf 16913244364) (lf 16913244364)) (node (lf 3473693) (lf 1153018271562596372) (lf 3473693) (lf 3473693))) (node (node (lf 125906229502117) (lf 7516930076) (lf 125906229502117) (lf 125906229502117)) (node (lf 8412670172895966150788) (lf 1144013269855240244) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 57731273498665) (lf 1022413882368851988) (lf 57731273498665) (lf 57731273498665)) (node (lf 3342661) (lf 972880883940524058) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p36033 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x812942c01b003a062a941c56b0db91bfe37386fe914316c433d86cf041e17923eac6e711411cee39d87d4a503473415f527f8d76195437cc6e70df149f63df87a790f61e9a93dd0351f260c0c85951bf8da21862899d1330779450612c91708df71b9c37d50cd84b24502141c2830c91228637c91bf1141431686685c521891bfe37f87d4a4f3227c39c83baa4ef150c35c527580d649ce03481caa4e30c1c429c85310f61efa937c25722e149b6428888d0f4949961669264a4d70bac1a08338a4d346f43ed516ba2d61aaa3d5c8a30f5549460f48e368157017c92880aaa4cf45943f1526584a60afa931c5650a95498643d8852a4bf19dc2f1474191121d0402f522ba456017a92ec6bb0caa16bc19281e30b921be492dc851111a226292cd23d24761b8292bc82b0ed3223c3b4523b82d648ea440c89711021aaa92ac53f11f11d7e448875e8ac710dc2b1525380be0294928c74b0e7d493e3db88450eb1493607b813aa4971bc49258d0fa49a16142c385891a1d49369268d1f0b32359a926c59b0b3e3412925c6f1249635fc2d2cd110b4a3552925c6f11a06345e6ae858d1a2d340e2c785931a0546263789188a493058c0a352479b4649166be859b1ac92ece17682f117651f2644687c8a4871b0c441c88d11061aaa3ddc8970f7520be444882e8ea3223c3a8524190be1f6a91fc81b0e9722443a5523d82da48ee0778078a47303c403c523780be07b43c5873ea46b05ac919c0f103951d0e02f8743106148ae9158740a46303bc917c16b039548b6417922b911220723c6c8890f1948a60738078a44f44cc1dd522582de01e20c7c5650af906360c780210319488e11781eaa44303c40e4807509d5487e17e82fb23d91f7e3ef87ed10811c6637886810e31487607781c8a43703cc03c52198fda1f7a90bc44f0aa147263e5885f90f6217a315c62b23921f6a8e3c6ed0746471a90ac2cd0585484e37682f107420d52450c8a10faa1c4e37487130d4a0d52908d165112545c6376838b238d44de376838f02f644dc1ab862922e144de1c79136a3a7194c8e947358b621cd2203c4070bc5483e2fd868ea41b118c24a520b889a01e23bac88f0ee922563a1805e8fa721143e9473b8e761e82437c86f0c551cc63988894a41313443495207867e0f0a41bc8a3106d481603880750385455e3799156a4071b9c32e82cd0dfa48061df8849912a225c3f247378e6e21228ffc5010a0600b2171c6f3075a1c7a170c2e300de0b828fec0bb098d47ee33e86e90d960eac38951f988d611a401646f78dd21bdc8e791f78dd21b1c33b87128bcf16c42f351f58b721a0c20f85f6a3e7118c8ec51f1848208ec2eb421d8b7216f410e486b8e7621ac315486d8c560afc43688970f5947be3158893114621aa41fc737107d20e644b8838a3db119c232802c87ab1ae404a83d5021a00b28f5c2d90d1d47a642e88a6a3cf16ec2de802c902721ec40951e5899a131a8f1c187031200b28f0c68f23bf225444b8874a3bb44c443951db8ca644e434787ab114621ca8ecc66b2339475e33891d58dd21c4a8e9c2d90d2547462db86610bad473e8df88a0a39b1ebc42ec88d10b944e612982cf057d1ec689c862a8e6b101c2f347338b6219b431d87131142229c454873b0e661cd4439885d0f62179c15f82c50806187405d84c3099a1a4a8e5c0eb05c9472643d886ea38f0bc41aa51c584b20bc41ae51c384b20b5415f51c1906e46fe4518892a37b21ec3d851bb8f6221ec454421b8096086a8dcc05f0fa21d0e4388742a36f0f2c21145eb809617ac10e51b5807608ec0ea8204a36703bc0e540b1806e0a4c05851b18206040435c51af85ea0daa8d6c6b70a9546ae01c816700f146a62f684472321469e0ea8202a34b01341e884630841468e2db85bb07f5468611e823b0545467e3318614a33b1bcc1308648a3371a0c8ccc4630c9146460259190a32f012c11f8078a32b03fc095519381fe059c0955191843e00ac212518f809a111c03c518d8c1608128c5c29305cd462637983b2a30f16e48c2c6f10d71460e14c9176a3030c9c1a8517f86320d428bec0ff063a04aa8bdd177016619ac151517981d207028bbc03701611e2e448878aa2e708ec8b9517582d607228b9c04b03aa087a000c00f0006000402f84090e7a200644788008dff1cec44986fea2e31aa42ba516f84c20aa41518371011203ac059516983d245a28b6c6ef0cc21c2a30cc6190dfe224c39d87d510fe0d5431386aa8c33186430e86ab06aa45ae441888d0fb145a61f086c1014616bc2e688510e661e9440891430c5211e28b3c06d0add36c66d88d86a2cb228c3ea44e98dd20bc4365835d228a1c4a271c4e300e213a28b1c419005945868628f0308e6431a8afc2cd077d450e32f91429b6316246d8513f8b5e1b0c32c913ea2bb0d041de515b85ea0c9a8acc5b70ba9455e1b786350e1d45563b688890ea9454e45687eb877e1ce639c87eaa2a3112c36e514f8dfa18741aa514d87de00b28a5c1ff229316dc1fb85daa28f1afc32e86f8a28b22943ebc8970fad450e051827ca2830bb41aa513f83d2173289ec67d173944ee3a8888f103144e644b886ca26f1bac0bd8358a26b0b3433e839b07761c4c899c7e32263228c450512f8cba1bf20e3c0a3032d07160e2806d038d44b6036807305cd) (ReplayFast.packedGroup 6 0x4c6e13391fea633022c8bb531783ea0a8a98ac89d0f02065a989c41f09814c46305929ca61f0f3c1fc530d8d021c5a985c6c511054c2601182fea60f182c982c5f10bea18b497dd1f125f6086a981d1cf0df14c060ec8200a5ff047428986f925fb20a444e52fb83aa175a97cc3cb08414bde37c92f5a4220d5a979c3e10a1a11d4978c813104d4bbe340844508a617c2976c4ff0a554bae30685f0a5d3090410d52e782ce0d42972c1dd04354b8e35e92b8a5c30f8c3ff805ea5bf198438445d58c2217521fac66307ea456296ec66122b14b6e04780caa5b31b7c22986e0a5af4b4c36e52d582c2051a969c24d0c294b4631e836ea59f09241a852cd8e7e1e7410843b9859a0ee2068c08f01a14b2e8d8812aa2fb195c8be52c983fe0c82963c65d0df14b163938752a587199c38452c18aaa1b9295fc5c7257b143495dc82910a94ae632d86f8a53b198c1fb9158a4bf470437c525da4220d62926c6670e1548ee33385770e11488e07881c2a3b703c427551c58aee0ff28c6c24b0c29462e08e8c32a2ff04140a3517d87c2171a8bdc6850e2d45be1298850898718ec261514f8796109289cc7b110b544d6392872e8e671ba439940ab805e02aa897c6e724b94336122918c91471bcc8b746198dce186244bc6e7229d22462db929c911f0b3c8ed488d806e45ea445c6e9226917562db85d4880f1b3420344e9874613a2444c6ed2199221e020924c910b16c492f487f849248ea43dc033244521e6373912e90e305841a8486f8cea44e2434c39f2389219e0b3917c90cb09148bf485981d6462a1acc6ed06b1171e2d785c6823f00c408f45e38b62178a0f8c03303e107b601981ec83df00cc0f741eb806607aa1f4c03507d10f9601a83e487c700d41f143e7806a0f9a054c02f0151029601780a4814f00bc053413d808204f209dc041027504fe020813e8273010409c41238062048a05fc03f017d030e01f80c2818300fc06040c5807e0312109c0430425085602182148423010c1084125806204921f5c03507d507ce01981f2842f010c10b412180620482205c04508151036022840c881301142044411808a1042207c045081d17962d885e48f47225c3d1480f912e203a427c897109d1e1e45187868e8f228c3a3474591461d12425c8a310b11f1645187c48e5721c439547fb90e21fea3cdc8710f351e3e438878e8e9f21c43a7475790e21d5a40fc871103d201e43888068e5322243944805911221923fcc8890ff11e6644487988edb22243b6476191121d823f6c88910091f363f687cc8f871fb43e147a98fda1ea23c1c7ed0f051e1642587849053212c4144815909620523c0c84b0f01214643d886e908f21ec43c43c9911a0f220e9c88d03a51ef644687bc904b22344124845911a21423f0c7e1108d1ffe3f087fe90871f8443448358fc220d2410c7e11041202e3f0880a8da7211436947f7908a219a3dbc8450f6d1e76422879c8f2321143c8472791221c9a3f9c8910fed1c9644787248fe3223c4214795911e1e52369c88b0da51aae44386aa8fdf2214355478790fe1aaa1e4c7f107911e163f983c88e8f1fbc1e441d38f0e074a3a2c78503a5017e3a3805e8e7f1d1402f473d8e7e017a397c73d00bd005639780148e571cac00a472d8e5a0052394c72900291c9e3938014a56f0f8432b86c108f2026415481e30b990d56376835486bb1bb41ae43578dda0d5a1adc6ed06b51bf637386fc8aeb1bac2ba45c98b5e17222e5c5af0b9517362d785cca2d3197c8b443d1809a0f42924c049249117ae11e85eaa56b08ec10d40b181d602c28f8c5b723e146de02691b6a35f1bcc8d751a78476469a8c9c039232546a612091a8a32b00e48ca52b38112460a10fc04b043d088e0258222884b01342124429809a10a2211c04d084510860268420884f0134213471b8de21c6a38ec6f10e391c5e37887168e3f1bc438f422180960882101c03b04050dce37983728e1b1bbc38640b7806e02da059c037016507862de81e087af16ec1eb4131807204c2096c039025904ae01c812a819f011c06740d1808e03422fbc5b90bed05260248148829701240a5414d80920532065c0470195033602380cc816b00dc05a40b9806e02e2097c039025d051e0248146826700e409945d78b6e175a2ecc5b70bb117d62dc85f48be716e42f945f18b7217c2100c03b0401082601d8208840b00ec10242078076081a1fdc03d07f50fe601e83f887ff00f41ff43fd807a0ff2200c03d08010dae379836a86db1bcc1b6436f8de60dba1b8c6f306e1451e37391468bb716dc2ed470f8dde1c3a385c6ef0e151c2637787088123011c04852a38dce4a8a943c03b250d0876025821ca34700f48d147258e4a0052958d2b105aa0b6454852b197460b3457e52af884a16ec1e986b8a55b1ae408792a6a557190413382650d724aa6282850700594a9e320863f012e479a952d04320ce0cc47dd409181ce12d404843d189660f44211409181220332951c6eb0dda3272950c65903d209da94ad295253f01342a8529d8b7a190410282a49b4f16bc2d88da6a53715b437052999eaa0acc82f45d5a2a2175294bc5650dc14a562a8854d07a6108a949c4ff0a5d4a4623580c9012d4a3e0b681ca82df1b7436f816f06a14a3628e86b8a517118c26352898ad21542943c065003e)) (q (ReplayFast.packedGroup 6 0x456c1908167025952762e9852ea937213c43a549988a213aaa4bc529065152563d4887ca9270aac15381f504c600b2a48c5fb0b8d523e32786fca91b163c9f153618cca4d829b9c6f326e536c635e86f890c336c46cc47cd90c21f3419e52e58c1e4b942fb548b89c613b407384ca8283009c010814127b552268d8946ea77f0c0c0f551a5884a10848d293bea90f0584a42c14b0213042408386b8a907021c07080caa9031024a3fc80b0eb551f607181af038151ee292946ea8f3142ca3bc0f7024551d6316863b0931127e2fb8614892f127c3198496a8e7124c2408648a8e30bec1328370a8df0594096546d8cca175a3cfc5e10426103c405879ea3330ff41fc8663233151ae01780dd0e5d12162e7848507f551a631a86470935519e0138023032151960b580e32415518e22884eca8c31d2c3f980a907d609a42df8208a8bf079c1f3545d90161dca264c50b078e0f8a261c4c30991516e340871ea8971cfc3db82dca46f0e6c1c68393182118160218033039e48dc10987950f121cbc30281eca84b50943c4543b81e613b2a05c0ed09d54ea603993a8a44304e400882109fd7020ca0593e094531c6c7f5922122f6516c07780e3261a01c42138a2909a603a438b8637242e0b54a1d944a94533d7484f911505aa12c45a885910a8228a40da8fdca8b74a3c91786e0a8b30924172545783621c6aa2ac1b7098d4a2e342928aa8a301c40e5544f8c5a18ec24d544ba14650de2d5909ea44345ec07884eb00ea072a90bd2170b0a16345a9521796e2161c5a84feba2f61c6c7f5922101e206d42758443242d3faea1b82d905aa0b2438b863d0c5a1c6c8bd930d289e5144a2581c5036a3f747f5858722e62c7c83190dd066242f4a29c16b10c951465408587150d513ea1b82d905aa0b2438b863d0c5a1c6c8bd930d09a62a04a258feb871207144b583ad036206d4597917316322d4c0bc8fb326963fac198944da2ca1f8c1de544b854a03a40e2928f039606d42a8854d00ea0f4c2115237806618042fd9236a88701dc03784eaa86f1c6c8bd9443286a50dc8519449889e476a3f5c7eb10f9510ea21944781de0b94a22c0730395510e986917b0e2e18dc38d909f09a616ac851943b288303a4947543b82da42943788efd287607140d88ff303263dfca1fc525287b46c4096543b82da276c0e5896b00de08844cd820f20954fae32793eaa87310cc3a054378aaa488407881b509d6110c2a8543581e613ac03b82e4a867457442494318c9e4da2a17c8470fd11236334870e88f711ec2468648a85b08c4019804102a62252a15c15901ee14fc09e54298a321ae2a13c4b9019d50963ca8212a8471d843aa54218ba60ff2a0fc10b0d71507607b8120a83707641025419862e04aaa0bc5270259505608f800b0149504e2a3814aa823198c2eb540f81fe04b2273c0e709cd503607c81930241502ea0080a8a8132e4c2cf8b7ea80f022405954058662073c10a540380fa030405394018e961d4a9ffc11f278204ea9fec06d09c94fee1e58552a7f301f406153f7810e03840664713a262459438953f58fca1f8c3eb91310e254fce35086a727e347549f7d14506a9458e95493db0a9605148b153ed848608129f5d1e10df14fa68fc93bea7cf091410153e585d60d04183520b807a482a9f1c58916e11e8e3d183baa7c3020c060508b887610d484546098e7e1fdc30453df89f213c469c53dd8d9e18629edd2a90a994bfe35f92fea3d31b1c8fb91e911094f6635b854ca7af0964161514f8882453a9eac1cf03d54f4e1478202a7a31bcc17a83710c821ae29e7c16902654f36130836ea39f473c37e53cb85fa0dc29e4d1cf0df54f1e07480b8a78b057c0a653c3823e4f063af876aa77f1a0c32453bd8112062a9ddc7bd06114ee61bb82f50e1618d41b847a38f461f929dbc6c506820bac9dac11d06114e761ca939ca7670bac9ae53b1899e33729d7c23311294eb635e92c6a6ef195c9bb53ab85da0d5a9d4c06d05c94e9e22d8478a74b0474289539b912a4e6a9d1c67d171d4e8641b877aa73f49342bd539d826e1b4419d539b9062157a9ccd2ab06d54e5e33483790e154e5610582c4a47f48fc05453938cb61bf29c8c39924050cee1a082eb06754e3e0ff8324a71b31e42678c6aa71719a4385538983c60f642ed5387833a07129c2c683083e17c29c1c11d14394e060f486c30b914dfe35e86faa6fb187437c537b83d20c1a9bcc6550cba2bc29bbc3e10b994dd60ff8326979b2f342678bd2a6e70bd495591aea6e30d9435c536f8552123c2ed536da5560dc2989c4630d064c4a9b5c66322b14da635f86f8a69f0bc49a753678cba09da6b6c6cf0da235b29b2c15d028d4d8e17a8370a6c307fc2eb535f841e0afa9aec5b10d9e220a9adc2f506d945be33f916ea6b3099c1b753578bf217ca9aac6bf0df54d4e3c38892a6a31d043aa534f85d62efa9a6c647054d4d2e1788356a693058c0a6534781d212629a2c23f04414d0e037807303854d06316871ca67f01c41fd43d58e2a0f548ce533d89fe14b299dc06d09d94ce617a8322a66f0d840c6533585361922999c15f028d4cc60ff86650bb54cbe33183fca65b186c37c532b85da0d6a994c25706b14c9e278850ca64b09841b5532385ea1ae2915d22b09b54c8635d86f8a63f09848d7531d84ca) (q (ReplayFast.packedGroup 6 0x1b5c83d561b8bda087ab0cd5fd0a7a3eeab0bc21b2085517e02e805928f2142ca2f5615832657c2b09d06f2c2311341fe560f888e1092b06c20125820812b05c1931dea58260749607891e02cab01d6031de9581600e8019089248e2b01c46f2c0303a405955ff81d245daafece5d1cbe0422afdc0cd1e7957e60598ef4abef142428583f920dd57d61e5844107f1139624384e4abe7037423980a6abe301fc05355ef885e1022af6c24d00f157ae0b695e981c60722acec7d30ee156460a8959d2b21579e31984caabcb035423984ad2805578e03e80d50181578621c873cabbf04140a555dd810e038405955db8a821022aecc247231d1c76342871c911b022444655d781fe51eaa1cc0452871575600c801d00f1006e0ec82fe802f005c00d8078aba70c3c35c54158e965052ae8c06d00de0c341a855cf879a0feaae6c88110b6179aae5c045078e4b82ae4c6830be5464e18d91928117022c0468648ab8f174c1fd5421889a5082ae2c2bb017d541611d9504ab8712a406055c1833e0acc05f40b580de01dc05a802507f156fe0cf93e0ab1f00c4ac755bd8062056421d958eab7706cca41541781fe505aadcc07d08e602a2adbc0e122ed56d601b80e900f148fe21a80d908e601f491f84da896b12d425d8648ab6710b41e3840907c61fcc40155b18d0a1c7aad7c38d111156b61c882570e2556ae36583970682489c8ea55a986f6123225fc3cf07fd12f625e84bf0c91132621580710fea132423780b2ab4f14fc09d55a581f20c0c08f427f84e202a213ac2750c3a09fa9d7c03302aa010421f93aea2cf01c48b355a38046032aad0c24d048a175aacfc4ff0aca14baaced3c10241566e01a84371129566604180beab1b0a8c15480eb0165213e2e4884f10b5561604791e6aaef0184172553f8cd254fc32086b524e655dcac28322a4e71904ac69272ab2f092c172559581a60b92ac9c1512b2303dc09c5579aaf23acc21a8ec6ab1f22543b18120ab1b00ec01b82a8ab1701fc05253ed8b6e16f49f6558980ea51428e2d1c507f5561e0ae80fd02595616abf816523660a9aac1c0ef2b0305940e5557f82ca55f607481caaaf700d40198e38aaf310f421c8eaca82b1d7ca0a557782d6072c07780e9054d55d6294848f07fd55ce04380ceaa871a2caa155718ede04eaab7ccc507c23402ab6cec52ad71a2c735556982be559e0da81c0aacb0594099556386ae06543c087dcaac304ec92b855aaabf03fc098555d81aa2252a88c15d2a2154d62db85bd2a69556e8b287b8aab3008405955578972108aaaac7fb0edd554e359854caaa3031c263554f86b655363148574aa9716dc2de824704094afe32b83e1257d468e2db85bb07fa48ec8d155498b6e16ec29183fc912301a444855478bc21a2c50a55458fee1cfaaa1c2b328955506241844907f554fe93a866906f649caa9ec167026554ee224953981da121c2764d4d8b6e16e46a38d510bf63532a95c8a50fae0d5a939d273112254aca9bc1cb2a461b8aa94c3912a5154ae448928ea4e754ac0b59272aa6b09141025533891603b427655318d86171418345a58e22343c2d2552f8b6e16e4969552d8b6e16e430a552b912248baa94c3971811549e0ba8c96aa4b09341a855238b6e16e4a90c07500e61852448c06f01de03a4448551f80de072aa8ec525279d546e0bc93aaaa33114407984eaaa2f0e2c9379515a4ce0efa647c59b0b12323a797cc8d0b1e325a6fcc0411bf23cba3a1c7430ab546462af8807106137e66fc8df7008a010c7ac8f3b232217b436e86df0a8e521aa89c1dd05fd4b063329158a323010c79d80451eb237e46fb92c1043e009c0ee950b2322052aa09c16328254b060228f5900ee01cc9608f5f0a8e1094014814aa583010c79d823f04824b02a88c0fd0255543ea858311252d54361e583fcaa17152435c519180ea01cc8c85509847e087aa83c0fd02ba052aa82c1d50401540e0759176aa030aec82154ff847a092c2fa54fd85f609941b554fb82ca04aaa7cc5f725d217c27f1c5db048e45625a0c4d709a62d027b6cfe31de2064c7b654f78cd60aa2a7ac169232953ce07580f309314d1e0789346a9e303a424d54ef81c64b6aa76c049008e06faa75c0ef251d53a61f094bca9cf1b2c8ea54e5848a0822a71c52f091e14b2a70c7570ef1537e1bb870aa94713fc35c44078b62101a499c9711266528c4bd868512d6161c4b94933a94625ec17189330b1625caa6ec1c529b71a1417154d9a58e477c8f554d7875a0712302c2330c09535620184cd0981534e44d88470d19534620f854aa947528c4b954cf8aee1c3a8cdc5b92335533690c88ad23a9532e1cb91d4a99317ec33791eaa98f0be48d88326a98b47543118354a9870b6413b51eb8ca647aaa60c86b0f414c3e98783f90796152aa5fd261107952f62e384752977205442a5151880211348a854b9848e0822a59d4b312e552de22683faa96b182c37154b3a94625eca5989790d7a25b44b885870b1616144b5893312de1a142b284ff0a9a06d438f54b3a94625ec39094b1945225daa57c33f0aaa1b82a56d26707754e2640987a708ea4e2413b54ab85b20eeaa54c6710ca2135c34654a784ae0d52a52c39712cd528e2c48970a6371adca38931b06e1452e335914aa9430c7c2995153873a454c8ea549f85ea) (ReplayFast.packedGroup 6 0x50b20c2cef50eca422c7bb80f5003a0064090818501a6015c06e80d520e63cf422891a500f241d40af827304de41c2139cfbb0ece20d4866426f803a006401484b9028210820c2cef50eca422c07a8f7702421d8c3a7875d0eea1da4aaa85d1204a00c41068021003a006401380291cb6397472f958f085658b423794272b7a10dc218906f20e20fe41fd91ff0b9e042435c8fbb02163fb4b0d807f208602940e7827304de1cac22c8475271220443ed83c909f613f409d813d24260612a13cf7721163bd43b2962d08de555407a820d2b1e10ac0149075284e41bc1fc852320ed509e2158435284d58b607a81210ec61d3c72e8e5f014e01fca0f4765aaaa422c2e890251eee00c410680f5003a00a4284876520ea0564285906f20ee11341fc846f090641cc06e843b112a1cf43b1874b023e029c181807d20ce519479e4765a11617448128f771cba397c3b2942d82123eea3b2c453041a03d4013813502a21b6c8338303023e1d8c3b287d3069658b4952961b285a4694838842f20e558ce24183f8a1173ddc72e8e5f211658cc77a8193283d58ce010801d01d202ccb1590750a1641bc2479076ac57114cb0f55fb8a1657dc247906ea1173ddcafd85d1204a397472f908b283f3fb4086c10d283d0aae24184ec85430a8431a82aaa117584c7dd8151041a008400e81931dea41dcada80e922ee02cc245960b02da05ac134846f20e641bc83a906721160c0ca3c87630f1e1fec0f5801307c5584e00e81051fda064c77a815f2b6957ee038842b088e1144229844d20e241cc83a906f02b257ecb158fbaabf7114c83a8159089a41bc2239071078e1144839842b00e203d4010853f2c2620043b495ef2b4e128425495faac5700c41068021020a3fb40c98ef52b7602cc79e846f01b2572aaaac027008a010c838961b208517462e8949dabfa3eeaa15ce5d1cbe1ae22e8ce5d1cbe50ac83884472aaa41bc2e88437086a41d4a13d073234b05b407895d48ba3397c72e942b20e2555483784471eee05440208031041a007401385d1234a01b406987410e9a1b6cada80f101c63bd48398f3d2b7209a4a4e8200a34b00640b6918e8ba3397c72e942b20e2555483784471eee009c83a962b0b7e58cc10096350ba216fc285844702a20104018820d004200a472e8e5f2c6e0fac3f9882d0e7a509c14480b3234a14d42af54279dea037406a9073284e3cf2b1bc02108de02cc77a847328c641cab1ac50b02a20104018820d003a034c02f87ff07d601b4ada80f11dea11cc83956339eee397c72e942b20e255548378151008200c4106801906020be4a3c83230ec62254069816b231d58ae72f8e5d285641c4aaa906f1eee05440208031041a009c102830105f251e43b1889506460064069918f004e0d3c10255558042007400c8027005250842e991ff040a0be435c542b9eee05440208031041a03d4010801d0032009c0149555285641d405e906f089a50842e995c70a1247fc1028301024614b4a71876309063bd444a962781ba41ca05ec53f02a20104018820d01ea008401383c70a165894a3c8301040a16fc1f387f50fe620043b480bd0e79589629f8041041a03d4010875d0ec620043b48895017b1024ad380d3094202f4afdc19d2bf550aeaaa942b004e589409a80270c16087c36d92a4aaab10c421690752c4e41baa15cf7702a20104018820d285641d4229962720de0f1cb15962d00be1ffcaaa85bf07ce1424b18c16d0add55560139555040958b600e80192c5958be2459076ac5b034c0b68078ac57114c020820d01ea007400c8535027a1dbc44a80d30ad201e2aaac2f91eee50acaaa9074ac5351742065627804e174cb12c20505f2555636d8322a857054407a8027005250ac3b5875f2aaa41bca1085d30a120814b11c30102455556a15876b0ebe0544aaa94790b7e0c04102561382a20104106802108a21134839906f28d6132477a420d9cba397c8d8820d20ce08ac8218225004e584c10f5621a2aa04e2aaac50b078e50acaaa83e6ac2708348338231204a08e483c8027044a584c3058204ac3f05b4ada5613841a527617c8322841b584c00e8019004e008410691ff044a397472f91b11eee587c838961b2086089c81295d30db65274102561f803a00640138021041a47fcafe8fbb02221b6c83a853f0a5e1b6c83a8111003a00640138021041a47fc284805d00b203d472e8e5f0abe14b435c882d02161d7c7f6960b0241433629f855e841b57f47dd8029219a41c4106830105f2584cb108f77064e5084837961f0db641d2b10c20d05f2397472f81030d71587e29f805d00b251e428587672c3320d42af5613804e5862a2fc1af290508368668225004e083483c8233045a40948218205260e087a106d0cd20e257f47dd805d044a009c0148e5d1cbe1b6c83a853f28be16fc983821f2086089c812942120de0f1c8d88f770a160f9c3fa88010ed21034106942aa8bf57f47dd8225004e00a472e8e5f040a40941139043043e17748d88f772c260f1c02e853f081a200c3af87f328bd58661129618a19b089401390cd2c3341e41169616a19b57f47dd805d00b2089400c80270052397472f84470db6586c8d8907520863ddc1139025284241bc285961f219a0c04a3c8767106a58642af561fabfa008400e8019004e00a49ed8424ac3b)))) (q (q (ReplayFast.packedGroup 6 0xe2c618564786f61c2ab22d1711861590e1cb8c30ac830e440bc94cd06b158fe3658c30ac7b1f7c1ad563b8c2e18749f8563998b632dc1cf8ba2a44b0924912563791021f1c19c541182ce50f22aec3f928220ff22acc55900b61572b1ac0ed017158be29c84a7081158b6013814aac4f01040aa8740ac4b45641015621845a1714b0ec1cf03d9585e03b807105c9584e2f68422ac1712b40d480c4ac0b18cc26356038abe495c09d55fd8ba60812afdc5ab095a1362afcc2392bef056c3a055f1a2761362092c303024957be03684eaa80f03b42459406abb70224a03917723b20642ae5c62d0c7a0a8aae1c0f1251d024e04a80930c9156f624185232be9567607884ec88db0254236559b8bd212dc21145d181da1742ac8c2f700594ad60ea92b4ab1f196c22d8474a473057c91c53238de64c8aaaac2f705f247e2aa2c45708e9547e8ef8692a93b0b543475353a6d20bac9a9549182ca0702a35d5bf01f65882a16c675058550ae2d8866f10d5509e330870ea83f46bca0ec6350e1d4e2645287d72695397e72f8494a65f07dc0f05213a65e126a8d2d1e707961ae417d802ca29316ec2db83fca19b1934a48508b81d202248bb5079815a41c6131809689d309642744e5f8cd645dc24b498583d24092438c0f72b21204621a83c7094e576a3fdc15128391d961fc95f5079a13022b1c34b2b3a04e227ed5450c0d132621095c90849083603e820c87d7198c8a44001800209ce039951e841b035405341858512192205ec3c72bdd007601a84351129006622280788007020cae140018002040c080942a8003083407a8021003a00647bb8031030a41e4139800120ea10fc05e81051fda13240af800320e603c4b02807920de110c2859071008a572cac7846f032657e2001c0bd02be000483a8f770006142c83783eb008a00fc8388f3d0882038caea43eb80423ddc05e81051fda000483a80030a1641bc83b960b0992061483c843f04e600c410680290e7a1d2c1f5807101d257dc77a846f2be10fae7bb80f5004202f40828fed000241d4001850b20de41dcb058273030a41e421f820d099200c444a8763023e0c0439e874b004e581c77a807f014a09a41009025060621c483340098346570a001c4c9017a04147f6818520f2000483a843f04e63ddc018820d01ea008401380032c26064c0388ef520ee5804add960708de3cf4837803f112a1cf43b187f307d6048a001c0bd02be13240c29079000241d421f82731eee083407a8021003a0064ac78121008a00fc00180090ec641c479e874f0ff6038c03c844120de57ccb0183e2899302f400090751eee1324285906f20ee034c010815f2c0a581c2b144c981a602f400e8019102202f44c284fd20e202f40828fed030a41e40009075087e09cc7bb8021004e112483783c71cbe3bd4264880121161d94206508b800241d427e853920e1397e06980d5281a3cf43ae81b3019a200425085390811261683980dd01b23bd4add8f3c89fb000483a8f77005213f4284850b20de41dc22095f52bf6120c2b1d6271de913f605e81051fda09cc7bb80f50ac60484a0696131dea56ec22184fc8ac7034c05e801d0032158c83784411023057c03c45638ece20d405e80d3000241d4139815f2baa110c83985ab0ac50aae44a88310ac109be405805e817b3eec020818520f2000483a843f04e63ddc018820d004e09bc838853f017a41bc15580d301c603c43978f3d20e62004254840f0ecb1784b0b40bd800241d40c29079087e09cc7bb8031078e02f4b12902528f20c041819067079305ac1a842ab879241cc22482ab20ed174624380b28793061483c800120ea09cc7bb80210ba20f2477a960720ed0f260c29079000241d4020843f04e6083407a802728d61da409e821b07911746020843f041a008483b96071dea1d94a35426f9f76061483c800120ea10fc1398f77041a09bc221844120e641bc285853d0ba10fae1f583010b7e171410290248ba3010401885ab0ab61d0c41580dd01b21da42e847658ed2221c0ce81c284df0004010801d0032009c9ed8fbb0eca4e1c137476580521084020818520f2000483a843f04e63ddc018820d00421dbc3b98895106a034c29e876520e612e479e80d51dea58bc0594765887e16ac2b044fda0e6036479e426f9f76000483a827301ea14f409d400189fa41c4afe8fbb0082061483c826f20e610f40b682731eee00c41068541094e0004225906f078e1024400880b0e5e51ac3b980d90ba33bd44438f3d033a520a000c4a70a820104106801d003256d403c8ef501a6038ca3580011e7a1d440d495c289fb57f47dd8041030a41e41379073087a05b41398f77041a03d400e80191cba397c22295b500f23bd406980e328d63cf43a887690eea13f4a0f45cf895a030227ec07d0326067cadf813b0b32060a139cf7702a25272137c44f234906167bb801d030a09bc0ac82728793057c0b592a484df06147bb802904de14241e490750a1641bc83b844d091e0fe21e4c01d2c5509be0c2801d04de09ceb15907484df09cc83781852aaa422c7bb820d01ea09bcade953b20e509be2e8908b0aaa09bc0c242739eee174484580f5024215543b181852aaa0834acd826fac3a034c7bb90250042007400c802720ce0ca41818985016647fca7141859eee397472f818502a2) (ReplayFast.packedGroup 6 0x466c50c573d86820eeab9dc67f10a146e68dc834aae731b4430c573782f25b7ab9ad165106e13cc0bc9700a26f459441b9136ae67012c02685f6ae63191c152479b84221e6c3b7572f85aa0efa9a7d34f26b95cb61c98c42953b2c3c1668a9cae572b8c1668b84ae53116c23b5727841e21bab92c17503295c8e16a96cca9574b1c42494aaa7874f0c09c5721806200d428953958d02516c2f9838927291fc62d487f110315c7e5978b31270a2ce28e6c5b123995c762689544a5774aec2e6549b8d821944a4d917cae370f8436085af08b61944930881310a245f43448474ae3305e4b8bc38d04b20d62b8ad40304f55c4e1c5934aae231cac3b754bba9764e9ab87c3e121191fbe28688290fdd5c362d8867910a15c2e3ef8358ae1319e44355707906e5af2b82c02b07de5a22b81c8390fae5c062ba862906b15bfe314835aadfb02240c856fb87fa125ab7cc1792d79553e41b91652a9d5bde0d881c0adeb04340c856f38f4e09ea9d0d6bd27420662b1ed63d2d795bc67fb955f1f055bbe0bc8a64addb0e3483656eb8cea46f4423886f26ae47aa8e6c6cd1105179615f91cd0bc95ba609a8552adcf46f442382bf0d1e4d5e1059356a95b096416a94ad06a95b962fc9360acdb0bdcb3656e38d0217cab70c44b07f15b7e279845d0ae959b612f966cadbb18cc32382a8adab0b64a8b56af8b6e199499896af2da95b6e16c83bea89b51349a556d9898e115442856d38bb65b4c2eb56d7879e5b4ab6ad33126c25b4e22683f8ada319443268cf2ad9f118c24d56cd87320efab65c0a30cbe09eab64c393077d115e22b84789fdf3de47f781931ded5b1e62d82d516515b160b3940ead87098417a837506e14c7e1ba931ea41319cc90456c19efa3fc40c98efa88ff11fc2488648ad7f16c4367820f2c6d52fe36083e1297e5af627996b8ad774ea490e52b7a4c2204c95b56b988b615d2059c08b01655ade9f289acad6b563404482a8a937526c34754bfa97e1732b59c33f0dc55ac62848580ad5f0f3432456ad81d602e20c5c18b06e15aae1e683fead53112c1fe541da83a0dc2b53c6750d1d5a9630585f2ad470f341fc56a18c164c1cb4cc5d70bb211041e5866307f11eee1de87bb0fc95a3eb4c968f15fd13f621e84fcad3f3e0c7fb81931e0104be0b4812ead3b013420e802ca99319342fd94c929364e02425c84b10e55a6e12582e6ad330b641668ba4ad2f0254044849aad2b13cc2ba569381e60b9a9c1d38317fd5a461c98c3ead1f0b54549568d8ca609eab45c6eb09e622028a6c66322b2175c0fc914cad13176c7f18200ad0f42847be850b21195a16a868498ad070e5ca73418b831659eab40c089016d59fe8f5967d90d621cab3dc2f52cf603fc8ad93e7064559ee17a949f040601cc122812d064559e612c82f1041e1f2e19c82bf237a1f2a98bc25f262d0e8661b83a114b159deb3b8391071630dab3bcc8b072e3012b3ac67b05aa4a02b39c0c70985052607e8148ace31b2c898916523aa188c8b8566f8caa1aec2e4546b8cea51aab36c1f503c159ae0c59470a503083c94095f8acd3321c4f481791a69599e33882d92b55599616682532541598e12c927f242245c2b30c6f9112645941c886cb22e2188c981565f888e1082907c2d5241d597633d85fb28d5062e0118027031553061678253298209eab2dc02304be5632b2cc0a31de1213e32685fb109e57e2afdc7a9113d4c0e98191d4abf317ec45054a785da529a939c62f24e557362d895cca7d316e49f4536d8de64db29ccc6f327311a8e32786a2a6df198c9b7456382a6158aabbc0652aed1e7e219879ea5571bcc95552af809a4abaa66c6cb2999570621d95faa93b10fcafc53278d7a4c9aa35c64f29394fce0cf946a801303640044f2f81065702647cc8f1e5d3fae06a8fea828301ac0a0536581fa4d9230fc61f27e5223e33a888eac9f0bc4b2756578d0253e2a73c67129cd58be218962e824b055c0925239809248e2ad2c1572b49000e06c800284ff036c13f55a782aa569aadcc0d92b71500e06a9402a8cb0934a32547982aa51e29dfc231277d1d1e2d9874683a716d40e947458b6a1d123c2c5b30f09584e2239612abfb091cafe448588a21212acdc4472b35507e1bb941ea0f3119c83c541782d2505aae3c44d2b8d586e120961aa7ab089c9ea48918c5e2242203c679080d4fe606a93f8a7a7090c9e953798c9e4de2443c151110d22163638884acab08f410f48698dda21a2433c03910cd2166124885892d324cc4b455b7810e56dab29c165281d37e601f8df8aa1b1104a86557381c255caaa4c44b2a91533e33394cea5f3110497c43d188860f428dbc441236d469e01d91a6a99b0e8ca6691c6ac9f095c1d18354ac870b54b26563f85aa49e4a18559185f25642351d30329cd192e69f86530c9e2b446a086a319024e5c390864a999707fc998848f29ed192e6a196430c2e58fc8ea88a9237a34fc3298ad10d463204130864f1a82590c3288ccb1a5e1bbc30b864b0c3a167c67f919b2c9d592616a95aaac7f58fc6a146a39a5e279430d86170c3a05e4b248d43072259041ac86a32ca31f7441f8574ac9334fc3278d4113ca34bc0bc861d2c920d643ed91bd0e4234fc30b861d261a593e69e8b6505aa0afc1078c30ac9b0e34a5695aeac97486444f86faac93)) (q (ReplayFast.packedGroup 6 0x45ae37482f122d6471a8a9d15325716136178935cb0970b541c6920124fd61262699766b08f106ca7c42918d960a42c22c64f1b614706b5e91c125c5610e20c8552b08344b490e5515a6520b34a8a55ed8d0a1302a65c4c12413111421251df85aa482255acab503890b9e07782e6a2a7477cbb34cb58ce20b648a94ca388a257b264cc72122f52ad664c8ca3156932ce2be8494994716246514ab5956a32d2658c16d00f2111422784c299570b54129968c990b1b2ca654c778e621bf255acab52b6231dc6518587193131a6a278bbd8a4651d259cc4ff0aca153255acca3167232c45148715177a31a4c208cb30c9e3264c218ab51136211cbb384cd09a6515463b4ab58c9e36c493f8ab5190a0fdc655584388c6161c63b5841996260fe3908a28977b32c45148b3905aa60fc32884d70d2621d440787311962135c3288c9908b611d41ec8ab50e4232ca55ac87924fe50c455a8cab26622ef2c1fccb10cea2ce2910c76d0f324882c1ec07d017d60ee0848146b073428c7bf850b212160de1bc848cb06b05948ca5833af0a49fabe2d17d07c252ea3e0d7c50f8144e689c88a0ad0302dcb40826706e160c6036812ab05f16ac855582d8e561de40c05709ae12224ac15d66f24b649faa50c3eb07ee5282c14c5f923a1609e42387dab04b116c4285823a3a254142f9537d8fae1cc49be9170a84b089ca1257098dd65c22ba5c4392e955c163319704ab830364ae0560b81b2582a004c08300113cbe06b8f2e8283018c0a053778d824ddabdac6c72f6945f6360917cada3193cb685465808e51929c0d18f00f2011c26143d58de60f52399c6c70e654d4e35f9352a34b01348d252718cb24e040f49270a4830bc492091408c5709643159140b0430964436581f848e0ca2a7bc25f29ed60761d7871aad334ad4b4c581b83b6088a978d2f108f1606639d8354b02f48448a058158cde1a3296ec3d90bf24b729ffc0f727fd604e12c8354a41319449045811b0222b8a97ad2f50df56046b238becb01f34d42c48d3eb01b367c2c48d8cb017496c37c580984be086ac03c3cb07f560162698692b007135c3288692aac30554ab058018086010419e57f38a5614b41f997f2afff0754afe57fd8c761272bfdc6ed0cfa096442857f983ea596aa4bc1ff292e4cc2bfbc4d708e9330626984d719812f0e26b8bc2afeb4e146d757f3825201e2bf8c3d90a61591e3349646afdf06b42a85425839e50940f757ed82f24d2abf5c1792d71598620f855285230bc41d1966085030a041488648afd307e42ed47ef8b5e0f843f744e98cfa13a2179c5b505e61e1ab65c253059e5b2a0c5c57b03155f9e12c80a3059e0d5439d968c84f3094c1678278afcb07fc998848f05415f8e0bc8b7eafc305e453057df85ea4db2beec6ff06a95f6e2d88d9caf970bc4be557d9ad3a17dabeac62d2fa95f5e32786f8afab513c24e844909d55f4e17a832701fe527abe8c20f14d15f3e20c83d6a7774eec44c5305a2b257d4982554d84ae5332920c20f0fb21f2419c4309823a1e1c184486990d2490445046a38ce21a8a1aec1792a9a0d72be6c2f118815f2e12b93ad2f9348441aa43098f720c22b72d6e511415f1e1208220af8b20a428857c386ee4dcabe0c0930321580632682cf270249b4950555b81125802a95c2ed04ae07a41ad955b06154fc61d3867d04b24fc21d4c173075254ac8ea57bf859e1a3abdec5a314d55cee22e973aaf7718f415357b99132209428857b787de0f5abdac6770bcd29762cd8a5ca65b20e4398932d2d29497692e86faaf6319344284bcbaf622f2abd9c70521555ec65f984d117a15ebe18986b8af5b1124260535f84a60b349af57aba2621e82bd4c03b00720c9a0aed165294d05260ae8148af4f107c34194f8af4b0e6cbcb486d8b6219ec107886c8b4f169c6aa57a38af61c3abd0d77715d60b345c7579f9f5a44a4285910caf3b03a4917579b841e179abccd6df1841187e374861eacc358ecb3048818dda1f5c44057978cfa4752bcac0d727e55e4e93f8a048f473dfc7bb87051ef91aaeb3282cd0f45187e30f86ab1106486445394c48c3f189c30f42c781760b1ab25d64b11114f2633e839b27924752bc8d0e121a6142c7c9578f80fa0354054578d888e1542bc5c38d17250b7e11e82deae1316c422e9708af131ce4b665787971e09648b88c4aaf0b21241de57839ea206a47e85759aeb20dcabc0c2592c9645c2440c6a711015dfe5f5859917a15df627891beaef7118c24c577982f65af2bbbc2d905aa2a229e1c0f702a24f0ab7ac0932de91f163e287e2aeeb5a74a7c418b86ee509cad48377283e0bd438783ad0c6a062ab6ed6dd09395dce0b681c8aee3134c83e576f8d0217c2b53c2d52d4d5db62258400aed7133426157698cc2176abb3c2d50cea1a4abb2c39507795d8e030802caec3075415256f38cba4b1c16682532de6226abafc5b10cf2117442843b987260ee2baec04d2552542c08751bf8dce0e2c17891beaeb74594353573985e21af4b9c575984c20e1ababc1790ae95d5635e86e709e24732353c6270d4e0d52b9cc4f12e715d4e0bd817314055ace2fc96b2aea30dcc1b782f5070d5d3e1c98968ae9b198c24c574b8b8a0f92ba4cc4707262e22ba3c43d0e815d161da931eae8717ec36785e2ae832bd42fd8afaae7f) (q (ReplayFast.packedGroup 6 0x88c7258e41076a391c1b085b90b7a088c70f8db71a9a390c2db8341036e378415782b92d1e54fcb618bf718022fc4c66c57323dd62ce70983311c8d62c655a820f167d59e6367867b073e59e25d0c5b70b722e845d285fb17355d0603a807706a154d60c483b49d3f365c2fd8da09a9b3a7c6a686b30b6e16ecc7291a322920fec8e294cf2a6a55060b5835100de48baa9ac31b0db214b274fcd4d1d3e5524760c7231dad3a7ec7387230db939c62db85bb2a8124a64948eda9cab10e421f8eae9c6316e42de95089bff108c7554dadb1ce1b72494ce550bc23b0246ec8ed1252083c46e4d4d8b7a16dc6a68245040654fca9a83190e463a7a6a6ce710e4639c46a68e311b5a62c4a9f974105b262ca6a6ce711b5a62c436c8d4d0e4654fcba082d91bfe62cec598e5c9bff54fc7048dff3167092417358b19ce21c8cc7398a59d361c147694e319c6238f638287229c631acc36c852a9c130c6ca9e4dad9ce2639c2db87232a7e1b64c748dad1aa238f47598ecf3166142c1a6834f1c12629474d4dad8b6e36b4c588e710e461c1473887232a7e2bfc2db8dad245e03bc0748e37319a38c2c74d53f15fe1acc295852f0e0a15dc67d8a1d014655fc6e64e3f9db63ad42e28e3e9ce339c42dc85bd0492087cc7385b71db63ad471f8e550b8a36a4629820f173539c6c7385b71db63ad471f8e710b8a36b416a8b9a9cd3061c0c491e69bff37fc73458b39b5a62cc5ff52d582c2575496a51e3836e45d2517cb2b072a28ba46dc6410d6a16f42dd88db165623741c58b3f23c60dcac73d52f31cb01c491758e3802e45dac66c5c531996386a7183fab1bf373474484731d215d8e2de85bb00d25d8ac6ece591c6609c46e458db90021022c6cc3d90a5d635e15283829c6338c42e28e62b1ab121c1fd58d38b7216ec2a38424b1a3149cc5e58cf82be0702c66c2711b9d49e693c927eb1970324263580bb016171ac64c2ed060d631e17687869bff37fc2858e62aad755ac7694dd99c7e39c41388dd8b18b090410e58c38d661ad435681b503624ab2c60c5b70b725ea603897a8b17f19bca6c58518b7216ecc2857418b6e16e4ba058bd88964522c5dc68b1ce162e62fd949ab16f1c8c36f58b58b6e16f41468243040555b6ab68ed2b16707a457f58b19c76171475858af8c7e1acc2db862f0b761124225849b0a5a0ffac56c6e108a64632ac2c1052b0962ae2298614af5301bc30a5031860640c2b00c44f09d54e0e9c18d50a6e7094cb00523faf524dca914c44f245140fe891912b214a40fc8868f231ec212b43458271247d62a684f903904e23c6abacd75906d958163169604b14f199430585d68ecb11343b253bba7761be2c52c31b06a1579e31695e6b1473d742589114aed75dac34658a180c24a3ac4fc68508c6132ac4ec06100ce13b2c4dcf1b202a064c7d258998e6249fac4bc2d50fd65d9aaecc03b2bb1625622294130a8e00a42105893847e086ac47d88f0b1e62462cd8d7ab11f358c2c48d58b11b094c32e839b0cfa1ba422d88791136224c42891310d425e5a90ac2532429622e32e839b239e5e5ab2dc66503ee596ac44c049009a154abdad1fb18954b1696280c0867b1b1c10791fb075622a4453885f0f920cf4bda57b3af6642ea97dd6a50cca182c97d53578c164d5ac43c1190e8162162569402b1070cc410a4019809a0062c40c20f0cf2216cc3fc7d7228161f623183ed2f9d1fbe36087eea1a343447c7850b21bd5c96ad7873b2cc90b1608e9724857b0b1431182bcac6f0bac36283412c6d1f363e685e6857f19ec15f47d58cfa1f52184c6eb09e61b14184587b8886109233cc6cd0cf149063679240a61713cc98555138b72107c34196610d7217dc0849512858f0b1c265587988d60324265532b82f24caabd8c5af2f6160661c69084acff194cb3f575b8ca66064a6154bb8dda1be444d88932eb652ea8f7c5af0caa47bc93f587791261bf237fc6ff06b561d690c889f0df90d6612c8358a8c703b4a315873ab5e609cb5353ef87221f563ea98730d3e4fbac39d1d50d321f52a62c3a329cd22ae45587dd05e21b2ca6253218df21a7c1ad52698cae4c8215fc39f2282083c93482beb0e34ad410d823f064161be123820284cb0bec1328372a62b4c548a3486d84a60b34436473587e214c233cc6790e695e26362811d06154f2e098955f27955b1616a9789113d58fe1ca9432a6eb0e4cb1f52c986ea5b0c17a93752592452cb62586d811200b2c35c03b00720c92aa8c4e12aa1345e6878d16b0d30c84a088326b0cf135c3289766a6af1a049ab976ead3341d438290a0a6af5a642f95211a422604a437c6750c9e1be444d91bd059e21bc9ab93eab0cb16142c68c1eb0c716142c68d14adbb19acb6e4849a58e21248af5851888e108a135c5af30a10746117826b03a207aac30c39322bd6166c2c917c81431c94050872eb0bf191c24a42df81ca0b7a068c1af01a161760508196b0b71ce4bb2532787c24b8c97e932698e7164c6395859a4b64b8ac2bc3ab0d45615613e80db04ed614e930917cb0a319648b74cb3883213021d2c46319650d661d28358b09f41dc7a782b320a95ba60518f12a9770964b9d52b9a4fe2264412889b102613cc1f0958f0b561432289c4f307c2144a862d0c52059471e1f094bb26ed0cf619e84032dd1) (ReplayFast.packedGroup 6 0x373c6f68087036a032a707ce4d1bf63a8c018863717363acc5178da902b23abc0da86d90e2e0ed25d3cdfb1d4605847268ba71cc60acc6f681bd028e008407180ca9a9b10ecabc86db1d5d2e9e6fd8ea3174e092472680310c6e1c5c36b8d4d0db20b947598eaf01a605646d44ba7974e0ed26fdce4d1bf60abc1588ded1cc60394a2c4dfb871218dc6fd8e63246a3ab475a8e0f0e3e0a8c70ac397164d383e34586d71d6537ee6fd8eb49c1b36dc39e4dfb8492393402180310dae353475986d9045a3abc0ac95950e7936de1168b9b1d6536ce29a85b90b7614f42a08eaf24123aaa6d4c043045a1cf25cdc6d71d69232e6f6819d119660f4a11811e811f38145cd8e4d0d6a16e419f808f0f9e083c71c83250606263a5d3c1b503663a8c1578dec8423084419f94eb0dc508460779596811f023c0ad94eb1d5d023e04782111b5208ac02185b70b7a2e9c9e993ed1b9e0c0401791b8974f010c71c957b039e4b32108c2110662385c07e8ba69b5308ac2db85b90856353470b8331231a353470b805b00ae10ac7599579086603cc75584eb094212e46f681a9018a48843aa4d4d8b6e16e42158a2f231a3aca517c42b1caa10cc46dd8d31d55084619f87cf04220cac75183311c2e03bcab447cf8d6a62d419193ec842338140ab822b1c72073c18182110f2a1f3c1a5408f8456034c5178e39039e3164731808f0f2a236c1088e170656057cab38ea298b3035c1db8ded05273834751408f8f9e28bc71c80530456023c6f680d51b9e0a4ca818021174e0d2c180830329f638125d3c3310656385c751815f036a051a149c2931d11023e3c48a2f1c72073c06986410d6a011c5d382692a7e4f549df83011c0a3a240b2808f070207040db8372974f011c3e78a2f1c72014c11586410d6a2e9c751832b06963a2418083031c0a023c1b9837c974f06dcc204a2f945e398c06b80db1bda373c74482992b6d28bec5a8e888163021c05848cb8132232c0d88a2e97434abc7554a2f81ea389407c80fb1c0a385c01c8049254d236e11583310421232e6f68ea3055e01f406a819d11b61d543cc80110b7216f41118e4d1196385c07d80f7066a389470282110456089c73e88671c71232e6f68ea3055e03d404c80491196389495380f900723812465c0491d4618dc38f82a3145e0e5c4654a2f9cd20e44493c397162923b615785b90b76108c75584b116320e8c59742af8b7216f415d82ae91b716e42de95c5055f088c72642a3855e0a8c1c982a30712236c51748e98b7231642db8ba718a50abe59588e911da0a8c1c486410d6a48dc1cc83731cd228f2151cd4d05460abc37088ddb1824a3a157cdb3054716e41578c590b6e314c5d085f90546317c32a927f1136211c46e82c9124e317246ecda902220abc4d686410c5e16dc62982a318be2e842fc927f11364984b3781e311ba0a9404c889d0f02066a6d4c2af135a190431785b718a60a8c62f8ba10bf249fc44d92612cde078c46e82a50132227c39c889d0f02353435a912f176a0ef4181819a91bb16dc1578c530546317c5d085f9155a1aec2dc8c59317e3172151cba12a7e36a41578aad05461c1473582cd16550a8e5d082af0b6e314c6a686b50b7a0a8c62f953f155a61bc19088dc854717e42dc8c590b6e314c35d982b03c60a8c1648c5d0cde4faa5d0c5b9055e31642db8c5317422e9e2fd8c5c97430abc5d098a518bd2e8637a8722854716dc6298d4d0c821ad431782a306422ab446ed25117690abe46e82af1a9a16dc2dc98ad0dbd2e6e2dc85bd2ca9237646e8722811f00e42de85bb011e03fc01648e1aea65bbc4a442b984ae5f72157c2af0b6e16f415c88e130de5a3c5d08e6c91c30abc15c88e10b7216f41118d4d0d6a0c945cd968f1cc239046db83b497372a4c6a6957f31b9238654985b7173635342de82071bf62c4a15cc8e1055e23745d385b90b7a088c15c8d4d04d20dd458983411cf6396472183b506c208a471081b51c1e50cc0db8de501ae3cbc92782dc91c30abc46e8ba70b6e2e6c32a86bb167e0bc497b897b02f22e2246ec2b92a7e23841bb83b12d1e23726d9cd4d0dbd238615c88e11b6538360db81c49b6735347408d4d0e0a39fa6d4d8c12d352386157834116250ae674283b11a9a39dc6d486410d6a0dc415c834111c239a40e242b98d6a19041b88e771b5216e4c358321064639a48b982b89b53012402598b2924f19bc34742b9a6ca62ca157c5b90b7a088c15783b11c96083c15c8db32a7e2bec16688dd85c2398215cc5b90b7a088c15783b11c9616dc1078da92cc662c2157cd4d0c821ad42db85b9055e0ae41b88927041e36a450c88dd2a7e0a4cb618db317f61aec32a82eb068238846e48193277537ee1a081e91c65249e2dc85bd0446353472183410d6a190415c83710b6e249c50c8a13132a19ec1ba837712c6287c93298990f59249e2dc85bd04460ae470f86b50c820dc415788dd052637140c995831bf5237617082ae857316e42de82230572392c0d883b485730abc6a685b911ba083c4938e69076a39ec1988e1502be4872157c5b9055e23741078927057239a41da8e6129de0acc6f542b99a9a190435a8373076a0ae472c8db7866206d470642b98b7216dc1078da91a9a0ad415682cd15f654fcb618db317f61b9c1a08e21319a362a157c5b90b7a))))) (q (q (q (ReplayFast.packedGroup 6 0x1a62dc85bb30f500e6245857a800f01a475680051c0a18dc31f86b30b7216ec0b281c50396067403880e3000e37b42638e25095a108c01c8eab0aa6385c2a08d0480d33ab40028e050b5601a475740399d5a001470280390c6e18fc0249585035a37b426384ad14a1001e0028e051d5a00e40b880691d5e01ac003882b0ea21da40798e17009203f405891e7010e01ec6f680d90b9d03ce07d814c8163059401c804901fa4a9c047c1b32bd101ae0028e0502aa056c70b8e7d2a220c6c74440698c7e18bc292947b0afa15ec010953f09324d1c8bb403b8e96562a003cead000a381421d85611b66001c07e8e16800f001470280390c6e18fc2dc85bb0a6a36cc29c8e171d5601240a484293196479a002c03b1cc601a473e806b000a373c074803b1cc601a473e81570b7216f40e2819d036206d40db8e251c2e37b407c8db302761dbc0e5875700e6087c7978e4c800b001c00281931c4a023c055c1b10389023e034803b1cc639f4035c3b71d4500ee03482111cf9001e0348e7d022208d41188e630f9e38e2002c00700d239f40ab80051c2e03dc0358dcf011e047c058803a811f01a473e85b70b7a0c041818e391d120a64103406b800a385c07b8041000e3ab40348e7d02ae04440188dbb0b6e16f406e803b023e0c041818e390f9e46d4aa582071cc63934759957904d254fc198868b01563144a258c5b08e20ad415691ee807703dc0208ead00d239f40ab80310b7216ec3ae87630ed222542159579085e3aac2128535027a0cc4c628e4c800b001c75680691cfa055c0888031009203cc0d587d10ec621640028ded007e1cf43c5803b1c720c0cad2811f1c4a03d400881eb006e373c1388e63011e0d2a01bc5bd0b7600dcc36403b800e3ab442c803101e601a473e8157000a37b401f873d0e9606ac3b18049022216dc2de85bb00761f3c731806b0602047c07a800b01f200b471280891b9e0294134986f234e3acc726868b056625da035c06902221f3c731803f1cfa055c01885b70b7a46d4aa582071c9a3acc1349542800b001c756885903561d8c079804900d239f40ab80310b6e16f40358e63000a38e401d95851c4a03e408f8301236a552c1038e891c9a3acc13482991b52373c3a582ae800b06ac3b1806b1cc6001c756885901e601240348e7d02ae00c418195a5023e389400280112b0a1cf401b878b1b9e09c40f5406b809201a473e815702221f3c71c83032b4a047c71280f500d6561242cc0d301b203746f68dcf0527021c0d980ca8357001c0588031000e3ab407980691cfa055c44a80431c9a01a473e85b7035646d471c8303116506ae08886b50b7245cc19240f3885610ec21788db1d5d001e0348e7d02ae044401886b511d203cc71280f9000e0c04192811f0f9e1d8c73181ab1bda00fc06b889501e2072c0b6815f10b106ae03481110d6a001c19287cf1cc639f41db8292800f01a473e8211119638e40798e2501f201a473e81570356047c3b1874f1cc6001c6e78271055d001e003963509163ac2003ce63119638e40798e2501f201a473e81570356047c3b1878f0ebe23a42dc826903e64f549df8e4d000e263c51798c51d6528be0348e7d02ae00c42fe8c590e79232e0798e2501f201a473e81570356047c3b1874f022216dc2de87cf040e398c13482af1b9e0a6474442af80fe036c05241ab81e638940348e7d11d2055c08880310d661ad435685b70b7216f42dd83031c723a2401d87cf040a552c9438207236a0a6473180771d6609a47268dcf01b6010cac5874d0e8250e45178eab2aae4ab2079c0691cfa16dc2de80f101e60c041818e39288a0812079c06902221ad40d5832501e639f4157808f12f90abe71c8dcf0c8218bc73182a504e225320d5c0f31b9e2e6c0348e7d11d2055c01885b70b7216f40d5954b040e46d475982691c9a5054021873d131e17f44c641ab81e6373c5cd80691cfa055c0d58ded174206c475182af11952e860d58ded00d21ad408883231cfa2e9c70b81a927860cb45d04ba781e2633a0d5c0690d6a0444191803b1cfa055c02381af2b0a385c6d993ff03562e8699b8ea2973703546f688ed835e53ba474c5b70b72089411c8eb308a218520dcc657297901a691a806881e7501c758406b80d606e40a34069a45e48c47318e311c9a2e9c751863701e602c43a5863f00e201a403080e901c6373c6f68ba100fa02940c98e25038a06b47348e1717361c7c263833511da23a47594ba782222e9c034806101d2038cc6181c4974f05ac7188e4d2462398c11480b100862e9c01896f7038238940da81b71c2e37b40a893511e5d2e862db85bd04d209c49f38e3881633ab406f80d901ba398c6f68dcf01623a22079ce3101e5216621586b50d5a16e45d08eae81e739340798e1702a236dc02180311a9a21625d0c4312aa62e826a6c0d30e7a03c45d3cd4d1d5921660798e1702a203dc3b5814d033a45d20a6cdb3027503ce3a981611bf63a8c5d38e0f1cc603cc42c8dcf029a37b40de80cb0042051a42cce0f1cc609240b081110d6a16dc2de93d310b246020a6c7531bf63a8c5d38e0f1cc637fc21581611c9a010c01880d5307a06740a685671d5e05647064dff81e609240da92d481e716e42dd807101ca03cc0758ded1d5a373c9fc84a1095237fa707cdfb1d46383c06980db01ae) (ReplayFast.packedGroup 6 0x1acc35a81b3035e043a01bd52f0dc1001e0038005006e56248a44037800a00dc2dc84a1236e0aba092c6b30d6a1ab403080e9255900de002806b1ce203c401b407382a24ffa01bc6b3251e14b2003c037000e00142db85bb00e6112473880f108e20fec23781251ba222e4a014125889216e48db914f229211c40788e7101760fcc42c81ad0aca554a039c0bb000a18dc31f85b9104218fc31b80bb098a16dc0028073089a16e430a824b0482399472782b312d501ce05d86370c7e16dc2dc88f9098a083475f4007806e02ec00286370c7e16dc2dc8403000e01cc09284c51d8e08364ed83ff13b1049635985b70b76112473880f122920fec23781252806067410697730a5908360b281250b6e16ec22483fb08de500c0ce92228393057c07882b4824b11c47388dd680e7100c226812501aa035c03984710fa2371a092c5b70b7611341fd846f080604943a68755041a01cc73880f108e21f446e381c9018a22e60ce83f283930accc628dc480e716dc2dd844d07f602ec31b863f00e504962db85bb089a0fec2378403007e02ec31b863f03920674a01812500e713146e9848f00e622e4ada824b0482316473382b31ca1072620180bb0392316473880f107e5049623887610b7616dcb088509089a16e430a92d3044a091c6e48dc3006604945d08dbf31a2375262cc6370c7e13144b541c9889a63140e48e5105661f447334ba1886257da0e4c0f12a4607221ffc5fb13b9001e00283ff01d2001c5cdc073039510a6247958907f50ffe00280370c7e100c31b80bb099a13141ff84292a921acc2a588b31196274a2a7c5292ca510a631f862f093610a452743ff8c7e100c31b80bb099a131400288b9007a18bc95383ff0a9e126c527454f800a100c31f86370176133426288b9007a4a9c1ff86b32a92153c715854b13aa274c0d2859b12760a8cc61871e8a9f0014aa484030d66152c29c89d287ff100c35985b70b76634407e854f13a62e6c294914907fe27444eb920508de155c0ce94031ba92e6e766853f1c39293e35985b70b760ffc1fd844b0a591696074949087e701cc0e0414981d25dca01bc037000a05241f985a5145f14a48a480712b0117fe76d98bb1d91169600280bb07e628bc2ff863f0c82025c01e86b30d6a1ab42d2810f255a5d8c031c0630395169605d803d0092057c52783f3173618fc7388637145e1314aa486410d6a16dc2dd93c5033a630c1b9871f0546072c03883fb238a11bc1c182690b4a0abc7f545a59baa374c2d585a4973728bcaa486b30a95293e70181931b9928be73888f98c6e18fc2dc88208bff370406a802f000a0fcc7388e292a9238ac01f80bb007a18dc31f86b30d6a1ab42628e27095217fc47c854f255a495470548f99c4e18fc0028e710c6e131401e8049254e23e40a281c491f300147388e292a9238ac29c85ab1a0917fe7138e711c525524715843b0d6616dc2dc85bb0a520ffcb08958708de38bc2a78e0b02aa14fc68385ff1a110fce03994510c7e16dc31785bb07f6126c078928f0d664524296862f0c7e16dc2dd83fb00d6126a039c03d0d6616dc2dd807500e6018c036816d22920fcc1fd48598c8218fc04b803d0d661ad435685b70c5e16e42de85bb009a11048a792a707f6126c2708859038605148b198d1255921660b68140829302ec00286370c7e16e423881491043131c8db4149806e05222e8d155110d0fcebf986b307e614b40b295d50255052600284710ba216dc2dd885931a255d4716814908de3af476280050b6e16ec1ff8509034a000c3aa882f1d9a14e42d5855882931acc2a588211d723aec0a4913b2b81208676281a500061d6c41095c11d992166002847101d2216494786b30b6e16ec29683ff08de3b3471681a51d7a3b14ae0913b00052166002800781d2123c003414981b24f84adf819d029238722e8c5b70b7621642e88471091e3b1242cc5b9094246dc2548859091e3af2474d22f0dc521662db85bb0ba30fec03a957c88e316dc2dd844931a900de05d80050c6e18fc2dc847111d202242e884c7236e0abc47480370d6616e400286370c7e02ec04485d1098e46dc2a98859007a23e475e85411c3923e631b863f0176131c47c8e071d8a38740d48887149e1dbc0d88e690eae1c7c7528c712c160e9c15148e9800a18fc35985b70c5e16ec47498af22920fec29695c30935263e68185a491d302ec00286370c7e16e473884c7236e0abc46dc0052a9216e48db86b30a9622cc46585b71a0e342468288db0bf6342a46dc0052a921acc2dc91b70a9616dc6838e710b76236c22691c51a1a233635d88cc91b73b1c2d58ece919b1954c0548cb919614e429e8e1891973aec2a08e1a9167057caef48598b6e16ec044848f267e581a01bc049020a00da3e8c5b70b7246323e7c6b30b6e16ec22698e12c2117fe2fd85ff2455173e382857e88e3001403584298c7e03fc2388529017618dc2dc84c7236e0abc2144471a29201d40964429b1a21acc2dc91b70a9603fc01e85b70c5e16f42dd8ecd1d7a14e468488f923ce5a5c1fd8077089a3b4c2f0821f1ca50ad60d681c2855f12b42588eb8855b50040524211a9c2060a0d5c13b0ee620d42b0414d88761582079c335119902e6245963481634d1c0e54005800a3ac2003c0b92a7e15fa002c007000a3814035c1652465)) (q (ReplayFast.packedGroup 6 0x238c35d891f25c22362471c7a724c2118c3278035000a00cc2e6891f0cc6236413c88c9233a1a14492985711c509e6017803304f14b8633a864f0d7a1afc47f88df253a4b242fc97bf11914b56327802f006a116c23c8df5902637d295fc9210c9e61d495f88d8a59b1e9c6fa52bfa282238a95cc161036a60ea93ac221044601dc0158422a45349d49144e69a4ea39a2956d2753185006693a8018996349d465852aba4ea4e02954d2752ee94a9e93a97d8a50f49d4bef5281a4ea5f0a938d2752eb9498e93a969ca29b49d48a65239a4ea48e292fd2752aa9496693a9590a34b49d48d25257a4ea524a92ad2752639494693a931aa49f49d49f45163a4ea458a921d27526d9490693a93daa47f49d49cc523da4ea4aa21ead27507a948d693a92aaa45b49d4956522ba4ea4a9a913d27524b1489693a923c90ff49d443f521fa4ea487a8fcd27523f147b693a91eca3ff49d48ff5197a4ea465a8c7d275231d228e93a88a2805b49d40164079a4ea01e290ecefb213611cc846521b9e1609c481a520f8d665fc400252058d02087a40ed275089e486a26dc153027102d603b8487016a07f420040c380fa03543a68755103a02a406182cf09b547be36092b8a2a7196c8a94f458cea3d12705c43b1c15479e375930a9ccb19747324e55845e39525d0c6c31741478e0b4943ca39f0bd491f51c7871a5452764c64d1d9139063578e40a3731144a9651998d7e63228c0c0e323c522ae1d188aaa2d7118caa845138d82144a8adc6572f8944ee32b91c69d771b1475d50b18d7a4cb2841c657297d047e0a8811e819b039c06642af885a0aba824c5052f9d40a6282987c9f230354c1e4f458ca6530279cc6e726a53b6e31d97d49d9f19bc9404ec98cde483a763c0e92bb53afe8a491989d7b1b0c9384ebb85da4ed275cc6c527693ad6361952a9d671afcb254eb18dd65cea757c65329853ab6375971a9d570e4cb3a4ea5872e59c23cfc22d0f3d3a8e1c597ec9d131944b8e4e85a4ea114c125923c9d0306b49b2411f81ee047a73fc5d3079e1474b08400f8352054407b8541001e55c2705c5ab1c1539f61bc94269cf7199c8cd4e7189fe15942964e6d8c5a18cc2624e6787c24402732c2572641398e0b4943e9cc3127424d84491cb3039c2754ca3a4ea328a72ac27104fe00340f647cf82d21f3ca1e400f8eae201c060800f0811394607b95a69c9f0f1c21683e69c9b00bc06e873e9c9700bc06a872e819b12e40664e4389fe498a720c1690a3650f271cc2b705664172719cf431e720ac47a94e318ca6094c16782769a8f0d4c6a381e91c621ee48b29677294d38c66a386c327ca30da717c025005206421f1c43707c538ae06b80db1dc538a63358263015a0a92713d2750d6e6224be7802c9c4b29bc51c83a3147d38860b0983a9c3f055409d4e1d89ae134463a4e1b86ee456a28ad0a52d5a3c8a287c5150d3a143a70cc7dd243220fc44f85750c361bf270bc2a1054e075c1024e0fa4ea01e4912824b0dbd3836bf687df2d71382e0ac853d0352158492b88869c0b0cb4ac94e038d7a497cb4a4dff806a11cc21a92e09bf718b431e82a89bef13bc8df4df591361bf26f8c3932ee137be7a29083057641226f6c647093137ae27c857491b711cc46d4de5871649026f1c7090cd20df26f0c259057d377e361937a88e311c48584ddd8bf2614a6edc6b91bab0c340b74dd385e25f9a6e8d3f5077d373e326839b0cfa483c8ee91f69b93064c7f94dc786063bfa6e2c2ed27e1370e38290289b83547cbeb47d5874e1f526dfc64f239d36f626b91228fab09643ea4dbb872e0b6491396829b6f01041554db38ce21a3a6d4c67123d535368a3925b227d3426365916a949f293c24e4d078b5e490a681c1e92cb131c635b852e98b31af4bbe4ba182f254aa5cdc66b0549293e23184ea8573197415c42ad80fa0354156983c945f1b0495f49d98846154a47cc3e1227d1bde32786f691b7036c13896210f261e343ff874d2e96003c05448b98882601a42cc02f007e55720d1c1a32b31208637786f307011f3e28d86b88f3716244db447186063e42214c65729d10ffe069928f01a654dc069922e87f758a444343f380ae01543fb8606855f0f1c204420d8f3604e2092c433112900f68aa9592806f0934905400788761364916855a800b0014003803701c62e6a01bc007006e0014aa480e311d1001e0028007006e00f410685b70b7610a40038005006e08347388df1055e376c31b863f0b7236f40c98ddf098e236c8db84a71bdd00f61068e712a920abc6ed803d0d6616dc2dd958911f245241fd8def0a12538c0928deb038a06741f9815f02d637746f2832d10e10fce6f88df50b72072c03780ef043a378caa38de0841b0abc10681cb0d6601d40b6852d22910abec688a2f11d208362db85bb00e20aba01bc0050b6e16ec226961107f600dc294820d2b010ad607d9560806f00140038037056a1b5422687d11bc61b5c6f285b70b7658442fc803d0d661f3c29691c5024a37acc628de105620cac59488cd164504960e281b50362630c0928062856b038ca9181ca806f001c01b410f849a46aa01bc005021e0ad42268036856b043c36e42af87f6083631f862f01e253c2087c16d24665524c688a4f007a18fc317849b01d205b42de85bb1bee011c043802d0386) (q (ReplayFast.packedGroup 6 0x456434192f8843f077410f53ef8c5e1c22521c8e114854fb638893db1ba7374c56e53e993de166c4fc53e796e6166c5bf53dba7b616242c78ad6a7b72b9c2c28adaa7a7363c2c28d72a78761e401649db93b625ac6f2899aa77f32542c28c9ea55759cc955530981ca01e22d3c33127e505ee086930882e705cc49f97e1147d05ce0b99527137105ce0b9817b13f116462c885a714de359c2ce8d7ea76b174ca5c53a1a9da06fc0718078a7331a0c990538d8b0e27829c4c04b048201e29c0c6772a9a310a490c2ed09e605e4aa78920a6f722e4bd68400a6db07641034af585da2bd2984d30903214d4e9cf870ca67f19d4339866f16b14b5e20f841325ad374e2cd8ad897ef567c45c8e4297e32fc42c4858f17c12fc65f5859b17c52f265fa8bf10b0a2fa25dcc6c10d8a2fda2d3cbb90b4e29825dcc5a314b92eae5dc8a9b17922eac5858dd317d94cee5c784d116a94cde26b84cf13b944fe50489c709a2275a80fc6c10b91405617b986f0dbd214e6ef8853227d38762e28a8a9a8f134c4c14c6798c24e346524c619c3a319c2698c6094cb3fcc80a868b203d297e81782711e090e8e61083a31a3d296e5ef8ad51a8e322a2c8ca5b0b2e16442c58d5c94b7296c532858514bd296e2c7858914b54cbebc686dca65b54a4bc58ca8a653568c10d53218c16608a687c4270aca15ea4c7cd0f131d4c762c4859f1589005e00b95d50321263e4c78d171afd302e21986089743302c1078b3695eb2ee41758c0695e704745d04ae9b0de0c8256fc2f506ee5072545cae915be2a2c2c48af495e340b485483031f0d2b1e17b820295670b541e04a8b95d22b7c2c38ac7151653745594a8b95e228a43908af311e62a2a98dc6b90a560f64002524d8e424932985d38929894bf6ba0944309d64bc60368350a5c30bf40c3836ca5ab19ecbcd52c9941a287426b89cea57f194426b8696a57b086c11f82410dbd4ace279845b07c24ddc92e88550b56205423a525d87c24af49bb51f1a3e2086a910c3970d960bc4752963b30ed479e12b93eea32b01d499d5183848e09341925155a662365a8a1c65109ae605289ec2ed1a0d402e33b867122793e7618c82009f13097c9974f71889a21ee1e783fc8f67035c3da87b30f1a1d4443d800d017d3dbe1908f1385ee086a0d5c15503553b9e07d819f03053aee2db86b89ccb227c39c889b108e083616a946b2d660eea005c22924421d5405f800b001a0832062c4ad018937d61d6871a996b182c36f49258c164742491c17926511aa635483569243208c3dc86c5023a3aeca578510897f22e425f976d0a95247eb8596de92270e34a5d490d82f24972484c17911bd23fe12c867505aa193cb7387db1136604c47dc69f2fad23ce1c688c891bf5c5c90c8e19113e1a7437d48d9a2aa578a444c3bf24ce2222464c64f05aa480437e48c5872a0efa45ec6eb304922be23283d6902f00bc019803500623dc4773848f1edd09d6017803305b209d23bfc6bd11f64bf4beb477d8722475445287d70e621bec34f88968c370e34a56450f805e00d422d865125e223ea22bd5ad0f423aba0ccc90d033222f213cc033006a1b0c2e64199805e00c422b861d0c3609e455a817903321dec41b91650aea1aa41ad427988ae09e428788c884f31df422b826104f2248c1bc802f006a00c43bf93cb1f123ba47c7848f0af51dfe13c892306f2533c479865112411df622b861b04f2248c3778035000a00bc01882f50a1e2324b61817103321dec41b857509de1ae2287c6531241115e13c8923005e00cc018877f08ae23fc46c8ab50a1e1b143be87a511be06641bb82f502e20dc4b61892104a23abc464450f8efe236455a82791246115c47f86c1123e198434f869b0d321bbc4578035000a00c4412850f23ce237c40b88f31226155c484837725920bd4a6f9243264661a44648721021a141449081f9124a00b465a81891189236634f869d005e00c40bc81992a9e1dea40bc45711fe00bc01a803108b611e49d0881702e205e43d48df51569115e3bf802f006a00c446c88f308b611e422b88169beb09e4491803306ee5b0c17a88c906e209448a148d98d3209e44918667299e15dc91d88d9123e1b0c46f83772b521c8455a88c91242249412b86712c812366017803500620fdc1f58f131f3a0a6418f96890046009cc1891828eff09e4491802f006600d401888d903321dfc3be9261102620942e693a7123e23cc47d88ff299e15dc1fb83eb1e263e74805831f232a01b495948fb89e65c8246cc17502f2231455a88d911f637d4a6d89249beb162448948d991b2167c49248e3861649f413e48d982f22ad40ba88c504f2248c1d687210e35115e3c1819a84f300bc01984571192197413c86f911361e9c13e825311b109e622b88c9117a1974017803304f22ad412b827d0f421e9c8b2889b1cca05e448642798d7e237c35e88ff04f223ec01a80050de60bd4a5189090b32243222bc8bd08ae23cc017803111c6066c48f8783113e4dfc9aa92bf11fd115e13c88fb0cb637d422b525b8cca09841ba96c303fe4b24b5a48e38caa49fc92d88e2a57f452c46f4457805e00d422b427984f22482471c033006a1aec2e6427984f223cc96a890c84f309e495f8ab484f3238c44d97d70c9e1aec35f891f11be4b2446488d925c2525413c48e3908e) (ReplayFast.packedGroup 6 0x5194226917b139606d4986952525a646dc18085bf0ba6030c4a58f1b20723e94c548fdd31360032061c1f302d6072c39080e90dba4c3422692d322f64e348db83ad01de03c4069833f018604644ed89b0823307cca32872122f6046440b8d1116aa31d40bc91c681871c840f986dd02d65494b23917b0b962b140618ac2929712b42538f588b97255c2e5895d129e2544c40894a857f1c848bd816b1396112c29196310e364a3c38b930d230206d4037806101d218b431e863b236e0d449a2870b012e154c186831903c248f20f9c9cb0e421bbc37092d9057e468c68785232c6207149478cb30e3603bc074872119321b7c0da83ad0e2e4c34316863d2f5246dc38585d303e5343e39085d493971c84a2b81c4857f1c8438d8721057e1756384862d0e2d0afe15f81c48b4f486c83d42bf8e421b840b692d90dde45ec1d681b7036a1c5c986862d0c7618dc73195c323664a3c03780d301d24d1c1108d0f0af6142494b85a70baa25bca2c82bf213e3d741599062857f44fc633933704b227344e582d5057d17562ea989a8b4f3cb47d084b10b4d17566fc8dc91bfe17542568ee48b4f3e147968f6b1ece3dd40a985a69bff37e46e485d51dda3b9478b842f001d37266e48efc8bab064c7fc9011201a3ecc11a8153078e37fa0b7d10922b10466390916d0cc204642e986df2b420c640b741198e424b7c8b681c50cc217548e8944702321b8429196310e361c5c1d681b50c7a07ce2a982a50d6e0c941be41198c2637e40e2819d245e1b6c07891212146445c78f8fa91ebe40ec0f9842f005e0464af1822f26a1030e39086e122da4b7c91780e301e2034cbce94470cc217548bd86dd0c16109cad0819d0b6e1bbc88485d31966205c0f980c31c1144260b585db0632549240bcdf925be06742db86ef0ba632cc2d5909f1e3640e47d291151eba00bc11781590862205a659c5292911205e3a087552bc507ce6fc85bf2242428c88b8f1f1ebe10bc01795e30eaa1d443c687f91c9e44242e9903b045e09c439781f30602045c9738fa88187205c3908df90cce1c24247848308de32cc2c391212146445c81d8f1f1f523d7c217822f02321d040614cb38e4245ec2c38557259232ca9c6c71b036a4a52964cd0b16a30b545a84e098a124d4c3708e090af64b7c8a8979e9967071439085550dc20cfc1e187e322f61c6c5148389075a5cd463c44578d0a32ca135c8b504d6591c4d48721143a1b2c17493f112ed09ae5048457051222d437689a912be27fc93782570fb6162450e917b13ba25dc22e82cd04d60afc5078925142925b62c589fe8b9745ec4aa4457916a525439089a912be25b450e4289916a525414485cb08ae26a44af896da4de4864456896c88af172c14481e3116a115c14485cb03c622d439d895b0b12256222bc671129e095c22b45cb8512172c914c9a323fb16244d045cb8512172c4f3c8b7141125b6365979712ed22de2c489fe8b970a2436588b503fe531445488a524c2211c2e58a050b1227ea2e5c2892b520ba42d785cb0aee25b44fc88b713c925b632681e313ce407cb53896c93cf0ba42fc85fb0b26279c8fe92b52b9147f62d789d1116e27524f3c5af13ce27f445bc6c12d15172e0f1828903f619a435882f705f2172c45b89c723fa17e42fd89cb0b26270c9278683301217ca8fec64d0b925a9ca5945cb8c9a0a240f195a90d621ad435b95d3062e15ec8fe89f90b3627bc2b2959f0dc60f642fc85caa3fb52a42fc86e30aca163c4ddc58913d90a2614489ad13764056390964693770a244d481e3116a5254174894f04ae5d6a144c6b10d6a1adcae9831303c622d414489bb0e4245b480a49bb943a1cec4b142898512591c39092c9139e28740ff8a130c9a16bc45a8a0308b625ec461c6ed04b226ea144d6470e422874506866914060be446182f723da07fc5098313116a1ad4358897b04b23aac9c68a190d06466ca7c82810512106c92b49bb8cea59f4bb3473b84ae49bc39d8eae916b0bd44dc88b5137e26ec390879b138126ee17a89b923fa0bd44db89b90b1227024d7c3ed005922d617a9495132e22d44e089af114a1cc4454884710f249fc4a889bb26c217e44de946b12d126be365979712d122d617a89b9116a26c44b489bd0c9e134cbb38875101e1cc443c984524fe25444d989bb2662452c1ec9545135d47f651489bc916b0bd44de82f50d0a265ca4a88b512a221e444d91bd12d25bacb938ab4916b1a1417a88b524be1ac48fe86bb0d7a26ec4d9933128720fc41319258a3fb0bd445a925f132e25a416a86750c9e1a149f597d70bf2226c9b091bd10be211c4dd92292ece2ad426691fd2729525617a94932e9e265aa49c38b071a259aa2cc99b133e16644d0496f92e225cc2c2896ea8a31124276544585b22a0a96ec651108e204c23a92dd0d194e9636293a4a87f47b48ec4ca382d603c465154398b6e199432452298cde1b3c2fd868d29aa178a3c7d4030585047e023922880ab0354007400d823e1d8c3a7878f03e607c402a800d014950ce224943aa8470a24a0ec1d70401505607d843b0355500628f857c801312a4004947f08150046008812289cb03b422484e48bd707542f5804b089a174c8d3828123da573a444c38d11114ffe95a82411edd49b60f492a124da4dda9fcc6d113594fd63059321260e)))) (q (q (ReplayFast.packedGroup 6 0x50e25dbcbb709ae2eea0c2c32306521ad40c24f418662002a77cc44b2d45397e17b83249c73112c1e7855c852f19346ca4295a5de0a5cbb741d983b205ba141c29505050ab678c82ad1eb537bebd78bca91131bc40864205a33a5bd20ecc20503b22224057928e83b353ac0ec48898e4215fa0ecc20503b2148c99b87210afe19ac4444d1580de4a3a444d5c3093107662b5888923b6081438285230a2e1bc468a866b093218fc23384650d720764abb9259243e0e020ecc5170c7e1ae4323866b0a460a9436a97af03b209ccb064d158b9e08124c9c9930f9d339637885b9230e264e18a8a9a931b092c89044258b7616e431f842519c925964be898d12ca25fcb31899299cb1a14a4595ec99b74d341544b099c7238ca102c2051113071436a94eb0d0a15ac38f928f2b8606dc0749097098e572495a90d4840b53ac36a8205258251b40fe85b70de250a428c9361253a1c842b6856b251e07140748cdb227e1c7c171838911122c2266dc72107023dd4847836527411ec605680af1cbd0a1e1929394840b53ac2b686f1040a4a3c074828713b618bc3208891063e0a92143c2a1271a4d32102d4eb0ada15ac36a86f1241e3e147ba8287040a4a3c07180e9266e2a64275cf4d05372d0416a9076840b510c27584e32816018433582a1266e0a9c24e81d728520fb410282f924ad0a1e9078cdb0e2a0e2436a856b1f0a5dbca7587210db21bc494781c52b8601bc03080e9075a088499f8381254659b468a828705365ebc324850308aa47b4b688ce52da233046308b410b5e09643d887e52e5d345686a832515320ba4951933f1bde33046308b41302609643ed92192f62227c251927f1a1a34542c28d1c9bdf5b44672d89726a1336ea75871f19b6510489f4cdb8e3e1b542b58f852ede483ca7587210ada1b6437893d705324a3cae1806f01c6513c66d97af062607d42818519240a052c661ccc31f6e2ebc16a96c7164a2c8c2fd912e99b75dbc90786f1236a506c10294292c5a3be4661ccc116820b546f7921d0bf6339466d859919853be69a882d5175f2ebc7bd8f411df2424c02a8fbea7af1c7c31e862d29d651041525395aeb20e0268cc62f0c820aa2676c25927ae1eb43eb835493b7276c9654297adc61084015821a850b0a1414b86489983330468c8cc109a233b29c6c62f0c820a9a9a6c169236250643e753378c664d3289fc62d2f751cd68ff8734938744fc99b84d313854db62228426a66b0a1c99a5359a852125a819c1631ee92a6e0b492ca953319ac24d4a9795322a6c2cc8a968e6b1cd40165025a0663f4e812906706063dda5d6cb1709ae2c825d4c2d905aa29e2585cba909a62eb2584cfd317ce193cc4b8b0b160a16645844fd3a6a2625c99d864f1fa54d4690b90db96aa2dfc2cc8b72a09b31342698c289f8b0d0414ecfc521520cd48264185853a061286ac6332e613f3683b868b21c5222665888889e9b3e2c86a90db1f9a3d34782843300a932c616a8b4091132f0c63388891681019e03b8067196206dcad850338d1640ca99dc2d511114c2601691ff07ad4b4e16a96eca15742ac7c58303205d486e0b195dea06711c4819504f8c9e534ca184be797aa2fbc2cc8be69fa7324c63d859919392f2eb06941b24352f0e5e584d317853f1ea2196929cdb45642ec90891cd93ede7db90b51fa60cc482d4fb7a09e3f1c1958fb6a09f0cb419a904ea0a30cb419a9050a59318d4c2f41dd83ba00b284bc685098e130c2348424a11f1bc41af86b8a113583401581d509912ebe5d79088a10f421c847842d212d421e21c8433210d498e9b68207243716f435c4baf886a10f484745e18bc22eba8d1c04b047a01e28c4c44d1172127a810c233045a40828b6c43507cd44860239308a13b012c03c5089a13a10e4844511bab621c8a88bc33106954426884912508664452884c43d085e446a34bcf4728063bf234ac24304920ca230bc6970c2e1a5281dc2d905aa2a1a81cc44d079622e43058422a0230bdc17c925924c60f5a527ca4f09d92d26318864309352a0616c82d515012d065a0933b16914036026844100f10c9e02583269c3b09c470e4fb381ee04f27c2d2f908420f4c2984327a4b200b40ea83269eeb1bc4a424125808a04927b3c0e728a13d7e03282029e4f0ac415b8f269eb31b8c2b6856502953b462c7858514052fc6237961497932fc45e44dff910e4f043fd4cb39d9632cc6ff86f10c8618e42d5898f1da2131c761c16d1d6f038c0e54dff99661bbc6ff8ecb1db215fc2be846f0a1214d42d58ed10a8e148c7618eb7094e56ca776c0232bfd3b2e37886ef0e4537fe37886ef0e4637fa704c46f0a1257d26ffc6af0a9a3b649478ddb8c8618c4377857d0afe148c9a34d0f993e0e2c6234cb38de21bbc3918eca958b18bc31f849893b70c543e749cb8952000ca3f82ae92bb037439787410ea21d34af184cf014d205e18b86b88bab06d48c492b88b9708e4ba3453f8a7e569ca2e840e857f4d64016400b8566002a007c4b1001d07ce12c891e82df459c9474119885e129c007405589620152006c7210baa07cc0b587210dde003438b862d0c7618dc340870b02de072cbd4806f268e1b742bd85171bb500360e281f30e420afc1ec80050dde32cc006871a81873d1c2549098801b07cc0b581cb01de03c407487210dba) (ReplayFast.packedGroup 6 0x53ac94795c32882034c7908f1b12c93c86771856e9e3700fc9f087550ade3c840c98f1b1e013c867be868b1f553c6e018819302ae172c790428986520a241914f19a56a088c17b83209df303fca7a82f503213b8e7f8868b203507f60fe946c83bb0134ae4841b03b9336e3268653151529fe4448bad19825ddc16c84d714fd330684090511f8125967958ee303263cd23e7c9651f0905be07392da80cf5564a37406582de444200fc067003e1f3cb0b816900ca0b8438b86370c7a18b4378899319b5039602380e48f9f51040338717003e330489f86370c5a4c3437887cf23c6149c28d86b922565ea494747cf80ce1c5c00f863702d21bc43e791049297252cc514edb87060e0414c83249c1f036406f8f469bc73f747bd401fa882007a6e0cef925812ef606d80dd213d2c2e6f183808a331b6c1a683191c722eda1e7d7af079e146239ac2310456408a298c64f1b811466a1086de82df12c47ad4097a03a3eb40c98f22803f05bc0338717261a45ec9b6871b0de215b404b8519003e0bd429881b1031914c639a86b70c7618f43168b0b0a4612641eb9601023e14c2585c63b0c7a18b424e8edb1cc20fb4298c0611616496200fc06722f61c5c04b87350ada0d44033856d012e1bc438b85190d6e14c45de917b0e6a15ac31d863d0c5a4c3436f8e0f0c2a148c1f5801f260253cc153473580de1cd2707c63b0c5a127487d8eda977b535c38d45318de2019c38b80970a3215ac8bd930d0a620c3418986df07d61854bd48735a8862ef2298c0670e361bc438b80970a320d7c91d83808a3318dca148fae812f071403394571e32019c38b863b0c7a18b48bd871b261a146429885030e6a071427180972fd2511c94797a919c91cd60e2856d00ce1c6c28c85310a06052c38b862d22f64c34384819d09c606dca23928f19ca01bc0698e0f0db6088478d451980ce1c5c31b86f10a3250a485e9323303a1c5c17b82f922f6138c31d863d0e364c3404bc1b7288e4a3c04b8ce500c21cd4bd450bd838a019c38b862d0e1245ec38d83ad09c60e0470790d8a0c72a2c2fd8af89fbb3f748318331217944ae30985db062e4c02890d41d0c91441603386dea1f70fdcbd44faf8d72145c7d74edf81ba037c06c8edea18b54fc08650bb80de0d42855c68b2209424e24b866725be126c23283fc9ec71a2c7b1508f892e51a43358a99054a1194a108ce4a0af19ac54c8523093140f60c98f08a067064c78550258cd60a9a5decbbd1db53f867f08fc30d163f727ecc68b21f53f363358fbf84be0a927d7c62d2ff93e96c0492b505490a5631d862d01e203a414a4f7ba13e418c85e8fdd1ef63d727c2d09b1e36035c7ad4f7b81ae054c0054295852a4d1a7afc22b20ad383e1c483ad17862d046308eb3209a0b54075c3412c99019607591cb00ca383a792d38b0afd3c6e7af909a8f9f4b2c18887ce9e3300342bf4ed79dfa3c943458f1a9c673dfc7d7868b1f49375618d86de99cb448c852868b2255276e0b48ed713b533060b486f10e2e18dc4ed4bb78d72375436f4bab85aa50b2072c0e51c1d007e03c95d50c2a007c17f8eba9613183c03c4965968222265848e33111242022ecd751070515be7d18f190326404a143ccc10a2e148c56286b883b30c4c98040b7893215fa033c1c5050e1a1403381b10e3d019e033828703b2570cadb8685098e4a2c23580b688e3113c2b74425aada478a033c28700ce05b436a86850de211c40e595c30a3601c403780e322d61b6484b8425269a5b8c6728f6f2595019eb18916700cd11c60b686d5050e1a140ec81cb2b8653ac03880e322d61b6464c871f098e425c2bf82e3071218ccb718383256a0ca42eb85d912ca11c486c45d987060ca42bf90d90bb22eac5db817920013d7e7ed90bb20c23d6c7a0c1531e813d3624b98bd0896043463481909bdb18d46f64d15b17a0a6a143c28702dd31a624b802508ce484a585c467012d11c67e9868b08e240f2563c2f52d01297e8b9821f064912560208fd8850f5104143429b8c5e18fc24a4287850e0a6c293852500d6125a275c62f0c7e1272143c1d9050e422c14d82870156570c634871e852b148ca274287a8820a1c14d86d5253a1b640ec82950646345427542958daa1b6414d82871ebe4a7452f85170de2076494780e32b860714a7581b500de0a54110936d1e9a498c56385d916162ea49524a5f8daa1b6414d8287253a076494795c329d601bc1048fcd213642ac52f8a969ebf1c7c7af85232b8651d27afcedb01e2513a6a3d2d10e3d0a1e36a87210db20764378838329ae0a1a4d7d1ed135e4c220bdc6b502f533069079358857f53f497082be958f498c8128d47131517667b68fd30d1611c2275cac706510a6e0ec93c709d6149427185d921b253ac14d45d983b21b5436c856d0e4213ac29385250bb2535c1c145d989c61bc438f863713b60b8486c956b269a176466090c51eb342bc1db907691130aec82344eb8e4215fc444856b0daa483c7c29033251e038ca7584ea99870b5484d44eb89c613aa444c72103b20e0ca6b86d90e4207641c3838305ea0c9417084e30daa1bc438f945b050e18b431b936d11124c8ca14851722b23d648d3928f01c6330a143c383050e1904ba8428787060e1c17a82652ea24c8ca1482870c6a49548ac8f5e9eeb49641914ef99df2)) (q (ReplayFast.packedGroup 6 0xb5a0ecc66b1c5250849a34125838a003c092857a825b0bec17b837c824b003c061816d0afa570c0e580e3025a29fc09297a900de510400687070dde069422993a10a8a051435c81d90bb61a1c23e864903be3754307412d801e15f4061816d024a072cbd480e300c2510400681a5036a127c2a9812d288205b40e584532b8601bc955860fa15644446e4449f801a1bbc2a187ce825b41e491e81f71f990496007857b018605b40e2860f08a629949d08a65024a030c0b6800f0396038c03094412b860034377860f0db632d40d28453262604b431d84670f9e150c91e894b093e42ac0ea8dc921aa2a021fdc42f07f5299609280c302da003c0e281cb01c65104ae1800d0dde1b6c65a85dd034a15142a381b50d724c4c53296a9078a42acc4d8dc91bf23b5c7198f2d00123e8276bc3b71ff138ce0c98f171dca002621780089bf33e6c7888193201137266e48f7e9bab4e5cb2382fe977b401478681931f292996a3a92e48c6318c43218498949b38a40854891878e10b420641d98dde091c2b1939703b1158ebd7801a85af03dc2b1418f831e003a0d2c6970af904b62b2857d11221c1c24c41258afa003a061d5c3001e15942bd9441024a151c7ed800f1d86252c88484c308de375471985690aca3b5c0d293870a8e39cc0618dc9035a04b20d2cbbd1bf23d7416b819d034a45fc53242d78062578ca0187550ea6064c3a58a652f1e06b416b9887149904967ed8fe1001e3b0c6ea8e330ad215942b38535314205440208031024a427c8538f47095a383c21e81a9110e1dbc3ab88952bc60894ada8ed6824b0544020846f00623d7406b81a92092221c76b876f024a41048924f5d9ec63d72824c1a922094106247849322b2443c00e8235045e430c820831905325392092c2370d16049444a91150872421c24795f49bab3754a8e500f88c657b27edc00f1fb31c140c74fb385aa37824a4cf9d12913e7e7cf89d70b4227e27cfc58b0b2a27527cecf9d141a168c4fc4f9d8b16165c5014f4d836e4ab278cd3451e313c8e375975e95eb0c0457a4f1b812a0642062c0d90189392e01f8e4a9e2b089ca024e6982a251da033c0e900cd11a60a88fb288af11a422b4e39844e58726f7c4652f6d184e1228f9c83fb184c0fe4d1588d241221eac6752dcd0da61b483d4804f009c9384c698d7e4eea436c39310d92ebe37991a49693347c2688cf0929324f44a48589127d276e7ec90f2896b0a640f04425898611b4263804d24bd003e00781c4825b15a4c1d400f801e570c36c86db19c9040eadb828b0969003ea208565001e040c76c89da8207003c36a8425025a55b40814495808a1252212c6ef001e10949f791e28d2f1bbc8f144258dde04b400786d5084904b6227812d2b3913ae31c8643099504b62b2800f0d2e13ac081c169279e04b408190fa95331bf435e97b88d2f159437791e309d762f4275407383b6075c127400f8aca003c03980c70ad2072a039d5c3001e01cc250819d0a6a130c1e7c5470d2d003eae18073001e2a645d780732b86003c2b38c6916923454a348497211e15a40e585d9070e01840da83ce9983184c36f4baf801e01ccae19093092e2a66891809713850ab67cf8a99201d01ce00780732b860ab47618a7f8986151c0df42adab863b2c039800f036e06d4261804d0a8648b41af82ad0e461c54263925f07010ab60db84c3009a3b2c0da922d06be1c841d840739d8601cca2486d5001e0674947806f14fe42aca2d871f001a088431e944f111217644e1826905592a660c98f1480e7512436a800f033a14d40da8a7f175e1c8c38a82e300e52246b54950d0a0a154a039c38107060c049b080731386125c4488a98975f00340ce800f0daa51248558a7f9e3623662b784ad12c901ce7d180731fb522461e696a88f9f1ae41af83b0879f0f3c19286b727f6496234bcf231f5a3d847ef88d9110d003e00781b120a1030e84f80c30d2d17c68428fc3065a41aa1fcc5ed24e9003e0d7800e82171bbc1bc90c4801f003c2b29652801f1594947806f2882570c0d881ad033a003cad8945b0e3e0884a2787ce801f4a3c36a95c31d9601bca2081b1035a06743918703001e1ad435b836502165bd42a98f4d032218f4afa802322b237bc152821b14fe3e12007c06f00e25104ae1846d001e0c941bb837b1c5e3d341fc94672c4911b6261918724ed003e0d681b12b86034c030806f288211b473483790a86224411092b50be238e4a278baf1962003a5d7d111175d2246444912b2eee3304590446d80e2570c7178f4d06fa11b41fc88912582081435c863d0d0e150c15291b50be9461e31f8637098d43168628190a25f1bcc9b84e698de60d9473486b8a25744ac2c9858916a544ae5c4858716bd44168828886a2235ddcb478589207544163b5876f0e961d5cbc782cf1f2142ae855910513c216244ea51058b0e164c50150ab941a275c2cf89f8a10f443c8559090801f3d0c7be8fc1212a421c0074ee781063b9a7dcc32d06563ee2779c2b31de543ee18f8993264618c432298d6a17b2bbc1678b92a1274b7c22590932ed9414687c90c1076e4292811c29522d5404e9f693db15dd3f768eb91dd1b653ebe2dd85b90c7e18dca654f7b99e2338c2cd8cd89dc73b8c8094f2185aa0b645424ed19e42283476889f69e434fa476889ba9e37) (q (ReplayFast.packedGroup 6 0x19c416c8dd09c571bb489e4d098c9e19c48f34d01824a368224dc34f0935330603a93fc996b097c0164bf3846e2252585c1f530d12a566478ca88c6318c4a3a96f494cb3e6480381931e1d27661cd91332f49248667880a315dd133e67d84cf1a51236e46d892105620adc76e49219de63b8246dc8db0326248415882b71e61248679982b31fcd236e7938f7305663ca22b1c30304e22a5217fcc210b3e310216bc2ff0ac63efa0f9c42f086a43f2058c0b105ae07cc9f786d52a7e00142db85bd0ad253aca2081cb2b8601bc10e82031da639ac6eb8ec51ca6236c71d40b18ad207cc317863f0ace15948a480b10af50b5e0f985650afa3b040e286370e2e1b5438f86b30d6a1ab42dc85bd0b76159c11195c3036e06d423682d6923f011c02684c290b747e426343cf96d63514b318c3283e753ac42d81f3079e003400785651a7e35ec37584f31b3e071435e83ad05c62e3ca2d866d189636641c986cf041e1bec2d8963711362fcc8de837526be2baa42dc1f3079e15940078ca51a7e216c3908c991a3635ec38d8b8f0712096448f81791411216e0f9800f0aca34fc6528d9f0d7a1bec44991652f0d07ce1e7800d03e60f3c2b2800f10b634d4490858b14ad248669a94db110b161c680485b83e60f3c00781c529b60eb4171945b0cda216c6c68b851886361c9bf8393041e1b3c44d8899237a1f249af926b15c60dd45f6485b8dd613cc2c38d2716b6309c691937f0726083c2d886cf113658dc8de8bd326be14461ba8ac883e70f3c00681c50aca003c0f98d4f190e2dac69a966911bd07ce1e7800f0aaa4a8c0f9917b2b621b5436c8389270a216c44286bd26fe226c44c8893237a217c4129165123213cc288850d02220f6468a89212e6a27645ce984d164d27668a089a8924356c41c4868511e2303455a8b3b26ba19ec367820f05d24d7c2f39185064a2adc201850703ea4f0a442d2a3196e2e8c6c68c5b1b5e13cc17891411bc21f64958935d26c21b046d5485ba546216c35e937f1132224c8b2888509e624844ec8b0f173a2c9c176935c93b356bc8a08bb0924330349a78ab483e707cc9bf889322ca24642c389dd18f23a8c613491999362e148a08c4283e7286c65b8ba31b1a349cb1c817903e5221664d8bed2b5e2e1242dccb717462ff462d8daf068237923e7c73126a91f0669785a314a91eee35f8bda8e0f197c4364697994e2e442748c4c8c4b0e5c6034519871a604a24dc34d00f10f3e2b2800f0aaa0f3c39186d90e0a1a5c24d83770c4a4e0c5ff8c5d06823e0a24dc1c5079e1b542b2800f093628246528d3f1b4235ec1c884f302f25c0c45291f710c24e143e7449b879e159439186970e0a1b6436a85190f760dec00787070b122b8c24d9385270221823ddc565001e603c00788b70e0e0e442c48bed05da04747be8f831f32558c94794412b86038c7158349068206c40da88d91e564fcc7b24519879e1c8c2b286970e0a1b640078a1d1972363c0bc851906f6276228cca1d27062ffcb788f7d05da0edcab143cf838a29941e78565001e155428c83770c4b603c3128a091af62fcc62584f30d8a04743e04625916e16245f68c43276e0d041cb87ba8a331594007980f001e159437791e31242591c18085690ace2c2c5048ca5123235ec5758c4b072205e427997032c9e095c706891f10b61f746778d1b107e15d43128d090d82364c28c86df196a33042fc886100f2221427084032ce5146636d851926d52c2e38385893022310caa6867d170924862b2800f161638cc5048ca51a7e35ec4908bf29c671594007980f0aca15ec237837d04d206740078707072222dc2c48bed023a3e6ca208ec303623bac7968f6b0b263faa532c00f1b1e003c2b28d51143a0f3c2aa84f314ca0ddc9c18bff18ba1b143e0c7c1276d29962b2800f1aa228741e78cb9124205e45ff964713b32bfc8e38ba4879f003c2b283cf301e003c1e789d91b3e312c35e86cb27922e3a4ecc00f079e38ccc0643cf8aca003c2aa8da11b6a35449bf889d0e6e16b42668cb323c6003c6d085551b6a35449bf889d0e6e16b426685350afa363c4ec8a650b16161c947944101c60f3cb394a659b4229946c74e33a6fe224c8988dd58b12310c8fd8b8494ff29fc6c78b4994c6165c6bd4a7f94fe1624bde4a7f9b4229962c58a74949b488462549d99b1e1f3e3e785890b3e346a3e7cda10b0e34a224dcd8f093635ea383cca50c1f183c65c42b985721c1cbee473587b23532383c65515150a461488c4a8c1f162464d449f83c6175a24dc5931a250e8e1d18c7483b3076424d447d8c865bd216bc5f313b104960928b4909a6331a10fcde11a49003ea23800e83b31194b7d41a58c9e4784a4740558c9e547ca47400f801e3f6402a81a52b8617fa0d2c0550187548cc6081ca80ab030c36a856500a9063e8958b54824b135c5a44095a5320ac415b8f3a80ab003c2bd8125018605b400781cb1bb604340e281b10e3606b407194412b86069436d818f0e0e076435c846d0a86015410f8e7f268e02540859110843f293402a894b05b22b3498e8ac280ab427c7e18efd1efe42647a3842f00a907660e281b10e3606b40ce806f0d6e0d942a981911c5e3c6cbe0934703b217a4a10837d043e0c04888906b0be23f0c7bf873505ad077e7bc9069204e41147de83310462) (ReplayFast.packedGroup 6 0x457c575436d89d22a5473683771e520a1c1e982e12f42241ca67836d16e62b64000949f1c66078c485436d85ea1b24563836d0712475c45488470b362eda682c0d92be24f825dbcb7f15ba47acb59888a958f1b24be9859b176e078c5bf890b9c625eacbd2490787a613a47368a9506ee5e841708ac71ba63bd40518f7a87a713a454a8e6d06ee1bcca9f82610cd24c7c92d96c32b520e240c381891c66475c4549261120e533cbe981e303ea4ad41e9859b0b3e2dcc6af8d051b9e466c6b043d392162dfc6bb8d2f005a19346e7901f1af217e42fa83d32645241e92d82610de615ecac681f51d82166c2cf890716e6357c6828dcf249e3582760c90b1d5347fc9914e6d9cda358c5f18c3b0ce256ac16a8b729cdb623c338859b1e612a5654a8d631aca523c44991312d0630ea54aca95248e1b242cd8f26976f166c56e4a9589d20a1c54a931f2d860dd41c481bb0e463ca471991d5114a1cc454d8d63291e359254dd0e10a7a3f4254ad88f152a359461d8be3072e3caa54ac59b1e523cc46bd45c386820c22274ca950b862edc6d0828709d22a6c57782d92a2e313a54dcd431ace4f7c54d837b189e1b447604a9b9a86359c9ef8bf50d8a2a6c5c94bb7976e0e447364bb78d920e445db4a9b85da1bb4b2195af1d520cfc3ec864d1536365ca5a8d9c9df31b042144ec1989e0e2c17886ed17260ec428c82d50c363a0c3ec8de1067e220c6ce86c1296a365a754d6432d6661ca2e1ca9509d21bb41438ea91ace368462782f10da20e2c7608ef31afe5c4c27c87db0fb21f747068847107e33c4a67857729420dec6cb8aef0b5e1cec4418deb0b8618848f54ec19d52313c1c58bf506823bcca264ea99c6654a45db4e6d9c66358c61d8d5523ae45147514bb79e52475445287d71df22edc0bc97cc976f4fc4bf18356912f2d548a08c2089d313a444b8da31b42193c6548389189e0bc47798bb6912f491444b98911ac5225e27483891b7e39b2274c4e9050e1c8c44b8d671952368c627838b219e43dc1c183810a7214dc87591bf229e1aec8aa4897aa5249147198ec10ce2193c7369303114a1a7c3eb8731112e2a523ddd7a90c2a463c22884c28d2f1af43dd44e98e461a5c2dc8287265a433c754838307020c641a7834d314e1b74a4284e90c1a05c49d046978e460a1c37044e9a65a1a5c2748ca91b42365c627864f0d760bc437f8259172513a67198f2909d219547b24f6b8b32347a7b2c6bb26051c7688d871c9a3b35f42cc8d1c9ec730241c98b349ebb31346cd8de117213d665bf8c411bc235e277cd7171df13d5617485189e834f1c1708efa9e770d0417583932d7d3cce36882f111053cc65bf8beb2c923102796c37927993cae35f86a29e5319c49d14f2796fe622c56e4ef9ae262c8268dcf271b3e05e477c85991a353c9e5c7872119321c6c9868d1b075a3664625988119493be65c794db11be3292775c38107060bdc0fa83249d9714948724e6da3ae539c3648c3a8d2f1a5c6d14bb78dfa224c898916506ae32a465294e718112a6e2d88883239a1b1c6b34287850e0cfc36c8a9b003e1c5c5c786811b322edc1d68ca51bca312a5dbc2870db21c6c54dc98f251e038ca7595c322ce0a1c36d86d900de3ebc811960515361c2c38486ef0a2e2eda624c6b71dd52a6e2bf8ce51d810a1e1438e6d251e459c03094412b860eb4a7581b5036206dc0ce8ef91f5e59ccb02902318921b548d48a9b0afe3b2c7ef8f61218211f48324a9b8de64ee4385870915360d7c28b922c9893570cb028faf0dbe4a3c8b3806100de01c4a2095c329d61bcc7608c491ef60b54793835f1c7a50a490e4f278de649449e88ed315362f2429190891fa53be61438e6d075a263a736d5c3050e06dc736801f1412358c6528c4b171e45043ee883f1af605e427c96b90b3233bc9458d1a9d9715fc8524e6d87620a1eae182868bdf1ae4a148517093911f606b8f4080d318dc03484ca850f4a3c07180710bde0a1ca2d9096850f4a3c2f78faf00de01c4a75816d050e11f473688b31d82312416a85f1210a0e6c6274e6d8de63c9a23ec28729d62a547608c4905aa6062143d28f0bde59cc7d7916701c601840378071288253ac0b686d51d96446c23e8f2703123b2c7608c4905aa39b41b289930e0a50a4143921d1ef539b608694fd23fe1ae49918baf1df239b45e48bcb1fa53c9ea4293a088fb17bc94794eb1d961b547d780e3288211f454a8ed11d8231241c692d305aa264c7f745ef931e007c264cd631a3616646bd447d898611147d78e2f099248242f784c70c6611f278dc6390c86131a781cffb1f0e064c7814f179eb2432a788d0851fae3d5485c8f4120bd3c368fc93089d3f3a7c6ce4eff9dfe3e040c98ff49de735fc0bc8ca893b7276c8424ef18d6663640024ac5800a0f645624eeba4aa0dca2b1c56320d93ba69c6881705413b9e35a86b32635158e78190a922c23e1c2b1902c89db5d048ca90bb09d93b9612282009dc301d4af74dc79dd2371c7784edd80fe020c7724ed7889a4e22769c70f0e453b0e77394e12b7d136e19684da87af0f5ca994ec1b11e3682624d3e7172513a66508b8b09d2312273fc0ed2c6a4c6423d4205a27e081271dcc8f277d133e36486cb133d049609284ce87af112422183d69c671b243658c3a91030bb44404dd184ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e45db4be3b11e2f246478bab26764f8a5f0d19524652ede61f838b068251325d5cbc90b1e4efc9e9933b0b0a2e225c9cb93197e135c6854b9389a64ec256ec19320312b6664d8dc517092b2637985b90d065ccc8cd836324aa1ae21fac61107e92b1e83b847d20a92a560649078951f097c0fb936e91ff23fc6ac427b8046008413d8130924f0e6c70a49219e422de248ed03b1709242e1cd97972376499245ec5b10cf622f2484c0bb28591f161a082d50726083c1dd87c524d5241e107839305d60d043e548ff95ae2f84b338c3891472fa45be835d187d225e1c9867b26bd21de32e916e909f0e6c8af481990f2523c57147a384ae096454746ff9a422b24662956f2dd11b9630593048d9b609cbb346ab82f21aaa20ac683082a4baa355c38b1c191aa612c838d17551a5eb55937a8d23126c37046798736249a313c4cd00a918868c198aa8bef1f6c28c45c38bf24b02252c391108e46f412c82d52ece5fec252942c89f307fcc5344e98d7a1aec641409f813e0834274868509f20b8c4dc44f9993228244d184f9140e3ecc4b944f98d0a25cc1f88a0a89d308344fc89d70b3227ba1f8c38d11fd083604f800d04190db643b96a6866709441ea4305894a1a42160c6a92e010a1e44b8c7484f7198c483420d813e0834a6d84c9013e0834a6d82c1041a09ec182809f0afa536c1d6828706da0bd498f833329b60eb4171863d2f420b8486d948f0b860dcc840889302e20e4c41b979886671b9c6aa8d2f1a2235e46208add09e21af49bf86730b621b34a6c889b11261e1c2fc885f0dc619e419f833329550db6327809f29b61a5c37c88990f7a0fc427485c3276e0db2274cd2f276e310213dc20d013e536c264820d04f6027ca6d82c084f7083404f94db050e09ec182c09f075a516a13dc27b060a436a1aec34126e90c1616a864f291e015444d889f108e1ce4b5385f9060a1b8c19f83bb07260db2182c5f91a2235e426885fb06090c267d98d3c841b08346cf8ca71afa027c1438c4d05e23a8c1c587db05821a145c8825905aa186c7ae833f296a0a5e14b83d4841b0a1c1848ca50c9e1bf444d889f108e1ce459a8f6304190c2604f83090bee0e24327835d05e223cc590435d8dfa224c41b916509d213e434e835c8bef0c2438d911b28b617da184c3091ac517de86d82d512123d622e1cd2b1a5e166467f4515868231a2274c4f902f213a437f8b730c5237aa27ccb7f22823102274c25922821bfc0bc8c4087e35dfc5f1436d9876166461043099a3635ea182cd77253a338a160cd1d1ac909ee33a866f1719027e04f93e91419027e274836d123a359c04f827b05ea0ddc6bf8b931b420b5416096c306e251c4170863d04ce61c462780010b32410c0168d1f041e367420d85f685830db4274827b013e0ddc5c983050cce537ca678da10cea0b546b38d43123a0a1c0c381892fa6078c1608aef05c25a6471887a910fa47ac29e85f91f7645340dd94fd2cf50b060f18b930546247492d81f51b2e50fc62786c1109e3674341898e84f70db42748305013e09ec6b382c11afe2bbc5fa8da105b20fc46a1811d05c2313c36882eb06820c246fe953d1cad0fc65778da105b22fd462786d105d60d045c9825307261aac33a87cb1b2e083c94e860b1b390b065fa837904c2533c1b88d7f1a864f2c62782e9023a380436885c284f70db42748d67060a027c13d8aef1b420b645fa82c11a86557c08e82e10f450b061b684e91ace0c1404f827b15de368416c94cf0aee0d845c982e121020e4c627427b9afe2fd41bc94cf1a86557c627811d1c021b4417585c2813f0db414383f109f2027c5778b9304a6368c32e8da1217a523c44d87a7108e09ec9b3809903c6145204fc36d1ace13a418283f109f206240c381711afe368c577865d08de24740ce8da1291e3dac2cc889b112642f43d391bd108e20dc6f586290c4209ec349868f013e10f426c85f9103245345c987511d3e578c34182c1041617ca28acaef17260b346d18da10e460b84a3585a71b9217e418d86e489f30db46d183f115de19741828d6717ea35fc27c85991a3e189c28a8da08c4f189c62786d11e7114562318da315de19749b4889b0f4e42f4b4692a126ce02646cb81e30cc60fac2be8d43093a0f6497f43f186da368c1828d6709d21bcc130866b07e22fd492d8d97172635fc32a86bb0df2226c42385991a3e466c6d0965d1b390fc6182866b09d209841b68d670de635fc62786d109f2368c6d0864f1ed63ce48cd97da860b0db46b384e9050e145418283f11afe1bac678845b1242368457782d917260b847378f4487e31454274836d1b420a1c6b3830515de0b644908cf11afe116c37583f10e0a3d021f8cda115de0b645c982e11cb63d12182cd7f09f20a8c48e83790cd21c3c627857b0da20c145fa82f52d86228c0c481f51d510c161308c4f1afe33c46d08651123a1bcc1a08305279a51c41b8838917260bf416a83bb0fd21f9c42387c92ece49ac680820f249e3672182c261189e0bac3758cf1123a05c40c381892d6a5ae40f1883b0f7a341c1828d970222596c8ff802d07e214ba28ac36d050e13a46bf8da119e2359c2bf890b15de248439182d90a29242e6d184f91b4219443918ed5225243941ba8bf50a763ce4627488b8682222a483c3f72d110db61b6988e87a7) (ReplayFast.packedGroup 6 0x1d0a098c13302624f3c0a040698e4201a20a7cba9153901a600580692b6206d459c82a32a82053c20f93850daa15420a7d5b1036215f413994472aca536c1c081b5036e0674110814f28825b044b2969f20aa11f47e7414fab6215f4a23956529b60e040da81b709421b8c2f780f10396053c85790551f9e41dc19888a28bdf0e04342928b0eca17ba151c0692b6206d40db94db05452a5e3338be12c0911fea7e946680d31c8403481b5036e06c41d6847f00162ce4ab29541288e15f454b95c328825b0446c8bd305aa2c1254bc57d07020ffc2a8841d26ae1b8ca8696130bdf4344c278b0689272ce4a888491ab3e46dc721447f80d20eb40db81b505471c84151447b9f063f247a490bf1c165eca151d541001606741c08b392aca511c2be8fcf1f1e41dc7a790af206211f495a905480d3002c38f86370c7a516c3788721176e5504a2382a300d202c41ff81ad06e6124c8d691b72b3e15f4532969f088f0edcb6043ff8aa24a5422386e280d31c7c31e836f035a01a2151c00b288e1bc438f8637176e0e0403481ad09261bda034cb390afa3c5a005c09f001601a41518a29152d0d961308669227e4cdc324406985461c84106800b05460d941c083ad00d21c7cad8866d17ce12441ff436580d2083400582a30afe2a5c5f0801f178501a6151820d06ca01a21ffca97242e0b5402a436584e60e041d6945b070e19aca6d944707fe06bc1b2857d04422c0a1b2c18906ca0eb438f86370c7609cc031945b0cd60984378912f2a8208842f743ff875a1c7c31b863b28b61bc42499541183a06fc61083fe80d301a4106800b054606c4a2d8273035e56c4a238221152e485c16a906d052b540479e4069841a0a8c23f95410e2a06d40db944704e6002c378819d052a118c945806900d62c3c80090af1e9e3f3c7c7907708fa40f482a847b301239fa587c06b2a82511c2be848b175630045d48a9797da16145f24295801611fc1c4944717ce0a549398a971cb90a5610682a308fe1c5403186f1176e2c3c074944103963b8414a857d1787437c2d590d8961f0a8c3788bb7001608345f3847f2a821c540db8389288e09cc6008a970cd62eac7d2857d309e485a54bca971752480c587447f8546511c38e847f0926550437b449381d255cc0e5815f037d12465e18bcc852b0a5424984910a651bde77f8c01076e3c0a347c1931f1d11fea8881651d6e06fa1a4c3b714c90a56a71808b08fe57fa08ec06f25e1002e15182950d1e002c1a48389075a06c40da872107025504ab286f7251e15f47e78f8f215e437c08e83410a7a30b237bc3812a825594139944701d2459c60086f70cd64cdc5f182a1268e174c371434985460a540058273288e1c8404f95b128b608841a480d10afa2c0e444921686930a8c378868f052a002c38f83490c7618b4ad88721037e55cc1ffc57d1cc10d2631b8c1c80170a8c14a8273288e1c8434786f1033a550458183890e2a0eb40d881b7036a0e0461c8e7707fe384c6f4821d1cba0d241a0800b1c8d30e61c0954104e6511c5db8bab0dee3f4c6008eed04012eae5db8baa8def4ac49aa8893113e459439c915d0dee546c60682d915412c0e15182950d1e1c8404f954104e6018c37895b10e3e516c316863d0c7618dc1108c1d184206fc5818381070e0d940c4912f0bdf47fc0f08f89053217bc37197a92a42072a581cfc530ca2c0a610d57301c6072c9478ee10dc651d41fb9520983b057ca424baba0f22eaa600cf771dea064c7f64be38cd6385a5e4d4b9048e198c8904bb782ca4b2a5d5c0631756570ca20933720ad2eae33586e31756538c23fd1ff04be11fc3244bab854e0a840eb91ff2bfa14ba240d5210dc511fe778848108fe14ca14ac2a30d1e1c6c38b83ad013e28a4006954107020a54ab290b31f260d048c54295a5361b8414a81ca8d1f1a3c00682a295eb60bc856468f813e2bd434798631ab6161c686468f813e4d5444f873915ea2eac3478b029757027c9aa889f0e722bd4c32868f8d1e485a581cc1d0b0e30e257ac2a30e3a0eb41c08af50afe511c83b96c7068255048574af585461c741d68381071212849aa889f0e7245741df83bd069215fc451c1b1036e06d48008f4f2f2a3f3a37bcaf5180e604c58f42a385461bdc4518c0117fe523c44f8739176a2c4c47fc2d52d91228e37b82a311fe35d44518d7291ff0a8c04f86f70b0a36449aa889f0e725d248ae8c468def2f2437b809f0b12163c47f46f78546027c37b858f0b12335c2bf8723311e2f846de46f79606098437982a3013e19ac2c4858f131e356c8cd86bf16e2355cc47839b0ded2c0e1518381013e1c8ca23907b0b1e623c16a93e285470a8c1064adb84a6241e367890680c701840314ac983263e9a483c67b120d1f9e1cd839116050a8e1518bc88d1f0d041c983bc85472edc9e98bb705462df43478ce10ca2135cb4898968d1f2edc1518bab16fa0b543338d17187e0bac1a0839307861fa43f391bd0f7a3ae469694cf06f22b2456d97271add0a8e5db82a30b0a2e24675865109ae2f8a151c585176e0a8c5d58b8905aa345c2318c472e921b443e283bf1b161fa4341868f23b22b9a347c65305aa19d43d388471c62599434781e3305236125f1d749312d2ede5e4988f0b1e16245b8867105aa56ac61c4bab97562f8c5f48c951aba)) (q (ReplayFast.packedGroup 6 0x3c00f4563a3fe11ea1b9c66b09c25b3c294977a8017550400542bfa46a0dca14ac2bf031200b2095c12b05290d26acf90391c85061e0c387652b3d002e1a480690ac6002a2f4c3670e15158e94b86e101624d4a104c20903620624a7e810a841315440268208869301a40058367001601a494b857d21c90a761a4829d1f960cc482944bd88ba380a25ac4ff0886152a23dc3f70a5d0d8e1b1909e812b0254842904b05763d1a1b3c0b10dc10d8e84c8f472122272c7f943519fde236c0c742a384723d7a0f0c1e105450d2614e832d06563ed216bc1db2ec1063e0c7912b281108262a686b7248504c6a888b39026108161b18ff6800f11cc00341e189fe04c20a7d19d076104ae1588b0e820342a4589906c81270acc7a5408b85160a7c324406980d2022c04981010e463b4c377862f176d0406049816502560404005956509fe022c4108565263505061a08c2e8127022c03480930e4609ccaa08ed3284e19a433382e704124f1c56c80690116024c3918ed3028219a433393c7001639c4a13958908022f84139820905ce55040d881af152e053ca338563043619e4102414f811601a40498ed30e4606bc54b82730cd20b9c31681b1001618bc377810d0282199c5f09541033a0624a7e92a90446432c4448f8516821f9a0a0c6690cce4f1c0d681b522ae1bda099c02d247a610a096c5ab0265042e2a8804d2481024eaa0800b016201a439186e30e06018c410808b0126042c2a8854d0d6604b40a0837d1606032425e825f22c505062a686b30d6e154420f84030bf209cc031819d306e48d417384bd06e65f1c1c481411f0a12cc25b864882830504b47911123d221820a0cfc11e863df470590a0825b1c8c381810b0a9a1acc2a895412b1209cc0318821033a06c40d781412dea053ca3384b70436511c4448351025a1f9a0a0c1af0362153435b8551083e1c8c381819d06f20d9c0c4908b05ce458cbe3888906a207843f393b5025a03c4527412dad9e3e145d68fb908f5042eac4827300c620840a28143035a06cc91c81cb2b6a4aac8c380ef0a92542c096837905ad024eaa0800b016201a439186e30e06562413980631042022c73891db069205042a8854d0b7210742f494b52a1a584c35b85070126042c1be84b5076206fcaee856f024a299225ac497259212d43d8410bab12476c139806300160674c1b923505ce0824324837303c247b40db93c71f0a5b044b28cb1095a1bfa049c54d0a0e1adc04997c1021649041b3820903c10d26ac4827300c6050c0d681b5039656d4b4f80ef06925b0254ac0d9124f12b49f0468f9e121a3c80047e7924e2e923d8c49723da1ec2380d11d1f46142c88045db9f56449c285910a88ff2e0c16a8d8686c73ec479a8ff108fa3fa2096c37d025a0d8c948916286a342047a990b71faa11f482e412598ce0e44092420182860d42032c065094e12b47ab41df8402077c88f843921fd080621d820087ff088c110802300de033a1fed0c91c163f2a102c1251f6e314c60d8bb51a062ab2045c00b01160ff4102414f8112053a1fec57b01d2072c0a18b38840b022c034800b0af613fc39180630e0a2ce472182a3035a06d4acf83cb057e1bda100c435087a441a0efc437087e440a0a7d467248205140c84141a52a5d041ff408b80d2050400587230e0a022c0a79407123e02240d8944108fe458a0a7c0690282002c39187050e02022c03181b1035a077ca33954104e6118ca6781310dde0674a2397a7029e49cc10241df88c6061c0c494fd247e176c2418e26829f0884a33820107fa1f9c0a781de87fb2b1c7e9408b801601a439186ef0e02022c1fe47438ad2159c03c45e98aa217a437146318c164562045d44101150ff6034800b0e461c14a6781410dde1c040319589036206b48ed8ac5021a176cac491db158a5bd41399447227e0ff22edc18929fa48f48f685530e8612621fecac51c5e519cb7a863104021a1cb5083fc828301a4005814117521bbc3828701299e04c454a848f0916247c98982732b125104aa095b50dc6050c94495230c2a15342ed86b72846490c25e8b03876206fa54ad54104e6002ca238a950dee51c41008ad995b2053c6004ad9a88e3f4cbd0968f1dfe2c0c2c4834115491bdeaa086f6952b018c54a82a7227e097c8b5928f22c52b1ebd091112d1e21842c486c715b105060348e3d02810d963068b088283002c5d494cf02621c040a094eb251e510436a86d901c60d940348eff158e0d0417f8c4e86cb56248ed8ac504e6018c00594cf02621bbc0348bab28e2490c1b2820104361adc90f91d1093254342a981b51802236c8954bab80d21bde1d886f682832ea4a6787010dde002c045958923b62ebc0058131288e56248ed827300c6002c5d597a11801022eac4827300c603a4ada922f0282050c371854d0aa24a54c2885050bd2022ca398cb52bfd2ebe005813116092eae1538be30542098c0eb8ded07de49040a2802c960b2c142d58fff1e0e064c7c64ba980d21c8a3a1c1870e852c4e7a58fcb08fa414a587c2b71e6d2c167fe8f8b03263c12581cdc704e23db2563cbf517a2167c5f547e78fce2f0458992d317fd2a76a9f83648cf30e4433c46f7a88e1bda451c25f247904960928d008ecb159427f854b0e8706245d745ef9e9e2b1c7e742a3aa2254742a641338876) (q (ReplayFast.packedGroup 6 0x17de12c89130d361a7c75885f6968b2d94618935706112cae35d97d6957b1b2c4d1462b8dda18aa523c00b13c925ee0f1919892eb4684595496b92d633844ba8b4492d725ac66c497599b2003466f8975157a2f1c4bd8399148e536c66b8587197d2af666e867505aa1afca188531113e2e4c39c94db2d9a291a4bdccdf038a0eb498f9203157923ee3eb873111f614624bacc65168a096460a917122ca1f8c47f8cdc92e31c849cb496f912645948a08b4492d7162466b496983ea2faa4b3c9710ae225ec2c489728ae325bc2b895b112d625cc2c389708ae325c44b981c518a6161c4b5838912d2259c17886ed296625dc39089790c9e5f5c97b88990ae24d744ba841f270a1b54633c1b50aa1314ea58897298430bdc6104c3b9042002a61cc3110a3e1ae261ac6b70a3e0c8a33cd2370cf12cae95a8f6e8cf319e459548e184c632d2310c8e11382188464f47a38fe227041c589ac85731e8c17882b8985b1af435d8d4496572cac1c58b3e8c4b0e443124b6d986a32241c586eb19a630d45b68c891a96116c32882d5304130860fa8320983b1b5c9ff4c018c1619949824beba47a2b225f3d03b2e552a7e328865f12bd210616a94448f072c6458e97a71649071e0ba96bd10821e0c0e382c5153d2f965c382d51b192f8e69382d516b9053e2d8825922710016002814e979300145e44bd1800a49da045c00501152ede0028bb6979b001460e4bcb800a521a40bc005102d2c2e0028b0a850b00141424bc3800a39fa4c9c0051325040e00281029783001489740b3800a02ca141c00505052ed60029334975f0014b7a4bad800a4d325d5c005287d2ea600297ae8bab00142ea45eb800a17aa5c1c00525710a060028280968300148c24b13800a3902587c0051cc52c2600291e296070014c344ae9800a60ea56ec00523e5009e002802695b300147634ac9800a4c8a086c00502192b1e00295d2958b0014a1e4a97800a542a521c0052a1d27c600294a293930014a63495d800a5222084c005021124a6002942886d300141b4490b800a4a3246ec0052361192600286488d73001435c48dba3f62682465cd352e462d8a430d6c5291d0afe17a82be90b744dc64547f1873652923e8c7f109b91ad604c92908b774e4c2dd46b38d0a216a356d36103fe1b5c1944295a9fa0a52320c179058118fe34295b124be06f42634637a26e61da317c1e1252518860ba8a428bff57244f845cfac7e30da2dec005282116eea4789cc8b7347548fb86cb134d16de0028e208b0719f4485453f87264d7a1b9c0af06e512d622784b48407054c10140c38cea030a26fc567265d108e01f895c853b1adc808429b8d824aca10ec4310a7d080e115911681870e348e140b78d824972034c1b326c9001605b95c3016e53ac00280b7018601a432086b50b6e18bc2de944104e60a9c10183210539030e91886db0db217fc31780690c8216dc2de944104e60a9c1018620816f02dc06186e2816f36b436b80050c8218bc917923101d20a9c21184df1cb9001605b95c3000902de00280b705361b7ca208ac50b9e02c4034928f29d609cc071821d0c6e25ba14dc0b7000a1b642c194eb288216e205bc8dd000b001407888e9000a09cc8dc4005800a02dc91886e2816f0014ac487d0800b030c37186dd016e01a400283d905361ab477385ba816f1c14bce80b68c6f39ac72982b31be5188600283d90b6e38fc50745bbaada00142db89e9141e0f844e645b98c8218bc152800507b216dc54b4583800a0f6435986ad0b6e091418c8bca89bf00142db8dcd1c6e387474d4423800a0f6431785bd048a589214ecd19000a0f6431f862f093216dcc6f8e37139226040f4895280d301a4ae184df00d21ad42db85bd053a1b64a7587030642160c9c688da853b01a4a7580690c6e16e42de85bb0e060a7436d95090bfe5624947871701c621848c3842312510a7626f80690d6a16dc2dc829d0dbd137e26f806b09be160c03480b10c6e4a3c0e2806101c6459c0059187024e48ac0d8871f131d137e03480b11196188426f928e9197570c03446218b0600141ec863f0c5e12642e780690d6a16dc2dc81c50016232c31086de919718dc03494eb0e2e02c42dc85bb241216f436d95090bfe24a44304583a88201a226fd20f22cd0a761908247315501a6034806b00d200141ec863f0d6618bc2dc85bb053a1b8c917807101c64d1c0e291870016108c18d854b2a0e08344658b931d210a76034800507b218fc35986ad0c5e639c37081c500160a7424c84df1dce561c2a685830419137e2bf86b50b6e16f426f45838b063b342d58ec48b071ad42db85bd0b06137ea9f870515d10a76abf80698c6e1acc35a806909be1b8c0e2800b035a06c40d791830a9a1c7c8dc9187131d01a60348ef1000a0f6431f86b50c5e137c37181c50016460c8dc84990af60a7226fc6b300d218dc2dc85bb245e01c403080e301e2461c211854b038a263c7a6871e80d31ad42db85bd2f3a1b8437181c500d2460c19284df06452ab6285812289bf0a64101429d9c5a375c0c98e06802f138426f80168203040414e812b0cf22caa54bce3f1bb22a2a46dc273040502de00283d90c7e18bc05b48899e3e2b747d44821a56a397c10d47e7a78239a23d8cf1d1592405a3b2ca39072628b2381c00b03891bfe005818c8def) (ReplayFast.packedGroup 6 0x128e6df9682834f29ac13482e1034e29b416c872106c5069e535865305b209a43738a2d05c2094c33a8363034e053c35e93ad0a62226c8de886f2b62516c5288a6909465c32437ca6b0cea0e2438a886f24ca5f4451c41a794d624fc329948f11361e9c4238e3128d65b2c0f18a4907d6299c2fd8a690d02516c1c481a6900f4cc49b0844d0daa4c3a2f8c2cd1655150e04f893e892b4ac41b14409863a54121b1c03d038904b6a4093e081e7120c2bd4061862a1ae2025c00b12cd01260058a1c807b2f447e18273033a39cc01e90a302da01247a3804701c6047c00c8079213e42642258541212220444058773110e0184852404980923fcc01e90a302da2f447e18273009614d42a09099009a111400c961f2c62034c04f85850b1a429476185251b91012e05d8049007a428c0ce804b089e112c222836280972f447e180491fe600f4851816d04e60674739804b00f2570c069909f095a4f843aa90a50eda221c030cb0f1efd012e0248bd11f863fcc07d819d009a018484c84b100961dbc60a922f20d5012e3ab88072bc6000c1578aad1df9012601e90a300923dfcaeb90a4809306bc7a38049213e12b470781b1210a00f4851816d17a23f0c139819d02a203dc08c9099009a111400c961f1dfa578c3aa87610eda04ec26d853520d6459c08e85092c4501260d89085035e3d1c01e90a302da2f447e1827301e2113c84e807920960aec079403d97a23f0c0ce853d08123fcc0d781b11e8e01240b2816b1efe221c705876b0ede427c3a58757007a150c77e403d9efe42147e18273033a01f406a95e3007a12848258cc108de30ec0534049ab12018c2048ff317a23f0c29e8155008209cc024804b039656d4b29806b01a63bf4284909f005e04b2204cbd11f8614f40ce813f213e2f447e180fb1c3e1dac3af80f102e21554ac4806b092a3dfc3fd90a53072089e2419450827f14f42d59414809701740d88bd11f8614f40aa819d0092012c2f8813f0ee620d403594370ac1012e024965317a2219c8158233044e429c825804b1946427c2d58b39013d01260d89085035e3d1c5e88fc30a7a15541398f7f01ee382c84f80f1081201e484e804920960aec46a4c1597a23f0c0a9819d0a8204ea556d09f2a76424224ac4951b9110267bf842b089e112422190a3212260e484c8159078e12c429c840910061d7c0908aad17b70c040054bd1811e3d1c0af81c503962f447bf81ad1fe6067406980e901e23bf46e4909f095a5794c4293e1214a4244237857b0eaa1424291876121460564a06408f82be023a5e8ce811fe603f40af90a528f651bc29490a326ca42440ce81b3086e3d1c0e5806b01d2427c77e84ad08e616ac6824211842203025e3c4512711041608281ad2665249e08696fc8a8701d424ad5332149064607f808921164c7c0c842cf9c1e249a0f9c22b2735069e12982cf07a904be05886e281cb15142a185050a0e1abc2b3856901ca02c42b2853509421304319864708c61c2c75f85792246429488c910d1fbe12540f980df055e00d440581a7044a017c0a881531f5a43041a6812e834f011c0718742807b069c19a803d2b892e4e2298079049a607a2f2c67b041e17925b2c10924912d16a1d845108865dba3f3c7e7110d21de37388769657197496395fb04ed0126024929e95a313fc5a04a558d0a193c1718b3516421bf444991651d46259a523c46f07b257d423a845513cb132c7b384c090d31c8443489b90ae24c3450489a31f66281a47ec38d19d921a63908df5127d053e47e814f19020c146a1864b270e29544f28861875a002c940820c8f83599493e8dde8c972d940a78c811a82192c56887c1263e2f6c69f886114aa5b14a1848618c962b440a78c810f824c7c523464b860a350c6a08b6504a6192c3e095b128b633fc69e8d2f2e121bf23e0cd3f1a822d941828d43029e32041d6886114a915ce166988d2e290c1647e814f19020c1452a809f13ca002c2b98d4105ea0ddc697859f19fe1f045688b650cfa0b34434949f064248c4000486996ca0b341298c310c96078c95a827723ea1e8469e87ab0a7d1f061bb96c3031225a4be94573860a29540a78c8118621b2c4f2800b16ca15cc568925b1a761aec9e4457396ca30c4365988a860b168c697414f829e350c6188d3f2d0622943eb89e51d4634ba0a7cc311a7e1bb4325814f0bf215cc568825724de0b643ed91bd108e0c246a0872122f62d945a28cff0cea1aa469d83052f6115ce3e08bdb202a3504184cd3f16ca2d14c258d3a829f30c41788d3f0f822f6c2b98d3b029e2b4480a8d41182a2caa0a7c5731a761f045ed814f05ee30c469f926f2432227c5958d410e424af45b296e3061115ce6188d3f0f822f6c9b08ad10e7649bc0f1921923a2227ca478d40829f30c417887c117b6053c2b986dd0e42350460a927f1a764d845c945738bf22d946188d3f0c965a9cc3f8874829f1bc469f801f17a234bc5b28573029e1b54986414f8bf234fc33a8d2f18621bb43258d3d029e117436a917b19fd15ce69f8b650cea30c4376864b2ede34f45e388690ae6053a5e3cd3f0bf62d1469d47c186022f1c6a189e500161f025e3cd3f05da2f1c6a09431182b224c8b2851916c92f1e60a8bc7193233fa5e3cbc714a930561808a46978f16846974b9395a2095c32598752c89)))) (q (q (ReplayFast.packedGroup 6 0x13434b95b1071204cca6d841f08260b9422b833b2876178c240852b04b236246228ecf1b05178e6268b911b3613a46ca452b9b4e5b44240825910ba30646798ecf19e912065118b4f1cce2e6222bcbe505aa2e445cf8a23169e2e6422d85fb1df10ceea6d8685026a107c172804d0d2e15e4378833b08ae2b142de848088af1bc4584433bad0e1bdc83b42e596da34da09ac04d10de13fc72188b90afe14aa026d5b107121a1409994db0de21f3443e82f10e6e011c39f82e513e2390c59c8403083204d408488e12872497c467801b0cde1b3c22b946d162217e419d91c90bc5011e023804d123e627cc4e42e58de21a14a6d87170f9a228c39b81fd044221f4099873f0af2201c46782e5119a2e1a467cd9b173e28b45fc48cd89e61cfc39b81fd04420b945a786ab12f10b9616a820f208e03bc17248a38e6e240469b873f16d921f63e6868510fa4bec62b487d82662ca43428c450f9a1bc42d888e7189a1cfc60c865110b91cfe231916b0e7e50e23e6c7cd0265217626b845b11851ea633a87a10f521eac435887d285a116cbb380bb1832133494547cda56256c41c4873710ba1f3462b951715f12176594951715211f366f08aab188a26ac8af926712451cfe0fe826304be1d0c8b14737883e4c1a313c66b0c9116b6be486fc8a6f19ac324826311450cce60e938485e70fd4998849b03fe0fbc016925911ba0c92099c6270e3a0e24a6d86850de204cc3e68ab505e60b544258c0f06661fa447f432184c60c84470433385aa19d442396eb30062ae463692fb08c619ac65786490c9a0cca179d4db156a002c180917b0d0a2cf458a88d1119e1b9ca478893113a227c39b87392db60ef41df8a7d067e0d1c1a282db25f6109459b85f90daa1aec466982b10ba2cb426b985907be16b439f939b0a6e1e440f5853b05e52176342916b11a62cc42c28b328f9b189c099800b0e3a0e24a6d866f0f9a2cf458a864f0d9e523c44d889f10be211c39c96db077a29f419f885d0bf2178c3469143080613348078b2c90bb536c00593610dc62cdc00f86f70aca17ec2be90e28f9b0b543e6884ba402523a3e6c2d50bba303c10784e9195e0db42fc863fa6c20e0c1708f1920850db636782d51142179442e861d06d904cea6d8133137d13a6afc884b1d9110969c2801f0dc504cea6d81330849115e367820f0f9910964bf896706ba265a099c6f10c7e04cc15ec8b513e104ce31f864f0e3a0e24a6d8967026626cc7328db082670b548bd86f101621b5436c98a1270a2ad478c82bd026600a4010832191ba3dd215ec6bd09d230149b0820f05c2410a099d17b0daa4e1455a98a10db202c416a86750c9e0e2434286f12fae4fac44d85fb237a211cbb384cd08ae109405d81bd01920af40999259174207e419048d391a614d42508ab52e3e107c1b281430aa118fe31394db0c7d0f0619f83c08c7f26d42c289b68c4f536c51c8a3d0c4e053c59a82d50cea1a1438f83891812027c9bf889f034a15f439c85f907764e1419f8ab5025e083c78c90548c4f2cd416a867511de1bc404f8b3913e2189c31f4a3da9b6329a51cd4db001626fca6d8c0917760d7459a4a338b0a326a516c2d50d9a03ac60c46cd8ca2135c36695ae94472d3c26b8ba2938f13cc22d92f28d3b4bd434e8e18927f13fc2a640678a52123c03348bb868228f2434c8a9108e5d9c4b347c7a6821c22246c48d0a8627bc04f886913720e3c19e898b13464e743e387d702e64eaa19ec869067a591c4ad848d1372027c4d1926f243222b4c0e8a0d2d062822434c33d272e256c49982cd0e670b841b1448d91aa25cc504833d05aa00f41708669272e591c2f489b913160eae19f9642867b282446a8721141a259c33e86ef13f20eac4e38667067a12344dc8259134653344dc448d87360b5404f88bb246a268c2cf89d72336118c5038649041e1cca19ec9f9013e259c50682e90d6e21a4246833c90d31adc174809f12ce283419e86b7013e288c855448d813e0becbd3859f13ad0eae1d58a0911aa027c4b382d5029e21a4237857b284e123450284bf05c25c3a1d5c93f0dde235404f8721141a0eac4f882e912ce13fc511833d940e0cf44d14a23aa2647d49c282f725d10eae46a809f09fe259c3908a0d13461b2c1d591fb114e1f2459c8ac9026a0cec4c5493f93ae28243908a0d12ce268c8fd88a9108e21a4a6791df138d21a64348721141921a643483771316268c1bc895b2cce2822434c9b9127e256c12b88d5033a28244348a0d0ce253344d1493f9372235438295a90e42027c4c582ed13f228341c881311ce2053c27986c5157a187a46ad387034d0da61bb966b0cd24c7cb61928506d121be2b2801e8ecb484437c41a7834e288c437876514c228e4535893f12e229bc1cb86cb2d06229c3de87c92e8a28cc9db833b029e04d459c8a5c8ecb28e443786f3034e288c5358a6d0c9e1bf444d889f108e1ce4516876505aa51ac1ae83bb0bf228cc19f82f506ea0c8499c8bad0dc521be5358a3f10de29bc7128173261628e2437ca3f147224fcc0e872110de224c8b28ea314c121be536948f14d5069e53581a7147e095c51c91712432227c456968314de6074390948f14d9069e53581a714de194c16c8a390d9636ecb33839710de0cfc5198fdd06ee2b242fc933916261b8a437ca6d14d6) (ReplayFast.packedGroup 6 0x312c2c28c42832b0c8c19281e3176a17c45544167992228cc6524135809a04d46cf804d026a316c5d194db196e286c8a091650fc61f743c0800b125e58e434286f122be0efc57e816719f2118c12f828317ca098c2c291ff1ae240a410c4167809a286ca6d8cb708de2f942bf858502f235c40ca81111ce104d609a94db009a326c0b385850e3a32440da8b3882cf0134a6d8ca4826b013409a838d02ce598c8a087db2432217c44f81fd1d66093c0998a0f253a4c442fc88a11429093e6c0881922962fb20fed1412432227c9c98ce7026616ea0b3c04d1886013409a88df02f226a209ac04d164e25dc5c2813387160bc475181790d3902ee1788b970d761954bee81fd057101363428133009a193c09a80bb0e3e0e240b38b2117162dfc17886bb25ee05e44b941678d0a1c7c1c481670266013405d864f0de2093c4b3884b0dfa0b244f882d911260ba48b282848593193c42586fd05b2224c8b2828505e22c7c2c28b1c850b0d5c1aa817904a20a0c543424f8d0a1c7c1c4816710de04cc02680bb291e224c44f883722ca1ce416b8b1f058205e44b341678d0a04cc026816701770b5405d41fd84a20a0a0b3c6850e3e0e24026884b0d0a1c7c1c48047026a0134099864f0de20b640b38b6716362a0c18486bb24fe0bc49be889b1132224c97b887510261ef48b2817122e20944311862905062d0c26b847508ee1a3404c85f90bf617149488b6927ca0a14bb78b0716c2106c6fb821882cf1a1438f8389009a04cc32798451136224c423916502ce2c8412791710c460a14b9c8b7282cf013409982d9026a059c0fe8b2314f60b2458b91ef163d0b262ee868509421bc4231825f0f06161458f41fdb08a224c8b2889b108e193c34286f122e2316412886230c520a14490828303f90a169c281bb083e17e4063976a83fb226c409864f0591059e0268133308a224c8b2889b108e498444c86bd05b21a1409a864f0dda1bc40b382f122e209440fe828305090b264b78b7507c25fda142c285172a2d2c8f7847e850b1af49ae84f317022d1c2fd98588507118c31341fd85b22a349ae84f31239059e5918a7b164a433433785fb07b20f843468b17099a19ac1d24135809a04cc34286f102ce0b5416c81352b620e248bd9357008e093c0fe864f16362a0c5b482f105062d0c26b948f1136204c4238a470b86450a141c66508c645ac12f864904a2098c1aa82f324322c1c44f943083fb0b6416a82c905ca29ec59281fd04420a0c17482ed1d763e24580933103fe4d84b6b8e2905090a0ec2288990d7a193cbaa97dd163a094439f8b1705061b546e042e5b08a224c8b2889b1026226435e82d905aa193c37682f118b245c49a582510c46097412d82e516ee2a3439f96af16962c3426b8a470b86413a172c7c9033a1b3c9ae980109e613dc27a88d716e21ca448e873f0eee5abc0058182849f1bb41848b21171a611435e82f111324d742798b7e826b059c16c82d502660134342886f049e04d453d92fb164a0a0c58b914b00950a0ea47889b1132211c3de91430bf21b8c9b0946d067e25ec580413585aa1a1438f8389026a21bc37882f105060b5e4b3864f0dfa226c44983bd108e459419f91711d461b8c31185f90d1a135c5a342838c9e118c331864904a216b2127ca5516fd02ee32786ed0cea09641c6824f0df21a6c34f88fd0a3202ec3ed884710a25d9c22a91e4849f096433a86ed1136224c8de884722ca50b4bb386a701761334b6c4167809a1a1438f8389109504d63278c770fc901360998685009a007c09a871d0712093c33a825905aa059c14182f105ae285c4fa96a5296a1b44105833f0f950b5e16a836d2d6659e2141c1330e3a093c0b389aa849f0a0c026824e850b45ac1794283809a027a140d14124ce23fa09ac6850e3e0e240268133013e04d40b3824f96f616145c3416787120b541df87e50fae4504b8c8c44826b25e44d58a1104b20b543268eab142e01ce1ea87db2281013602695b107121a1409986f1008e04d4231916b037601cc201841902ce093c33585370c92098c470916304321bdc2b296a9176619ac324825106aa1f6c42f82812d8e0b545cf8b990cde5d0a140c00105020a142be96dc849f1a1438b813522d606ec0b38223009a178c6d380472b620e2409986ed29b60b849588cdb0506095c16b838305ca23a436c8743049e4a940f18c4516521ea471842e58daa1b5c83a92a50b56625c59442d7836a56c2141ca9115f22aac831836c82cf56c40da81668433496435c41678de21a1409a846304be4ac410c8073082645ac0dd8047009a14d4a6d819d1672543413986150e8601e4371834f02ce002c1bf8f7720de3eec83a850b1bfd097e335825f0c910866170828105060a14a7b40738d0a1c5c09a916b08c6011cad886f130f2403cc4f81bd0aa2154c37b86d50db21d0c91e853705c24ac40398649091241da0ddd7a723ea107c20a8219213a050c9444135808e1a1438b804d2b620e2429a813329b612840ce81350d2e15e419d82e52f4e47d49c286d50aa206f40dd81432bce130c1b28b4528c6034c16b92b11fe2423484a8f43085a0f1c09642e58af21a5cb688da705ca178c22b852b09022e7c5a78b990cde62e2295c4cd09ae14ac674448184b219d4461869308aa21cc26587ab12110cee34281350af2)) (q (ReplayFast.packedGroup 6 0x30bc8fd8b628c07189c3018c7f0c875b0c0d8931e8c07180c30c88928c4f053c2cb8a528c333a9461746039a6e523c69a40e5883e0392212c43b087e444a1aac1e31d5d086610c894885e30bc41aa42198c060e2421289310432251c90189668c0756c449d81a7084a24c410c8947128a0b6433984d300a910960d38219128e180c30c925b128249fc44f87391136211c32a8967263e0e2449b894509d20b54a35894307760a0c2fc833f084a24ea30cc219128e24d44a289370c130d744b3460392ce24e410c894711e62512300c2d506c517c649d81a70b0e24f210cc945307e069a031c063043114de03185368643018c19045e780c62e4a2f2c06310c1178e03188e08baf018c5f545c380c625a214ac063052916ee03186b2857f018c15f45ad80c61a422bcc0631945158e03185628a57018c3a1451980c63c3227bc0631891126e031849a89eb018c4d7429d80c60a72278c063175513ae0319286806f018c01b44cb80c62072260c0632c3d12ce0318e84821f018c087449f80c64a02244c06324bd1206031925888ff018cada447780c658aa22bc063239d115603192548837018c928440580c6482a1ffc063249d0fc60319162879f018c92143c780c648f21d2c063244d0dfe031922486cb018c43f435780c647b219dc06323fd0c2603191aa805b018c016407980c601e2179c6f113e215f2160c2c1001a28ea160ca27034e0bcc1608a3685e70b5433a84d700a90b0651386850e3e0e241d78add24062882111c1790c9e1bf4449883722ca0b0210fc3090e42002c10f83ad263e0b8400583ad263e011c99f83011502088c1798b5d16b206942fc85fb0e3e2d5c316863d0bae46bc18c86f70dc50bce023839305e630a4551864f0dfa094c0d2889b0bf217ec3d3871f18464d9c316849e84472a0419d8b5d1852088c692433b9502212a111c4e9041e0db482286030c020ffc95a8223268a088479f902700460734834806f007e00cc0f7834722ee1e2c77b80d50e79087e3908047043e31ec6018b2f05aa0e4c425421f8e42011c184821f06760e341c58b18843f2d745f1821f18510cee390804711922c640998b528613516c1d683890d021c84023830906ae0cec1408ea316a50d5e58c83f118510cee90c9165113e1f8c1df948f17c50c2663d88c9165d0bce05d8c2485cb08340d342d786f20dc2164c657138d0b1e4399802857356b44398da8850b19743ea8966850719ccc0241638d9e4b5208fc7210dc1042639086dc81cb1a0cb99938508a647d412080e52cc2058c03c86d50e6e159414184e1023e4544a4584eb1a2a11ac08486b9043200b417d951285071304b39864315d103969c2845323ea09043419733050601e436a80e509c25672141c5452511039607284c284bf0b84b478362849f0b344af41fd942a259c4af8a9f10d9065616a896682cf2f84a2a4135a29e279205dcc99008d013637a8047a9b61a14378804d026a059cad8838903fa011c6068b271866310c12c86bd189624349bf889b112646f48b2835505d22d0405d865b23de22f4628935718a902ee59388e50942067460b846322d614dc0dd8aa918aa0b34b79867b0f1d011e0fe95b107121a1409a804d29b61bc40ca80470b7e097c1278b3b01762e3c8f78b4c84bf0f3c643424fa9b6013409a81670d0a07f40ca804724fe226c8de889909e61aec95195b107121bc4b3188f1194a47bc635846322d606ec55a86cf26ba225c14282e90a6e1ae20cacc9b170a097c69a404783fa536c0b392a3026a013402395b1071206543428717049e321c6568c6b0d7a13cc9ab865b25c6116c55a889910da4ecc55b8807177d093e12f824f0e6e35120cacb3b16d62e5c17886bd09e64d5c30c86cf1739011e0fe81672b620e243428135009a536c8b581bb008e2cec5b58b9d05e21af427993dc808f1a148b5846303fa536c0b392a32b620e2409a804d0de206ec0238283185a32b46a28da505e209642798194850745ac0dd84630e7e198c1fa82e10c920944c0d8283156a3524be58af685071b3c14282cd0506378424d8907177d0a1655b8ad305e21af427986188507083c36782cd0bca410c2fc812e83fb536c34281670e2e4a8cad88389026a01343788ba3196e24bc62d8d4f1b1a096417884f303fa36ac9ab8daf0b621b3c107963717fa0a0c39f92b11bc10a0e67c880708b61c1c57e41fd9b3e353c6c684f3071216fc36081fd08c65aac2bc8cf907c20a0c2aa85ab220212cc63342838fde28bc36785f92fe907f65d181951b5e06ec20f80c70995065633d86cf041e57349ae84030f5e0b1a0b3c135009a536c0fe935702ce2e8c65b8c5b1ae2353c6d586ed05e21b4427885af0d82220c3ec914082cf0134a6d8167026a07f49ab804d079e06545bc8c3d2cc635a20cac1350e3a07f49ab804d185a10541c480470d0a1bc4278828318962c9c628855704b219549938eb30eca2a6460b8bb105d20444231916b09360652141c4f1185a46fa0fec135009a536c0fe8ba3196e24b44958c5b1ae236bc6a78d6d09e2083c33d85b105e21bb48a08de51bc21f6c3ec8345068e0b4c42f88831142179c36084050c1107f609a804d29b6059c12781fd16f230f412fd81726fd093e6198d4916d6598c8a08de51bc235143ed8341059a217c5ee96e515a507f635e84f1237e) (q (ReplayFast.packedGroup 6 0x20b4400874b014a0c143c382eb05de09b4207878511d61c92136d17d109a19341364305a2fa1584419884d0c9a1a9475e83050da609b6337942b04da526a182c34311820aaa050c25503fa27ac0058a590b9e354c18280a084ab09540cbc9eb00160da452c40a1991605e4176865712062414361885b071e21343bd95630b8e17240cb811702260f7c1ed81e503ce0274050425599f613cc0fe86c30b5e1bac22d83e10cae456c8be8a2f0852213442a843b0b5620dc41496bd0a260dac9d2807f022a246c12a88310ef215842ce853b318e060212ac0dd005e207c3a784dd014a12ac253886b0f0a0954395436b89e60f8428981590a1907f65ef836b179e16fc5dc82c903fa2ffa1b5cbcf17be2fd42c38bd70b7e2ee41f0845b0aae2fa42d581b90bf24e145fd85fb17fd057612b82ed07c223e49368853109a0edc0ae435f89e6095c176965106b5033e0df80e3019d0d1628182fd0d7100f61828345007907f65fa84d7179d00f601e841b03fa0996564800a83fb00f4a38841b299e24cc0fe83ad143a280c4e786750dd60b54328845b04ca0984b61848d3006135c43a85912156203c2b283f10d6a5ca2132ca1d12660b544d6947105c2258c4368a191592258c4d6899505d60d043e0906714263b9449241fd807a24cca388f2d26b60dbc31a870b0e425a3c4b18423215500f61bc8377001600f44ff8a1d0dd60eb405d89dd08ba26a4390923b0e3207f44e6403d86ee002c1bc803d075a0d7cb47899512c626b449982eb06821f041298a13120e286433086ef13e24fd201ec36b06ee002c4998379032a0b841328423007a13dc97e886f023d13de1298995135a0bac1a08393120e1f048348a191426184c492442384a6002c05d8995135a0bac1a089070f822864509860b2b9219848f8403d89ee0ddc00586ef007a1c1424684230dee2edc2964423935a37c44f0436b86ee002c1bc800d12c50d16182869b0d3a0de41b5800b033a24cc0ca869f0ca619c41cd86b3116225f436596831b763f744548345068e1e9c8de884719564854bb3848d00fa10f421146b3acce1a9c4d0469f8ce22534ad5894e8d3b0dac1bc800b12be26444d4869d12ed1a6e182836b00161a6c34f46a78b12123234fc8b709191a76365888a8d370c141b5800b12ce0e6c182836b00160c14a67848d23fa1a6c45687391152211cc33898106822aca34dc58911b50dae1bb841b15910c16000830505730dac1bb82b91aa249340c545c385724e1c52b436b8572071400589e886d3162c0a742b9857225c41b48001029e1c0c2c489ea86d30ae41bc800106d24c7cb61814f2fa616242c28d2d2a6a170a15cc2b900020c141b584eb8e0627aa1b5c00106ee053c182836b09d61a6a1b5c30515aa0ddc1b583892fa65b6c0f187e90f4e38c45b7436b860a0ddc0a782f529fa0dac13385d70d37161469642b98e420ae2182c58906091a5e00589fe8d232d242c485a3034d164630185908cf7118c8cf86488cef28cc648466592fe26d415e89b2875f2ccc1d78b3f0b122cd230cc2d90e650ebe30c8b2f2b62326402383ae8c33186459a44df89be4a5230cc58716650a2e145946887ff18642f183fe8c331a0cc2344a58d824aec286446b84c611ac32444a38946053c6cb908319e1128e2c58a591496420c538403b807620b21d4d88f27a50b36390938a85732104399414199a22d0c16a861919aa050455d8653073619c40a783a9115246f442392651b520a0c10585f9197a57242528cce828305043328c628283186466a8cd10946334c0a082b9059a2aea332c4a319a6189e1bc86692f450ea6668861907523352251cc1319a218642518cd48c33053c30c8a450c4e011c65e85870001189ec1f8cd08c332d0c30c839919a20b54390884b19a5186666882d5033a5aec1b1460380163b42252c53f18250ea6b418c12857319c415c42cd829e27142cb8a45094a002a0a0c3910bf20b3466786c70cee33442fd91d7199a22b439c96db15764d840a089c4859b33441668ccd0c9a16bc1d48b42894b15ecad443a98722096416a8c13298a22a41ea84a50d0632f2166c5f9059a334c3309304859b33446848c01157505065e282ed00160ea45224001828234e469a800105aa2d8a000c00118fe0e441df86190fc505060068d37000231fc69a88f316c500061668001306e180c2bd400196c6189c1668d3505aa050456782e104a6194c000949f03c609dc3d387e906c61c844278d38859b2d8c3328acf059a34dc567865d16c6094c0a082f50c4e1bcc58181e3259a4d9a332c14124b634c498f8d3724fe227c39c86651a720eb44658a528ccb050492d8d311a6e49fc44991310cc905060a0867b1a6e003469c467b8cf630ba0a0c69716c62f640a089d88c4f278c31386911a722d8c1bb83751a6e2b3cc4586978d9630ba313c6911a72002c3134691985e2d8c1c98d3505aa1a44390884b1a6d1a460a78d3516c60b541b182e12c2e25c4301943b0afa36f4664468d97ce1cca301cc2f0c061a344b88d3686d34c7cb2383ad06d11a3633d931f071234d44648b628cf72f6433d87cf0fc919ee33d89e28c0734d469c8c2f2d0622b439c89e30c0619ee5ec800b06825d9452946039a722d8c92d8d3104c21bcc365814f0c065e9445488471a6a19346e782d51a660a0c73d8cfc8ccb) (ReplayFast.packedGroup 6 0x160cb93820b0bfd065e0bf93870b1e150a0bfc71105b205742fc81c704320e740bf91f7115a1ce40cb85970919065e1e098b682ff071c10c815d0bf205fc9c28597140d05fe0e9817f032e26c20e9c1c704320e746e841978de605742fc817f038e19c438883b513363214b3388a513061cc417a89f1093e27449d68196838f05fc0ae85f90ca60b64338819d038e22a43d391bd0fe2074c0f3938512ce094c16181e513a9079e0ae85f902fe074c3f881c7115246f43d3819d0ca60b6433889fd12ce094c16181e58ae61a9c0cb41d3838e22a433891bd245214fc4b341c792ce19c40ae85f902fe0e6cb4185b9270a266a0cbc9df270a285a0bfc59304d21864388848d0e4505e64cf859b134105d62468a0a82bb194c16c8db302ea21cc898896707365e94447820b0f5619c412982c30dd21a84b3f84af2d0605742dc417590e644c44b397a50d92044a0aed1f5133500ee01d8a12823727cc0bc811b136a27d40ba815d133d05e608d89f70e4227cc4b382d502f21cca0bec68515b905e680a8987003e25c408f83ab136905d6327987682bb27dc8b291410ae10536970829482831914190411b937627ba08bc8a902275a0c4cf40a793e6134c339857114520b54390805513e9029649f9511267902061f685e28077280c27580a50102044c01d84eb014e0204391866b0b7e2ee42be8ed921ca0e0413087031266287c506867505aa4fac2c385fb2e7e2782040c03b014e020405281170c9a1bbc38189c1126628344d6826105aa0d041c984e9077628643f48e7b108e0a0c4f040a7814e045e3818a1c814f097c051968f05c2029c05280810e0653240f485bf138224cc5068a1926e6161c2fc89e12b9246d46e18984814f029c2c58aee822736d450e865526d2002c44e82c514e9029e512800b12c502965fa89950016162c51a40a38e46097a040c4eb270e028c0058179146a0bb404087b911763ae2051c995143a028617689ad0682186c4b34081906e4594b7f8114807702040a0803b191602840fe8c3705d60ae46a9865708b60d04934889b1132227c40987bd0e7254c423a8d510d160f0a040c08107c213cc01d81fd0146270400593a50c425c1c41140a381020f8422d80a303fa0984053883d107620fc412889d014a49a40898a1e814f028c040845b09e609a405081fd2d7a029c08b800b118222fc0e38627143d045e13083e10cae08649d292ff104e29dc089c3790cd24ada053c1751f39020605085f9139e002c52585a10b3a331c670938519ee17ec67d403b814207f401d85c5014e208c0408cd5139e029627993a48103029c411880d014200ec2e281fd03ce170401982ed014609a4361845b032e13cc9d393a506d6143423a80dd087e230439e874b2b160294040963c814f029c08940b7a70a42aa053c1fd0076029c41b96bd02fe05f417686c30b5e1bac27987872df24fe405188c1106e5af4279845b014217140fe81e50b8200cc13486c30b7e27dc25f80b70592143421e882710264e9c06e958b0e9a28743f687290bf63a2418240b78bf215543718a0d0af613b42d59100814f459441b8cd5139e4cac31481148077029c31480b7106e00ec66a89cf022b13ccbab403b816e029c314861d03fa0bb405182690d86044c41b85af0dd613cc1f0829b21064ddc89d96f90f0e129442a853b102a20a423a836b01ba00ec0a64113a2ca20dc4f5800b0742190205bc0a704b6097430e81fd05da0284361884d0ef61ee405b85cd04f24ddc1ef83db13d624140bc830b060e045c08982390e4a617439740a78b7e029c27989eb001605e425140a783fa0bb436185af0dd604540538786822b07f442680b726ee27acbf587df265502de3dc82ed19aa5e244e740a783fa459499589cf03fa45949958837014216bc375845b0cae21ac4f583e105364ddc89d9779016e215421f853b102a11d406e868909561f42051c0a103fa1b0c2df85af0dd6028c52d84f302ba23dc47a8ac118de19640f482ed04ae2bcc13681d32542615413e8237022a0954053811b0e9a0c2c75a87990f7e1ee40be926122ca1e1c2e694a707ba1ca43a283370562085a0e9c2ed03d213cc36187a50f421ef47159165060e529c1978c1a822b2bcc12b82ed03d2196427986c30e821cbc3a6879505de04541af827d0f4a1e8442287bd1c564594183835b294e05fc1979725042e17340e983dd0e49085e2ef821686bf2bcc12a80a685df095c17681e90cb21b0c75a88e302fe029a136c4f3087e10e4252425580fe11841af415d8b7e028c52d80a103fa05745778587159a4f6c2fc938515f617ec57f415d8cae07a414d815d1951071e1f0865708b61b0c37c91c1113622649308813104a4ddc23c958f06d6079c03f843d01ba494a051c1fd0d86028c4f589cf12c607a447c88570f865ada051c00b03fa09540e38ad50b8629640518d5302ea4c520e3c00b22d2071c51240a1814209b2162c781058909b64e7800b04ab292c2c58cf0814309540fe86c30b5e1bac22d80a109e6143c1f0915b22fa28bc4268855106e20a4b5e8513274a01fc08a826d0b3a14e429d87850f0e0bb417788c1305909b605081fd04da0952182c40f0e8d09b637584f322b628bc361845b0852037426b843b22fa213441b96bd10aa20a4289836b07c24e9408a807f09a2143c2d785611056))))) (q (q (q (ReplayFast.packedGroup 6 0x48e408280f1044a388c0cb93c526664d9401080f5020e380401880271cea00dc8cb8e991c8a10fc02180cb1bce035c0419134804f380401085b10b5e009c74c8247178e38d47228303284a0acc0658de6804f008429a8db90b6616c421f817910c6200420680271d19065e0828e23044a057c0a98e5b0b6a16c40da81b31d06379c06b82b703461d543cc88050426391411f8ed71cea05e474c415382a63a5c241943282c314a474b415382c239d42d885af032e3a4c22584b306fe05cc74c82a30486391471a81532692541c0da81b31c023a0c6f38303057650920a9c0330b6216bc096815307e620220cbc0ef02be058473a8e8f009e10ec0cb91a300f23914112824b0486010c74c8e3502f200cc42187f700be393406c8dcb0526379a0cbc5b3089a110474c8e8d02f2218c400962e82c33a3c6dc85b30b62058412480ef201a3a340828b831c463a0c2db80090366379a0bac43702e905fe2da85af060607ba0bcc5b10b5e08e421f860682eb16cc2d7850b07cd05ce11e837e82a7151c7468045009e04b4219826e825b16cc2d885350a8e3a34219840c80b7112c25995fd276a091c01581d709824094ae34059845208b472d84b31d31014e2d985af07ce0fa48b6842b08de5674747404f80b601642d985af009e0414708815102a6380473a965302e614243c987ff02f1013e029805b0b66388c0278e7502b6055c0a98e931c0238449b29507033a06cc29a85471bce3a34028c4b10259013e7118051009e16d42d981751c0205640a880f91d2638440bf88630e4a020c03f8de72b76372a0bfc6db1d32016c02c85b10b5e181a0bac05b1b7216cc2d88175100605fc70895072a2214d4188840d152e3a320bfc1551d261b6474e417580b601642d985af0f161fcc0ba95112a7a3844284817982aa0f9c74985271d0d05d62da85af06020c7409741738b6a16bcc1a8867060204be0f78e348187235405bc0a7001602dc5c780c3075e179456483ad29b62e4427f82bf16aa2dfc3278173029d030e053800b16420e2c0618b9104462dfa061cb210e42405464c930d15122d545c682570ca649bc3ed8f2316fd02de05b80c3194a029c0058c4b22821f6c42f812f02f20b441698915122e312c80a8d9f02ea36646f286cf2cc6228496a8347181505d680a8d9f189613e40ba4179989637846cc930d0e4213e46cf8175acc6364a097cc4b228245943f1838d07a5030e05b80a700160eb498f8c4b2f420e4c0ba40b7814e002c05b80c3043e04bc60485e515920eb462684ff057e3104327864b02e705c425e412f814e002c05b80c3043e128416a839302ea05cc34081791562405416a8675194e193c27c8ca10d7649fc93c853111360cfc630884707aa19aca3582510bf217cc097897482f31a041c996eb11360034a478ca682eb029c00585e5075a0bd498f82f305c242020b9c39305aa2ad41b684e9041e17e465087210c7d030e16a930d1bea1c6c1b18ab518120e24170836d09d217e49b08ca0816f003405380b701865c646be40c385aa0e3412c87db237a030c1058c4d1f66366c34096a5052d02de023864f30ea0d4c37891411eaa27c432586bd050e244c62040a782ea1234504864f014e26e405b896702e6011c4eb85f713f105ce10c817312ce029c4dc83592432227c0ba948f141105ce0538172816f268c5048a0d0ce2029c4dc81750d961df2053c9a302f2150c053895b02ea282432780b7141a007c43c82d9072a226c44f88470e720eec19f86e30bf25a9c4b34179814e256c5048179032e05d4246817f0c961af4053895b2b62259c1c48848832f065c4fc848d02fe192c0ba8a090c9e275c2cf845d141a168470185f102e20eb415f419793f205d4053895b1316451c44f87391132268c175848d02fe192c35e8a090dce13cc9ae8a07016e283434082e304320b641ca973c82ff029c4ad848d02ea13fc564898b032e05fcacf83d91a9a28141fb857e82ff05d427f8ac913161bcc4f882e913462824327817e832f05d427f8ac913161bcc4f882e9134628243278e7102ff044428a41798226283205bc0a712b6044c50440a7941205d405b8a0d02f24c7c0534179816e28345048175014e02dc5068a090ce2268c365838923aa2294398817524b65e4a05bd4d702ea4c7c4c589a30c122822053c0b713150296855817f014a3e7c0538542814b05e423781bb0afe0292053c58d014d05e60dd819702f211bc2718967288e330a0ddc00d215505fe0bf89df037600344f041bb82f21944434811682ff42ac0bc846f02fe06ec05289d10d7a454c2b840a58de221bc4f88e4325da39c40529039038f0c4437141bb8dea15fa0cbc46f0b0105fe4eb89d30b0a27520bcc46f138502dea1888930e6244c405b4117816e1f5cb418179132e259c47d95af135625f419e8589022d05e64b3968302f2044c4a7867107360b542dc817f13361cdc3419385083e2b744d285f91c862664a4d899c82ff5a0c2cf89a0816f5a0c338871110ea05fc0bc896707360b542dc86170bf202da0bfc17f0432168c08b417fad06045c2cd899f02fe5e944b3417fad06133436389a702ba266c26989a282bb107cb3981ba822f5a0c4d0411382fe065c08b88732262044a08bc17f270e086404f817f032e05742fc865305b2045c1418967099e267c8de89d30736) (ReplayFast.packedGroup 6 0x4dc74c805d042a05b40788ed71c890276a24802680cf005474380272b7a3a5a02fc0091c2200dc70080f7009e009c02084a10972379c06a807d0352026a02cc0151d0e54ec01340538b6616c4219840a806f009c00a8e87006e03cc74b404f802a3a1c0188e0102c200547438027006238040198e35005e372c02780ed090e16c40cc8449016a100418494b4809f03b422481690a4e02d403c4027802a3a1c0298e9308963a3c0048e110082013c2da85b302da016471180fb00be372c01780dd00fe1c9c392875d0e92019c6f380e300f20894013873d1c0210bcb0a940d1c123a32033c0091c2203ec0cf809c804f16cc2da80091c22016471180fb00be372c017804100fe1c9c3cb8e8f01ba005474380531d26112c027806f044a1cf4013843d1d31017e02994411d2501660298e93002a3a1c02c85231d2d016600a8e8700a63a4c22580590a6a58c202cc0091c22005474380531d26505c70080f700623a3c02085b50b660164443876b0ede1c9c02f80671d1a5434afa8663019a041c6e596cf00fa03446f34107802a3a1c0298e93282e3804018844b1d1e00247088041009e1304a2f82251bce036444a40cd802a3a1c0048e111d1e014c74994171c0201640338e8d2bea11bc1e588870ed61d2c3b887910b6a16bc02e843d1d3212cca108e5b1c6a07b472a82692116372a033c5b30b620fea02fc16d00be51f46f34059833a005474380531d26505c700803102da3a3c0048e110082013c2d885af22f2372c74e80dd0db21b5402c8e7480a74e1c74780151d0e00247088041009e16d42d980531c023a5c2a7852900ce51bc7118dcb01ea00bc03f87270ed604ec062c0090a7a384204ec0d9002a3a1c0048e110082013c2da85b30e4e026c3b584a1095204ec746853525f1026e2da85b32589017e00a8e8700f601f4b048dca80a7002470880f7087614f42d581aa806f00540b08e86802b005401b8e930b5e16cc21b805280b33a6411c84fc806f16bc2d98015006e3a6421c805387ce14241f2846f0af63a5a01bc6d51d39009e0048e110b6a16c40b4810f271239d4c418e44802b1ff43ce803500a6005428480371d26142c7008165281e55940138e22806f1ff43ce80530ff21d343ff87f5006a00247088041009e16d42d980371d1e026c06980ef01c603a402f8e5b1bce372c02c8235045e56e403e8e451cea38d41348725081203dc700409b806e3a3c0b687fd0f3a014c3fa8801006a0024708809b10223a3204dc7ff0ffa00247088041009e16c42d784450032089402f80d901be379c72d898d07e63a6201bc16d0ffa1e7402980150a121fd440087f7001238442d885af01e2113c03c9631044a14d430388911d323a342bc9389006d014e0048e110b6210dc21a8439085a3a4c7478e991d1a05b40788bc70af200deaec8e451cea3c5471a40158ffe1d9c3f9881b0fea200401a80091c2201042da85b30b62005470080f70ff639a4392830100f6002c01b8e2300a6372c03e809d0136379c06880e30942102c74680cd1d1e13642d597731d25014e00a87ff0ece00247088e010ff616cc01a87f5008216d407b87251cd20c0400580371c46013ca2f908b1bce45e40b58e75060638d41478e5b046a035c02f40379c02064c0418dcb2906379a00ac7f50ed200d40048e110082013c2da85b302ca005407a80ff0e4a388c041807f1bce372c0719483033a06dc09d81391d06150419683350a7a3a3473a8e451d2608fc00c4015802a3a4ca3d8e96804f0c043fa87690ffa1e440048e110082013c2da85b30b5e03ec392808300fe379c6e595b7290609a40ce81b703e204e47418e35065a0c7473a40158fe620b40048e11009e14f42ad85ab00d63a3a004c04f1b7216d42d985af00123a1c00a8e0101fa541c29a80371d1a504c2a48e93086e009c1f387fd0fe61e44416855b0b563a3c22194fb24720c0440b8225025d009e00a8e0101fa009a01bc0151c02541c29a80fd00123a1c2d885af1122200c3f98e4f004f1424a374015820a388c0af80091d0e00d42da85b301f2009c0ce81b31bce00fc04187250e4e1fd43a981751d26014c28480152c6211c42228e8f00063a3200ac0091d0e16cc01a81051c4603e401381b31bce00fc2da80830e4a1fd40ba8e93002a202c2d885350a8e2244746402782be0024743804f0b624f1429a8027100620b44488e8d0a8e3a4c21b850b0ab616ac9118e8e804f041471180f900123a1c01a85b50b6616bc3f981751d26151c7468045085a1c9c1f2808300fe11bc6f395dd1b9500260049333020e4f146dc85070d7100260828e23004e3a3c0048e93087606740a98e5b009e36e42d580371d1a06d40d98e831bce0adc25680c51a0a1d54237882f2bea14242ad8535179900de0138e8f00123a4c2d5843b009e16ccb178539100220ac2b04009833a009c74781531cb616d42d985b1020a06d40d98e231d06379c00482b7007e020c74680c528261d4c07a80fd0e4e00c4700402782a6396c22480271d2648e408282251c4605e40ce81b503663a0c6f382b701ae020c05f87550fda1e343cc80371c8a08fc11d82411cea38d474c817f025a541c700417988924d0c91c40cb8796566c242961b0bda076c1e88648806f16d42d8821305620acc74181bd1bcd009e22481531cb6013c2da85b302be)) (q (ReplayFast.packedGroup 6 0x67407b8151024221c43b1832d005f00748594019abd602f4ae190dd00063f440038f9301ee05447a8978301b2046425690d721ca05b48bc97731e164d0c077807d2bc600643aa87530a461d843a590d3024656e421a8473060251842d3401d80063f440038f9302a200c402083650db60d8c87380df087a2fca00ac30100063f440038f9302a200c402090b324f600541b180df046a225400e843d21a6016c8734007816a01a40018fd1000e400cac080d301de038c07483631ea23c2c0cf802f010643840aa843b00fe128425490d725f2434c076876b0ede1d2c3ab88592b720b2cacc40ed80d2001c801958101a603bc1b180e31ea203a4785802f0106438421d807f094201c425490d7084200ac0018fd1033e01bc07d8e1f01da3cbc10d905881db56040748f0b00d2001c80180d301de0d8c0718f51005e020c870843b00fe128425490d725f2434c239807108420f140018fd1033e3b743aa87530ff21d2c1f195f30aae0b9203fc0031fa2067c07d95bf0eaa1db4b1395a7046e08a486b90e7002746a482c4007a1ca03fc034947b21c2004c07f947b00062a6c0b281c301c63d44b29852921a6169478580031fa203fca3d90e102aa14240034069838a01a403f80832ca603b4785850900063f44870815521a614d40d78f51016a001e06a85ab095a001a076c0ff306a4ef40d8819080d3400c03480bd8a1200e2034c07f21a6000c7e880fb0106438421b81550a6a01a4b0140839d96020a05ac06b21b9020e7508b0880ff43942948ea112b901a60018fd1033a067ca4880e31ea100e6872939f0af9000e01c90dd0106000c25680691ea1000e04193651d42020c740900301fa000c870803921ba10ec2d5807f0a6a06740d98f5101b24f843aa87ed105e4394a3794fb0a521424869855b017a056c86b90b306222a5a041c00321c200e486e843b0b563e4c0ac8083016a3d4406c84ad01da06740d6800b2006439418080f9206634149f0846f0eaa4f1c3b096472d62048a05ac0831f2656ec05a40ed81063e4c0af81c101d202d681980b48107000c870803921ba01162d580a6807301fc00190e101e20724801808321ca2e9c0a2946f1f2601440ac80f9029e03b40908761008a00e478540eda06615f49c580b8817f1124b19408380d601fc28481c92006000c8708f93096a056407c90e5010604840538761017d033625c90d6808b06740d98044817f0724801815f244654cc0ce81b31e1601160228f50810754cc819407fa78a22cc801800321c206cc7a895071f26439400990dd01e2014403f903309163c9405c407f9f2603e4870815901060674090875d0eea06041a980cc80a3089cbc8404581061d543bb95e30b0e060a009c5ab013d000e0af807f0006004c0a292228027000c2279239020a400c03f85470a6a057c0a381b3036a3d44867810f00263e4ca3d90e480273d44041819d01e2113c86b8111008a0d8c15b80d7017e004c3aa84330ec2439c2bc85e7048e42cc00595a52069011686b824909661a548d1801529fe42cc873905924f60cac2f0401380623d440418225008a0304028875500261d040ab90b3049a092411f90e702561e7c82c4003820a400c03f854721ae14d486e842f01da06740d981451ea2036400189cb00a21d4c86983c50e964394a3d94410a463e4c7858bf12dc103b67508b6480ff057c0a593491166400c0768f0b00fe03f47c9903301ea06740d981b525c23d4406a8106821f1284258989521ad041e053811b0b1a161410840ed81d2057c0e540cd830603160538585023502d60829002813b09a430c4053a16608c4029903481370d5cba64053a1663a8411582350472416483d90e70bd600a40294033839e00cc114804301ae026c30287b528961e343cc8e390bfa084a04dc23301ae0acc30282dc80331114b1885471fa214d40b68ea108fe006478580f101c643747a89783095a578c3aa876d110e2c247c9405f863a4b9a029d7ff284217ac17c81270645013e218843721ae0f2c8694037a53a013c1fb80530d5e14bc22986b10c721bcc01b85770cc63f8c23186db2b3e15b403380792ef60384262960f2e0a0e0c1914053809e00dc2bb866307d6118c02f807500da014c0fc849b0ada11ec2b18c3501361a1432482670705026e029805f00ea01b424d80370ada1b842bb872280a7013c1fb929d07d6014cacf859080bf0fdc331929d1fc6017c033c45109c201e202fc66307ee3f8c94e977b0c2211fa027c66307ee3f8c94e804f08a2138402cc16500f1014e23186f10d0a2f22027c3f70cc63f8cbbd804f253a03a430898e2809f01b4094827b22ed00de33183f71fc64a74231849d241a03b48bb845131c6008c2b69689025214ca013c5350ab10056121837e801307140ce80091c2200dc70080f700a63a4c0628e1f0ed600547438027089216c402784a1043a3a3402f95391b95013e2d985b50012384401b8e0101ee013c0208727002a3a1c013844909ca372c03e8e971bce120c2734053804e512401380531bce019c74680591b96002470880371c0203dc02780410b6a16cc2d884a10a821044401880b0e4e1dcc03f88871c4606740b7405380ce3a3402c8dcb0012384401b8e0101ee013c01380151d0e01042da85b30b62035403e872d0e4e1e74401809d0942026c20880530816) (q (ReplayFast.packedGroup 6 0x6c49e381b502ce263c59c895d012d02e6006870d25861c24316863301220ddc1d98167215502de1708363016b259c0ca824e8133312c6778d7b0d563292048c7c70e1a0ddc33c90f881171bb4799408787260db2041c0bb058101fe357853680fb1bcc54e40698cae0a6a02ec0b7013d016e218842480af1bcc1a24053800e2362028c6cf0f89013ea9087ba8063022c0c2401d8ad615b403c4007800e520c047801d000e56dc005931f2ae600c4ad886788063007400395b700620674aee866b200e3a9c7ea810321de510409f90f4807f162463940338902018c4f88b0b078d00c60039483000e56dc00e93cd006600c437886791d4d00ce00395732b6e00749e686850cf2432a018d5dd2ae6118cadb800b01c2072c9178165030900be9178322803b001c0db9482800f001c0b28eb6803313fc5624007838a038c00381b71f32072c917969f076e4ea4b6040078032064c07181c5036e072c91793a9000d00660718eef1ed200740e081b31f620064029401d9ed23bbc0af816d1f621ec40e2801982b2044404c80e300321a3c0c9819d036e002cac98a6506021dc43e981cb02d65a7c1db834b04063fc41188fe91fca0a3416f4019822202640c9801901c60074532802f1f620cb4917969e805f023c00c401d836e00ca00cd387022202640c98965009e00642ea8fb1003a578c01787b12b862362017c1930032013c2ea8fb10a7a064c08880990032013c2ea8fb102d61a3c4328fe512ca03549c388870ede4ebc80d86d7012d00760a88111013200644b280d5007e4e1c3aa876d110e007429e87b0803b044404c868f032600c4ae1856f245e03bcb6086db003a5d1c80d401982220264027896503265a7c02895691f6200643aa802f00a74a3c3d840198222026402781c50016064cb4f80512ad23ec41988fe912ca4e1caf188d91042006411e8ff0805f064c1988fe901aa00fc9c38099022200c43b6949d110e3944017901a80a3026408880f10ade03bc037969f02ae013c4b2807d01aa00fc9c381930062071400581b511b23ec410280c10232297c3aa82ad0b9617b480d404f822202644b2819314ca0144b4f832d1f62057c02781ca80a302640888a65270e1a3c0c9922f0132035407780f1023a5b041808319056e3f9411782710f660b7477186d72039013e07784468067038c9a181c122ea057cb4f8fb106624ca47f4402f855a14d48d4401d846a08bcb4f94531fc9006608880992b861ec49c3819300323fa406a809902a2044400e876f0ed21d5caf184a1256a3f9411793af1c96406c21883f90559007629e8886803301f406a811101321a3c0c980f702a200c4020822905660064b4f816b270e3e443aa87590ea61e343a087b70e9621947f2827f04e2073c71c803327aa0b7439383df0d86135422c81b880334e1c23e4015823a0702003cefb1e1e0edc7804003802a00647a880d720f6035478580d921ba034c00980031fa2001c7c98a9b2f06439405c828f2462014493d87e68033005402b80d3002643840018fd1000e0064a2f808729065774801819d15364394245960721ba5e442d582b48033005400980031fa2001c7c98f0b01ba437454d81c5033a06bc801903321ca37fc28480f32f21005600990e1003200542d590dc802b007400990e100063f440038f9301ee054454d97831c3e43943b980f100a220d400a855e803b006400990e10b56437400e842b0862033472c401d8026438400c85ab21ba039c872800315363f440038f9302a200c4020802f0a125e442248483017e007472c95f5078a1cbc25098db21ad00be00990e1003216ac86e802f012243940018a9b009e128425c84bb21ae1544029840f055e177486984830269014e0098003153643847e880071f2605448c8404f800e3e4c0018fd101a24fdc8019033034237fa017c01321c200642d590dd01ce000c54d8fd1000e3e4c07b8151006201040ce8e1f0ed61dbc3af8015112a0074869979128f22f6c090401d88920894029816b00f1006600980031536004c87080031fa2001c7c980f702a2005400c801d044a02f42ad882d0ebe048c18083c8803b005400990e100063f440038f9302a200c46db4019802a004c87080031fa2001c7c981510062010415590b3002643840018fd1000e3e4c0a8805321a65e442ad882b105a1da43af8469068651e200ac01321c2000c7e880071f2603dc0a8805d087610dc21f8431009e437486990e721ae15e48598015027a1dc43e9801924f60d2a00cd5c70906439200ac0031fa23a8419880cb20b1004e0018fd1000e3e4c07b8151017a0064801802f002604840a490328027570c86e80031fa2006480181a1005e069c00980071f261d743b18769110e15042c6858f21ae111400e8015146245ec51a402f80063f4400c9003034202f4ae190dd000e3e4c07b81510026002c0908dff10e21d743b185410ea21da486b8445003a42cc26d8331219e41640db8173059e3d42009c0031fa2006480181a1017a570c86e80071f260c0473487e70eba1d8c29a85410ed2435cac98445003a42cc36f83310025006605e95c321ba001c7c980031fa200640ce81af03623d4486780d90232435c222805b00160c04734875d0ec61da4702802e80b7001c7c980031fa2570c86e8019017a06bc7a880d90232435c22281b1219e) (ReplayFast.packedGroup 6 0x59ca018d5a90dde19a41bd9647002e4d8401c966d0db200c41f840398dde15ec5fb8565038e27c200bd66d23ea1b5c36a80388023591c1bd95a90cd21bbc00880170dae1b549ff91f52cda00e61f88025019211ac131803903fe332ca4b96d28073013c03b8134802f591c390801106f61bbc9c28f192cda005c3718565161200e41444017ac8e0044ad486690dde1b641a6834f07e20324235803f096e390c2bd801720f100fe1bd95a90dde03fc018c0ad246244fc150807f158d004601f96470e420decad485350cd209a4377803109c615ecbfc850909fe15944f88679076243b400894970dc64ba482d805b03f6205c638813b0d0e462202dd0b50456056c2848301065240dc29481cf03d643a43c984372c310046876830104d21b5c1a68311158e4d84878821b1f2a40dc02d902102b200442af4135a31a18540fd95ca806300fc377837b2b5215dc09f81352c8e1c843348679076204dc09c813d0d0e2ebc324807f04c600cc0188ac7218e0decad4943507ae0a82018c37b0dde1b8c14480312f5252645de41398ace04e209fc2f7161504f6ad48577026a591c1bd86690dde04ec36b834d043617cc2fa841d082e5434019849b015a53cc89f413b8dc6183409cd1db218d04de377895c826b56a42bb964706f61bbcbf286ad27522b1201fc03f2c8e1c8409a96470e42164c2c38d8e826b34a42c48d12807f591c39084d3026a00fc63e413589a6591c390813518560a045af41358b12307c1408b52825f50bc1dc412d824e426a095c1652b0e594c9d041278b564282090c56f0e0a626a08cc30d0dc1044e33984d305b21fac8e9410393e6040c4fb410f8c4a343a01fc03f18e9042e337942b058d041e390809c8207044c4ab404d809a280a080c0a5018d03861708600818f273c0898952807309ccac4802f196600e404780fc807309ccac4802f02ba0884659819d1672038494794eb018e11b417a83b102021b6401c40e199662ce44ae810327b2031c070402fa472570c9ec802e820b1ec42d5856e81fb130c20c854902862a5c0d6806308fe122407e41038986107c20c960504e656240058cb3020603fc231928b020a1c2c07994cf12ba0ec433c810702161b8c19183290c2a1adc17b82f92842153404d814308fd042eac48cb3245e1b5c9a3855d061e2a5c7a583fd218d041e7cb85ab1f2904162be8723167213fc94b92d7148611ea081d60501763b4c87240ff996615ec59c81430396038c0749673083215ec59c89f1020a122424080fd898e18f494840fb895a3cfa07cc30d0d7103ce0e2800b01e6507c0d88ade81e703cc0e2800b03620bd41b88267005e191c0db863d098e51c41d685d7131d03ce0e2800b235e0bd4017931f26b6191c31e92e115b253f40a680f308aa03d637786b881e759ec2bd83ef013503b65c3858716b9039e64f858718f903966038c090b123042049c09320a500be078806b005d032ea4680ca81c3126c19140b381d202ca06fc383000500560b5801481b3002c0234011906620b43c8875f002207aa055c66b03b10056005801480fb01f4a2081c5011206d405583ad04125b0c30140ab8156022603e93cd01d20984446931f0112556c99282fd29fa00b4278810501b205f434086b728825624139810b084e37bca0d40d9a882042c2c840d5848e11da03ec07d01b2035202dc1df1172016a06ec6911b41036689f94d70e3d03360668d1301af161468540cd8b1a161c6ac40cb971216145be40b593e20c5473840838d962682026c9ff02262562004c577001228044ac865d0196280c05389a110f2226c44f88470e7227fc4ac82d9050623144ea80bb04310026026800906a6035c45a86f313e23b42026c009009a0d4c06b88b51592259c0538517019a094c32e80b50a3e21e42c3889b0f4e09dc0f18325067e21e444f873927220ee44d480831335033605a895f019a19d42c3889f034a255439c85f901761b8c10c894f067e5d9206bc04d008e035c4a7860912bd035e026804701ae451c44f873906820ee44b340d781ae013402391471136211c32e80a713520b6414180c51335035e2bb838701ab1c8c001404d801201342bb80cb143e07141c38961008e029ca6d83ad029a277ca7e97051436081c50882d909a626140f48fc7205d01362bb80cb143e00241a988b505e627d40e294db0b32277a004c577009a032c50f800913be031605d81c4801315dc02689610012194c50d4009937e26ac22e89670cfe18ac1c18008809b01340538577018a162c10c838329262ce417080b5036a41b2066d48f12bd013602680cb0aee27044d880cd0b32046a066c45d0de22544284853509fe2d0433288b5228e0e1444d800910ee259a026c0cb006e4de4026896312a202ec31b8218809b029c06580cd0b16086402689ac819b00dc06580a7019a284c068c0bb0b160862066c0cb24fe224c44f91650e7249bc4e089bd01760b6446282188197029c2c480cd01961c444db895921563b4401b84ff0aca27ec564862f0e6a011a066c57712c2044c50d40cb814e15dc06585891401032e9108285129d011e4c48047132a02fe2c480a6806f4c4401b40bd883e03942a84047814e011c4c185871311011e8bd87211312011c10c858b014d02e61708494812302e404887090c6618b43868377258656a4377800d0766)))) (q (q (ReplayFast.packedGroup 6 0x240028959014e1624004800512c50026018801b014e002400089eb1932161c4e84009801a00c400d802913ee00244e08033006200a44fb8009138226b427f80f505f6280c00289cf08b6197c50e810100725e9c50c40398062280c375886d12cd0026018802913ee13fc50186eb0012029c00286ef06a6095c1be94cf139e287422d865f05b204040859513143100260188029000a1bbc01c89f70076002405a94ce807700e401886ef005227dc01d826b13e100ee01c8031139e197c501845b005227dc27f86eb014e001416c81010076095c0858a190aca534201dc03900621bbc01482bd13ed00e605380290072046c4f68377299e25ac4f980d1014900e60538ad1307e09aa018c711017e00c2019d4cf09fe2f0401e81c4804b0e446e8401b8066029c00d8721006207140128589033a11bc50e89c105b2095c2c387a3135a0bc43ed87a7237a5a34a0186a912cd00ce014801b000a1c8408181c500660ddc17a849f03620f3a019c01b000a1c8401880a70a12011c2c48a1d007626b42c389e12732259c0288a18804b009401980050e421a32019c025006300140264025804a029c0198589006200e450e82d91432135c32f845b0dd619bc085869304a2095c129887510725af40b883af06ee4d8a01cc0330a121c842bd8090806300cc2848031031600cc01882f506ee009405385890a1200e401f83cf02e25af441d8825142601a428981e30222386a01cc02913ed00c601280a70b1200a401c804f192a30fc6b9825724de1f6c0188ead1ad5013e01280a700721624284803f1426161c0278cb918ba34a493793851bba1f6a027c3e10b0e197c22d84d71df211d42fc880d270a4594073926f185500fe33086e480731c849864033814e1624019800d143900ce2848033020e00ea019c0330cc2001416c87210e160d8c37b912d259e047a019c0a7004a197c22d82d9008e26b401987e906820f0a012c00d004900ce3d388130602001426b92dd08ea188c336866f07b24c8457d83552ed100c612b82d922e21cec3ed81e3108e47442fc92be805300140148017009900960028024805316140534025818e273200dc005016d005e0028721016d00160128031002e00a4002818d013e00cc1bd83b11da2006c1d480cb288e4b4a019c00500521642018c029000a591c2c84017838a00c4005802504e6562401480050dde00cc1a78bcb002d00ce0e2803100160dec0128029006619e41d8803928823c0a01cc1c50062002c1bd803306460be401496470d5a19a4a239317000a09ccac486ef0dc618541ff898e806705940e580e30cd20714018800b06f6511cabf82a704c64cdc89f806b004a00a400284c70762541c067402586f20092018c0051da200a6390901512e200a4005981c805300144b8811b014e00a42c289fe80531c8451480a6803738ec33b821f0b1a161c646401787624e82002c005038a002c00690ab000a0714098800d0052036400580170d6e00c42a58553016205149c5801b0f460ec436c8af08063001400681c50052005c209803127b215a4377817b076209cc9d04031882610640e28029002e001433481450286006c2f18273288e11fc1524029802e0de40e2807d236653ac0a193d8804b511c03e4017800a1c0c00b80050cd21c841668c990bd202c4084824d004a4c3410084de804b4e1c10c40178dde27c400281c500160364012802900021b144ff80050016036437786b909de280c37481171342229c452839706821b2c17587c91102341c19c89b713f6082c00b8f89006100a600280d900161bbc014803b0d72287405089c106f2005c73e8a8f006306241e34029800a002c05f40258af600140e280d90016029c33486ef0e1e0de435c84ef004a02fc50e89c1139e1b344b340258af619a43878379140626dc00082ed07221b14041861e802f098416b4005838a0decad486690dde00ac00880050c8e005c01983c7079a119435c857b2b1a0c5cacf40178c8e0decad486690dde00940468467055215ec27f856513e22b1c40b86e32b8e31c2008d6c30312175a002d6470e4256a4008801700521b5c9b080050cda016c01c95a90aee053c05396470e4200c46bf8c4f1a3e3a8c3ef973680630bfc05395a90aee053ca6688ab0c52096441f811516fd0016b2380290dae4d8400b8011014e00c4390837b0cd21bbc5d78649000a17cc128804f195232941d78ab51b9e3282014c0170022029c01886ef06f600acb2387210cd200fc5d78649000a0944131814100524a9c027805b9952325c2cf8c74809f4cb47fd8ef305fe402ca66403f802e1bbc027803f11ba016a01fc04f03fe56a401f8bf70af500fe1bd83230d6e013c0ff86ef2b5200fc03b80ad091e02bc019829d0a5622bc3719521231d01dead4857706f60c8c35b804f03fe1bbc01f80170cd244fc03b84991dc2132ca8c86e280ef54342a5856706fd016e0ff86ef06f600acad4866928f6205c3718c351ee20f1c00c857b1dc202b424c404f8dde56a41bd803f1bf6472cae5403f83f62724ae58329049651ec37140318dde0dec0158669312600c431e91a1043500c6377837b005619a432482633036050401492a8805700ac0118032802f591c1bd801706663c6200bd64706f656a433486ef002e4d8401c857700621b8c584832903f614ac05784e12d0a) (q (ReplayFast.packedGroup 6 0x1b6400d80b10025006e0b68087014201c436c86db00364a0c1b289db2a8219e4672851715910286038988f0752368201ec0fb0079021e8b381ca80e31b6438d801ba302006c36c86db002602c4a20922f01e203bcae89167023a492c18c80f91252145c81f401b80e246040b686d90db61054ae4801306ca465ca20886501e20d8c341917b098e435400d4071a3021b6400980b1245e01c407895d109863c6c957405f848a017a023c393072e2a4a00cc0e715920062015c04700560e4c5434047955e2b8c1408a8680570bd401587e90fca217c398927f27264dfc5458abf000200dc94e931115a22b0c2fc8ae1080e2b5a015cbe7077d00460158010805304c407980a70242043c05f9493038a259c05082d50176029405c84d308ba044c0758135017a011c014936109f217e404380b6826b16bc32688c280eb01d403685690b5904c609080a1024b259c16a944706c5048e18c8b9a8243046c05340db8cfa036c3be88930d321bea08dc11b021e23cc4b3411b823625b410c811f817627742c389fe823722dc50e410f814e043c3cd80c51381043e4d88587136d01ce1cf807281b709641d3867d0e2502a617c82f709020f2c27a408baeee3c842c28be6810b0eb498f800a80571bcc1ba802a8077280c6bf808b0076021404c80f3022d0216079808b0076071400580a900063b6405a403b810a36146ae81c50016496c64f95890076311c62c80011b1e03cc8a580a919d656746de4085838a002c180803b1aba311c0458643193e3164042408b95ce03cc08d4085993e00ec93f889f0e7222743c0889322ca226c93088990caa1aec2d7890f1222311c08791712e26022c1df83bd010a096c0bb84fb046a0d1c39387250eba1e2409181d1033660ac2e680db2bc102a60e2800b060200ec0018099004a1424237811f04d20dd48a58d850b5e1aec93f88991126227444f91650f021ce40908d5d193e243c4888c47021e45c4b89808b077e0ef4042825b02ee13ec1a387290e4a1d343ae81230336036c054412180060d9c19f810f3065047e573811b84d218646c741178006039605880e522510456ac0811522ce146c36a80e301e201c408d8f1b0d72237408b80f28237263c00f8110822f130c2dd90970046077208ac1150a4a3b644c98002822b459cac04111819a132200ac31b0029042e07a873281cb1b7437085790b56448a022cfdf028614d40ce81ad036a06cc38d9233008a0afc894901d21f23d8489185ab152a12b43ad87e10b520e5c1c880e4808b3f7c0a19233001644a4022912282131b842bc86dc820f2b2427f809881db0264a718024800b001407640a3800a028a082c0051dd5040e0028eda820300142ec40ff800a413207ec005280103ee002980c81eb001495840f3800a1c8a073c0050705037e0028c0e81a3001462240cb800a31ea064c00517a9031e0028d9e8183001464940bf800a280205ec00512c102e600289aa816f001450b40a5800a277a050c00514350266002857c8127001464e4091800a3622047c005189902360028d9a810700146d1407f800a2ca203ec005185101ee0028c5e80ef0014653406b800a2e42034c0051a49016e0028a7280a300145ae404f800a35d2026c005197500fe0028d26807b00146da403b800a364201cc0051b1900ce0028bee80630014572402f800a2b2a016c00515d900a60028a10804b00142bf4019800a0e1a00bcaa914f6005c55280291542009400c8a20805300144798aaa804b00141cc88c9155500660028aa70e460eb4002858722362a8a00bcaa901c229ea006c00501bd002600287230171001600b800506ee03cc0044005801a0ec400680290032009429a802f038a0674139800505ce56243778b39025600c4476908b28ce38bc086802d00f619e483e80fb1f7a3cfc7bc8edf0ba20302018c00904e656240e28025003200a400282e7167204ac00b81bf274256dc071834f0ad216b49ec83230e0a5b02014c005001a006e01897a080330024139958902be11fc01281c5028a06b4017800505ce005c0068019003600a401980f509de1514282821b00460754193832500721b5c382855d092e04140a780990bb600ec7f7868b177900ee00482732b12057c23f8025038a00bc377808f002e03f40d681250add00e601c8017004a00cc07a8505005200240e28145003209cc0af821b00460c9c2a286ef152e0034ac4847f005e06b4090800904e656240af847f004a071401786ef011e005c07e81ad1112252c2d583a28073006400482732b12057c23f81c5035a37e2019c02904e63c4c00b40298032003400482732b12057c23f8025038a00bc377808f002e03f40d6800505ce19e41a8401b804a09cc01786ef011e56240e2801701fa39c42488e4309fe15949498577083a47141a494b5158e474200cc025001a09ccac4815f038a00bc377808f002e03f400282e7003604ac00c80291c86018417b83110dc6586c33c906d0126063a012c00d004900be078922f17c2199c1399589247201acae191db002e00143778033007202f49ec854d0aa21b8c0178615064a1414acd87050ba62f0c5274039838a56248ed80bb004b071404f80051c76404c1d496d5004a30fc2c28c46806703c491795c30dc100c6b47858917cd00a6377801901e9006e37785651611005e3818009802e) (ReplayFast.packedGroup 6 0x1bc404c8025038a21bc02e80bb2b12511c8ed8047160a03a4076922f1869011e0868e2f124e011a019c0370006007c0e280bb00ba067401e958904e6511c8ed80330cd64c5c10d805728d2409202bc2732b1203a4ab9944108fe48bc0af85ef15e900de01b80398006071402e80bb05c200e483b4037800602640e2805700ba02ec10f82e1005f00dc0174057805a1c6a02ad79d0205014613280288097134c1b1809516a2163c5af403582321ae2014c011024a00d401440498b0a00ea021c04306ae07d486a4043893202043244027a66e41c200bc06d00de0f2c021848500ce52dcafa860b0a12009c00b4043879640e497c91b72b36584c24196a51ce2543201ac01f01e500c643786e0805b0714016803101e600d40708008806b03841d74031805a0d4c079800c805b071405d8389006a042c38a802c805f007c43780e720ea16acac491db20e500b600f802d008600bc2c380308087010c06585870125010e07a80490086044c03e404982260142021c2570ca63784039811300d100b607a806b005a01dc04782591bc2194c039808c806b00d40e2403f84ea1dfc4634039950200de2c3903a806b007c006805d291e226c423864f0052087c2c3903b050500ce01284e320ee32c486c401b91fe0eba00bd60f229e4562004c01f006600e40048037006600e400f80110de600fc549801b002e1a8c01a86bd05ea27c4541403f803e0044079809c806f00cc01c801f006e028a01cd31f009500de025801f0066004498f809f0b1e03cc04e8a84806b29e479580168067259c00f800b0066000e07980028067007c1ba80a306ea007c004801107120dd4a478893113e44c439c94e72db6005a00fc0c5003e259c0198035006e01740d3801f0b422d5201bc01f16fd00d6008801f006a2d4c33984d300aa40ec2ca8085145500d600885871452087c0e24033803e01ac002801fa88e004416a801e8057022c008401f80560714008867500ba00cc00f83ad08ae041c37b812700a9007e33a801f291e069444f85f90e72481c371403380ba02ec00880d90016193ca18889b108e0a0c1ae899a805707141d680bb00220174015801f0dee115c04480110066134c07f802f01920e4c1298341120e0ee403487e90d025baa019c0110cea00cc03e802f0192474c1a0812e8067161ca2d80d1006200cc56d8090805701741d680bb00560e4c83f958923b616ac83e402b817601f42c380d0803b018477440118056071401a80110176007401c8037007e312a01cc4ff05c62b243408492806f071401a80bb006e329463c8587003900de01c801d02660482008c011029e004400e80bb110900d600e8011006a053c2c48d50806b00ac01b804309fe2b2401c8035149a3292021c4ff1592007401c8cb918ba04cc50e4037838a002c50e800b13cd00d62c4801c8057071401580bb022100ae1d4809e803b4e1c5318c43006e326c00e83ad0056227c39c8b85006a4c7cc308ae2806b4e1c01a401d9b1e310c00e8d590da22e14bd288a50e6200aa01bc353006d007662180110072000427f80370086298c5648bed0d7e0d0400e985b113d010e01b8011000213fc5648696806f00ac4499165123100d634b8a62803b0044000803924fe1be46c0865b003900ae0088001007249fc9c98d81003b00746734011838a00ac01c80350022363c06d8b848023004401a802b00721af437d889322ca00e42c48353174a5c6408d40358176004401a803f188500d601c937f1126459405d802b06a61af4bc080111232161c5ad402b806e4e1c008802b1482326c05d858718f100ae01b803502e2071401c86bd0df6227c39c83ad0176010c0248375057e015c6218b8530c200aa02bc0110b0e035a024c00b023e0042021c3ad1a8d00de01a81710072004435e86fb112644c401b8a7f1baa028cb618048807f161c61340378c1e004201ac011006e00d40e2803f09e600e400890b10f5a161c02180f3022e0ea2021c0390d7a1b9c05d83ad16b6516c6918c271e760e4c44b8bd30a22432a01fc5870b1231e405d8cb8806f142464d8b85013200e435e86fb112644c444d885f006e00fc6c791fb188500fe9c38a63002202ec1d680cd28b602c46c38c432e5a058c80384032fdd00de9c38a63000603cc1d6972d219500d62848098802300e435e80a7006a4e1c0d382e500ba002c6d080110522329201acb8f00722bac9d68893006a069c02e91312f6a368201ac19d1af6167406e80c31ac5007633183eb253a0fdc01b803f03ee0074281833b06ae02b424c845123b5007601a83eb253a091c1fb86630a5e00749a3803f07d607dc021835700ae00f63818028806f118c01a804307d64a7412383f70cc64c441fa803703ee01642b6847b0ac61abc2818263015a19ec04d8087007a028202cc07900ce02bcbbd403587d64a74123803500b600dc1b9805881431bfc0144087896e12ec838851880b7184494e4043a29600fe01b8035806a044201ec189038900d601a83f70aca567c0f092ec806b13fc1fb83eb006a205cacf403587ee198c31883eb22e614d41f5929d048e0fdc28485652b3e0fd4094831d063e01e473c8e8b1d2a3924069803502b610dc02181f2807300e401e803f0b0e031a01ec03d007202ec02d858b018d01c6a2d95b12529011e2f190248037011c00b4013ab86))) (q (ReplayFast.packedGroup 5 0x60e295890176476c139805d00061bdc378800b000a00543409447044204b465880071eb641841599123242e1c5410f80b5261e161c0958701000100560e295890176476c00186f70de2002c38b8017002a059418a806112ba1b8c0e589f10a02597c0718065043d005e00186f1003e071407380170e2e001401b4017853e02ca006c0610d7202a42974005838a001438880f3001a005c0d894eb0026414200bc0050e2203cc006801d021223b40d68fad22523f7c7b08e0b2245003604c80172b86005c2b585230ada003490d809f00160674002871101e6007401281b111da09cca75847f00264a3ca3a882122d6012c6f14017800a1c440798109001a002c002871101e61b840018319003a046436e9183004a027c659890b2b125e741d28ded06c62e6c015400d8016001438880f3003a000c007807506ce1b7408c8319069a00240128099030e13fc4f8800d29c61914a238b9a801314d40ce8e7101ca3eb40229129029e03dc0d588872f3e10c421d8773080a44648918835002d00160018005001e002400d81ad03625624038401b804e00260e28003003a00140798009001600ec00d83890062523c449883711361e9c0ce800f0a6a05c40c38ac903120dd408384ef078e00fc0228fad0aea073402080f7110e118422f97108037000c00280f300120d9c19f9785291d00260e2800900f605c40058367067e0ef43f287d72e2601341b0810721f1002603d808307160714026800b020e0392002c009000a020c024804e800b0024013801f02e202ec02e801b000a03040658599012500161408004803701fc06f838d2e2e499cb97400982e2193c01786fd1136224c44f884722ca1ce4004801f004e02ec00d803311e62c742c68b188067300cc2483ae80375c4c00d4009805e071432786fd113e1ce4449916502e200ec2c28c3f2e2623fc0048c948063002c0ce801d035a23b413980f30c9e1bf444f87390cf2511c42583bd05b60cfc4108f10805f08340e24027803e063200ec00323260074017801f004d00be00e80032326009c00180e7007a0c5400e91930de21b8c35c818d017600f4b298ad102521484280933128ce597cb2b97a90395009e07986e0803b000c0588114800700cc0b291b3038a56241398703039611fc071800300721bc402e8031158a007401380bb005e087a013c1652b1209cc23f91b3227e1c7a00ec1b1005a3084013833b003900e60238003800600cc0b2870323665624139847f00be0a8437885bd187200e2023c03302ca03cc37081150aca2b1404c8ed880631bc4018895c806f5624079821f0176476c0294033806600dc001801f007a) (q (ReplayFast.packedGroup 4 0x22003c007038a002c00686b90c8a2b240008003002e00940799589003200541b383650245005e00386b9000203cc76c400d838a002c001800101e6003418d81150dc100360068007000200140798017251e025c6ed86b8802f000c00080f3001a001c0e2800b000a1b8418c9231012e005c35c80250c8a2e6a00bc1c500060144073400d800e07140058005000603a4bce8325053200b498c8100800f07140058003062a1ac4000800501e600d40039441012d001e0e2800b0006000407986b1006a07140058003061a0004079836725b20bd4073831304e658c4a2083a52b86435482b80248003000c00f86f72b1209cc000800708fe00540b286b701d9001e00081c52b1202ec8ed8273003e000c07386f70016001400380230042003435b80250cd60d5c83c8499036e038c28e887b025648bc9c7400d803e039c3788ba9004a511c71440078de2002c00380170132003401240178a020262003c0e70de2002c03180250cd6001c24c851d0131001e073866b0c7603f404c85030676010c918810480030714ac480bb23b609cc00f800301ce1bdc378800b000a0004335828b000e192423284670902018c00a801721aa46cc91881650649005e0fa81ff067602aa00ac2732b1211fc0b28054800f513c057847f015a16b40af8715019d) (ReplayFast.packedGroup 2 0x2900220714004809f0002002c002800301e6001c18d979d245e004c07888890b56626a003c003000a07140058007000203cc00680090dbe1b8422985172c61003635b800d0dbe1b84589809701aa0c92006c31b2f3a025a004c007000207140058003001e13fc04c80f306ce01d436e831b069a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36033 : (runProg 6 (evenMask 217) (s36033,get4 s36033 0) p36033).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z230 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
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
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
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
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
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
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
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
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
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
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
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
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6121 := (m.poolC false [9, 23] [48] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h16 h30 h32 h46 h47 h64 h78 h80 h87 h91 h96 h109 h112 h120 h122 h123 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36033 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R (R Z7358 u30 30) u46 46),(R u1 Z4 1)⟩,⟨Z911,(R (R Z4881 u78 78) u109 109),Z911,Z911⟩,⟨Z1764,Z5417,Z1764,Z1764⟩,⟨Z2672,(R Z6129 u30 30),Z2672,Z2672⟩⟩,⟨⟨(R u1 Z181 1),Z3835,(R Z7656 u46 46),(R u1 Z181 1)⟩,⟨Z1103,(R Z5062 u87 87),Z1103,Z1103⟩,⟨Z1959,(R Z5544 u112 112),Z1959,Z1959⟩,⟨(R u117 Z2843 117),(R Z6530 u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z421 65),Z4584,(R Z7804 u46 46),(R u65 Z421 65)⟩,⟨Z1288,(R (R Z5193 u87 87) u91 91),Z1288,Z1288⟩,⟨(R u121 Z2117 121),(R Z5713 u120 120),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3198,(R Z6835 u46 46),Z3198,Z3198⟩⟩,⟨⟨Z620,(R Z4787 u78 78),Z620,Z620⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5286 u87 87) u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R (R Z2399 u78 78) u109 109),(R (R Z5824 u109 109) u120 120),(R (R Z2399 u78 78) u109 109),(R (R Z2399 u78 78) u109 109)⟩,⟨Z3456,(R Z7118 u30 30),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3696,Z7495,(R u65 Z28 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z4906 u91 91),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1813,(R (R Z5457 u91 91) u112 112),Z1813,Z1813⟩,⟨(R u53 Z2728 53),Z6250,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z243,Z3880,(R Z7678 u46 46),Z243⟩,⟨Z1123,(R Z5088 u91 91),Z1123,Z1123⟩,⟨Z1977,(R Z5566 u112 112),Z1977,Z1977⟩,⟨(R u57 Z2920 57),(R (R Z6568 u30 30) u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z462,(R Z4693 u120 120),(R Z7836 u64 64),Z462⟩,⟨(R Z1336 u122 122),(R (R (R Z5215 u87 87) u91 91) u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2171,(R Z5739 u120 120),Z2171,Z2171⟩,⟨(R u124 Z3291 124),(R Z6879 u46 46),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u47 Z718 47),(R (R (R Z4805 u78 78) u91 91) u109 109),(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1565,(R Z5306 u87 87),Z1565,Z1565⟩,⟨(R u47 Z2416 47),(R (R Z5849 u112 112) u120 120),(R u47 Z2416 47),(R u47 Z2416 47)⟩,⟨Z3527,(R Z7157 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,(R Z7566 u64 64),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1006 68),(R Z4975 u120 120),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u68 Z1848 68),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z6402,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z303,(R Z4047 u78 78),(R (R Z7729 u46 46) u64 64),Z303⟩,⟨Z1152,Z5137,Z1152,Z1152⟩,⟨(R Z2024 u111 111),Z5657,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u57 Z2954 57),(R Z6650 u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z523,(R Z4745 u78 78),Z523,Z523⟩,⟨(R u32 Z1395 32),(R Z5247 u87 87),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u47 Z2207 47),(R Z5772 u112 112),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨Z3353,Z6976,Z3353,Z3353⟩⟩,⟨⟨(R (R u80 (R Z805 u78 78) 80) u96 96),(R Z4825 u78 78),(R (R u80 (R Z805 u78 78) 80) u96 96),(R (R u80 (R Z805 u78 78) 80) u96 96)⟩,⟨(R (R u32 (R Z1631 u16 16) 32) u64 64),Z5339,(R (R u32 (R Z1631 u16 16) 32) u64 64),(R (R u32 (R Z1631 u16 16) 32) u64 64)⟩,⟨Z2573,Z5966,Z2573,Z2573⟩,⟨Z3569,(R Z7234 u46 46),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3792,(R Z7619 u46 46),(R u68 Z160 68)⟩,⟨(R u117 Z1058 117),(R (R Z5029 u109 109) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1891 53),Z5521,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2784 117),Z6458,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u68 Z361 68),Z4310,(R (R Z7762 u30 30) u64 64),(R u68 Z361 68)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R Z5167 u109 109),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z2060,Z5679,Z2060,Z2060⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),Z6722,(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4766 u78 78),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1476,(R Z5268 u87 87),Z1476,Z1476⟩,⟨(R Z2267 u60 60),(R Z5797 u112 112),(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3415,(R (R Z7033 u46 46) u64 64),Z3415,Z3415⟩⟩,⟨⟨Z859,(R Z4858 u78 78),Z859,Z859⟩,⟨Z1729,(R Z5382 u109 109),Z1729,Z1729⟩,⟨Z2623,Z6050,Z2623,Z2623⟩,⟨Z3613,(R Z7292 u64 64),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3649,(R Z7369 u64 64),(R u1 Z11 1)⟩,⟨Z916,(R (R (R Z4885 u78 78) u112 112) u120 120),Z916,Z916⟩,⟨Z1787,(R (R Z5424 u91 91) u112 112),Z1787,Z1787⟩,⟨(R Z2692 u60 60),Z6162,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R u65 Z206 65),Z3854,Z7661,(R u65 Z206 65)⟩,⟨Z1108,(R (R Z5066 u87 87) u112 112),Z1108,Z1108⟩,⟨Z1964,Z5549,Z1964,Z1964⟩,⟨Z2865,(R Z6538 u30 30),Z2865,Z2865⟩⟩,⟨⟨(R u65 Z428 65),Z4601,(R Z7811 u64 64),(R u65 Z428 65)⟩,⟨(R Z1311 u30 30),(R Z5199 u87 87),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2136,Z5720,Z2136,Z2136⟩,⟨(R Z3205 u122 122),(R (R Z6844 u30 30) u46 46),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨Z639,(R (R Z4791 u78 78) u109 109),Z639,Z639⟩,⟨Z1553,(R (R Z5291 u87 87) u109 109),Z1553,Z1553⟩,⟨(R u47 Z2404 47),(R Z5830 u109 109),(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3488,(R Z7129 u30 30),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3713,(R Z7508 u46 46),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R Z4926 u87 87),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1817,(R Z5462 u91 91),Z1817,Z1817⟩,⟨(R u53 Z2735 53),Z6270,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z251,Z3884,(R Z7688 u30 30),Z251⟩,⟨Z1127,(R (R Z5098 u91 91) u120 120),Z1127,Z1127⟩,⟨Z1984,(R Z5571 u112 112),Z1984,Z1984⟩,⟨(R u57 Z2928 57),(R Z6600 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z482,Z4708,(R (R Z7845 u46 46) u64 64),Z482⟩,⟨(R Z1340 u122 122),(R (R Z5220 u87 87) u91 91),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2180,(R Z5749 u120 120),Z2180,Z2180⟩,⟨Z3321,Z6892,Z3321,Z3321⟩⟩,⟨⟨(R u47 Z723 47),(R (R (R Z4809 u78 78) u91 91) u120 120),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1569,(R Z5316 u91 91),Z1569,Z1569⟩,⟨(R u47 Z2426 47),Z5856,(R u47 Z2426 47),(R u47 Z2426 47)⟩,⟨Z3534,(R Z7166 u64 64),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3762,Z7576,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1013 68),(R Z4995 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1857 68),(R (R Z5488 u91 91) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2752 117),(R Z6412 u30 30),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z322,Z4169,(R Z7736 u30 30),Z322⟩,⟨Z1182,(R Z5144 u120 120),Z1182,Z1182⟩,⟨(R Z2028 u111 111),(R Z5664 u109 109),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u57 Z3011 57),(R Z6670 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z541,(R Z4750 u78 78),Z541,Z541⟩,⟨(R u32 Z1406 32),(R (R Z5251 u87 87) u112 112),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2230,(R Z5779 u120 120),Z2230,Z2230⟩,⟨Z3372,(R Z6988 u46 46),Z3372,Z3372⟩⟩,⟨⟨(R (R (R u80 Z809 80) u96 96) u112 112),(R Z4843 u78 78),(R (R (R u80 Z809 80) u96 96) u112 112),(R (R (R u80 Z809 80) u96 96) u112 112)⟩,⟨Z1680,(R Z5355 u109 109),Z1680,Z1680⟩,⟨Z2582,Z5986,Z2582,Z2582⟩,⟨Z3575,(R Z7244 u46 46),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3800,Z7634,(R u68 Z164 68)⟩,⟨Z1076,(R Z5037 u112 112),Z1076,Z1076⟩,⟨(R u117 Z1909 117),Z5527,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2788 117),Z6474,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u80 (R u68 Z371 68) 80),(R Z4366 u91 91),Z7770,(R u80 (R u68 Z371 68) 80)⟩,⟨Z1235,(R Z5172 u112 112),Z1235,Z1235⟩,⟨(R (R Z2080 u112 112) u120 120),(R Z5685 u109 109),(R (R Z2080 u112 112) u120 120),(R (R Z2080 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z6738 u30 30),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4770 u78 78) u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1485,(R Z5272 u87 87),Z1485,Z1485⟩,⟨(R u124 Z2278 124),(R Z5803 u120 120),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3422,(R Z7064 u46 46),Z3422,Z3422⟩⟩,⟨⟨Z882,(R (R Z4864 u78 78) u120 120),Z882,Z882⟩,⟨Z1737,Z5389,Z1737,Z1737⟩,⟨Z2645,(R Z6062 u30 30),Z2645,Z2645⟩,⟨Z3617,(R Z7328 u46 46),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3674,(R Z7382 u64 64),(R u1 Z15 1)⟩,⟨Z938,(R Z4892 u78 78),Z938,Z938⟩,⟨Z1791,(R Z5430 u91 91),Z1791,Z1791⟩,⟨(R u124 Z2706 124),(R Z6193 u30 30),(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u65 Z214 65),Z3868,(R Z7666 u64 64),(R u65 Z214 65)⟩,⟨Z1115,(R Z5071 u87 87),Z1115,Z1115⟩,⟨Z1969,(R Z5555 u120 120),Z1969,Z1969⟩,⟨Z2882,(R Z6546 u30 30),Z2882,Z2882⟩⟩,⟨⟨Z440,(R Z4647 u109 109),(R Z7819 u46 46),Z440⟩,⟨Z1317,(R Z5206 u87 87),Z1317,Z1317⟩,⟨(R Z2159 u46 46),(R (R Z5725 u109 109) u112 112),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3211,(R Z6855 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4795 u78 78) u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1557 32),(R (R Z5296 u87 87) u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u47 Z2408 47),(R Z5837 u109 109),(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3495,(R Z7135 u30 30),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3729,(R (R Z7527 u30 30) u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z984 4),Z4941,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1827 4),(R (R Z5466 u91 91) u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),Z6354,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z275 u78 78),(R Z3985 u78 78),(R Z7695 u30 30),(R Z275 u78 78)⟩,⟨Z1134,(R Z5108 u112 112),Z1134,Z1134⟩,⟨(R u47 Z1995 47),(R Z5577 u120 120),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u121 Z2941 121),(R Z6614 u46 46),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4733 u78 78),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1349,(R Z5226 u87 87),Z1349,Z1349⟩,⟨(R Z2187 u122 122),(R Z5762 u109 109),(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨Z3331,Z6919,Z3331,Z3331⟩⟩,⟨⟨(R u80 Z734 80),(R Z4815 u78 78),(R u80 Z734 80),(R u80 Z734 80)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R Z5323 u91 91) u120 120),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z5865 u120 120),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3540,(R Z7184 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3778,(R Z7584 u46 46),(R u4 Z149 4)⟩,⟨Z1023,(R Z5005 u112 112),Z1023,Z1023⟩,⟨(R u68 Z1863 68),(R (R Z5495 u91 91) u120 120),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2756 53),Z6426,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z333 u87 87),(R Z4199 u87 87),(R (R Z7744 u30 30) u46 46),(R Z333 u87 87)⟩,⟨(R u32 Z1187 32),(R Z5150 u112 112),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2033,(R Z5668 u120 120),Z2033,Z2033⟩,⟨(R u57 Z3015 57),(R Z6688 u64 64),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4754 u78 78),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5259 u87 87),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R Z2240 u111 111) u123 123),(R Z5785 u120 120),(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,⟨Z3382,(R (R Z7000 u30 30) u64 64),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z817 1),(R Z4849 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R Z5366 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2599,Z6002,Z2599,Z2599⟩,⟨Z3585,(R (R Z7256 u30 30) u64 64),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3823,(R Z7645 u30 30),(R u68 Z170 68)⟩,⟨Z1088,Z5046,Z1088,Z1088⟩,⟨Z1928,Z5533,Z1928,Z1928⟩,⟨(R u53 Z2808 53),(R Z6490 u64 64),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u80 (R u68 Z378 68) 80),(R Z4408 u120 120),Z7785,(R u80 (R u68 Z378 68) 80)⟩,⟨(R u57 Z1248 57),(R Z5179 u120 120),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),(R Z5692 u112 112),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z6796 u30 30),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z599,(R (R (R Z4776 u78 78) u87 87) u109 109),Z599,Z599⟩,⟨Z1498,(R (R Z5277 u87 87) u109 109),Z1498,Z1498⟩,⟨(R u47 Z2308 47),(R Z5812 u120 120),(R u47 Z2308 47),(R u47 Z2308 47)⟩,⟨Z3428,(R Z7091 u46 46),Z3428,Z3428⟩⟩,⟨⟨Z889,(R Z4871 u78 78),Z889,Z889⟩,⟨Z1746,(R Z5396 u109 109),Z1746,Z1746⟩,⟨(R Z2660 u123 123),Z6078,(R Z2660 u123 123),(R Z2660 u123 123)⟩,⟨Z3625,(R Z7339 u46 46),Z3625,Z3625⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R Z7391 u64 64),(R u65 Z21 65)⟩,⟨Z947,(R Z4897 u78 78),Z947,Z947⟩,⟨Z1802,(R Z5452 u91 91),Z1802,Z1802⟩,⟨(R u53 Z2722 53),Z6206,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z228,Z3876,(R Z7672 u64 64),Z228⟩,⟨Z1119,Z5079,Z1119,Z1119⟩,⟨Z1973,(R Z5561 u109 109),Z1973,Z1973⟩,⟨(R u57 Z2914 57),(R Z6561 u30 30),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z453,(R (R Z4660 u112 112) u120 120),(R (R Z7829 u46 46) u64 64),Z453⟩,⟨Z1325,(R (R Z5211 u87 87) u91 91),Z1325,Z1325⟩,⟨Z2164,(R Z5732 u112 112),Z2164,Z2164⟩,⟨(R Z3259 u123 123),(R Z6870 u46 46),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4801 u78 78) u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u32 Z1561 32),(R Z5301 u87 87),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u47 Z2412 47),(R (R Z5843 u112 112) u120 120),(R u47 Z2412 47),(R u47 Z2412 47)⟩,⟨Z3501,(R Z7141 u46 46),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3735,(R Z7556 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4959 u91 91) u112 112),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1834 4),(R (R Z5473 u91 91) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),Z6370,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z280 u78 78),(R Z4008 u78 78),(R Z7704 u64 64),(R Z280 u78 78)⟩,⟨Z1139,Z5113,Z1139,Z1139⟩,⟨Z2010,(R Z5583 u120 120),Z2010,Z2010⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z6630,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z514,(R Z4737 u78 78),Z514,Z514⟩,⟨Z1363,(R Z5230 u87 87),Z1363,Z1363⟩,⟨(R u47 Z2194 47),(R Z5767 u109 109),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z3339,(R Z6967 u46 46),Z3339,Z3339⟩⟩,⟨⟨Z742,(R (R Z4819 u78 78) u112 112),Z742,Z742⟩,⟨(R u32 (R (R Z1627 u16 16) u30 30) 32),(R Z5332 u109 109),(R u32 (R (R Z1627 u16 16) u30 30) 32),(R u32 (R (R Z1627 u16 16) u30 30) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5914 u30 30),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3563,(R Z7223 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3784,(R (R Z7596 u30 30) u64 64),(R u4 Z155 4)⟩,⟨(R u53 Z1038 53),Z5020,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1877 53),(R Z5502 u91 91),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u53 Z2760 53),Z6450,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4233 u87 87),(R (R Z7755 u30 30) u46 46),(R u4 Z341 4)⟩,⟨(R u32 Z1197 32),(R Z5158 u112 112),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2052,(R Z5673 u112 112),Z2052,Z2052⟩,⟨(R u124 Z3097 124),(R (R Z6700 u46 46) u64 64),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4760 u78 78) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1471 u30 30),(R Z5263 u87 87),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2263 u60 60),(R (R Z5792 u109 109) u120 120),(R Z2263 u60 60),(R Z2263 u60 60)⟩,⟨Z3388,(R Z7021 u64 64),Z3388,Z3388⟩⟩,⟨⟨(R u65 Z845 65),(R Z4853 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5374 u109 109),Z1712,Z1712⟩,⟨(R Z2610 u122 122),(R Z6026 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3593,(R Z7274 u46 46),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3829,(R Z7650 u30 30),(R u68 Z174 68)⟩,⟨Z1099,(R Z5057 u87 87),Z1099,Z1099⟩,⟨(R Z1949 u46 46),(R Z5538 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2818 53),(R Z6496 u30 30),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u1 Z392 1),Z4520,(R (R Z7793 u46 46) u64 64),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z5185,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),(R Z5703 u120 120),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R Z3180 u30 30) u64 64),Z6823,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z609,(R (R Z4782 u78 78) u87 87),Z609,Z609⟩,⟨Z1535,(R (R Z5281 u87 87) u120 120),Z1535,Z1535⟩,⟨(R (R Z2395 u109 109) u112 112),(R (R Z5818 u109 109) u112 112),(R (R Z2395 u109 109) u112 112),(R (R Z2395 u109 109) u112 112)⟩,⟨Z3446,Z7109,Z3446,Z3446⟩⟩,⟨⟨Z899,(R (R (R Z4876 u78 78) u109 109) u112 112),Z899,Z899⟩,⟨Z1760,Z5410,Z1760,Z1760⟩,⟨Z2666,(R Z6100 u64 64),Z2666,Z2666⟩,⟨Z3635,(R Z7352 u64 64),Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3644,(R (R Z7361 u30 30) u64 64),(R u1 Z8 1)⟩,⟨Z913,(R (R Z4882 u78 78) u109 109),Z913,Z913⟩,⟨Z1765,(R Z5420 u91 91),Z1765,Z1765⟩,⟨Z2673,(R Z6130 u30 30),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z186 1),Z3837,Z7658,(R u1 Z186 1)⟩,⟨Z1104,(R Z5063 u87 87),Z1104,Z1104⟩,⟨Z1961,Z5545,Z1961,Z1961⟩,⟨(R u117 Z2844 117),(R Z6533 u30 30),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u65 Z422 65),Z4585,Z7806,(R u65 Z422 65)⟩,⟨Z1302,(R Z5194 u87 87),Z1302,Z1302⟩,⟨(R u121 Z2119 121),(R Z5717 u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3199,(R Z6839 u30 30),Z3199,Z3199⟩⟩,⟨⟨Z621,(R Z4788 u78 78),Z621,Z621⟩,⟨(R (R Z1550 u78 78) u96 96),(R (R Z5287 u87 87) u109 109),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R (R Z2400 u78 78) u112 112),(R Z5826 u109 109),(R (R Z2400 u78 78) u112 112),(R (R Z2400 u78 78) u112 112)⟩,⟨Z3458,(R Z7124 u46 46),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3707,(R Z7500 u64 64),(R u65 Z29 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z4914 u112 112),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1814,(R Z5458 u91 91),Z1814,Z1814⟩,⟨(R u53 Z2729 53),(R Z6253 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z248,Z3881,(R Z7681 u64 64),Z248⟩,⟨Z1124,(R Z5091 u91 91),Z1124,Z1124⟩,⟨(R u47 Z1979 47),(R Z5567 u112 112),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u57 Z2921 57),Z6570,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z464,Z4701,(R (R Z7839 u46 46) u64 64),Z464⟩,⟨(R Z1337 u122 122),(R (R Z5216 u87 87) u91 91),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2173,(R Z5743 u120 120),Z2173,Z2173⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R Z6880 u46 46) u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z719,(R (R (R Z4806 u78 78) u91 91) u112 112),Z719,Z719⟩,⟨Z1566,(R (R Z5308 u87 87) u120 120),Z1566,Z1566⟩,⟨(R u47 Z2417 47),(R Z5852 u112 112),(R u47 Z2417 47),(R u47 Z2417 47)⟩,⟨Z3528,(R Z7159 u46 46),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3750,(R Z7568 u30 30),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1008 68),Z4978,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1851 68),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),Z6406,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z304,(R Z4048 u78 78),(R Z7732 u64 64),Z304⟩,⟨Z1153,(R Z5140 u109 109),Z1153,Z1153⟩,⟨(R Z2025 u111 111),Z5658,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u57 Z2955 57),(R Z6652 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z526,(R Z4746 u78 78),Z526,Z526⟩,⟨Z1396,(R Z5248 u87 87),Z1396,Z1396⟩,⟨Z2217,(R Z5773 u112 112),Z2217,Z2217⟩,⟨Z3355,(R Z6978 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R (R u80 (R Z806 u78 78) 80) u112 112),(R Z4838 u78 78),(R (R u80 (R Z806 u78 78) 80) u112 112),(R (R u80 (R Z806 u78 78) 80) u112 112)⟩,⟨(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),Z5352,(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u16 16) u30 30) 32) u64 64)⟩,⟨Z2575,Z5974,Z2575,Z2575⟩,⟨Z3570,(R Z7237 u64 64),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3793,(R Z7622 u64 64),(R u68 Z161 68)⟩,⟨(R u117 Z1059 117),(R (R Z5032 u109 109) u120 120),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1900 117),Z5522,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2785 117),Z6462,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u80 (R u68 Z365 68) 80),(R Z4349 u91 91),(R (R Z7764 u30 30) u46 46),(R u80 (R u68 Z365 68) 80)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R Z5168 u109 109) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R (R Z2077 u112 112) u120 120),(R (R Z5680 u109 109) u112 112),(R (R Z2077 u112 112) u120 120),(R (R Z2077 u112 112) u120 120)⟩,⟨(R u124 (R (R Z3102 u122 122) u123 123) 124),(R Z6727 u46 46),(R u124 (R (R Z3102 u122 122) u123 123) 124),(R u124 (R (R Z3102 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4767 u78 78),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1478,(R (R Z5269 u87 87) u109 109),Z1478,Z1478⟩,⟨(R Z2268 u60 60),(R (R Z5798 u112 112) u120 120),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3417,(R Z7036 u64 64),Z3417,Z3417⟩⟩,⟨⟨Z864,(R (R Z4860 u78 78) u109 109),Z864,Z864⟩,⟨Z1734,(R Z5383 u112 112),Z1734,Z1734⟩,⟨Z2634,Z6054,Z2634,Z2634⟩,⟨Z3614,(R Z7310 u30 30),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R Z7373 u46 46),(R u1 Z12 1)⟩,⟨Z917,(R (R Z4887 u78 78) u112 112),Z917,Z917⟩,⟨Z1788,(R Z5425 u91 91),Z1788,Z1788⟩,⟨(R u124 Z2694 124),Z6170,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R u65 Z207 65),Z3856,Z7662,(R u65 Z207 65)⟩,⟨Z1110,(R Z5067 u87 87),Z1110,Z1110⟩,⟨Z1965,Z5550,Z1965,Z1965⟩,⟨Z2878,(R Z6540 u30 30),Z2878,Z2878⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4624 u109 109) u112 112),(R Z7813 u46 46),(R u65 Z430 65)⟩,⟨(R Z1313 u30 30),(R (R Z5200 u87 87) u109 109),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2151,(R Z5721 u120 120),Z2151,Z2151⟩,⟨(R Z3206 u122 122),(R (R Z6847 u30 30) u64 64),(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R Z4792 u78 78) u112 112),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u32 Z1554 32),(R (R Z5292 u87 87) u112 112),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u47 Z2405 47),(R Z5831 u109 109),(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3489,(R Z7131 u30 30),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3725,(R Z7511 u64 64),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R (R Z4929 u87 87) u109 109),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1818,(R Z5463 u91 91),Z1818,Z1818⟩,⟨(R u53 Z2736 53),Z6274,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z254,Z3885,(R Z7691 u30 30),Z254⟩,⟨Z1128,(R Z5100 u91 91),Z1128,Z1128⟩,⟨(R u47 Z1985 47),Z5572,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u57 Z2929 57),Z6602,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4713 u120 120),(R (R Z7851 u46 46) u64 64),(R Z487 u78 78)⟩,⟨Z1346,(R (R Z5221 u87 87) u91 91),Z1346,Z1346⟩,⟨(R Z2183 u122 122),(R Z5754 u112 112),(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3323,(R Z6897 u46 46),Z3323,Z3323⟩⟩,⟨⟨(R u47 Z724 47),(R (R Z4811 u78 78) u91 91),(R u47 Z724 47),(R u47 Z724 47)⟩,⟨Z1571,(R (R Z5319 u91 91) u109 109),Z1571,Z1571⟩,⟨(R u47 Z2459 47),(R Z5858 u120 120),(R u47 Z2459 47),(R u47 Z2459 47)⟩,⟨Z3536,(R Z7168 u46 46),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3763,(R Z7577 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1015 68),Z5001,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1859 68),(R (R (R Z5490 u91 91) u112 112) u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2753,Z6414,Z2753,Z2753⟩⟩,⟨⟨(R Z328 u87 87),(R (R Z4194 u87 87) u91 91),(R (R Z7737 u30 30) u46 46),(R Z328 u87 87)⟩,⟨Z1183,Z5146,Z1183,Z1183⟩,⟨(R Z2029 u111 111),(R Z5665 u112 112),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u57 Z3012 57),(R Z6672 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4751 u78 78) u87 87),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1418 u60 60),(R Z5253 u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R (R Z2236 u111 111) u123 123),Z5781,(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,⟨Z3373,(R Z6992 u30 30),Z3373,Z3373⟩⟩,⟨⟨(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R Z4844 u78 78),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z810 u78 78) 80) u96 96) u112 112)⟩,⟨(R u65 Z1689 65),(R Z5356 u112 112),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2583,(R Z5989 u30 30),Z2583,Z2583⟩,⟨Z3577,(R Z7248 u30 30),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3801,(R Z7642 u64 64),(R u68 Z165 68)⟩,⟨Z1077,(R (R Z5038 u112 112) u120 120),Z1077,Z1077⟩,⟨(R u117 Z1913 117),(R Z5528 u120 120),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2789 117),(R Z6478 u46 46),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4367 u91 91),(R Z7781 u64 64),(R u68 Z372 68)⟩,⟨(R u57 Z1239 57),(R (R Z5174 u112 112) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2081 u112 112) u120 120),(R Z5686 u109 109),(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6747 u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u80 (R u68 Z589 68) 80),(R (R Z4773 u78 78) u87 87),(R u80 (R u68 Z589 68) 80),(R u80 (R u68 Z589 68) 80)⟩,⟨Z1495,(R (R Z5273 u87 87) u120 120),Z1495,Z1495⟩,⟨(R u124 Z2282 124),Z5806,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3424,(R Z7067 u64 64),Z3424,Z3424⟩⟩,⟨⟨Z885,(R Z4867 u78 78),Z885,Z885⟩,⟨Z1738,(R (R Z5390 u109 109) u112 112),Z1738,Z1738⟩,⟨Z2646,Z6066,Z2646,Z2646⟩,⟨Z3619,(R Z7331 u64 64),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,(R Z7384 u46 46),(R u1 Z17 1)⟩,⟨Z940,(R Z4893 u78 78),Z940,Z940⟩,⟨Z1796,(R Z5444 u91 91),Z1796,Z1796⟩,⟨(R u124 Z2707 124),(R Z6194 u30 30),(R u124 Z2707 124),(R u124 Z2707 124)⟩⟩,⟨⟨(R u65 Z218 65),Z3873,Z7667,(R u65 Z218 65)⟩,⟨Z1116,(R Z5072 u87 87),Z1116,Z1116⟩,⟨Z1970,Z5557,Z1970,Z1970⟩,⟨(R Z2883 u64 64),(R Z6549 u30 30),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z446,(R Z4653 u112 112),Z7821,Z446⟩,⟨Z1319,(R Z5207 u87 87),Z1319,Z1319⟩,⟨(R Z2161 u46 46),(R (R Z5728 u109 109) u120 120),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3233 u64 64),(R Z6859 u46 46),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z657,(R Z4797 u78 78),Z657,Z657⟩,⟨(R u32 Z1558 32),(R (R Z5297 u87 87) u112 112),(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u47 Z2409 47),(R (R Z5839 u112 112) u120 120),(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3496,(R (R Z7136 u30 30) u64 64),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3730,(R Z7529 u30 30),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z986 4),(R Z4945 u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1828 4),(R (R Z5469 u91 91) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z6358,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z276 u78 78),(R Z3987 u78 78),(R (R Z7696 u30 30) u64 64),(R Z276 u78 78)⟩,⟨Z1135,Z5109,Z1135,Z1135⟩,⟨Z2004,Z5579,Z2004,Z2004⟩,⟨(R u121 Z2942 121),Z6622,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z492 u78 78),(R (R Z4734 u78 78) u87 87),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1352,(R (R Z5227 u87 87) u109 109),Z1352,Z1352⟩,⟨(R Z2188 u122 122),(R Z5763 u109 109),(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3333,Z6923,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z736 80),(R Z4816 u78 78),(R u80 Z736 80),(R u80 Z736 80)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5325 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5868,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3545,(R Z7187 u64 64),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3780,(R Z7588 u30 30),(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),(R Z5013 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1864 68),(R Z5498 u91 91),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2757 53),(R Z6434 u46 46),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z334,(R Z4200 u87 87),(R (R Z7747 u30 30) u64 64),Z334⟩,⟨(R u32 Z1190 32),(R Z5153 u120 120),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2038,Z5670,Z2038,Z2038⟩,⟨(R Z3024 u60 60),(R Z6694 u46 46),(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4756 u78 78),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1447,(R (R Z5260 u87 87) u109 109),Z1447,Z1447⟩,⟨(R (R Z2241 u111 111) u123 123),Z5788,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,⟨Z3384,(R Z7005 u46 46),Z3384,Z3384⟩⟩,⟨⟨Z833,(R Z4850 u78 78),Z833,Z833⟩,⟨(R u65 Z1700 65),(R Z5369 u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2602,Z6006,Z2602,Z2602⟩,⟨Z3586,Z7259,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3826,(R Z7646 u30 30),(R u68 Z171 68)⟩,⟨Z1095,(R Z5052 u120 120),Z1095,Z1095⟩,⟨Z1937,(R Z5534 u109 109),Z1937,Z1937⟩,⟨(R u53 Z2809 53),(R Z6492 u64 64),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z379 68),Z4493,(R Z7786 u64 64),(R u68 Z379 68)⟩,⟨(R u57 Z1250 57),Z5181,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2089 57),Z5696,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6809,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z602,(R (R (R Z4777 u78 78) u87 87) u112 112),Z602,Z602⟩,⟨Z1499,(R (R Z5278 u87 87) u112 112),Z1499,Z1499⟩,⟨(R u47 Z2310 47),(R Z5813 u120 120),(R u47 Z2310 47),(R u47 Z2310 47)⟩,⟨Z3430,Z7098,Z3430,Z3430⟩⟩,⟨⟨Z890,(R (R Z4872 u78 78) u120 120),Z890,Z890⟩,⟨Z1749,(R (R Z5399 u112 112) u120 120),Z1749,Z1749⟩,⟨(R Z2661 u123 123),(R Z6086 u46 46),(R Z2661 u123 123),(R Z2661 u123 123)⟩,⟨Z3629,(R Z7342 u64 64),Z3629,Z3629⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3690,(R Z7393 u46 46),(R u65 Z24 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R Z4899 u78 78) u120 120),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1803,(R Z5453 u91 91),Z1803,Z1803⟩,⟨(R u53 Z2724 53),Z6214,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z230,Z3877,(R Z7674 u46 46),Z230⟩,⟨Z1120,(R Z5080 u109 109),Z1120,Z1120⟩,⟨Z1974,(R (R Z5562 u109 109) u120 120),Z1974,Z1974⟩,⟨(R u57 Z2916 57),(R Z6562 u30 30),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z456,(R Z4671 u112 112),(R Z7832 u64 64),Z456⟩,⟨Z1326,(R (R Z5212 u87 87) u91 91),Z1326,Z1326⟩,⟨Z2166,(R (R Z5734 u112 112) u120 120),Z2166,Z2166⟩,⟨(R (R Z3260 u111 111) u123 123),(R Z6873 u64 64),(R (R Z3260 u111 111) u123 123),(R (R Z3260 u111 111) u123 123)⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R (R Z4802 u78 78) u91 91),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u32 Z1562 32),(R Z5302 u87 87),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u47 Z2413 47),(R Z5845 u112 112),(R u47 Z2413 47),(R u47 Z2413 47)⟩,⟨Z3503,(R Z7144 u64 64),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3737,(R Z7560 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z999 68),(R Z4964 u91 91),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1836 4),(R (R Z5474 u91 91) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z6386 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z281,(R (R Z4024 u78 78) u112 112),(R Z7719 u46 46),Z281⟩,⟨Z1146,Z5128,Z1146,Z1146⟩,⟨Z2013,Z5586,Z2013,Z2013⟩,⟨(R u57 Z2951 57),Z6634,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z515,(R Z4740 u78 78),Z515,Z515⟩,⟨Z1364,(R (R Z5231 u87 87) u120 120),Z1364,Z1364⟩,⟨(R u47 Z2195 47),(R Z5768 u112 112),(R u47 Z2195 47),(R u47 Z2195 47)⟩,⟨Z3341,(R Z6970 u64 64),Z3341,Z3341⟩⟩,⟨⟨Z743,(R Z4820 u78 78),Z743,Z743⟩,⟨(R (R u32 (R Z1628 u30 30) 32) u64 64),(R Z5333 u112 112),(R (R u32 (R Z1628 u30 30) 32) u64 64),(R (R u32 (R Z1628 u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5923,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3564,(R Z7228 u30 30),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3786,Z7599,(R u4 Z156 4)⟩,⟨(R u53 Z1041 53),(R Z5021 u109 109),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u53 Z1879 53),(R (R Z5504 u91 91) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),(R Z6453 u30 30),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4250 u87 87),(R Z7757 u30 30),(R u4 Z346 4)⟩,⟨(R u32 Z1202 32),Z5164,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2053,Z5675,Z2053,Z2053⟩,⟨(R u124 Z3098 124),(R Z6710 u64 64),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4761 u78 78) u112 112),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1472 u30 30),(R (R Z5264 u87 87) u120 120),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2264,(R Z5794 u109 109),Z2264,Z2264⟩,⟨Z3390,(R Z7023 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R u65 Z849 65),(R Z4854 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,(R Z5375 u112 112),Z1718,Z1718⟩,⟨(R Z2611 u122 122),Z6030,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3594,(R Z7279 u46 46),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z175,Z3830,(R (R Z7651 u30 30) u64 64),Z175⟩,⟨(R Z1100 u30 30),(R (R Z5058 u87 87) u91 91),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1954,Z5540,Z1954,Z1954⟩,⟨(R u53 Z2819 53),Z6498,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4533,(R Z7796 u64 64),(R u1 Z398 1)⟩,⟨(R u121 Z1279 121),Z5186,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u57 Z2097 57),(R Z5704 u120 120),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6825 u46 46),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z615,(R (R Z4783 u78 78) u87 87),Z615,Z615⟩,⟨Z1544,(R Z5283 u87 87),Z1544,Z1544⟩,⟨(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z5819 u109 109) u112 112) u120 120),(R (R (R Z2396 u78 78) u109 109) u112 112),(R (R (R Z2396 u78 78) u109 109) u112 112)⟩,⟨Z3451,Z7112,Z3451,Z3451⟩⟩,⟨⟨Z901,(R (R Z4877 u78 78) u109 109),Z901,Z901⟩,⟨Z1761,Z5411,Z1761,Z1761⟩,⟨Z2667,Z6118,Z2667,Z2667⟩,⟨Z3637,(R Z7353 u30 30),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3645,Z7364,(R u1 Z9 1)⟩,⟨Z914,(R (R Z4883 u78 78) u112 112),Z914,Z914⟩,⟨Z1773,(R Z5421 u91 91),Z1773,Z1773⟩,⟨Z2678,Z6138,Z2678,Z2678⟩⟩,⟨⟨(R u1 Z192 1),Z3840,(R Z7659 u64 64),(R u1 Z192 1)⟩,⟨Z1105,(R Z5064 u87 87),Z1105,Z1105⟩,⟨Z1962,Z5546,Z1962,Z1962⟩,⟨(R u117 Z2846 117),(R Z6534 u30 30),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u65 Z424 65),Z4587,(R Z7807 u64 64),(R u65 Z424 65)⟩,⟨(R Z1309 u30 30),(R Z5197 u87 87),(R Z1309 u30 30),(R Z1309 u30 30)⟩,⟨(R u121 Z2123 121),(R Z5718 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3200,(R Z6842 u30 30),Z3200,Z3200⟩⟩,⟨⟨Z624,(R Z4789 u78 78),Z624,Z624⟩,⟨(R Z1551 u78 78),(R (R (R Z5288 u87 87) u109 109) u120 120),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u47 Z2402 47),(R Z5827 u109 109),(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨Z3477,(R Z7127 u64 64),Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3710,(R Z7502 u30 30),(R u65 Z30 65)⟩,⟨Z970,Z4920,Z970,Z970⟩,⟨Z1815,(R Z5459 u91 91),Z1815,Z1815⟩,⟨(R u53 Z2731 53),Z6262,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z249,Z3882,(R (R Z7684 u46 46) u64 64),Z249⟩,⟨Z1125,(R (R Z5094 u91 91) u109 109),Z1125,Z1125⟩,⟨Z1981,(R (R Z5568 u112 112) u120 120),Z1981,Z1981⟩,⟨(R u57 Z2922 57),(R Z6586 u46 46),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z466,Z4705,(R Z7842 u64 64),Z466⟩,⟨(R Z1338 u122 122),(R (R Z5217 u87 87) u91 91),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2175,Z5745,Z2175,Z2175⟩,⟨Z3317,(R Z6883 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u47 Z720 47),(R (R Z4807 u78 78) u91 91),(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1567,(R (R Z5309 u87 87) u120 120),Z1567,Z1567⟩,⟨(R u47 Z2418 47),(R Z5853 u120 120),(R u47 Z2418 47),(R u47 Z2418 47)⟩,⟨Z3530,(R Z7162 u64 64),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3756,Z7569,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1010 68),Z4992,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1853 68),(R (R Z5486 u91 91) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R Z6409 u30 30),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z306,Z4101,(R Z7733 u30 30),Z306⟩,⟨Z1154,(R Z5141 u112 112),Z1154,Z1154⟩,⟨Z2026,(R Z5659 u120 120),Z2026,Z2026⟩,⟨(R u57 Z2956 57),(R Z6658 u46 46),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z532,(R (R Z4747 u78 78) u120 120),Z532,Z532⟩,⟨(R u32 Z1399 32),(R Z5249 u87 87),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2219,(R Z5775 u120 120),Z2219,Z2219⟩,⟨Z3357,Z6980,Z3357,Z3357⟩⟩,⟨⟨(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112),(R Z4839 u78 78),(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z807 u78 78) 80) u96 96) u112 112)⟩,⟨Z1659,Z5353,Z1659,Z1659⟩,⟨Z2576,Z5978,Z2576,Z2576⟩,⟨Z3572,(R Z7238 u30 30),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3795,(R (R Z7629 u46 46) u64 64),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R Z5035 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1903 117),Z5523,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2786 117),Z6466,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4356 u91 91) u120 120),(R (R (R Z7765 u30 30) u46 46) u64 64),(R u68 Z366 68)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R Z5170 u109 109),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R Z2078 u112 112),(R Z5682 u109 109),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z6730 u64 64),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R u80 (R u68 Z583 68) 80),(R (R Z4768 u78 78) u87 87),(R u80 (R u68 Z583 68) 80),(R u80 (R u68 Z583 68) 80)⟩,⟨Z1479,(R (R Z5270 u87 87) u112 112),Z1479,Z1479⟩,⟨(R u124 Z2271 124),(R Z5800 u112 112),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3418,(R Z7049 u46 46),Z3418,Z3418⟩⟩,⟨⟨Z873,(R (R Z4861 u78 78) u112 112),Z873,Z873⟩,⟨Z1735,(R Z5386 u120 120),Z1735,Z1735⟩,⟨Z2635,Z6058,Z2635,Z2635⟩,⟨Z3615,(R Z7316 u46 46),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3671,(R Z7376 u64 64),(R u1 Z13 1)⟩,⟨Z926,(R (R Z4888 u78 78) u112 112),Z926,Z926⟩,⟨Z1789,(R (R Z5427 u91 91) u120 120),Z1789,Z1789⟩,⟨(R u124 Z2700 124),Z6186,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u65 Z208 65),Z3861,(R Z7663 u46 46),(R u65 Z208 65)⟩,⟨Z1113,(R Z5068 u87 87),Z1113,Z1113⟩,⟨Z1966,(R Z5551 u109 109),Z1966,Z1966⟩,⟨(R Z2880 u64 64),(R Z6541 u30 30),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4629 u109 109),(R (R Z7814 u46 46) u64 64),(R u65 Z431 65)⟩,⟨Z1315,(R Z5203 u87 87),Z1315,Z1315⟩,⟨(R Z2157 u46 46),Z5723,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R Z3207 u122 122),Z6850,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4793 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u32 Z1555 32),(R (R Z5293 u87 87) u112 112),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u47 Z2406 47),(R (R Z5833 u109 109) u120 120),(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3491,(R Z7132 u30 30),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3726,(R Z7522 u30 30),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),(R (R Z4930 u87 87) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u4 Z1822 4),(R Z5464 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),(R Z6278 u46 46),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z264,Z3886,(R Z7692 u30 30),Z264⟩,⟨Z1130,(R Z5101 u91 91),Z1130,Z1130⟩,⟨(R u47 Z1986 47),(R Z5573 u120 120),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u121 Z2939 121),Z6606,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4715 u120 120),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1347,(R Z5223 u87 87),Z1347,Z1347⟩,⟨(R Z2185 u122 122),Z5760,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨Z3325,(R Z6900 u64 64),Z3325,Z3325⟩⟩,⟨⟨(R u80 Z732 80),(R (R Z4812 u78 78) u91 91),(R u80 Z732 80),(R u80 Z732 80)⟩,⟨Z1595,(R (R Z5320 u91 91) u112 112),Z1595,Z1595⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z5859 u120 120),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,⟨Z3538,(R (R Z7169 u46 46) u64 64),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3775,(R Z7578 u30 30),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1016 68),Z5002,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1860 68),(R (R Z5492 u91 91) u112 112),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2754 53),Z6418,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z329,(R (R Z4196 u87 87) u91 91),(R Z7739 u30 30),Z329⟩,⟨(R u32 Z1184 32),Z5147,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2030,Z5666,Z2030,Z2030⟩,⟨(R u57 Z3013 57),(R Z6674 u46 46),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4752 u78 78),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u124 Z1435 124),(R (R Z5254 u87 87) u120 120),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R Z2238 u111 111) u123 123),Z5782,(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,⟨Z3375,(R Z6995 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z811,(R (R Z4845 u78 78) u120 120),Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5359 u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2585,(R Z5990 u30 30),Z2585,Z2585⟩,⟨Z3579,(R Z7251 u30 30),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3803,(R Z7643 u30 30),(R u68 Z168 68)⟩,⟨Z1079,(R Z5040 u112 112),Z1079,Z1079⟩,⟨(R Z1919 u109 109),Z5530,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2806,Z6486,Z2806,Z2806⟩⟩,⟨⟨(R u68 Z373 68),(R Z4368 u91 91),Z7782,(R u68 Z373 68)⟩,⟨(R u57 Z1242 57),(R Z5176 u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2082 u112 112) u120 120),(R Z5687 u112 112),(R (R Z2082 u112 112) u120 120),(R (R Z2082 u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6763 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u80 (R u68 Z590 68) 80),(R (R Z4774 u78 78) u87 87),(R u80 (R u68 Z590 68) 80),(R u80 (R u68 Z590 68) 80)⟩,⟨Z1496,(R Z5275 u87 87),Z1496,Z1496⟩,⟨(R u124 Z2284 124),(R Z5807 u120 120),(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3425,(R Z7085 u30 30),Z3425,Z3425⟩⟩,⟨⟨Z887,(R (R Z4868 u78 78) u109 109),Z887,Z887⟩,⟨Z1743,(R (R Z5393 u109 109) u120 120),Z1743,Z1743⟩,⟨Z2649,Z6070,Z2649,Z2649⟩,⟨Z3620,(R Z7333 u30 30),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R Z7387 u64 64),(R u1 Z18 1)⟩,⟨Z941,(R (R Z4894 u78 78) u120 120),Z941,Z941⟩,⟨Z1797,(R Z5445 u91 91),Z1797,Z1797⟩,⟨(R Z2715 u120 120),Z6198,(R Z2715 u120 120),(R Z2715 u120 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3874,(R Z7669 u46 46),(R u65 Z219 65)⟩,⟨Z1117,Z5076,Z1117,Z1117⟩,⟨Z1971,Z5558,Z1971,Z1971⟩,⟨(R Z2884 u64 64),(R Z6552 u30 30),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z450,(R (R Z4657 u112 112) u120 120),(R Z7822 u64 64),Z450⟩,⟨Z1320,(R (R Z5208 u87 87) u91 91),Z1320,Z1320⟩,⟨(R Z2162 u46 46),(R Z5730 u109 109),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3246,(R Z6865 u46 46),Z3246,Z3246⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4798 u78 78),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u32 Z1559 32),(R Z5298 u87 87),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u47 Z2410 47),(R Z5841 u112 112),(R u47 Z2410 47),(R u47 Z2410 47)⟩,⟨Z3498,Z7139,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3732,(R (R Z7530 u30 30) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z987 4),Z4951,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1831 4),(R Z5471 u91 91),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R Z6361 u30 30),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z277,(R Z3996 u78 78),Z7699,Z277⟩,⟨Z1136,Z5110,Z1136,Z1136⟩,⟨Z2007,Z5580,Z2007,Z2007⟩,⟨(R u121 Z2943 121),(R Z6626 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z493,(R Z4735 u78 78),Z493,Z493⟩,⟨Z1358,(R (R Z5228 u87 87) u112 112),Z1358,Z1358⟩,⟨Z2189,(R (R Z5764 u109 109) u120 120),Z2189,Z2189⟩,⟨Z3335,(R Z6928 u46 46),Z3335,Z3335⟩⟩,⟨⟨(R u80 Z737 80),(R Z4817 u78 78),(R u80 Z737 80),(R u80 Z737 80)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R Z5326 u91 91),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5871 u120 120),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3547,(R Z7217 u30 30),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3782,(R (R Z7593 u30 30) u46 46),(R u4 Z153 4)⟩,⟨(R u53 Z1030 53),(R Z5014 u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1871,(R (R Z5499 u91 91) u120 120),Z1871,Z1871⟩,⟨(R u53 Z2758 53),(R Z6446 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4220 u87 87),(R Z7748 u30 30),(R u4 Z335 4)⟩,⟨(R u32 Z1191 32),Z5156,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2042,Z5671,Z2042,Z2042⟩,⟨(R u124 Z3095 124),(R (R Z6697 u46 46) u64 64),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4757 u78 78),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1469 u30 30),(R (R Z5261 u87 87) u112 112),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2242,(R (R Z5789 u109 109) u112 112),Z2242,Z2242⟩,⟨Z3385,(R Z7008 u64 64),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4851 u78 78) u109 109),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5371,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2607 u122 122),Z6010,(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3589,(R Z7261 u46 46),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3827,(R Z7647 u30 30),(R u68 Z172 68)⟩,⟨(R Z1097 u30 30),(R Z5053 u120 120),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z1945 u46 46),(R Z5535 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2810 53),(R Z6493 u30 30),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z387,Z4509,(R Z7787 u46 46),Z387⟩,⟨(R u121 Z1268 121),Z5182,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2091 57),Z5700,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3158,(R Z6819 u30 30),Z3158,Z3158⟩⟩,⟨⟨Z603,(R (R Z4779 u78 78) u87 87),Z603,Z603⟩,⟨Z1531,(R Z5279 u87 87),Z1531,Z1531⟩,⟨(R Z2320 u46 46),Z5816,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3441,(R Z7106 u64 64),Z3441,Z3441⟩⟩,⟨⟨Z895,(R Z4874 u78 78),Z895,Z895⟩,⟨Z1750,(R Z5402 u112 112),Z1750,Z1750⟩,⟨(R Z2663 u123 123),Z6094,(R Z2663 u123 123),(R Z2663 u123 123)⟩,⟨Z3632,(R Z7343 u30 30),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3691,(R (R Z7394 u46 46) u64 64),(R u65 Z25 65)⟩,⟨(R Z966 u87 87),(R (R Z4900 u78 78) u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1805,(R Z5455 u91 91),Z1805,Z1805⟩,⟨(R u53 Z2725 53),(R Z6218 u46 46),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z237,Z3878,Z7676,Z237⟩,⟨Z1121,(R Z5084 u120 120),Z1121,Z1121⟩,⟨Z1975,(R Z5564 u109 109),Z1975,Z1975⟩,⟨(R u57 Z2917 57),(R (R Z6565 u30 30) u64 64),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z459,(R Z4672 u112 112),(R Z7833 u46 46),Z459⟩,⟨Z1328,(R (R Z5213 u87 87) u91 91),Z1328,Z1328⟩,⟨Z2167,(R Z5736 u112 112),Z2167,Z2167⟩,⟨(R Z3261 u111 111),(R Z6874 u46 46),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z705,(R (R Z4803 u78 78) u91 91),Z705,Z705⟩,⟨(R u32 Z1563 32),(R (R Z5303 u87 87) u120 120),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u47 Z2414 47),(R Z5846 u112 112),(R u47 Z2414 47),(R u47 Z2414 47)⟩,⟨Z3505,(R Z7148 u46 46),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3738,(R Z7562 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1002 68),(R Z4965 u91 91),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1837 4),(R (R Z5477 u91 91) u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),Z6394,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z290,(R Z4029 u78 78),(R Z7722 u64 64),Z290⟩,⟨Z1150,Z5129,Z1150,Z1150⟩,⟨Z2016,Z5653,Z2016,Z2016⟩,⟨(R u57 Z2952 57),(R Z6638 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z517,(R (R Z4743 u78 78) u109 109),Z517,Z517⟩,⟨Z1367,(R Z5233 u87 87),Z1367,Z1367⟩,⟨(R u47 Z2196 47),(R Z5769 u112 112),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨Z3351,(R Z6972 u30 30),Z3351,Z3351⟩⟩,⟨⟨Z748,(R (R Z4822 u78 78) u120 120),Z748,Z748⟩,⟨(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),Z5335,(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1629 u16 16) u30 30) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5954,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3566,Z7229,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3787,(R Z7601 u46 46),(R u4 Z157 4)⟩,⟨(R u53 Z1043 53),(R Z5022 u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u53 Z1885 53),(R (R Z5505 u91 91) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2762 53),(R Z6454 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4252 u87 87),(R (R Z7758 u30 30) u64 64),(R u4 Z347 4)⟩,⟨Z1205,(R (R Z5165 u109 109) u112 112),Z1205,Z1205⟩,⟨Z2055,(R Z5676 u120 120),Z2055,Z2055⟩,⟨(R u124 (R (R Z3099 u122 122) u123 123) 124),Z6718,(R u124 (R (R Z3099 u122 122) u123 123) 124),(R u124 (R (R Z3099 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4763 u78 78),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1473,(R Z5266 u87 87),Z1473,Z1473⟩,⟨(R Z2265 u60 60),(R Z5795 u109 109),(R Z2265 u60 60),(R Z2265 u60 60)⟩,⟨Z3412,(R Z7026 u64 64),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4855 u78 78) u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1720,(R Z5378 u120 120),Z1720,Z1720⟩,⟨Z2613,Z6034,Z2613,Z2613⟩,⟨Z3595,(R Z7282 u64 64),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3832,Z7654,(R u1 Z176 1)⟩,⟨(R Z1101 u30 30),(R Z5059 u87 87),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1955,Z5541,Z1955,Z1955⟩,⟨(R u53 Z2821 53),Z6502,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4564 u112 112),(R Z7799 u46 46),(R u65 Z415 65)⟩,⟨(R u121 Z1280 121),(R Z5188 u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2100 57),(R Z5709 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6828 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z618,(R (R Z4784 u78 78) u91 91),Z618,Z618⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z5284 u87 87),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R Z5821 u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3454,(R Z7114 u46 46),Z3454,Z3454⟩⟩,⟨⟨Z903,(R (R Z4878 u78 78) u109 109),Z903,Z903⟩,⟨Z1762,(R Z5413 u120 120),Z1762,Z1762⟩,⟨Z2669,Z6121,Z2669,Z2669⟩,⟨Z3639,(R Z7356 u30 30),Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3647,(R Z7366 u46 46),(R u1 Z10 1)⟩,⟨Z915,(R (R Z4884 u78 78) u112 112),Z915,Z915⟩,⟨Z1782,(R (R Z5423 u91 91) u109 109),Z1782,Z1782⟩,⟨(R Z2690 u60 60),(R Z6154 u46 46),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u65 Z202 65),Z3841,Z7660,(R u65 Z202 65)⟩,⟨Z1107,(R (R Z5065 u87 87) u109 109),Z1107,Z1107⟩,⟨Z1963,(R Z5547 u120 120),Z1963,Z1963⟩,⟨(R (R Z2857 u87 87) u120 120),(R Z6537 u30 30),(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4596 u112 112),Z7810,(R u65 Z427 65)⟩,⟨(R Z1310 u30 30),(R Z5198 u87 87),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u121 Z2125 121),Z5719,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3204,(R Z6843 u30 30),Z3204,Z3204⟩⟩,⟨⟨Z637,(R Z4790 u78 78),Z637,Z637⟩,⟨(R (R Z1552 u78 78) u96 96),(R (R Z5290 u87 87) u109 109),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u47 Z2403 47),(R (R Z5828 u109 109) u120 120),(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨Z3481,(R Z7128 u30 30),Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3712,Z7503,(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R (R Z4922 u87 87) u91 91),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1816,(R (R Z5460 u91 91) u120 120),Z1816,Z1816⟩,⟨(R u53 Z2732 53),Z6266,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z250,Z3883,(R Z7687 u64 64),Z250⟩,⟨Z1126,(R (R Z5095 u91 91) u112 112),Z1126,Z1126⟩,⟨(R u47 Z1982 47),(R Z5570 u112 112),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u57 Z2927 57),(R Z6588 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z476,Z4706,(R Z7844 u46 46),Z476⟩,⟨(R Z1339 u122 122),(R (R (R Z5218 u87 87) u91 91) u120 120),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2177,(R Z5748 u120 120),Z2177,Z2177⟩,⟨Z3319,Z6888,Z3319,Z3319⟩⟩,⟨⟨Z722,(R (R Z4808 u78 78) u91 91),Z722,Z722⟩,⟨Z1568,(R Z5312 u87 87),Z1568,Z1568⟩,⟨(R u47 Z2420 47),Z5855,(R u47 Z2420 47),(R u47 Z2420 47)⟩,⟨Z3531,(R Z7163 u46 46),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3757,(R Z7574 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1012 68),Z4993,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1854 68),(R (R Z5487 u91 91) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2751 117),(R Z6410 u30 30),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z316,Z4149,(R Z7735 u30 30),Z316⟩,⟨Z1155,Z5142,Z1155,Z1155⟩,⟨(R Z2027 u111 111),Z5662,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u57 Z3010 57),Z6666,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4749 u78 78),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1400 32),(R (R Z5250 u87 87) u109 109),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2224,Z5778,Z2224,Z2224⟩,⟨Z3359,(R Z6981 u64 64),Z3359,Z3359⟩⟩,⟨⟨(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112),(R (R Z4842 u78 78) u112 112),(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112),(R (R (R u80 (R Z808 u78 78) 80) u96 96) u112 112)⟩,⟨(R u1 Z1663 1),Z5354,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2581,Z5982,Z2581,Z2581⟩,⟨Z3574,Z7242,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3799,(R Z7633 u30 30),(R u68 Z163 68)⟩,⟨(R u117 Z1069 117),(R Z5036 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),(R Z5525 u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2787 117),Z6470,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4364 u91 91),(R (R Z7768 u30 30) u64 64),(R u68 Z367 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R Z5171 u109 109),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R Z2079 u120 120),(R (R Z5683 u109 109) u120 120),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6734,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4769 u78 78) u87 87) u91 91),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1481,(R Z5271 u87 87),Z1481,Z1481⟩,⟨(R u124 Z2276 124),(R Z5801 u112 112),(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3420,(R Z7052 u64 64),Z3420,Z3420⟩⟩,⟨⟨Z879,(R Z4863 u78 78),Z879,Z879⟩,⟨Z1736,Z5388,Z1736,Z1736⟩,⟨Z2639,(R Z6061 u30 30),Z2639,Z2639⟩,⟨Z3616,Z7323,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3672,(R Z7379 u46 46),(R u1 Z14 1)⟩,⟨Z935,(R (R Z4890 u78 78) u120 120),Z935,Z935⟩,⟨Z1790,(R Z5429 u91 91),Z1790,Z1790⟩,⟨(R u124 Z2701 124),Z6190,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u65 Z212 65),Z3866,Z7665,(R u65 Z212 65)⟩,⟨Z1114,(R (R Z5069 u87 87) u120 120),Z1114,Z1114⟩,⟨Z1968,(R Z5552 u112 112),Z1968,Z1968⟩,⟨(R Z2881 u64 64),(R Z6545 u30 30),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z436,(R Z4645 u109 109),(R Z7817 u64 64),Z436⟩,⟨Z1316,(R (R Z5204 u87 87) u120 120),Z1316,Z1316⟩,⟨(R Z2158 u46 46),Z5724,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨(R Z3209 u122 122),(R Z6852 u46 46),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4794 u78 78),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u32 Z1556 32),(R (R (R Z5294 u87 87) u112 112) u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u47 Z2407 47),(R (R Z5834 u109 109) u120 120),(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3493,(R (R Z7133 u30 30) u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3727,(R Z7525 u30 30),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z982 4),(R Z4936 u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1825 4),(R (R Z5465 u91 91) u109 109),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),Z6286,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z270,Z3954,(R (R Z7693 u30 30) u46 46),Z270⟩,⟨Z1132,(R Z5107 u109 109),Z1132,Z1132⟩,⟨(R u47 Z1992 47),Z5575,(R u47 Z1992 47),(R u47 Z1992 47)⟩,⟨(R u121 Z2940 121),Z6610,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z490,(R Z4716 u120 120),Z490,Z490⟩,⟨Z1348,(R Z5224 u87 87),Z1348,Z1348⟩,⟨(R Z2186 u122 122),(R (R Z5761 u109 109) u112 112),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨Z3327,(R Z6916 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R u80 Z733 80),(R Z4814 u78 78),(R u80 Z733 80),(R u80 Z733 80)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z5322 u91 91),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5864 u120 120),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3539,(R Z7172 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3776,Z7582,(R u4 Z145 4)⟩,⟨Z1018,Z5003,Z1018,Z1018⟩,⟨(R u68 Z1862 68),(R (R Z5493 u91 91) u112 112),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2755 53),Z6422,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R Z330 u87 87),(R Z4197 u87 87),(R (R Z7740 u30 30) u64 64),(R Z330 u87 87)⟩,⟨Z1186,(R Z5149 u109 109),Z1186,Z1186⟩,⟨Z2032,Z5667,Z2032,Z2032⟩,⟨(R u57 Z3014 57),Z6682,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z546,(R (R Z4753 u78 78) u91 91),Z546,Z546⟩,⟨(R u124 Z1436 124),(R Z5256 u87 87),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2239 u123 123),(R Z5784 u120 120),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3376,(R (R Z6997 u30 30) u46 46),Z3376,Z3376⟩⟩,⟨⟨(R u1 Z814 1),(R Z4848 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z5362,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2598,Z5998,Z2598,Z2598⟩,⟨Z3581,(R (R Z7253 u30 30) u46 46),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3806,(R Z7644 u30 30),(R u68 Z169 68)⟩,⟨Z1082,(R Z5041 u112 112),Z1082,Z1082⟩,⟨Z1924,Z5531,Z1924,Z1924⟩,⟨(R u53 Z2807 53),(R Z6489 u64 64),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u80 (R u68 Z377 68) 80),(R Z4396 u112 112),(R Z7783 u46 46),(R u80 (R u68 Z377 68) 80)⟩,⟨(R u57 Z1244 57),(R Z5177 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,(R (R Z5689 u112 112) u120 120),Z2083,Z2083⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6775 u46 46),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4775 u78 78) u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1497,(R Z5276 u87 87),Z1497,Z1497⟩,⟨(R Z2290 u112 112),Z5810,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3427,Z7087,Z3427,Z3427⟩⟩,⟨⟨Z888,(R (R Z4869 u78 78) u112 112),Z888,Z888⟩,⟨Z1744,(R Z5395 u109 109),Z1744,Z1744⟩,⟨Z2658,Z6074,Z2658,Z2658⟩,⟨Z3621,Z7334,Z3621,Z3621⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3679,(R Z7388 u46 46),(R u65 Z20 65)⟩,⟨Z942,(R Z4896 u78 78),Z942,Z942⟩,⟨Z1799,(R (R Z5450 u91 91) u120 120),Z1799,Z1799⟩,⟨(R u53 Z2721 53),Z6202,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z225,Z3875,Z7671,Z225⟩,⟨Z1118,Z5077,Z1118,Z1118⟩,⟨Z1972,(R (R Z5559 u109 109) u112 112),Z1972,Z1972⟩,⟨(R Z2885 u64 64),(R (R Z6553 u30 30) u46 46),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z452,(R (R Z4659 u112 112) u120 120),(R Z7826 u64 64),Z452⟩,⟨Z1322,(R (R Z5210 u87 87) u91 91),Z1322,Z1322⟩,⟨Z2163,(R Z5731 u109 109),Z2163,Z2163⟩,⟨(R (R Z3258 u111 111) u123 123),(R Z6868 u64 64),(R (R Z3258 u111 111) u123 123),(R (R Z3258 u111 111) u123 123)⟩⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R Z4799 u78 78) u91 91),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u32 Z1560 32),(R (R Z5299 u87 87) u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u47 Z2411 47),(R Z5842 u112 112),(R u47 Z2411 47),(R u47 Z2411 47)⟩,⟨Z3500,Z7140,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3733,Z7533,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z989 4),(R Z4954 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1833 4),(R Z5472 u91 91),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),(R Z6362 u30 30),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z279 u78 78),(R Z4004 u78 78),(R Z7701 u46 46),(R Z279 u78 78)⟩,⟨Z1137,(R Z5111 u120 120),Z1137,Z1137⟩,⟨Z2009,(R Z5582 u120 120),Z2009,Z2009⟩,⟨(R u121 Z2944 121),(R Z6628 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z512,(R (R Z4736 u78 78) u91 91),Z512,Z512⟩,⟨Z1359,(R Z5229 u87 87),Z1359,Z1359⟩,⟨(R u47 Z2190 47),(R Z5766 u109 109),(R u47 Z2190 47),(R u47 Z2190 47)⟩,⟨Z3337,(R Z6961 u30 30),Z3337,Z3337⟩⟩,⟨⟨(R u80 Z739 80),(R (R Z4818 u78 78) u109 109),(R u80 Z739 80),(R u80 Z739 80)⟩,⟨(R u32 Z1611 32),Z5328,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5903,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3550,Z7221,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3783,(R Z7595 u30 30),(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R Z5017 u120 120),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1874 53),(R Z5501 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2759 53),Z6449,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u4 Z340 4),(R (R Z4221 u87 87) u109 109),(R (R Z7753 u30 30) u64 64),(R u4 Z340 4)⟩,⟨Z1195,(R Z5157 u109 109),Z1195,Z1195⟩,⟨Z2044,(R Z5672 u109 109),Z2044,Z2044⟩,⟨(R u124 Z3096 124),(R (R Z6698 u46 46) u64 64),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4759 u78 78),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1470 u30 30),(R Z5262 u87 87),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2243,(R Z5791 u109 109),Z2243,Z2243⟩,⟨Z3386,(R Z7018 u46 46),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4852 u78 78) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,Z5372,Z1706,Z1706⟩,⟨(R Z2608 u122 122),(R Z6014 u46 46),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3591,(R Z7264 u64 64),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3828,(R (R Z7648 u30 30) u46 46),(R u68 Z173 68)⟩,⟨(R Z1098 u30 30),Z5056,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z1948 u46 46),Z5537,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2817 53),(R Z6494 u30 30),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u1 Z389 1),Z4511,(R Z7790 u64 64),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),(R Z5183 u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2093 57),Z5701,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3179 u46 46) u64 64),Z6820,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨Z605,(R (R (R Z4780 u78 78) u87 87) u120 120),Z605,Z605⟩,⟨Z1533,(R Z5280 u87 87),Z1533,Z1533⟩,⟨Z2391,(R (R Z5817 u109 109) u112 112),Z2391,Z2391⟩,⟨Z3445,(R Z7108 u30 30),Z3445,Z3445⟩⟩,⟨⟨Z897,(R Z4875 u78 78),Z897,Z897⟩,⟨Z1755,Z5407,Z1755,Z1755⟩,⟨(R Z2665 u123 123),(R Z6098 u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3633,(R Z7349 u46 46),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3692,(R Z7397 u64 64),(R u65 Z26 65)⟩,⟨(R Z967 u91 91),(R Z4903 u78 78),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1808,(R (R Z5456 u91 91) u109 109),Z1808,Z1808⟩,⟨(R u53 Z2726 53),Z6242,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z242,Z3879,(R Z7677 u64 64),Z242⟩,⟨Z1122,Z5087,Z1122,Z1122⟩,⟨Z1976,(R Z5565 u109 109),Z1976,Z1976⟩,⟨(R u57 Z2918 57),(R (R Z6566 u30 30) u64 64),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨Z461,Z4673,Z7835,Z461⟩,⟨Z1331,(R (R (R Z5214 u87 87) u91 91) u109 109),Z1331,Z1331⟩,⟨Z2169,(R Z5737 u112 112),Z2169,Z2169⟩,⟨(R (R Z3263 u111 111) u123 123),(R Z6877 u64 64),(R (R Z3263 u111 111) u123 123),(R (R Z3263 u111 111) u123 123)⟩⟩,⟨⟨Z716,(R (R Z4804 u78 78) u91 91),Z716,Z716⟩,⟨Z1564,(R Z5305 u87 87),Z1564,Z1564⟩,⟨(R u47 Z2415 47),(R (R Z5848 u112 112) u120 120),(R u47 Z2415 47),(R u47 Z2415 47)⟩,⟨Z3506,(R Z7154 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,(R (R Z7563 u46 46) u64 64),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1004 68),(R Z4972 u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1838 4),(R Z5480 u91 91),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R Z6398 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z302,(R Z4045 u78 78),(R Z7723 u46 46),Z302⟩,⟨Z1151,(R Z5130 u109 109),Z1151,Z1151⟩,⟨Z2022,Z5654,Z2022,Z2022⟩,⟨(R u57 Z2953 57),Z6646,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z518,(R (R Z4744 u78 78) u112 112),Z518,Z518⟩,⟨Z1394,(R Z5234 u87 87),Z1394,Z1394⟩,⟨Z2198,(R (R Z5770 u112 112) u120 120),Z2198,Z2198⟩,⟨Z3352,Z6973,Z3352,Z3352⟩⟩,⟨⟨(R Z757 u111 111),(R Z4824 u78 78),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R Z5336 u120 120),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64),(R (R u32 (R (R Z1630 u16 16) u30 30) 32) u64 64)⟩,⟨Z2560,Z5958,Z2560,Z2560⟩,⟨Z3568,Z7232,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3789,(R Z7604 u64 64),(R u4 Z158 4)⟩,⟨(R u117 Z1056 117),Z5028,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1888 53),(R Z5508 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2763 53),(R Z6456 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z353 4),Z4293,(R (R Z7759 u30 30) u46 46),(R u4 Z353 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R Z5166 u109 109),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2057,Z5678,Z2057,Z2057⟩,⟨(R u124 (R (R Z3100 u122 122) u123 123) 124),Z6719,(R u124 (R (R Z3100 u122 122) u123 123) 124),(R u124 (R (R Z3100 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u80 (R u68 Z577 68) 80),(R (R Z4764 u78 78) u120 120),(R u80 (R u68 Z577 68) 80),(R u80 (R u68 Z577 68) 80)⟩,⟨Z1474,(R Z5267 u87 87),Z1474,Z1474⟩,⟨(R Z2266 u60 60),(R Z5796 u112 112),(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3413,(R Z7030 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z854 65),(R Z4857 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1724,Z5381,Z1724,Z1724⟩,⟨Z2622,Z6038,Z2622,Z2622⟩,⟨Z3596,(R (R Z7289 u46 46) u64 64),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3833,Z7655,(R u1 Z180 1)⟩,⟨(R Z1102 u30 30),(R Z5061 u87 87),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1957,(R Z5543 u109 109),Z1957,Z1957⟩,⟨(R u53 Z2822 53),(R Z6518 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4569,Z7803,(R u65 Z418 65)⟩,⟨(R Z1282 u91 91),(R Z5189 u120 120),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2112 121),(R Z5710 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R Z3183 u30 30) u46 46),(R Z6829 u30 30),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨Z619,(R Z4785 u78 78),Z619,Z619⟩,⟨(R Z1548 u96 96),(R (R (R Z5285 u87 87) u109 109) u112 112),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R Z5822 u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3455,(R Z7117 u64 64),Z3455,Z3455⟩⟩,⟨⟨Z908,(R (R (R Z4879 u78 78) u109 109) u120 120),Z908,Z908⟩,⟨Z1763,(R Z5414 u120 120),Z1763,Z1763⟩,⟨Z2670,Z6122,Z2670,Z2670⟩,⟨Z3641,(R Z7357 u30 30),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36033 ok36033)
