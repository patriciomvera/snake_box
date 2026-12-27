import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s37165 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 999920074561929252) (lf 90117)) (node (lf 99517413499043) (lf 10603986974) (lf 99517413499043) (lf 99517413499043)) (node (lf 97322144410151951708749891) (lf 1035953265466703926) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598382910851810972958756) (lf 124809335472216) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 1646745) (lf 3391851) (lf 120958091067440) (lf 1646745)) (node (lf 26941055082509) (lf 12482986042) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893198019) (lf 1144030862041284692) (lf 13893198019) (lf 13893198019)) (node (lf 15906676909) (lf 990874390923231246) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 14362402902) (lf 7674737355146901635140) (lf 1204243)) (node (lf 3691405331) (lf 927828389891784734) (lf 3691405331) (lf 3691405331)) (node (lf 6107619411) (lf 124809334865934) (lf 6107619411) (lf 6107619411)) (node (lf 2072827) (lf 7674638249566820237332) (lf 2072827) (lf 2072827))) (node (node (lf 10404368998033136959498) (lf 1035926879402246196) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 105016045559963) (lf 1144027563506122798) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384921) (lf 846773493613166640) (lf 14564384921) (lf 14564384921)) (node (lf 3293461) (lf 7674692293861860409366) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1204359) (lf 3457359) (lf 8191210143922015158310) (lf 1204359)) (node (lf 56628540203047) (lf 125355869110316) (lf 56628540203047) (lf 56628540203047)) (node (lf 954873085387358340) (lf 9298113878533520130106) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1071983720075411622) (lf 1153002877862707212) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 13624270987) (lf 3449251) (lf 1153029269094957112) (lf 13624270987)) (node (lf 97318390243469) (lf 17046683724) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232104534031) (lf 138546787516506) (lf 52232104534031) (lf 52232104534031)) (node (lf 17114718415) (lf 6936768483318561112078) (lf 17114718415) (lf 17114718415))) (node (node (lf 46732801122323) (lf 1106032) (lf 140752253927494) (lf 46732801122323)) (node (lf 64324987297813) (lf 1144001175227154462) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510599237843) (lf 1022439171136667668) (lf 121510599237843) (lf 121510599237843)) (node (lf 1139548160517701820) (lf 1153024868632461332) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 6375596055) (lf 8926265420) (lf 6375596055) (lf 6375596055)) (node (lf 8389107765) (lf 139646433361966) (lf 8389107765) (lf 8389107765)) (node (lf 1826911) (lf 140749300523056) (lf 1826911) (lf 1826911)) (node (lf 3326241) (lf 1153043560464629782) (lf 3326241) (lf 3326241)))) (node (node (node (lf 1351813) (lf 3227993) (lf 1153022671488221232) (lf 1351813)) (node (lf 3825541157) (lf 917550) (lf 3825541157) (lf 3825541157)) (node (lf 127007486173379) (lf 113257214492748) (lf 127007486173379) (lf 127007486173379)) (node (lf 909355) (lf 6936804511016068513804) (lf 909355) (lf 909355))) (node (node (lf 25840603766799) (lf 3539327) (lf 990899682778054716) (lf 25840603766799)) (node (lf 26941189349391) (lf 139652204838996) (lf 26941189349391) (lf 26941189349391)) (node (lf 131406606491847) (lf 124807724097604) (lf 131406606491847) (lf 131406606491847)) (node (lf 811059) (lf 990896381156114446) (lf 811059) (lf 811059))) (node (node (lf 84023517438318590189256710) (lf 86870344859678) (lf 17181671528) (lf 84023517438318590189256710)) (node (lf 828761849185206420) (lf 94565516623916) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 48934106587207) (lf 1022420479841370138) (lf 48934106587207) (lf 48934106587207)) (node (lf 17249067261) (lf 999880488116797460) (lf 17249067261) (lf 17249067261))) (node (node (lf 122608365592731) (lf 117656804655190) (lf 122608365592731) (lf 122608365592731)) (node (lf 8523341883) (lf 9371900851529957670964) (lf 8523341883) (lf 8523341883)) (node (lf 69825364451359) (lf 1022439173821022268) (lf 69825364451359) (lf 69825364451359)) (node (lf 3440943) (lf 1153025968546758682) (lf 3440943) (lf 3440943)))) (node (node (node (lf 335897) (lf 3514795) (lf 990899681972748336) (lf 335897)) (node (lf 3154468899) (lf 12482723894) (lf 3154468899) (lf 3154468899)) (node (lf 7047094345) (lf 963883577471844430) (lf 7047094345) (lf 7047094345)) (node (lf 2056395) (lf 1153040261258608652) (lf 2056395) (lf 2056395))) (node (node (lf 139279) (lf 442373) (lf 1153043563014766652) (lf 139279)) (node (lf 7583703085) (lf 917600) (lf 7583703085) (lf 7583703085)) (node (lf 62127843418185) (lf 124809334849548) (lf 62127843418185) (lf 62127843418185)) (node (lf 8523800663) (lf 6936651393026784149524) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 116557158711342) (lf 3825410069) (lf 3825410069)) (node (lf 3825639465) (lf 98963563118638) (lf 3825639465) (lf 3825639465)) (node (lf 122609976533143) (lf 1022435873675477028) (lf 122609976533143) (lf 122609976533143)) (node (lf 3293449) (lf 738672809240461334) (lf 3293449) (lf 3293449))) (node (node (lf 1335331) (lf 125353251962980) (lf 1335331) (lf 1335331)) (node (lf 12819316894) (lf 102261024309302) (lf 12819316894) (lf 12819316894)) (node (lf 6510288977) (lf 124807723941956) (lf 6510288977) (lf 6510288977)) (node (lf 3391803) (lf 990888686051000356) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548871) (lf 3211591) (lf 6789194543922755797030) (lf 548871)) (node (lf 125905692598437) (lf 138549069316126) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624729795) (lf 1144040757645852726) (lf 13624729795) (lf 13624729795)) (node (lf 125909249589412) (lf 15235514472) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1006739467) (lf 3375473) (lf 140749300367408) (lf 1006739467)) (node (lf 90671650296583557193433100) (lf 12483166266) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 42336231399437) (lf 1144031961552732246) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584211047) (lf 6789095451536813932558) (lf 7584211047) (lf 7584211047))) (node (node (lf 1812127763) (lf 1089632) (lf 990906280384790596) (lf 1812127763)) (node (lf 12148170915) (lf 86868935229470) (lf 12148170915) (lf 12148170915)) (node (lf 14295916739) (lf 1022401787740766228) (lf 14295916739) (lf 14295916739)) (node (lf 1711436586065756268) (lf 1153018271562596372) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 86871821664394) (lf 117656670355510) (lf 86871821664394) (lf 86871821664394)) (node (lf 9224227824150620029098) (lf 117654187327534) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 52232909905947) (lf 1022421580829409328) (lf 52232909905947) (lf 52232909905947)) (node (lf 3227927) (lf 7674701301061115166742) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1335435) (lf 3211601) (lf 8191291208715307974694) (lf 1335435)) (node (lf 127004935774371) (lf 139649520484396) (lf 127004935774371) (lf 127004935774371)) (node (lf 1026937276696404100) (lf 9371909862027747311674) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 62129454243881) (lf 7231862344203410636812) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1155085) (lf 3391869) (lf 8191291218610912624696) (lf 1155085)) (node (lf 130304007577741) (lf 13825212494) (lf 130304007577741) (lf 130304007577741)) (node (lf 100949364644900102929465358) (lf 1144039658134208608) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13577312605488510992432) (lf 990888684574605326) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10182981059645083369476) (lf 16912539772) (lf 972891875701358672) (lf 10182981059645083369476)) (node (lf 103916265447603) (lf 1035914783230836766) (lf 103916265447603) (lf 103916265447603)) (node (lf 121510330785941) (lf 1022408384944848918) (lf 121510330785941) (lf 121510330785941)) (node (lf 14093884496544902398014) (lf 1153025968144105492) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 17044242358287) (lf 138547391594572) (lf 17044242358287) (lf 17044242358287)) (node (lf 103916399665325) (lf 837768493180338228) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332690034719) (lf 1022424879901212728) (lf 53332690034719) (lf 53332690034719)) (node (lf 3260709) (lf 7231916395095520575514) (lf 3260709) (lf 3260709)))) (node (node (node (lf 188423) (lf 3359067) (lf 7674692308155511570480) (lf 188423)) (node (lf 7046897705) (lf 102266661453876) (lf 7046897705) (lf 7046897705)) (node (lf 8486430125394151096454) (lf 7516930124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 109412288176133264657432618) (lf 828739304229896204) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 81605370723245044590043142) (lf 10604306462) (lf 1153030368875036732) (lf 81605370723245044590043142)) (node (lf 34637904994319) (lf 126458199326806) (lf 34637904994319) (lf 34637904994319)) (node (lf 8781650092566125297862) (lf 1022399588180606988) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2056371) (lf 7674728318260832927758) (lf 2056371) (lf 2056371))) (node (node (lf 118208171548823) (lf 94566925844524) (lf 118208171548823) (lf 118208171548823)) (node (lf 34638441930775) (lf 1135001672419475500) (lf 34638441930775) (lf 34638441930775)) (node (lf 65426915254343) (lf 1022435873004388378) (lf 65426915254343) (lf 65426915254343)) (node (lf 3227907) (lf 6789095455934860443670) (lf 3227907) (lf 3227907))) (node (node (lf 122608365592719) (lf 8926396506) (lf 122608365592719) (lf 122608365592719)) (node (lf 4228243487) (lf 1135006070466101300) (lf 4228243487) (lf 4228243487)) (node (lf 105785658228184424395685918) (lf 140754334220348) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3424565) (lf 1153035864151556122) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1187975) (lf 3457381) (lf 7969885249331675054128) (lf 1187975)) (node (lf 3959775243) (lf 14362001462) (lf 3959775243) (lf 3959775243)) (node (lf 14564270279) (lf 113257214640206) (lf 14564270279) (lf 14564270279)) (node (lf 1941613) (lf 1153043559793541132) (lf 1941613) (lf 1941613))) (node (node (lf 3288473613) (lf 12482723845) (lf 1153030369009254462) (lf 3288473613)) (node (lf 97318323159184) (lf 15301738596) (lf 97318323159184) (lf 97318323159184)) (node (lf 101553310987325458780586000) (lf 1022399588314824718) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 7986667575) (lf 6936714443421567451156) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155865) (lf 8926216238) (lf 5973155865) (lf 5973155865)) (node (lf 101716906541208) (lf 7516635182) (lf 101716906541208) (lf 101716906541208)) (node (lf 999917878962077846) (lf 1022413883576811558) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 3244301) (lf 6936768487716607623190) (lf 3244301) (lf 3244301))) (node (node (lf 12013854883) (lf 139646903238768) (lf 12013854883) (lf 12013854883)) (node (lf 17047216286) (lf 138546787221558) (lf 17047216286) (lf 17047216286)) (node (lf 843875) (lf 124809335324742) (lf 843875) (lf 843875)) (node (lf 3522875) (lf 990893084097576996) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 548883) (lf 3342663) (lf 1153018272770555942) (lf 548883)) (node (lf 8412526037914533249156) (lf 11543167020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1613893) (lf 102261024456762) (lf 1613893) (lf 1613893)) (node (lf 57731273252903) (lf 140752723886174) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 2885902347) (lf 3482023) (lf 8191201146618365050936) (lf 2885902347)) (node (lf 90673421238059478307602444) (lf 14227767372) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 12249124497688531386380) (lf 9371972927815693402198) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 8523735143) (lf 8191048001141289992206) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161191059) (lf 15301640199) (lf 972885278631592004) (lf 14161191059)) (node (lf 837768498751226002) (lf 8486430102297896402974) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 963886882651390098) (lf 1022418280415428628) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 14020088513050675347516) (lf 990893083023835156) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 837756402512576650) (lf 138547391594550) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 9224227823600260169882) (lf 138546787336238) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 12765696388194831515674) (lf 936845487771353136) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3162395) (lf 990900779739562006) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1597603) (lf 3375445) (lf 140748629278758) (lf 1597603)) (node (lf 126455112851590) (lf 622638) (lf 126455112851590) (lf 126455112851590)) (node (lf 56630687948871) (lf 102262098362426) (lf 56630687948871) (lf 56630687948871)) (node (lf 13282160193960214593576) (lf 7674593209172499939340) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9887797121270329483268) (lf 3506557) (lf 120958627938360) (lf 9887797121270329483268)) (node (lf 130304812884109) (lf 139651802185806) (lf 130304812884109) (lf 130304812884109)) (node (lf 131405666967751) (lf 139646433362016) (lf 131405666967751) (lf 131405666967751)) (node (lf 974965) (lf 7674674275065304383502) (lf 974965) (lf 974965))) (node (node (lf 954846693886673028) (lf 17046757502) (lf 140752254009424) (lf 954846693886673028)) (node (lf 103915996995733) (lf 94564040163372) (lf 103915996995733) (lf 103915996995733)) (node (lf 119311307415701) (lf 1022425977131155478) (lf 119311307415701) (lf 119311307415701)) (node (lf 141304358887615) (lf 7674737328758622568468) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 52231030431771) (lf 113258758144078) (lf 52231030431771) (lf 52231030431771)) (node (lf 103916332548268) (lf 98962489573428) (lf 103916332548268) (lf 103916332548268)) (node (lf 69825498701903) (lf 1022439173552586808) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227943) (lf 1153018271965249562) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1237127) (lf 3490139) (lf 846773493948710960) (lf 1237127)) (node (lf 11879653541) (lf 117659824472116) (lf 11879653541) (lf 11879653541)) (node (lf 4899528773) (lf 139646433230924) (lf 4899528773) (lf 4899528773)) (node (lf 1941707) (lf 990895281510252556) (lf 1941707) (lf 1941707))) (node (node (lf 113810124955787) (lf 376837) (lf 936852083566051388) (lf 113810124955787)) (node (lf 91277957943850287122169894) (lf 786522) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8781650092566125265038) (lf 1022413881831981068) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 137454121795762) (lf 990906276760911886) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 963853893275631750) (lf 1026915281966759980) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 94565516918828) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 103367511432038939215151126) (lf 1022413883442593828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3449251) (lf 8191048005539336503318) (lf 3449251) (lf 3449251))) (node (node (lf 999903581552459918) (lf 9060614240) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216705591) (lf 1026919678603984948) (lf 69823216705591) (lf 69823216705591)) (node (lf 140202699514015) (lf 124807321288766) (lf 140202699514015) (lf 140202699514015)) (node (lf 3408183) (lf 999883786651680794) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1187973) (lf 3408231) (lf 990906279042613296) (lf 1187973)) (node (lf 12550758563) (lf 15435874358) (lf 12550758563) (lf 12550758563)) (node (lf 1663051) (lf 1135020364117442638) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 1153002877996924942) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436219409) (lf 622597) (lf 936853183077679166) (lf 5436219409)) (node (lf 11879645328) (lf 138553901154406) (lf 11879645328) (lf 11879645328)) (node (lf 114912791167120) (lf 1022413881966198798) (lf 114912791167120) (lf 114912791167120)) (node (lf 2097336) (lf 738671709728833556) (lf 2097336) (lf 2097336))) (node (node (lf 12416393365) (lf 126452763508782) (lf 12416393365) (lf 12416393365)) (node (lf 33539064422427) (lf 102262098051118) (lf 33539064422427) (lf 33539064422427)) (node (lf 53332287348809) (lf 1022424878693253158) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162383) (lf 990888685111476246) (lf 3162383) (lf 3162383))) (node (node (lf 55528894275619) (lf 98966650126366) (lf 55528894275619) (lf 55528894275619)) (node (lf 516145) (lf 1135023662652096566) (lf 516145) (lf 516145)) (node (lf 1859779) (lf 1022435876628267088) (lf 1859779) (lf 1859779)) (node (lf 3408193) (lf 1153024869706203172) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3490125) (lf 990895283255083046) (lf 1204357)) (node (lf 30239321546787) (lf 116559775957036) (lf 30239321546787) (lf 30239321546787)) (node (lf 97926681079912863791333380) (lf 9298086856935755857978) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 131407143297191) (lf 6051198665889813790732) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 11476770955) (lf 3506547) (lf 8191210153817619808312) (lf 11476770955)) (node (lf 103915460059301) (lf 15301640268) (lf 103915460059301) (lf 103915460059301)) (node (lf 52232238784583) (lf 139646433230938) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735087) (lf 7674584203072756809742) (lf 8523735087) (lf 8523735087))) (node (node (lf 12013756563) (lf 15436144742) (lf 1153043563551637572) (lf 12013756563)) (node (lf 33538930286613) (lf 963857188119035934) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544182333624451366932) (lf 1022425976996937748) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 139104127525053) (lf 7674692292762348781588) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 4228112411) (lf 102263507779642) (lf 4228112411) (lf 4228112411)) (node (lf 8389107771) (lf 1144039658134208558) (lf 8389107771) (lf 8389107771)) (node (lf 16913244372) (lf 1022439173015715888) (lf 16913244372) (lf 16913244372)) (node (lf 3178785) (lf 1153035863883120662) (lf 3178785) (lf 3178785)))) (node (node (node (lf 303109) (lf 3424599) (lf 7674674293757002055728) (lf 303109)) (node (lf 3288670247) (lf 737326) (lf 3288670247) (lf 3288670247)) (node (lf 98531217821735768226848774) (lf 1144016568390123578) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 7674638245168773726220) (lf 892971) (lf 892971))) (node (node (lf 774698310208405636) (lf 3408255) (lf 7674701321951836094524) (lf 774698310208405636)) (node (lf 8707709976289488486540) (lf 125358553464916) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405666967695) (lf 1144039658134306916) (lf 131405666967695) (lf 131405666967695)) (node (lf 974947) (lf 1153022669206519822) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 927828393717252126) (lf 140752254074968) (lf 1237015)) (node (lf 101716973625493) (lf 1144008871808188460) (lf 101716973625493) (lf 101716973625493)) (node (lf 972894631594852500) (lf 124804636934166) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1153061709118554302) (lf 1153035863748902932) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 105014032031895) (lf 116557293027412) (lf 105014032031895) (lf 105014032031895)) (node (lf 1564735) (lf 927840486801653812) (lf 1564735) (lf 1564735)) (node (lf 69825364451415) (lf 1022425979681292348) (lf 69825364451415) (lf 69825364451415)) (node (lf 3440941) (lf 990895282449776666) (lf 3440941) (lf 3440941)))) (node (node (node (lf 335879) (lf 3375457) (lf 990896383437815856) (lf 335879)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (node (lf 5436416069) (lf 1135033558256894028) (lf 5436416069) (lf 5436416069)) (node (lf 1958091) (lf 990896381021896716) (lf 1958091) (lf 1958091))) (node (node (lf 927828394321764486) (lf 12080021509) (lf 1153040264479834172) (lf 927828394321764486)) (node (lf 3288719405) (lf 16912449626) (lf 3288719405) (lf 3288719405)) (node (lf 62127843434573) (lf 1022424876948422668) (lf 62127843434573) (lf 62127843434573)) (node (lf 7852564565) (lf 140752253468686) (lf 7852564565) (lf 7852564565))) (node (node (lf 204823) (lf 8925921326) (lf 204823) (lf 204823)) (node (lf 3825655861) (lf 1035922479812231212) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 1022424878559035428) (lf 119311441748119) (lf 119311441748119)) (node (lf 3178761) (lf 6789140491931134230550) (lf 3178761) (lf 3178761))) (node (node (lf 794655) (lf 139646433230855) (lf 794655) (lf 794655)) (node (lf 69823216672815) (lf 1135006070466281524) (lf 69823216672815) (lf 69823216672815)) (node (lf 139652943691934) (lf 1022431477776384068) (lf 139652943691934) (lf 139652943691934)) (node (lf 3178809) (lf 6936768495413189017636) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1253521) (lf 3211625) (lf 990910677089189936) (lf 1253521)) (node (lf 26941055131661) (lf 12482871354) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107553867) (lf 116555749523540) (lf 6107553867) (lf 6107553867)) (node (lf 8389501005) (lf 6936651389728249266190) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456909) (lf 13825515598) (lf 1153040264614051902) (lf 11879456909)) (node (lf 3959857203) (lf 139654889193596) (lf 3959857203) (lf 3959857203)) (node (lf 14027391120) (lf 1022425976594284558) (lf 14027391120) (lf 14027391120)) (node (lf 1024123) (lf 6789194534027151147028) (lf 1024123) (lf 1024123))) (node (node (lf 50031738740763) (lf 139647037456430) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178115550791936065562) (lf 963883575726948398) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691792317210438467608) (lf 1022435873809694758) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 3178773) (lf 7674674279463350894614) (lf 3178773) (lf 3178773))) (node (node (lf 88253503491431971867082756) (lf 113260301500446) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 466993) (lf 7516930102) (lf 466993) (lf 466993)) (node (lf 64328477483045) (lf 124808529248336) (lf 64328477483045) (lf 64328477483045)) (node (lf 3359043) (lf 990906278237306916) (lf 3359043) (lf 3359043)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 120957285761060) (lf 155653)) (node (lf 125905692565667) (lf 125354929586206) (lf 125905692565667) (lf 125905692565667)) (node (lf 13356277955) (lf 125351842578486) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 1022439175700070488) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1646761) (lf 3457387) (lf 140752253747248) (lf 1646761)) (node (lf 33538393350157) (lf 12483035194) (lf 33538393350157) (lf 33538393350157)) (node (lf 13893197963) (lf 9372081013107238862932) (lf 13893197963) (lf 13893197963)) (node (lf 16980484269) (lf 8191029986742780477454) (lf 16980484269) (lf 16980484269))) (node (node (lf 1543675923) (lf 1089626) (lf 8191246189211708604484) (lf 1543675923)) (node (lf 3959840803) (lf 86868935163934) (lf 3959840803) (lf 3959840803)) (node (lf 6107586627) (lf 124804100063246) (lf 6107586627) (lf 6107586627)) (node (lf 2089211) (lf 990888684977258516) (lf 2089211) (lf 2089211))) (node (node (lf 102815008776339) (lf 98964972896308) (lf 102815008776339) (lf 102815008776339)) (node (lf 103916399648939) (lf 116555749425198) (lf 103916399648939) (lf 103916399648939)) (node (lf 14564368585) (lf 1022420481317765168) (lf 14564368585) (lf 14564368585)) (node (lf 3326229) (lf 990895282181341206) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335431) (lf 3490127) (lf 1153025969352065062) (lf 1335431)) (node (lf 88858040197222780681601030) (lf 126455380754476) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1026930679425286276) (lf 9371900854828492554298) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129454243941) (lf 6493929530858903093260) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 11476885643) (lf 3187075) (lf 7674737348549831868472) (lf 11476885643)) (node (lf 130304007577765) (lf 116562057658446) (lf 130304007577765) (lf 130304007577765)) (node (lf 52232104501263) (lf 139646433362010) (lf 52232104501263) (lf 52232104501263)) (node (lf 62129856913489) (lf 7010555459613533536270) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10182836929063844724740) (lf 16912449541) (lf 1153043563685855302) (lf 10182836929063844724740)) (node (lf 93091568025198314593337380) (lf 86868935573534) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 119311307530437) (lf 124804502716436) (lf 119311307530437) (lf 119311307530437)) (node (lf 2089087) (lf 7674701299961603538964) (lf 2089087) (lf 2089087))) (node (node (lf 4228112399) (lf 9060483148) (lf 4228112399) (lf 4228112399)) (node (lf 8389107757) (lf 954862082686631988) (lf 8389107757) (lf 8389107757)) (node (lf 53332690034775) (lf 140754334122032) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178789) (lf 140747555536918) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1613957) (lf 3277145) (lf 7010609521500759752752) (lf 1613957)) (node (lf 7046766629) (lf 16912449582) (lf 7046766629) (lf 7046766629)) (node (lf 127008023044291) (lf 1144027563506122828) (lf 127008023044291) (lf 127008023044291)) (node (lf 811083) (lf 7010591487311040937996) (lf 811083) (lf 811083))) (node (node (lf 43433863667727) (lf 10603446277) (lf 1153029269363392572) (lf 43433863667727)) (node (lf 34637904994343) (lf 14362034262) (lf 34637904994343) (lf 34637904994343)) (node (lf 122609439662223) (lf 15234719848) (lf 122609439662223) (lf 122609439662223)) (node (lf 679987) (lf 8191210130727875624974) (lf 679987) (lf 679987))) (node (node (lf 84023517546404981246148614) (lf 86870479077406) (lf 140752387375198) (lf 84023517546404981246148614)) (node (lf 846776247694688404) (lf 7822257251347178405932) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 52232775721031) (lf 1022424877887946778) (lf 52232775721031) (lf 52232775721031)) (node (lf 17249059068) (lf 1153043560330412052) (lf 17249059068) (lf 17249059068))) (node (node (lf 105014031999119) (lf 117656670568534) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309039) (lf 9298122882434240004148) (lf 4228309039) (lf 4228309039)) (node (lf 69825364418639) (lf 124807187071036) (lf 69825364418639) (lf 69825364418639)) (node (lf 3457327) (lf 990906277566218266) (lf 3457327) (lf 3457327)))) (node (node (node (lf 598041) (lf 3375461) (lf 882802290967740464) (lf 598041)) (node (lf 3959808043) (lf 622646) (lf 3959808043) (lf 3959808043)) (node (lf 7047159881) (lf 113256140849230) (lf 7047159881) (lf 7047159881)) (node (lf 2056363) (lf 999920072951316492) (lf 2056363) (lf 2056363))) (node (node (lf 3288473615) (lf 1089590) (lf 140750105673788) (lf 3288473615)) (node (lf 7583703081) (lf 16912449632) (lf 7583703081) (lf 7583703081)) (node (lf 62128917192781) (lf 1022439170599796748) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800631) (lf 7674521155976508391444) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893717) (lf 117653515911173) (lf 5972893717) (lf 5972893717)) (node (lf 11511025036863824265240) (lf 1144013269854748718) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 999917878962176198) (lf 124809335046180) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3326217) (lf 7305658333195195957270) (lf 3326217) (lf 3326217))) (node (node (lf 2617548835) (lf 125351842578439) (lf 2617548835) (lf 2617548835)) (node (lf 17047216314) (lf 1026922976333217846) (lf 17047216314) (lf 17047216314)) (node (lf 1585320401457315920) (lf 140752723673156) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440955) (lf 1153018272636338212) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3227975) (lf 6936768496512700645414) (lf 155659)) (node (lf 125906229502117) (lf 139648580960286) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 138546787516470) (lf 14161600707) (lf 14161600707)) (node (lf 1062975421309026468) (lf 17181728988) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 1812045835) (lf 3408241) (lf 7010609525898806263864) (lf 1812045835)) (node (lf 90673421238059478307651620) (lf 138550948364346) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 44535388872717) (lf 117655261151318) (lf 44535388872717) (lf 44535388872717)) (node (lf 8523751535) (lf 7010456380421731205134) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 786439) (lf 8191291225207982391364) (lf 10134659219)) (node (lf 12148170899) (lf 837756399626174494) (lf 12148170899) (lf 12148170899)) (node (lf 14295916691) (lf 1022407285298987028) (lf 14295916691) (lf 14295916691)) (node (lf 14020088513050675347516) (lf 6936804515414115024916) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 102265185853586) (lf 8926265398) (lf 102265185853586) (lf 102265185853586)) (node (lf 9224227824150620029082) (lf 1135024762163740718) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12765696389844703002698) (lf 1022424879364341808) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3277079) (lf 990896381692985366) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1597579) (lf 3244369) (lf 936839988938145830) (lf 1597579)) (node (lf 92370185240710) (lf 12080021550) (lf 92370185240710) (lf 92370185240710)) (node (lf 1630279) (lf 102262098313274) (lf 1630279) (lf 1630279)) (node (lf 62129454227529) (lf 7674584201973245181964) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9887652990688889487364) (lf 3416479) (lf 936849884542795832) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 125358150811726) (lf 103915460010125) (lf 103915460010125)) (node (lf 122609573945547) (lf 1135033558256894048) (lf 122609573945547) (lf 122609573945547)) (node (lf 13577312605488510795824) (lf 8191147080333092323342) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10182981059645284720644) (lf 17046683653) (lf 1153040265822011472) (lf 10182981059645284720644)) (node (lf 101716973740197) (lf 1134993975838375966) (lf 101716973740197) (lf 101716973740197)) (node (lf 117112149942421) (lf 1022418280549646358) (lf 117112149942421) (lf 117112149942421)) (node (lf 14093884496544365527102) (lf 7305793440084505690132) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 34636696870935) (lf 139646903238732) (lf 34636696870935) (lf 34636696870935)) (node (lf 139100906021045) (lf 837768494254080052) (lf 139100906021045) (lf 139100906021045)) (node (lf 53332690001999) (lf 1022425979412856888) (lf 53332690001999) (lf 53332690001999)) (node (lf 3309861) (lf 7674638252865355120666) (lf 3309861) (lf 3309861)))) (node (node (node (lf 319495) (lf 3391835) (lf 7969840213335401267248) (lf 319495)) (node (lf 11342766245) (lf 12080218164) (lf 11342766245) (lf 11342766245)) (node (lf 8486466154191170060422) (lf 138546787336268) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1958125) (lf 1153022669072302092) (lf 1958125) (lf 1958125))) (node (node (lf 81605370723245044522893318) (lf 11543085061) (lf 7969930291925018607676) (lf 81605370723245044522893318)) (node (lf 34637770743823) (lf 14362214486) (lf 34637770743823) (lf 34637770743823)) (node (lf 8191291231262545068174) (lf 1022401787203895308) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859795) (lf 8191237152325639897102) (lf 1859795) (lf 1859795))) (node (node (lf 118208171532435) (lf 94566925910060) (lf 118208171532435) (lf 118208171532435)) (node (lf 31339772698647) (lf 1144008871808434220) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 124809334964250) (lf 48934106488855) (lf 48934106488855)) (node (lf 3260675) (lf 7010456384819777716246) (lf 3260675) (lf 3260675))) (node (node (lf 855771350710796430) (lf 139647037456474) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 8523341871) (lf 98963563479092) (lf 8523341871) (lf 8523341871)) (node (lf 140202699579599) (lf 1022424880303865918) (lf 140202699579599) (lf 140202699579599)) (node (lf 3473717) (lf 999920073890840602) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253511) (lf 3506533) (lf 990900781484392496) (lf 1253511)) (node (lf 11611234467) (lf 737334) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 1144027563506270286) (lf 14027399365) (lf 14027399365)) (node (lf 7584194661) (lf 5682263785514463297550) (lf 7584194661) (lf 7584194661))) (node (node (lf 5435957261) (lf 12483338298) (lf 7969930293024530235454) (lf 5435957261)) (node (lf 11879678120) (lf 138553766936676) (lf 11879678120) (lf 11879678120)) (node (lf 101553901283135817486237712) (lf 1022401787338113038) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13798732086115580952630) (lf 7010501419716539875348) (lf 13798732086115580952630) (lf 13798732086115580952630))) (node (node (lf 10268893333) (lf 8926265390) (lf 10268893333) (lf 10268893333)) (node (lf 1531963) (lf 138546787041326) (lf 1531963) (lf 1531963)) (node (lf 999917328870719638) (lf 1022418281623388198) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3260685) (lf 7010555464011580047382) (lf 3260685) (lf 3260685))) (node (node (lf 12013887651) (lf 1144052852743716988) (lf 12013887651) (lf 12013887651)) (node (lf 4228358201) (lf 113257214492726) (lf 4228358201) (lf 4228358201)) (node (lf 811075) (lf 1022439174492110918) (lf 811075) (lf 811075)) (node (lf 3309885) (lf 7010609514903689986084) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 548899) (lf 3375437) (lf 7010591501604692099110) (lf 548899)) (node (lf 8412526040113556504708) (lf 102266124582956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 46734412161093) (lf 102262098198586) (lf 46734412161093) (lf 46734412161093)) (node (lf 108203214782563847118798918) (lf 17181728872) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 5033385995) (lf 3359091) (lf 846777891995222072) (lf 5033385995)) (node (lf 97318390292645) (lf 14362001484) (lf 97318390292645) (lf 97318390292645)) (node (lf 12249124496039062568972) (lf 1144031961552912470) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449927759) (lf 693632414920163342) (lf 7449927759) (lf 7449927759))) (node (node (lf 10403111059) (lf 15301927012) (lf 999920076709412932) (lf 10403111059)) (node (lf 1482805) (lf 927828392173748254) (lf 1482805) (lf 1482805)) (node (lf 1744981) (lf 1022420479438716948) (lf 1744981) (lf 1744981)) (node (lf 141304224653533) (lf 828743702276407316) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1302559) (lf 139646432886791) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 7516979246) (lf 1548349) (lf 1548349)) (node (lf 104576584825607806998102042) (lf 1022435874480783408) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3195163) (lf 8191246163922941165590) (lf 3195163) (lf 3195163)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 6936804530807277813808) (lf 7158066364012550996100)) (node (lf 126455045701766) (lf 13825065006) (lf 126455045701766) (lf 126455045701766)) (node (lf 98530627489893313900199942) (lf 1135009369001033786) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 6789194529629104635916) (lf 909421) (lf 909421))) (node (node (lf 95117487743115) (lf 3539325) (lf 140752253812792) (lf 95117487743115)) (node (lf 6936768500368374268044) (lf 117661971955796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912858267791) (lf 9298194966416557129828) (lf 114912858267791) (lf 114912858267791)) (node (lf 958563) (lf 990893082621181966) (lf 958563) (lf 958563))) (node (node (lf 7822230218758660702340) (lf 86870344450078) (lf 1153043564356943952) (lf 7822230218758660702340)) (node (lf 99517816152213) (lf 94564442816556) (lf 99517816152213) (lf 99517816152213)) (node (lf 121510330671253) (lf 1022431474689376278) (lf 121510330671253) (lf 121510330671253)) (node (lf 141304358756543) (lf 990906277163565076) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 52228882882575) (lf 113258624057422) (lf 52228882882575) (lf 52228882882575)) (node (lf 138551150198964) (lf 98963563315252) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332689936415) (lf 124806918635576) (lf 53332689936415) (lf 53332689936415)) (node (lf 3309863) (lf 7674674281662374150170) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1368199) (lf 3539291) (lf 1153024870511509552) (lf 1368199)) (node (lf 12416524453) (lf 12080332852) (lf 12416524453) (lf 12416524453)) (node (lf 5436416071) (lf 1035953265466703948) (lf 5436416071) (lf 5436416071)) (node (lf 1941675) (lf 8191201122429109239820) (lf 1941675) (lf 1941675))) (node (node (lf 711647915559436422) (lf 1089582) (lf 1153035866433257532) (lf 711647915559436422)) (node (lf 91277957943850287122169870) (lf 15301640282) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8781650092016033906830) (lf 1022418279878557708) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8389566565) (lf 1153035863346249742) (lf 8389566565) (lf 8389566565))) (node (node (lf 963857191877664902) (lf 94566926385196) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 93696104730989123407855638) (lf 94565516967980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 103367511432038389123694614) (lf 1022418281489170468) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 3514795) (lf 693636812966674454) (lf 3514795) (lf 3514795))) (node (node (lf 999903581552427150) (lf 138547391594592) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 34638576082975) (lf 9371972909123995729972) (lf 34638576082975) (lf 34638576082975)) (node (lf 139652943757518) (lf 140752723623998) (lf 139652943757518) (lf 139652943757518)) (node (lf 3424567) (lf 1153043560733065242) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1253509) (lf 3424615) (lf 8191291214212866113584) (lf 1253509)) (node (lf 12550758539) (lf 917558) (lf 12550758539) (lf 12550758539)) (node (lf 5302231115) (lf 1144027563506401358) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 5682272792713718054926) (lf 8389501029) (lf 8389501029))) (node (node (lf 9731956877) (lf 622599) (lf 1153035866567475262) (lf 9731956877)) (node (lf 97318323159184) (lf 139653412798566) (lf 97318323159184) (lf 97318323159184)) (node (lf 114912791167120) (lf 1022418280012775438) (lf 114912791167120) (lf 114912791167120)) (node (lf 17181638840) (lf 1153011674492731412) (lf 17181638840) (lf 17181638840))) (node (node (lf 14563877013) (lf 8926396462) (lf 14563877013) (lf 14563877013)) (node (lf 94905178124558541550665770) (lf 1144016568389681198) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287332425) (lf 1022425978204897318) (lf 53332287332425) (lf 53332287332425)) (node (lf 3211535) (lf 8191147084731138834454) (lf 3211535) (lf 3211535))) (node (node (lf 55528357437477) (lf 10603642910) (lf 55528357437477) (lf 55528357437477)) (node (lf 4094107697) (lf 1144030862041055286) (lf 4094107697) (lf 4094107697)) (node (lf 1859747) (lf 120960238510160) (lf 1859747) (lf 1859747)) (node (lf 3473729) (lf 7674701308757696561188) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1335429) (lf 3359055) (lf 1153024869840420902) (lf 1335429)) (node (lf 30239724216359) (lf 117659287601196) (lf 30239724216359) (lf 30239724216359)) (node (lf 97926681115941660810297348) (lf 9371873833230728282170) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 130857387704518) (lf 6493920523659648335884) (lf 130857387704518) (lf 130857387704518))) (node (node (lf 13624254603) (lf 3539315) (lf 855785091249979448) (lf 13624254603)) (node (lf 95119232770189) (lf 15435874380) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535523106831) (lf 1135032458745249882) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449731119) (lf 738668411193950222) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161240211) (lf 917509) (lf 936857581124190278) (lf 14161240211)) (node (lf 31339638464533) (lf 9371909846634584522782) (lf 31339638464533) (lf 31339638464533)) (node (lf 12544308436063486623764) (lf 1022431474555158548) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 1153060609606910172) (lf 990895282047123476) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 6375596059) (lf 102263641997370) (lf 6375596059) (lf 6375596059)) (node (lf 33539064504365) (lf 126451354222638) (lf 33539064504365) (lf 33539064504365)) (node (lf 2064605) (lf 124806381764656) (lf 2064605) (lf 2064605)) (node (lf 3211553) (lf 999920073622405142) (lf 3211553) (lf 3211553)))) (node (node (node (lf 565253) (lf 3490135) (lf 990893084902883376) (lf 565253)) (node (lf 3825541159) (lf 786478) (lf 3825541159) (lf 3825541159)) (node (lf 118211393167559) (lf 9372080998813587701818) (lf 118211393167559) (lf 118211393167559)) (node (lf 909411) (lf 7969786150348663422988) (lf 909411) (lf 909411))) (node (node (lf 94567463469188) (lf 3441023) (lf 8191210156016643063868) (lf 94567463469188)) (node (lf 8707709974640019669132) (lf 126458065109076) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 122609439695047) (lf 1135033558256975974) (lf 122609439695047) (lf 122609439695047)) (node (lf 974931) (lf 7674692289463813898254) (lf 974931) (lf 974931))) (node (node (lf 47832447000599) (lf 963857190602063902) (lf 1153043564893814872) (lf 47832447000599)) (node (lf 103915996881045) (lf 810742497369554988) (lf 103915996881045) (lf 103915996881045)) (node (lf 990909030104334484) (lf 1022407285701640218) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 1153061709118423230) (lf 999920073488187412) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 122606218076311) (lf 116557158940756) (lf 122606218076311) (lf 122606218076311)) (node (lf 4228341815) (lf 9298086853637220974644) (lf 4228341815) (lf 4228341815)) (node (lf 52232909938719) (lf 1022431477239513148) (lf 52232909938719) (lf 52232909938719)) (node (lf 3457325) (lf 1153024869035114522) (lf 3457325) (lf 3457325)))) (node (node (node (lf 204817) (lf 3408225) (lf 8191210149419573297200) (lf 204817)) (node (lf 3154485291) (lf 12080513076) (lf 3154485291) (lf 3154485291)) (node (lf 5973286981) (lf 1144040757645852748) (lf 5973286981) (lf 5973286981)) (node (lf 1958059) (lf 990906276626694156) (lf 1958059) (lf 1958059))) (node (node (lf 927828394254614662) (lf 12080685108) (lf 999920076172542012) (lf 927828394254614662)) (node (lf 62125695688749) (lf 17046683738) (lf 62125695688749) (lf 62125695688749)) (node (lf 53331750412361) (lf 1022425976460066828) (lf 53331750412361) (lf 53331750412361)) (node (lf 7852564533) (lf 1153043559927758862) (lf 7852564533) (lf 7852564533))) (node (node (lf 3825410071) (lf 102263507337262) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813353) (lf 9371981911925203976236) (lf 31339772813353) (lf 31339772813353)) (node (lf 122610110881991) (lf 1022425978070679588) (lf 122610110881991) (lf 122610110881991)) (node (lf 3211529) (lf 7010501420816051503126) (lf 3211529) (lf 3211529))) (node (node (lf 794649) (lf 139647037456480) (lf 794649) (lf 794649)) (node (lf 69823216672799) (lf 1144013269855240244) (lf 69823216672799) (lf 69823216672799)) (node (lf 53332690018385) (lf 1022435875822960708) (lf 53332690018385) (lf 53332690018385)) (node (lf 3277113) (lf 7010555471708161441828) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1384593) (lf 3260777) (lf 8191327243009885143088) (lf 1384593)) (node (lf 33538124898341) (lf 113262180548666) (lf 33538124898341) (lf 33538124898341)) (node (lf 5302214667) (lf 1035944470044786772) (lf 5302214667) (lf 5302214667)) (node (lf 8389500973) (lf 7010438366023221690382) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940557) (lf 13825064967) (lf 999920076306759742) (lf 14026940557)) (node (lf 3557187619) (lf 6862963501421172195358) (lf 3557187619) (lf 3557187619)) (node (lf 1728595) (lf 936826794463068174) (lf 1728595) (lf 1728595)) (node (lf 1040507) (lf 6936768486617095995412) (lf 1040507) (lf 1040507))) (node (node (lf 50031738707987) (lf 98965106638900) (lf 50031738707987) (lf 50031738707987)) (node (lf 94905178124557991190806554) (lf 113255738097710) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691792317210304249880) (lf 124805710676006) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3195157) (lf 990893083158052886) (lf 3195157) (lf 3195157))) (node (node (lf 88255274378863047984037892) (lf 116558836432926) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1441185969646010416) (lf 138546787336246) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 57731139018789) (lf 140751447810128) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490115) (lf 8191291207615796346916) (lf 3490115) (lf 3490115)))))) (node (node (node (node (node (lf 90119) (lf 3342661) (lf 140752253648932) (lf 90119)) (node (lf 125906229436579) (lf 126454441230366) (lf 125906229436579) (lf 125906229436579)) (node (lf 13624713411) (lf 1144039658134208566) (lf 13624713411) (lf 13624713411)) (node (lf 129757741859012) (lf 124809066119256) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 7379454317793767374980) (lf 3506539) (lf 999895881279586352) (lf 7379454317793767374980)) (node (lf 33538124849165) (lf 125356808634426) (lf 33538124849165) (lf 33538124849165)) (node (lf 113263322349706) (lf 117654187360342) (lf 113263322349706) (lf 113263322349706)) (node (lf 138554371768492) (lf 1153003977508569102) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 1812111379) (lf 1106010) (lf 891820485338775620) (lf 1812111379)) (node (lf 3959840787) (lf 1144001175226794014) (lf 3959840787) (lf 3959840787)) (node (lf 6107586579) (lf 140752723230734) (lf 6107586579) (lf 6107586579)) (node (lf 2056379) (lf 8191147083631627206676) (lf 2056379) (lf 2056379))) (node (node (lf 102815008776331) (lf 102263507337270) (lf 102815008776331) (lf 102815008776331)) (node (lf 103916399648923) (lf 1135023662652096558) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368537) (lf 846773495223779376) (lf 14564368537) (lf 14564368537)) (node (lf 3162391) (lf 8191201127926667378710) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597575) (lf 3539279) (lf 7674728331454972461094) (lf 1597575)) (node (lf 88859811084653856798556166) (lf 11543642156) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 8412670170696942895236) (lf 8412679170193105797178) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 57731273498665) (lf 6493947545257412608012) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 13624369291) (lf 3219847) (lf 990900782021263416) (lf 13624369291)) (node (lf 103915728511117) (lf 117661569302606) (lf 103915728511117) (lf 103915728511117)) (node (lf 100949364644900102929465414) (lf 125351842578528) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129454063665) (lf 7674638246268285353998) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182981044251920580612) (lf 16912523388) (lf 140750776762438) (lf 10182981044251920580612)) (node (lf 93091568025198314593337364) (lf 1144001175227203614) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 119311307530389) (lf 1022401787874983958) (lf 119311307530389) (lf 119311307530389)) (node (lf 14093884496544902529118) (lf 8191210134026410508308) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375596047) (lf 125353251864652) (lf 6375596047) (lf 6375596047)) (node (lf 68723570810925) (lf 963869282075590708) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332690034767) (lf 1022420481854636088) (lf 53332690034767) (lf 53332690034767)) (node (lf 3195173) (lf 6936768489915630878746) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1105927) (lf 3293529) (lf 7231970450385677025328) (lf 1105927)) (node (lf 3825606697) (lf 17046683694) (lf 3825606697) (lf 3825606697)) (node (lf 127008023109831) (lf 116555749425228) (lf 127008023109831) (lf 127008023109831)) (node (lf 811051) (lf 7674674273965792755724) (lf 811051) (lf 811051))) (node (node (lf 81604190059559036492267526) (lf 10604290078) (lf 7674737350748855124028) (lf 81604190059559036492267526)) (node (lf 26941189316623) (lf 14362083414) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 1022395190134030348) (lf 131405532684431) (lf 131405532684431)) (node (lf 111830139851395718072385586) (lf 1153025967741452302) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 84023517546408279848181766) (lf 86870344990750) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 846777897163456660) (lf 837764095133827116) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 65427317923927) (lf 1022425977399590938) (lf 65427317923927) (lf 65427317923927)) (node (lf 3162371) (lf 140747421319188) (lf 3162371) (lf 3162371))) (node (node (lf 122606218043535) (lf 8926265434) (lf 122606218043535) (lf 122606218043535)) (node (lf 4228309023) (lf 9371909858729212428340) (lf 4228309023) (lf 4228309023)) (node (lf 69825364418591) (lf 140752723607612) (lf 69825364418591) (lf 69825364418591)) (node (lf 3522863) (lf 8191291202118238208026) (lf 3522863) (lf 3522863)))) (node (node (node (lf 598057) (lf 3391845) (lf 1153029268558086192) (lf 598057)) (node (lf 3154468875) (lf 13825065014) (lf 3154468875) (lf 3154468875)) (node (lf 13490512069) (lf 113257214591054) (lf 13490512069) (lf 13490512069)) (node (lf 1663147) (lf 120955675148300) (lf 1663147) (lf 1663147))) (node (node (lf 5435957263) (lf 442375) (lf 7674737351848366751806) (lf 5435957263)) (node (lf 7583703057) (lf 17046683744) (lf 7583703057) (lf 7583703057)) (node (lf 62128917192777) (lf 124803965845516) (lf 62128917192777) (lf 62128917192777)) (node (lf 7986798679) (lf 1153006176934510612) (lf 7986798679) (lf 7986798679))) (node (node (lf 466969) (lf 117656670355502) (lf 466969) (lf 466969)) (node (lf 12416622761) (lf 102258474139694) (lf 12416622761) (lf 12416622761)) (node (lf 999917878962176150) (lf 124805576458276) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3178765) (lf 7674593214670058078230) (lf 3178765) (lf 3178765))) (node (node (lf 11208532131) (lf 1135032459349426276) (lf 11208532131) (lf 11208532131)) (node (lf 139650796044446) (lf 102262098051126) (lf 139650796044446) (lf 139650796044446)) (node (lf 1859683) (lf 1022431477910601798) (lf 1859683) (lf 1859683)) (node (lf 3473723) (lf 7010591500505180471332) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548875) (lf 3260743) (lf 990888686185218086) (lf 548875)) (node (lf 6641602578041397330052) (lf 11543101484) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161633475) (lf 139646433361974) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 17181925596) (lf 1892455) (lf 1892455))) (node (node (lf 2885787659) (lf 3441009) (lf 7674692312553558081592) (lf 2885787659)) (node (lf 90673421184014633310388236) (lf 139650460008506) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 12249124497688531386436) (lf 1144031961552781398) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 7584211023) (lf 7674539167076483022862) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 1106016) (lf 936856481612562500) (lf 10403094675)) (node (lf 12550824099) (lf 9297996769550045495326) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 1022408384810631188) (lf 14430134467) (lf 14430134467)) (node (lf 1711436586065756220) (lf 7010591491709087449108) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 102265185853578) (lf 125353251864630) (lf 102265185853578) (lf 102265185853578)) (node (lf 9224227824150619963546) (lf 6443188270) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12765696389844703002650) (lf 936845486160740400) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3293463) (lf 8191210135125922136086) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335443) (lf 3260753) (lf 1153035864956862502) (lf 1335443)) (node (lf 1035920284480454790) (lf 442414) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 47834058006599) (lf 1135009369000984634) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227497) (lf 738667311682322444) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 9887797105876965343236) (lf 3441021) (lf 1153035866164822072) (lf 9887797105876965343236)) (node (lf 130304812884133) (lf 13825343566) (lf 130304812884133) (lf 130304812884133)) (node (lf 114912858300559) (lf 1144040757645852768) (lf 114912858300559) (lf 114912858300559)) (node (lf 13577312605488242360368) (lf 1153018271159943182) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117110136283283) (lf 17046741118) (lf 999920077514719312) (lf 117110136283283)) (node (lf 101716973740181) (lf 1144001175227334686) (lf 101716973740181) (lf 101716973740181)) (node (lf 121510599237829) (lf 1022420479572934678) (lf 121510599237829) (lf 121510599237829)) (node (lf 115457101795695841518534718) (lf 7674728321559367811092) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 52228882915351) (lf 113258758094926) (lf 52228882915351) (lf 52228882915351)) (node (lf 139100906021037) (lf 9371783757939645825076) (lf 139100906021037) (lf 139100906021037)) (node (lf 69825498701911) (lf 1022431476971077688) (lf 69825498701911) (lf 69825498701911)) (node (lf 3162407) (lf 990888685379911706) (lf 3162407) (lf 3162407)))) (node (node (node (lf 581639) (lf 3440987) (lf 990895283926171696) (lf 581639)) (node (lf 11879653543) (lf 113261777895476) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489772093574) (lf 125351037239372) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1941731) (lf 7010609501709550452748) (lf 1941731) (lf 1941731))) (node (node (lf 87420906365067) (lf 11543814188) (lf 990906279847919676) (lf 87420906365067)) (node (lf 34637770711055) (lf 138552827412566) (lf 34637770711055) (lf 34637770711055)) (node (lf 8781587041621250719886) (lf 1022407284762116108) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859763) (lf 1153029266276384782) (lf 1859763) (lf 1859763))) (node (node (lf 711652314142883974) (lf 837764097616855084) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 34638307581975) (lf 927836088755142700) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232641372183) (lf 124804905369626) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 7674539171474529533974) (lf 3326211) (lf 3326211))) (node (node (lf 999886538786652302) (lf 126452897726560) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 8523341855) (lf 1135006070466150452) (lf 8523341855) (lf 8523341855)) (node (lf 122609976598687) (lf 1022431477373730878) (lf 122609976598687) (lf 122609976598687)) (node (lf 3522869) (lf 120956614672410) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1384583) (lf 3539301) (lf 1153030368069730352) (lf 1384583)) (node (lf 12550774955) (lf 786486) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 1026933972255146062) (lf 14564270277) (lf 14564270277)) (node (lf 8389533805) (lf 7674512145478718750734) (lf 8389533805) (lf 8389533805))) (node (node (lf 401425) (lf 12482723847) (lf 990906279982137406) (lf 401425)) (node (lf 97318323159184) (lf 139653278580836) (lf 97318323159184) (lf 97318323159184)) (node (lf 101553901350691461298454544) (lf 1022407284896333838) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17248755897) (lf 7231862348601457147924) (lf 17248755897) (lf 17248755897))) (node (node (lf 12416393367) (lf 9060483118) (lf 12416393367) (lf 12416393367)) (node (lf 34638710399003) (lf 139646432886830) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 1022420480646676518) (lf 1777753) (lf 1777753)) (node (lf 3293453) (lf 7231916392896497319958) (lf 3293453) (lf 3293453))) (node (node (lf 8338730055520019054755) (lf 94568603549726) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 516157) (lf 1144027563506122806) (lf 516157) (lf 516157)) (node (lf 1876195) (lf 124807858159686) (lf 1876195) (lf 1876195)) (node (lf 3350935) (lf 7674692301558441803812) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391821) (lf 7674674288259443916838) (lf 77978150488493595035746308)) (node (lf 8412526040113757855876) (lf 11543347244) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55531042086981) (lf 927843784262795322) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 6493893502061884063756) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9597722763) (lf 3391859) (lf 1153024871048380472) (lf 9597722763)) (node (lf 103915728511147) (lf 737356) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 125351037239386) (lf 1695823) (lf 1695823)) (node (lf 7449927727) (lf 1153006176531857422) (lf 7449927727) (lf 7449927727))) (node (node (lf 12013723795) (lf 15436128358) (lf 120959433244740) (lf 12013723795)) (node (lf 33538661834773) (lf 954849989938020382) (lf 33538661834773) (lf 33538661834773)) (node (lf 48933972254741) (lf 1022421578950361108) (lf 48933972254741) (lf 48933972254741)) (node (lf 141304224653501) (lf 1153022669609173012) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 2080595991) (lf 102263641866298) (lf 2080595991) (lf 2080595991)) (node (lf 4094124085) (lf 138546787385390) (lf 4094124085) (lf 4094124085)) (node (lf 16913244372) (lf 120958091026480) (lf 16913244372) (lf 16913244372)) (node (lf 3244315) (lf 990906277297782806) (lf 3244315) (lf 3244315)))) (node (node (node (lf 106501) (lf 3473749) (lf 7010591507102250238000) (lf 106501)) (node (lf 1384489) (lf 14227767342) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 1026922977138868282) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893027) (lf 6936768482219049484300) (lf 893027) (lf 893027))) (node (node (lf 774698310208405636) (lf 3359103) (lf 999900279326097464) (lf 774698310208405636)) (node (lf 8707709976289488486564) (lf 14227816532) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131406606508239) (lf 9371981942711529554020) (lf 131406606508239) (lf 131406606508239)) (node (lf 958547) (lf 8191183109130111352846) (lf 958547) (lf 958547))) (node (node (lf 954862087049461892) (lf 86870344515614) (lf 140751447851088) (lf 954862087049461892)) (node (lf 103916265447589) (lf 94565516558380) (lf 103916265447589) (lf 103916265447589)) (node (lf 990910679573217476) (lf 1022435872735952918) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 140203773386943) (lf 8191291198819703324692) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 52231030431767) (lf 1135020364721520718) (lf 52231030431767) (lf 52231030431767)) (node (lf 138551150198956) (lf 1144013269854945332) (lf 138551150198956) (lf 138551150198956)) (node (lf 69825498701855) (lf 1022421581634715708) (lf 69825498701855) (lf 69825498701855)) (node (lf 3375405) (lf 1153022670011826202) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1630343) (lf 3162463) (lf 7231979457584931782704) (lf 1630343)) (node (lf 12416589993) (lf 12080382004) (lf 12416589993) (lf 12416589993)) (node (lf 5973286983) (lf 1135032458745249868) (lf 5973286983) (lf 5973286983)) (node (lf 1958115) (lf 1153024868095590412) (lf 1958115) (lf 1958115))) (node (node (lf 7600770206283894702214) (lf 376839) (lf 990910677894496316) (lf 7600770206283894702214)) (node (lf 91277957943850287122137102) (lf 15435874394) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1712209) (lf 1022420478901846028) (lf 1712209) (lf 1712209)) (node (lf 8389566549) (lf 1153040261392826382) (lf 8389566549) (lf 8389566549))) (node (node (lf 963857191810515078) (lf 1135001673023848492) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 93696104730988573316399126) (lf 1135001672419639340) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 122610110882003) (lf 1022420480512458788) (lf 122610110882003) (lf 122610110882003)) (node (lf 3547567) (lf 1153006177068728342) (lf 3547567) (lf 3547567))) (node (node (lf 253977) (lf 138547525812320) (lf 253977) (lf 253977)) (node (lf 69823216705583) (lf 9298194940028278063156) (lf 69823216705583) (lf 69823216705583)) (node (lf 122609909481630) (lf 140754334236734) (lf 122609909481630) (lf 122609909481630)) (node (lf 3473719) (lf 140747823972378) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1384581) (lf 3457383) (lf 936845486496284720) (lf 1384581)) (node (lf 837764100167843978) (lf 16912449590) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 6107537483) (lf 116555749474388) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 6493929531958414721038) (lf 7315693645) (lf 7315693645))) (node (node (lf 11879456911) (lf 1105996) (lf 990910678028714046) (lf 11879456911)) (node (lf 1466419) (lf 16912449648) (lf 1466419) (lf 1466419)) (node (lf 14027440272) (lf 1022420479036063758) (lf 14027440272) (lf 14027440272)) (node (lf 1769656) (lf 6936723450620822208532) (lf 1769656) (lf 1769656))) (node (node (lf 14564139161) (lf 138547391594542) (lf 14564139161) (lf 14564139161)) (node (lf 94905178124558541550665754) (lf 6443073582) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 103971162662587912732344344) (lf 936839988602601510) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3244303) (lf 792716004769005590) (lf 3244303) (lf 3244303))) (node (node (lf 55528894308389) (lf 102265185058846) (lf 55528894308389) (lf 55528894308389)) (node (lf 499769) (lf 117655261069366) (lf 499769) (lf 499769)) (node (lf 1876069) (lf 124809335406672) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 7674728330355460833316) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1597573) (lf 3408207) (lf 7674701309857208188966) (lf 1597573)) (node (lf 30239724199971) (lf 11543461932) (lf 30239724199971) (lf 30239724199971)) (node (lf 97926681115943860034904068) (lf 8412670162993851039802) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 130857387704486) (lf 7231790286609372577804) (lf 130857387704486) (lf 130857387704486))) (node (node (lf 10403045515) (lf 3252619) (lf 1153025970560024632) (lf 10403045515)) (node (lf 103915460059277) (lf 917580) (lf 103915460059277) (lf 103915460059277)) (node (lf 61029271347279) (lf 126451354222682) (lf 61029271347279) (lf 61029271347279)) (node (lf 17114718439) (lf 7674593210272011567118) (lf 17114718439) (lf 17114718439))) (node (node (lf 7748434236364146507923) (lf 1089648) (lf 1153035867104346182) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 86867861782558) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308434414017740820) (lf 1022435872601735188) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 1153060609606910140) (lf 8191201126827155750932) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 2080563215) (lf 1135009369605242938) (lf 2080563215) (lf 2080563215)) (node (lf 68723570860085) (lf 1135033558256893998) (lf 68723570860085) (lf 68723570860085)) (node (lf 16913244372) (lf 140749300326448) (lf 16913244372) (lf 16913244372)) (node (lf 3244321) (lf 140752253534230) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1155205) (lf 3178841) (lf 8191183127821809025072) (lf 1155205)) (node (lf 7046766631) (lf 15301640238) (lf 7046766631) (lf 7046766631)) (node (lf 127007486189767) (lf 113256140750924) (lf 127007486189767) (lf 127007486189767)) (node (lf 1007727) (lf 990888684440387596) (lf 1007727) (lf 1007727))) (node (node (lf 94567664820356) (lf 3473791) (lf 855787290273235004) (lf 94567664820356)) (node (lf 8707709976289488437388) (lf 14227996756) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 113813078204559) (lf 9372081023002843512934) (lf 113813078204559) (lf 113813078204559)) (node (lf 974899) (lf 8191201123528620867598) (lf 974899) (lf 974899))) (node (node (lf 47832447049751) (lf 86870344810526) (lf 122060555485278) (lf 47832447049751)) (node (lf 846777897163571364) (lf 9371756731943835041836) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 990910679573102740) (lf 1022408385213284378) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 9445881521099197104318) (lf 120956212019220) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 105014032031887) (lf 1144030862041055239) (lf 105014032031887) (lf 105014032031887)) (node (lf 4228341807) (lf 9371873829932193398836) (lf 4228341807) (lf 4228341807)) (node (lf 69825364451407) (lf 1022435875286089788) (lf 69825364451407) (lf 69825364451407)) (node (lf 3359023) (lf 7674701303260138422298) (lf 3359023) (lf 3359023)))) (node (node (node (lf 335889) (lf 3473761) (lf 1153025970023153712) (lf 335889)) (node (lf 3020251171) (lf 138550545711156) (lf 3020251171) (lf 3020251171)) (node (lf 7047028805) (lf 139646433361996) (lf 7047028805) (lf 7047028805)) (node (lf 1859787) (lf 1153035863212032012) (lf 1859787) (lf 1859787))) (node (node (lf 1187857) (lf 12080021511) (lf 120958896373820) (lf 1187857)) (node (lf 7583703087) (lf 15301640288) (lf 7583703087) (lf 7583703087)) (node (lf 62127843434569) (lf 1022431474018287628) (lf 62127843434569) (lf 62127843434569)) (node (lf 7852433461) (lf 5682272796012252938260) (lf 7852433461) (lf 7852433461))) (node (node (lf 5972893719) (lf 8926101550) (lf 5972893719) (lf 5972893719)) (node (lf 3825655849) (lf 1135001672419770412) (lf 3825655849) (lf 3825655849)) (node (lf 122610110881943) (lf 936838889090973732) (lf 122610110881943) (lf 122610110881943)) (node (lf 3227913) (lf 7674584207470803320854) (lf 3227913) (lf 3227913))) (node (node (lf 794641) (lf 1035953267547095140) (lf 794641) (lf 794641)) (node (lf 69823216607263) (lf 9372080995515052818484) (lf 69823216607263) (lf 69823216607263)) (node (lf 6510338137) (lf 124809335308356) (lf 6510338137) (lf 6510338137)) (node (lf 3309881) (lf 7231916400593078714404) (lf 3309881) (lf 3309881)))) (node (node (node (lf 1646737) (lf 3309929) (lf 1153040263674527792) (lf 1646737)) (node (lf 33538124898317) (lf 116560715481146) (lf 33538124898317) (lf 33538124898317)) (node (lf 6107521091) (lf 9298194957620464107604) (lf 6107521091) (lf 6107521091)) (node (lf 7315497005) (lf 7305586271203111387150) (lf 7315497005) (lf 7315497005))) (node (node (lf 14027202705) (lf 13825531982) (lf 140752253861950) (lf 14027202705)) (node (lf 3959873587) (lf 9297933719155262193694) (lf 3959873587) (lf 3959873587)) (node (lf 5839167571) (lf 1022431474152505358) (lf 5839167571) (lf 5839167571)) (node (lf 1007707) (lf 7010555462912068419604) (lf 1007707) (lf 1007707))) (node (node (lf 50031738707979) (lf 1026919680013271092) (lf 50031738707979) (lf 50031738707979)) (node (lf 105016045559987) (lf 113256140750894) (lf 105016045559987) (lf 105016045559987)) (node (lf 14564384981) (lf 140752723427366) (lf 14564384981) (lf 14564384981)) (node (lf 3227925) (lf 8191183113528157863958) (lf 3227925) (lf 3227925))) (node (node (lf 88255274414891845003001860) (lf 117658348077086) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1597507) (lf 7516979254) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 140752723771472) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178821) (lf 936838889426518052) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155655) (lf 3162439) (lf 1153043561404153892) (lf 155655)) (node (lf 99517413531813) (lf 10604118046) (lf 99517413531813) (lf 99517413531813)) (node (lf 14161584323) (lf 1135033558256894006) (lf 14161584323) (lf 14161584323)) (node (lf 129757741858980) (lf 124809469722718) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 1138699) (lf 3285391) (lf 1153043562209460272) (lf 1138699)) (node (lf 59927477723149) (lf 126456320278586) (lf 59927477723149) (lf 59927477723149)) (node (lf 44535388921869) (lf 117655261102166) (lf 44535388921869) (lf 44535388921869)) (node (lf 1957999) (lf 6493947546356924235790) (lf 1957999) (lf 1957999))) (node (node (lf 5570207763) (lf 786437) (lf 7969930296323065118788) (lf 5570207763)) (node (lf 12550840499) (lf 8412526032412612132894) (lf 12550840499) (lf 12550840499)) (node (lf 14430150867) (lf 140754333843470) (lf 14430150867) (lf 14430150867)) (node (lf 2072701) (lf 792714905257377812) (lf 2072701) (lf 2072701))) (node (node (lf 837756402512576650) (lf 8926101558) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105015911276699) (lf 117653784674350) (lf 105015911276699) (lf 105015911276699)) (node (lf 977398781112287384) (lf 1130506872374657072) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 3211543) (lf 1153024868766679062) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1204363) (lf 3178833) (lf 990906278371524646) (lf 1204363)) (node (lf 88859811120682653817520134) (lf 138550008840236) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026937276495052932) (lf 9298122885732774887482) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129454243913) (lf 6493992581253686394892) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 990906279579484216) (lf 7453250302387237781643)) (node (lf 130304812916909) (lf 13825163342) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364581849158054887438) (lf 1135032458745249888) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 13577312605488510992464) (lf 7969786151448175050766) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 83418980840614172431630340) (lf 16912449543) (lf 990910679236673616) (lf 83418980840614172431630340)) (node (lf 93091568007182266614972436) (lf 8486529181489698734110) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 121510330785989) (lf 1022407285433204758) (lf 121510330785989) (lf 121510330785989)) (node (lf 14093884496544902529086) (lf 855765300040679444) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6375858207) (lf 8926396492) (lf 6375858207) (lf 6375858207)) (node (lf 11658900734477227950124) (lf 98963563135028) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 69825498701915) (lf 1022421581366280248) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227941) (lf 7010555466210603302938) (lf 3227941) (lf 3227941)))) (node (node (node (lf 122887) (lf 3342681) (lf 7305757426680649449520) (lf 122887)) (node (lf 7046832169) (lf 12080037940) (lf 7046832169) (lf 7046832169)) (node (lf 7896134315035445444742) (lf 1135023662652096588) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 614443) (lf 990893082486964236) (lf 614443) (lf 614443))) (node (node (lf 81605370651179753903570950) (lf 10603446279) (lf 990900782289698876) (lf 81605370651179753903570950)) (node (lf 61026184060967) (lf 125358687682646) (lf 61026184060967) (lf 61026184060967)) (node (lf 131406606491791) (lf 1022398488668962828) (lf 131406606491791) (lf 131406606491791)) (node (lf 2056419) (lf 7305793436785970806798) (lf 2056419) (lf 2056419))) (node (node (lf 118207768879251) (lf 1134993976442454046) (lf 118207768879251) (lf 118207768879251)) (node (lf 34638441930791) (lf 837764096207568940) (lf 34638441930791) (lf 34638441930791)) (node (lf 52232775720983) (lf 1022431474957811738) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195139) (lf 6493947550754970746902) (lf 3195139) (lf 3195139))) (node (node (lf 122608365592727) (lf 9060483162) (lf 122608365592727) (lf 122608365592727)) (node (lf 8523341879) (lf 98963563429940) (lf 8523341879) (lf 8523341879)) (node (lf 69825364353055) (lf 140750105829436) (lf 69825364353055) (lf 69825364353055)) (node (lf 3309873) (lf 936833391868379162) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760605869320014184452) (lf 3424613) (lf 7674737344151785357360) (lf 79791760605869320014184452)) (node (lf 3959775267) (lf 14227767350) (lf 3959775267) (lf 3959775267)) (node (lf 14027399367) (lf 1026933971449806926) (lf 14027399367) (lf 14027399367)) (node (lf 9224444023323630321834) (lf 140752253452300) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 139277) (lf 1105974) (lf 8191246185913173721150) (lf 139277)) (node (lf 91882494582086001678942224) (lf 126459138850916) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192721) (lf 1022398488803180558) (lf 62128917192721) (lf 62128917192721)) (node (lf 7986798647) (lf 6493992585651732906004) (lf 7986798647) (lf 7986798647))) (node (node (lf 729113) (lf 117653515911175) (lf 729113) (lf 729113)) (node (lf 12416622745) (lf 116553870131246) (lf 12416622745) (lf 12416622745)) (node (lf 972895731106496662) (lf 140752723410980) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3195149) (lf 6789194535126662774806) (lf 3195149) (lf 3195149))) (node (node (lf 12013838499) (lf 138547391594608) (lf 12013838499) (lf 12013838499)) (node (lf 139650796044446) (lf 1144016568389681206) (lf 139650796044446) (lf 139650796044446)) (node (lf 827491) (lf 1022435875957178438) (lf 827491) (lf 827491)) (node (lf 3506491) (lf 7674674287159932289060) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 286739) (lf 3293511) (lf 792724800862027814) (lf 286739)) (node (lf 8412490009117514285188) (lf 98967589650476) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8338874188302428700867) (lf 927843783054819386) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65427989127239) (lf 124809468772446) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 1812062219) (lf 3457393) (lf 990895284463042616) (lf 1812062219)) (node (lf 90673421238059478307651596) (lf 13825065036) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 100344827885064449117683724) (lf 8486529212276024311894) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7584210991) (lf 990876589946519566) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013707411) (lf 15301910628) (lf 1153035866970128452) (lf 12013707411)) (node (lf 12550824083) (lf 86868935409694) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 1022413882368851988) (lf 14430134419) (lf 14430134419)) (node (lf 1711436586065690684) (lf 7674674278363839266836) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 102264984453258) (lf 8926396470) (lf 102264984453258) (lf 102264984453258)) (node (lf 9224218816401005428890) (lf 7516930094) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 12765696389844702937114) (lf 1022431476434206768) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3326231) (lf 1153025968278323222) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597587) (lf 3342673) (lf 1153043561538371622) (lf 1597587)) (node (lf 1035920284480454790) (lf 12482723886) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 56630687899719) (lf 1144016568389943354) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282128667113555558440) (lf 1153011673955860492) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 999920075904106552) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 138552290541646) (lf 130303739076749) (lf 130303739076749)) (node (lf 122609573945543) (lf 138546787516512) (lf 122609573945543) (lf 122609573945543)) (node (lf 13577312604388730732592) (lf 7010591488410552565774) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 810731505810817156) (lf 17046683655) (lf 120960238551120) (lf 810731505810817156)) (node (lf 103915996995749) (lf 954857684640055340) (lf 103915996995749) (lf 103915996995749)) (node (lf 121510599237781) (lf 1022424877619511318) (lf 121510599237781) (lf 121510599237781)) (node (lf 141304358887647) (lf 1153029266679037972) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 34636696870927) (lf 113258623926350) (lf 34636696870927) (lf 34636696870927)) (node (lf 139100905971885) (lf 927840484519936052) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332690001951) (lf 124809335210040) (lf 53332690001951) (lf 53332690001951)) (node (lf 3211559) (lf 8191147086930162090010) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1171591) (lf 3473755) (lf 8191201142220318539824) (lf 1171591)) (node (lf 12416524455) (lf 116560312827956) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 7516979276) (lf 1646665) (lf 1646665)) (node (lf 2056429) (lf 7674692288364302270476) (lf 2056429) (lf 2056429))) (node (node (lf 113810124972175) (lf 11543830572) (lf 8191291220809935880252) (lf 113810124972175)) (node (lf 91276186993368266130636814) (lf 139652339056726) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8781650092566125297806) (lf 1022408384273760268) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1728691) (lf 1153030365788028942) (lf 1728691) (lf 1728691))) (node (node (lf 7895918115861830975622) (lf 94567060471852) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93694038668630720082395158) (lf 8486457131592242069548) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 103367511432038939215151174) (lf 1022408385884373028) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3416479) (lf 990876590483390486) (lf 3416479) (lf 3416479))) (node (node (lf 999903581552459926) (lf 8926396512) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 34638576148527) (lf 1144013269855109172) (lf 34638576148527) (lf 34638576148527)) (node (lf 140202699579551) (lf 1022435875420307518) (lf 140202699579551) (lf 140202699579551)) (node (lf 3359031) (lf 140752253567002) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1646727) (lf 3359079) (lf 7969930285327948841008) (lf 1646727)) (node (lf 11611234443) (lf 15301640246) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 1035941171509903438) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 8191020979543525720078) (lf 7584194637) (lf 7584194637))) (node (node (lf 663569) (lf 12483354682) (lf 8191291221909447508030) (lf 663569)) (node (lf 11879678096) (lf 15435956326) (lf 11879678096) (lf 11879678096)) (node (lf 14027440328) (lf 1022408384407977998) (lf 14027440328) (lf 14027440328)) (node (lf 2097368) (lf 7674584206371291693076) (lf 2097368) (lf 2097368))) (node (node (lf 14563877015) (lf 125353251864622) (lf 14563877015) (lf 14563877015)) (node (lf 33539064487963) (lf 1026922976333217838) (lf 33539064487963) (lf 33539064487963)) (node (lf 53332287348821) (lf 1022421580158320678) (lf 53332287348821) (lf 53332287348821)) (node (lf 3326221) (lf 7674638250666331865110) (lf 3326221) (lf 3326221))) (node (node (lf 1351717) (lf 10603577374) (lf 1351717) (lf 1351717)) (node (lf 516153) (lf 116555749425206) (lf 516153) (lf 516153)) (node (lf 1892579) (lf 140752723689542) (lf 1892579) (lf 1892579)) (node (lf 3375425) (lf 990895283120865316) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3457357) (lf 828753597881057318) (lf 1138821)) (node (lf 1368103) (lf 113261241024556) (lf 1368103) (lf 1368103)) (node (lf 97926090784102505085681668) (lf 927843785336537146) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 7674485122781442850828) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403029131) (lf 3424627) (lf 7674701319752812838968) (lf 10403029131)) (node (lf 97318390292621) (lf 786508) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535523139599) (lf 7516979290) (lf 44535523139599) (lf 44535523139599)) (node (lf 8523735119) (lf 6789140487533087719438) (lf 8523735119) (lf 8523735119))) (node (node (lf 14161207443) (lf 15435874311) (lf 140752253911108) (lf 14161207443)) (node (lf 33538930286629) (lf 963857187716382750) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308436063486623812) (lf 1022424877485293588) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 141304224522429) (lf 7010609506107596963860) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 2080595983) (lf 1026922978548154426) (lf 2080595983) (lf 2080595983)) (node (lf 4094124077) (lf 1135032458745249838) (lf 4094124077) (lf 4094124077)) (node (lf 1810644) (lf 124809335144496) (lf 1810644) (lf 1810644)) (node (lf 3277083) (lf 8191291199919214952470) (lf 3277083) (lf 3277083)))) (node (node (node (lf 172037) (lf 3490133) (lf 7231952435987167510576) (lf 172037)) (node (lf 2751782949) (lf 14362001454) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 1135009369001164858) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 7231916387398939181068) (lf 893003) (lf 893003))) (node (node (lf 79174300680324) (lf 3383707) (lf 1153043562746331192) (lf 79174300680324)) (node (lf 8707655931444491223180) (lf 14227865684) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 122609573945487) (lf 1135032458745348196) (lf 122609573945487) (lf 122609573945487)) (node (lf 958515) (lf 828740403741523982) (lf 958515) (lf 958515))) (node (node (lf 954862087250813060) (lf 86870344695838) (lf 999920078051590232) (lf 954862087250813060)) (node (lf 103916265447573) (lf 1135001672419229740) (lf 103916265447573) (lf 103916265447573)) (node (lf 990910679573217428) (lf 124809334931478) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 1153061709118554334) (lf 936830093333495828) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 87421577519247) (lf 1144027564110495822) (lf 87421577519247) (lf 87421577519247)) (node (lf 138551150149804) (lf 927840485727911988) (lf 138551150149804) (lf 138551150149804)) (node (lf 52232909938767) (lf 1022424880169648188) (lf 52232909938767) (lf 52232909938767)) (node (lf 3391789) (lf 7010609509406131847194) (lf 3391789) (lf 3391789)))) (node (node (node (lf 139271) (lf 3318163) (lf 7674701315354766327856) (lf 139271)) (node (lf 828759099802173604) (lf 125356405981236) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 7047028807) (lf 126451354222668) (lf 7047028807) (lf 7047028807)) (node (lf 2056431) (lf 7674701295563557027852) (lf 2056431) (lf 2056431))) (node (node (lf 927820697673220230) (lf 1105966) (lf 8191327249606954909756) (lf 927820697673220230)) (node (lf 1450033) (lf 917594) (lf 1450033) (lf 1450033)) (node (lf 53331750412365) (lf 1022421578413490188) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389566517) (lf 999920073085534222) (lf 8389566517) (lf 8389566517))) (node (node (lf 1677910037) (lf 98964972404782) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 1144008871808598060) (lf 1515577) (lf 1515577)) (node (lf 119311441748167) (lf 1022421580024102948) (lf 119311441748167) (lf 119311441748167)) (node (lf 3383707) (lf 6493992586751244533782) (lf 3383707) (lf 3383707))) (node (node (lf 253969) (lf 139646903238752) (lf 253969) (lf 253969)) (node (lf 69823216705567) (lf 9371981916323250487348) (lf 69823216705567) (lf 69823216705567)) (node (lf 139652943757470) (lf 1022425980218163268) (lf 139652943757470) (lf 139652943757470)) (node (lf 3522871) (lf 7674593222366639472676) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646725) (lf 3539303) (lf 1153035865627951152) (lf 1646725)) (node (lf 1417261) (lf 17046683702) (lf 1417261) (lf 1417261)) (node (lf 5302214723) (lf 1135023662652145748) (lf 5302214723) (lf 5302214723)) (node (lf 7315693613) (lf 6789077437138304417806) (lf 7315693613) (lf 7315693613))) (node (node (lf 14026940559) (lf 13825064965) (lf 8191327250706466537534) (lf 14026940559)) (node (lf 3691421747) (lf 17046683760) (lf 3691421747) (lf 3691421747)) (node (lf 114912791167120) (lf 1022424877082640398) (lf 114912791167120) (lf 114912791167120)) (node (lf 17181638840) (lf 7674593213570546450452) (lf 17181638840) (lf 17181638840))) (node (node (lf 1269787) (lf 139646903238702) (lf 1269787) (lf 1269787)) (node (lf 94905178124558541550600218) (lf 138546787221550) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12691760790363645214744) (lf 1022431475763118118) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260687) (lf 1153018271696814102) (lf 3260687) (lf 3260687))) (node (node (lf 55528894341157) (lf 10603823134) (lf 55528894341157) (lf 55528894341157)) (node (lf 499761) (lf 1144031961552699446) (lf 499761) (lf 499761)) (node (lf 59930430971941) (lf 1022439175163199568) (lf 59930430971941) (lf 59930430971941)) (node (lf 3547567) (lf 7674737337554715590692) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3440975) (lf 990896382766727206) (lf 1138823)) (node (lf 56628003266595) (lf 11543511084) (lf 56628003266595) (lf 56628003266595)) (node (lf 125908377182403) (lf 954865383100809274) (lf 125908377182403) (lf 125908377182403)) (node (lf 127008761233574) (lf 7674512144379207122956) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 11476787339) (lf 3309943) (lf 7674728341350577111096) (lf 11476787339)) (node (lf 103915728511141) (lf 16912449612) (lf 103915728511141) (lf 103915728511141)) (node (lf 52232238784527) (lf 1135033558256894042) (lf 52232238784527) (lf 52232238784527)) (node (lf 16040911055) (lf 990883187016384526) (lf 16040911055) (lf 16040911055))) (node (node (lf 1220629) (lf 917511) (lf 999920076843630662) (lf 1220629)) (node (lf 64325524299797) (lf 86868935524382) (lf 64325524299797) (lf 64325524299797)) (node (lf 12544308436063486509076) (lf 124809334915092) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 1153060609606779068) (lf 846758100785922068) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 4228112407) (lf 113258623778892) (lf 4228112407) (lf 4228112407)) (node (lf 4094074925) (lf 138546787516462) (lf 4094074925) (lf 4094074925)) (node (lf 16913244372) (lf 140752723509296) (lf 16913244372) (lf 16913244372)) (node (lf 3277089) (lf 999881587628425238) (lf 3277089) (lf 3277089)))) (node (node (node (lf 1220741) (lf 3211609) (lf 828759095439196208) (lf 1220741)) (node (lf 3288670245) (lf 15435874350) (lf 3288670245) (lf 3288670245)) (node (lf 118211393151171) (lf 1026933971449659468) (lf 118211393151171) (lf 118211393151171)) (node (lf 909387) (lf 1153018271025725452) (lf 909387) (lf 909387))) (node (node (lf 1171471) (lf 3506559) (lf 1153025970828460092) (lf 1171471)) (node (lf 26941189349415) (lf 138552693194836) (lf 26941189349415) (lf 26941189349415)) (node (lf 122609439694991) (lf 1144052852273938544) (lf 122609439694991) (lf 122609439694991)) (node (lf 811091) (lf 1153024868229808142) (lf 811091) (lf 811091))) (node (node (lf 84022336846697872777953286) (lf 86870479028254) (lf 140752388325470) (lf 84022336846697872777953286)) (node (lf 846777897163571348) (lf 954857684640120876) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1761367) (lf 1022413882771505178) (lf 1761367) (lf 1761367)) (node (lf 1148555359906676926) (lf 140752253517844) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 122606218076303) (lf 117656670437462) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228341791) (lf 954862084565925940) (lf 4228341791) (lf 4228341791)) (node (lf 52232909873183) (lf 124809335242812) (lf 52232909873183) (lf 52232909873183)) (node (lf 3408175) (lf 8191210137324945391642) (lf 3408175) (lf 3408175)))) (node (node (node (lf 598033) (lf 3490145) (lf 7674728336952530599984) (lf 598033)) (node (lf 3959791659) (lf 139650057355316) (lf 3959791659) (lf 3959791659)) (node (lf 5973352521) (lf 954876378217087054) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 990910674673270796) (lf 1859755) (lf 1859755))) (node (node (lf 1140973581) (lf 12080701492) (lf 140752253845564) (lf 1140973581)) (node (lf 3288703017) (lf 15435874400) (lf 3288703017) (lf 3288703017)) (node (lf 62128917192783) (lf 1022435872064864268) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523800679) (lf 6789077440436839301140) (lf 8523800679) (lf 8523800679))) (node (node (lf 204821) (lf 113258623778862) (lf 204821) (lf 204821)) (node (lf 3825655833) (lf 1144008871808729132) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 1022431475628900388) (lf 119311441649815) (lf 119311441649815)) (node (lf 3260681) (lf 990882088041611286) (lf 3260681) (lf 3260681))) (node (node (lf 1297089471254298640) (lf 1035953267681312868) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 140200551866527) (lf 954865381221548086) (lf 140200551866527) (lf 140200551866527)) (node (lf 6510338129) (lf 1022439174357893188) (lf 6510338129) (lf 6510338129)) (node (lf 3359035) (lf 7674638258362913259556) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1384601) (lf 3359083) (lf 999920075367235632) (lf 1384601)) (node (lf 33538393350181) (lf 117660227125306) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521035) (lf 1135023662652325972) (lf 6107521035) (lf 6107521035)) (node (lf 16980484325) (lf 7674521152677973508110) (lf 16980484325) (lf 16980484325))) (node (node (lf 936845489248256140) (lf 14228168788) (lf 1153043563148984382) (lf 936845489248256140)) (node (lf 3691405347) (lf 86866519244830) (lf 3691405347) (lf 3691405347)) (node (lf 6107603027) (lf 1022435872199081998) (lf 6107603027) (lf 6107603027)) (node (lf 1007675) (lf 7231916391796985692180) (lf 1007675) (lf 1007675))) (node (node (lf 10404224882845061103626) (lf 1026919680147488820) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105016045559979) (lf 113257214492718) (lf 105016045559979) (lf 105016045559979)) (node (lf 14564384969) (lf 1022418282294476848) (lf 14564384969) (lf 14564384969)) (node (lf 3277077) (lf 828744801788035094) (lf 3277077) (lf 3277077))) (node (node (lf 88255274414894044227608580) (lf 10603937822) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 4765294659) (lf 138546787385398) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 140751448006736) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195205) (lf 1153035864822644772) (lf 3195205) (lf 3195205)))))))
set_option maxRecDepth 524288 in
private def p37165 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19dc16c825b073e17fc145886711421ee294ac2d925294a7e17b835906a14a763e187e4a2fb45f436247bd916e1ef294dc2371af549f693e8066a533019c93e80b0a52f45dc3f7529584b60b42424c849116e21642f15293a3921232439c8731142207a948c57d0ac54a3e44888688ee3011c4518771018d4a3634886128ebb22743ae80668f4320bc0ef87ed0f4120ae276882b00cd497e033925f03f14a2e43388a111594a260b68084a50f156c2af81d2a50b49b42bc5283907a1e164518784912b22ac44a86c4a4d7077c9358788a5034a04092883f0ef722943bd528188b615ea93fc067015649f6933875aa4f7040c0a0519b8e06466a8dac16f02991d9e8da8766a4f3112c269527786a622ec3e9c8a10fa5225e45088970d8949d62bd92738eea210644e8840a4e31e64937c8a30ee149b6420926b913a1e72934c82924cf22943b3526588de1bba931c4110a2d498603381fb24bf1e943ad525d8af61d7e033875f108520ae3ae889d10551e9e44e87a6a4b703dc042514da29a0fea0c6c1750109062e0c68027031549668a986d50c6e1c2292bc3770fd2164a11fc23f03f1495633d83a30e1d1fa63f487f710a5494e381869d0e71494637f83d12451493e12f826703f11cae37e85a707821caa41cc8a1107149364308822a49703f404251d58fee1fa243ac89110e9192632491d50fc9474637f83d123a1492616c82d2916b22d43ef87278df61c9c35e8372a48f45dc45351858dfe0eec8e851518dfe0efc0bc915106ea191c8c252458a02168c2c552438dfe05e42d4858ea48303f427c808305e545461df9150a3cf19c48f3523f9156216a91ec8a7103722dc40d51db8bd2476a91dc6df0d221c92900c85f240148e631186a88f23228c3c852378ebe019a3eec8570fb91d5e3ab87b4a46b1a2c3924883910619223a7c74f115148ce26c86aaa3a71bf445a88b90eae1d3c453884b23a618dc38751ed8dfa11d433c91eca437486c41c5231916e2122900c6fd0b1e163431f9200a45f1bec395522d8d2e1caa915c8a911561fc2914c6e30e51217e37c88b511721d5c3a788a7109648a23a9c75310bd48a62c7858d0c6e1ad4384522782260552912c68b0dc61c92911c5090a1600ca910c70507be1cfa177d1c50f790bae177807b05d5487e05f84cea43b1a6437d86e307b21c9a90dc8a11175486624184810065485e37d86df0d221c9a30bc5e90c2d18862f7869f088a188290ac24b0c0d08b62f785f3045921fe3ab887f0c91220632482d1110222ac3df52138c92229c45b887ea42317b48c5860690a31d4c428520f8b7a1bec9068709114e1d5c42488b522d548362de84790d2e1bec35886b50e4a13d42c5520b9156212a904c72509eb13d44255207805e0622902c3ad0d060ad2901c2e10d5147868f088baa4031aec39251ff8be217cc01951fd915e205e4488816a3f7135426751f98306061401951f78d5247d645488ab111547ce8a58888a3e319c48ee86a90f7a22dc44451ef88ea1bec8f6c8b90e9e212c45a8757114e1c2435a858aa3d71a2c8f4c6fb0e4d479e17086aaa3cb17b433f8606a3af07a411947e18bda1a0415747c5a38a22d23aac7550f891d4637d872d11761d443e988b90e9e1f8413182fd23ae0dcc8f1c3f306a11f063e091e1914221ca8efc26305a1477612d82db05a145568aa8648a3b710c430b51d981f20bc28ebc72d23820b428eac8911105474e37e858b0d6a1c328e8c2fd06e5473e31c86470d560b0425451cd84c60bf41bd47258df61c928e5c58b0922472642488b71025471e42491c5916e229a8e1c6fb0e5a470416a47c391221f0a8e0c7c3112222f28dfc0670fb61d7e443875ea37b100c22451bb8082092c0f28210a373014c126822a816b00f415280b4a36f1dec8dac8a50f3546ce088810f0da146c61838388a35f155436851ad807e05c404246198bde186433351ab83ca083a8d4c5ed0be2108a8d3c24d04960ad2157c70504da199a05cc03d055e02e28d2c053049e02128d1c10d025d46860868171025d467e23384af09ed467615282f2a3371c141f251998bde465e38186d0a32b0aac8c6519386860da28c8c33506d1463e1c08186a31b00f405a47a5914a1e928c5c24b00a60794117518980a609341184001801a0014000806708661d64403c8a3100d1c463ab88a70e21461e37c87df0fce1d5c3a988a710a216342c786b50c6e1c428c2c6c30b21460e380867f0e39460637d86e307b61cb28bfd17f0e22229c3ab87df11260dcc32286c4a2ff18d431c86c506e645f644b88a10fc545ee0858134a2f301e42c34885903219243a98884a2ef22dc3ef51758df60bf4371837b22c61c9a8b3d1670bc513d63a788b889df13bc03e84f4a2e710fc019515d8bce1b6c33b915ca2e30c1c1a1516f8ade178a302c5ed0c0945b63c4889d0ee945ae37d869708f21c9435d858a8feb1d543fa516982f20dea8b3d14b10b14596387863906e50e9636b867b074a1c2a8acc3750d6e45628b1c8b922c322ac3f0515f85f20dca8aec1f70c05456e26b85e2a2b30ddc31c870aa2af1bec424884b0eae1d3c45388b90e1218cc3925155915622028a9c6fd09fe162a8a8c6fd02f20dda8a7c2d90d320f2c1fd8727229b1fbc8a5c8b7116945263a988bea28f16ac23984310949451603c807f05e5) (ReplayFast.packedGroup 6 0x11e42c552998a2e20cc426528d8226053293dc4150bf949e6131837aa4b31a8439b481f903e20e42a7525781ea036232cc25b10cd132e32c84caa4ab100c225524f88ea454a922c1c1031148a602692eca3e300d494c51ef8dfe495a8e7c69b239d472e37e91ca8ea30f543a8517f8df245fa8b2c6f922c9477602792eaa39b17b496951c3803e49e28bac6f924b145ae16d91f0a2d31a648e151598df245628a7c6fb229d457e33691eea28f16f48b548b78dfe45a2455c3d122e92296349914691471bec96a48a18dfe457a44fc04924f522762f4928c91371bec95648998072493a449c6fd248908fe01c823e91231be492a488f82da0da2443c68f23b9220e1e791cc90fb1bec914487b84a64642437c0f923390dde37f83768bfb179c2fe4123806e048a309c5e90c2507ee01c81fa83fb00e40fe41f9807207e220cc03b0831105e01d8416883700ec20d40af806a02ba055c035015502b601a80ac816300d405841438092050a0a0c049028105160248144827f012409f4127806e049a062c0470189031e02380c68197011c06540c9808e0322112c04b0449089e02582268447012c111412b806e04aa20ec03b083907fe01c81fe825300dc0944125806e049221ac04d086910de0268436886701342194439809a10e2394c6fb0e511ede45587b6902b22ac40a4865915621923b1c8b70ec51d8645b876090c322dc43747cf916e1f3a3a5c8870e95200e44388028f53221c3d4476b910e1daa416c88710f51dde4438776901b221c416480b910e20323a4c89d0e91200644e88008f6322743d84789913a1e223bec89d0ef91fde44e880a8faf1fdc3eb47cd8fee1f32200c861080120ee430883a906f218441b481990c22062433c8911105215e448888e8f9322843e44833914220ca402c8a110cd1fb63f68804908f1fb4423482f8fda20ba408c7ed10211bae42b86ea90ab215c43e47eb90ae1faa3e3c8570f8d1ece42b87b28f57215c3d54747914a1d1a3ffc8a50ffd1e4e45287928e8b228c3a247fb914621523d6c8a30f591bae44f86ea8d8b226c36247f991321b123b1c8930d8910063fd84008ec31fe420040678ec6019a3adc76100cd1d663ad80668e9b1d6403340158e9a00523a5c74b00291d263a480148e8f1d1c00a484b8b820f5c0bc83750d861bec1bb86470d7a190439688b91156212c2c9522d8df648b21b9c6ff06e50dee37f837a86eb1bfc1ba43798dfe0de2384c6f90e111c3e37c870e8e5b1bec396458f8dfa163a2c9c6fd0b25162e37e858a8b1b1bf42c645918dfa16422ffc5e70bfd18062f386008c07179c30152db809e4b728dac0512369475e02991d6816b03e405a52158bda48528dec055237948161369204a44f014491351b18e0a46c28d5c24b2355468601f91a0a34700fc8d140b981f602e28cac097232908ae029822a845f014c117423380a608ca225c0550895112602a8448888f0154223444d80aa113239dc7030e751ce638187388e7b1c0c39e47378e061cda39fc7030e7d08c60298230841f010410743918e0a0e4238fc7010e3d02ee01e80ba816f00f405b41ed8be607b2207c5f1081d04d601f8134826300fc098412f807e04ba06bc04f01ad036e02780daa2f700fc8bd414f80a2053a0a8c05102a10556028815482a701440a940d9809e0362069c04f01a5035602780d4817b00f405e4133807e04ca0a6c051029904de01f81368c0f17b430346098bda182230fc5ef0c3d18762f7861c8c3717bc30d420d8082083210ac0410429084602082108427010410944238086108a210c0430841109e0218426884b010c2124429808610a21c4c70507110e2e382838a871b1c141c6438f8e0a0e3a1d2c6f90749182e2f6860a8e431c04390471d8e021c7238dc7010e354b0637c92daa3530104960422d80a608b2141c043235109fe141827f1c5d1d163a28014a5db03c4229882aa5d7034c04f90318142199a5aed0310d4a40b259bcb5d05ba0b8459b4b5d973e0b645ae52e9889617c420586d0a5cf1b4408e92dea5cb197c13982710da24b8e286850f00654b8686985e121b14b7e32f92dea503058c01d9280a5bf197405391fea293402c819834b1ed1431e84a83f920a5406686386112031208e37d869709521cb48a48822a5bb028406a52db8dfa1bfc61652d98bda181c378825325894b5e33b81f705154b5634a86df0e594b4e2f9865f04220ada659c5e70bd232ca968c47309ae12a2967c3f9216d444e89e90010bf6444a966c57d0de549e6015848324f14b2e2be8568a593120c06880a6a58f16042b352c58dde1bc4961c17506d14b06036802304214afe76190ef0936439a95ec01f0042062291fca0903b22b8a8e2c5830ddd1c4637c87108c2b17a434a86e70c2922a691f88a88c2b088430a47df8df247123abc7570fbd1f063e082d0a5771b4c339870b8df21c2a95cc7cb0f7722443dd52b788f2454a6f5c4311bd54ad601f804122e14ace374917ea563098c8c2470d8df21c328afc26322bd4abe14a8666a55b14042dc858ca38b1c2c45ad1c5116920864488820a55716e439247118e221f7a954c8b30fea0fea940c51525014a9e2ab86d0a54707dc95147b983ee1ee2952c3110da14a8e33b85e70db60e7c17b83590bfe21a6191886911221f2a950c25f072e46123dcc6db0bce)) (q (ReplayFast.packedGroup 6 0x177c9675497810601ec27b5495a4b213baa49c623083102be92c84ef24b24d7c0574771811e1dc2a48c1132369523e0fd81f90c460d64113548b8a5e50f68d981309db719b4a1e40af815e421c2ef9076815f07740ed81d905d609dc05782f1010601fc11a825504a2093476d85df215a44d47ff902d07ea00e402590d3054a522c72e80d70056021c22480ab223a1da4a46c4570eb93b6e13b81dd03b644cc85b902f09c613941fa804b23e243841528e68815f01f403c80f901ea522c8998e691db6137c2718089015e031aa45c53f0bbe177472e8ed3226244ac04480ab0ed21d943c4926f018e128c88e84490abe00bc7cc889f289a3ce2a44c0fd09ee020c17854878cda521636b83a10e15520e3288665056952063418720a8ff090401c804902b648daa3ec5230da151de0ab810303660494a3b80c6a8f712cc06b54798232025c1c2818ea8ef1df43ba547582321b42a39c103024951c60f38210a8df0ccc097476d849608aa032c06300be01940fc87ab0f021db4a36c123001602aaa35c55f02a151a629f8586a8cf0434098546581ee13caa31c105024902bea2a80aea8c312bc2b08446a8bf025c05b545d81460622a2dc7ab0f0151661a581e3044d515e04480c7015a51569338772a8a71a04333829b0c0d5146091940f0281513e03c84f0a89b14bc098544b821206040a087890f29512604a80f301a91c9e8a591770e4d511e37f944510ce1f9445e8726a88b1ae43609443a3d251068b18372a2e74b8c8f08563029645caa1fc251042150f68fb8708a81b4864a06543b84a6083aa1cc2f706b20c8a9d1c5a7274550de0ce8159285a04243ba8789028120ae22f85e101de20aa5a2cb45074630ca865d0d70bbe432aa1ac63323d150ce8be88a0a8631af41b9542f821204faa16c08f018d3bb601b803b00723bb2a15c45f1bf150a66f38d790c2238128cdc0f523364772a13c7ab0eb518c63ad88550c61509683c85e120e147869718564913b1b7c90b91e11139508e13182d2a4ab119492a542183c607e2a0fc2a1041d50761ca839f1425506e07a82e8a8330c1c1f4838aa82f1c14183838f0cbe1b42a0ac173026d504e136838ca823048ca07c77b0f0d503634f8666a817025c0c45409813a0622a03c0f30179501634c872c864b1f24192540387560c1c38e8653071d4fc61e293f0a803090c91b53c18cea4f029ffc0ab27fb1dac3bf53fb85f20e541ba53f980f20bc29fbc47509254fbe91b93eea7eb4a0c2bb53f38a2200ac0c453f1827a1ba49f153ef908615da9f6c683075a1c729f0c17927c14fae10b82d4a4d349a405753e98cf21c3a9f3c113029d4f960cb8ec4a7c70d6417b8352a73b0f2412d939ca2b305e41df9158a7c30e641df93909827305c26b8c12a2b30e648ac53df87c21ce29eec1d9195d4f6e341871ca7b315b437753d390a621448ea88bf27a52f4603c8130977f1b745e88bbea7af1a7c222861aa7ab07dc36d85fe97a31b645e853d387ae48bc39486410d7a0dea9e8c3dd27994f3e1ce88a0a79b1a6491753cb8daa1c3245bc3d304c622da9e4c6390e154f1e0bc8378a78b07dc19153c389fe16329e0c4150c054efe18392e523614ef61c286d0a777076457053b988ea490a9dbd2e5071d4ed6321858aa76719e462753b1812a00ca9cbc2fd272d4ebe0b5814ca75b082c30353ab84420b429d4d1e10c294e9e2f486e7112d4e96183838aa747217c39446598d3619629d0c27307194e7e36b870ca73b030c34d82d2a7371d743ba53998442408a9cbc2f717554e5633282b8a72711e4061869b09514e468c38374a71f05bc0a9538d849e08c29c5c64b0e714e2603e842296132c240ec8bfca70f0b641fd53858a0e14da9c1c07909f14e06183833ea6ff0e040c5537d855a199a9bdc20b26f31a0430553778daa4bd48e3924ea6eb18dc3845373872e097c1bb5371860e1b429b7c851117e1ca29b6c8b90e9e1c229b5c6730da61c229b4c26d23614d9e138936584e6488a9b1c20105694d5e27f9356a6c3101c210535f8d3a1cda9aec67b07461c2a8abd1570b1618dc31f87090f8a1c929adc6dd112d4d5e36a917522ae162c45c9356a437486c2a85359a296162c9abc63f0e494d560148310a6a719fc38d86ef0a5a18129a8c8510b194d3e30d861f0c964d2690a934904554d363e2870aa697079c106534983ca181a9a3c403088d4bae97a84d725d622c29a2c70b248e0dd29a1c19d1db14d0620a8517091a4cfe40b8834a67b4cec37747f990761fe299dc69d08d2186a99cc5070a694cde0ca8f8ea66b0df41f25333884614d2998c8b10e114cbe0b88368a65b482c2c5532b8daa4bd2994c4170fda019a993c8b924164ada992c67f0e354c8e23486eea64321443fc531f8cfe181298ec41525314c6e04e80d2a633044c98bc16d02994c5612a8368a6271d6c3d98222a623153c41c884ca61f08f43ae530d82e204ba985c3110052061a06dc09d01b54c268d9812ea60f4b3c843527b8cea49ea94cd299249d4c168e3870aa2eb482c3a79174a607050c3c2874ca603027406a52ff8ada1bda449c47511254bf62fe92fb8a2e4be641b886aa5ef165c38d52f58cf21c22452c4d711494bce33c92dd25e3471c38452ef81ee0362976c821109d4bae3a985e2a5bb140496ac4750b154b4e0cf8e84a55b) (q (ReplayFast.packedGroup 6 0x48c451d85a30b161634321817729e6225c17a86d10cbe53e41c854e9947253b451b85010dfa52dc52290d50e0a28eca7e94f327da283417582e11b3e367436882f5060e2254515888b073e414c1be94e90d0e1ce2a7ed4b70e822912a76d4b7148a53b42e794f6a9f7137c23c868d0cda1c2445788a7104248c425481970b1d53b6a5b8a45147253b4a7cc3df29ef27bc0ec8a3aa9db435439f873b29da1a843a08a331476290c23c85a509be19b438488af116220843a984a50bc610ac2b68562a9eb00b4115476f84861dbaa79c6e9145953c621584d5099153be0b68152a9db1a1c39f54eb915e215c35354d3888a158a955c6e1255552dea5b8a3aa98f1a0415c54bd88e61292a5bd4bd0d16531c39288b90e9e52dc52188bd10ae205ca748a3109c619bc35582d705c22834341826d057202a4a698490a9d30eb450682e10ce21aac2718a30a9cf475446091e8a9cb0f1c8f454e38c461a2490154e1a6ba2832a6fc2eb05c2414aa6ed1e90c820dca145c2e10515480e3389202a9af4a3c42754d58bfa12349f0c81910d54bfe98686f2a1ab28eca6a8a450e064bfc52186d50da61b5c51a8a3d145617b49f08a391462166ca6b85a50b52168c51989ef146e1a84910857d0a0e28bc29b86d107320cc42ee90d4a9af4bfc52186d30dae28ac51c8a410cda28f435a92d508ea138c4278851102e22c4246889108224dec50653e1a5fe290c520866d0d6a16849f08a3329ae28bc1cc8a3929b7536495654d7a7c228cca6b94d5148a1ccc2d092ff1486290433686d3147a17b436b8a2b0daa28d438186b511a6235c18386d126ce28e41c492ad0726536642888b10e1d4f86a6b94d5148a1ccc2d092ff1486290433686d3147a17b436b8a2b0daa28d438186b70d6a234c46b85d113de28e49f08a2f060e1b449b3838907220e4c0bb870f238e1632a6bd4d5148a4d4c97f94d5148a53242e88a331462166c26b84ef22614bfea6a8a4525fe192c3418a31141a290427187410e6e0bac170907709de1744a64c1d913dd4bfea6a8a450e824bfc9a9c0af14814bfea6a8a450e821c7451692ff14661ad42d08a3908f2162c42991d526a628ac1d583af29ae28ba9a9d4d5148a1d0436e86db146a4d4c51e52ffa9aa29143a086b50d4249642e885cb0e7216844f78a37077228e409e92ff109a532297fc6b70d621ad43e9883906a615441ab92fea52f4a5c1fd54d7a5422832a6aca310d621ad451c85a725aa214445f92351481534e23a8a38a9a31a2c33784e30d4d533e12f8372a99b097c50654cb878e28b2a64c58b08ea28c2a63c5a714714d96367949526ca0e3aa5fd4bf117953161839171067a05c409854c390ca222aa5dd14b23d152de51892f50cda1c3c36b94b7297628aaa60c68b0b4e457c39254bf90ae1aa2a5ec6e3145952ee1c98307074628b450686e3078e09b41c78177274628e21cec6d7073a1c2aa5cd1f30e4952de1cc8a2ea96b0e6438753ad8d024eb29dfc705277d52ce36a8708a36b045c8da54b189de13e407b84d2a3c300b4013814723c152be1668222a95b0c6c0fc54ab82da528e0a88117822e045436854a1812a03cc069549f8a2a040c09347a181de1e84274549b86120da2a4ac30d04e20e3aa47c6110449448e3408606a21f1e1409f819301a540b607380350092040c6ffc75917cf1dec09244d190221e3a265c4cb09a11f1e34e873e85cf1d6c3e382e6900b0f2c1de83c317cd02be40280af1bfe421c93294a09e73178489d4dff815e2d76041807d05e11dbe025803903c6527411287ad0f461d3431581fa815f2014057935f24b2113489184ef03ba44cc27185e109ca44ec89f94a1210e0bac9fc82770b0e144c29694a3223239a41ff80b1082e1fb43b74805815e201416e925916b9223629086d0900b201426f94ab100a1254057935f089a223427b80fd01ee41b42518eac911b201426f849520ee44740ee85dd09463b4c07a80d705e20baca4f8087046a0944126825504ee397405591351ffe40b4856948f0ed12016057935f2936138c33794ab292a41dc6fd8dff03b607742ee82eb2256527c89882771cba00d49fc85870a2614bc29692591e72443c39b844d09121a1c88e86ab009a0ffc228888d111620148aa808d01561da43fb877d10021d7421a812b083618a436d81f50bfd52ae03e808305e241dc2ee846f20f952a607e84f8a937526c2ef85dd293f527ca54807d010611bc1789076a93f41f4a4f912aa9534964a519077294f03ec27b54a381f2528aa4fc0f905e2020c27c549b83ba526ca4f53f980fe4fe2a52c13f001e088aa4dd4a503b2177c2ee94a728ae3b4ca4d8ed4a94f3974730949b81fa11bca4d548f8f4e1ec40f1948ea94b03d4a51c2f104aa1bc2a4fce3f03b2177c2ee907720fa11bca2b8ead01ee526e92c84f6a59f0e540bf46f785e2095437b4b7b84aa0bc25aecb5d0b4616ac5bd4b5d970e16945bc40af815e0b8417282e305ba4d7ca4a949b03b64b3c127825316ba527ca50d1330d4a450aa4fc04b0bbe44d47ff81e3147e527601c86270c464982a4dd495015e0b8416e87370caa49649af81d903b60fdc967949b293244caa4dc53f0e06177c2ee90d3225605d443d8fff04620da48168313066e0ca40f186d1047e3ce42ac87a31f321e1444f549989be28ca967c3f9215a) (ReplayFast.packedGroup 6 0x48dc67ec0e119f934fe3668313067e0d5c37695af2afe56c46b495791a7e362c6a18d7101da041402595889ad3113ca97959a9a7f56c4ac695791ad2352469e8d3f0a2a012c07695909ad304141fb8d691b26012cab781dd2b11570e15d943f0571570636584110a2a14e4a9f55bf8a5e568aadec48b01d602c2addc31902c2048aadcc1572b6f040c09f55b588de52a2acdd5971bc211646fc529bab364a6c6b255b3863a5082930d58d1b8635546898db71ada36ecacd959702be17ec02581e301de4982ad8c16702be3472ad7d58d0bde17cc6e18d831b4a35046898db7048e03b4129953102be041422e831302461dfc91b804b045e35b22e1c5c313b556b6020803d057556ae1fa8cd2ab53039cad3c08b01555696ad28da507ee35faad2c3f507f2360aa1fc5ed0be650faad1c16b021604c2ad0d5a11a260c5c68555a186320c6c6aa559f9ada0c64686559d9b7617846de559b848608f46a75599807600e46ac559788c211746ec525f83c6497aac8d5910eb1565607380ef19b9564e3ae87590ed251b63bd946cab231dec095558f8a66109aac6c0370076345aab8c0f505e137062f78dc31b0637046dc86a52ae1562e077815f006e1dfc91b84612af955ce00f8069016d348632a865d099255cc6905589806e48dc3bf8122ab0f0ce4a9855859bf2178470255838096011c6775581812a035aaa8c6a52aa155feabf8d9b047235eaabfc247047a35a2abecd9b07ee370aaa9c4692aa555ee689957987ee343a701ce031be217746fb4e038bc2177c70155779a3a178468d55758f160502914c499006e17bcab88d6902be48a2ab9c5ef1a46346c6878d0d0d4a3464ab8c4990c2231baab7c1052501365e6fa86a51b2d55b60ac815f1a6a546c68e528382824a0c2ba556b908615eaab4d1a300d6549aa8dc16b2a35559e073808b032a02ac3b3c76703bd52fe2f685ef14b6296452b8a5f07f20fbc34492170cd652faa98c5ed0be654c2ab2c4b30891558e0ac8140aac30f8c0e5555f809a0124698555d87f2362aaadc0b7004e04baaacc6cb0bde17c42b38565095e1122aaac1d9140d550e1fc8d8ea93b37d42f08e00a5fb19d420a92fc9ddb0724708c4b728912f862d189118a0216323f6d5430e2e2f841d785ed0be61a0c13b8e1100fa01ec06e82110dde548c93295571dda076c6b38e131bc617b42f7845d0bf6090c5748ae71222019ca4e87ed1bfa004caaa55578bda17c42968424a4cb01c403d80fb01fa4732708c3af17c2550c38b85ed0be61bbca9181dd03b63844041844f2646499423682111dda17b47098def1bc637f46b3804d07fe090c2fd875915d21ffcaaac4e30831384637795551bde554c70885df09f237f2aaac6f1258a17bc127825509f2384c6be8dfd1b3e18443528aeeaaa717bc2f8855b0895554616282e6aa9f45841b9554d8a72165aaa5c8db11be0212aa4c8d311ae0212aa2c1c10315549e01f9526aa871a0c38d8be1075e550c70485ed0be245f4aa286ed1c0217846fa953f2a8e347c28a8ddd08d61092aa3c171026d54fe2f685ef2a7e2af2aa2c6f52a6e36bca0a829f1a3e0c6c6b1554383b607740ec85ef0be2550c37685830afa1614a9b8daf1c12112c152829f049245f46f48ce11ac60d6418d804d08ae00d468f9237025e1e2c080810b027e34daaa1c6cb0a6a38042f08df52a8311ac141553f9576188c55c553d8bda17bc5028623140545f62f685ef14b629643118a569ba711aca974be1a2fa2f8438b8dd2aa7736cc1fc8d9aaa73354c2fd8da8aa6f36bc1fc8d96aa572b7c3118ae09ba73824a958dd315c154ae2f68adc9ba717bc3118ade97c32f84a958dd2aa6b05d404282552a69374e1e08dd2aa6b094c15b5533875a0f8a2e1c6550cba1b2c2f78051009e01544e6856b09a627042e189b0aa63094c108552f81f613e2a96c6db0bf60c8a5f0c3ad2a56374c1e38be0aa570eb439183e2a2fb0eb454183af072619542f285ed0bde2b7c56e8a5515ca1b6c3a087390e6e0ee42d08ad122fa4fec3f388512a53163c23a8a96a2fb0ee417c86ff02f228042e78a6d14762b1437388a10a0245f2a93c10d2a4b025c8ff55238a5e50526f5c85323aa0dd22e1c5c31bd53b3e07e84f69a0b01246828e848ebf1d7c2ba4d078aee202c4214d059a0e34140268ecf0dde1bc42af94aaaa4307a4188551fa3765434a8ec6810c0951ae0b7946aaa37042c097551988061092a8bc8031085545675683f91d71544e3cd877b02455446127822eaa1f042c0b58150aa1b0794106550b81f24632a84c1732345541e20a94d4aa0b1b8c8f4421584a60852a81c7770f2d54061d5871ca9d3141c36854b7a96e2902a64c50129fd52de51c94e9299252dc52286a11466169451d54e9a9921684a5b8a45244227bc2d48a3aa99328eca7484fb296e291486a94c914661a3426f950114861d049f68a0d0ce20b84355888b24164ab2a80c66d29ff1c24a7ed1c72559532651d94b7148a5324a7cc6a10ba24882a79c857240553b642492aca9d353a4521866d29da28dc51c94f329f2190c51d85010dfa43542d18709114e48c42c68177282e28ac51682f70dd21d8aa7cd4e9148619b451c94ed146e140486a8a3b0b461c248e3858aa9e70e4ca5b8a4529d2290c3368a3929da28dc28086fd21aa1c1438588ad114e)))) (q (q (ReplayFast.packedGroup 6 0x1ffc013811b2c0211b4822841987fe58bc20c804d2c72414422b96511df600dc07792370efe040401685f50bf63f6410883130245046e03e811aac8706540ef411b9b06361cb27804d2c72414422b96511df600dc07792370efe1d343c2964302363e92b21c1952bca227c0a1c51328d1046e08c811b1df6414422b80ef028604e40168d831b0e590c8c995fb06d1050e01b96390202050ab28cefb02ae58c2b27c1171ed15936296904cac973e94b1bc11b0232592a2bdd6370af50af6077904885670acc32982bcac6358c47b4564b9b06361c36856499f4a51d608d94748827022402f92670ef602b42098124ac8f12cc27b56458272008400c802d01ba02140ba964384564522b20c4d1086d58fe8b6813eac7b360c6c381110da158ee3c188470aed58e6016823520a208f4115900aac6758cc8255513aa26077ab1bc5e10bba41248278467095e111ab1ac20d2a3a0842b19c6ed20a558c66c18d87022d58be24580b71c6958b60ce81971ed2044c7d2562b8a2614542109044ac53100c2328420ac4f11b42c3562581d6122c0565623811602b2b10c5cb2b8d587e2298432ac3b05640ca926b028156de3ee878ca9db055ca7695b6ac37093c1b456198112037c0635617822e053a776c0e701c238d47768ea0ac2b11a4223561382260542b08c0952c211e8622c848b152a1e842db8a92ac2303cc05b560f892a12cc82383ff2c1b1534219560b8216070c0a75609821651aab02c19303360684b02560782160542b02cf692ba23e9239ec6a10e795136086944ca91b0134a465603860e46bab00c01900420212affc1e7062157f600b801f010957ee19586d0abc706ecaf1546da4ce51b2afcc07900f60ca41b441438092055c3a68dff0f0a144ca348142abef101421155f588de12bc2ad8446abe714b421055f1809a0ffc99455ef86560842af6c133065a1b42af5c1a12ac557a62019255088e579e34f861ca61b0cdc98655e582be518a8d0c3372341026604c809b0ccd578e2ae95d0abc311bc0b7855d0b0d577e24f81a5018d577616680c4aa1b092ca8655db8936031aaecc1a9285937fe01b8dfeabaf0ffc3088434abab06f498d55d3854e0baaae8c16f27cd573e4fc89ff0b7a282a934c45901ca122c044926909d5573625684b90ccd572e23784f8ab9311441ff8433082e1ffc40455c78d421cfaae2c395077a2282ae1c3c104be1c9aad7c5cb24b156b637183c706b245348f455a1875e5202262c407084d12f625e84c50ccd567e0dd93e6ab23152c0a04291820a0c6c0914289851218e4148526d83be49b42ba558b82de15740a75589807205740248463280155f60ac8109032a49ac09f544d82e65132abdc4c3088d45e603e917883fb08dc0f181fcaaf3130c980554d8a0e15f429c54eda81e049204fc09f01ad46de0ef91b70249393623284c3268d390e117802901ad390601d845b246d1fb6235853308411fae04780c48b87170c1fa83ef1c99170e72083ed1c850e9e34187ed0e42170c01387eb074e04b42cb52619b9e0fbc6da4d69856a0aec69fc0f9016d0e9e34187ed0b86009c3f5871d0d9a0e9c376833e8fd7197c2f685f329da02dc03d80f904220ad21d3c5c302021a0c3f687210d96197c2f685ef04ee0e9c08987eb05760ae4a7683131ad236c493094a908d655323f5c5c3074e044c01386830fda1c7432f85ed0be202dc03e80f908460ad469f86f4874f170c34187ed0e421b2c36685ed0be204741d3945f00fa108caa643a78d96170c366811d02021a0c3f6871d0e821c8432f85ed0bde17cc2f882770e0e0aec15c94ed04a20c4c11787eb084611ac1d347eb8d9655321d3c4650ace0e9c3f58adf1b622b14a14956f8a9634e23f5c5ed0bde0e9c5728a6d078e22721d3d5b11c0655dcace81230f021fac1d383ed06d655146e040b181ce02c2930d5b11a4255dc091877f0ed656a466eccdd0bc2337a6e7c3f507da369a6e0cdcf0bc237326b4cd4d24c2348a69fc2530be617bc1178d3f2a61354e0368d528b871a0c3f6865f2b5a1c8436685ed0be2170c211846d08d6109c037807d0102020c22786f50a2614cc8ff91930cbe56b46b4952505e20ae26b4c5f30bde08bc2f682110626197432f8d691b820ae26b4d5b105420254abf95832af600dc0958d692b1604146a3553d9b6254aeaaa81d92a7934fe1508d3ea57f02748ff526182be09dc08281230efe1dacad4957d054233922e1c6830fda1c743a0865f0e421b2c2cb85c30dda14e4986836506720ad48ec82ba9b6354ac56e4d7f81c250da690cd490bc2351a44ecae515ba2b7ca95889c8b871b3432f85c3071e165cad686550cba17bc2f882770dea160c2be85850a5e0544225833f29da55cca9791ff012a02cc26680850ba6469c0e683e51a420a846889261149a29544f883ed0b664afa690c6cd067e3484a9d8db11afd170e2cb865f2b5a1b342e186ed0a5e0cfca769525aae65492a76c65f2b85170e365865f0b8614e437a91a12a4e0ce415d4db19b6245f2a5fd17d297e36ca2e1c0510b8548a627f94ec9b8355c40534d5380d20bc22e1c6550cba1b2c037804f00aa01a427c84cd0ace174c70185c29a2356846a98da5063a34426d8d59f063237046dd4d7f8caa1974264957f1afe36cc6d68dab1b621a942ef92289ad3057c091877f2b16) (ReplayFast.packedGroup 6 0x53b6239848ca8f70b849ae9473a3ea1aaaa1bc2dd0d514a062338448a2935764084963ea0a31a3c169504b8bd21a2443f50478cfe1c82822d1b11f4b194c3904eed918248ba6c3d1ff08061b441868032915717c42f6842490ab025c8c647f984c622aa3f6c10329d91f7622c83ff093258323c0c15728e51d6e2109629080a132200cd6311b06361c00c815723663bea15ec3632b6e04fa00cc7ed0a7e006404187f9209600bc82882bd1d42092c7ec875b0bea17ec822964d08491d6e3f6853f286e414415e8019005e020c750824b0eb6017cb1b8fa51fb2112c30690332c72360c6c3862f10f21dec8d982911df51d6e6c18d872c92006404187ed0a7e41443fc904b00fe1d6c22e90452c9a161a3adc019005e020c3f6853f057a3a841258fd90072112c3069051009258e46c18d87246e1d6c3bf88550c5e17d42fd9045084a46cc94042bda0a250dc81987ed0a7e0064041807f0ff2412cb1c81011b06361c82384570a9a413c8a4824b1fb246cc77d831b0b0e144c093877f0f0251fc3ee83630692410c77682bca293411c30f905120161844a1b8139229229c2a1bc7f92c653a8622395e7089538d60448e348ff3592c3f68547209e152c823802f0032020c29f8447095e412422f957b1d4212543fc8049027258e408081a9285a1dd43c4875d027e00e47ec82530496452271ac0df01591ffe1ff961e8fdb592c08081952ac61e1c3c5877b10161ffc7508e35209250dc02f95f328f61fb482255f3803201ec01380d6a8f712dcb07904ea86f38d4824804902b204040ca95630f161ffc75087870ef60064b1c87ed208a00ec91b8451208e12cca4b47eda09a0064041802f0fda1084940cefb0a26579271ac04902b204040ca95630f1600640419639005e03bcb0e85e12096413470895f32089384601d8459246d1ffe0709437092a04040ca95630f161ddc00c807b010600bcb0e8783209e384482384470ab6412c2f087fe9c2301ec041811b0fff13c48244783811e03840ac8195286e512c2d2961c8ecf1d9c056414788d2021208dc08f2bb5006600c810f2c7902e6045803501de05640ca80490e9a1d64a3d87850f22499c09f8141030205fcad480ad0a024a843f492d48033046c3ff90510172412cb288efb0202006482485e1028e4a0482241478bc2044c7d284632c7204040a38dff236e0134023819b208e3a8482785611c99051e2f080372c72009cb29807d08ca411ca46879d03be064cb1680d31d41006677d87ff0236414405c904b08c65944b1c8101005e1e0c235962f00420064017804d008e411c75084b301ee111c0a380848f07046c3ff90510172412c23196511df658e40808021003200bc82285151bfe013402390471d42119c25980f7010a51848f08446823702e48258efb005e046c28a904501de4124235962a8237046c82387ff20a202e482584632ca23bec08080ef01c2039cb0290491d4238d42a1904f0af70714708411b81ba1ffc05c904b1df6009c3c1857b028e052cb0084670876412406a811a8f07144c28a9629208915ee3ff81131f4a3becaf290510172412c2319651005e1e0c423857aac77119c6c0c4b3088d1ffe82880b92096118cb288efb2c7204040178f6900921ffc82285151bfe360429f85470a96413c82387f98ff2119c15e4d8188c658123ffcf690092414405c904b08c6594477d80372c720404b1d964f024a36043bc90490f0a1ffc44f564f88c6594cb1d8049006e58e4235904901de593ab29c02f2c55593e2f09645a46e210c2bc563b809258e4080802f0a7e151c2a5904f208e11943fc962fac5637fab02d63b024957d601380b69b0b410c1a490329b0303bc2f0875e8ff3111c257957b2092046e0728ea08173414408d904908c203bc05c904708d215b4b288efb006e58e40179605088e12543fc8f69022605bc7d296012bea3a84023962d273650b23fcc0ef208e00dcb1c8101005e36146c080490e9a48dc6ff87850efe048c36e947b209e55ec750962d028204fc27e86e90a9e0bdc3fc547b81de51eab02c0ef0abe156c7b4904f28f7177ca3d55f581de3bec01b96390986033c82785df28f63da42af9605118e1062a3dc0490342106691b879f03bd046e05c9047004e046c14dc0f728f5046e77d80b9208e00bc234965120a200dcb1c81010042006475080472c5a038408d808502de05d47b490330b0a1084822845d0e9a48dc3c2877f027e0d64091411b9b0e360c08b8f6901f638d404480e12c5a00bcafa904f02361254277411b818e51dc3ba85130f1245e429f889e817359448288efb006e58e4080804d08ae046c824846f01723da4089816f1f4a580406e80f7291a37fc75087750a2658b4a1684a32bc2413a05cc0271df6046c824846f2ca204040108019005a360c6c387ff08320374073964501c2021471a813f1d4205d43c390330ef6048c189831b1fb202e4106829b2b9a560220cc11b20921ffc77d905108ae0134b2880372c7210623ffc1930ffd4b0e07d80b68fff009c0d0962d209e3a8425b80f701a910663a68785020204fc026963920a2115cb288efb006e48dc3bf810102460c4c1ac92c32065046e08d808100f21064822802f2be6413220ccefb006e013482884572c72594407787590ffe009c20c411b9df600dc026905108ae58e4b2880ef0eb2)) (q (ReplayFast.packedGroup 6 0x297a959c3990df20eec17e92b2ae5745dcb93572984da0edab93c6450d820dcab92c7450ec95c8e1c8838d060e0edab90c3c3145d5c7eb82903aae3b11843ae571b86b20feab8cd24726b95c5e2398866ae2b1a6c43351bfa37e0d8ab7cd42d02ca5be2b89d17724620e648a857118cca0adab87d37912dd5c3616e868f2de6065ca115397a72e4e9ab85c3c317f15c265a882d9171d5c1e23a8490ae0b0fbc82c48878442221ab81c0c72e0349c40ef47678116039c3b356ff820a048aa08d411027d544e082815f2a255bf601b803b0a394fae34e87c70c3a0ee49f548278b921fec41356fb85c24132b7cc46127354a96017803125495bde26c94eca5f34be430154c38db219bca61927aadeb105436c85e708ea19bc947881710ce49ec351848cade70ef41318376ade3515c14753e1a7c24fdab77c41520c15bb60138130add703bcb0e56e9a8ea063ab73c7bb051d0de61bc96bea52f0e5c94b94ceadcb0ef482156df8f865b7c44356e3827215aab70c7c305a25b7e10b861cadbb098c16e929706e507b618481ecadb71a7430e56d988da10820f6c26b03d95b5e26796d58ca2199415d56d3808200f415956d18f3a077ab67c4cf08e2219ab66c4870d555b2e1cb8a26961b00ac58656c98cde19ac62a4b0d805e064257ecb0d072e2bf27c2c67d10cd3df612a82e89cf30fd47be8f85034a39e27bec1a1033a3af275aceb51efa069473b56c784da0c1c1d4838ea6d30ea49b456c589fe16fc23c8592a4671a3491956c3834a39d2b60d07f03423dc2b5ac6d9082a5ad4b5fc4ff08ea1642b5ed43914ed5aee84583f720695ae66b480970575530ea6186a8ad6f1d8c43156b5a9ae180ab59c3570de95ac6289859cad5f03e405e569dad3a0e3ab56c405084d3e967d2838ea40f1a3c3544ba18056481a5afc405084120be52f839f145113a6033882f09d12ce65d08b3916bd04ce0b98132888701542218032ad5703ec42a486190c222225d0c2e105b22e82b54c4ff0b215a9e028804f03a55a9607e82f2881b10342884b3985ba2ce2b51c671051d5a8683c8f030a2a4182b4fc3c72a094cb695585010b724cb445c569dabe25312b4dc09701755a66901969790fe2222b4ac3971431531618394c5021a45c4a1d833ea98b0c1ca62820f00fe094c098833ead27098c17e82210fab0d4416887c30fa94d8e1359362ad231a5416e87c0ad1f033c265568d8216053ab45d4ef02a605ac19f56898dc6452c8bb91e90c824612a1bc68f286d5a1e019968580aa59c2b41c40b2ce107b610081ecad0357c4a4a47c184421f0430a567f8d160e7c17095acacfb0e7c16c967b84b64b5ab3cc39904c64aec9239184acef0e6438588a722ee0f0437191850c824d32b32c8a70c8259928f7c5c102f248bc39486410c7e1aec8f7523985ba48e2af8c029005a06229e7c02904d635a29a6d34d23d10e761ce9247279d18563118614a99f0be41cd94ceab8315b4ae0540d8bde50328b9c5cd22e54ede38293b6814b1984052536d8cda4db2209c15f082546de0af91b6857b1144af8415b82b60af2af6c1712bd959d62f786d0a9b71694a6d54538bda514a415c16710554b9638292e4a5d3015497451cb88ea472a3a8c6990ea1474637191d0acd30e54b34551788aa545aa3dc66d28f550de3369436a29306a48a455c3872e570ab01c7052c051e0e0848782ac3b0424b0e40b9821202e2b21c1592c85478603991e0a05b056481653af82164ebaa7dc5b329f559ce23584f0a88b18eca22529989fe4a6298ec6d92639473632691cca2d71a3c8b5566f85fa59bab38c69d0c3554163459504ac7b0584b1e429182c20a4208dc0e50235576e07295daabbf0394aef55d788ba575aaf4c4652bd156460ae9590ab6708dcad9556d82ce55b2ab3c1592acd549601e95249c8703d4721526186ae4982a56c15f0249515e06f9456a93f0574a4f548f847a523a5dfc24129591d862898bbe8bd717ac3b044018bd61002150c0f905414bbe25b92eea08b0eac82255ef84a657bab05c16b2c15508611b9420a4cb19349325579837e55e2a30c46728c1507e128941e913f055c44f5581849a08ba441c6ff110521be12a886e945f52dc5174d05808e3412a8cc4652a31555e0799580a9cf11b4aab534788ca4d1a8dec465237946ae02091aaa3a30f44a7391d0acdf097c1e88372814b51d40528190acdb0e5416e96689d6b06740d08eb4acd70e8416e92a9290d4db69b69504ac5b0c2cb165669877a4a5cae253938b7e4e4ab33d1d511661c32b32d17706e5598e1d7871cacc316f42c743798fd20de2b2fc4f50e59597631986392885596e2e787c6831b09540c642a184a20a84179551782ba0ffc2a5841b2a2e15dab2cd4950455595e44a87d106a159560b8943c8a5714ac36852ef838a4bbab29c083010208ac0168150aca31814107564f847a17ec0f181fa813f03d406b809f206115a62e68568a60303dc25b81bf2601593632884ceac9705a43ae4009807620043ae8009082d592607c8854ac7f03d498d563d863604aab1cc0fb28bd58de0cb87ea804b009421147718ee21de2b19c0a50146199ab18c52d2c5158be0528484ac5b0c24019562b8f36077ab07c55b0ba91db60f2876cac1b12dca3256058cf211d424653718e0a4dc2af9c30906164862adbc0f523b9) (q (ReplayFast.packedGroup 6 0x10549f093c0adc70d5421596e2a3fb19ac20a91fd26554a4e335841508ea493c2719292af0f1b8cbc3516f8d1648ba177c26307320b7495d82ef05a522a626f94b3115245ba8fad1f525e947f68fe96f6b0670bf49d357cd8c465f32c18c2dd0d1e1be433585e707320ef413192bb115e229c45987c310ae219c8bb87f523be508cb9992072de60fec11e80e5092e18aca168165273560be26f9732b05b110430d582b8dc60a8a915d22b26b960a6026804b0d21609e21f856aacbf1a5c2de8724913716e4b2f889ab02f11e4c0b4b818d1a1a3c5c05437915e215ca1b5825a49e535c9e058238e8256bac10c6a10991607e34585c50dc21c92c0ec469089548ce16e9232b0371d3c97a52f18cf21aec35892f125a9606642d88592416452cbcf86bb0e514cc62be85d4a4034ff43c051f5a3ea5cca42fc85f24024e8c91788510d6218cc99858178d2e4cb2c0ac5d130271d0492c58118ba24962c07c5ad0dc248d2c06c5b725e5602e17b86dd1129602616e825b2d45539637194e4b00f141c2be8564b00b0d64b3558038d6a1c22c00c5a70b1e13d443e525f846e497aa52c7890f625292bffc089018959261529648affb045c0a657fb8ab21b42bfcd07d1e12145483257f7875a520284ec3f121395fd693d841527c15fce05d969b04e60e3a990c6fd1126140499057f18e961e5c0bf57ef8a0216dc95657ed90ba178a93ed27d2b515fae42b87e4a5074a0c001875eafd30e5c51457e7820637fa9e4c39927915c66b8c92a0a567140495956cba3ca543430e53c9a2c21d3c9e4918490970f5c42556c987325b2a8f0c06b23c14f0636c93c08d231b7c348527b8db249eaaf7c66d2d914f560f395ee8f43177c3d04d8780aa361a434c67727aa07dc43457e582be37fabf1cbcd01ea074abebc6752fad5e3617e978d25615f861318880afbf11bc27854cd84c65332beec3e10e755f6e34e876d0c394cfe99f8492afb319fcb9857d7882a5f4abeac75706e522162398884afa7135ca7657d190b6178abe7c68d09be1a9abe6c6890d4d512e047944aaf97104498f545182065142be4c26306e548ce3379232af8b5f145a857c787322be2be2d663178d31e663a85a718f15f0e65785a719414a2e9458708af830e5419157bf872a294abdec26b04555eee1ca8a5caf73100c211544b8352512abdbc6bf25a95ed626f86aaaf67138c33786aaaf631a2c3534b498cde2d22a5ec4d729794a0e0ae9282af5f012c0248354ae2f19e4b8b57ad8822180abd5c6ff0d32098c43354d38b9a534abd4c201279d5e1e17e86ff0b4e13fcbc34c3f89be138c61f4baf89c62ebabd3c3e303a159de236853a8d8b59dc2de86c4af4b120c26757a3882214eab31c6832cc547be231875c9097212c8b191eeaf4304f47a8579f8b4e4b52928c5a724a1456e2d8915aaf3b11142b5579b8b62137c2f156778d2e16f439642a385fa0f44b3b429385260a8c33347f98d321fe2a63c26d298d41162cb9044a69b59749a6463589fe18d2bccc41129d952ee18393b6a86b04540aa47118e220dca31ad4350c6a18eca5d8708a81306fca0457978cda1c22bcac43f081d5e4e028804f03950c9619288acaf231814b14934eaf1f097c8e8578d84421f8c3e98350a76b22b4453889724624ed2bc5c16d02a15e261319776af0f4944bad88bb0c76225aa80c3ab2362194ca8057858dfe097c7c2c4731f0950d637c8895112e22e44569434af071a64bc0c89b09ea4aaa9dfc3ab277d5dfe34592aaaefb58cc0c7575b8dfa1c9445d975b1171510e1ea869904c6510abbdcc8516455de644b884d0b155dde34d847310fd5c5623c9714aeeb1ce439d86a10ba95dce0f7828caee3196c15c5435a86a1c22348c6910c2d2c662dc8b18a6eb482c3a793752d51390e97892b6976f09347214bb1976e2ec2bb7ca8317970e645714bb7979613645db576dab861ed2bb5ca97082a2b72bb4c32f0da15d9e23584c8ae834584b939154a757096c16c93aa84eb09d4333522ba4565d02b46c16b2d195d961e59754aec73dac0ce8ea2aec35d8450f539d85b24e72440c5e90d2a08844405209a412493aba7c5130b2d32160bc85c127a61632619c5c519092ea6428924e96a72ccc5a982d917252d565aa8ba9074230ca5a2d74f16895d26ba48ae2aec30e8c571575f8442185abaec5bd256d5d6e44b9759a4164ed2322c6fb0c8959deb2e9676aeaf16e49b7889aaeab1a648f454dd8d1619b49a654bba976229aa22d36b15b9453e1cf914e8d8b13d495646458c8a1b1444b91d511765372322c64528892f360e981cf013a035a5aac399072a2f3259dcb3b179a0e7c5aa4b3b87420e8c59d5753a1b2430c28a8f20aea342cc1fc9082ae9f0e641cb8b54ae9b173c39d574b872a2952ba4c3a114a95d1e8708ebf03663e1ab94d7290721599e131966723095d162e79220ae871fa49e1574187464e1ab9fc46b08515cf60bc96be96670b8416e8b32ae77072c39981cca823040c0ab9410add31744ae3569dac665ba2221c4430c3541161d590472b420eac82283070e420f7c329969cae73137c82b520785ba481ab9bc46d0851221644294ecae670b74b99573589ae1694424924eae671a3c355573180860104305572f8b4a4ada98ec4ff26395b9e33d935d05b2096cb7388aea70f0f0c9c3572d8742) (ReplayFast.packedGroup 6 0xcf419f941f313934c661d827b1b4a197c36685ed0c9a17bc2f9834b1ada08bc8c591a7067a35546e18b3d17a62f745d685f92e3130ee13d83591b4920be028805323f10e261c48c3b074e20ba61dd72d15f12dce6948d390c2234c21c4c9310d9a2d6c32f8389071e2dcc383984c96e71b3432f8b5b07120e3c13d833d16e630ec1d38cbdb13256921c4c38916e75fa41d397c6871309ec366984b0cbe2dcc1c48c5b07d132d69d791f8995317bc5794b5b8bde17cc119969307c635bc1108ca9197a0e9c5ad82d905d63622654c5ef0be608ccb4983e31ade17b41108cb52cf232a2b49c5ef2d2617bc2f9823304f635ac1ac86cd0cbe5a641c783930bda2bcc5768a5f0d2a0ea41d58a2915f24a54c5a87bead3317bc2f9823304f65a646b58d6f07020fd46b656998bde5a4e1108af2a853549c0348854a3f334b41a58d6c99532a1c1108b72879f1b9c34a83cf2d252d5e040808306d10a0e369980c84f709ec5ab846505052d5e8fc83a704f637bc2f685ef050601f4041846b08da0bcc5799699285217846548b571962188c1708d9aa54729dc2f68d0f1452297c9518aec85070a0c13d5699ad323792c5cc7431c1561f63a186eea85750ac23184611be150aea158e04ad4b115c22a8e04ad3337e43088d769afb35f470954c588ba118c6ed528b82e261f26f7c5ef0be65442685c5fb1ac214546854d7d9afa18446f7427b8be617b413d8253041e0e9c8fcc7431b27384c687cd0f15ed359612a96a484f72bdc687827a9987370c38b8e0897331c5c3a145e58dda14d213dcb991bc2364c6b286cb0bda2b0413d8743074e1c5c945853b066e297a13dcb991aca330c57b8dc30e8617b4576866b0bde2bcc34485e5074e28a45508adb04f611d4b4c4d939aca197c36685ed0be6144c6c98dc30e860e9c94597e914be2a34a62838e9b27144c6b38d230a2a1bb47024d67866e551a65cce131bc617ec6b34b99997217bc2f98255045e17b47098de31ace35f42fd8cb5180a08845cc4cb98bda384c6f18d671b3e17ec65c82dd1731316e0c1818523fd2db662d8d92960b2db41e28b0492f3197c36685f30be225dc5b6897907762dcc8fc8390b13317b42f99898b16f357c666848b1ab162d63a792ba8163499c05858b399aa36dc2458dbab163339469c95671a99369e692819d19d50ba603a807105d1355e20885389a2b355c6d3831b1a2962be67983f519e962b615b83b4adcf0e8cb7358ab8bde17c42af844a9a9f353c2fd8d70b15314c4c5252a9a5524aea945ca2903ee2bb2687c5ed0bde2bcc3118aec8bfb4a2c2fe4cad85f21d8a62dcd0f0a2a362a5a5c5ef169619ac62d8cad16b6138c17086ae98b719ac34494e30d4e138c5ab4b4b98b6538c5a558a78d121b4c76d58a588da22aac51c6a51b3d628631194c2b13f1d0c378589d82164b7ac4dc5ed0be60a7cc4cc251041d365e6cb8e08b12f358c2fd8ddcb12b33646a180e702be49f2c49c00b2959624624a80d8a57f044c95f588f9b4e0fe46c4588d8b32622292dc46f24b5622e336920eb11344c42ef913eb10f44e42f09130ae535ca41c5588585ba420ab26c64b2c99620e16c82e112e5620606b81ca864b0c94385587f8afa1bbac3ec33706d1447e8968ed70936447abe8d8792fa161ee91d8a86b0f3482c3a792d50d6a4bd2c3bc849112561d645c874f26d561ce234846f099161c6234946b0abe00bc2234e319c623914127822ab0df61bc2d685b9192d61be64585a7190d61b612d867b07961a6437d8475112222bc453886722961ae4baa524984b64922c35c6e3078e4a7a9e7c68104064f3ab81c05100aa15aab71c3b305751a4636f8221243a0f6445e88bb10ea1f4cb718690a69318743409348850f0a1c055487781125c0a438c3f707e242fa0a3c055028d1f5e34d82fd07761ba411091db10e221dc8b087550fae4ac48f1d1e323bd61a60b6959e85ab0f04a6742cf85aa1904167565785ee1b741ac9656b0af1a54c2b53a181a64c6c9d04ec3832e3b0ac33c4670895619637085c50e59476e37291dab0c713f43708644af1b1b9cbc6535b89fe4d6a1f9c3f305a1618624180d109a5617e1de905cafab19c4b4c572b8ce25f5414552138dfe1c2c45788a72e5660e28bfc5e70ce6484c95d46c18d7e1acc35c86c122fd0dde1318376a8835714bf592068fbf0f043ef985f0d6e5102c2fd1e90d621f7ac2ec3d12a09616e336870ab0b319d4369870aa863214445f885323aa0f04a185857879e4ac4110929d05a1615618682710721614e7c3819d1d7d220612d82d91101614620f853aa3b71a4c8ed584f8e2a181ab30c4792cc159ae1e1966aaccb025c019536fa6de163a9a6c6c30d761ad41cc83c12cba4d34b32870ab09b5f1c546584b808200fc1a05849867a59541a158478bbe43aac22c4e30cde5cca923d2472f91610e025925ea78f05e49e386c30b1960c62f39842af131bfcbc442ef8d1e60c402382eeacbf41942fd8fe296cf0f1c1e58b66a6b348c49ac44f5ae5e13d4b2f58438cee1962c20c43f099153cea7988bcb07f0f1c43e53cd87964f32c1ec7c5245d0dde1e98376b07716fcc1b5431a45e1ca43209430b073098cb8a5377a6d622b441988af102e13fc20a93772c0a176c28b5837a60a4ada9e8c8bd27a1147627f84150a3960d62de922ca7c3))))) (q (q (q (ReplayFast.packedGroup 6 0x113c02f8de119e2115c69781b51bae1e2c2248777092a12ccaec8cf69057012c41547d99a860414009877b02be048c18995311ab20c746db87d910de362a3ecc15f1a8600dc076875d0eea1f6467b9637058a20ae6f78d708fb300dc0af80ed0eba1e746a1803d0192047c36586cd0be617c40278095006604742bd8ddf0336077c2ee8bac8193004c3d2811f006e1b2c36685f30be237bc6b8804b018203246c5823902be0fc46e587d9058a33dc027882b17ba00f40798095006620bc0694bdd905637bc6b880c91b1608e4025959b006e336411b9894905703246c58def1ae200dc02580130f4a030411c815f1bb20fc46e587d9058a33dc6d281bd01b612544158bad9bb62c463768de28fb337646d2959b0eba1dd41738277046e3364a038cf72c6e5a6c6a142378bda17cc13b828128763562064c0c919ee1f6466c808900261e946f78d710182012cacd8dd924ce00dc0af8bdd1ab238d411b875d0f3a1dd45d681a31622372a5d6c0c709ae077a588c1931a5a065c69793191a851f6612a80f9233a17cc2f6941f1ab209546f78d7100261e943bd811f0d9a36dc1a1831d2b6609dca8580971a8604140918157111e34ba217c1051809032600987a51bde35c4060877b009e03246ac815f085e00f404a91ff020230346db87af863a048a217cdef1ae2004c3d280c102be1dec9338cd9085e09dc1d380ab00163774b588124885f03d47be40c9809e095400992670bda17cc0209531041e507c189827719b251b4ad381571a864afc69740c19bb217b42f980f101ca03ac6c58cf719b23034a0f8ca91b6e356413b95b2802737bc3c380371ae2012c6878d2f02ae364c0da8759002603bc6ec4013802635c46878d2f02ae364c01b804b0f0e06d43ac80dd02060304a978cd901d22dec6c540c181ba1e1c404846f08ce376c6eb8de12b22152c3088193018210e4c488cf6802735c46878d2f02ae364c01b804b0f0e06d43ac80ef1bb2032466c87871a1e06d46978d710f5e2024a97846f08ce376c6eb8de10a96523c3088013086d06d669785ef0be2113cacd8de108ae375c224844b095e12cc29f8ddf19ee06cc44f40c99ae2343c69781571b26012c01b86cd0d8e17bc0da80c9010205d46ed80e70eb2566c22a9559175906d63b980dd0eb2566c07b81b519ed03266b88d0f1a5e055c6c9810300961e1c01b80c91b161f6467b842f1b960d34adc819303564c6c6a1442f8fb233dc0748759089e1e1c36686c70bde34c40a0853f1b124ba46ef8dd70392114c217842d1bb212dc5884d319a6206846ef47d981d21dccbff81b31a62377a064cd0f1a5e1dcc0648cf701be06d60ce97fe8193343c697810302ae1e1c0648dcb1a5a373c0a081c91b12377a064cd711a1e34bc0ab8d9300961ebc3c38037069a088cadc81e3035606d46ac8d431bbe01043ec930101921d626e7c25506d2506c1f095d52d8d36d61e38b689b4b1a946f04d0f9ae2343c6c58239009600dc6f08cf102be03b43ac4d0f9bc609546b8804b006e343c6f086ed047a376c0b1875901ba0bc26c9c23d1bc134c6698819d19ed34c607681950eb2350c9808dd92af234c26c4c53f0bde17c42a3854d1bb660746eb4d2d833a33dc07a95d5032a350a61dc04b047a1d623ecc2531bc25314acb845701fa051c6eb40639a2e2d8c6b886cd0bde0d5c0318cbd044235641a0831b14b103260758dd880c7059461d80c900c608ec02585ed0be61f64a0f943f19b20c4c01a91be8fb3012c6ac959903c64c4a064c0630fb200fc11d804b0cba197c2f685f306960d1c6978dcb00a2042c9d791ff0326070c0dc80a719ee350ca0f81651a5a1facacc939a80c708ec6878d2f0696343c697806300be113c6f0959b08ae03f46eb84f7233e12542598ddf19ee06cc06494a50ee934c62298dd69a5b03840738cf719b2070c04a80dd01a51f661ab8cbd0fb20d2c6978d171ab2078c0b0958d0476012c61d8d0f0e9a1eb41128de10c22375c69684690de934b62f785f1089662ac29f85611bb6377c2ee96449a1f3784678c44f298a115c661d8ab1bad32f6366989b067e50fa3eccd1702c208ec6ac81e30636088c3d687d906c530ee0768c3b1b1532d615282ea99530254a854c3b87ea03840738db719ee3364606c09501693026ac395311a2e0c4c602c15f02452f76c4c827701552eb69748dd696cb55746d44b05878e2d924bcc0e101da33c21f5cdcf24c2369213dc195032e33a2062c27b018a0f0c06283b912f22c1213dcd930e862eb4062827b1b660fac6618e12975b17bc60485ed175a3012062c0c514ed2eb63118c0c818b03146c94b638bde17ccac040c5818a1d0a5adc6d32e312d2e1c883b2967b00fc2f985f1013a0434019438987020eca062c0c507120eac1d385ed1452343c57b8a8d15da2d2cbf592a0905f070c08e4389874e4a8a062cb5b19520e246da80c5105e30ec1d3827b0d9a17b459e8cbd06792cf65d68b3d17a64a843f28bdb10ae538a417cb5b071236d406283a704f620bc95140c584f63694062835904f62d8c417c6cd0cbe0e3c6d2882f0bde612c19e833f18b6462c65a40c5987634c4696827b1b4a20bc2f685ef0be60f940c981b903863504ad298af011e56040708d6d018a1dd43d38d8917a62f745d6943f0da63554b8c94209b131b342f685f33096) (ReplayFast.packedGroup 6 0x1bd468785f10bda109c28985331a763694211808100fa350c0b38c032c2202dc013808719ce00dc2ba875d0ebe351467587750a7e152caed8d250326053a673c1671a32342467392751ae536966a18167002655046c58d1b006e1d7a6c9c513084d34b601b8039006a34b46634d439bde350a6c5c53f02ce004caa085ed0be2379402685430a9637dc699816d2b3e351c2ba958f1a3534ee00995411a5f037467e9595012a02da687c0130bda17c423284228aeb04146ff42c7802655047008df5002617b42f882c70846119422784270a2632a4a4e81671a1e15d44218e0901de338401a8de9009a48dc12482431b5e561c6b14d0f9bea004c2f685f1058e108c232844f0106020421385131952343c37a85ef0be6561c117929a9a5b3334ac38cd29a1f14fc69685ed0be6343c01a8d2f2b0e084419d8cd307ea3352696d6072abd343e0b380ef293a4972163c0132a820b1c0778df4858f004c65482c72ae6549a163cd8b0026550437a95871a1e04dca8d85132ada50aca4e82c69a1f1b3432f86f5066e0e3c32687210626561c0099541285617bc2f98d0f1a9234ec6a0816700720d941178d3d0096497c1d183971515343e37a958700265504a4e85ed0bde36c4687423f80a208fa687c0132a8250ac02185f30be23814687816700a2042c6968033012a340a687c0130bde34e4687961d0a7e49526c5c0130bda17c40408422858f38247008d63058e34da6c4d5431b5935ce0cb811a9ae303b40738cd09ab75a946f384631bd935660b381591a6935362a5875e9a8701340258d729a6336e41fa8daa9a5f00e401a8ccc9a5b011c00985ef032e077c3cc879f24de50b424a91bd1a5a48dc01c8d5f0236356a696c235045a4a6a67ec0ef19f9345e32a865d2aae034c0e484c89a1f35346fc8d392dd63814ab78dec99ef06343784cf187a2031266cc15728a1330e0ab97e699831154b254ca98d9617b42f88427084611b429b4c098e661762602ce13314637f22fec6d30ce617f2601c5ed0be2025c9c480b690570144089882a97bb37bc37a4b658a7e175259ec7170b352c46a2a80aa905f11a4c55478f82821e3c42385788bcb117c2bc4487809e4ec2173c2b7076d0b1eac4956a8027378c009859b1bb908fe08591fe846f5bb48c64013874e004c1758d8a8027004c68b86cb07ee0fe46db8da90e2e17946b340f18a5e359a064c0fb017a0e9c2cd40c1809e2cf2032c5ef0be2619a031d2672b4d004e03180131b52047c12282411b1632f46ac406380ca37640098da902c2018c697810301e2336411b81230efe03243d480c0846f004c6d485ed0be60c4c18d83191ab236dc155821281e3018c6978103009201946ec80131b52058408f8037198217b42f980eb0192048c189831b0632356465e91bb0426362c6b88de12b3609dc1d3834b0d4a47c460182e71816121c16382bf22fd032602480131b52058401b877f2b3648da031c0651bb2004c6d48161023e00dc02880c901e21f6c3bf80ef046e33dc02387590f4a08fc6ac831b0522048c6a18101001e07e44158cd90502362c0318362905717cc2f8803d2cc908fe0328dd901de00dc06480131b52058411b8cf7008e1d6493380f10efe014408f85ed0be617c40208cbd1b1608fc18981230202002c08280331a86025c66c80ab04ee46ac6f08d710d4a0b14520423f8026047c65e8d8b008e36a40b080370bda17cc8dd82131ae2378413b9550846f01946ec80ef01e21dfc0648051002636a40b080370bda17cc11b8d8b047e356402092bf1a8604140918313063246ec1098db71ae2378413b82ab1876336493381b4847f03c43bf82371b1601946ec80ef019201440098da902c200dc18d82910246350c003800f257e1d6401e87a519b20a040fc423780a2004c6d48161023e32f46ac831b0522048c6a18101105e4afa078c0651bb21ea411b80c181e203046c58b631ae108de01b80651bb203240098da902c248dc0258d71002636a42f682372376356418d88dc846f047c36685ef23160d02064c44f08be114c6618dda80cb004c08f86cd00ca0d0465e8b6480cb004c6d4955d00ca350c08280131b52058406481230efe1ea408f8cbd1ab217bc2f9958105d635c413b9420836b022c07480aa819301946a180131b5203240b0811f006e1b2c36686c70bda17bc2f985f106360c646ac8db7008232f410891a9042646ec1558d8b0106378413b8d7119b203a402595a70ed21d74a468cf11bae55949734065802636a40b0811f00ca03b407380e11b16336467b8cbd007a59240279301257e34446ef8d2f1b120684a284065802636a40b080370bde17cc1fa83f91b6e362cc4d96492b02356466c8d710636078c175827700ca610a064c2491bc1004e0099267019220ac6c580ed1622057c0da87a50ef60fc41fb8dcb1b6e0e0411b8855232a09dc1d38d5907660c4c11f800f024508de0da882b1b160fdc6db83f11b960e04076815f00261dec933865f0c9a336411b80ab28da002c1898c09056e0ec25d6c67529a92c4607d80f719b233dc11b8089015520be03981b7029920ae58880c901fa095408f86cb0a720bcc6ee87d9874e167a0dacd43036a3364064801324ce56a413b82371aca362a0dacd43020a20ac009877b02be048c18995311ab206d43ec82431bc106d606485ef0be2)) (q (ReplayFast.packedGroup 6 0x17042e389ac890f24e42de893e857b0ffc03382bd1022144ca34843288cb1194bdc439b81ee119cb234291977e516c14841af835e1faa1b6c0e51c2108fe3808705076507f629286d083f70c6c78f40958cea541a02fc05f2216126c881405f8946127c880405d807a17cc2f8848680b714543f640158d9600542b34057802210442fd8d4f2a720d2c693401588ce5562009c05f01ba004407380e112f2004caca8cc516c633946678d0f19b60ffc30880151992015c6658109032a016c21b84d12ac5016e6878cdb0a9a152c6718cdf096e5f7a02bc0111a1e336c1ff80c12602331c67181a10a9a590444f401581ce004c4bc959519ca03846628b63199e343c66d861100ae013c95f801480af00442f685ef0082016c4ee40158026039c4bc80e1198a2d8c667959519ca343c66d8611009e0044365865f0d9a17b42f78ccb002a00fc0b5805719aa0e3c543836d19ae070cb0592ef0ac6338c92d819b04a22c9c02dc5fb1999015e00980e712f203846628b63199e56546728d0f19b6184400885ed0bde626c66685fb00ae070c0eb8b2680af332c32a865f0d9a17b42f78056802b039c0098ccb12f203846628b63199e56546728d0f19b6184406e80110caa197c36685ed0bde016cc4d8ccd0bf60054654805799ae0e440cc8a87164e071439f8cf11801005600980e712f203846628b63199e33340f180112b2a33942fd8cc7020a343c66d861107fe015c02f803b0bda17bc013808700ba335c0cc80150e962c9c4088797038a575c21b81810b6e338a02ec01119ca33342fd8cc70d9a17b40e192ef262e338c669834103360c6c583405b99962d8c6678ce50cbe1b3466a838f00b6009c02e8cd703864bbc98b8ce3197a0cf4688819b13e101762f7836d03322a1c4fa861101a2343466d405b96c6333c672804f0bde32a466b836d033223ac54389f523fe18440a5806519b5004e07781fd002217cc4bc85ed283e357c00985fb1bf1004e07785f312f217b4a0f81fd1abe33f45b18d77009e00f404a91ff020230346dd805b0026373402e87a30f521dfc0fd8d33047e1ebc68d41fb80b603741a6910e80bb078c02e81fb04ee542a009c9790026095407785f30bda507c0fe8d5f19fa2d8c6bb81e3009e00f404a91ff0202016c02e80dd0d961b34654941b2baa034c68b8d33023a09dc0c981c9235a07ec6fb84690f4637c43c285470281004e0fe80ef12f233f4606801283fb25e45b180e117ba07f468c8cf9002225e468185f30bda507c67685fb00be017467786110dea18bc43c87a51aca09dcb2741fd88de529c00880e117ba346467c83ff12f2340c2f985ed283e33b42fd803d00be037432a865d092a134c407805103fa11bcaf0816f0a26021420d824d0ffa33bc40395d683fb00f45ee85f312f217b4a0f80e119da3464407882b092a33e40088d030bf6197c36685ef0dea37bc4378cef19ea0e3caeb861110122a1c3d281fd0736593a407c49501c233e40088d030bf61b2c2f68ce9101e11bc67f85670a962b1a407c0e119d200444bc8d030bf617b42f7880f19fe55642a58c8f0c222d8c677480f81c233a400885fb12f2017406e85ed0bde2d8c67795d70c22203c4ef87b3031a51646794d1988ce54ba687c4b31a1b17bc2f892809953070c0694c0387fe10ca4bcc0ed01de25e46b88d8f17bb0254961475fa4ce1decc4980ac8bfb4ff4b11442788a648da163c457246d004e6d683f51b75004600980113152539c654406195ba17f457140118dea00440308e05047a37bc6bc406180221bd43af8011058e08f421386f5002655045ee8d770bc2300c030805d046a17b42f98d0d2afe333c94d8d292a62083c189827728da559c3cd8d3d03be06740cf8cef1a1235ba601c06100ba08d42f685f31bde3434667929b2a62083c18982772afe51b43cd81df1bde4a6cc4d8d6d07da35bc0c982350cbe1b342f785f32b02223c98c929b066a0e3c1f042c7884e0044030805d046a1bd400995412856197c2f6864d0be6561469182c72a62083c189833504ee370c6018ce5057251b43cd883f03be064c1f68dd11a1e53bc29f85789a1f34e4c58819d1a06342607a95d498071bd4008875f858e17b42f9941f1bde55fa213c0110dea561c163cdef2535004600982c70bda17c4ac780130bda17c46c9875f1a3a56c437a8d0f1a86004caa08df101de50ac2ba8d490022300c66f40118ebe004caa0942b2b6234746f880ef0dea343c6a180370eb21dec7028de7291a1e74008902d295a077c69a810100fb064c98b40118ebe004c1639541285617b42f78e0300fa337c00892552a32158428985331a6a40b4abb40118dea0d5c03e8d2d0ebe337c00995412856350c6f38013058e55047018df101de17b42f884270846144c29980812b6255dc3ac8067205a15d493388111bfe34d4690800b0022567c056853f09ae587a03ec013058e55043af8df101de1bd4a1585ed0be2563cad89577084e108c289807d08ca350c2ba945f1a411d7e00995411a5e1d7c2f086f500260b1caa0942b1a1e350c0b385ed0be2342401b8067108e109c2898d8b0aed34263af8013058e55042f685f12b1e55da673c75924ce588a3afc6f500265504a158d0f0bda17c42138d3b0ebe339a675c19329dd339e6a181670a260d5c696925c8ebf0b1c00995412856) (q (ReplayFast.packedGroup 6 0x135c4e744a7894e2472165c72b13ce19e466686d70df21a6c0388077073a13cc3b7801701ae01046ae8e990186251497a88af114e5c5cbc482cb13320f7c7f944a780e201dc1ce84f3002e035c00d804100ea136415f84a71d3208ac7eb82f1058a3f7a253c4a70e5601c403a82f105ba331c4f285fb20e9129e038804300ea0bc416e905e857f19bc66686f90dae1c2426c866f0d3611cc0388077073a13cc3b7801701ae006c03a88af114e208442b86ab1266129c67d842b2eee59c415f822f1d3924ce26c866f003601d416082c52eee08ac6ba47b985b659ea1cec39d0edf18d44f4872b13d625dc6669487115e215c336973313ae18d44f484e313550e761ce876f126607644b5439d8f720b741ce476f873a1ee4395876f05ba25d23b7c075003608ac2e8839d0f721a84666807300e201dc36b866d24421cfc1dc8369126e0bdc16e895b12d6620c17283a1290e0d649e488ad114e076c44587c922ee5f048c2864112ba13e427186a70ede40523f8ceaf058a404a1cec973073a0ee4b7483c912890e7639589e712e61ee4666988312a6331c4f08673073a2664a7c898d12891ee6666872b00e601c403a82f10f7225d44f387f106d226441ac83c3206a0f7cb36899c8fe31ee4395894703b2274a3dccccd07421ee4336948711661fd43f883fb06b224dc49a81d9131524de35085d1244225641ce89848fe31ee435083b90e7e5884b7485a10fe225ac1e489408fe33334a4388a72462076449d893d25ba24da3dccccd07421b5c4b987f12cd21ee44cc83c929f225123f8cccd06b2263a3dcc3fb0fe2606c4d347af833a3daa395c07100ea0bc43dc98830e561ebc01e8041119b414c71f82851fc51ee63d7803d00820acc466472b8e821caa3d7c7af0f720eac475490f87765e323d7c07300e201d403b95490f720ebc39588ff0f5e5f641de890e922b620c16e8948921f234c48788e3122a5a4448e48ff803601d446dc22b2db522a638d8683076121be1319856901f1b6c9e247b98e561d0403a92c48f5f098c12f894883f707ec849831d1e251cae31a892c8e4f5f5c8e4972e8cef08848ed405f80be3b2476584991d8d18d64c497d9121e23fc395826307961a64038807505e218d4b6983930e4e22248e886770cd6261cb9946358e560dac47f867705ba0f2c038807505e22624bec86990c6a1c8c020804307c63f6c82a87af11121ee44a889bf101d1ee633585fb240d1ebe39588ff0d32452cae1894a8e5723fc33b82dd079601c403a82f113121a6431a87230082010c39588a912ae21bc4a683e3130a3f6c82a921d0bf653ca395c8ff0cee0b74038807505e2262434c80410e565b4c902839312ca236a395c8cd00e201d403980770e560e7caa5472b8cee23fc16e807100ea0bc4020872b1fb21ebc0fb8ccc8f5f262433b97d90c6a25f4b3f880e8e572624bec88db121e19dc47f82dd00e201d417889890082010c3dc81f712c2597a33bc07100ea0bc44c497d911fe1a6437d803d0082010c4f0872b133222a4902898312a60e7c12d867703ee620c7138fdd0f5e12244d3472b91fe1a644e189832b8a475446089c90e56273a4e1c98911fe1a644ab8953131e26fe1cb978e934b19ac1e58699247247cc90b49898c6a24924b4d28503bd2596ad6898491ff23fc4b2863512ea25cc3458957129226241d58968931318d44ba88ff12ae25244b9868b12ca00fc020917112d32564bc7895a92af01c403a83af12ad2596038803f008201d41c9917112b60e5c4a4895785e25b4a47fc97312ae18d44ba97d912de01c4020807505e223fc4a481f7073e0b847f18fd912c31c5c7f048ff80e201d4178863512ea1a2c01e80410d064814b6982b712b60e4c12c91d112b107ee18b81fa8c6b18d41e588fe8c6b18d44ae896512c24cac453914b2d3e256247fc96511fe18d434586d526da238a4b2c965114e452c4b489c312d525a64c48965114e452c31a8ce912d2169c91a498992ca229c8a58635301e48744c4803f008655324b2c96526d601040218609134925964df86350d162714c07803f008655344b249c589c619b40208043117a22e442b874f0d56303438782d707261824b69896f05b625424dfc6350d1600fc021954d137e30044e249c3a43a262a4ddc4e3226125964b2921d131118d64b986990c6a26ec4d3803f0086553466289c299d300fc02186e12a9a259231ac635131d240e110986a8c6b33a448183c70dc61b54039807100ea01dc31a82f72a9533a667488eb0dc61b5401f804122e20e4c38688a722965d944b94ce98daa0a8a4c3c98b09c6261a317d8290c5d338e45e88572f61336e2af858699a70f1c170914d2d3d0a8e37183990545252e4a9969f1295333e34586a8999b01cc038807500ee552a665c5a728625e7a663c04100864de2662cc011391330e45c874f112132a60248cc2991f063c0e54c0d8da64bd2600c47526592efe0249302964f1aec91a4b078cd219cc336973113c12b1e28094da918b263446249df8cda1c3a4eed2430c8e4f1a4d6c6cf0a75265e1cc97ba931b0764484497984861174816458d9bd6163249fc6d50cda390a43cc66d10f122a61d592b490f316ac454486f932e5f644ce480f931a5f644c847fd8112037c58897fe8f5f179c43f87b525ad1e8e36c92fc893f10548ae4487890e) (ReplayFast.packedGroup 6 0x2c00180e52736031a0d5c109035605fa164c2c912e1207e1a594108d271b9421886930b6e11e4280881f0949005e00b925a960f005c62d4147802e051a57ec01729752bee00b93be93d7005cb4349e9802e57ca4f3c0172c59063600b818c93cb005c6c349e1802e54d24edc01726cd275e00b936493ab005ca0649d3802e45ca4e8c017276d273e00b92e2939b005c97249cb802e47324e4c01725cd271e00b92de938b005c90c49c3802e488a4e0c01723fd26fe00b91a48067005c0194085802e02124dcc705031526de0ae8d4c91371a6444d49b59c7a41c42459060936739541408ff093631b2cbd18010912b179c36d82f71129190631c8641307a1c224d7c01708de492a4d5c1a325a526a62d194c885df0ef417749a78db24dda4d1c67923e926861e39800884f0134213499f8dfa4d6a3afc0e70ebd26760b9943c9333013466049959a1600424c8c0393085263e36a983a931b169cc0c489b8dc2226a4c5c6fd3071262636a8e42930f1b54c1b49618cd625824afc95f00212426026890891a762a4469436d808e0db228ec6d90a39261633a97f4930719d49f0497d8daa4dd24bbc6752d69048e0ab812292eb0414add48db81ee236a4b9c451180513ce18384f2808711a4021497181c258da286c50d2f2925be3458b8092db037cbff47a182be1e821e9c3d32e1925aeb19924492cb1bf49da47c18d121f024b0c6892471257e08f95c090d31b6c434495d8dfa5c52145c6710515256e37e96f492b30fe4b824957878e5a22052c65d014925562d391568ea31b8c3a849538cde5bda4a8d5df0bbe49c447141238206048a00ec48b00121da40568005001a0072213c0ef084d253e245872a836706cc0ab81030a9a202caba494d95fa0e641d18afa890f0fbc84a43dd809e015424384cb0bae23240ec83dc9287065c74048a3832a3e72221c17927a6490a1eec4871262250c4d189d1009e015426585a1002e271c010801f004625b41ee89cd0d3e110a1eec3dd0cde1a2c23a86fb0bd2228c45e915f2f56219c4ea899504b65fdc4a745938a0e164a4a5c5070afa14da4a4c64b0ca2133249cc4152211164e02a80510afa159a243c04f00a217644a584871272250c4e389b108f2252491688b9241625347418593032a5b144dc494d80aa01440ce8f9309363e5a2c9c9c71286015402780511d0606542c98501259627024a4c04f00a2068c0cf8e829273121c4a481d91271252e2ec89db139626dc2d2894980aa013c88f4947a49e535c93d494591264bb4452494182e6522a49ec299055a24ea148c1e3052124ee26384bf0ccd24de15682990979053e0e3814e926b0ed41db8385068124ce04780e103361de43bd926f0f221e6ca1681810b4a238a496c55d271d24960088cd70916373248ed257098e56da48ac54d2c39242622b832083fb05cc0fe943c91ff00d467348f9832a0502475c3a10746283a405c7771016031c006843291c706940ef48db89660352469c53102e611b42c391b32bda143421048c589865122439c50725211dbe43984a48e57039cb11463588b2118488242c585920b1480f42c39d523a7c1618ec08a3f142c0c44519805600bc0c744f387520cf2253c3f921390e760b697fc864300e4a0042ed82ba0502174c4e309b23052165c3ab22e10afe28f86b50a3101de31b870e80eb48c48bb915080e7005c67b4071802e03f467b405f802e014494440438abe51ac017844a80830d24adc403f8daa4c14b54401d8076122c22c9328802f234c00e8017008600fc02f82dd0082263c9bd967913c1017e1de801d0732098c583805f0e1d00fe01f88ea80bf005c45388b322ee1fd41b983fb05ea0d5cc25403f8c6a00fc4964041b10624544a9403f802e00fc02091710752017c0389883129101c602f8017007e01048b883a905ba0b644a9405f918a01c403b94f9002e0f7c27b803f008245c403a83a905d201ccaa488e311f2242448e803d87865ce200ec72b1249005e39580171352005c1ce899f134e25743368ccd290e22bc42b973309be268200dd437290d005e1ce801712be26cc347872b136a19e4666948705ba22bc42b86ab09c626ba00bc03d12e61a34666872b12ea1b5c26c801728f6252200bc03d12e61364346872b12ea19e4239807100ee0e74279876f199a006c0208075002e168400e82bf115e208442b84a50d4e10ac02f9671045e25c43088fd6803b1dbc021839d003601d488688db00360074021807500ee08bc2248971204a184488040178ede23fc00b42bf8cf2521202fc041008617ecb874017807a25cc26c868d0e5625d433c8ccd0dae01c403b839d09e6005c06b803f00360074020804300ea08bc224897100be0afc17684a31e6a3fec165902885db00f44b984d90d1a1cac4ba8679199a1b5c0388077073a13cc00b80d7007e010474c8e6d1d3a0b2e18e870b0c2253aa15fc72b12ea19e436b803f00823cc47fb831d0e1622bc42b8cc70d4e17ec4b7403d857e24cc0388075094e0bb403b839d09e6005c06b8ccd007a0c8416d82cb050224d470b43218cfa096c0388075094e0bb434d847300ee0e742798ccd0e5600fc0208d911e023f7c6c68321063a45547c2888b115e1aac38589e6857f129c3958953057e2552499c4d9126524d601f803d0036010470f8e2b1c720c6c1628e309267)))) (q (q (ReplayFast.packedGroup 6 0x135c42445f9860e2a043538a8b10b229e4541853914c21b3c36682f50d920ca4afd9183150a2a242f384e30dde15f47988a7f09de44d460785f91ffd216629c830715021a9c5458a7d10b21bcc1948c3290b32a0c7be85a10ada3cc453d972f246221642f184df15113cc67988a828a730c1c5408a831e3e2a3479c8cef10a220647c9853914fa2ea453c4539860e1a9c545966314261b3c53c867d112629fc2e692cd0afa29ec196853908225f4a7c9c3071e3e2a342d383e321fd1a9e1838f1f14c21a9c5468f8511721d3c7c943f391761f4c45e87c307e60d427c9c89126d63e4c5094f858dc65d5451746a7860e2a0c3538a7b145e2a2433684df2e66222c40a874f11224dac5098a8526f61044a768a789efb02bc54446a7860e2a0c3538f31b0223cc2353c30715120c1c3508a611e3e1a9c5098891115e1f0c51796df110e2a1a353c6a1060e23bc4f486c90d4e1b4c36a8a8514fa4dec714841f04de279a353c3071efa1ccc47789e914c228bc16e868f0cda1a84bcb88af275a1f0c43a8857150a1a9cb998a8709aa487c9f54f7d860e2a0c51783071502298478f83091efa1a8434e8a7b150e08cc2d2822120421cbc8114f7d860e2a04517873f0b423df45098f8514f63e9495697ef0d6a29fc2e789f529f62a227d2c85111624dac7c9d3ad15093e16183873f0ba23ce27bec5a115023df453d85d11e613df633d825b0df211e434d8f7d10ce213c45792ad0d6a4d727bec6bf0d6653fa79cca831e6307644fa4f1f860e3b24b908a609d97137c3468479094a48f4bcb4ec987760ef45164ec794ca29b45398a6914d629c426f8692928b28e451d8a31146628dc4a28a3e9d5f11ac27c4e9f82a2072a74ece9d077e0eec4f94e9d860e27d41e28a609d33140498897ee9d1f0b8459748958b4e60fc3718895117139b633788172f961232718d35f2a8a494a714c5ed0d02199a353c6890dce188c35394f10c25389e9d4921c9c3f1bf427184750d56222c90597b722a9005e02780169c27037c0d9440788da4f54368947d080d10d61ff87f71002524c21a4e1180aa187492a85070afa33fc0f589d28f1f042422f878e9c0b092401b81612919049e32e86550999003e00781269bf300dcac94deb82ce49b26f4c1032bd52d66743819d1e8d2d063748a76966b2cd45a0890f16b1379eb65934f0c0a1a7c9a34ddb8052376a6f2c1e9045d378e0ca819d1d1d3786326871a9b7302040978d248b732b142dc8ad0993361840194c8d81ea0212592d4751b712c665008a8302f22b422d7c5af16322c9464685bb1931377e07380ef1c3d377680090af06363cea6edc02706213766861973f21a510a623297670851375ea9192fe9b9f1b64bc34dcda2ce45ba0f3c1e70425372ea3a86d11b734d540c74c338b2e1c7a5e9d54d08ca21ca58ec6d90dba2f4a58ccb1918662c7258cc5c1163136deae785c10b8e2a9a5c9cf3922652df65c984d916f936b627184d7155932265708a9709b22aa2609c6d90bfd30461ec8a2e981f1ba49904b21850a2c6e2fd8a2085d30ba46098c3085d30ba460884df181d2c5e7d88fc90d4a3f522d7cb170b6a16bc2d48c88962f2c5c59085a316352c5e2d685a7162d36ae2ef85dd225536a601d8039006a38a26d2c231137e4c8c30d4d938dc60d426c8c57d0b2d363612480b89a2b14b4b9b4925924a34545254d8b9ea206747484be3810601fc2c34b6f97c608845b74d878bf611743184d79860e0eac7d24d778c6e1ad42c54d759fd6422c18d8f1690bf3cfca0a913887af0f5c2da817910bd35c617c839506e535be3688535082200426aecb57292e13dc6a7c07906d1353634a975e9a932b9457b84e315413516115824f0de134f627f8475082a4f04c128d3b10d6176c40c848c9a77105497d93c09a7348541154d358d16097c17083c1072e570c674944711125b324abc3c70dc60e6417e89572cba34ce45394b4934311d44d04d2f8dba0be4c3147df8746097c3ef4d2d81024e0a693c67929b2224a692d6770a6d348619a820c884b0cdca8d4407880e109268ec1c7275d346e045817e9a33095412982b29a2f0cf4184822a9a1f040cadd4d0d8cde215cb6688668f1f05743c74d0b81d6588a31dc63f0c765de2681c1090352060267fc5ed0da133f667785a726a12ea667785a7175133ee9ec931c99f300dc0af80ed0e9933de0b985312c4d33d606f970112d933ce1f181ce8e5b0f54a0246438dc633bc42885a70df613fc2c5863f0c861cb4c0588b899e3156c2e94cef917e33b62d3916f245e21f434c8b6899d3097c34582e12eda5a8a301c5e7063a0c54b5b8602898b119426297370ac51b061de86c099cf098c1cc868f05ba5b843f288af2f92335e35b985a8d830e6490940e5877a0e6407243d3a2da5862072c6c104c61be4336868f05ba1c3c45788a711661f0c42b886722ee1fd482882d12e66481cb7983d307f6039424b823d2df12f4605d80bd004e2f42666d01921b90a2601a803905c20a22663c25306d133161cc83c123d222e48b0874f0e1a1adc8b24cc1877a5b72601c035007611d4337933f18051ed6ae187b50515316e1e386c4891f00d401d84730cde13642474c0d8b8a04f490d8c0c982b46cc0994c0d8b8a4602601c4ff2df92e0638791c72fdd002e340826d07525b1c10596b88007) (ReplayFast.packedGroup 6 0x408e2308453224938d63bc877f24de1dacb0c84d91c69407e07380ef1c71385e07380ef01c2385a80cd03907de415a5bec88d16f9405e60987749d5706740d08eaaa0273d9c1f78f6a9dbf05940ac8edea01f41fc2ef9070a013013c079808496b322345ac490981c203bc752412b825624243bf47af83461eba70ac0e701c23852800cef907de3bf27eec8cb16b11abebee8fdd0ba91ab635786330d592cc617082dd16613ffe04593fe9fbb1a84c0893de8c2713e425784ab00d2184a758cf0f1c8a3ac47ee8f789f330b5c1fb90c69dbb3f240ca8f989cd70fe48564b7d9cd6067476e4b75a9322df45ba4ffb87f23de27fbc19d1e993fae6f2918b068539f60cb96189637011c73e428185022c6a588cb112c31102e9a38447081614ea4dbc049136d3f961708a209fbb02243eb4fd9834a06747cf4fd58be61934366965106813ece38194a2858f01341634fa588ba32a27c9c0f71d5d3e16036820e9efb26c43a186f50b0a252c38196169e7305bc0a84f318b5a168c56d4e83809200dc654874d0a261e142c3853f113d39ee44f940f0f01384e38187010e85313e19881fc989303ac3a6875d24de1da4b0c84d701590cce19986d0848b14cc0984239848a31241238239202d31261229009047a40fa122c23b049209148074c4586320c747f24c4182de051a609c2492e39303e0dd8562981b40f485486a521692de63708c0c941b13fc67e49b3942a29e415f8a62931b50745248397141d23367a5819d1d15232e0cc8197032a39ea446c197032a066c74141b3894606ca432ca01015e281a42cc9f103b22952411cc41188a313cb978c488faf480405547519c8a3ac485490a3213e1d4478747b582c237fa3abc329111906a67228eb11f6606a43fe475188a21b262518e128d8b44c4733848b222d184e20789e68c033ab424d906c8a73064c50d85391446284450987d7141917fe12082451fc513d622c801c84ff233413f89b287e7318416e8b78843f19bc131868f05ba387a105c0930416598c5398ae115ae2a7423a821f155a29043a08af70b4e1a643a8932d07e5110e35085cb30810fce10b822115961884577421f84160fcc0499663153a2b8456b8a731e3e087c3a08af6843f135c2d284751236247c36782f50dc63cc4677898d08861a5c41189a10d8a22ec926915b265a0384047817b0a061f4ca5e856d08aa059c2bb821f15950fce105966315c229cc3a08af70dc60fcc55684f515ad0fce78f80930416598c5708a730e822bdc79888bb10721b8c17a8a4104c61a64a2183f304422bbc9eb869f0c362b2c215856f09fa16b42a7421f885620f42b3880724de1d1409c84370fd6087c1aa420b95c217fc105813b01261bfc5398a25140e2b5c95087e523aa23049288af730222ab452084793062479457445ff812629cc51292a10fce214454e93b915ad14e64f69811142d082e0498f1f0e8229cc51285ff15ed04ee0498f1f0a72082c09d8a73144a17fe95091d511823cc209dc20b0a7207bc04987570f6a22ec41c87d3117a215c43a928f0a721a2c10586c90d9a1b3cafd832f03de024c78f830905ea1b8cbd788592356083c37a808300fe08d42b682bf1196288450f866b0bfe285caf3813b144517fe345849509be525c35582bd87ee0fe4846413b8c46184cbd894d10bfe180460995c909ce139435a82bd0b5a04ec2a848598f6a22f4105809310b2285450f84e31cda11d450e485983de0afa3dac20b0a7207bc049985d0eaf1a2c508825f072e1ed2105c5391e3e2164536820b117233b4535420b90b229cc78f853914da1b2436686cf2bf6082c36f86e114e229a49eb86f514ca15b42d884df1b99082e432820b10b229bc53985391e3e47ac45e88bf10ae1d4c3ab48599e3e07bc29c820b066621645708ae91e6222e46078a9c9e631b8cbaa8a40981f19d4905886527822af456b88932f3e2b2c35a97ad2a99216629c80930416617445e88bf251e215c3a9875715ba2a6433784e32e6628f2424c76d2bcd1d5e0f78539040e1a0c36486cd0d9e57ec184830b0eae23d454b88490c461bd454d856d2f362a3c4ea869f2f7a1872424c66b0bfe481c86a47578a721a2c78f95a10d921b3436795fb0b2e1d5c5688475265a2b142be86f48eaf138c37a856d0afa37342d685f98b4e2b0a29cc53914ee17e4353c7412cc517e629c8a7303de024c78f82f51422097c1cb972a8a731b2436686cf2bf607bc04985390bf21d0437845f995ee0afc5144539acc61d046a48aa115ee082c576866b0bce024c56d8475148a0d4637f82630d1e5a5cb9942bf84be0e5c95087570515024e18386a71516298478f86cf0d9a0bd43648a830a721d045468a890dc63e1445e88bb10ae1f4c04982bf0dea0d5cafd835123ca085c542866b0c462a1c30e869f145e60bc53d42bf860e3c7c5308f85117a215ca688a7881270c1c78f8a6115061a9c54585390e822a347c288b9241622ec3e98833117a1eec544868b0dc623a447682f50ada17e453e8a810b4e13fc0ec93c30b165d6c049864708fa1b6454291e5263e4eb40f7841114260a2c15f83f5020a0d44bf8821d145d17e629c830715061a9c5458741151a15f453f8a81060e3c7c5308f851172482c4498a788a730c1c5418a810a723df42d0885914f217e437992cd0ada3cc453f8a7b1126)) (q (ReplayFast.packedGroup 6 0x51d41c0977ca03f0a9c14a84090e821bb42b6901f1efa52248c48346a03f26c42c2870329465f8a763c12f2a36009c06b973a98cf5b6c22380310455313614b82a90ccd0d1e7f383471d8d30fe61f8c67187e1364626501d8c9a197c15c501582e646cca3781fca0270f7c0c45003812e04340c750019fce44ba7fec65127293fd632597709b0b270c6c24fed87be074a204d33b08113fa6381969c9fcf32246d684df151d3f7e4f789f5140a21bc4f9444d88d211327ecc29926f93f460b78fb29eeb05cc9844aff95fe3dd27e3c7310e065cec06b826f2061102638196db2ce2102430c4f8187f20fc484b4f61890a028407f95fc9e330fe41f7905a9b0b614401944e59da23ccc72d8fc31f2a023c3eb42e59b0a3da20fdcb3305ca1a9427281fa9de3160ca8e912304060824a3e960106213aee32897109c9f3c6486290d11f02433c75d8e4f08ae1b225bac2dd16e932a62918e2b084507ee0fd8ef119523d827e2c0331386103a7d5c2dd072a5b927cfc45d08ae4402770c15f1dc12ec65d8909707da4232770c1651dc13e26b8f86a51f113c3e0af81651e1d30b60068f0120ce30b47d542c184f20b043fe4bc997923e7c78c831b1fd93ea60b796129e6f42ac7fe831b1e6d3bde18d90a69ddf3bdc8004bc99f3e0c6418b8eee9787177c86d4bbb9e0240e418d8fde969319b43388b488d272eec5ea8bc90d262f0a616c04d0aeb057c2ba4c278dae616a60cca87184e30643498c2c9f4b304cb684f9f9fce3c3c18e908c9ed711a47504f5d853e0baa70ec037007600d470e4ee9ac6a51c47744f4788220044381829f04a24d2ca3e4e33a23611448864bb187de0fd485c4b1b809a2c6a004c009033206547b540099f4e067c7a340059eba3de4002800d001238cc81c4baf9762137c5d7412b9e02419c7ef812b20713e261f883f9213538ce7ae8f791f1238ca7cbc235046208e27bfc0f501a6036401580a11ecf112cc104f5d9ece3d72719d037003a38ca7b3c15902ca3d9c3528f7e9f133de400280089ef303b480f4e19806e00e401a8e189ea73d4c75a4d839b0644ba7bac3f905c23ac27b6c5df09ca3cec6548f9a9ea71a9474dce9b032a066c7cf4e9b9ea606847e84e93911a3e947498d9b8d4a3ad26c1c5df2279084e76f8f0704263a6c81d4d51899611a47ad4cd180220acc6688d831b362c846a84f65813a133a31ac4530c693ade74d8eb69ec7377c8404347868e425c7c4834b20390d1e7b18f79068e3d927b1c349069a40527afced1033a06947cb4f2d806e00ec7964f5d82b205947bc4f57823a2702715c5f12549377e783903b1bbe38aa749cfd91d253d36af287811e993ad67ab819503363e5a580d50d2a3a46ea57fc2dd1602136457f4b599d6a0fe45ac4e73834a39ca722ce45211a0fdc81c4f5b8d42133c265848108953d6607781df0f3a1e7c3ae84270c693d5e7e281a11e993b160248ec49e2f3a842658484921303b44844f139e8e066c7b94efb832a067c0d08fbe9df3404c1fc83f12d753bde1fc83f11e193bd677c83f51df53b7e0af8ede9d5f3abc75581a51ee53b8e208801105560ac414e86072bee199a72cc7031c4b0df43684e23adb64ba2466d63500620794750441d85c20b743fe4005801a01240028e231ede3dd420e8f6c801b3b8c81f400982ca26d4466803b00124ca43ce8769001a38940568e389c4b059400e8e2520be3962466ce3711fe3ea2109c4d51dc623346548e23195200747b641e783ce084c774c5f30da13b9e11a951f04713b8e22c846120c53b8677c86a51e2539161fa83f9209138ae352846104923b9c6548f569bbf03bc35284611ee209046548f0292f33de478790ab213e3f9c4bc8e448813102422347a982ca1ea20ffc16505d609dc0ff8f371f8e0a4481541ff848207fc7718ddf1e5a3bdc024845d284e593a3d4cf5d1dde38ac7fa8ffd0092040c073845d049237fa0ffc241063658f43bf87a903fe50842fd902482570c6c0954ec5809a012c7b14eb79fd2090c8584e9b848209248014e5982ca03bc0ef83ef0bbe39643998e629d2f118405c4e3580a609340424e2d9c6a3a5c716831707de3c5a71acedf01de38d474bcf0b07da3c32724c0ef19523dec18d83ef1eb538d67168e3507ea3b8271ad47f0fb640a41fa8ef49c5b0fd477444dd9c6a139423084dd1c5a0c6c7248f7f1d2e3ada716ce2d1d363d8474bc19d10ed38d67af80591d8a38d47bf82431eb138d63c0877f1c6a3adc1908e969c6b067471a8e469d8b0904124835b1ec23b1474d4f5f99523d7c18d8f7a9ebf32a47af4e799cf23ad282fc1951c454156756819d1eed3e3e0ca8f769d8b06743f647af8f5e3abe73a8eab033e1ccc7514dab8e8613bc3508eaf00f611ac2e8822b2bd252c2607c5df0bc241ea4d5c9ab1d8a06747c74b939b562e4a400cc0f0acd18b60b6987f02a110762459625003a1da4316880108393f5e121823d1fad064604e81bd03213f76b0c819307c13e967ee873316b13c1e780907520be40e47d28f6e991b013c6464eff81ba385c02780849c373ec471f894f20c923367808f071c363be44668efea07f41d422e905e9f4b09247d248cd82ca092422e801c9197232c46681a3033e39ca692c34d0fd9009629d8d25004a0212816d6e90e8540a61a58362a047408c89a84572239) (q (ReplayFast.packedGroup 6 0xa5c75d82bda962608214bc04f1362087c35085130e060ab414c8fd9204a573424195f70a76270c10083b31dce52dc16e8004843f4eb4a8e83b30a463962101d6710142007410986ed0b0a26c4350873f1f661d042c187030996134c8e195cb0ca23aec0349025040657dc29d89c304020ecca5b8b590037282450289f11406188c00d420393624eb4a8e82031b0a0ecc187947c842716144d886a10e7e3ecc3a086ed0b061c0ca7c83b3275a0a5c109821f009e56d414f9821053b27a41a0429788ca26b497488490681087e35087030426013c06780852b96081c75d98208427134c0e68651204906d616282c282332bfc109406193ee27bc4ff8a01043e27d200ec01d02321d042c286ed0b06028439986a10e0654bcab9961100c2049c3d4930903fa27a46268de4824f554c09340618ba21ccc350870300c206d41508296836b1c0c35087330ba201847be96112a5e0a74a4184cd08ca06d214ed6110e661a8438185d100c23df4a9786c92bee06d629d82bd11962bfc5d840619dc60aac14e89ad0a760d0415e8b4a803b2d8c05085d10a3e5a3429881b502321d042c286ed0b061ccc28987032b6a2eec15d930903fa0c1c68b818b2bce2ec457f88cb0986323431a823501de170c0ea81d9003a36c40304bbba02a0944aa98c8d024d2d8e05085d10a3e14c40da81190b0a144c381829f0f522d8c2f7801100264a6cada959b1bea2bfc0ea81d9003a36c46724aff93ee138c500451f81421c0c35087330ba2160c3768741023206d457f8f7d0b0a144cada851f068a2eec07a84c3191a38d411a93a119522ec442c86351c9238b25ddc3451dbe385c91f8bb110b213741d08f1a8a3f1c0c35085d115fe26c41288293191a120c25d95f72ce226b429d923f23160cfc28f885911960e846668a0495ff26c414f82a7052a199c24195f7135a14ec1a0851f179106d608c87410dda02842e887330b421c0c0da812b056640747be8de5096e13542b695cb042601ec46594752be2062ca2e91b104211b263508703099a11943b689ad2bce4ba20dac7410b0a1ccc38181b508471ea432686cd0cbe1b2462741b58e821bb405085d10e6616842b68f7d036a135425b82131196062ca5b82dd0f5d084e4ff8a0113ee5f4450441b58dda1d0439980a10ba23df44d881190b06144c7bc81b5135a14ec285842306820ecc1b58c270425108e1c985d10d421c0c1568299127a199c24184bb031259c446583911fbe0b744f741b59ef226c42e886a10a2609dc381846528fa57dc21184cd174224f470c8eef1f123d343bf876b15fe216474e8e5720ae06d47de4aff9dbe2eec79b82e315fd046634086070412080c2f687032a3a51f42c280a10ba2585c9d687410dda160c39985a10d42323c64682931aa6271408c923f10b2232c36b89ff13fa4bcc4fb4c8f8d02181c1048203275a17b42e886a10e06323c00b84ab1c521f8414c8fe9119627bc4f88fab13e9323e6478de59f122ec2647c5d10d421c0c14c83b3127a199c1c2830f119623244e24c19932e30641d08a488143323c050951d268e59c429193ad0d0213bc376848509de17b43a085850dda15b41d98fb31cb248441a34c8f814213bca8e93ad22461bb47a38fe7191e1ccc5d84c8f81424eb4a8e853122460a847a38fe709de08242c185851dfe32349a385ed0dda144c13b8fb31d620fd472740a189de02820ffcfe717610286050873303fe1bb41414c2785ba28ba57fc3f1058e43924bcc3411791028627780a08d930cec15b40a183fe028437684859fce3912095c2b3203a4052050c585014207fc37687032a6e1ea2050c4ef0dda07fc2c1840b2ce2028409543eb8e060f7c65442bd812e147a095cfe7225e36c415e900e814316144d883eb1f661cc42c181ff0e821bb4289870301420aacaab8ee32a5e26b41a083b3296e242416e8f6281430fac39889b103fe1d042c286ed0b061c0c0958299055a199c0509769040e14242778f60814326c47d983930e62102c28983b31cb24884afb85090142135442c923f0cda309c45794b710ae5cca050cf79090a3f9c0508f5f15fe0032095c58513620fac7d987310b06102c0ff86ed0a263aeca5896711fce3de476f894520020b74095400d801a41cc7808ea51c72419c3648f6e87d707fc37684ef05073e2480c83f121d907fe376870303fe1ccc1418979191e0fac80a4c8f83fe0a0c4bc85851bca03e41548d532aae1cbc39986ed0baa323c3669527067a3b1a647c703261246cc04c8fb326d2323a6f2c28312f20aec0ff86ed050625e42c18ecf0b0a1c0c98481fd1f66345cb6d8de49a2f093468b4de58e6615b41a3824d1bc925e629885850e060a7c4bc4c4fa3462f22141c1ff0e5e1ccc2c187410dda1c0c2b689b1189e0a0c12882932bee26b429d833f0a12121401482108507102cb388ecf05050a5e4d88297055202646b44c4f9362160c14f82a7052a199cafb89ad0a760d04284962f17935ca41d941ff8b0607fc3768bc88577193432f82ba97933f9c7678693a19a0fd48534283868a3f9c5e486931496295c5298a4d050629420ffc5850e060a7c0ff853112f31ea42778e091bea625c61f47a9989e4c220ffc9b1203e1cc4153829f0e060a543338409054a40942c289b11f661bb42c194891c32144cafb91891fce25e40ff87a8a04b) (ReplayFast.packedGroup 6 0x47642424293839a3f448ec95a4845b2f8c095d1d90841026600e91792b961d04376805d001a1ccc397917928be45e4381812b0b2a0a0c1549611016e049c04c412ba8261c0c095951d0b2a0a0c5d882a1068a30fc1748baf072a430486e85fb1fdd04aeb9b863528a50476037806b0b0d017600e917917c60bc4006805d0e0604aa02ec01d22f2572c00e91790b8600345f187410dda01747e88c410f4101768bc859f17c60474116869300ba11a414995e705e20acc466820104550a4e02e84692a3a607417882b3119a4e047f5851904720ac429182931b620fdc807405d80ba6082349c59f1fce1a4a116c59f0ada11b4b9b96290eb618d49d687e12ce23f9c60c90cc823b0bc47fa405d85e23ff2006c01d045a45e443c800d074e1954424873f0dda00742f7822d055617c4c0e865d0d961b341a0892508de529c2c384d302de01741c4811c924b0a941d385991b2d212600e800d045a1ccc8bc86ed109221e60b995f50261212615583a70d9a517c4bc422d801a0e9c116801d22f217bc40fc5f1303a1e8632e95cb0b3e6084211cfe71be908b6006801d0e6645e45f1822d02e60e9c38182f1084508b600e8733001a0e9c11695e30f4108b600685ef0be26074aaf801d17c61bb411691790e6616841d398a50cbe1b34326856d2b96167cacd87a1103e0a7c6a983412dc624945838119033e34da40fcedf0026004401d8277139655fc18992371dde37e43bf812319911e8637686cd12f2626c8bc86ed2b9610823a8c17328cd1b260248b1a8ccb3d647cf84188c6b11b45af462babe2062c1d482108a771cc43508bcc8a473994897913d222a1e8479e44059bc63d3a158ce9b1b360a62006c01d22f20034a2f801d17c645e417885c30e060034a3a95cb0a461a84ae384052baa547415884ce8a4700748bc95cb0b861c0c006899d0e821bb4291873107023f441f08703080a45e45f182f103261034118844d1d8a08e470e8edf0b3e3f9c15690708a4700748bc95cb17c61bb43a0859f0a75103699d8c672ce10ac675d840d0a45003600682b10e621a84397955703a24e3caab801d03a2232c3a08408855b0fe460682ad214d0ac600687030562026400e9179016d0a467818fe11f5a40ec148900c88431654141400d8e0600340b794a2801b0034398801d22f21a843978741039e0364465840993f227ec4fe8a0110f22822006c01d22f2572c00642ad8bbe3d6214ccf13034206547d7400d803a170c39f8fd1084254745f187410dda45e4381899d001a0a64178859f0c6a0ee41c994f907660d0404982f5055a098c5188a39146e28ec6938a42855b57bc1b987e523aa22cc3878ad9153e2bac4ad8abe85330a641538fc7247e10247f38eb48533167c104cfe7214e0fe4838400d803a1c0c4ce87410b3e170c39f8fd1084254745f186ed055a0a6414f8fd9001a18ac1898201041218d691f84091ea65b02204c9fb140227dc50189a713fd082614f8f791dbe387413b8703032608ac0e696db047224dc76282091f2a3ccc853881f204d08267ac8d8309c60822006c01d22f21c0c4ce87410b3e3f443768fc708123f9c96d844d1f2a00341fc87508c57148cb1a802d0819170e00e87410b3e170a313c2a7255d170e00e86ed0e6645e4ae58be30a770bc41414523aed23ba2210c01d0e061012104c20923e2391c1fc8e3c880b11b4b9b8421224610147ec451f8e0651d226ec66d07322e02225c01b13dd00763a0859b00390bbeb99870f14850a7614e81fc857b17c432e8f66853b0cc47ba424d9dea0fe41fb8f0a84070a741d940a1af4a02da00ec203003a02842c18585049a1a84381952f2c220a5c26787a9202a194433284831ad1093600e80a10d42160c101952f2c22133c7ad86510cca120caf380b700f609346b481e583ca08aa126c2030142160ca9786a1003a58442678483016e03e4328873f13623f441dc87410dda1c0c1558ee3204a26b40e6834107660dac5178e930589080e05082030a62547400e85830dda05cc381824d052e40547ba87a91a2e0aca14bc5f10bde19742258212849b1a843a086ed02e61c0cb6d824d03fa40547ba87a91b520accb6a95b5099e3dfc0c98093052e0af41fa8399214e138c54f42bd9786433214bcadd15c60bbc51d4293a19a39447dc8e971f0509362f8865d1d42084a10fca3109c628ea104c62b0c4e2b9a101c5850dda160c4d8801d01421a8438182030412087cada829308ca26b419f92e92bce09348dd8c8d2dad0a4ec1084cb2daa0944646421f8e060acc7fe821308ca26b419f92e92376579a109c6a10579082635085850b061c0c340951d22464f3c104841f042656d41498c8d090634e478b42138d021a8439f8ffd05721f841f0826f0d421f8489182092a3a4eb43a085850e0608ac6d58ef11c225a3a101c6ed014216144d8801d0d421cfc7d98edf07721d042c185130e06084c10f82032b6a0a7c1538295233640943338e172bee26b41a083b3296e21641628eb509ba2df2101c01d0b0626c43a080a10d421cfc10f82130b0a3ecc1dc86ed0a261c0c101805508ca26b429d92e90a12142caf3829706820ecc1c4851f1b023de4a5b82c51d6a3a6c3528dde8a3f52dc5ac82c5941227c4c0289f2852f0ab414c81e513a9080e00e858313621d0405086a10e7e16147d986ed0406)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x342b6812b076a092a1bdd23f1cf2108c4fa424b9cf228044ff89fd0b460462095c1ff0032160c3768005001a04aa0fdc3b706fa148a095c6a10e7e0dac7be83b902564e045178e79058904ae350873f06d63df41dc83b708120df430e8523042611c45ac811da47e1be45a489ed145e281444089f2803307fc00c800d22f22f8c17980050e82047409586a10e061664ae595f11742365ca3a9409138a13341158f6a80331d04002812b2ba207fc00c84b70e661684006856d05d6062c1b58119184e1eba00cc7410256003438181fb05d600620fdd40928ea166c4d8401983fe16142c1812b000a062cae886ed257a57c45d085130e661a840068703024e51d40c489c5012e133407f81471d4208d4125893522e22ec400c885903f61eba095c73303fe0014006812b0e8245e42cc8be30dda0bcc1bd84b72bc2232c4f682e12e3d0dee09582e5801a45e45f182f30e821bb42cc8733050509d646580188257001400687410b361c0c39986ed0e8204ac7be827505270bac00481d9166509d6175801993da27cc50483a305c20b92002c27502e60064a33800484eb00643a085990032147c006837b03fe0a4c002874107be06f42e884cb00aa09d21bdd6e903fd0066002817703fe1744350800d0e06121426a846f003205cc292810d2346604c39f9221077206f40c78029003e470c05189d52cea19a417a8093299a0dec3f291d510ae22ccb9990d529c2290a00cc7410b361d040ff89b1090a11bc35085d1000a0034381902d0dda0a840de83df28ea0bac0c791c32db61db41a28018890b07fc00287410ba212142c18296890b17443508703205a06f41ef9475099e1944bbe4005800a07fc00682938ba2501c14980fb09090a4ea0386a1099e120c05d4005800a1d0414981730b2a170c342c46f0b0d170e1498005001a1c0c175853b9b2e2672291c70306825f6c9744293800a1d042cc80050e820a4c28fc46f088345e427c429383fe1744002829302de0544381811722f220bc3d0429383fe17440e783df039a013c13ac00d076a0bac0ff85d103261a843768019067e0d144f481ef0eda13244d995e9136a148c114c6a5135900661da898d211e0fe4826400583fe1744c09859b000a16142c181ff0ba21a841149607003108a600281ff0ba21a842c2858313623ecc00cc1cd096612b4a58400583fe1744c09859b03fe1a842e89221302616142c1800d0e060014b0387e1039a0a5c342804f01a207f498489e9061209d2002c00d03fe17441758f7930261a8491083b50dda16142c1851313623ecc0e6804f019e03440428235000a59c4b6d8441049608a41a289eb131a00645998f6d1c8900162c181ff0ba21a842c289b11f66073402780cf010a08d4006981324420ed41758f790dda144c381851f052600147b68b328a3f0ed4175925528fa13244f4898d1c8a2f0c2e1448590aa4634013887888130edc1da83070eda0d02156c2ad201d07fe0ff8be322f210240b986ed2fbe003417987410e0650f47f38599135a363a204c00d03fe45e45f182f32fbe1bb43a084090a3e0a84242451f801a07fc5f187410dda1c0c28f816f0b0e11b449b89788a3f07fc8bc840911d61cfc00686ed0e8214ec32a851f22f22f8c17997df12f212141da93f326e124967f3892483530b747fd82e107f206a24d6c3f9214d035e06b81cc881326b400681ff22f22f8c17987410dda5f7c4758485076a0f7c06c938f1d2610224d6c00d03fe1d0437688eb0e7e196c8bc8be305e65f7cb9183b5090925e68bc8be305e65f7c1db8484926f05bc3768fd5294524967c0901891d707fc3a086ed0e6600342cc917917c60bccbef8282919b0c1cbf948799e720732424d0a707de43b23f0c5310bda4054304472f80923e42349d04f03423da231ac75f2c55170e599904c884727b45018b5b13e510864758a27073e29721a3c5211b9508be3668b2483ff1bb4006870309de07fcb57822f1fce39146c4829c845f00340ff80bb00565854b388027005202f406e807b2d5e501cb4d84ef0e82161437685130e060d1c2108151039a3a4c7f38e45076a0edc1be822f068208e410785ed13da51f41708c2c884300340ff96af2d3613bc3a086ed0e0604ac2424347801a07fc05d8027280e5a6c39985851d3e4cc2150c381076907fe27786ed001a0a840ff852f09de1c0c211829c85530b3480641ff83fe13bc376800d05433f9c149c2eb1c8907fe3a086ed001a1c0c1da83b7060e0bac0ff83df271e166c2778f790a2626c47f3947d1e0e08b616e94b683ff1bb43a0800d076e0ed40ff82eb09de1cfc32a93710a420a0a0ffc4ef0e821bb40068733045a166c0ff89352bc613bc2c1856d081659c48c58346845b1d042cd822c82570ed4095865f2e4508b6381800d0dda1d0439989b1025613bc0ff412b876a0edc18398552e464dc4a3e89790ca6276c3028f8481431c0ca3a90132d39026e36686cb1ead0266688885880bb279c19f401d8c6a38a2006c05d001a007438186ed22f22f8cae5811d0132170c0508731054205cc0a384c90ca2197404d848105e230548d99363006502863a0812a813300748bc805d28be007402e86ed0e8245e4ae58099045a0aa414991790e6252840504293803a003402e86ed01322f8cb08829285530074006805d0dda45e4ae58be30543) (ReplayFast.packedGroup 6 0x12120f3c019080902ee7cc90c707ea410200cc585000a1c0c37880bb2db6093c00c85212cea526c6a24019803202ecb6d80050de2093cb2c87030b0a17bc291967124a6160c205981107c102ee0028019017614e40f3432b865633fa29cc59b03ff4f6c17541e78176001437881ff29de079a291d309065a07f20f3c5850b061bc412a8c8d2952079c242c9f7137628020ffc0050b0602eca549811014102ee00286f10b06006438181ff0a5e14842968485017654bcb0695cb09de01ec03484ab0b361c74a7786531392029c30992c48177001400c81ff0a42121429686f10e0630149c786d106564f542cd871d0baa1a0c29184e52c2202ec4a4802b3039148e58b81951dba0a5c3528fa289cb09fc4f6432baa3a18241958253269512163788703302213bc2cd8c0523061c74368864b0d064f5439c83df090a02ec6ed853901260e5ca6f448584fe14e20ffc0050de2160c00c85a10ada1c7c24294ef081258340ff4485b02213bc20442c5858a3f040cf8f54858b066499b40198032001416280f10de10b1600c80050e060b12204d13121061a948a042c582e6382c3d4421384263a540ce8f5484eb4e3c13a40198032165c00c840922f2572c16244238da21bc419492c4881b0b7482844098032101600298110b2e0fae27780a086f73fe477b8f328427065c0ca8e848033160c0028213009e00640dac0f500e5006610981b5096e001460281b5042612dc00c80052eea1c0c16285210da20df41f042c5a71e0014898827515fd084e10982eb00321c0c0028583036a0b1436686cb024e13e4a9780690de253bc4e442c580320014bba8703058a148436882e586fa1aba162c00500324e3c10982c505c2420a162c1e713d90b0e7359076857b0fe478a42979f1e3ec213ac8a31f9d084e00c938f000a006408e821327da0f82109c019023a1cd42d0856d042604742cd89b104ea0f840028297296d0aa64da8a96852f166cc424275854e466a109c59b03ff079c08c41fb95fe079e2028de3128506d600c85d4823b0014bba40cda53a477a04cc5751e11006600c80990199043e0da82c305524162066c005302213bc2c285830e061bc44df96db019a0f7c17583b1180a0ca4368852103cd033600298110b0a160c37889bf2db6113405e84ef0a261ce4bc9864b0cb6021403982351ef2043c38d852d0239026600c800500f601a404c81c9038a033404d86f10e72192c38181fb076a0ec43ab871a83f71ce432d972328064b1204cc07b00320014c0884ef0e061bc404c83df2bf20bac20681e70a42301436841e785d613bc7f3853905c241c2087d7230769006600298110b060064027955703921ce4325865b021e2784378410f800a604439c865b0c96555c2c2807b01ea0adc8c886f080330064087412b87f24042087c0050de260442c28583137e5b6c22684ef0a261c0c04c83df10f6448c087823506ca09541d983eb074e1a0c38d85210da2376c05b8e17023b3f9c4a282dd1859043e27792c52cc602ce2cd80a19fce44c204cc5850e061ce40e586552945006600286f101ba01a403d8277302213bc28987030032071cafc92c5081a4e34b3181ed0b3626c436889c301663f9c27240198de21c0c39c81cb0caa045c316400d9f9606547cd4005803205cc002868503fe00343508005003205cc3818131005e04440879199303a132432e899c801b0b94002c005003205cc2978525014211bc376800d2346062c9b894a92a6d00363818019014205cc3f087410dda11bc0ff80050a4a5a340068099023a5a3438184f9052e03dc984941706f504762378703052e0a7204cc7410dda1ccc25b82eb0e06149404c83b504e9028600c80a103fe14940b980050d4204348d1818b257a57c45d08189060e271404e9199303a1332050c01903fe028400285250d421c0c2c1873f03f60a5c7ba830707c1028600682eb001a1c0c00c852f0e661d042928099076a1bb46f24099ae46197c9b88f748033028423784410e8200140958521023a00640ff86a1001a1bb439f82a103161c0c1c393810da233fc0f380988257001408e818b014211bc002811d2ba200640ff86a1001a04ac3a091790b0e1bb48a2873f07720e0498d9381296e0b1416e8eae82571d0400281ff13621a8400c80a108de0474ae8800d0e061bb439f947507720e041c382eb03124e04a3e809d23865b6ca5b876d058a18247578b3316623f942d49112814304ac8bc81ff000a006408e86a10e7e1a8498d84cf0ca2197424180a08257001408e801903fe1d042cd812a83f71c0c3689199057904ae3508703136251d4af892bd031227147b2411d823a147c002938f023a1d042ca8019023a1d04006917917c60bcc002812b056225341da96fb13d904ae00c81ff0d4204743a0873f17c61bb4006812b2ce24cecb6d81fb2cb104ae0ff91790e82001440f812a823b1d0408e412b8d421c0c6a891dd01a619440159873303a084a08ec00d05d6166c0ff8019000a0474095424b83b236c2095c6a107c21cfa08ec00d02561bb40028f7d03fe006408e80f70966034cb3880290466092ca5b82dd0531092ea5b89ed13e6281411082e12019047600c81ff0d421cfc00686ed000a3df42c194b7077204749c082b1058904761b583b90d4210240fd861d09920ac4238811c82571bb40028f7d0032)) (q (ReplayFast.packedGroup 6 0xa440d481cd115215640a587410e02271c33186d083530a4438080a30c32173c2e6855d1fce13bc0d48d8f235e198e1be83e28523028c30c81930e861c0c2e7973b0e62488445485590abe052c1d983b52ce2271c13b91972ed2475c3fe82908c33072c2ae81d08c1326cc89f451f9e86198c85b44a79c7a3dc478184a71d5114667338f3f1db2129c7ce40a381465d42253c3d3113d0dd682e8f7706924102177c1b90543129c304905c845303dcbef40a3814615fc11482a081ff1c041d680fe854306f4141422981ee13e20c7c4cb03224a9a051c0a30afa1d42051c57d139626d470981c10146132c2ab81910da251e40e084cb088a155c21f818e8323197432a84ce831f384c0e084cb08560ee4b6c818f0e824c7c44e8d830452403a0c7c1c10e860e2415086a11b2e5da475d84ce8147272c7098381014651e404b969b0a3e03fe0c8818e814716042bf89b51396384c0dc8edf07020704484819301fe14647f396d91e5a028c2878557031e1b24afe82350cca360c7998f9f1d063e52051c3810a3206e40e097030ad6021422483810bde51d40c780a30da20bd428c962f1fce0ee40bb8393164a5da4049825706ea18643f291d50cd21c5442b88b305dd272e4da92871396173426549e18da23c7c59249cb936a24924e1c705277926ee03d84f8936b26d423781932a5e1ff61fc87fd1c8d0e163828384936b13bcb8f81b907021734237853f09f2125407d907f1c7a3dc47548f031fba45b46f44385870a2c1c36849b3936626d455885a7154d26d62d285b115b526ce5728aa90b7a2b424b5cf7b1d663c4485890a5135242ba24dcea920e241ac24d896a9363023c68149a988ae06ca4bcc165201e41cc842890b1f4925ae81d8ea91e0641c48408047285a00dc80b47fd85c20b741fc87fd1d65198e18d90068bfb03ac2fe464f86760a749b8864f0cc662b24a6d3252e6d25267708f0e928b2b745418db114aa28ec335944092873c6481e83f1213124fe6fb8d990d4a383a49bcddd14a924d68f591f3199d207e40f8fc291d7433c1fa90a8915301440e688c88bf31c041d3829c8b7316e45728f31159d16e62dc8f310bf1228e7828f410d4a3cd243dc16502b23dea1a2c34502760cfa43cc76d04660c2419e431180d2572c1ee41ebabfe0c440f582b4903f3eb43528fcc8d8b2a1c4d28a848d03117422b8f2a8b8752e4355400d801a066c0d08f4e8a4703dc98d40b3816606540cd8fa0836b013c0da451f876a0ecc1558340803b0074a8e451181d203ac83b44f391520eca1a3c0d711910cae27f858c842b19b43378a9e800b00142cb821485cb03b470a42c388ea00fa06bceab2d863dca059cf5503423f4a052d29d284500661be83b2800b0064002873724b2192c052871d09de02ca052c019000a029439b86550e0649641f5852105861b42052c019000a035c17287370caa1c0ca3a873b014a1484368838726150b9606b8019000a1cec1ef87370caa1c0c1a380a481af001400c87370caa192c38182150a421b4406b859b0e3a0b0e19486f081af035c3818019000a1cdc32a82150a421b44325873b0b360b9438e40d78032001439d83df0e061cdc32a82150a421b446ed858529464964325859b0e3a073406b95f901ea13bc7f382c2842b006400280a5a4b20faa00cc019014a04340b98703042a025c09795252d36148c80a84f3031d0856052801902e6519c2888583014a14942988019289a05cc00287030de2468419582150a3e0cb42918def2cea4ba42e194a90d8a32e46be8c528b87207c668451f814a542400c421586720852288c0a50032001438186f123421444ac382ba8a23346429281730da20cb41b441199eee067c82e40a5814a11bca9780a50232147a08ed05d1eee40446928f088233001408c8019014a144408e85c30de23594ae5807b0d02062a40fccb91fc91a0637885850e060e1c8c995f1041e33fc2909885296d047608e85118a22029208cc0050de2029408c824b81fa2dea08cc00500320294288977502324dfc80e4119800a006405286f10a225dd438194750b860acc9ed8d190496148439a8019000a1c0c2b685d5095e59c408c424b8de257ec96241198b4225ac08c8681049645023abd4970845170e0528019000a14449bf97748a23174427744cdad0614420c3c097070a061a0c8c3a728e902960c880a522f22f8c40f87350eae006400285d50b86165438e86f10ca205d40a3931b099920be7f38dfc814b00148e2881f0eae00642ea882f0a4202940938d091809029638194750da20e1c052482f8baa1cd438189b128ea062caf8840912d650241c391b91c4625220c8c81f0eae4dfc00c40a58e6a17540c880a5161a1334718981c903f1d5c08e47e18dae26a23d7c07b06d11e862c381750de11d5e002801903821ce4325875717c645e417885970e36184a3abc019000a070439c86550c961c0c3ab85210da21bc42cd871d070a0ca45924757800a174405046659eb210643328e328d5f5b2450983a3151518b650489ff13f624fc4fc440b88164222309c599081118261f790408b870bc420445759f32420a29cc6cd0d96272213dc27b1b4d102e808861120d904ae11d812a880b10140cb8ff6880b3a340ca8e7e84eb426c85e83191e4d079e1ac9668803300642cb80050032079c8bc95cb04ea) (q (ReplayFast.packedGroup 6 0x574941407188de01c2116c0e711fd08262d489dc83f71b5c192418f81ce21da0c3c3c31101044638289e4821f31ac26c8c50819f44fc7e781b121f9028e4ff8a0b0b4e280200ed7630346067c73a401b83420694740401980361bb400c801d0afa184a00cc57f2a5e006c3768e0b00361bb400c95af09dd006600d86ed0afa006419b8e0d1829006600d86ed1c1a033c00c858100361bb42bf8111021e399c79f9083228244fc073815f048e3e7405181a11d0612cc22b91208223006c3768019019e0e7425b80a39f3a4d0c05140cf80361bb400c85d90c11007600d86ed0812006c376871b0ca2192c6f087010afe13e403d84230aaa155ca58401b803a382c00d801d1c1a0a7200ec57d00360074709853a803b13bc2be80190afe006c2c0952f09f201a407b93d7003a1d0c381853f0ea21254ad1943d1a6e352c6bf8d00803b1d44380899d0e82271c085827b0621006eba8801d0036006470980cf012e55cca3c95f11b2e273c36840cf8036384c0888019003a033c3a18209030e1b3ca50818e830f58846cb8e590d42528417283b2819f044400e801b030e155c11687410036044406741878222007400d81870abe07ec116d611099507ee0c387410032006c08881fb127e36dc06241fb9c26043a0c3c01900361d042be81110562033cbce831082235d442aa8019003a006c709811103f6365c0c341fb8e86172ca24857d0651061e3689475030d04463a0801b1c2615f42ae801d003217649eb811128f2528409391ae82231684b0881fb2c221d04202829a803b0074ba8409b9386062a00ec01b0afa15fc00c8e1302224f5c116801d0e86365cb1085cb0d420e0472c809b0eb63e5c2ab8e1d1ef20034156401d845a15f408893d70036384c00c87410622007404d82b107020a0a04dc5810abe0aa4bfe401d803215f4116874102224f5c00d831107ba1c5400e8e130aaa157414983811386026c0624293865e0a4c1bf837d127633fca9e953a865f27241be88ca85cb132c0c784cf00aa27a2154c65d0caa132200ec01b1c2616042be801902224f5c11683ad075209b43a18d972c42172c3508381003a112cbfe800c845b044400d82e50e86172c6cb8743003214fc1d9818b06260aa40068aff04590c4650589ff1402169c14d42e580321d0400d83e705050a6e4fb8a0b13f627fc502868b0dbe4822088c2090037006cba840a789e6062c05389e681370f34c47401b8afe54bc2be857f0032006c04d81110bda1b34c52834109f201ec3158fd48223026c00d80190536026c00c89b928ea006c3a182a90622062c0c49371070202742ab82e502210c46b01818a85370eac0c5409b8afe026c36386cd0d9613e4277806901ee0dec2ae89c88137006400d84d50afe14fc27c84ef01ee125404d87430552172c00687fd094d026e00c856d0e020eac3a083110536026c8d742a98e06043a14dc29b16b20aa2188c701021f1604bfe409b9d3a0f94465809a803715fc00d84f909de01ec07b801903160e049eb8231021d04464ac896a821f043ca5b401b847e00642c0857d0afe0c443a183b7076609b427c84ef01ee499435093d70b960074a5b811100350ca62d0855d0e66232c3164311846e1d0438a8019047e13542c0831109de0cbc194837b8cba19541bd8538865f13bc11f85a10aaa157425584b5139214e4333838300c20f9c465432985360aa4bfe88ca855327fc5008a0b0b4e250a14dc5810ada0ee4088809b93fe280450585a701350446bfe8b58813728046e68a0a8033026c00c83370afa551a00cc09b0032044411bc0f72b95006600c809b02231bb4204401988de54bc00c40a39cce420c20e8ed88033026c3768019014601440dc8559070a43f47068e0b13c1028e0c9853f09de125428c40198dda18640518e0d1c1604440e697fb06520062088c6ed0b9a15543ab40a38dda11bc3808de109f213bcafc85cd2ff6073204dd751014608dc2be85810136568c098802702221d0c38185cf2e7614ec14d856a8137026cb0882a9065e028c0c98233039a24242af881f1292126c5ba89ac86f7157c269432f846e173c3a142378afa026c051832f06f608dcad180f303990dee3a0809b2c220aa4051832f032608cc4848662865f026c19785f917a10cbe2ae855b0552026c05181931dbe5844484881f09360fe485886a5214d0aa604d829188de54ba11bc173282a0ebc11b409b8afa026c19782a91b2e0a42156c2ad009a1cba156c87b055a1992197c701055214ec04d42a98136028cae584ef00d203dc2e681cd0216157c4e3829d0cae1984269429182e6505409881110c9d095e2e78736813715f404d42338b9a132c2af81cc8137026cba8420786f608b20d4c1571d05033e4d9912d20fe1a9489e409b8522028c04d81cf0292052c2ac81a9009e081c06880cf205a4f5c4e087010e2a1b442bf91d7010a095c19795ff0706573414142078452249204dc2910352013c0c9853f0386026c3a18731244215fc2c083b3076a0c4c15480cf27ae0214103834104ae0c2411942a984523f9c116cf3319b23e5204dc1a903860a44051866901a21d04027809b0e2a1c042bf86c907c60df4368822d26c2403c15446c9ab9a0dfc1f14669832608a47bc87410cc726cc4518c0d006e0fe44bc4291835217340e48229050506a605181930c32) (ReplayFast.packedGroup 6 0x22b4453840f161216d456b4613803217060ec8b2a8b6b0bf491886d509fe5c4cb9793a716264f5c594451b8afa006455e806100320e4c2b692c10c2656bc37693d70b6a170436a93cb115e22b445387c310ea20cc8bb85f909fe146c28b811f08220a4c30b8627173660cc5b4462787264ac45394617ac420ee435085cf13362f945438b71274e1a54373822105ea4eac30b919706822d1c215850f040232622e0d2c1186e2e7c6508c0b197613fc17e92b110de1f8c59b93a7275a1b6465b45b5a58216d436a93cb115a229c8bb85c109fe189c3158b6117362da417c93a68c5757149588ba68c4f2f949cb8a868c270e4c57a93cb114e48c48bb85f90c135cbc55645f998562e3c9588bf88b8330ac5e395c5171d16f6ae287e92e5d16d661b8b9f17b2302c65d8359121d155e1c993ca8a731c3c6bb870c8a331b8c62d41d383a60e040e64077a69a0f042d38ced286222e42c5874f00ed133e1de97c889030d940424161a41a1c3445392312296451a030c57d003201843a181610756120457b416180322b8403087430e2e1bb400c8485014e1c0456b820b0b4e46bc83f83f9215d018624280610afa00640b083ab09032af4570831195ae296c1c48a7282c300640b0966315c20a8e544820787822b5c5128a7319da458c950416180322b84053c57d00322af400c8a8907822b5c52d864314e5018600c80612aaa2b82030c393003215f4242806118fe31e463a8bef23a660fa030c01915c20e4c00c857d090a029c2cc80612f861204b01913e814f029c1888abc814f16640b080730b9a029c63c913e814f173436a913f014e0f041518206890b006457b42d587820b548b18cec840f081c5fc4061a796229c918914b00c2173424284c797f248745c744858b4e08cc1f8908680c31214030983f17f1121636a84ff12aa5cbc3718bea890332fc6578c7f19422f646058389878e190a188c31115ae13fc1c4841d2ef60f04119441d9862103e0ec8b0a871332c40ec8b2c86234f745954207840e08cc4ab8bfc8467169c18842079862029c188407380e6320462f8c79183e31d423c934d2862162a039c233071201cc10183c109fe081c60b438984661b541c48c2b18ca01849e586970c8222d21c4c20307120c4461842338466328a202c3c107962dc21c4c4ff040608cc1888c6928624ab2188d175047f22e46764233840613fc6398207a9fa4f2a101c2030b4e16f463442039962169463940619946018464b40a79862029c61c4161997e31fc61b8ca12f8613fca18858b0c8e18fc8e88c0a814f169c615407398560f445fc40618b62319200cc061003201cc03085ed003215f429c80110822626c65a859f1c1237d46709897013f122c54c4073874e0baa030c57d013e01ccc11809f003201cc38080a70aaa15742e691af01364cd42d0870105d60a9c1d6891d11960182053c01900e61c042c087a9013e165c7ae82eb054e0ebc38d86ed27ae029c051831103b224da053c0190a7201cc380809f0b2e3d7417583ad054e1c6c37691e5014e4f5c1d7839301a203fc679855903861b4417a88491a92087c4a286c509c6510c3718a62814f4f5c265855f014e062c2258310814f0f8c2da409f8afa006465a8073013e05843808d910b9e156c2ae85550a7215fc3a081b5235e026c38d894d0c9619443298fe70e72103c202837d1192029a0b0c57d1b22027c03987010a7200640b082a7053e1c6c376899d0aba14fc2ec81931fce081a04fc09f00e6006410187412ba61c6a101c09f0a72033a0b0c2eb0031033e7f389b32259027e00c80730e2e027c039871700321604050d3150de1027eb3182ea80e715f404f801902c258843a1820300e6155426384bf0142166428c40738406027c0b096210e86006403985392c7e1664c4480cf1401080e04f81612c421d0c039853909090586039809f0a72006411987430e62080c3a18733047e132c2ab8160846701cc04f95af07d1080eae9919a80e7027c29c80190b9a080c20e902d00e5080e2be8019046655c412a809f05d63d7402780730e861c0ca7c84f5133a080a039c0f5009e01ca119c09f0b9a14e411983890702120411fc7430e621c0c172409f8afa027a0b0c23f1c4a0eca050c3b726e20ed204fc59f003214e417582a701421d0c376870302c2027c3988fe71091058600c93f901421d0c38187a91eba0bac89197370dda14e413b859f196a3f9c0b040a18b3e14e4050410f899e043c26f8c4282c33adc8538ed11cb63fe489791091e66011c06f845d02c20c6c6fc44858b3e3b6487e81a3090901ce2bf80728b6b173420e453b8cda47dc4ef4539ab6a006228cce0d0c4d006e00d8f9b033a3b5a286c66d28e6277a27ac7032b5e1cc431344cf89c6043a264c5cf26bd0cbe047832e886f0ffc2288436894f49bc4b6449b8bbe077a240d5af07c5112e4468d8b034239ca195c1790655110e2d292288847227c405878a803315f42cb801885530424154441da50e132a204c2dd10dd028e1c280a287cf0f9c55485bf15a10f9e2d485b3154d0e161c28ae50b822b421c2c5a90b6a2b6a1bfc0e111c50dee07584f4865f03bc4a8418f82be063a194d38d10f10c96073961c855b19bc69a42a982b223e20c8c66d2f9d049e0938190853b1204221429b84a63482149c4810a190a0e34796e084f7)))) (q (q (ReplayFast.packedGroup 6 0x223246dd23b15dd22d62f090ce80e70f5403997c885b70b6c28648ab8a02168c4b248a9879636d2451c3cb2eaa470494a489d817e4142446c22107860bdc1ac87d491070f0c34a93aa91030f046974879afd65cca21ec69f087a186a195c32b0de9103613183bd081910a6b56842885071a7c141487787962c1227ec4fd0dfe0be436e94328ffb1f9426747e98fd2220a24bc3c110ae1f0c13182dd2e665eac24b90508f5f1b543698c1c89bb1ebc26e85d10d421ff49108a828ffb1744c098ae114da1ff456f8a3b05ba2f2c43747fd8d4221e451d44dd958a1ebc3fe84dd10f62aa45688ae315c20f7c346887711021b5c52a9369143e3224170850c9103603454b44dd8f5e1ff426e887b8e821bba43cc87915c513765688ae115062aa456284dd15c521e61de8ce690ef5d249b4976090e30d64b35447f86b207ea23ec47f08fa5fc242fce691cc61c5c729485586b2453a424c8bb11725d644cf4823a1b23e1c2a390e0903f1b6404a44f389e61c7a39ec5d1205a1cf2405c1cb096e073a396c3ad282517e639691630bf11ff63d7800515c11f7e2db8c688f8f223c0e6418f831e395207fc487217d025e04b80ff10a91ebe5728ac50b722b84568868b0a024aac45c920b25aa2a5a3d4c52f21bd1d6e367875a8cbb197484883f9209d1d863658d5700211d6e4ed8390894f1fb43c083c3094e1de23abc6cd0d9635ba331c08300fe198a3a8cb571a5a1ebc27c472f84a60832364cd650de91b161fb83ed20b119a62f08e5c8ccb0e5cad34663937e3a82330c8db005658ea32ec3f707ea40f232bc65703323b0a32bcfbf03463a42320c6411df63d440d38f4a8cab19b49d9418f834a063a328c87120a60fb482e464fa1c20fdc8434641833206547c646319362540caec462d81122c42315c54308aa15e2313d2712859185e83f85dd20f1184e73185dd1cbd17e61ea927884673f9c11945578aae43ea2e0c6e10b6b1b8c534420799c645ba087c10f040d155e2ee90f48a3743d42f090ec89eb59fc53644d79432299c527967f15791216345978089031404665441d821e32c2202c67b0fbd0cae1b3848086170c2c2ee85df224d0206040944e8623090c6c3426b84d600ca185d12d0bc244da184c20130910a9e9fc931485475b1c0e0936884af0e6454142339b5a2a72103cc5d09ae31ca101cf49033a3a220cfc203033e067476042039f16068c74040a7802211742288dec80c3029c10180611bc21bb42bf857d11560064a9b989b040d029e00c80a70aae2b82053c0610afe15f445582030e2e0e9c2f685f30032029c65286f1053632e2053c0610caa095c06282030afa006411983ab014d08ce030865504ae031410183a700320a8a103c011007617b47048eb71b5e1174c4b81650026278c3184203865615f403080190b3262e4aaa85cf1c0e080cada85df1be9080e030857d0b3262e432a873701431bb4a9b4073a3aa3bb2030c32b00c201cc05083ad05d5029e1888abc8143155c039857d003215b405094f9157a2b5c55697351539028603980610b0215f400c856d0e86080c14f83a90b324c5442f90b3200a0c6c52d407380e6029c050806084070bac03040a18b021d0417583af0141029e00c955500c201cc17580a707660a7c381857d133a1bb41a083090616173c3679703040e0a9c3038019072615b41018abc840f58844e284f484072bd49e588a7246245dc41185f9134e5cd463640a780e601842bf95af1d9e173c2be988c80e712140398203075e029a101c203090a0064103420380322a22039c57d00321d0c03985b5072600643a180730b821b54242841d30562c22039c57d003201cc6408c7f183e31d41c9807680e700641c980731946328461586d530562fe2039c57d00320e4c03985cd0032080c28d8485080a08ca28dccbf186e5f0c1e090fe840700641dc8af504661212039c073040632fc61b8c7128625d72030c06106570064570406180c20cac28d8741081e155e00c95548a370cac030857d0032146c2da8c750b9e53e41ef8b8318be2fbc2d283c30b3243ea29cd20b0e9e14e228dc32b00c2006428d86ed2aaa173ca7c83df24421f1c34389430c2632845c78bf9193a155c1e182210dce22bc45687c30fa64eac94f8b5107522f1a309c6fd09fe16946388b7f17d631bc2ab83c3044217a437388af2cae1f0c5dc93ab07522d3228dc32b00c20064ad7840f03b2146c5958b1f16264adc8e385568a37146c2d485b318c9146e58f85a51625103e1ef974c86570cac030840f003215f4c118c5f183e1d041c98c750b4a16d42e784c917064c1c5f78c7b06ae243a195c061081e1c0cc1180190a36184c2d091af05ea107419581d9163d0cae1c9832b077e0ef4581432b86562c4c581972f0fd25f22309c7412fb9146ec1187410726173c12b974d0992192c34383b90a36184c5c78bf9193a243c1ac886f05b25f12309c3930c260ebc30b85a52e5e4c1c429835723aa2cd49508a728c2f2dfc5f58c6f169a0b6443746138c260bf417c8ba68c2713fc37892d906ae1d84309972f16fe2fac4878c6e8c271bfc426885323aa5c9cbe4889717361b9c5b4451b9856305c5438b7117ca1bf427f972f0bd20884373884f2cae1f0c5d593ab075e2d1a207c57d0032146c20785b583b22c52207d2c10a3600641c986132796) (ReplayFast.packedGroup 6 0x9dc2f685f3283e005404f805301920154053801100760114028801313861d643bd8057014251344f58dbe8143004401d801313861d649338b0b2b56031202bc05500a6014436685ed0bde32f41a08d1112f625fc4c0805716e636cc6e18d0f1a45027e04380710d9a0194097833d002a02840b98251135e17b42f9941f0c9a02d4390809f0bde17c40da80c128ce049c2be858308921d0c0028acb15de2ab42188d30836b0044208959b1c1236bc6fa8ce11a960594124848b11e608b2097c015010e56d404380650c9a02d43908015014205cca1f812f13ca009c69f40b5802a0284038808700ca02d2064c0c9049208f46b540c99b6608ec6bd40c5802236ec66a894f1a8102d629786cd2a461f6419e40a1813e021c0388cbd00ca3444366834101421d04a5f40a180e2021c65e80651a221b341a082d70bda17bc52b8a5914ba45f4c538a5a813f1bc4038c0150dda382c04385f30bde544412a801502ea1bb404f80fd00e2051c050409f802a17bc2f9951100ca021c376864d0e3a027c0da85f1024e11242f78d7d105e2bba050c5ef1afa246204fc0150b06167a043c065002a021c37695a4810f02d4032c015010e626c0328cb52b6a00442f68df51ac6382467085fb013d021e03280150142382c032c065167a1bc2032c5ef0be20054030981d0dda0cd400884110bda37bc6be8cb915cd005637a86c7002a05c40438065138d02d66cf83f71b89021e03280150d8e1d5c6b3864d0e42197c3668d67071e561c00885ed1ac636fc1588e0880cb021c00a95870bda032405a82bb1aca019466840b5819205c419b86ef0e2e4c541734087802a02d406085ef0be605c4a889583021a4684ac380110bda519c28980c50576385c0438cdd05025672043c2bb002210442f685f30be22a5c56e890d143e62dcc59803303e60a140438cdf02ce27a2062d5270546380c48640b58d8e092c05a80152b0e00442f686ef018a337415a959d05760a06ac28b2105010ad6a159587002200ec2f785f3066e109438b83b705ce004c6ac958104ee4a6c4e48b0c818b1bbc05a80152b0e197c36683a7071e0aec15a8741018a2a5c5418a1f055a2b8215ac0b5002a1bbc1d3865f0d9a0e3c15a43a782e20d5c36685ed07260cdc38b8c4f15ba2b8c17383b905ae4aa215ad587057600442088a97168a62ca05ac6c7016a092e3ab949d161102d6377865f0d9a17b42f780b5071e092c3a080c510020f8c6e08db11ba1092e009942b002a561c00885ed04965674ac28281056317ec575839915090a066b085e11abd092e2f685ef15c62b744858adf26d6229c8bb824b0a265dbc008803b1b7a278c6e1862524b9092e54180152b0e05c42f785f3026e568c1898d592a2229b4bb792a113c102d600a86ef261a0cdc2128717004e273405a8e03126e137457082b1140100564ee89cb12be2c441d3801505022c1c125901c850317b415d82810d923342140c2bb00cb0fdc1404015939656c4588895f13ba20ac00a80651ab6350c07d83a70026004401d84110d961b1c2f685ef0be65aac15a82531dd2507c18995112afe1d643bd8b12856b197c3268b7b05690e9e19a8b05074e1d046b280c502ee1d8400884110bda2c24704953f16da26541f88a0d15a52c16b1c876116090cd600884110d961b1c2f68253066a3ba2589c0111c02347ca4f8d36960b2c2412582e7066a3824326865f056e0ed43a184ef29f254aa4eece0b1397257c58896390bda2c144e583a70e2e2c1c6b289dd19a10a0600885ed19aa35541408dc293bb0fdc4ee4b058c9a272c589871c92bf257c588865f0d9a272c1d38b13071e1b244ee8b0716092c4e38b86ee85cf197c326953105cd2c46589949d16212c4e3b0859696231d8458447d98fb26262586c75924ce2c2e00895a72b7a351a584c0110bda5dac55b4b078022104432685f304a65942582c65f0d9a19341a182b513192c0e0e394ee92bf3804704895f1a3d27ae1fa8dae93cb0aec32f86cd234627941c786ae93d350ac008803b0eb249749338df12c4a337a4f2c2bb002210442f698b31aaa2a6452581f71429278e0b38dbc93c335544c88d6c93bb36f46e1895f1a25276e0b393ee85470434ab4942928160a8c80149cd82e21b3419b8c4f0e662e624e5c7610b31272602580491a5126d6aab9560897f12fc06889b4938f1d5ca3349c382b2059469549c1a1e6178487c49b983824dfa295c52b287926d62618fc4935b068c0cc8e948407080c0cb81951ced269e23394a6933f4c94999499b80f601fcaad4019803200121c8c9cd072125e611e82c692d7060c088954c92cb00dc01d8f2e92b31c7403086f28cd319a4730494d9dfa40d418d8fda926f253449b49578ace119429a4135aa36601c09a495587f2410a4a6c50702690abe15783e2916b432c2ee88b485d300cc4e7982684f7012413d410f85d20f040874949929a2524894845d220d25460818bbe929b117c22c84612221252622d8463221925161e386e324ee539218bcc451dd60c5c786451989fe146247fd31f27a921de1d388fe90030f0443b441d8bc21e3a087c10f083904462be850710020614088493f8b4a3b2a49bd51b2a46159209ac137026a50548f04925b00e546c48ed54d237a21ca47fc26d0d063fd47fe866691f301ec6a748e382ea161a446c6e70d2a)) (q (ReplayFast.packedGroup 6 0x52bc112834d0c1a102c7bb804320fa10ce0b391ee87ff3c24227846f08d6119c83e90652ff241b40b183ff0946150c2198be71011195e2ac86568c4f0384313837e938761fcad149b780fa077a4cac249058d0cbe0af832e930f58447564297895e4d1a0a1c7990f361e143bd889f02861e0208cc243021b07947f140d580c2194203ec9af00fa0a5c82a8f770342421c8419409021a3c2408081191372414c0c995f1031626544c3930120ee037404e80d50092260491b97e50efe144c0918313063a3f8c129820d27da16724d7d089133b090c11e8fe30eda40424cac07d1eee06848438297132a04624c3c035294238fa06ec45f08a6116483e906d20ca130c2ad934680fb0374379898700f926564dc80ba930f368c08b40dd832624b44c340d581ba03bc06a84b720ed261e0b78193210e066c9468fb0930305640af8f77275e3c224afd4a11d591fae8568e4b214249a475c471195f627441dc87108cf719ec4af44fd811e040c3cc879b24de1e143c8877b0fd6227c0bf81230f021ba427e46658cca346a4aec109069a04fa49fc089008e039c01a81b5083107fe03081fe91ab18ec6eb48d18d921bca407d3170de91ff628386d08e6f1d043fe8a0115061b04065873726be2b843258a6d15be0b7438e839310dd02961de80a5099d1ff63a08a01081f103c26e4747873e59f495c880e8d83173c26e45ef85b261b41d196f0855b12a441093d0845b0ab411645558aaa0012125c2811f0d09061cc82630d821acc35b895d0ff902d605a85ee8253173412585a10e8e23445708add0cd6179c1e0916f117a0904bd5812891a3092c64b83c10b4245bc45e85cd0e8e32542f38c630cd6125c5c6482f89f617ca3a3cad1105e2b845548479078245bc3a388bc905f2b8457181f3152d1d1e54b8c891cd919063718a6c85171eec320424b8b9e2b92120c47508f230f2116c68b0ce20e5c12f824b05c24dcc14583fb0d560904230816504591c460bb8a0c8b1345843a78cd7099d099e3a093ec843f28e4094c129146629041338a370196291451d85a7145e0f048b788bd10ae01dc52193d7147e28c410f847529a239b43118a3c84cf032c5228a3b145e0f046778851112628c2094c0cb092a099c2ec8193025109a6283857d129617cc2b383312a3504a609480cb148a28ec2d38a2f078233bc428972f0d2e49343a98a31297a4b448ad966103ba076c22a87eb0eea21042bb4267945e032c52283c1147633bc42885a708f21a5c92694b704ce1aec51893b925a24dbc4f780bf02ee5e9a133ca2f019629141e08a3b19de21442d392ac825328bc0658a45078228ec67788512fdd032e52094f7019604a4c088a39145a28dc3748a2f05fa28cc51d84df21aa28c42778dfb264104a60658741105d032ea7b80cb2dd228cc51d85cf1482137c39d965b147e28b451790d5077628e42d290ef292e08c4810874114864f2449f888b0c220642065ca39147653dc09480cb0b4a28cc1dc8a2f145a0bf437f90d514821d0452183990cda616c9a288ad0b124e9c9eb8a3e8253173c9a98a3a819728e4a7b83b90b9e064c5178a2d05fa28ec86a88d511a229043a08a4327920e6433687d130b61c449c888a70c8e099c134817b2462454c2c58a3509f61aec2818873300e1d2c3a3842b0da204e40e1877f0ee624fc9f18129019628ac75e83311cdd25fe5ae94a892f7494c0e3935e8c830a2c0f7984e84d709bc13540b3a71e02ca188c5b7151a0eec53b41a78c82069c18849698862027a4afc3a3130d25065f88c2107761bf46238bf1170a308463e84750cde0b74bf0493d81ca011c20642db8d1e0b6a49dc9cf0d8d24de5989708914719bc33e8a2485735844ab882b8912b0b747474849942a292cb3f8a62905f290c51b8a2f21aa28b49598a388a572e4416e8ca087b70f6cc0f8a688023004429542af80220aba415c01129550cce00883328613004418448278022313204dc0110135200600894a28fb300447ba44078022101a3b0c01112791d5e008893a8da300448cb41fd802207f2366c01112811b2e008899c8d930044b2a46c780224dc2333c01128e912f600884bc8cbf0044afd4657802257b2326c01129d1045e00881168c7b00448da463b802246ca316c011235d180e00886668be7004436845f1a43a29aa1c8c307072117be424918080eb0e6403a45ed88e6254c26c8813103612a22dbc3cb299516d63368679153911261e88c10886b209c27640a981524b22173d3e905cd0f6e1ed950480eb01d46994425821a50221dbd83f14e50e9e008870526e24c221ced1eb30ca16d21a0d5e715910cd64f883a114110c46320819b1df63d2a0d2c1a5034e195a0d2c6570336069474542e793be2a7215dc6d529b90ad68f492170dc629c2158c68b0d2e2ab20c1c011073904460c1811080e71a6403942a38d32228a142c3c327550a06a1a968a849f037c3164077873201da125c39719d107ce8f692f1246906d60238c48831b093c6d2412f8dfa2252093c66f1c3d032636d8602818b059c4b440c1816a5d6a003c0390621000e0038002816b18f431d40a78db234f2050c455136d027e2db8e98810f117421a40718db234ea032c103033a46da02bca1f072e2a0a00ac0fd08de0632009ca09073227d2008c015010e56d404380710d9a0194097833d3132) (q (ReplayFast.packedGroup 6 0x2fc0c98d9d0f321e6c3c8926702fe060427f85bd077207442d085610c0241dcaf097f91ba64ab471f884f0e565e14ad445618ac2174c9a3897b089a5fe22dec193011e3c2408287990f22060423c821f02fe098c3cd92670d36125427e8f771b42367482e81c7210e0cbc251907720da269c71f872b2b5219f432494ce89fb3c24082815f006e05dc10f808f01c2011c05f81931b3a04e40e583b90b7a1e643cd879f24de1e143c8877b018e0aa40b4817f0d361ba427e82fd043a098c4ba87d48b7b3c24082815f043e023c070819303be14443ba8795018e05fc0c0875d0f0e1decaf285bd2dfd1d7610f82630d3605dc05f813903960ee4082815f006e023c070804703260aa40b486e905fa079c217877f043a477c3ea87bf07ea553a10ec53f092a086c10e92370e96113c21683fd0a9f111c83645119e12057c0c9877d0f125794b7f82a902d2144c2b7831306b214fc83e904102ea13865ab858688a70ceca86841384ee0aacad48e3e85df14fc3d3803911321d741b985710fc641f441c8cf70a9e1144832427b869605a2122c17100060da20b4c159285d044e3b68fe2817b234c8204099a89a420a021c5470bb61e3a001c7b101323c24021800320fa05a405e8fb1032606e40e081bd1eee421c75685470bba03849358de88133000c83e80bd1f6208d403f81930f6206e40e081bd1eee421c8418ead0a8e1774a33853301c2144c832845b04f5000e02183570f4a026405e8fb1037a3ab407081c1210e000c7bb804321065134784819309ba2f8c28985df20ee58e471f80890fda51dc1ac85ab19b1000e05e8fb10006044ca3540bd8006010c11a807b0106064c6d182ef1a0a3ab40b280e1017a13c4a978495095e38fcb0c9087006a189c3ba87730bba1d74841907d0d9a104a05ec0e102ca08d403f807b010641dc22984e1016e02f40138495285a1dd43ae80370076420c784824520c9138649f8e3e817b41dc0b2808f017a02dc01584470a7e13847bb85610abe421c83e8b932bbe49cc2bc44e181c20424ab1878b07ea51fc82982ab1fc5114e22c845f20ca1eb483e42ef80060e6c83b96111c7e010c11a819308a6177c84381c505dd114eb088165073638fc288803520ee1d9c485841909c22b82209d6311e124194082841285df3ddc06e80b883c7013411a807b010648dc229880880070bbc7d8906d00860d5c11a807b0106064c0018e3f12123ab44cc907708a602e40f18f769333020c4dd490982ca1ed4404c4f920ed1ed6229893e8007420c021816520da08d404181932a5e58442cd90771d5a1ed4229860100051ed6836804d008608d403d8083017a54bcb0885972cc641dc48485131336114c3da8f0885df420c177906d00f6517c71f8809210e07043d8480981ce00d47bb8043046a064c2a687b1037a3ab425196190eea1e244cc8de920fa513478447b180861e961ab82a085df010c1ab82ee8ecb013401d84510831078e0e182a08133018405d4043a082010c0f1809920da41dc0a282531fc601ec041807f137e4044841823500f6517c7d8876502b2059c0af8f7720fa56fc784476581de00e4025874d24de0a5e6b98986813341040f1907701de010c0a282531fc600e403d808300fe26fc808804b046a0a5c3ac87a52106517c7d887652c5214cc28980988ecb42247f190652c9e09dc05e429782b2059c0af8f7720fa582478441e38086020ca974145a112118422e90771ba64192021d04104a63f8c01c807b010601fc4df90110096422471f8043028a078c84381c7038207247bb8fb11d5a1d94230846308ba115c83b907d20ca41b42ad82968ecb039c11a807b01061d3405c926f20ee39f424a84f0844738fc0458fe320a609fcad487690eca1e9c3c892cf2841078e8208e3f01ce094c7f1803900f6020c03f89bf2022012c84482350326088c83e81e308ba115c832906d0f5b58c484141e3832608d4820908900f6020c03f89bf2022012c1298fe3007238fc073822320fa010c0a283b9246e1d643bf879724ce420c0f18fb1037251347bb81a91e11078e71f9041011656a413f80f11e120414217929702fd05160ac816702be271c7bb40439c7e039c1298fe3007201ec041807f137e40440f1804b211208d40c9905d10123ab402181451eee0714843822320fa27243d6815f0f612726230845d08ae41dc832906d0966100c2af96148f5b202475680e72022012c3a684190f5a177c1e1822720ee0e6c205422382ce118c2ee8418828b064c11a807b010601fc4df82531fc640440f180391c7e41744048ead01ce42240ac834d023a41f4ac4878b028a25742a38fb1037e421a08ec1590272417471f80e7211201ec041807f137e4044129823504460474289865100c2238a111cfe30072012c6d188d320ca117491b87590f161e944ae964f1f62468413f4043a0ba38fc07382531fc600e403d808300fe26fc80881e30096422411a81931b46010c7bb8159069a088c3d687b30e9a1e34231845d2b7241f483288d31e11010e71f804302ce057c4e3d07d0f633c24112d5bf2105010e0c9823500f6020c03f89bf04a63f8c80881e3007241744048ead038a421c073908900861e740ef85dd0bbe41f4ae590768087012c3d8875d291a0894231906d0c1a010c83e480981ce4044025908901120b34aee87750f62) (ReplayFast.packedGroup 6 0x153484340ada08200b475687850f32033407380ac819b025c7bb802d1d5a0fbcb21905d037a3ec204cc0971eee05640c980ef01323c24066926b113d033604b8f7701323c24077802d1d5a03540de905d07de41040ba80cd210e05640c9854d20da26dc234814281ab033484380971eee0264784810301de064c7d89513236e55f448a961d0a2641b429f846911c60d6482040cd812e3ddc0778159009200b47568003037e072406e8fb120ba590cabe879f069a404484483210219026607780971eee00b47568099210e06fc7d880cd2c39026606a80991f6103560b980971eee05640c980d51c7e0c943b3853f091633dc83240d5812e3ddc0168ead000603cc804814708da41b4832854d0fba13441544097812e3c24112907d005a3ab40e290870bba025c78489c309b9025e0168ead012e03bc0739077015b2f7471f4097812e00b4756815f038a421c0e180030326077c15085dd0bbe05b483e801720ed025e0af811f005a3ab40e29087036e3ec43cd879d0ef62104af28513012e41f4bfc85dd0c5658a48364097805a3ab40e290870386000c0b7801720ee177c06a84dc805b00b47d88097015a3ddc0dc8650815b044c8438097005a3ec40569083289a3c240708003032602ec0ba8133211226a4836963120ca11740d48243047a3f8c0f290108267113c23481b320d9044e04b802d02263ec204bc0ad00c202b40168fb1012e3ea47bb4097805a3ec40569083289a3c240c9815b210e070482e81331c7e51e40b5859922f2025a0b5c0ad2106368c29085f282b704e426e802d1f6202b4841944d1e1202fc0c985a10bbe074c83b96391c7e03ec24a84a30b5616c48368acf26be113207dd619049e1dd413b877d07620c4c09140ad805a3ec40569087038219440168fb1210603ec83b96391c7e02b484381c120ba06ec7bb8193054246847848133ae9e129a089c1c10ca103ee83e80e10326178422f80cd018902b683e81670bba0dfc3ce8841015a117c07d40ada0fa059c2ee837f0f3a21043cd92670f3249bc0168fb101c2064c6d08d9d20ee58e471f8089015a02ac67a96190cfa096c34d888508b603ee2bc80cd8a7e1372023c42706da41b4b149064805b044c0b58f77021205640bb83ff065e087c04780e1008e000c0c98da3005a1e543cb87890eee0aa40b480c70a7e0334820817106720cb419b8fe300720874808965904621bbc1f1933d2cea14942c340cd892a14fc0018357069602ec808833b04563f8c018947f089e10b42a7402d82260c4c0bb80bf02d607342d08f77021205641ff83b9065e023c0708047032626c40bf836b0266077c0168d7f285a452429f86e90a021dd417e87a707c6033482080bb07ea0d7419d82ef1fc503366d1863b0626000c19c832d066e3f8c2f99053072e508480882310dde1494266402d832605ac7bb815901c204cc0ef821f0212023c0bf826306d6044c1898177017e07341ff83b9065e368c24a869b019a410419c832d066e3f8c829839706de0e6401683e30e6a173c31d85f301f60aa437487d51322051411140fb800605c40c9878d0f0e1eac93394210cca404471f8231031a133407d85290a4a5092016c33720a60ce47f1832d06263ddc08481770006064c0b4878d0f0e1eac93394210cca404471f89b5045608c42e7802d23321334294871f14e9033610f869b02260c4c0b58f7702120ffc1dc832f03260d5c1fa80bb067617fc0ad8263069603348c24133843e05ac7bb8109011e064c0bf8263022605641ff83b9065e038402387990f3e49bc3c280c7055205a434d82fd048a1ba434d90410faa0ce410e80391fc5044e0f4821f02261a6c1ff816b1eee04240ac83b9065e023c070800303264cbc8208133136205fc13183f5048a1e143cc81df04f61efc168834b0476056cae287e710a25cbc533427b84c6482c8b0972f230a57145d1413382b2000c0c987950f2e1e4c3c4879b055209ec0ef901104561db40168fe3026651fc2b8907c83d305ac7bb832f0006064c6d1932f208213f43ca878904f6404411581e90de614942f944fd865e0ffc0b58f7709fa087c08981090772023c0c989b102fe098c001932f20821a6c1fa856123be1efc90591612fde4614ae28ba48ac3000c997904106961584ae28a468ac31f9c42897ef14d109160b482fd04f60fd48ef929d2f91044e1ff816b1eee05dc05f81cd0b4204240ac83b9065e087c04780e1008e064c6bf942d229218c428087750ee649bc37487890f261e640bf81df048a079c17e904104f60fd41ae901105de044a27ec177017e05ac0e68f7702120ffc04781930a7e173c15487870f2605fc1b583e282d70cbcad183ff065e03848418513038e421c085816b032614bc299907d20ca05442ee845b0a7e37aa1ffc32f02ee02fc0e881cb043e417416690110006543c2e7822b30aa0c42197c21f011e064c784815f020a13f47bb832f0ef224cc3c8908702fe071cc2f432f89fa3ddc784810502be038400181932bca5bfc28983130ac250b42de926f038e223c3cc90870176077c19785dd20ee41f41ff816f00c2161a2b0cf0902be5bfc18995e50a2613f47bb80e1032615840ef85bd038e421c19784a30bba41dc836907d08ce05bc66d45bd8006223c1504561843e1a6c24a8f092bca144c0af81772dfe13f47bb8105011e))))) (q (q (q (ReplayFast.packedGroup 6 0x2160209077008e3ec403e800313720212043d04101aa3ddc9ec907d008e3ec4a268f09008241dc02d8e3f01ce000c4c0807d2b7250443c283190f32414c0ef85df054226e48434085a10e01962ef8a008083021403293d920fa011c7d89083289a3c24237805b1c7e039c001898100fa021c82980bb02ea050c0ef8099210e026c29f854d0b5641b4a2b80408137040c0a08cd90f0e0e7c0584099a7b241f4043807d08de011c7d8865100ca016c71f80031b465834756945707c212541c3862d0ba9021e9ec907d008e3ec4841846f0006021c0308587012f148404d40878006011c7d893d920fa05d49bf82a080cb4f6483e8065046e3ab2032c065010b03547bb406580b638fc04493d920fa011c7d89083289a3c240738003130201f40818065010a14fc0a08cd90f0e499c055839f00c2414a042c46f0b0e238c040849501760a841c080fa80cb016c71f808927b241f40238fb12106513478484d501ce01f46d08d9d0a2614b403287811cf61f5c83287790cfa122493780c712da16ac32c97ec80b7011c7d880031b46199ca054047810a144c02380d51eee042402493d920fa05d402d80990006260403e9089028a021c471853f2c3a05043c5877706423f8c12990091d5a023ca258d7f0f06110c0569086810f016c9ec907d211201f4237846d08d241dc832906d00062804a508a071d5a1804271811b010e1dd2023d3d920fa000c0238f77017601849c74047a082016c04c93d920fa000c4c08049008e11bc236846920ee4194844906d0076304c3ba8296808f0264820804900b6420c9ec907d0006260403e8da30d9a3c2401b8a01294254bc7569077008e05a4a0891490f160d8426d9236808f00dc0428513000626041ac835d2dfe011c3bf405b810a144c9ec907d000638fc04b8173275e3ddc05c9041018a016c2c340c5a7b241f4227846f20ee363484440b980064f6483e8097275e3ddc05c8e3e812f38fc9ec907d01aa3ddc04b80b9818a113c2379077135e02e2062d3d920fa0214289805b11c5025e820807d1e1238fc06a8f77010a025c06281771c3641dc066851327b241f402d8440818b1da4062878902d103569ec907d0006368c31e40cd813205dc9ec907d08de11a483b908920da386c7028768812f38fc84180850a264f6483e807d0006368c23680cd1eee05bc2c380610176025c2cc9183080d03369ec907d08da0214289805b0f4103163b4877d06b210ba02dc10927b241f4001898100fa14fc030814100b6414a04cd3d920fa03bc0739077052238fa042c003010a039c07080cc810b420c9ec907d010a01f4001852f13f5016e02d8786810b4f6483e8003130201f47848037020a57948db87790efe1e4404c90871266177c7569077009e03dc2379465096641b4a978e3f011606042d181e31cf602140b78f7681333c24082807d236e57943bc926f0f221dfc3b580370006026483b80bd018a022c04780cd92be38fa062c003130202b475685d5098641b44d78426817b4f6483e807d0a7e157473d8f76815b4f6483e807d000635cc063906d092a583a04cc5a127b241f403e8d9d09aa11bc2f1960d10ba216c756920b22c2023c063897102fe060424a92ad077a262ca5386c32f920a1c71f40978566139202dd2670f26039c3324043b0fe27f2020c6611d5900b603e8a01000700b4756804320ee0e6c020907d012e3ddc0168ead00063ec40df90870a8e177404c8e3f01ce064c83684550189000e0168ead008641dc04c8e3f01ce00d4001879324ce010483e80971eee056402481930212022c0bf839b20da11542a59591064a1e2c2ee9237210e0724b06865120ba11ac1dd908920ca016c190823d1e123f8c2299010808702640019267008241f404b8f77005a3ab40c980ad1f62386c20e80430a7e152c8438e4d20d902b6020907d08be178404c8e3f01ce025c7bb802d1d5a064c0df90870a8e031204cc02d130d000e04b8f77005a3ab43c3800301e60264154945f1f61026604b8f770006010483e802d1d5a151c2a5908720da130caab40038f3638fc0738003008241f404b8f7702b200b4756819303be0a842ee81c9210d000e71f80e70f0e1e6c020907d012e3ddc0ac802d1d5a000c0c981df0bba421c0df81c91f624174328816901160eec94580cc8083025c7bb8159005a3ab40c98041013241dc2ef9083210e06fc0e48fb120ba04240568787027e0dd405e8e3f011619441dd80f1019b06ac2888794817b00b47568041013241dc2ef90870392025c7bb81bf1f6204240c98159015a1e1c09f837502ea41744ae901101ba03bc0248003201211b48449065007604643ac40ad805a3ab4b0880ad24ce00b47568041013241dc2ef9087039241740df8da31c360fbc05e40ad8f261dec93380971eee00b47568041013241dc2ef9087037e3ec4084856d03263c24af2842f0dba0c4c0568e3f0116342c4a79299030102b60168ead0082026483b85df210e072482e83ef208205d40018b57201102660168ead0006005c0b9817520820a84784802d1d5a06f40e48fb1210e0e6c04b8f770006064c836854d113e33643c6878706260c6418d87b324ce414c7f184132a1a0834808812b03c20d2c20582268083025c7bb802d1d5a000c0c9809920ee005c0b981751e124104056804120ba0e6c44f81c920da) (ReplayFast.packedGroup 6 0x2a1c194814701a200bc013863b00b9051e36a87af17be4eb411082eb16860e8c80540d18ba249649eb8a8711de1bb403082dd0d1e19b41dc86a10e065e5c76d88af0c461f0c42b973309aa0a7417280bf0386034416782e913ce2dbc102833c828704f42e894f9000a050a0a2c66d2e6613542ca830a8287087c4778a7f05ba2a042d1859b20fe2d7418580fd065504f6a7c8a8282670b7409581e717d104ae33784e310f25712094cb7709c62e7a061c5c70d2e030c156411d89fe11d49a0411985fa1b8c2fc41138b4e213c45e8b270b1503ee0bc85a9230e082442888b122b103ce283856480af076402b402b805600942d080f301aa27cc50389f513ee0eec57f866f01f6282cc1f810d917a215c085d733043d03ee5008a0715fe27dc4ff85a10b9613bc4fc868d01f6598c4f682e104be049a07dc5a10e2e302485c8fbd06e20fdc09340f3b0fe009428387010afa1d042ec86f506ae060c2b383e50986232c10f8a0701e327d4b3689f081ab076405a4033a7ca3f02015c03300561a0c2be9385004a1c041d883310c9900ae2be9385006600ac2ec80250e02193431d83310b260ec413484c1087e12ec1358602806715f4823850726724e1423293af0acd00ae0198733264a15f49c28d1d005502e675181971f4d00ce3a0938b0e350096012874130fd009638085d9004a01f4187830d00661c5c1c187190a0e15f42c992cd138a060c30184c10acd00ce03e830d061e1764283857d0b260fa41c68273006610fc407856680fb1c0432640258e0219346bc8701004a411c4a593af0fb200ae2838956804b009413985d9090600ac1878d790a0e1c0405c8db90982156c3018715133d0096186830f0bb2141c03e802500660a4c21f894b275e14c42b340b98e0209a2012c06d00d201ac1d3802480fb0c34187867f0c0a107c03e8032816b02d40438ac509ba035454183bf00ae295453693f10fa2458458c93fa80af035405c966300ae287c05a808715060efc26e8ac514da04f417e86e925421f8c8ea87d3107223041a98357049603c4572969f15c103c638097dd0de616842b680190aa2082c41740d581724fb450f94b705b202f6175802c816b02d405c987e816b035455b80f101722b440518c33016a2c64ba180bc816b035450080b918662adc56880f101462b941d58a5514da1b7427f86e305ee02d2078c0d5140202e4ad78aa901e22adc56883e7186613fc23c858b109e214c3e191d5017a4fb4a5b939d143d02f65008b1915060efc05e40f1817256bc3fe82f501aa2b445548a0101722b8464484ef0d1a03c4a5b818b16323f22078c0b90792030c9c9881d104a45843aa88b724922a0c9f68a1e81ab28ec57080b905ba000c175868327da598c4ac8a8314aa03161ab966c81731d0457280b909ba087c06a8ab715c20f2c06285a10b9a45bc554932715a103160628a9681bb4f5c4d940c581aa2b8405c84dd043e0b7455b80c50b2e411ca408add098a0bacb7740d5952e03745548701017213743a08ae501aa193417a821f15060f5456889b3306a01cc45e88b924164ab435f898b0cde082cba540dd8e0202e426e874115ca193417a821f0a0e17349eb8adf0d2229b206ac0b909ba141c10f874115ca29b437183d9243a22ec3e980d50b9a601c363813927c6295206acaa915c21d04572821f14da487445e885724662a5a062c0c50e822b92062c0c50756295453683ad143e59fc57040c59506031450f825f0172064c1c98ae10e6e2b9434591d114d9031654180b90e2e0e4cad0874109ba04a452a82f915a22b941e0813512962adc27f86dd0c82191205ed3fb26e629541d78a1e817303145688a010e822b8457280bd07261c5c4258a831af202e205eca01070a2b9456880bd163250645368a552cfe287c066c3e90e5902f605e8a00818b2b4450081770e822b845728385017b0f348b788b9241654a205cc3ad14aa13d450f40b19f761ccc7db40ad8afa001204dd2470e15026634583c1045a480a04bc6790585021e26e8a00810b042c32b815080fb01a403784f907b9016e178802c808f36dcae78adb0b7e2ac2020c04b261d00b6043908301aa3ddc9ec907d008e3ec4a268f0902ea010483b805b1c7e039c001898100fa00b42ef81df028615fc59180050b5d00b6043908301aa3ddc9ec907d008e3ec4a268f0902ea016c71f80e70006260403e9087012e0214016800503be15fc0a14097a7b241f484480d51eee011c7d8944d1e12016c71f80e7006a000c4c0807d0bae14fc2ad889f20da1e2c4ce82c6805b420c06a8f7727b241f40238fb1289a3c240169053008241dc02d8e3f0006260403e808509c6001429f809a810b420c04293d920fa421c84480d51eee011c7d8944d1e1200b4829807d000636846ce8b15163e13fc9e1884d012e14fc2ad8cd920da59c418f83151652183c44b4097a112021c06a8f7700924f6483e817500b638fc0738003130201f42c38be30baa11b4234843d20ca2ca4003810d081502169ec907d008e3ec4a268f09008241dc02d8e3f01ce000c4c0807d0a2614b48328459091618d43af85df1052421c05e85d50bae125400284ea805b021c020907700b6011c7d893d920fa01f4001802d0bbe420c84380852bc6062c7bb811d0132025c2cc409982ea54041b44087a106035404383750176)) (q (ReplayFast.packedGroup 6 0x27b40788a09043e0bac0f4868f015a1bb403089fb0cba1b542ef947a83fb008c0f187331402010c4f680f11412281c00281e985c2087c1758c0f05b5078e50080f11412078cae385cb13fe27f469389f683c727e4500804313da03c45048a0701a30b8434684df0a19010e50080f11412010c0f1800b14064aec45987f5115e215c339821f26d20ee44f98a07027a0b7450283fb02e20d5c06889f883c703c450489f1140e27cc0f0c871043d010e10f89f501e2282446188c701ca281a011c865008628040788a090b9627f44ff85a113ee008c69392f313e2004c1d186d313da002c501413385ba00b2021c13300862d9443241d393f228042d289fe826728045038133000a27f44fd80f10ade166489c4133940e280405785a12b5e27e40788a09140e19b44fd86d51c8627fa078ca0714021d0405781330aaa1bcc10f835705ba00b417582670d4e03c2099c7410e0617cc17a81330c961c7410f839300320b740ad802d06ae0bac660826713e904ce3a08739043e0f8416e93ed0179007e00f8132837f007c38841bd803e09aa0ddc01f1275005600f80148373007c1c841b3803e12fa0d5c01f0eb506a600f8afc831b007c57d4181803e279a0bcc01f13ad04c600f89d4823b007c4e9406f803e2742036c01f139d01ae607906e80d3303c839405b80b643dc2f090ee80b71774c2340238dae4bcc58789f30dd2008a02bc1fd067d015634585c280a719acbe64051a2ce1c92027c6e12ead011633a811c8047521c36b82f71155008644497b2803f016c4948051003e4f6c490801f11ce060402d892900d601a402a806d00de1d04498969f0d1622ec3e980212a96008c8d4934f1232240c46b402380d201b41f182f124090086028802300b624a40358021068a04c42c988f5120a30044804023803e239c02d892900d60154029806d06d21a9c4988921275a187c48989190c46389c46b401f80a2016c4948069003e008c03688cf231a01148c1820f05e609fa022c8e702f224c43718069003e4634467805103020ee402d892900aa014c022804f00da2484179969f05c219c4345967f117a22e4460893511be1eec42b91610fea02643558093031a1bb430f8057121a24640ed85e10c5241a475387b51c75063602d892900d60084011806d068a0cf4098820f208e19fc299860482f3016c494874102f22482028c051031a23bc1c9818100b624a4035806900da01bc47381a9119e0ebcaa5835907c65a1448c890f043d06a64738051031a23bc95087e523aa1f0c46081a92d0a2464441821e8353239c498969f124106360c0805b125201ac034806d00de0f7c1d683ab1262239c467954b2cfe2482028c1810042007c8c788c9031a01a4037806b00da552c027805111ce0da41ac8202831b23240c0805b12520eac1f2805b125201440278741042506060c688c900d20154036806f2d4e5e4c0bb8905035224c4b4285cf0ba2246449084f705e2243448088fd028a06020d4c5a1035223f434b966110a222fc39286e311cd06a62e6821f2f0624020c6c04f00a206a4465405b831a2484383821f0e86016a0d4c19325790636490968512321c1c0bc821f05ba063447783990812239a0c6c06900da0bc40278051031a0f7c3998346831b01a4486968512320154027805100de0074464873d1fda173c47e84f71202060626f843120cd05e646b805b80d201b416e805a82e719b4c3c8ac711160fdc0b8c68d2f6905b62d292ac82d71b9c6a641698e82056c002801903fe02ea0adc7410de5054616c8a24828f2bbc10f8a251146061a094c3c3043d0296c0a805d80ba2bd4a7c805d1512029409483992562475445982e68253017453940a5948201762e886a100ba04a410f82dd0149051616e821e814b0e6433686ff0d1e098c1de81450e161acc35b80a5099e02fc3f2885710ce5ccc23891fa828b098c34786ff115e229c3e1885722ee4144b999727017e1354b67412980ba1a8409480050e7a0ee410f868f04c60b7453a82fd028a2bc4566861d0dea1ba410b83570fa9051616e96b3079d04ce4f385f28253174435081332c420ee402e94f9028a04a49eb8595085257bc659815102d605a40a3815b173a2ddc5cb86893141051e26a84e3028e312a0adc2630d1e0d4435584711112134c3de889c8253174435081450b2a04cc214962107720174a7c8445087605440b4815b295205ac094814704c6327c5fd87c1193505ae5ff8b95195604f46534147996657bc0948263028e2fa462a87c118b104a60948b7712722e5a0b4c52b05ba2e545ce812916ee2e5c23a8623103d056ea7c85d10d4205142228151026610a42ca805d03261c0c0ad81690d921bd20b4c7030d95056e29f96a11e0600642af904d1ee20e5466c4151928231da0a2c5d1026602b4283887308ca166c29a4133828a050c0a8805d275a056c6558b9d02662f520adca4305ba10241fa83ce82a3051435081512692301a0a8c05d16d62fec2f48bff17d219bc0a34145828a01720a3c4e308ea0d420a2cb370286290c57896c910de29d20a1c445269d0176a7c805d151504f630a886112c103469eb80050de90176a7c805d1492087c4388a6080bb1c0c0a1805d0126193202ec5d1028604f4336873d29f2087c02e8a7d296622bc42b814480bb0b742e892590e06018437688ef27ae) (q (ReplayFast.packedGroup 6 0x15b437a8ae50b2e1d442ed910880c72a8405480710c8e18e401e82f9012209dc36d80631581032608381050b21018e2f386fd09fe105405389772782260cc128763044e21ac2a28819106e123402180eb00c61792038c07109fe2b02038c03d05f21b6c2f386fd015201c43b140a990c62a849e08ac080e32a84918804b0bce1bf423a867510fe2b0420a80a72782260cc12973d00e221ac23185451032123407586a3093a10d204bc4150cea11d436d83a10e16025c45788ad251e205c41993c10926581402181f501161184075927e812300f436d8ac1154228a40fb849f10da1f341cf96bc80972a84048803d0db6179c37e8475158213fc6018415130a251c93d87a310c621ac91888372d7e14740458121009616ec2a1854508021d8c17c82fb125e5fc2025cac1007a012c0484095887217aa025c6fd09fe26144a387a30db611d404a80eb09c6117c93d886324625afc43588370a3a010c20a81210116136460185e70af2211441e883f108e201c3fd92670b9202ac0d881ad009602a43b182f705f6032421c840113261d12064d27b10c619ac06440a9a4f615e442288630cd61af443480a90dd60326344904b04f2530a054c35b125e5912025c8070f9e19ac13e80c9062a0c6482586eb08720d3c200804b0e8a086403340919582317427f803d0db6179c37e8475082a19d44c2894724f61e8c04a886310d6117c2ed9231106e5afc28e8043011604844ec809110861e5c2bc85bb0a8a32b40bf409181d600d4406876b09da02ac24e849910fe100412e874a808713fc20a851d02c6145a01ecbc100862ed42fa8b1d008a00f45ed4043976a2f045e78727177a17d458e841508ea15bc5e280430bb62eb49eb8bd70c462f6a021cbcf17822ed49498bda800706a40218002807b2f3c2718bb48007000ca4a817906d652dc01e83df15ee2b6c497892b15421a3c16e866f012209b405a97b309c6087444585b9136620542be811d01525c1a048caf7296e0b74a4a82eb0d8e28a453b8a5f05ee0d641cf874720662bb439791e4807b000ca5b94950e5a4e941c682590ca61c7405a874116722bdc56d8a29154200f44b789b3024d000e1d6800315ae2bdc37e83df014a2ab423c8a730e82494c0a38a9c80070eac1d6800307be0df459c8a5f145229dca5b82f706b21d1c12d8aed111a2bcc33f87010c9a379a001c091075652dc1d6814505d6615401e8003025e35740dac0ad02b504be52f8a7705ee0d641e18747206a2bb414d91e4807b096c0528a5f14ee0bdc1ac888d0e8e2bcc57695e70cfe34e2001c0030e2e02d401e8019284900f653b803d156102461d583ad141e28a40528a1106b252dc1758145078640d45ab88f90e8202b427b89c1081d010e0d4804301220eb41258193296e0e4c0a2812f0ce21a2c1e5823b040e236452386e32d3e334c49a88bd06ba0d7c3dd87c310ae60249249733016a022423081b4840f096c1c9967f14d602d42d393cd117a1eec14587b914dd04be3458a0f2b5a2842048c24b075a289452d8a73040e2902021c1a90496064c02188a914821a640488a5b15ae2a745398359040e11d490e82f7016a2514512932d117622e42d38e7b0f92482c96a86b5064e07bc891409194821a6437d80b514b6246c56b8a9d123e29cc5748ced134204bc23a85e70cea22f428185050122219a103c6e310a9010e021821e826311d41034043879606a4125868b016a098445e88570262010c54a413186d602d413186e304c222ec3e988bd10ae525438085a7308a23c452588f31092240c9f1929f05ba1a0c1368a9b02b2086c1c781dd061e04c47f38a8f0d5a3734c0b846327dd098e53588e514c623842d3821c84c333b42f8424b875605e436341a9957a06a4104c683075a165c39041a984122b040d484d6840711d4101811283532ad41258ac1156e0c1c0d4817716ce1c0467e84fb19fd06a61d5830703520e2c1c782590cb622541308485156509862d383b922de22f43e1868b04c22cbc1688217167e18741108b4e84c3169c8b788bd10ae1f0c677883b0d1619c490191e702e2139c51a82611566414416886e5050a184428081db2292154a125c24b1571094e2d384e300a9092e12582098e820822125cac1156a2adc125862304a622f43358b6704c3215c44a8171043e286455d8aa304b60a0a129c5a704a5092e2d3866b049622248a5825396ce45ba125c68b112a1aa2122c1d9002508ee17080bc84632a0453d92b714f908b65298a812f7e2282098c22d037a04c2116c69f3059089e36c92f90a2d089613784830c05088e35d858a843b19bc27197331116482c16e868f08ea049c96a858f03b2098413285030a0a5fc2103c66f0d164cb42d384e3175233bc6e6820710a220640b384630aee07742c7970700c7018c41f421388fa162a048c09104c60984bf8420fb0de328c2d18c92841b1d049ed4209912a02f2102c65b0e6246c2101c47503ff138c73641fd8e821c7a0f4c3990b11078e49b80bc81e3117c231911a80e70be41ca807280870b74bd940139402004c5058a070d16087c16e89f32d3e22f442b97b313ed008ea2b97728027008c0788a0907460cd400989ed0016280c10f8673140e010c457885715fe5cca021c0f100460cd450483a313da004c005936b1405008e50381fd0046078c3998a010086) (ReplayFast.packedGroup 6 0x5472022c045019e031405686f50e0602a4046868d1fce035457888a5159a1934025891d065a04d206ac0c508e61a7430d842b094a169456c404b819e02a40468fe709de0352022c0a9011a3f9c06e804509de166c89683e70096021a022c0cf01ba02a42cd8044809716ac02540dd81523f9c27780dd0b3644c206ec7331fce023405480cf09de03542d086f90cde166c2ea8df321da064c36080c9115e0fb438740d58b4202b434685070b9e004c2cd85370a6a4ebc2088f95033a17b2067c0a90b3a02a40468fe7019e2afc27780c501aa15b4b9a8ad881ab031412291270ade2b342e7830a819f02347f384ef019e2adc1228ab50b4a05cc89685cf1565033e37c84730d1a19bc8fe932b1be622bc453881710ae219c918895309221aac13c841101aa5cbc06740d595ba547450f40cf95a6547450e40c988e61a3433788171042215c433849125a20b040b840a9815226cc10f80a90e0e031404684731fce19bc919888b111220548a5848f29da011c20880c9263e2bb2064c92f0cde179c1a8821d15b502a605487410e3a006443d40bda39e087a054c6831fce02a4389871909de434c1fb80bc81531a0c7f384ef07d61c5486683f705d641c204cc74103fa0064c43408d811a2abc04b8ab10e82026416e802d05d61a9c1338aa9149a04ac53d4099812e032c55840979fce19bc0868046811b1c1c2cd808d09de033c0468fe7012e02640228aa30daa268c06540458e0602b4326894b008a0cb437a40998e0e166a04bc08d0e0e3f9c2778aa90b362a9489685a3154d02362d08fe7154e07cc558808d154a173c1228aa8811b4b74979884f10a21b5c369881711622934555960508224dec4488a1680e3521c453914b008f5a7c34587230192087c1e593cd01ba0ad2008c0230022011c444914b00e1011e01180470026137401180110ce20b840468171043e170453487c3154a0f2c1518887042e0d02008c0a90022008c02380870ce20b8437085ad00aa138cc0788bd0f76215c45c916114f223cc04c40118046011c043980f117a1f0c3dd867105c21b842d6805509c6137c04b82770d161c8c1b58705043e0bac11d83cb04b649243a19457051e0a341c9839f03de47945258a9901260cf41a188cd0bf60d9c0088e368153008c05487ee808f008c34583cd008e1fbc8a5839c808f008c06a8047159a330c1ed4047879a1b84090967f008e041c0ec80f28243035404b8a75079a1a2cc3288b90e9e22f443a87bb0ce20b8437085c500aa11841d1948725760fec14481d503ae09241b187db105a18bc91b410787460aea079c3cd0d16619445e87bb012e19c417086e10b8a015423083a329ba0fec14486b50d6e07540eb824901e623948df40f3b0ca22ec3e986e116f25ebc92e40478326010e12280c48047008c009804301aa48fa021c02300260f34023921711821fd417087230e0e0e8c02183fa808f008c009804727ae076456f40eb860e06fa023c0f301d6011c53d40f381d6008c009868b080a03ca023c0eb0046004c391870514ca1b8cb3f8a4d060e19345518047154e4d5c079c0d501e5008e075867105c21a2c0c98107117a22e446087bb0f86215c8b087f50b6e008c09393d711f6026453d8a650e0a59fc526821f060e193412d82d315460484553412781d6008c2db810711821fd445c9161117a215c3e187bb032619c4170868b122e0264543870514e259fc52c83070c9a2aec56a821f04b60b4c090c5ef01e602d41d581be8047008c08388bd0d161f0c07585cd02422992011c107117a1a2c3e1802302430a1410f4023820e22f442b85b70d16479c26a87c301d60b84532821f04b60b4c05f964d020e22f43dd86df012e188c0c980eb0ce20b845378a6d0c0e29ac1298022820f087c34580eb07965a7c15a93d714c903ce55793d715e103ae10f80eb04ee08ec39180b50e8503ae33882e10b6205c48f993cc819329a4bbf8a6a818b02d457140978ce20b8466780c51112452c10f83cb2eca45ac10b87bd0d16096c16993cd0df61ae4bea84a12d3e025c15a40c5911202a68a5821f2eca1b8403840978c42299201ec03d15d9024656580c5012229fc56683990152025c53440c581222b3c3a08acb043e0b7406280bc8123024456540c58d4e2944002826702b6031453f40a98cda34ca04bcacf22ee4ac406540918d162b1404688570122087a04ac071117a087c42b868b01230b74bd98a92811b22f4038d69f14d1018e12393ee80970914565866f09be1a3406580af05ba5ccc3a0888b159a1d3c0f4850d290e29fc1c98a51040a4882022c0f32a364e1201ec03d15b5010e1ab989e807b011454880431846012c01e8bf305ee06a4641867508ea26f436d83a106b207ecc2c88af115a229c40b87c924620c8ca9680c903ea124c246846101d65f92022c043151a02445508277009600f4497892b012e082457c40439542011441888130096018c2fd803d03ea17dc01c82f9012209dc36d8475158213fc9fb851d0086145c24680eb063a118c497875924ce569c055808d06f10116560803d00c62a8491896bf02fa05ec17c86db0bce1bf427f87631682024449792312d7e493c2d084ff08ea012c2fd803d03e217dc01c82770db617d456784c500e2011428b8461106a205c9fb80eb2b4e1da457b87f70e92188c4a9809480e3)))) (q (q (ReplayFast.packedGroup 6 0xfc2ee90df0d9a436200bcdc90d95000600b8001010d005e01790e10bba4364000816f1b922002000c02f21c2000486c85dd007d00062be855f2192156429f802f21c200e404680170bbe434c86f808f015a000422880f321850006871819308de01340b780411b92019c84a8085002a3c84016824719f200049378651018e070c75f40ad81ce037472a406784920134020806707f22044829843901fa38d4308901a811f372431e4017808200bc8708dc9011e434c056819301623eec3138ebf002e03b4073805f20a6395425684b9104e0baa00bc08f21a605bc020802f21c202c42af90c9015a064c7dd86271d7e005c11a87651f26430a058c0ad011e434c020802f21c206dc75f90df289a58e40c78f20815b00bc8708a01033652447dd408f9b9218f429f855f2192064c04740399b9200dc01c8f211fe20ccc8bd408f808200bc87080b10f32201c3ff961f21860ff4b6c408d82de37240b2815f212a021479040418082023c04684dc811f010401790e1011e16cc009408f805e4384500819b244e3eea020c495005e4384377855f0082432475f84990452434a046c495005e43842ef85dd21a6436402082291d7d017e07380e11caa555c75f405985c60b8493e4041805e438424a84a330e24322017c113024200bc02c90d925c2037c046986916063eec85f8ceb015a059c6828ebf07e2414c12a80b501fa017c86190e30076023c0d78775008210cc80d824303ca3fc2047c2cd2ca6406a046c10d00260764017405982423724415816f0242372408b814f01fd00be0908113011a432402c98691f7633ac047802f1d7e03240af81068193077c3cc926f0209023e090805930d23eec6758b03217e044c86c816703be1e6493780ad1d7e023c16495dd20a6406c12a94f52f1502b60e2801280b302348648121022642540b280ad21b2032408d84c3038a393433094492d1a430cba990d31caa035402c837a8237023486480ad21b2032409081131a0a543c06a40ada12a059404690c90242044caf18fbb015a077c3cc926f005e3afc082d42d092a61c2017c469038a55ec017958a815b578c7dd84690242064c0cb958b015a3afa046c08d020a064c4964105820a42540918f2102be044c0ef879d1c0a438a082c08d2bc63eec0918f21020a057c01b816f0242044c67581df236e1e643cf851324de578486990e30236109c4bc82471d7e08d480d90532ca63232091c1212a1d0236090950f21b21154026812102263c8406a98691f7633aca8983130119035606a8122824f09dc11d4123a1b23c8401b81670832064ca1a833f011904862ae86ee822703bc07380e121a639542bd8ebe821b071c07f4107aa1e3c82064c45f0192518486940f39a2a14b4074d1830b3d037e22a85dd21924384031c4af09dd00d686195170092438c861854b02ba115c683806320a6115c01a843712e618343088625092a406c9f78bb701be3afa031c457006a03a403140dd81c2584475f40bba12a059401b87590ef61d343c2816f1f0e040c0918f87212a059405d848706b242fc09f8d0930a5035684a80cf8492438a065d6191d7d032622a845b2192100c86140c58bfa518a061c16f100102d612a846b01fa017a058c0ef093502b6017957a81374a3400d403f818a02d4570866d007e2a0c04d821f015a0174554824115a102b601f80b1002602b410f803f15060ddc8ea88b3018a277c57040b184ae0312043c21f018a00fc5418a6d010e02d41da808d2cf24eb456e4087810e137404d803f15060314056818b0186095c1df80b08187021c5628ad10b7600fc26e818b015a023453682812f4102b601f8b18813729b45708ae50d1600fc54180c50dc63312046c03f1506087c52a82f9018a1b5c05a8b5515c219b41de809a807f29b401f8087011a287c0628ae1016a02b457280052ec2224417083c511661fd4b5983fa807f00fc24a80c9018a02d40618ab70daa023450f8a6d15c21be4483890b2ec2087c1758b5311220b6c347922b04b65b9c6ca853b115e1184077835f06ba3434274403f81962b4405a80c3156e023450f80c515c219b4554988b08f22b94bb0867b131e00fc0e9817707be06e2065cad1018a023450f8a55074a22cc3fa88ad14da0bdc05a8b3b01862adc36a8ae10df213fc9d38adf015a2b9434e974500260b841e2971a819302d42cc80c3816a166c062808d0a0e1b1c52a80b516761c1432682f514da2b84336894b023e11fa056c08d143e0044570408d95c203140568ae501864da404640c3815a2b9457080c5011a02b45728ae10d1629b437183b923d222e43a780c500165112056ca6d15c2031405683b907be087cc028a5500165b1c56e813d15be1a7406183650c3a57c411540c38e0a0ea418380bd80ae1bd2056c0c526d2295453681e115c102a609a8bd2812f000c066408d80e22952025c045015a025c0548fe7011a1a343378af915821b548fe932b28f62bb44578a29102e012a056c045011a11cc3468fe7018603242b6857d017a02b42d880510d624baa05ec6f908e61a343378ae5159e16ac97585e30d662174433882110ae02f2064c045015261f2056c0ad010d030e054804509de02342398fe715f2031437d85b10b3637cc06180c902262b62061c473015b030c10f40459fce19bc022881b11125ccc065404baf32) (ReplayFast.packedGroup 6 0x4c03d807f2636026a053c3df070e0c3c183947100fe0534009859b0019028657c8a8b0ff229d204fc09f18ca168c630409f8b561694643408f834a0744009408d8dc629aa03acad700222872017c6e10a024d64453870f0c6618dc996402b917e011a012c02f043e017452f8a53004a294434c932d08ea292a012c03f14a6017452f808d0b9a004c04780251492062c1eb802b14b9009603a859b011e02342e6803f14a6017452f8025149605dc4d08a46811f02342e68013007e017452f8a5300ea293c2cc84ff190a29241e68a0d02ee0334507801114b5023601f8245011a023c9eb8a58811f017452f8a53007e169c91d88bb0fa6291c3718139011e0bf41e883550442087a047c05d14be294c01f85a7247622e490588bb0fa6291c09c819311b2237437185a7043e112411083550d860c0417f821319f9023601f805d14be294c2d393d714b21b7c91d88bf0ea6291c046842b0ad215b42f184d5099602fc10f84491c4e08848b486a514b5023691d88bd10ea05ac10f4075807e296c02e8a5f00ea29240478a5d011a294a047ca5b00ba297c00897f7141d01d652d805d14be023c52e8047002222e450791610d061c841c98074811f017452f8a5314b600fc046c5a703e6292a045c0470f8a52d203ac21f2562291a02ec0750e820174017c02f14b502264cb800080eb216403a9811149901d601f8a47043e01d452885ab14b6137c346808b14b2022423c8a528117087c52d88d911ba494c1ef8a4905ba03940168a5d054e05a2044c4310ede19da03ac03f00ea296c05785cf10b101d601f8075149a294c2d28a5b10b2173c3a08a5d011219b409a869d1312247452740898b9e4884524821f11b223740728a5a80eb608c02ec05d0026294c5258a5d14b619bc46c88dd00ea087c01f85a90439021e2eb81a6810b2a7c0258af480cf5684032c2eb005a087c0a2815080c71c1443b405f80f6198a026c675014d012622a80f08083067c009403b822a5482017c04b1495007e18b8d74802f05340a9850f022a1b4200ac181003e1934184806c800302b400a803f25c2017c8648467007600bc75f803f002a43640008f87002e3c8408180491b8e0104c29804d295a1fb429f85710ef21dfc9a384472fca269c937876b1006430c1fe835d1caa586420b841b011212244b680ab30621fcc9c3405f805e005486c80011f0e152c020804d802e3c840008f8730a639ea020c4d5002a436400b8f210a26145486f80e91bb100ee0178001002a43647c380412192152c24a8ebf002e3c8401d98530845010624a802f1d7e005486c80011f0e005c790810308ce12bc411974705da1e2c3bb96192a5e395201dc02f007e005486c80171e4200047c3857108aa15cc8648e7b095e5d1a017c01521b200fc01785dd21c100be01f8015005e4324970801521b200047c3854b260203dc25b8fbb002a005c79080011f0e065473d96732ea500be017803e8073122c062402f8986005497080f700cd005601c90e1005e005486980171e4200047c3803b0326040c07785df236d00ee01c90e1002a434c0008f870342019201cc039005e005486980011f0e005c790810302ae00dc01d819330a658fc06d802d09860494864877f009a109a01dc039005e00047c380171e421fb400981c1007500e6017801521a615b40008f87002e3c847dd81952bca39ec3f687790dd249bc3c880391d7e004c0e4803b825242fa01cc19501de35cc4d8809f285900d60ec803e805f144c01c4015802a3eec0008f87002e3c840818157032a00e428981250ef249bc237952f09de08dc72a84950195005600a853f00023e1c00b8f210206055cb1c84ef046e395424a802f1d7e0f4c0a0402f80023e1cc2981a12602438200ac02f260211bc00098530026070485f80150a26238c2434015a17e00047c380171e421fb41a49095002a1942017d0df01e6430c04396391caa43840008f87002e3c840818157005e00d40d090c90b4616ac01d8513024a1de493796191d7e12cc553403bac62430cb1c8e5501ce11bc34288e321c6425400b8f2100023e1c024845d049202ea01ac0e700023e1c0d0846f002e3c840818157006e0124af58e7b19b21e1428988e3212a0d843a6845d21c500be07380011f0e068423780171e42040c0ab80370a9a57ac73d878b0a26238c84a899521c5005e00b802f0f524362017c017005e430c29990de805f00bc01d8411006a033c84a90e3048608f47f8901b06722c0201dc0ef01c2434c75f84b700bd00d62b68035002e144c01780011f0e05640248e410f1600ec97096391f7654bc084819508ce5644864403b80023e1c0ac80491c821e7c01d80a103be43240c988c530a500d600b802f00023e1c0ac80491caa039c86f852f0a664364861803f25c200d47dd8109032a022c020802d00c64324ac887870f16499c72082df0155013612390e28083005c86f852f007e4b8486c802f00023e1c07e804d0a960102033c46709e101360268e55006a3eec04580011f0e065408482a90f0e1e4c0bf836b0121013601a8fbb00023e1c00b90df0a5e436429990c308b6144c0ac853f27ea0aa201ac01721be14bc01f92e10a66436472a8513005e00047c3842530a6004c0e090bf07e2414c07e80350083467c8644017802e372446840398b2e437a017cdc921c2)) (q (ReplayFast.packedGroup 6 0xdc34187210a5a087c402951d0e0214842f983130fb2017c086825128e1017e01d80070dda01641f180c707ea0fbc4aa4059806e144c01d8096806f003c8bc8be305e2001c37687010d96032c012800f007616e401b865d2a66250a01bc00f0e021b2c341803b0b2e1c84bfb8091072600dc081403980e629e201bc03b001e174c2eb80070dda1c0410f831101860f8c16e81cb0ec22532015caf700e62a22003c03b001e598c9f680e9004a0244003917917c60bc40818133043d001e01d800f006e174c24a80610326598c01293ed09e6548c9ed85b9007e1a0c13b87010a2614b400381db03ba016402f82a5052a56d43ab821f005601b41278ed31ce23a5401c8ecc805700ac3f5405f832600b415083f9057a07247da8eb90ee2579202cc49504ee0a7c1558761005a54541fc824f1c95001eb3193ed09e614b429085830b0a144ca91966311f21c042f993ed1bb602dc007882b1c564b1402f961b1d8a4c54016951d27aa259401f81db03ba02c47978ef31dca38847a2868100b2001a058d663007e07740ed87010be64fb4007868310564b1447c93152c3638ac6ed823500be3b1405b84f9056e408c0de81011bfd00deb31802527da13cca9193db001e00ec2dc803f1fa63d0c0af81dd006e02340ba91430162144c29695e522321dec22e8c3b2c3640ba058d66302ea003c270408da60e0a7c28f4061801e00ec00985d7016500ee3538025001e099c048803f00762b5c54e8a891126214c8ea80e680771a9c133874109e6165c012803f036a02bc1ab85a1043e00aeb368a79150223b4474821c803f0454bfb400f82220354046801f19e21bd4030802b0076038c0078ddb0e0208bc08880cd11f26202030c08d01c60f8a00fc03b011a038c00780cd062200ac380822f022200943678567258e1f6403093db0dda0f8c030857f003e1db40588251191a1862058c275007e08e429f86191dbe031c77c822903ba2ec4126835908c202c201dc08d01c6003c066831101aa0444012803f00561a0c0a581492a36071c2ae81c5007657fc089811b043e047447c8b5709ee1bbc38b851a823b25341fc87f082374c5437a4113abfe07ac98a801e81ab0234071800f019a009401586cf026a035408d410d87c6007a06ac0d500560234071800f0226033206ac42b001e0334046811101c60094015814b2bfe04748918311136600fc01e82b1245e22f445c8821241645841188d71021a191c25284df01aa2af208ec00f026a448c5e94111801e03342e68135011a038c012802b0d9e044408dc5630ad601840a593db2bfe0c441f186ed003d0446007808d019a1734071802b0222044e380822f19e5044621f80cd0b9a0234071802b001e1a0c380814b037a08bc1f184bd03a1038e01583ad019a044c08b83870412044407184ef016a23fc5d84117afee04540664113afee033400785cd026a044c08ac0ab0b2d044e4b58596805700ac046c20d00c221ea015c7010c9a165c0078025007e1a0c380872107260eb42f984fb011a00ac57b8a8d154204ac10f402b807e00ac53c8a910782190c531408d8b2e1a0c39083ad07262b6c5408ab505f20f0436e808d0c8900ae2d392d5199621440158a88809300fc56b8cfd15ed003e00780cc80630ebc09d82b2801f0ebc3808015001e00a6b6381850375003e007803e802b00c40148014801f003c1d7870127ae0ca40f680490dea15f436583448093598c3a0800f07c60c442e695a10d061c04376811d044a012425888730b2d0126b3186ed0b9a016a007c0b52cc61d041d795a10a7e1a0c38084ef0b2e5ea428985070afa193418883e30dea43ac189827706ca0cb432f93ad21e208ac7918ff300923f5c0b1800f0aed04365538ab1154629946e78aaa8213097c1cb86ff0d1a137c17091e70ce2222c8b087b72e824dcc1b996a308e611dc23d830506065c9439540e1959603845674107a1f2177487f4105814a2bda081caf71512220455e40ff951a079c53b40fd85fa088434a91e281ef26ac06d82c480431a24825802081e71d0409340f18e8209dc03240998e8209dc04c82e1248200b2077c67f01de58a430240ef8c3e54348f240ed87a259bc8b1887c81d30e4c9ed898c81cf571410f40e38d060eb413696b881c3004450d40df873e009203ac07515b5037602580ce81ab2b5c53985191559033e55080111429033601a801281970ebc1a240c98dca25a204dd72f0135028e35780a2818f5aec1f683f1206503160d181991d0d02f622581cd0025015e3768056817707dc02640b5846600fa058c03712a102b661785a5183502ae2898002814f0f0450940a3876a0002044c3b30111027610f85b7078629da019c9ad0065026e33684790d1a16940c884df02e25fbc25484a50bc6091c071845713b5003e422883f0f561dec00781f880db388418d8e2e80c7029c04e807b00c616042dc4063814601ec13680630136029ca6382b30e0a02ac9ea8cc7071e17cc100818500da16e2055c7430ae9028e05180a780c601ec3a1864e814701ec051409d80c601ecc3e409b80c6166a024c94908ca012203dc26d0566531c7fa80630e7e029c1c783df0e0a01ec0c1859b0cce004c0c4809d003501ee7fa82b3298e018c39f80a700f61c1405e407b9fea0acca6380630e7e029c136838f0b361cfc1ef96810422) (q (ReplayFast.packedGroup 6 0x4400180071449004600887410022008401f80af0047173c0664021800600ac0038a1a8023000c01580071436000c0038a1d007e03340088003000e1c040108a15143219340118f1f0262082a011c0070006286450a8a250096080c2e680a88043004400180070042029c6768a130b4e13fc67788510b16191cb978a170c7e22ec3e988bd0f862844371978723a21b645108143144603f410f40218006001c5088389004a0eac07540118006001c514400381e2000c0158acf14ee2b6c0038aa108ea19f457b80dd00224f5c579401180062b6c37e8187043d000e01c80030076009401f8723004600da001c723006e00fc0088723004200c40018a7280771c8c015800701c100e601f8021005600e40488ac3152629a4001c9a102ee000c12240398022082c03e803f0042001c55a81a90b4e29f4b4a80ed14cd008e01182d5151100860108039000e1d040f14039804200de00380748043013c01f80370cfa00e401d803d15ee0b84579867d08ea1bf4010825b043d00f601b85130e82165c033403b806e144c01d9045006e00ec18383ab009e19f401f80390a2600f402a806f02ee5afc426883315da013428e81ef023e0b2a01ec02b159d00ee027867d007e00dc01c802b007a01646148bf71926097c95087e50076256c64840598056013c01f8037007a19f401c851300aa2bb4393805927ae31ca02cc4150e4e19f423a84e32526123440993d722ee02b49508bec80ab19fcbc8403d8a2611d427f874125ee494c9af867f0b42162c67d885314de475401e84c907c100f69508c24807300ac01e805509fe5e7c42888bf109e205c2d38ba90072236a02ac4ff2f3e214445f85a725264894537403988ea00e4028c3c717e900e61dc872327ae0634087848d0782105401c403d89fe5e7c42888bf0b4e144c33f820324765e445774037807e013c27f8513007a169cbcf8851117e009405d838914de48ec01b8a70807b00f40788af6807b144c02880f300790146028867f000e0b843a0871d005a00648a2931502b5014633f803f009e11d427f802514ee037c0ff87cb106a213c96a86dd287207bc2ee92630c15013e01f80310a262a742cb8098809301a42ee806a80770afc0f791e48073001c5108011186900de00380ee805700dc3a0809d000e00e40158074807300dc3a0803f000e00c44518893109e214442b8cef15ee138c0854031800e00c201bc00700c900c60678a9c8057001c3a08064803f0f7c066400f814a0332003c00f007600fc00f80070076027200fcacf012a2b2a003c21f007e00ac01d800715b62b5c54a86e105ba138c3378054800f087c01f802b003e0dac0038177007614040278049125e24ac10e8aa08057003c01d85b8803f00ec00785b9001e001c0c584dd02ee00ec048821f100a007c015850119fa2f843f48a7680572b6c08c8a6a803f2a3444d8a80800f00ec00780310b7200fc01583b9000e175c01b801f01221b8439488b92416458410f83130072224c11640378076003c00385d70ba600c4082801f00b2087a003c031062601449f6800f0122001c01f8b9301d24f6c01b803b0b7209dc89d808d1e863f4c06681dd0ade57943bf876b2b4e217cb08952f01061f1a028c11700560ee401f803b001e00c42dc8007012201441ca805b0ade435c38b913680b700c4003803700560ee402882f9072a00fc0ee800f012200ec2dc827700b62b6c560850100be0c2c7e5853d1ba63cec3098fff2bc9017e01d8af715b600fc13b87170b1a3c7445a8aa12bca13543378fff2395016e1dc8051001e00ec2dc8073043d014601f803b04ee2a045468a89026229e2015c037007e00ec01880070e5a00ac0478051007e00ec02f831100b5017e0078091007e00ec2dc839b00be155c87b8f2521ce1c5c2a4854121760e5418f831515020304546405f80760c42028c311020d00ae396803100a204e410f800f012200ec2dc880500560164370872900e622ec3e993e314c1016616e803b01fd014601d800f0ba6175c39680310b721a0c380805f039500de01d800f00620c4c2dc86830e02546c0288059282600dc0e781cb0ba6017e05f8757043e0964402802b05ba41443df87c322c222f4ae293cd1519016606680310626546c02c80bd00a2017c01d80ab07c5017e01d800f0b721c0436481370cba01fcab840598076003c2eb801f07c5014601883132a3600ec007868300b2175c2e98051096a12ac157880a80a30eb401883130e02014446a84f280a300ec1d6803f000e1c5c02883110a3501661d680cd00620c4ca8d8051039d00c6018802480a300ec1f14031ab42165cb6383af2b4200ec00786830e025ea402c8365105600c428585090a4e01440de85d3057202f2018c70100b2003c415836706ca5b1c01d8031017a55842eb40318e0217ccb08803116ba323202cc3af0d065684bd496c7001e00ec2dc80cb0a6604b4a8780510ba613bc05a88ea80a300ec1f18037039e06cc0e540378076003c0438012800f001c376803700a20094ad0852f01950146007803b0b7200fc2b6805907260eb4048806100be138c03686e10d160142036c00f007616e401f987715b5017e0078091007e00ec02f4061801e01641d6803b0b7200e410f405f95ee2b5c2408a888057003c01d85b9005500e601c8aa080b300ec02c80070dda) (ReplayFast.packedGroup 6 0xf000e000c002821f00ca002c0048a77000221c404140098016000c003800900c9002e0018005006e011c45e8857043e0b74347806f00961aac271803e801301c40418000800f000c0348005843e00fc00482eb000a5b1c1538019000e09b49fc800f00260054399897f001a002c1c7400d86fa005c008800c802b0054a09401980120bac00296c7001e0f7ca0982a7002b006437a400580120bac16b8005014a0f7c01f9369001e007c039400b8032004418540058012001c9fc800f2c7e002c3998387251a00444bf800500362802002c30b000a1c1432680390036004a005c0092c7e4fe494680110081002600782dd000e1c14005801500421ccc00e80090cce5022010c0150016064c00387050532035ca5080db0a46571c1c083870d2601ec03e806d00ae012200ac00b03261c1400a863d007e004430b4015800e1ccc0058193125a00540429227251a588401f80810022509200ac02102a6055403c802680170054066800f014a0f7c01f802326d21b1c27d866d0022416400580450786536c5324023807e0294007801f804a19b4a4388af10ae05c44388a64802b004c0528072800f007c003400fa7760054066800f005e029401185070b9e5d14363869d1249008e02a803c801f2b5c015803d00462adc64085a717de003c29c88b9243a2e0a011c015019a008c57b85070d8e15f401f850715ae00f4005802900ee0584a698c16804700540668af7004a15f40168507004600f2016cad7007a18cc31b8679005a2ecc62e800b0b4e4e7c29c88a7117248c4111872480471b5c01f8ad7007a169c9078709114e452c91d8aef29a62ab200ac087007a1374001801507be2b5c052807f001600bc018870f114e48c4011817703561b1c56b803d00ba2b2c3f08aac806316d401e402f80562af200acaf709ba2b5c107803d002a002c017401589ba2b5c107803d00a20052016c655007900ae01e800b0056033401e803f0daa1c344539231014a182456b402b807a1b5438688a7229600fc01583b715ed00ae57b85a7098d008e2c7891108f23182007c00b0079001e01580230e721a84343800f005a4fe41759489006a1bdc01880f9159609dc019819309ba27043348007049e137c1f6850d00b100ce00980f727ce00ca01ac02b00460014565400f8056008c39c86a107e600ac0118acb0056008c16e80671712258c4b3866d00162e1c00789df103a216c4458035114d00c607a86f680571bbc92980230e721a8422680050ada00c4015803b008610c487480c92e15010e5f583c3273100ee9c686f08063494c01186ef000a00c401f800b193a00c46938c568057008c01587390d42494c5cd8b7f171e4f640644035a462026a011c0230e75009e01380d28003002c00040298016169c29c8077117261ea00ac00b0a7208fa006c01b001a5284b1f80628017000c1d08025006a004c10f804307be013c005801515b629ac56998752439005600183a1004a00d4009804f002a002c1c9804307be0e64049804d071e05dc0148acf15da00fc5f091c726d500a600183a1004a00d4009804f002a010c1c98399012601341c781770772170401d4015802a00a2027c39300060e84012803500260e8c02183df0732024c026838f02ee0ee410f8705143a284451486e32eaa5e0c45c8a1b12fa193450c404d806a004c00183a30742009402183df043e09b41388273143a28a40dd86991436300450a4043a6d2004417586c480774e8c01f400fa4161d3cc01816c800f3b542f08ed28007000c034803f00aa003c0308ec90086087c01e82dd007601ac052804d00b6137c23c810903ce001c02f80890049010e02a8042800f179c3358350800700fc02a8003007a02bc003802b800a1bba003c0550b9e010a001c00f00ea015402d8055007e00dc00783c105fa000c37085ad0e5222ec3e98007007a014c26f804d0de24eb41ab802b1b26085caf3804f134a087a029c3c10dc216b439488bd00a601349d6802b0bce19ac24b821e81134eb4015405385fa0f0439488bb0fa622f442b86f106ae364c9d682170056579c029804e8007015402d8055006e003c0218091007a011c45e87c301121bcc10f83e3000610340bb80bf0c31022602a8037001e0f04021819305fa024401e868b06260d5c4a28cd907c63754794832d0c9a1b2202ac03f00aa0224007866d011624ac49780e5043d022606680a50cda003c1cc89df115e1f0c42b821f05ba24f40b888f680ab29cc0078055001e022400980a5155a2b5c2d2821f07324ac412096670fce21446bb4089801e0e6407d8ad680ab2bdc03b8ad6808b28740688aa6801f00fc0228055001e2a32022c055151a2a240228a7880ab0154544866d011229ec9078a80811301540448a870dbe2a04a608a7881131a2c53c93d7012230045404087aaaa2802042c0c50171005638283a90029020e1d4802480ff027c64b87df1915000e00180a080fb000c210407580060222039c003010901be001821480db000cbb0406b8006248a034c0030e85019e0018b8a80c3000c56c405f8006289a02dc00314e901660018acc80ab000c545404f80062bc2026c003155d012e0018a9e807b000c57a403b8006249a01cc0030b3100de0018af88063000c65d402b80062baa010c0172c4201e406c40118006166a003c0a30007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37165 : (runProg 6 (evenMask 217) (s37165,get4 s37165 0) p37165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z724 := (m.upC 14 0 [10, 30, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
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
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4007 := (m.poolC true [13, 38] [2] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4219 := (m.poolC true [22, 42] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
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
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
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
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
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
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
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
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6671 := (m.poolC false [39, 63] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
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
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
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
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h16 h32 h46 h64 h78 h87 h91 h96 h102 h109 h112 h116 h120 h122 h123 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37165 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R Z7561 u46 46),(R u1 Z4 1)⟩,⟨Z895,(R (R (R Z4744 u14 14) u78 78) u112 112),Z895,Z895⟩,⟨Z1680,(R Z5494 u91 91),Z1680,Z1680⟩,⟨Z2583,(R Z6674 u46 46),Z2583,Z2583⟩⟩,⟨⟨(R u68 Z172 68),Z3803,(R (R Z7683 u46 46) u116 116),(R u68 Z172 68)⟩,⟨Z1088,(R (R (R Z4818 u14 14) u78 78) u109 109),Z1088,Z1088⟩,⟨(R u117 Z1909 117),(R Z5785 u120 120),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2786 117),(R Z6913 u46 46),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z387,(R (R Z4016 u14 14) u78 78),Z7797,Z387⟩,⟨(R u57 Z1251 57),(R Z4926 u87 87),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u57 Z2095 57),(R Z6086 u46 46),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7112,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R Z621 u14 14),Z4296,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1476,(R Z5267 u87 87),Z1476,Z1476⟩,⟨(R u124 Z2278 124),Z6453,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨Z3418,Z7251,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3684,Z7602,(R u65 Z25 65)⟩,⟨Z935,(R (R Z4762 u14 14) u78 78),Z935,Z935⟩,⟨(R Z1760 u102 102),Z5549,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R Z2665 u123 123),(R Z6747 u64 64),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u65 Z214 65),Z3861,(R Z7711 u64 64),(R u65 Z214 65)⟩,⟨Z1114,(R (R (R Z4848 u14 14) u78 78) u102 102),Z1114,Z1114⟩,⟨Z1992,(R (R Z5833 u109 109) u120 120),Z1992,Z1992⟩,⟨(R u117 Z2846 117),Z6972,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z450,(R (R (R Z4036 u14 14) u78 78) u120 120),(R (R Z7829 u46 46) u64 64),Z450⟩,⟨Z1308,(R Z5035 u109 109),Z1308,Z1308⟩,⟨Z2163,Z6158,Z2163,Z2163⟩,⟨(R Z3209 u122 122),(R Z7136 u64 64),(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u16 Z712 16),(R (R Z4486 u102 102) u112 112),(R u16 Z712 16),(R u16 Z712 16)⟩,⟨(R u32 Z1513 32),(R (R Z5309 u87 87) u120 120),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2401,(R Z6491 u64 64),Z2401,Z2401⟩,⟨Z3475,(R Z7291 u64 64),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3727,(R Z7642 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z984 4),(R (R (R (R Z4780 u14 14) u78 78) u87 87) u120 120),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1803,(R (R Z5659 u102 102) u120 120),Z1803,Z1803⟩,⟨(R u53 Z2729 53),Z6829,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z289,Z3886,(R Z7744 u46 46),Z289⟩,⟨Z1132,(R (R Z4867 u14 14) u78 78),Z1132,Z1132⟩,⟨Z2020,Z5923,Z2020,Z2020⟩,⟨(R u57 Z2927 57),(R Z7005 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z515,(R Z4094 u112 112),(R (R (R Z7851 u46 46) u64 64) u116 116),Z515⟩,⟨(R Z1338 u122 122),(R (R Z5098 u91 91) u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2191,Z6254,Z2191,Z2191⟩,⟨(R u124 Z3291 124),(R Z7170 u116 116),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z747,(R Z4596 u112 112),Z747,Z747⟩,⟨(R u32 Z1557 32),Z5381,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2417,Z6558,Z2417,Z2417⟩,⟨Z3539,(R Z7369 u64 64),Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3763,(R Z7663 u46 46),(R u4 Z155 4)⟩,⟨(R u53 Z1036 53),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1837 4),(R Z5721 u120 120),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2749 117),(R Z6877 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R (R (R Z3989 u14 14) u78 78) u91 91),(R Z7767 u64 64),(R u16 (R u4 Z339 4) 16)⟩,⟨(R u32 Z1197 32),(R (R (R (R Z4885 u14 14) u78 78) u112 112) u120 120),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2042,(R Z6014 u46 46),Z2042,Z2042⟩,⟨(R u57 Z3011 57),Z7043,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4214 u87 87),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1405 32),(R (R Z5204 u87 87) u120 120),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2233,Z6382,Z2233,Z2233⟩,⟨Z3357,(R Z7213 u116 116),Z3357,Z3357⟩⟩,⟨⟨Z811,(R Z4678 u120 120),Z811,Z811⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R Z5424 u91 91) u112 112),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u16 Z2472 16),(R Z6622 u116 116),(R u16 Z2472 16),(R u16 Z2472 16)⟩,⟨Z3591,(R Z7508 u46 46),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3644,Z7567,(R u1 Z11 1)⟩,⟨Z903,(R (R Z4749 u14 14) u78 78),Z903,Z903⟩,⟨(R u65 Z1698 65),(R Z5502 u91 91),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z6694 u46 46) u116 116),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨(R u1 Z176 1),Z3826,(R (R Z7687 u64 64) u116 116),(R u1 Z176 1)⟩,⟨Z1097,(R (R (R Z4822 u14 14) u78 78) u120 120),Z1097,Z1097⟩,⟨Z1931,(R Z5795 u109 109),Z1931,Z1931⟩,⟨(R u53 Z2807 53),Z6921,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4022 u14 14) u78 78) u112 112),(R Z7804 u46 46),(R u1 Z398 1)⟩,⟨(R u121 Z1270 121),(R (R Z4962 u91 91) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2117 121),Z6106,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7117 u64 64),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4334 u91 91),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1495,(R (R Z5278 u87 87) u112 112),Z1495,Z1495⟩,⟨Z2308,Z6458,Z2308,Z2308⟩,⟨Z3425,Z7259,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,Z7620,(R u65 Z29 65)⟩,⟨Z947,(R (R Z4767 u14 14) u78 78),Z947,Z947⟩,⟨(R Z1764 u102 102),Z5558,(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨Z2673,Z6798,Z2673,Z2673⟩⟩,⟨⟨Z228,Z3874,Z7720,Z228⟩,⟨Z1118,(R (R (R Z4852 u14 14) u78 78) u112 112),Z1118,Z1118⟩,⟨Z2001,(R Z5842 u112 112),Z2001,Z2001⟩,⟨(R Z2881 u64 64),(R Z6978 u46 46),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4044 u14 14) u78 78),(R Z7835 u116 116),(R Z465 u14 14)⟩,⟨Z1315,(R Z5047 u120 120),Z1315,Z1315⟩,⟨Z2169,Z6182,Z2169,Z2169⟩,⟨(R Z3234 u64 64),(R Z7144 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z716,(R Z4506 u102 102),Z716,Z716⟩,⟨Z1531,(R Z5333 u112 112),Z1531,Z1531⟩,⟨Z2405,Z6502,Z2405,Z2405⟩,⟨Z3493,Z7335,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3733,Z7646,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4785 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1814,(R (R (R Z5683 u102 102) u109 109) u120 120),Z1814,Z1814⟩,⟨(R u53 Z2736 53),(R Z6837 u116 116),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z306,(R (R Z3976 u14 14) u78 78),(R Z7753 u64 64),Z306⟩,⟨Z1137,(R (R Z4871 u14 14) u78 78),Z1137,Z1137⟩,⟨Z2024,Z5962,Z2024,Z2024⟩,⟨(R u121 Z2941 121),Z7010,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z526,(R Z4122 u87 87),Z526,Z526⟩,⟨Z1347,(R Z5136 u102 102),Z1347,Z1347⟩,⟨Z2197,Z6274,Z2197,Z2197⟩,⟨Z3321,Z7177,Z3321,Z3321⟩⟩,⟨⟨Z751,(R (R Z4634 u109 109) u120 120),Z751,Z751⟩,⟨(R u32 Z1561 32),(R Z5395 u109 109),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨Z2426,(R Z6568 u64 64),Z2426,Z2426⟩,⟨Z3566,(R Z7387 u64 64),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3780,Z7668,(R u68 Z160 68)⟩,⟨(R u53 Z1043 53),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),(R (R Z5734 u112 112) u120 120),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2753,(R Z6882 u64 64),Z2753,Z2753⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z3993 u14 14) u78 78),(R Z7781 u64 64),(R u4 Z346 4)⟩,⟨(R (R Z1229 u87 87) u96 96),(R (R (R Z4890 u14 14) u78 78) u120 120),(R (R Z1229 u87 87) u96 96),(R (R Z1229 u87 87) u96 96)⟩,⟨Z2052,Z6034,Z2052,Z2052⟩,⟨(R u57 Z3015 57),Z7085,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4222 u87 87) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R (R Z5218 u87 87) u91 91) u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2240 u123 123),Z6402,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3375,Z7228,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z851 65),(R Z4718 u120 120),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R Z5452 u91 91) u102 102),(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6638 u46 46),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3596,(R Z7518 u46 46),Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3651,(R Z7577 u64 64),(R u1 Z16 1)⟩,⟨Z914,(R (R (R Z4753 u14 14) u78 78) u91 91),Z914,Z914⟩,⟨Z1712,(R (R Z5525 u102 102) u112 112),Z1712,Z1712⟩,⟨Z2623,(R Z6706 u64 64),Z2623,Z2623⟩⟩,⟨⟨(R u1 Z192 1),Z3830,Z7694,(R u1 Z192 1)⟩,⟨Z1102,(R (R (R Z4839 u14 14) u78 78) u102 102),Z1102,Z1102⟩,⟨(R Z1948 u46 46),Z5806,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2817 53),Z6929,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4027 u14 14) u78 78),(R Z7810 u116 116),(R u65 Z422 65)⟩,⟨(R Z1282 u91 91),Z5007,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R Z2131 u109 109),Z6126,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R Z3183 u46 46),(R Z7124 u46 46),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4362 u91 91),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1499,(R (R Z5290 u87 87) u109 109),Z1499,Z1499⟩,⟨(R Z2320 u46 46),Z6471,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3441,(R Z7274 u46 46),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3707,(R (R Z7632 u64 64) u116 116),(R u65 Z33 65)⟩,⟨(R (R Z968 u87 87) u91 91),(R (R (R (R Z4772 u14 14) u78 78) u87 87) u102 102),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨Z1782,(R (R Z5568 u112 112) u120 120),Z1782,Z1782⟩,⟨(R Z2692 u60 60),Z6812,(R Z2692 u60 60),(R Z2692 u60 60)⟩⟩,⟨⟨(R Z254 u14 14),Z3878,(R (R Z7728 u46 46) u116 116),(R Z254 u14 14)⟩,⟨Z1122,(R (R Z4858 u14 14) u78 78),Z1122,Z1122⟩,⟨Z2009,(R (R Z5849 u112 112) u120 120),Z2009,Z2009⟩,⟨(R u57 Z2914 57),Z6986,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4048 u14 14) u78 78),(R (R Z7839 u46 46) u64 64),(R Z488 u78 78)⟩,⟨Z1320,(R (R Z5065 u87 87) u109 109),Z1320,Z1320⟩,⟨Z2177,Z6206,Z2177,Z2177⟩,⟨Z3246,Z7152,Z3246,Z3246⟩⟩,⟨⟨Z721,(R Z4528 u112 112),Z721,Z721⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5356 u102 102) u112 112),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2409,Z6522,Z2409,Z2409⟩,⟨Z3501,(R Z7342 u64 64),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3739,(R Z7650 u116 116),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z4790 u14 14) u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1822 4),(R (R Z5692 u102 102) u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2740 117),(R Z6844 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z322,(R (R (R Z3981 u14 14) u78 78) u87 87),(R Z7757 u116 116),Z322⟩,⟨Z1151,(R (R (R (R Z4876 u14 14) u78 78) u109 109) u112 112),Z1151,Z1151⟩,⟨Z2028,Z5982,Z2028,Z2028⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7023 u46 46),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R Z543 u91 91),Z4166,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨Z1363,(R (R Z5168 u109 109) u120 120),Z1363,Z1363⟩,⟨Z2212,Z6354,Z2212,Z2212⟩,⟨Z3333,Z7185,Z3333,Z3333⟩⟩,⟨⟨(R Z755 u80 80),(R (R Z4660 u112 112) u120 120),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1566,(R Z5404 u120 120),Z1566,Z1566⟩,⟨Z2447,(R Z6594 u116 116),Z2447,Z2447⟩,⟨Z3574,(R Z7395 u116 116),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3786,(R Z7674 u46 46),(R u68 Z164 68)⟩,⟨(R u117 Z1067 117),(R (R (R Z4808 u14 14) u78 78) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1871,(R Z5748 u120 120),Z1871,Z1871⟩,⟨(R u53 Z2757 53),(R Z6900 u64 64),(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4001 u14 14) u78 78) u102 102),(R Z7785 u116 116),(R u4 Z353 4)⟩,⟨(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R Z4896 u14 14) u78 78),(R (R (R Z1233 u87 87) u96 96) u120 120),(R (R (R Z1233 u87 87) u96 96) u120 120)⟩,⟨(R (R Z2078 u102 102) u112 112),Z6054,(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R Z7093 u116 116),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3100 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4234 u87 87),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1455,(R (R Z5231 u87 87) u120 120),Z1455,Z1455⟩,⟨Z2247,Z6418,Z2247,Z2247⟩,⟨Z3382,(R Z7234 u46 46),Z3382,Z3382⟩⟩,⟨⟨Z873,(R (R Z4735 u14 14) u78 78),Z873,Z873⟩,⟨(R u32 (R u16 Z1614 16) 32),(R Z5471 u91 91),(R u32 (R u16 Z1614 16) 32),(R u32 (R u16 Z1614 16) 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6654,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3615,(R Z7530 u64 64),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3677,(R Z7593 u46 46),(R u65 Z21 65)⟩,⟨Z919,(R (R Z4758 u14 14) u78 78),Z919,Z919⟩,⟨Z1735,Z5540,Z1735,Z1735⟩,⟨Z2658,Z6734,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z207 65),Z3840,Z7702,(R u65 Z207 65)⟩,⟨Z1107,(R (R (R Z4843 u14 14) u78 78) u102 102),Z1107,Z1107⟩,⟨Z1982,(R (R Z5822 u109 109) u112 112),Z1982,Z1982⟩,⟨(R u53 Z2821 53),Z6953,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4032 u14 14) u78 78),(R Z7816 u64 64),(R u65 Z430 65)⟩,⟨Z1300,(R Z5022 u112 112),Z1300,Z1300⟩,⟨(R Z2158 u46 46),Z6142,(R Z2158 u46 46),(R Z2158 u46 46)⟩,⟨Z3204,Z7131,Z3204,Z3204⟩⟩,⟨⟨(R u16 Z708 16),(R Z4406 u120 120),(R u16 Z708 16),(R u16 Z708 16)⟩,⟨(R u32 Z1504 32),(R Z5302 u87 87),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R (R (R Z2397 u78 78) u109 109) u112 112),Z6482,(R (R (R Z2397 u78 78) u109 109) u112 112),(R (R (R Z2397 u78 78) u109 109) u112 112)⟩,⟨Z3469,(R Z7282 u64 64),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3719,Z7637,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z976 4),(R (R (R (R Z4776 u14 14) u78 78) u87 87) u109 109),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1790,(R Z5583 u120 120),Z1790,Z1790⟩,⟨(R u53 Z2725 53),Z6823,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z277 u102 102),Z3882,Z7735,(R Z277 u102 102)⟩,⟨Z1126,(R (R Z4862 u14 14) u78 78),Z1126,Z1126⟩,⟨Z2013,(R Z5859 u120 120),Z2013,Z2013⟩,⟨(R u57 Z2920 57),(R Z6991 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z493,Z4080,(R (R Z7845 u46 46) u64 64),Z493⟩,⟨Z1328,(R Z5072 u87 87),Z1328,Z1328⟩,⟨(R Z2186 u122 122),(R Z6226 u116 116),(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R Z3259 u123 123),(R Z7162 u64 64),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z743,(R Z4564 u112 112),Z743,Z743⟩,⟨Z1553,(R Z5369 u120 120),Z1553,Z1553⟩,⟨Z2413,Z6542,Z2413,Z2413⟩,⟨Z3530,(R Z7358 u46 46),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3758,(R Z7656 u46 46),(R u4 Z146 4)⟩,⟨Z1023,(R (R Z4794 u14 14) u78 78),Z1023,Z1023⟩,⟨(R u4 Z1831 4),(R Z5700 u102 102),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2744 117),(R Z6852 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z332 u87 87),(R (R Z3985 u14 14) u78 78),(R Z7762 u64 64),(R Z332 u87 87)⟩,⟨(R u32 Z1184 32),(R (R (R Z4881 u14 14) u78 78) u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2033,Z5998,Z2033,Z2033⟩,⟨(R u57 Z2954 57),(R (R Z7033 u46 46) u64 64),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),(R (R Z4194 u87 87) u91 91),(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨(R u32 Z1395 32),(R Z5183 u120 120),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2219,Z6370,Z2219,Z2219⟩,⟨Z3351,Z7204,Z3351,Z3351⟩⟩,⟨⟨(R u32 (R u16 Z768 16) 32),(R Z4671 u112 112),(R u32 (R u16 Z768 16) 32),(R u32 (R u16 Z768 16) 32)⟩,⟨Z1571,(R Z5413 u120 120),Z1571,Z1571⟩,⟨(R (R Z2451 u109 109) u112 112),Z6606,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3581,Z7502,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3794,(R Z7678 u46 46),(R u68 Z168 68)⟩,⟨Z1079,(R (R (R Z4814 u14 14) u78 78) u102 102),Z1079,Z1079⟩,⟨(R u53 Z1885 53),(R (R Z5770 u112 112) u120 120),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2761 53),Z6907,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4006 u14 14) u78 78),(R Z7790 u64 64),(R u68 Z372 68)⟩,⟨(R u57 Z1242 57),(R (R Z4903 u14 14) u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R (R Z2082 u102 102) u112 112) u120 120),Z6074,(R (R (R Z2082 u102 102) u112 112) u120 120),(R (R (R Z2082 u102 102) u112 112) u120 120)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7107,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z615,(R Z4252 u87 87),Z615,Z615⟩,⟨Z1472,(R Z5259 u87 87),Z1472,Z1472⟩,⟨(R Z2267 u60 60),Z6430,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨Z3412,Z7242,Z3412,Z3412⟩⟩,⟨⟨Z885,(R (R Z4740 u14 14) u78 78),Z885,Z885⟩,⟨(R u32 (R u16 Z1623 16) 32),(R (R (R Z5484 u91 91) u109 109) u120 120),(R u32 (R u16 Z1623 16) 32),(R u32 (R u16 Z1623 16) 32)⟩,⟨Z2575,(R Z6666 u116 116),Z2575,Z2575⟩,⟨Z3621,(R Z7553 u46 46),Z3621,Z3621⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R (R Z7562 u46 46) u116 116),(R u1 Z5 1)⟩,⟨Z897,(R (R Z4745 u14 14) u78 78),Z897,Z897⟩,⟨(R u65 Z1689 65),(R (R Z5495 u91 91) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6678,Z2585,Z2585⟩⟩,⟨⟨(R u68 Z173 68),Z3806,(R (R Z7684 u46 46) u64 64),(R u68 Z173 68)⟩,⟨Z1090,(R (R (R Z4819 u14 14) u78 78) u112 112),Z1090,Z1090⟩,⟨(R u117 Z1913 117),Z5788,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2788 117),Z6914,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4018 u14 14) u78 78) u109 109),Z7800,(R u1 Z389 1)⟩,⟨(R u57 Z1253 57),(R (R Z4933 u87 87) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 Z2100 57),(R Z6094 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7114 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z637,(R Z4298 u120 120),Z637,Z637⟩,⟨Z1478,(R (R Z5273 u87 87) u120 120),Z1478,Z1478⟩,⟨(R u124 Z2282 124),Z6454,(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨Z3420,(R Z7253 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3686,(R Z7604 u64 64),(R u65 Z26 65)⟩,⟨Z938,(R (R Z4763 u14 14) u78 78),Z938,Z938⟩,⟨(R Z1761 u102 102),Z5550,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2667,Z6752,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z218 65),Z3866,Z7712,(R u65 Z218 65)⟩,⟨Z1115,(R (R Z4849 u14 14) u78 78),Z1115,Z1115⟩,⟨Z1995,(R (R Z5834 u109 109) u120 120),Z1995,Z1995⟩,⟨Z2865,Z6973,Z2865,Z2865⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4041 u14 14) u78 78),(R Z7831 u64 64),(R Z461 u14 14)⟩,⟨Z1310,(R (R Z5038 u112 112) u120 120),Z1310,Z1310⟩,⟨Z2164,(R Z6162 u116 116),Z2164,Z2164⟩,⟨Z3211,Z7139,Z3211,Z3211⟩⟩,⟨⟨(R u16 Z713 16),(R (R Z4488 u102 102) u112 112),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨(R u32 Z1515 32),(R Z5317 u91 91),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2402,(R Z6492 u64 64),Z2402,Z2402⟩,⟨Z3488,(R (R Z7292 u64 64) u116 116),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3729,Z7643,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z986 4),(R (R (R Z4782 u14 14) u78 78) u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1805,(R Z5662 u102 102),Z1805,Z1805⟩,⟨(R u53 Z2731 53),Z6830,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z301,(R (R Z3973 u14 14) u78 78),(R Z7747 u64 64),Z301⟩,⟨Z1134,(R (R (R Z4868 u14 14) u78 78) u109 109),Z1134,Z1134⟩,⟨Z2021,(R Z5947 u116 116),Z2021,Z2021⟩,⟨(R u57 Z2928 57),Z7006,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z517,(R Z4096 u112 112),(R (R Z7852 u64 64) u116 116),Z517⟩,⟨(R Z1339 u122 122),Z5105,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2194,Z6262,Z2194,Z2194⟩,⟨(R (R (R Z3314 u96 96) u112 112) u120 120),(R Z7171 u64 64),(R (R (R Z3314 u96 96) u112 112) u120 120),(R (R (R Z3314 u96 96) u112 112) u120 120)⟩⟩,⟨⟨Z748,(R Z4606 u120 120),Z748,Z748⟩,⟨(R u32 Z1558 32),Z5388,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨Z2418,(R Z6562 u116 116),Z2418,Z2418⟩,⟨Z3540,(R Z7384 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3775,(R Z7665 u116 116),(R u4 Z156 4)⟩,⟨(R u53 Z1038 53),(R (R (R (R Z4801 u14 14) u78 78) u91 91) u102 102),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1838 4),(R (R Z5725 u109 109) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2750 117),(R Z6878 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u4 Z340 4),(R (R (R Z3990 u14 14) u78 78) u91 91),(R (R Z7768 u64 64) u116 116),(R u4 Z340 4)⟩,⟨(R u32 Z1200 32),(R (R (R Z4887 u14 14) u78 78) u112 112),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2044,Z6018,Z2044,Z2044⟩,⟨(R u57 Z3012 57),Z7047,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4217 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1418 u60 60),(R Z5207 u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R Z2236 u123 123),(R Z6386 u46 46),(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3359,Z7220,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z814 1),(R Z4679 u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R Z5425 u91 91),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6626 u64 64),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3593,(R Z7511 u64 64),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,Z7568,(R u1 Z12 1)⟩,⟨Z908,(R (R Z4750 u14 14) u78 78),Z908,Z908⟩,⟨(R u65 Z1700 65),(R (R Z5504 u91 91) u120 120),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2611 u122 122),(R (R Z6698 u46 46) u64 64),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u1 Z180 1),Z3827,Z7688,(R u1 Z180 1)⟩,⟨Z1098,(R (R Z4824 u14 14) u78 78),Z1098,Z1098⟩,⟨Z1937,(R (R Z5798 u112 112) u120 120),Z1937,Z1937⟩,⟨(R u53 Z2808 53),Z6923,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4023 u14 14) u78 78) u112 112),Z7805,(R u65 Z415 65)⟩,⟨(R u121 Z1271 121),(R Z4975 u120 120),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2119 121),Z6114,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z3180 u64 64),Z7118,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z4342 u91 91) u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨Z1496,(R Z5283 u87 87),Z1496,Z1496⟩,⟨(R Z2316 u46 46),Z6462,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3427,(R Z7261 u46 46),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R Z7621 u116 116),(R u65 Z30 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R (R (R Z4768 u14 14) u78 78) u87 87),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨Z1765,(R (R Z5562 u109 109) u120 120),Z1765,Z1765⟩,⟨Z2678,Z6800,Z2678,Z2678⟩⟩,⟨⟨(R Z249 u14 14),Z3875,(R Z7721 u116 116),(R Z249 u14 14)⟩,⟨Z1119,(R (R Z4853 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2005,(R Z5845 u112 112),Z2005,Z2005⟩,⟨(R Z2883 u64 64),Z6979,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z466 u14 14),(R (R Z4045 u14 14) u78 78),(R Z7836 u64 64),(R Z466 u14 14)⟩,⟨Z1316,(R Z5052 u120 120),Z1316,Z1316⟩,⟨Z2171,Z6190,Z2171,Z2171⟩,⟨(R Z3235 u64 64),Z7145,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z717,(R Z4510 u102 102),Z717,Z717⟩,⟨Z1533,(R Z5336 u120 120),Z1533,Z1533⟩,⟨Z2406,Z6506,Z2406,Z2406⟩,⟨Z3495,Z7337,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3735,Z7647,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z999 68),(R (R (R Z4787 u14 14) u78 78) u102 102),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1815,(R (R Z5685 u102 102) u109 109),Z1815,Z1815⟩,⟨(R u117 Z2737 117),(R Z6838 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z307,(R (R Z3977 u14 14) u78 78),Z7754,Z307⟩,⟨Z1143,(R (R (R Z4872 u14 14) u78 78) u120 120),Z1143,Z1143⟩,⟨Z2025,Z5966,Z2025,Z2025⟩,⟨(R u121 Z2942 121),Z7013,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z532,(R Z4130 u91 91),Z532,Z532⟩,⟨Z1349,(R Z5137 u102 102),Z1349,Z1349⟩,⟨Z2198,(R Z6278 u46 46),Z2198,Z2198⟩,⟨Z3323,Z7179,Z3323,Z3323⟩⟩,⟨⟨(R Z752 u80 80),(R Z4648 u109 109),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨(R u32 Z1562 32),(R (R Z5399 u112 112) u120 120),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2444,Z6570,Z2444,Z2444⟩,⟨Z3568,(R Z7392 u46 46),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3782,(R Z7669 u46 46),(R u68 Z161 68)⟩,⟨(R u117 Z1056 117),(R (R (R (R Z4805 u14 14) u78 78) u91 91) u109 109),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),(R Z5737 u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2754 53),Z6885,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z3994 u14 14) u78 78),Z7782,(R u4 Z347 4)⟩,⟨(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R Z4892 u14 14) u78 78),(R (R (R Z1230 u87 87) u96 96) u120 120),(R (R (R Z1230 u87 87) u96 96) u120 120)⟩,⟨Z2053,Z6038,Z2053,Z2053⟩,⟨(R Z3024 u60 60),Z7086,(R Z3024 u60 60),(R Z3024 u60 60)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4226 u87 87) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1447,(R (R Z5220 u87 87) u91 91),Z1447,Z1447⟩,⟨(R Z2241 u123 123),Z6406,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3376,Z7229,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z854 65),Z4730,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u32 Z1607 32),(R (R Z5460 u91 91) u120 120),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6642,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3603,Z7522,Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3671,Z7579,(R u1 Z17 1)⟩,⟨Z915,(R (R Z4754 u14 14) u78 78),Z915,Z915⟩,⟨Z1723,(R (R Z5528 u102 102) u120 120),Z1723,Z1723⟩,⟨Z2634,(R (R Z6710 u64 64) u116 116),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z193 1),Z3833,(R Z7695 u116 116),(R u1 Z193 1)⟩,⟨Z1103,(R (R (R Z4840 u14 14) u78 78) u102 102),Z1103,Z1103⟩,⟨(R Z1949 u46 46),(R Z5813 u120 120),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2818 53),(R Z6930 u116 116),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4028 u14 14) u78 78),(R Z7812 u46 46),(R u65 Z424 65)⟩,⟨Z1288,(R Z5008 u120 120),Z1288,Z1288⟩,⟨Z2136,Z6130,Z2136,Z2136⟩,⟨Z3198,(R Z7126 u116 116),Z3198,Z3198⟩⟩,⟨⟨Z705,(R Z4367 u91 91),Z705,Z705⟩,⟨Z1500,(R (R (R Z5294 u87 87) u112 112) u120 120),Z1500,Z1500⟩,⟨Z2321,Z6474,Z2321,Z2321⟩,⟨Z3443,Z7275,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,Z7633,(R u65 Z34 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R (R (R Z4773 u14 14) u78 78) u87 87),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨Z1787,(R Z5570 u112 112),Z1787,Z1787⟩,⟨(R u53 Z2721 53),Z6818,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z257,Z3879,(R (R Z7729 u46 46) u64 64),Z257⟩,⟨Z1123,(R (R Z4859 u14 14) u78 78),Z1123,Z1123⟩,⟨Z2010,Z5855,Z2010,Z2010⟩,⟨(R u57 Z2916 57),(R Z6988 u46 46),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z490,(R Z4054 u87 87),(R Z7841 u64 64),Z490⟩,⟨Z1322,(R (R Z5066 u87 87) u112 112),Z1322,Z1322⟩,⟨Z2180,Z6210,Z2180,Z2180⟩,⟨Z3247,(R Z7159 u46 46),Z3247,Z3247⟩⟩,⟨⟨Z723,(R Z4538 u120 120),Z723,Z723⟩,⟨(R (R Z1549 u78 78) u96 96),(R (R Z5359 u102 102) u120 120),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2410,(R Z6526 u116 116),Z2410,Z2410⟩,⟨Z3505,Z7347,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3741,(R Z7651 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1010 68),(R (R (R Z4791 u14 14) u78 78) u109 109),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1825 4),(R Z5693 u102 102),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2741 117),Z6845,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R Z328 u87 87),(R (R (R Z3982 u14 14) u78 78) u87 87),(R Z7758 u64 64),(R Z328 u87 87)⟩,⟨Z1153,(R (R (R Z4877 u14 14) u78 78) u109 109),Z1153,Z1153⟩,⟨Z2029,Z5986,Z2029,Z2029⟩,⟨(R u57 Z2951 57),(R Z7026 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z544 u91 91),(R Z4174 u120 120),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1364,(R (R Z5174 u112 112) u120 120),Z1364,Z1364⟩,⟨Z2215,Z6358,Z2215,Z2215⟩,⟨Z3337,(R Z7186 u116 116),Z3337,Z3337⟩⟩,⟨⟨(R Z756 u80 80),(R Z4666 u112 112),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1567,Z5407,Z1567,Z1567⟩,⟨(R (R Z2448 u109 109) u112 112),(R Z6598 u64 64),(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3575,(R Z7396 u64 64),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3787,Z7675,(R u68 Z165 68)⟩,⟨(R u117 Z1069 117),(R (R (R (R Z4809 u14 14) u78 78) u91 91) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1874 53),(R Z5749 u120 120),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),Z6901,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z361 68),(R (R (R Z4003 u14 14) u78 78) u102 102),(R Z7786 u64 64),(R u68 Z361 68)⟩,⟨(R (R Z1234 u96 96) u120 120),(R (R Z4897 u14 14) u78 78),(R (R Z1234 u96 96) u120 120),(R (R Z1234 u96 96) u120 120)⟩,⟨(R (R Z2079 u102 102) u120 120),Z6058,(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨(R u124 (R (R Z3101 u122 122) u123 123) 124),(R Z7094 u64 64),(R u124 (R (R Z3101 u122 122) u123 123) 124),(R u124 (R (R Z3101 u122 122) u123 123) 124)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4238 u87 87) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1469,(R Z5234 u87 87),Z1469,Z1469⟩,⟨Z2253,Z6422,Z2253,Z2253⟩,⟨Z3384,Z7235,Z3384,Z3384⟩⟩,⟨⟨Z877,(R (R (R Z4736 u14 14) u78 78) u91 91),Z877,Z877⟩,⟨(R u32 Z1617 32),(R Z5472 u91 91),(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6657 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3617,Z7533,Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3680,(R Z7596 u64 64),(R u65 Z22 65)⟩,⟨Z922,(R (R Z4759 u14 14) u78 78),Z922,Z922⟩,⟨Z1736,Z5541,Z1736,Z1736⟩,⟨(R (R Z2660 u116 116) u123 123),Z6736,(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z208 65),Z3841,(R Z7703 u116 116),(R u65 Z208 65)⟩,⟨Z1108,(R (R (R Z4844 u14 14) u78 78) u102 102),Z1108,Z1108⟩,⟨Z1984,(R Z5826 u109 109),Z1984,Z1984⟩,⟨(R u53 Z2822 53),(R Z6957 u116 116),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4033 u14 14) u78 78) u120 120),(R Z7821 u116 116),(R u65 Z431 65)⟩,⟨Z1302,Z5028,Z1302,Z1302⟩,⟨(R Z2159 u46 46),Z6146,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R Z3205 u122 122),(R Z7133 u46 46),(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R u16 Z709 16),(R Z4408 u120 120),(R u16 Z709 16),(R u16 Z709 16)⟩,⟨Z1505,(R (R Z5303 u87 87) u120 120),Z1505,Z1505⟩,⟨(R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112),(R Z6486 u116 116),(R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112),(R (R (R (R Z2398 u78 78) u102 102) u109 109) u112 112)⟩,⟨Z3470,(R Z7287 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3722,(R Z7639 u46 46),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z978 4),(R (R (R (R Z4777 u14 14) u78 78) u87 87) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1796,Z5586,Z1796,Z1796⟩,⟨(R u53 Z2726 53),Z6824,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z279 u78 78) u102 102),Z3883,Z7738,(R (R Z279 u78 78) u102 102)⟩,⟨Z1127,(R (R Z4863 u14 14) u78 78),Z1127,Z1127⟩,⟨Z2014,(R Z5864 u120 120),Z2014,Z2014⟩,⟨(R u57 Z2921 57),Z6995,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z503,Z4086,(R Z7847 u64 64),Z503⟩,⟨Z1331,(R Z5081 u112 112),Z1331,Z1331⟩,⟨(R Z2187 u122 122),Z6238,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R Z3260 u123 123),(R Z7167 u46 46),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z744,(R Z4574 u120 120),Z744,Z744⟩,⟨(R u32 Z1554 32),Z5371,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2414,Z6546,Z2414,Z2414⟩,⟨Z3531,(R Z7361 u64 64),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3759,Z7657,(R u4 Z152 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z4795 u14 14) u78 78) u120 120),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1833 4),(R Z5701 u102 102),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2745 117),(R Z6870 u46 46),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z333 u87 87),(R (R Z3986 u14 14) u78 78),(R Z7763 u46 46),(R Z333 u87 87)⟩,⟨Z1186,(R (R (R Z4882 u14 14) u78 78) u109 109),Z1186,Z1186⟩,⟨Z2035,Z6002,Z2035,Z2035⟩,⟨(R u57 Z2955 57),(R Z7035 u64 64),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4198 u87 87),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1396,Z5186,Z1396,Z1396⟩,⟨Z2220,Z6374,Z2220,Z2220⟩,⟨Z3352,Z7206,Z3352,Z3352⟩⟩,⟨⟨(R u32 (R u16 Z777 16) 32),(R Z4672 u112 112),(R u32 (R u16 Z777 16) 32),(R u32 (R u16 Z777 16) 32)⟩,⟨Z1572,(R Z5414 u120 120),Z1572,Z1572⟩,⟨Z2459,Z6610,Z2459,Z2459⟩,⟨Z3585,Z7503,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3797,Z7679,(R u68 Z169 68)⟩,⟨Z1081,(R (R Z4815 u14 14) u78 78),Z1081,Z1081⟩,⟨(R u53 Z1887 53),(R Z5779 u120 120),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2762 53),Z6908,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4007 u14 14) u78 78),(R Z7791 u46 46),(R u68 Z373 68)⟩,⟨(R u57 Z1244 57),Z4907,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2083,Z6077,Z2083,Z2083⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7108,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z618,(R Z4256 u91 91),Z618,Z618⟩,⟨Z1473,(R (R Z5260 u87 87) u109 109),Z1473,Z1473⟩,⟨(R Z2268 u60 60),(R Z6442 u116 116),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨Z3413,(R Z7244 u46 46),Z3413,Z3413⟩⟩,⟨⟨Z887,(R (R Z4741 u14 14) u78 78),Z887,Z887⟩,⟨(R (R u32 Z1628 32) u64 64),(R (R Z5486 u91 91) u109 109),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2576,(R Z6669 u64 64),Z2576,Z2576⟩,⟨Z3629,Z7554,Z3629,Z3629⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R (R Z7563 u46 46) u64 64),(R u1 Z8 1)⟩,⟨Z899,(R (R Z4746 u14 14) u78 78),Z899,Z899⟩,⟨(R u65 Z1692 65),(R Z5498 u91 91),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z6682 u116 116),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨(R u68 Z174 68),Z3808,(R Z7685 u116 116),(R u68 Z174 68)⟩,⟨Z1093,(R (R Z4820 u14 14) u78 78),Z1093,Z1093⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5789 u109 109) u112 112),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6916 u64 64),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4020 u14 14) u78 78) u109 109),(R Z7801 u116 116),(R u1 Z392 1)⟩,⟨(R u57 Z1254 57),(R Z4936 u87 87),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2102 57),(R Z6098 u64 64),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7115,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z639,(R Z4314 u91 91),Z639,Z639⟩,⟨Z1479,(R Z5275 u87 87),Z1479,Z1479⟩,⟨(R u124 Z2284 124),Z6455,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨Z3422,Z7254,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3688,Z7606,(R u65 Z27 65)⟩,⟨Z940,(R (R (R Z4764 u14 14) u78 78) u120 120),Z940,Z940⟩,⟨Z1762,Z5553,Z1762,Z1762⟩,⟨Z2670,Z6767,Z2670,Z2670⟩⟩,⟨⟨(R u65 Z219 65),Z3868,(R Z7714 u46 46),(R u65 Z219 65)⟩,⟨Z1116,(R (R Z4850 u14 14) u78 78),Z1116,Z1116⟩,⟨Z1998,(R (R Z5839 u112 112) u120 120),Z1998,Z1998⟩,⟨Z2878,Z6976,Z2878,Z2878⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4042 u14 14) u78 78),(R (R Z7832 u64 64) u116 116),(R Z462 u14 14)⟩,⟨Z1311,(R Z5041 u112 112),Z1311,Z1311⟩,⟨Z2166,Z6170,Z2166,Z2166⟩,⟨(R Z3232 u64 64),Z7142,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u16 Z714 16),(R Z4490 u102 102),(R u16 Z714 16),(R u16 Z714 16)⟩,⟨Z1518,(R Z5318 u91 91),Z1518,Z1518⟩,⟨Z2403,Z6494,Z2403,Z2403⟩,⟨Z3489,Z7333,Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z88,Z3730,Z7644,Z88⟩,⟨(R u4 Z987 4),(R (R (R Z4783 u14 14) u78 78) u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1808,(R (R Z5668 u102 102) u120 120),Z1808,Z1808⟩,⟨(R u53 Z2732 53),Z6833,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z302,(R (R Z3974 u14 14) u78 78),Z7748,Z302⟩,⟨Z1135,(R (R (R Z4869 u14 14) u78 78) u112 112),Z1135,Z1135⟩,⟨Z2022,Z5954,Z2022,Z2022⟩,⟨(R u57 Z2929 57),(R Z7008 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z518,(R Z4106 u120 120),Z518,Z518⟩,⟨(R Z1340 u122 122),(R Z5108 u112 112),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2195,Z6266,Z2195,Z2195⟩,⟨Z3317,(R (R Z7172 u64 64) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z749,(R (R Z4622 u109 109) u112 112),Z749,Z749⟩,⟨(R u32 Z1559 32),Z5389,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨Z2420,(R Z6566 u64 64),Z2420,Z2420⟩,⟨Z3543,Z7385,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3776,(R Z7666 u64 64),(R u4 Z157 4)⟩,⟨(R u53 Z1039 53),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u68 Z1848 68),(R (R Z5728 u109 109) u120 120),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2751 117),(R (R Z6879 u46 46) u116 116),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z341 4),(R (R (R Z3991 u14 14) u78 78) u91 91),Z7776,(R u4 Z341 4)⟩,⟨(R u32 Z1202 32),(R (R (R Z4888 u14 14) u78 78) u112 112),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2047,(R Z6022 u116 116),Z2047,Z2047⟩,⟨(R u57 Z3013 57),(R Z7067 u64 64),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),(R Z4218 u87 87),(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u124 Z1435 124),(R (R Z5208 u87 87) u91 91),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2238 u123 123),(R Z6394 u116 116),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3372,Z7221,Z3372,Z3372⟩⟩,⟨⟨(R u65 Z840 65),Z4686,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1602 u91 91) u96 96),(R (R Z5427 u91 91) u120 120),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2507,Z6630,Z2507,Z2507⟩,⟨Z3594,Z7513,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R Z7574 u46 46),(R u1 Z14 1)⟩,⟨Z911,(R (R (R Z4751 u14 14) u78 78) u87 87),Z911,Z911⟩,⟨(R u65 Z1703 65),(R (R Z5505 u91 91) u120 120),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,(R (R Z6700 u46 46) u64 64),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z181 1),Z3828,Z7691,(R u1 Z181 1)⟩,⟨Z1099,(R (R Z4825 u14 14) u78 78),Z1099,Z1099⟩,⟨(R Z1945 u46 46),(R Z5801 u112 112),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2809 53),Z6926,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4024 u14 14) u78 78) u112 112),(R Z7806 u116 116),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),Z4977,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),Z6118,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3181 u46 46) u64 64),Z7119,(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R Z4346 u91 91),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨Z1497,(R (R (R Z5285 u87 87) u109 109) u112 112),Z1497,Z1497⟩,⟨(R Z2318 u46 46),Z6469,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3428,Z7262,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R Z7622 u64 64),(R u65 Z31 65)⟩,⟨(R Z966 u87 87),(R (R (R (R Z4769 u14 14) u78 78) u87 87) u91 91),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1770,(R Z5564 u109 109),Z1770,Z1770⟩,⟨Z2679,(R Z6804 u116 116),Z2679,Z2679⟩⟩,⟨⟨(R Z250 u14 14),Z3876,(R Z7722 u64 64),(R Z250 u14 14)⟩,⟨Z1120,(R (R (R Z4855 u14 14) u78 78) u120 120),Z1120,Z1120⟩,⟨Z2007,(R Z5846 u112 112),Z2007,Z2007⟩,⟨(R Z2884 u64 64),(R Z6981 u64 64),(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨Z476,(R (R Z4046 u14 14) u78 78),(R Z7837 u46 46),Z476⟩,⟨Z1317,(R Z5053 u120 120),Z1317,Z1317⟩,⟨Z2173,Z6194,Z2173,Z2173⟩,⟨Z3237,Z7146,Z3237,Z3237⟩⟩,⟨⟨Z718,(R Z4524 u109 109),Z718,Z718⟩,⟨Z1535,Z5339,Z1535,Z1535⟩,⟨Z2407,Z6510,Z2407,Z2407⟩,⟨Z3498,(R Z7339 u46 46),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3737,(R Z7648 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4788 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1816,(R (R Z5687 u102 102) u112 112),Z1816,Z1816⟩,⟨(R u117 Z2738 117),Z6839,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z309,(R (R Z3978 u14 14) u78 78),(R Z7755 u46 46),Z309⟩,⟨Z1146,(R (R Z4874 u14 14) u78 78),Z1146,Z1146⟩,⟨Z2026,Z5974,Z2026,Z2026⟩,⟨(R u121 Z2943 121),(R Z7015 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z540 u91 91),Z4134,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1358,(R Z5144 u120 120),Z1358,Z1358⟩,⟨Z2207,(R Z6286 u116 116),Z2207,Z2207⟩,⟨Z3327,Z7182,Z3327,Z3327⟩⟩,⟨⟨(R Z753 u80 80),(R Z4656 u112 112),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u32 Z1563 32),(R Z5401 u112 112),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨Z2445,Z6578,Z2445,Z2445⟩,⟨Z3570,(R (R Z7393 u46 46) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3783,(R Z7672 u64 64),(R u68 Z162 68)⟩,⟨(R u117 Z1058 117),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),(R Z5739 u120 120),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2755 53),Z6895,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R (R Z3995 u14 14) u78 78),(R Z7783 u46 46),(R u16 (R u4 Z351 4) 16)⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z4893 u14 14) u78 78),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2055,Z6046,Z2055,Z2055⟩,⟨(R u124 Z3097 124),Z7087,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4228 u87 87) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1450,(R (R Z5221 u87 87) u91 91),Z1450,Z1450⟩,⟨Z2242,Z6410,Z2242,Z2242⟩,⟨Z3378,Z7230,Z3378,Z3378⟩⟩,⟨⟨Z859,(R (R Z4733 u14 14) u78 78),Z859,Z859⟩,⟨(R u32 (R u16 Z1609 16) 32),(R Z5463 u91 91),(R u32 (R u16 Z1609 16) 32),(R u32 (R u16 Z1609 16) 32)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6646 u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3613,Z7525,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3672,Z7582,(R u1 Z18 1)⟩,⟨Z916,(R (R (R Z4756 u14 14) u78 78) u102 102),Z916,Z916⟩,⟨Z1729,(R Z5535 u112 112),Z1729,Z1729⟩,⟨Z2635,Z6719,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z202 65),Z3835,(R Z7696 u64 64),(R u65 Z202 65)⟩,⟨Z1104,(R (R (R (R Z4841 u14 14) u78 78) u102 102) u109 109),Z1104,Z1104⟩,⟨Z1977,(R (R Z5817 u109 109) u112 112),Z1977,Z1977⟩,⟨(R u53 Z2819 53),(R Z6931 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4030 u14 14) u78 78),(R (R Z7813 u46 46) u116 116),(R u65 Z427 65)⟩,⟨Z1294,(R Z5017 u120 120),Z1294,Z1294⟩,⟨Z2151,Z6134,Z2151,Z2151⟩,⟨Z3199,(R Z7127 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u16 Z706 16),(R Z4396 u112 112),(R u16 Z706 16),(R u16 Z706 16)⟩,⟨(R u32 Z1501 32),(R (R Z5296 u87 87) u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R (R (R Z2395 u102 102) u109 109) u112 112),(R Z6477 u46 46),(R (R (R Z2395 u102 102) u109 109) u112 112),(R (R (R Z2395 u102 102) u109 109) u112 112)⟩,⟨Z3445,(R Z7279 u46 46),Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3712,Z7634,(R u4 (R u1 Z36 1) 4)⟩,⟨Z970,(R (R (R Z4774 u14 14) u78 78) u87 87),Z970,Z970⟩,⟨Z1788,(R Z5573 u120 120),Z1788,Z1788⟩,⟨(R u53 Z2722 53),Z6819,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3880,(R Z7730 u116 116),(R Z275 u78 78)⟩,⟨Z1124,(R (R (R Z4860 u14 14) u78 78) u109 109),Z1124,Z1124⟩,⟨Z2011,Z5856,Z2011,Z2011⟩,⟨(R u57 Z2917 57),Z6989,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4062 u91 91),(R (R Z7842 u64 64) u116 116),(R Z491 u78 78)⟩,⟨Z1325,(R (R Z5069 u87 87) u120 120),Z1325,Z1325⟩,⟨(R Z2183 u122 122),Z6214,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨Z3257,Z7160,Z3257,Z3257⟩⟩,⟨⟨Z724,Z4546,Z724,Z724⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5362 u102 102),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2411,Z6534,Z2411,Z2411⟩,⟨Z3527,(R Z7352 u64 64),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3750,Z7652,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1827 4),(R Z5696 u102 102),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2742 117),(R Z6847 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z329,(R (R (R Z3983 u14 14) u78 78) u87 87),(R Z7759 u46 46),Z329⟩,⟨Z1154,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1154,Z1154⟩,⟨Z2030,Z5990,Z2030,Z2030⟩,⟨(R u57 Z2952 57),(R Z7030 u64 64),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z545 u91 91),Z4182,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1367,(R Z5176 u112 112),Z1367,Z1367⟩,⟨Z2216,Z6362,Z2216,Z2216⟩,⟨Z3339,(R Z7187 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u32 (R u16 Z764 16) 32),(R Z4668 u112 112),(R u32 (R u16 Z764 16) 32),(R u32 (R u16 Z764 16) 32)⟩,⟨Z1568,Z5410,Z1568,Z1568⟩,⟨(R (R Z2449 u109 109) u112 112),(R Z6600 u64 64),(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3577,(R (R Z7397 u64 64) u116 116),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3789,(R Z7676 u116 116),(R u68 Z166 68)⟩,⟨(R Z1070 u87 87),(R (R (R Z4811 u14 14) u78 78) u91 91),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨(R u53 Z1879 53),(R (R Z5764 u109 109) u120 120),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),Z6905,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z4004 u14 14) u78 78) u102 102),(R Z7787 u46 46),(R u68 Z366 68)⟩,⟨Z1235,(R (R (R Z4899 u14 14) u78 78) u120 120),Z1235,Z1235⟩,⟨(R (R (R Z2080 u102 102) u112 112) u120 120),Z6062,(R (R (R Z2080 u102 102) u112 112) u120 120),(R (R (R Z2080 u102 102) u112 112) u120 120)⟩,⟨(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),Z7097,(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3102 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4246 u87 87),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1470,(R (R (R Z5251 u87 87) u102 102) u112 112),Z1470,Z1470⟩,⟨Z2264,Z6425,Z2264,Z2264⟩,⟨Z3385,(R Z7236 u116 116),Z3385,Z3385⟩⟩,⟨⟨Z879,(R (R Z4737 u14 14) u78 78),Z879,Z879⟩,⟨(R u32 (R u16 Z1618 16) 32),(R (R Z5477 u91 91) u120 120),(R u32 (R u16 Z1618 16) 32),(R u32 (R u16 Z1618 16) 32)⟩,⟨Z2560,(R Z6658 u46 46),Z2560,Z2560⟩,⟨Z3619,Z7540,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3682,Z7599,(R u65 Z23 65)⟩,⟨Z928,(R (R (R Z4760 u14 14) u78 78) u109 109),Z928,Z928⟩,⟨Z1738,Z5545,Z1738,Z1738⟩,⟨(R (R Z2661 u116 116) u123 123),Z6740,(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z212 65),Z3854,(R Z7704 u64 64),(R u65 Z212 65)⟩,⟨Z1110,(R (R (R (R Z4845 u14 14) u78 78) u102 102) u120 120),Z1110,Z1110⟩,⟨Z1985,(R (R Z5828 u109 109) u120 120),Z1985,Z1985⟩,⟨(R u117 Z2843 117),Z6965,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z436,(R (R (R Z4034 u14 14) u78 78) u120 120),(R Z7822 u64 64),Z436⟩,⟨Z1305,(R (R Z5029 u109 109) u112 112),Z1305,Z1305⟩,⟨(R Z2161 u46 46),Z6150,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R Z3206 u122 122),Z7134,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R u16 Z710 16),Z4414,(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1507,(R Z5305 u87 87),Z1507,Z1507⟩,⟨(R (R (R Z2399 u78 78) u102 102) u109 109),(R Z6489 u64 64),(R (R (R Z2399 u78 78) u102 102) u109 109),(R (R (R Z2399 u78 78) u102 102) u109 109)⟩,⟨Z3471,(R (R Z7289 u46 46) u64 64),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3725,Z7640,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z980 4),(R (R (R Z4778 u14 14) u78 78) u87 87),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1797,(R (R Z5656 u102 102) u112 112),Z1797,Z1797⟩,⟨(R u53 Z2727 53),(R Z6825 u46 46),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R (R Z280 u78 78) u102 102),Z3884,(R Z7739 u116 116),(R (R Z280 u78 78) u102 102)⟩,⟨Z1128,(R (R (R Z4864 u14 14) u78 78) u120 120),Z1128,Z1128⟩,⟨Z2016,Z5868,Z2016,Z2016⟩,⟨(R u57 Z2922 57),Z6998,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z512,(R Z4090 u109 109),(R (R Z7849 u46 46) u116 116),Z512⟩,⟨(R Z1336 u122 122),Z5087,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R Z2188 u122 122),Z6242,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨Z3261,(R (R Z7168 u46 46) u116 116),Z3261,Z3261⟩⟩,⟨⟨Z745,Z4587,Z745,Z745⟩,⟨(R u32 Z1555 32),Z5372,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2415,Z6550,Z2415,Z2415⟩,⟨Z3536,Z7364,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3761,(R Z7659 u64 64),(R u4 Z153 4)⟩,⟨(R u53 Z1030 53),(R (R Z4797 u14 14) u78 78),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1834 4),(R (R Z5704 u102 102) u120 120),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2747 117),(R Z6873 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z334,(R (R Z3987 u14 14) u78 78),(R (R Z7764 u46 46) u116 116),Z334⟩,⟨(R u32 Z1191 32),(R (R (R Z4883 u14 14) u78 78) u112 112),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2036,Z6006,Z2036,Z2036⟩,⟨(R u57 Z2956 57),Z7037,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4206 u87 87) u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1399 32),(R Z5188 u120 120),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2222,Z6377,Z2222,Z2222⟩,⟨Z3353,Z7209,Z3353,Z3353⟩⟩,⟨⟨(R u32 (R u16 Z778 16) 32),Z4674,(R u32 (R u16 Z778 16) 32),(R u32 (R u16 Z778 16) 32)⟩,⟨Z1573,Z5417,Z1573,Z1573⟩,⟨(R u16 Z2461 16),(R Z6614 u46 46),(R u16 Z2461 16),(R u16 Z2461 16)⟩,⟨Z3586,Z7504,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3799,(R Z7681 u64 64),(R u68 Z170 68)⟩,⟨Z1084,(R (R Z4816 u14 14) u78 78),Z1084,Z1084⟩,⟨(R u53 Z1888 53),Z5781,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2763 53),Z6910,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4008 u14 14) u78 78),(R (R Z7793 u46 46) u64 64),(R u68 Z379 68)⟩,⟨(R u57 Z1248 57),Z4919,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2086 57),Z6078,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7109,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z619,Z4290,Z619,Z619⟩,⟨Z1474,(R (R Z5261 u87 87) u112 112),Z1474,Z1474⟩,⟨(R u124 Z2271 124),(R Z6446 u64 64),(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨Z3415,Z7245,Z3415,Z3415⟩⟩,⟨⟨Z888,(R (R Z4742 u14 14) u78 78),Z888,Z888⟩,⟨Z1659,(R (R (R Z5490 u91 91) u112 112) u120 120),Z1659,Z1659⟩,⟨Z2581,(R Z6670 u64 64),Z2581,Z2581⟩,⟨Z3632,(R Z7555 u116 116),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3642,(R Z7565 u64 64),(R u1 Z9 1)⟩,⟨Z901,(R (R (R Z4747 u14 14) u78 78) u120 120),Z901,Z901⟩,⟨(R u65 Z1694 65),(R Z5501 u91 91),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6690 u46 46),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z175,Z3823,(R Z7686 u64 64),Z175⟩,⟨Z1096,(R (R Z4821 u14 14) u78 78),Z1096,Z1096⟩,⟨Z1928,(R (R Z5792 u109 109) u120 120),Z1928,Z1928⟩,⟨Z2806,Z6920,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4021 u14 14) u78 78) u112 112),Z7803,(R u1 Z396 1)⟩,⟨(R u121 Z1268 121),Z4946,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2112 121),(R Z6100 u64 64),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3158,(R Z7116 u116 116),Z3158,Z3158⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4322 u91 91) u102 102),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1485,(R (R Z5277 u87 87) u109 109),Z1485,Z1485⟩,⟨(R Z2290 u112 112),Z6456,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨Z3424,(R Z7256 u64 64),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R Z7619 u46 46),(R u65 Z28 65)⟩,⟨Z941,(R (R Z4766 u14 14) u78 78),Z941,Z941⟩,⟨(R Z1763 u102 102),Z5557,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2672,Z6794,Z2672,Z2672⟩⟩,⟨⟨Z225,Z3873,(R Z7719 u46 46),Z225⟩,⟨Z1117,(R (R (R Z4851 u14 14) u78 78) u109 109),Z1117,Z1117⟩,⟨Z2000,(R Z5841 u112 112),Z2000,Z2000⟩,⟨(R Z2880 u64 64),Z6977,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z464,(R (R Z4043 u14 14) u78 78),(R Z7833 u46 46),Z464⟩,⟨Z1312,Z5042,Z1312,Z1312⟩,⟨Z2167,Z6178,Z2167,Z2167⟩,⟨(R Z3233 u64 64),(R Z7143 u116 116),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 Z715 16),(R (R Z4498 u102 102) u120 120),(R u16 Z715 16),(R u16 Z715 16)⟩,⟨(R Z1525 u14 14),(R (R Z5323 u91 91) u120 120),(R Z1525 u14 14),(R Z1525 u14 14)⟩,⟨Z2404,Z6498,Z2404,Z2404⟩,⟨Z3491,Z7334,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3732,Z7645,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u4 Z989 4),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1813,(R Z5670 u102 102),Z1813,Z1813⟩,⟨(R u53 Z2735 53),(R Z6835 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z303,(R (R Z3975 u14 14) u78 78),(R Z7750 u46 46),Z303⟩,⟨Z1136,(R (R Z4870 u14 14) u78 78),Z1136,Z1136⟩,⟨Z2023,Z5958,Z2023,Z2023⟩,⟨(R u121 Z2939 121),Z7009,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z523,Z4114,Z523,Z523⟩,⟨Z1346,(R Z5111 u120 120),Z1346,Z1346⟩,⟨Z2196,Z6270,Z2196,Z2196⟩,⟨Z3319,Z7176,Z3319,Z3319⟩⟩,⟨⟨Z750,(R (R Z4624 u109 109) u112 112),Z750,Z750⟩,⟨(R u32 Z1560 32),(R (R Z5393 u109 109) u120 120),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨Z2421,(R Z6567 u64 64),Z2421,Z2421⟩,⟨Z3550,(R Z7386 u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3778,Z7667,(R u4 Z158 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z4803 u14 14) u78 78) u91 91),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1851 68),(R Z5732 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2752 117),(R (R Z6880 u46 46) u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R (R (R Z3992 u14 14) u78 78) u91 91),Z7779,(R u16 (R u4 Z345 4) 16)⟩,⟨Z1205,(R (R Z4889 u14 14) u78 78),Z1205,Z1205⟩,⟨Z2050,Z6030,Z2050,Z2050⟩,⟨(R u57 Z3014 57),Z7083,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),(R Z4219 u87 87),(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u124 Z1436 124),(R (R Z5212 u87 87) u91 91),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2239 u123 123),(R Z6398 u64 64),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3373,Z7227,Z3373,Z3373⟩⟩,⟨⟨(R u65 Z845 65),(R Z4714 u120 120),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5430 u91 91),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6634,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3595,Z7516,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3649,(R Z7576 u116 116),(R u1 Z15 1)⟩,⟨Z913,(R (R Z4752 u14 14) u78 78),Z913,Z913⟩,⟨Z1706,(R Z5521 u102 102),Z1706,Z1706⟩,⟨Z2621,(R Z6702 u116 116),Z2621,Z2621⟩⟩,⟨⟨(R u1 Z186 1),Z3829,(R Z7693 u46 46),(R u1 Z186 1)⟩,⟨Z1100,(R (R (R Z4838 u14 14) u78 78) u102 102),Z1100,Z1100⟩,⟨Z1947,Z5802,Z1947,Z1947⟩,⟨(R u53 Z2810 53),(R Z6928 u46 46),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4026 u14 14) u78 78),(R Z7807 u64 64),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z4998 u102 102) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),Z6122,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3182 u46 46) u64 64),Z7122,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4354 u91 91) u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1498,(R (R (R Z5288 u87 87) u109 109) u120 120),Z1498,Z1498⟩,⟨(R Z2319 u46 46),Z6470,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3430,(R Z7264 u64 64),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R Z7631 u64 64),(R u65 Z32 65)⟩,⟨(R Z967 u91 91),(R (R (R Z4770 u14 14) u78 78) u87 87),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z1773,(R Z5565 u109 109),Z1773,Z1773⟩,⟨(R Z2690 u60 60),(R Z6805 u64 64),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨Z251,Z3877,(R Z7727 u46 46),Z251⟩,⟨Z1121,(R (R Z4857 u14 14) u78 78),Z1121,Z1121⟩,⟨Z2008,(R (R Z5848 u112 112) u120 120),Z2008,Z2008⟩,⟨(R Z2885 u64 64),Z6983,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4047 u14 14) u78 78),(R (R Z7838 u46 46) u116 116),(R Z487 u78 78)⟩,⟨Z1319,(R Z5063 u87 87),Z1319,Z1319⟩,⟨Z2175,Z6202,Z2175,Z2175⟩,⟨Z3245,(R Z7151 u64 64),Z3245,Z3245⟩⟩,⟨⟨Z719,(R Z4526 u112 112),Z719,Z719⟩,⟨Z1544,(R Z5352 u102 102),Z1544,Z1544⟩,⟨Z2408,(R Z6518 u46 46),Z2408,Z2408⟩,⟨Z3500,Z7340,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3738,Z7649,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z4789 u14 14) u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,(R (R (R Z5689 u102 102) u112 112) u120 120),Z1818,Z1818⟩,⟨(R u117 Z2739 117),Z6842,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z316,(R (R Z3980 u14 14) u78 78),Z7756,Z316⟩,⟨Z1150,(R (R Z4875 u14 14) u78 78),Z1150,Z1150⟩,⟨Z2027,Z5978,Z2027,Z2027⟩,⟨(R u121 Z2944 121),(R Z7021 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z541,(R Z4164 u112 112),Z541,Z541⟩,⟨Z1362,Z5152,Z1362,Z1362⟩,⟨Z2210,Z6350,Z2210,Z2210⟩,⟨Z3331,(R Z7184 u46 46),Z3331,Z3331⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z4658 u112 112) u120 120),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1564,(R Z5402 u112 112),Z1564,Z1564⟩,⟨Z2446,Z6582,Z2446,Z2446⟩,⟨Z3572,(R (R Z7394 u46 46) u64 64),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3784,Z7673,(R u68 Z163 68)⟩,⟨(R u117 Z1059 117),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1862 68),(R Z5743 u120 120),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),Z6898,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),(R (R Z3996 u14 14) u78 78),Z7784,(R u16 (R u4 Z352 4) 16)⟩,⟨(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z4894 u14 14) u78 78) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120),(R (R (R Z1232 u87 87) u96 96) u120 120)⟩,⟨(R (R (R Z2077 u102 102) u112 112) u120 120),Z6050,(R (R (R Z2077 u102 102) u112 112) u120 120),(R (R (R Z2077 u102 102) u112 112) u120 120)⟩,⟨(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),Z7089,(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124),(R u124 (R (R (R Z3099 u116 116) u122 122) u123 123) 124)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4230 u87 87),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1453,(R Z5229 u87 87),Z1453,Z1453⟩,⟨Z2243,Z6414,Z2243,Z2243⟩,⟨Z3380,Z7232,Z3380,Z3380⟩⟩,⟨⟨Z864,(R (R (R Z4734 u14 14) u78 78) u87 87),Z864,Z864⟩,⟨(R u32 (R u16 Z1612 16) 32),(R (R Z5469 u91 91) u120 120),(R u32 (R u16 Z1612 16) 32),(R u32 (R u16 Z1612 16) 32)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6650 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3614,(R Z7527 u46 46),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3675,(R Z7586 u116 116),(R u65 Z20 65)⟩,⟨Z917,(R (R Z4757 u14 14) u78 78),Z917,Z917⟩,⟨Z1734,(R Z5538 u120 120),Z1734,Z1734⟩,⟨Z2639,Z6725,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z206 65),Z3837,Z7699,(R u65 Z206 65)⟩,⟨Z1105,(R (R (R (R Z4842 u14 14) u78 78) u102 102) u112 112),Z1105,Z1105⟩,⟨Z1981,(R (R (R Z5819 u109 109) u112 112) u120 120),Z1981,Z1981⟩,⟨(R u53 Z2820 53),Z6948,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4031 u14 14) u78 78),(R (R Z7814 u46 46) u64 64),(R u65 Z428 65)⟩,⟨Z1299,(R Z5021 u109 109),Z1299,Z1299⟩,⟨(R Z2157 u46 46),Z6138,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3200,Z7128,Z3200,Z3200⟩⟩,⟨⟨(R u16 Z707 16),Z4398,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨(R u32 Z1502 32),(R Z5301 u87 87),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R (R (R (R Z2396 u78 78) u102 102) u109 109) u112 112),(R Z6478 u46 46),(R (R (R (R Z2396 u78 78) u102 102) u109 109) u112 112),(R (R (R (R Z2396 u78 78) u102 102) u109 109) u112 112)⟩,⟨Z3446,Z7280,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3713,Z7635,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z973 4),(R (R (R Z4775 u14 14) u78 78) u87 87),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,(R Z5582 u120 120),Z1789,Z1789⟩,⟨(R u53 Z2724 53),Z6821,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R Z276 u78 78) u102 102),Z3881,(R Z7731 u64 64),(R (R Z276 u78 78) u102 102)⟩,⟨Z1125,(R (R (R Z4861 u14 14) u78 78) u112 112),Z1125,Z1125⟩,⟨Z2012,(R Z5858 u120 120),Z2012,Z2012⟩,⟨(R u57 Z2918 57),(R Z6990 u116 116),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z492 u78 78),(R Z4074 u102 102),(R Z7843 u46 46),(R Z492 u78 78)⟩,⟨Z1326,(R Z5071 u87 87),Z1326,Z1326⟩,⟨(R Z2185 u122 122),(R Z6218 u46 46),(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R Z3258 u123 123),(R Z7161 u116 116),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨Z742,Z4552,Z742,Z742⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z5366 u112 112),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2412,Z6538,Z2412,Z2412⟩,⟨Z3528,Z7353,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3756,Z7654,(R u4 Z144 4)⟩,⟨(R Z1018 u116 116),(R (R Z4793 u14 14) u78 78),(R Z1018 u116 116),(R Z1018 u116 116)⟩,⟨(R u4 Z1828 4),(R (R Z5698 u102 102) u120 120),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2743 117),Z6850,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z330 u87 87),(R (R (R Z3984 u14 14) u78 78) u87 87),Z7760,(R Z330 u87 87)⟩,⟨Z1182,(R (R (R (R Z4879 u14 14) u78 78) u109 109) u120 120),Z1182,Z1182⟩,⟨Z2032,Z5994,Z2032,Z2032⟩,⟨(R u57 Z2953 57),(R Z7031 u46 46),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4190 u87 87),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,(R Z5177 u112 112),Z1394,Z1394⟩,⟨Z2217,Z6366,Z2217,Z2217⟩,⟨Z3341,Z7203,Z3341,Z3341⟩⟩,⟨⟨(R u32 (R u16 Z766 16) 32),(R Z4670 u112 112),(R u32 (R u16 Z766 16) 32),(R u32 (R u16 Z766 16) 32)⟩,⟨Z1569,Z5411,Z1569,Z1569⟩,⟨(R (R Z2450 u109 109) u112 112),Z6602,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3579,Z7495,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3792,(R Z7677 u64 64),(R u68 Z167 68)⟩,⟨Z1076,(R (R (R Z4812 u14 14) u78 78) u91 91),Z1076,Z1076⟩,⟨(R u53 Z1883 53),(R Z5766 u109 109),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2760 53),Z6906,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4005 u14 14) u78 78),Z7788,(R u68 Z367 68)⟩,⟨(R u57 Z1239 57),(R (R (R Z4900 u14 14) u78 78) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2081 u112 112) u120 120),Z6070,(R (R Z2081 u112 112) u120 120),(R (R Z2081 u112 112) u120 120)⟩,⟨(R u124 (R (R Z3103 u116 116) u123 123) 124),Z7101,(R u124 (R (R Z3103 u116 116) u123 123) 124),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩⟩,⟨⟨Z599,(R Z4250 u87 87),Z599,Z599⟩,⟨Z1471,(R (R Z5256 u87 87) u102 102),Z1471,Z1471⟩,⟨(R Z2266 u60 60),Z6426,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨Z3386,(R Z7237 u64 64),Z3386,Z3386⟩⟩,⟨⟨Z882,(R (R (R Z4739 u14 14) u78 78) u102 102),Z882,Z882⟩,⟨(R u32 (R u16 Z1620 16) 32),(R Z5480 u91 91),(R u32 (R u16 Z1620 16) 32),(R u32 (R u16 Z1620 16) 32)⟩,⟨Z2573,Z6662,Z2573,Z2573⟩,⟨Z3620,Z7546,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3683,(R Z7601 u46 46),(R u65 Z24 65)⟩,⟨Z930,(R (R (R Z4761 u14 14) u78 78) u112 112),Z930,Z930⟩,⟨Z1746,(R Z5547 u120 120),Z1746,Z1746⟩,⟨(R (R Z2663 u116 116) u123 123),Z6742,(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩⟩,⟨⟨(R u65 Z213 65),Z3856,Z7706,(R u65 Z213 65)⟩,⟨Z1113,(R (R (R Z4847 u14 14) u78 78) u102 102),Z1113,Z1113⟩,⟨Z1986,(R Z5830 u109 109),Z1986,Z1986⟩,⟨(R u117 Z2844 117),(R Z6967 u46 46),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z440,(R (R (R Z4035 u14 14) u78 78) u120 120),(R Z7827 u46 46),Z440⟩,⟨Z1307,(R (R Z5032 u109 109) u120 120),Z1307,Z1307⟩,⟨(R Z2162 u46 46),(R Z6154 u46 46),(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨(R Z3207 u122 122),(R Z7135 u116 116),(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨(R u16 Z711 16),(R Z4470 u102 102),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨(R u32 Z1511 32),(R (R Z5308 u87 87) u120 120),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u112 112),(R Z6490 u64 64),(R (R (R Z2400 u78 78) u102 102) u112 112),(R (R (R Z2400 u78 78) u102 102) u112 112)⟩,⟨Z3472,(R Z7290 u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3726,(R Z7641 u116 116),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z982 4),(R (R (R Z4779 u14 14) u78 78) u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1802,(R Z5657 u102 102),Z1802,Z1802⟩,⟨(R u53 Z2728 53),(R Z6828 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z281,Z3885,(R Z7740 u64 64),Z281⟩,⟨Z1130,(R (R Z4866 u14 14) u78 78),Z1130,Z1130⟩,⟨Z2018,(R Z5871 u120 120),Z2018,Z2018⟩,⟨(R u57 Z2926 57),(R Z7000 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z514,(R Z4092 u109 109),(R (R Z7850 u46 46) u64 64),Z514⟩,⟨(R Z1337 u122 122),(R Z5092 u91 91),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2189,Z6246,Z2189,Z2189⟩,⟨(R Z3263 u123 123),(R (R Z7169 u46 46) u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z746,(R Z4594 u112 112),Z746,Z746⟩,⟨(R u32 Z1556 32),(R Z5378 u120 120),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨Z2416,(R Z6554 u46 46),Z2416,Z2416⟩,⟨Z3538,Z7367,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3762,Z7661,(R u4 Z154 4)⟩,⟨(R u53 Z1032 53),(R (R Z4798 u14 14) u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1836 4),(R Z5713 u120 120),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),(R Z6874 u46 46),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z3988 u14 14) u78 78),(R (R Z7765 u46 46) u64 64),(R u4 Z335 4)⟩,⟨(R u32 Z1193 32),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2038,Z6010,Z2038,Z2038⟩,⟨(R u57 Z3010 57),Z7042,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4210 u87 87),(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u32 Z1400 32),(R Z5189 u120 120),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2224,Z6378,Z2224,Z2224⟩,⟨Z3355,(R Z7211 u46 46),Z3355,Z3355⟩⟩,⟨⟨(R u16 (R Z780 u14 14) 16),Z4676,(R u16 (R Z780 u14 14) 16),(R u16 (R Z780 u14 14) 16)⟩,⟨Z1595,(R Z5421 u91 91),Z1595,Z1595⟩,⟨(R u16 Z2463 16),Z6618,(R u16 Z2463 16),(R u16 Z2463 16)⟩,⟨Z3589,Z7506,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3801,(R Z7682 u46 46),(R u68 Z171 68)⟩,⟨Z1087,(R (R Z4817 u14 14) u78 78),Z1087,Z1087⟩,⟨(R u53 Z1891 53),(R Z5784 u120 120),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2784 117),Z6911,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z384 u80 80),(R (R Z4010 u14 14) u78 78),(R Z7795 u64 64),(R Z384 u80 80)⟩,⟨(R u57 Z1250 57),(R (R Z4925 u87 87) u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u57 Z2089 57),Z6082,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7110,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z620 u14 14),Z4292,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1475,(R (R Z5264 u87 87) u120 120),Z1475,Z1475⟩,⟨(R u124 Z2276 124),Z6450,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨Z3417,(R Z7246 u116 116),Z3417,Z3417⟩⟩,⟨⟨Z890,(R (R (R Z4743 u14 14) u78 78) u109 109),Z890,Z890⟩,⟨(R u1 Z1663 1),(R (R Z5492 u91 91) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z6671 u64 64),Z2582,Z2582⟩,⟨Z3633,(R Z7556 u64 64),Z3633,Z3633⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37165 ok37165)
