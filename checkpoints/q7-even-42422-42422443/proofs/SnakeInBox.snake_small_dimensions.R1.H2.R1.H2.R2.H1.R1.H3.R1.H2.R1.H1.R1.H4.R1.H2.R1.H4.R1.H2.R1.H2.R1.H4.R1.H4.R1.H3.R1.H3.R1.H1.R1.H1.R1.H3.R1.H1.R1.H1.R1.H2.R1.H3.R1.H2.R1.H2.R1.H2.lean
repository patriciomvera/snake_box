import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
private def s33630 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 98966650806324) (lf 140751985377368) (lf 90117)) (node (lf 7046832169) (lf 918833285667848244) (lf 7046832169) (lf 7046832169)) (node (lf 6107553867) (lf 1022405086678351898) (lf 6107553867) (lf 6107553867)) (node (lf 2007267) (lf 7969687075554907602964) (lf 2007267) (lf 2007267))) (node (node (lf 1812062219) (lf 963883575726948357) (lf 1812062219) (lf 1812062219)) (node (lf 131404458745999) (lf 963872581684478010) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448465) (lf 138003474677808) (lf 14027448465) (lf 14027448465)) (node (lf 141304358953199) (lf 7305658333195195957270) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 12013723795) (lf 1026919681690992692) (lf 12013723795) (lf 12013723795)) (node (lf 101716906541208) (lf 113257214689358) (lf 101716906541208) (lf 101716906541208)) (node (lf 1576312102422495310) (lf 15235514462) (lf 1576312102422495310) (lf 1576312102422495310)) (node (lf 3309873) (lf 990883188224344096) (lf 3309873) (lf 3309873))) (node (node (lf 4093911061) (lf 810743597283835950) (lf 4093911061) (lf 4093911061)) (node (lf 175925887369248) (lf 1022405085738827788) (lf 175925887369248) (lf 175925887369248)) (node (lf 893027) (lf 1153025967607234572) (lf 893027) (lf 893027)) (node (lf 3490139) (lf 990895283255083046) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1335435) (lf 138549069316101) (lf 1044938474623057980) (lf 1335435)) (node (lf 3959775267) (lf 98962892292148) (lf 3959775267) (lf 3959775267)) (node (lf 112713566560397) (lf 140752723329050) (lf 112713566560397) (lf 112713566560397)) (node (lf 958549) (lf 828752501322055700) (lf 958549) (lf 958549))) (node (node (lf 9961448974183116652550) (lf 139646433132551) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 97318457376912) (lf 1135009369001164858) (lf 97318457376912) (lf 97318457376912)) (node (lf 46734814781461) (lf 16846127288) (lf 46734814781461) (lf 46734814781461)) (node (lf 3416479) (lf 140752253534230) (lf 3416479) (lf 3416479))) (node (node (lf 810731505810817156) (lf 963882481047224396) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9224227824150620029098) (lf 139646433181780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140752254009504) (lf 6936642381429482881036) (lf 140752254009504) (lf 140752254009504)) (node (lf 3522875) (lf 140749837697056) (lf 3522875) (lf 3522875))) (node (node (lf 720663361889681550) (lf 8412634127599762243630) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 97926681115943860034904068) (lf 140752723214348) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 2056431) (lf 990876589946519566) (lf 2056431) (lf 2056431)) (node (lf 3424615) (lf 7010609521500759752752) (lf 3424615) (lf 3424615)))) (node (node (node (lf 188423) (lf 95666438012974) (lf 8560226106682844512324) (lf 188423)) (node (lf 12685025445) (lf 9371972909123995729972) (lf 12685025445) (lf 12685025445)) (node (lf 1695823) (lf 124805307940896) (lf 1695823) (lf 1695823)) (node (lf 25233883224) (lf 7010609506107596963860) (lf 25233883224) (lf 25233883224))) (node (node (lf 1140973581) (lf 125351171489797) (lf 1140973581) (lf 1140973581)) (node (lf 11363716799950764785700) (lf 1144026463994593356) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 119311441748167) (lf 1044959920737026108) (lf 119311441748167) (lf 119311441748167)) (node (lf 3260687) (lf 7674638252865355120666) (lf 3260687) (lf 3260687))) (node (node (lf 2214797333) (lf 10603937876) (lf 2214797333) (lf 2214797333)) (node (lf 139100906021045) (lf 1026938369630568534) (lf 139100906021045) (lf 139100906021045)) (node (lf 134705543946405) (lf 1153006176397639692) (lf 134705543946405) (lf 134705543946405)) (node (lf 3260743) (lf 8560181050895361425440) (lf 3260743) (lf 3260743))) (node (node (lf 12013838499) (lf 1135002771931168814) (lf 12013838499) (lf 12013838499)) (node (lf 118211393167559) (lf 1022407285298987028) (lf 118211393167559) (lf 118211393167559)) (node (lf 1941733) (lf 1153018271159943182) (lf 1941733) (lf 1941733)) (node (lf 3424627) (lf 990910677089189936) (lf 3424627) (lf 3424627)))) (node (node (node (lf 1253511) (lf 927843786880041018) (lf 8560262142076933308496) (lf 1253511)) (node (lf 34637904994343) (lf 7896134307331279798330) (lf 34637904994343) (lf 34637904994343)) (node (lf 936862535504150670) (lf 124806919143462) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 141304224719037) (lf 990906277163565076) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14026940557) (lf 918829992099020846) (lf 14026940557) (lf 14026940557)) (node (lf 9002857885867424759972) (lf 1135020364117213262) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 5973385241) (lf 140752723673156) (lf 5973385241) (lf 5973385241)) (node (lf 3522845) (lf 891797394923503642) (lf 3522845) (lf 3522845))) (node (node (lf 6107389979) (lf 139648580960346) (lf 6107389979) (lf 6107389979)) (node (lf 140200551866543) (lf 139646433280090) (lf 140200551866543) (lf 140200551866543)) (node (lf 62129454243881) (lf 990888684440387596) (lf 62129454243881) (lf 62129454243881)) (node (lf 3391829) (lf 1044936279626416164) (lf 3391829) (lf 3391829))) (node (node (lf 1368103) (lf 9371972905825460846638) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 140752723279892) (lf 7047094345) (lf 7047094345)) (node (lf 17114718383) (lf 990906276760911886) (lf 17114718383) (lf 17114718383)) (node (lf 3416479) (lf 972881985465417790) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 548871) (lf 10603888645) (lf 17181376606) (lf 548871)) (node (lf 15637749927) (lf 9298077846437966217268) (lf 15637749927) (lf 15637749927)) (node (lf 13893198019) (lf 101165405331482) (lf 13893198019) (lf 13893198019)) (node (lf 2023651) (lf 6051252713483388846100) (lf 2023651) (lf 2023651))) (node (node (lf 13624254603) (lf 113258758275150) (lf 13624254603) (lf 13624254603)) (node (lf 8781505959783715651726) (lf 1026922976333479994) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 5839167571) (lf 103366441852988) (lf 5839167571) (lf 5839167571)) (node (lf 1153061709118619886) (lf 1153018271696814102) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 7748434236364146507923) (lf 1144013272002838580) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638710399003) (lf 1144027563506401358) (lf 34638710399003) (lf 34638710399003)) (node (lf 17248788697) (lf 127558583386206) (lf 17248788697) (lf 17248788697)) (node (lf 3473717) (lf 7305703374689027883040) (lf 3473717) (lf 3473717))) (node (node (lf 1279055281267048460) (lf 7527109347266800336942) (lf 1279055281267048460) (lf 1279055281267048460)) (node (lf 13624713411) (lf 101164465807372) (lf 13624713411) (lf 13624713411)) (node (lf 909387) (lf 120955675066380) (lf 909387) (lf 909387)) (node (lf 3244383) (lf 990899681301659686) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1597603) (lf 139648581034110) (lf 1153029269497610302) (lf 1597603)) (node (lf 1532075) (lf 963869282344288308) (lf 1532075) (lf 1532075)) (node (lf 130306960662733) (lf 1022413883174158368) (lf 130306960662733) (lf 130306960662733)) (node (lf 8389566517) (lf 828759098391920660) (lf 8389566517) (lf 8389566517))) (node (node (lf 113810124972175) (lf 117656804704342) (lf 113810124972175) (lf 113810124972175)) (node (lf 3557187603) (lf 8412643151291691417676) (lf 3557187603) (lf 3557187603)) (node (lf 12544308434414017740820) (lf 17181728952) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 3178761) (lf 6936696432321592819738) (lf 3178761) (lf 3178761))) (node (node (lf 10256777027746147745798) (lf 112160790151244) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 9224227823600260169882) (lf 1144039658134208596) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 843875) (lf 7969660049559096819724) (lf 843875) (lf 843875)) (node (lf 3440961) (lf 7674692299359418548256) (lf 3440961) (lf 3440961))) (node (node (lf 855771350710796430) (lf 927837186387722286) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 1026930679425286276) (lf 1022405085873045518) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859755) (lf 6493974567954688507918) (lf 1859755) (lf 1859755)) (node (lf 3309929) (lf 7969840213335401267248) (lf 3309929) (lf 3309929)))) (node (node (node (lf 1237127) (lf 918833288956182580) (lf 140750642462788) (lf 1237127)) (node (lf 15906250893) (lf 1135006070466281524) (lf 15906250893) (lf 15906250893)) (node (lf 52232104501263) (lf 1022408385884373028) (lf 52232104501263) (lf 52232104501263)) (node (lf 1007707) (lf 846758100114833428) (lf 1007707) (lf 1007707))) (node (node (lf 2214731789) (lf 1135032458745249797) (lf 2214731789) (lf 2214731789)) (node (lf 103916265447603) (lf 9371972922318135263308) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415255) (lf 1022424880303865918) (lf 135804250415255) (lf 135804250415255)) (node (lf 3227925) (lf 846777895350665242) (lf 3227925) (lf 3227925))) (node (node (lf 10805780631) (lf 138549069316180) (lf 10805780631) (lf 10805780631)) (node (lf 1564735) (lf 117655261200470) (lf 1564735) (lf 1564735)) (node (lf 9003056068993060733092) (lf 7010483400919983849484) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3391821) (lf 120957017243680) (lf 3391821) (lf 3391821))) (node (node (lf 1351717) (lf 963865984614711342) (lf 1351717) (lf 1351717)) (node (lf 963880284776317062) (lf 124806918995988) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1957999) (lf 936849887092932622) (lf 1957999) (lf 1957999)) (node (lf 3252619) (lf 140752253747248) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1253509) (lf 1026922978548154426) (lf 1044949469739335760) (lf 1253509)) (node (lf 91277957943850287122169870) (lf 927843785336537146) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1071970524325265550) (lf 1022431475763118118) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104664395965) (lf 120956211937300) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 7674638256168252850316) (lf 95668115554350) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 9002857885867424645268) (lf 963883577471844430) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374549144) (lf 124807858077766) (lf 119311374549144) (lf 119311374549144)) (node (lf 3260709) (lf 8560226083593100328986) (lf 3260709) (lf 3260709))) (node (node (lf 837756402512576650) (lf 1144039660281905252) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 139650796044462) (lf 1135032458745266276) (lf 139650796044462) (lf 139650796044462)) (node (lf 62129454227529) (lf 882806691430170636) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359063) (lf 140752253648932) (lf 3359063) (lf 3359063))) (node (node (lf 88859811084653856798556166) (lf 1135002771931398190) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14564270279) (lf 1022407285433204758) (lf 14564270279) (lf 14564270279)) (node (lf 62129454063665) (lf 120955809284110) (lf 62129454063665) (lf 62129454063665)) (node (lf 3539325) (lf 120959433900100) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 548899) (lf 117658348478550) (lf 1153030368875036732) (lf 548899)) (node (lf 12416589993) (lf 927840485325258804) (lf 12416589993) (lf 12416589993)) (node (lf 44535388872717) (lf 1022424877887946778) (lf 44535388872717) (lf 44535388872717)) (node (lf 2056403) (lf 7010483405318030360596) (lf 2056403) (lf 2056403))) (node (node (lf 7453250302387237781643) (lf 8926314580) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3288719401) (lf 1144016568389943354) (lf 3288719401) (lf 3288719401)) (node (lf 6107619411) (lf 124807321944126) (lf 6107619411) (lf 6107619411)) (node (lf 1148555360443678910) (lf 140749837615126) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 3556974613) (lf 963872585442574394) (lf 3556974613) (lf 3556974613)) (node (lf 94905178124558541550600218) (lf 117654589980756) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 17248788641) (lf 6493893502061884063756) (lf 17248788641) (lf 17248788641)) (node (lf 3424567) (lf 1153018272367902752) (lf 3424567) (lf 3424567))) (node (node (lf 105014166282395) (lf 837765194242801710) (lf 105014166282395) (lf 105014166282395)) (node (lf 8338874188302428700867) (lf 1022424876948422668) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1007659) (lf 1153049057351761932) (lf 1007659) (lf 1007659)) (node (lf 3514795) (lf 846777896827060272) (lf 3514795) (lf 3514795)))) (node (node (node (lf 172037) (lf 927837189810274350) (lf 120959030509630) (lf 172037)) (node (lf 11745452171) (lf 9371909858729212428340) (lf 11745452171) (lf 11745452171)) (node (lf 130305886822541) (lf 1022420480244023328) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980549861) (lf 846777894948012052) (lf 16980549861) (lf 16980549861))) (node (node (lf 113811198697611) (lf 1144031961552699397) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170915) (lf 963882476215369804) (lf 12148170915) (lf 12148170915)) (node (lf 48934106587159) (lf 1022424880169648188) (lf 48934106587159) (lf 48934106587159)) (node (lf 3293449) (lf 720660609083113498) (lf 3293449) (lf 3293449))) (node (node (lf 711652314142883974) (lf 963883580558852174) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8389107771) (lf 138546787516500) (lf 8389107771) (lf 8389107771)) (node (lf 1876069) (lf 1153002877862707212) (lf 1876069) (lf 1876069)) (node (lf 3178821) (lf 8560136014899087638560) (lf 3178821) (lf 3178821))) (node (node (lf 10805829785) (lf 927837188266770478) (lf 10805829785) (lf 10805829785)) (node (lf 56630151028807) (lf 1022424877082640398) (lf 56630151028807) (lf 56630151028807)) (node (lf 7584194661) (lf 7674566188674247294990) (lf 7584194661) (lf 7584194661)) (node (lf 3285391) (lf 1153024870511509552) (lf 3285391) (lf 3285391)))) (node (node (node (lf 204817) (lf 98963563118597) (lf 1153035867104346182) (lf 204817)) (node (lf 15906349197) (lf 7896125300132025040954) (lf 15906349197) (lf 15906349197)) (node (lf 114912858300615) (lf 1022424878559035428) (lf 114912858300615) (lf 114912858300615)) (node (lf 2056379) (lf 1153025968144105492) (lf 2056379) (lf 2056379))) (node (node (lf 5436088337) (lf 138546787434501) (lf 5436088337) (lf 5436088337)) (node (lf 103916265447589) (lf 1135019264605814860) (lf 103916265447589) (lf 103916265447589)) (node (lf 972895731106496662) (lf 140752723623998) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3211543) (lf 7010609509406131847194) (lf 3211543) (lf 3211543))) (node (node (lf 12416393365) (lf 117658348208214) (lf 12416393365) (lf 12416393365)) (node (lf 516143) (lf 1144031961552912470) (lf 516143) (lf 516143)) (node (lf 13208364209916567371814) (lf 720652912501719052) (lf 13208364209916567371814) (lf 13208364209916567371814)) (node (lf 3457359) (lf 1153049058693939232) (lf 3457359) (lf 3457359))) (node (node (lf 88255274414891845003001860) (lf 1026916379263713326) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4899528773) (lf 1022425976996937748) (lf 4899528773) (lf 4899528773)) (node (lf 7584210991) (lf 140749837549582) (lf 7584210991) (lf 7584210991)) (node (lf 3449251) (lf 882808893406216252) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1384593) (lf 1135009369605242938) (lf 140752254074968) (lf 1384593)) (node (lf 97318524477583) (lf 102260621869114) (lf 97318524477583) (lf 97318524477583)) (node (lf 62127843434513) (lf 1044959919260631078) (lf 62127843434513) (lf 62127843434513)) (node (lf 9445872513899808129212) (lf 1153049057888632852) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1812127763) (lf 1135002774213197870) (lf 1812127763) (lf 1812127763)) (node (lf 170428463464486) (lf 113256543502414) (lf 170428463464486) (lf 170428463464486)) (node (lf 12765696388194831515674) (lf 124809335406672) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3260711) (lf 1044956070164627482) (lf 3260711) (lf 3260711))) (node (node (lf 102264984453258) (lf 138549069316208) (lf 102264984453258) (lf 102264984453258)) (node (lf 4228358193) (lf 9372081021903331885156) (lf 4228358193) (lf 4228358193)) (node (lf 108807456308923179341512744) (lf 140749837533196) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3211609) (lf 8560081975002093977638) (lf 3211609) (lf 3211609))) (node (node (lf 95668787273862) (lf 837768492375031860) (lf 95668787273862) (lf 95668787273862)) (node (lf 15638012101) (lf 1022424877619511318) (lf 15638012101) (lf 15638012101)) (node (lf 958563) (lf 1153049057485979662) (lf 958563) (lf 958563)) (node (lf 3441023) (lf 120959568117830) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1335429) (lf 10604118021) (lf 1153040264479834172) (lf 1335429)) (node (lf 1400875) (lf 9371873829932193398836) (lf 1400875) (lf 1400875)) (node (lf 12249124497688531337228) (lf 124809334964250) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 9224480056518695862450) (lf 990879888884105236) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 13758505101) (lf 138546787287045) (lf 13758505101) (lf 13758505101)) (node (lf 7583703057) (lf 9371972912422530613306) (lf 7583703057) (lf 7583703057)) (node (lf 14430134419) (lf 118759604838488) (lf 14430134419) (lf 14430134419)) (node (lf 3195139) (lf 1153025968278323222) (lf 3195139) (lf 3195139))) (node (node (lf 83418980840614172431630340) (lf 102265185501242) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105016045559963) (lf 125351037190228) (lf 105016045559963) (lf 105016045559963)) (node (lf 17248690337) (lf 5903624713299868942348) (lf 17248690337) (lf 17248690337)) (node (lf 3391803) (lf 972878685319921696) (lf 3391803) (lf 3391803))) (node (node (lf 87421577519247) (lf 9297996778346138517550) (lf 87421577519247) (lf 87421577519247)) (node (lf 55531042086981) (lf 124809334849548) (lf 55531042086981) (lf 55531042086981)) (node (lf 1941731) (lf 6124994650483552600078) (lf 1941731) (lf 1941731)) (node (lf 3457381) (lf 120958628528176) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1220741) (lf 95666437832750) (lf 1153049060707205182) (lf 1220741)) (node (lf 11879669901) (lf 1144013269855060020) (lf 11879669901) (lf 11879669901)) (node (lf 8707800064226900869260) (lf 1022431475360464928) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114783959) (lf 972878684514615316) (lf 17114783959) (lf 17114783959))) (node (node (lf 7600842263877932630150) (lf 7516930053) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 837768498751226002) (lf 1135019264605585484) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 52232641372183) (lf 120958896332860) (lf 52232641372183) (lf 52232641372183)) (node (lf 3260685) (lf 990883187821690906) (lf 3260685) (lf 3260685))) (node (node (lf 1253401) (lf 113260301779022) (lf 1253401) (lf 1253401)) (node (lf 8389107765) (lf 117654590013526) (lf 8389107765) (lf 8389107765)) (node (lf 107598678076771388835266596) (lf 7969687071156861091852) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3342661) (lf 1153025968949411872) (lf 3342661) (lf 3342661))) (node (node (lf 2617548835) (lf 95663552102446) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 1044959917650018318) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7315693645) (lf 1153012773601722382) (lf 7315693645) (lf 7315693645)) (node (lf 3457393) (lf 1153029268558086192) (lf 3457393) (lf 3457393)))) (node (node (node (lf 598041) (lf 1135006071070359604) (lf 1044943972181196870) (lf 598041)) (node (lf 1062952877965000844) (lf 918836586081779770) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 131405666967695) (lf 124805576376356) (lf 131405666967695) (lf 131405666967695)) (node (lf 1711436586065756220) (lf 882786897133862932) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 11879456911) (lf 138547391594608) (lf 11879456911) (lf 11879456911)) (node (lf 134702591025317) (lf 113255738146894) (lf 134702591025317) (lf 134702591025317)) (node (lf 1108003719927611542) (lf 1022435875822960708) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3326231) (lf 990896381961420826) (lf 3326231) (lf 3326231))) (node (node (lf 14564139161) (lf 125354929586266) (lf 14564139161) (lf 14564139161)) (node (lf 8523341883) (lf 1135032458745249882) (lf 8523341883) (lf 8523341883)) (node (lf 7047274597) (lf 828753600296828940) (lf 7047274597) (lf 7047274597)) (node (lf 3244369) (lf 6936768495413189017636) (lf 3244369) (lf 3244369))) (node (node (lf 125906229436579) (lf 1144009971320176686) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 138003474448404) (lf 5436416069) (lf 5436416069)) (node (lf 8523735119) (lf 1153025967741452302) (lf 8523735119) (lf 8523735119)) (node (lf 3187075) (lf 103366441812028) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1646761) (lf 1026932874152804428) (lf 140753058463838) (lf 1646761)) (node (lf 131403519221903) (lf 1135009369000935482) (lf 131403519221903) (lf 131403519221903)) (node (lf 12396716465226540187664) (lf 1130506872374657072) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1720444884832075838) (lf 828750302432985110) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 10403094675) (lf 927840489888661556) (lf 10403094675) (lf 10403094675)) (node (lf 1396149972701069334) (lf 1026933971584057422) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 52232909938767) (lf 124809335472216) (lf 52232909938767) (lf 52232909938767)) (node (lf 3457327) (lf 6125057710773940551712) (lf 3457327) (lf 3457327))) (node (node (lf 1812111373) (lf 7527082325669036064814) (lf 1812111373) (lf 1812111373)) (node (lf 175926021685296) (lf 1022395190134030348) (lf 175926021685296) (lf 175926021685296)) (node (lf 128108407095464) (lf 846753702068322316) (lf 128108407095464) (lf 128108407095464)) (node (lf 3359067) (lf 936849888703545382) (lf 3359067) (lf 3359067))) (node (node (lf 3288670247) (lf 837768494254080052) (lf 3288670247) (lf 3288670247)) (node (lf 8560262142083443769540) (lf 124809334931478) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 811059) (lf 5903651739295679725588) (lf 811059) (lf 811059)) (node (lf 102263507337223) (lf 1044949475108126800) (lf 102263507337223) (lf 102263507337223)))))) (node (node (node (node (node (lf 155653) (lf 102265185673274) (lf 14765457502) (lf 155653)) (node (lf 11342766245) (lf 8412634130898297126964) (lf 11342766245) (lf 11342766245)) (node (lf 13893214411) (lf 1022407285701640218) (lf 13893214411) (lf 13893214411)) (node (lf 2007251) (lf 990876590349172756) (lf 2007251) (lf 2007251))) (node (node (lf 9597722763) (lf 963883579015348302) (lf 9597722763) (lf 9597722763)) (node (lf 7010555477762724118670) (lf 963872582355566650) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 14027432137) (lf 1044959919931719728) (lf 14027432137) (lf 14027432137)) (node (lf 141304358953151) (lf 990883187553255446) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 14161207443) (lf 98966650535988) (lf 14161207443) (lf 14161207443)) (node (lf 12416516248) (lf 1135020364117360718) (lf 12416516248) (lf 12416516248)) (node (lf 1576329145188302934) (lf 127558584336488) (lf 1576329145188302934) (lf 1576329145188302934)) (node (lf 3375413) (lf 8560036935707285307424) (lf 3375413) (lf 3375413))) (node (node (lf 4093911053) (lf 810743597954924590) (lf 4093911053) (lf 4093911053)) (node (lf 1597507) (lf 1022407284762116108) (lf 1597507) (lf 1597507)) (node (lf 893003) (lf 990906276626694156) (lf 893003) (lf 893003)) (node (lf 3539291) (lf 1153024869840420902) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1597579) (lf 138549069389948) (lf 140750105591868) (lf 1597579)) (node (lf 3959775243) (lf 98963563380788) (lf 3959775243) (lf 3959775243)) (node (lf 121509793849485) (lf 140754333941786) (lf 121509793849485) (lf 121509793849485)) (node (lf 958517) (lf 7231862348601457147924) (lf 958517) (lf 958517))) (node (node (lf 9961593089371192508422) (lf 1026938371845161046) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1466419) (lf 1144016568390123578) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 12348842078) (lf 48933972254741) (lf 48933972254741)) (node (lf 3514795) (lf 1153049058022850582) (lf 3514795) (lf 3514795))) (node (node (lf 98966046916740) (lf 112160789971020) (lf 98966046916740) (lf 98966046916740)) (node (lf 9224227824150620029082) (lf 125351171489876) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140751985574048) (lf 7010429357724455305228) (lf 140751985574048) (lf 140751985574048)) (node (lf 3350935) (lf 7010609512704666730528) (lf 3350935) (lf 3350935))) (node (node (lf 855771900802187414) (lf 918829988340924462) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 125907840311491) (lf 1022398488803180558) (lf 125907840311491) (lf 125907840311491)) (node (lf 1958091) (lf 8559982882616152113166) (lf 1958091) (lf 1958091)) (node (lf 3457383) (lf 7231970450385677025328) (lf 3457383) (lf 3457383)))) (node (node (node (lf 319495) (lf 95666572230702) (lf 8560262135479863541828) (lf 319495)) (node (lf 11879620749) (lf 98963563528244) (lf 11879620749) (lf 11879620749)) (node (lf 52232238784583) (lf 1044959918857977888) (lf 52232238784583) (lf 52232238784583)) (node (lf 25233784920) (lf 7674692292762348781588) (lf 25233784920) (lf 25233784920))) (node (node (lf 2214731791) (lf 125353251881060) (lf 2214731791) (lf 2214731791)) (node (lf 11363716799950764785684) (lf 1026932872072429644) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 119311441748119) (lf 140750105632828) (lf 119311441748119) (lf 119311441748119)) (node (lf 3326223) (lf 990888685379911706) (lf 3326223) (lf 3326223))) (node (node (lf 5972893717) (lf 125354929586260) (lf 5972893717) (lf 5972893717)) (node (lf 16980091067) (lf 1026938370301657174) (lf 16980091067) (lf 16980091067)) (node (lf 9003074085041039229124) (lf 6493974566855176880140) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3293511) (lf 990906277968871456) (lf 3293511) (lf 3293511))) (node (node (lf 12013854883) (lf 1144009971320127534) (lf 12013854883) (lf 12013854883)) (node (lf 118211393151171) (lf 1022408384810631188) (lf 118211393151171) (lf 118211393151171)) (node (lf 16980484301) (lf 846777894545358862) (lf 16980484301) (lf 16980484301)) (node (lf 3473779) (lf 1153040263674527792) (lf 3473779) (lf 3473779)))) (node (node (node (lf 1384583) (lf 102263507550266) (lf 120960238469200) (lf 1384583)) (node (lf 26941189316623) (lf 927843783860142138) (lf 26941189316623) (lf 26941189316623)) (node (lf 8781587041621250719886) (lf 1022420480646676518) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 141304224653533) (lf 936830092662407188) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 11879587985) (lf 927837191353778222) (lf 11879587985) (lf 11879587985)) (node (lf 9002857885867424759956) (lf 1144027563506171982) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691760790363645214744) (lf 1022431477910601798) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3178789) (lf 8560181047596826542106) (lf 3178789) (lf 3178789))) (node (node (lf 50031738707979) (lf 125354929602660) (lf 50031738707979) (lf 50031738707979)) (node (lf 140200551866527) (lf 138546787516506) (lf 140200551866527) (lf 140200551866527)) (node (lf 7047274569) (lf 1153018271025725452) (lf 7047274569) (lf 7047274569)) (node (lf 3424597) (lf 140749837729828) (lf 3424597) (lf 3424597))) (node (node (lf 3154452519) (lf 95665028644910) (lf 3154452519) (lf 3154452519)) (node (lf 7047159881) (lf 140754333892628) (lf 7047159881) (lf 7047159881)) (node (lf 16040714415) (lf 8560226076996030562318) (lf 16040714415) (lf 16040714415)) (node (lf 3441021) (lf 120959031246910) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 155659) (lf 10604290132) (lf 140753059119208) (lf 155659)) (node (lf 11879653541) (lf 9371864822732938641460) (lf 11879653541) (lf 11879653541)) (node (lf 13893197963) (lf 124806919045146) (lf 13893197963) (lf 13893197963)) (node (lf 2023635) (lf 6493974571253223391252) (lf 2023635) (lf 2023635))) (node (node (lf 10403045515) (lf 125351037140997) (lf 10403045515) (lf 10403045515)) (node (lf 8781505959783715618958) (lf 102261427224634) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 6107603027) (lf 124807187726396) (lf 6107603027) (lf 6107603027)) (node (lf 9445881521099734106302) (lf 120958628315158) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 1220629) (lf 918836589168787514) (lf 1220629) (lf 1220629)) (node (lf 32439015923739) (lf 9372081009808703979598) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832836769) (lf 17181728862) (lf 14832836769) (lf 14832836769)) (node (lf 3522869) (lf 7674638256163890004000) (lf 3522869) (lf 3522869))) (node (node (lf 1279055281669701644) (lf 7600896323561772761134) (lf 1279055281669701644) (lf 1279055281669701644)) (node (lf 13624729795) (lf 124806918930444) (lf 13624729795) (lf 13624729795)) (node (lf 909355) (lf 1044956069225103372) (lf 909355) (lf 909355)) (node (lf 3277151) (lf 891803991993270310) (lf 3277151) (lf 3277151)))) (node (node (node (lf 7158066364012550996100) (lf 810743599364210734) (lf 990906279982137406) (lf 7158066364012550996100)) (node (lf 1400971) (lf 963869283149594676) (lf 1400971) (lf 1400971)) (node (lf 121510062301325) (lf 101165807984672) (lf 121510062301325) (lf 121510062301325)) (node (lf 7852564565) (lf 6936768486617095995412) (lf 7852564565) (lf 7852564565))) (node (node (lf 113811198713999) (lf 117655261069317) (lf 113811198713999) (lf 113811198713999)) (node (lf 483379) (lf 927853680270098508) (lf 483379) (lf 483379)) (node (lf 1761367) (lf 17181376635) (lf 1761367) (lf 1761367)) (node (lf 3211529) (lf 7674566195271317061658) (lf 3211529) (lf 3211529))) (node (node (lf 118207768879251) (lf 1135019266887614540) (lf 118207768879251) (lf 118207768879251)) (node (lf 1548349) (lf 7517028436) (lf 1548349) (lf 1548349)) (node (lf 1876195) (lf 990873291277369356) (lf 1876195) (lf 1876195)) (node (lf 3473729) (lf 7969840204539308245024) (lf 3473729) (lf 3473729))) (node (node (lf 1318945) (lf 7896134300734210031662) (lf 1318945) (lf 1318945)) (node (lf 1026932878448541828) (lf 1022408384407977998) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 2056395) (lf 828750301896114190) (lf 2056395) (lf 2056395)) (node (lf 3391851) (lf 990895283926171696) (lf 3391851) (lf 3391851)))) (node (node (node (lf 1368199) (lf 98964972716084) (lf 7969930297422576746566) (lf 1368199)) (node (lf 12684927117) (lf 1144013269855240244) (lf 12684927117) (lf 12684927117)) (node (lf 100949364644900102929465414) (lf 124806919127076) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1007675) (lf 8560136008302017871892) (lf 1007675) (lf 1007675))) (node (node (lf 3288473613) (lf 1135032459349426276) (lf 3288473613) (lf 3288473613)) (node (lf 101716973740197) (lf 112157703061580) (lf 101716973740197) (lf 101716973740197)) (node (lf 118211661586583) (lf 1022431477373730878) (lf 118211661586583) (lf 118211661586583)) (node (lf 3277077) (lf 855785094605422618) (lf 3277077) (lf 3277077))) (node (node (lf 12416393367) (lf 139648580960340) (lf 12416393367) (lf 12416393367)) (node (lf 516155) (lf 1135024762163871830) (lf 516155) (lf 516155)) (node (lf 9003074083391570215076) (lf 7674566187574735667212) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3457357) (lf 1044956070567280672) (lf 3457357) (lf 3457357))) (node (node (lf 55528894308389) (lf 963865985285799982) (lf 55528894308389) (lf 55528894308389)) (node (lf 963883583378350214) (lf 846758100450377748) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 7584211047) (lf 120958628249614) (lf 7584211047) (lf 7584211047)) (node (lf 3375481) (lf 140749300285488) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1384581) (lf 1026922978682372154) (lf 140751447769168) (lf 1384581)) (node (lf 105015240155307) (lf 9298086856935755857978) (lf 105015240155307) (lf 105015240155307)) (node (lf 1712209) (lf 1022435873809694758) (lf 1712209) (lf 1712209)) (node (lf 139104127525053) (lf 1044956069761974292) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1204243) (lf 1026916383156109358) (lf 1204243) (lf 1204243)) (node (lf 4228276263) (lf 9298122896727891165262) (lf 4228276263) (lf 4228276263)) (node (lf 12765696389844703002698) (lf 1044959921408114758) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3309861) (lf 1153035864151556122) (lf 3309861) (lf 3309861))) (node (node (lf 86871821664394) (lf 10604118118) (lf 86871821664394) (lf 86871821664394)) (node (lf 139650796044446) (lf 1144039658134224996) (lf 139650796044446) (lf 139650796044446)) (node (lf 7047258185) (lf 936849886958714892) (lf 7047258185) (lf 7047258185)) (node (lf 3424599) (lf 828759099599880230) (lf 3424599) (lf 3424599))) (node (node (lf 96218610196643) (lf 1144009971320356910) (lf 96218610196643) (lf 96218610196643)) (node (lf 15638012103) (lf 1022408384944848918) (lf 15638012103) (lf 15638012103)) (node (lf 13577312605488510992464) (lf 140752253468686) (lf 13577312605488510992464) (lf 13577312605488510992464)) (node (lf 3359103) (lf 1044942878038360132) (lf 3359103) (lf 3359103))))) (node (node (node (node (lf 77978150488493595035746308) (lf 10604306522) (lf 936852082894962748) (lf 77978150488493595035746308)) (node (lf 15637815465) (lf 927840486130565172) (lf 15637815465) (lf 15637815465)) (node (lf 12249124497688531386436) (lf 1022425977399590938) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 1859795) (lf 7231844334202947633172) (lf 1859795) (lf 1859795))) (node (node (lf 1155085) (lf 7516880901) (lf 1155085) (lf 1155085)) (node (lf 3288719377) (lf 1026922976467779642) (lf 3288719377) (lf 3288719377)) (node (lf 6107586627) (lf 124807724597316) (lf 6107586627) (lf 6107586627)) (node (lf 17249067261) (lf 990895282181341206) (lf 17249067261) (lf 17249067261))) (node (node (lf 5704458261) (lf 102265185321018) (lf 5704458261) (lf 5704458261)) (node (lf 94905178115550791936065562) (lf 117655261069396) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17248755921) (lf 7674485122781442850828) (lf 17248755921) (lf 17248755921)) (node (lf 3473719) (lf 846777895753318432) (lf 3473719) (lf 3473719))) (node (node (lf 88521357582479) (lf 8412553062806469427246) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 1022425976460066828) (lf 1613893) (lf 1613893)) (node (lf 614443) (lf 7305577264003856629774) (lf 614443) (lf 614443)) (node (lf 3375461) (lf 855785096081817648) (lf 3375461) (lf 3375461)))) (node (node (node (lf 303109) (lf 95663149137925) (lf 1044956072580546622) (lf 303109)) (node (lf 12550758563) (lf 98962892341300) (lf 12550758563) (lf 12550758563)) (node (lf 130306960629901) (lf 1022421579755667488) (lf 130306960629901) (lf 130306960629901)) (node (lf 16980549813) (lf 855785094202769428) (lf 16980549813) (lf 16980549813))) (node (node (lf 113811198828687) (lf 1144031961552699399) (lf 113811198828687) (lf 113811198828687)) (node (lf 12148170899) (lf 1026932871938080844) (lf 12148170899) (lf 12148170899)) (node (lf 52232775721031) (lf 1022425979681292348) (lf 52232775721031) (lf 52232775721031)) (node (lf 3326217) (lf 8560009910810986151962) (lf 3326217) (lf 3326217))) (node (node (lf 7895918115861830975622) (lf 113260301598798) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 4094124085) (lf 139646433362004) (lf 4094124085) (lf 4094124085)) (node (lf 57731139018789) (lf 990874390789013516) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195205) (lf 1153024869437767712) (lf 3195205) (lf 3195205))) (node (node (lf 10805829777) (lf 9298086850338686091310) (lf 10805829777) (lf 10805829777)) (node (lf 56630151012419) (lf 1022431474152505358) (lf 56630151012419) (lf 56630151012419)) (node (lf 8389533805) (lf 990879888481452046) (lf 8389533805) (lf 8389533805)) (node (lf 3375473) (lf 990896383437815856) (lf 3375473) (lf 3375473)))) (node (node (node (lf 335889) (lf 98964972896308) (lf 972886377472131142) (lf 335889)) (node (lf 846773498378748044) (lf 918836584605384762) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 114912858300559) (lf 1022425978070679588) (lf 114912858300559) (lf 114912858300559)) (node (lf 2072701) (lf 7305793440084505690132) (lf 2072701) (lf 2072701))) (node (node (lf 5436219409) (lf 138547391594598) (lf 5436219409) (lf 5436219409)) (node (lf 103916265447573) (lf 1144026463994773580) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108004270019068054) (lf 140754334236734) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 3227927) (lf 7674692296060883664922) (lf 3227927) (lf 3227927))) (node (node (lf 14563877013) (lf 117658348290134) (lf 14563877013) (lf 14563877013)) (node (lf 1040447) (lf 9372081014206750490710) (lf 1040447) (lf 1040447)) (node (lf 13208364209366475784230) (lf 8560009903114404757516) (lf 13208364209366475784230) (lf 13208364209366475784230)) (node (lf 3490127) (lf 7674593222366639472676) (lf 3490127) (lf 3490127))) (node (node (lf 10773348927599102173188) (lf 95664357457966) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5436416071) (lf 1022431474555158548) (lf 5436416071) (lf 5436416071)) (node (lf 8523735143) (lf 990895281644470286) (lf 8523735143) (lf 8523735143)) (node (lf 3473785) (lf 936852088934760508) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1646737) (lf 1135009369739460666) (lf 140751984640088) (lf 1646737)) (node (lf 131403519221927) (lf 1026922976333430842) (lf 131403519221927) (lf 131403519221927)) (node (lf 62127843418129) (lf 140752723427366) (lf 62127843418129) (lf 62127843418129)) (node (lf 9335178535360133824700) (lf 7305604289999667413014) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3422740499) (lf 1144009973467955246) (lf 3422740499) (lf 3422740499)) (node (lf 170428463464470) (lf 113257214591054) (lf 170428463464470) (lf 170428463464470)) (node (lf 104576584825607806998102042) (lf 124808529166416) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3309863) (lf 140752253567002) (lf 3309863) (lf 3309863))) (node (node (lf 2214813717) (lf 139648580960368) (lf 2214813717) (lf 2214813717)) (node (lf 4228358177) (lf 138546787516518) (lf 4228358177) (lf 4228358177)) (node (lf 15638233288) (lf 7010609501709550452748) (lf 15638233288) (lf 15638233288)) (node (lf 3227993) (lf 1153018272770555942) (lf 3227993) (lf 3227993))) (node (node (lf 95668720124038) (lf 7896044232040197341236) (lf 95668720124038) (lf 95668720124038)) (node (lf 14564335817) (lf 1022425977131155478) (lf 14564335817) (lf 14564335817)) (node (lf 958547) (lf 828744804740546580) (lf 958547) (lf 958547)) (node (lf 3473791) (lf 1044943977549987910) (lf 3473791) (lf 3473791))))) (node (node (node (node (lf 1138823) (lf 10604290160) (lf 120958896291900) (lf 1138823)) (node (lf 3154468899) (lf 963869282075836468) (lf 3154468899) (lf 3154468899)) (node (lf 121510062301387) (lf 138003474497562) (lf 121510062301387) (lf 121510062301387)) (node (lf 2007157) (lf 720657310548230164) (lf 2007157) (lf 2007157))) (node (node (lf 918813498284261508) (lf 138547391594580) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11216124826914795094032) (lf 102262098411578) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 117661905731730) (lf 14765457507) (lf 117661905731730) (lf 117661905731730)) (node (lf 3227907) (lf 7674737329858134196246) (lf 3227907) (lf 3227907))) (node (node (lf 99516071190675) (lf 1135009371282964538) (lf 99516071190675) (lf 99516071190675)) (node (lf 103916399648923) (lf 6845841492) (lf 103916399648923) (lf 103916399648923)) (node (lf 140752254075088) (lf 6051198665889813790732) (lf 140752254075088) (lf 140752254075088)) (node (lf 3440955) (lf 120958628397088) (lf 3440955) (lf 3440955))) (node (node (lf 105014032031895) (lf 9371783754641110941742) (lf 105014032031895) (lf 105014032031895)) (node (lf 97926090784102505085681668) (lf 138003474382860) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1941707) (lf 828744804337893390) (lf 1941707) (lf 1941707)) (node (lf 3506533) (lf 101166881685552) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1351813) (lf 1026916381478387758) (lf 8560181070686570725444) (lf 1351813)) (node (lf 12684976293) (lf 1026919677932896308) (lf 12684976293) (lf 12684976293)) (node (lf 8707854109071898132620) (lf 1022435873407041568) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17047675094) (lf 120958628298772) (lf 17047675094) (lf 17047675094))) (node (node (lf 7600842271574581174406) (lf 7516930055) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1482805) (lf 1144026463994544204) (lf 1482805) (lf 1482805)) (node (lf 12617996333166656897094) (lf 124809335242812) (lf 12617996333166656897094) (lf 12617996333166656897094)) (node (lf 3162383) (lf 828759098794573850) (lf 3162383) (lf 3162383))) (node (node (lf 1677910037) (lf 1135020366399242318) (lf 1677910037) (lf 1677910037)) (node (lf 1024061) (lf 117655261102166) (lf 1024061) (lf 1024061)) (node (lf 134705812644037) (lf 990876589812301836) (lf 134705812644037) (lf 134705812644037)) (node (lf 3162439) (lf 7674728328156437577760) (lf 3162439) (lf 3162439))) (node (node (lf 2885984291) (lf 1026916379263664174) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 1022399588717477908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8389501005) (lf 6936768483318561112078) (lf 8389501005) (lf 8389501005)) (node (lf 3482023) (lf 1153030368069730352) (lf 3482023) (lf 3482023)))) (node (node (node (lf 598057) (lf 1144013269854748677) (lf 140750776680518) (lf 598057)) (node (lf 1062952877562298508) (lf 9298077849736501100602) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 113813078204559) (lf 1044959919126413348) (lf 113813078204559) (lf 113813078204559)) (node (lf 1711436586065690684) (lf 8560172037099036901396) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 14026940559) (lf 138546787516423) (lf 14026940559) (lf 14026940559)) (node (lf 134702591025301) (lf 1026933971449708622) (lf 134702591025301) (lf 134702591025301)) (node (lf 1777753) (lf 124809335308356) (lf 1777753) (lf 1777753)) (node (lf 3375389) (lf 1153025968546758682) (lf 3375389) (lf 3375389))) (node (node (lf 1269787) (lf 10604036186) (lf 1269787) (lf 1269787)) (node (lf 69823216705583) (lf 1144039658134208602) (lf 69823216705583) (lf 69823216705583)) (node (lf 57731273498665) (lf 990883186882166796) (lf 57731273498665) (lf 57731273498665)) (node (lf 3260753) (lf 1153018272636338212) (lf 3260753) (lf 3260753))) (node (node (lf 12148088997) (lf 1026916379398012974) (lf 12148088997) (lf 12148088997)) (node (lf 5973286981) (lf 81370505003028) (lf 5973286981) (lf 5973286981)) (node (lf 8523735087) (lf 7969885230639977381902) (lf 8523735087) (lf 8523735087)) (node (lf 3219847) (lf 1044938479991849020) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7379454317793767374980) (lf 112157031759877) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 105015105904783) (lf 1144016568389894202) (lf 105015105904783) (lf 105015105904783)) (node (lf 12396716465226405969936) (lf 1022424879364341808) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1720444884831944766) (lf 7305631311597431685142) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 12013707411) (lf 98966650388532) (lf 12013707411) (lf 12013707411)) (node (lf 101716906541208) (lf 1026933972255146062) (lf 101716906541208) (lf 101716906541208)) (node (lf 69825364451415) (lf 124809066037336) (lf 69825364451415) (lf 69825364451415)) (node (lf 3178801) (lf 990882088712699936) (lf 3178801) (lf 3178801))) (node (node (lf 4093861909) (lf 810743596075876398) (lf 4093861909) (lf 4093861909)) (node (lf 175926021685280) (lf 1022398488668962828) (lf 175926021685280) (lf 175926021685280)) (node (lf 15638003880) (lf 8560136003903971360780) (lf 15638003880) (lf 15638003880)) (node (lf 3391835) (lf 120958628446246) (lf 3391835) (lf 3391835))) (node (node (lf 7046766631) (lf 9297996781644673400884) (lf 7046766631) (lf 7046766631)) (node (lf 1663051) (lf 124804636852246) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 828747003763834900) (lf 679987) (lf 679987)) (node (lf 9060532229) (lf 140751448506448) (lf 9060532229) (lf 9060532229)))))) (node (node (node (node (node (lf 286725) (lf 102265185689658) (lf 127558114279528) (lf 286725)) (node (lf 11879653543) (lf 918833286875807796) (lf 11879653543) (lf 11879653543)) (node (lf 13758980291) (lf 1022408385213284378) (lf 13758980291) (lf 13758980291)) (node (lf 2007219) (lf 693635712783958036) (lf 2007219) (lf 2007219))) (node (node (lf 10403029131) (lf 113256543404037) (lf 10403029131) (lf 10403029131)) (node (lf 8781505959783715651750) (lf 9298122885732774887482) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 941365585509941392) (lf 140752723509296) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 141304358887615) (lf 828759098526138390) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 12013756563) (lf 98966650617908) (lf 12013756563) (lf 12013756563)) (node (lf 101716906541208) (lf 1144027563506319438) (lf 101716906541208) (lf 101716906541208)) (node (lf 1576329145188270158) (lf 17181728988) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3391797) (lf 828759099197227040) (lf 3391797) (lf 3391797))) (node (node (lf 4093812749) (lf 9297969756748374245422) (lf 4093812749) (lf 4093812749)) (node (lf 4765294659) (lf 1022408384273760268) (lf 4765294659) (lf 4765294659)) (node (lf 892971) (lf 1153035863212032012) (lf 892971) (lf 892971)) (node (lf 3162463) (lf 990896382766727206) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1335443) (lf 138549069406332) (lf 1153049060572987452) (lf 1335443)) (node (lf 1433771) (lf 1135006070466052148) (lf 1433771) (lf 1433771)) (node (lf 121510062301381) (lf 1022407286104293408) (lf 121510062301381) (lf 121510062301381)) (node (lf 8389566565) (lf 990882087907393556) (lf 8389566565) (lf 8389566565))) (node (node (lf 81605370723237347941498886) (lf 117654589980677) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 434227) (lf 9372080998813587701818) (lf 434227) (lf 434227)) (node (lf 12544308436063486623812) (lf 127558584041576) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 3547567) (lf 6493974574551758274586) (lf 3547567) (lf 3547567))) (node (node (lf 98966248267908) (lf 1026932875830526028) (lf 98966248267908) (lf 98966248267908)) (node (lf 9224227824150619963546) (lf 125351842578516) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1153042465383121056) (lf 7231790286609372577804) (lf 1153042465383121056) (lf 1153042465383121056)) (node (lf 3375425) (lf 7231970441589584003104) (lf 3375425) (lf 3375425))) (node (node (lf 855771900802187406) (lf 918829989012013102) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 918844288368394372) (lf 1022399588314824718) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1958059) (lf 1153006176531857422) (lf 1958059) (lf 1958059)) (node (lf 3506535) (lf 7305757426680649449520) (lf 3506535) (lf 3506535)))) (node (node (node (lf 581639) (lf 1135002772535476270) (lf 120959433162820) (lf 581639)) (node (lf 12685025421) (lf 1135006070466199604) (lf 12685025421) (lf 12685025421)) (node (lf 44535523106831) (lf 140752723378208) (lf 44535523106831) (lf 44535523106831)) (node (lf 1024123) (lf 7969840197942238478356) (lf 1024123) (lf 1024123))) (node (node (lf 3288473615) (lf 125353251962980) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025196665124454420) (lf 1026932872743518284) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 135804250415303) (lf 140752723607612) (lf 135804250415303) (lf 135804250415303)) (node (lf 3178773) (lf 792718203121172506) (lf 3178773) (lf 3178773))) (node (node (lf 5972959257) (lf 10604036180) (lf 5972959257) (lf 5972959257)) (node (lf 16980091061) (lf 9298185951520720978006) (lf 16980091061) (lf 16980091061)) (node (lf 9003074085041039229092) (lf 828750301761896460) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3342663) (lf 8560226086891635212320) (lf 3342663) (lf 3342663))) (node (node (lf 12013887651) (lf 963865983809404974) (lf 12013887651) (lf 12013887651)) (node (lf 7896134315035445444742) (lf 1022413882368851988) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 2072813) (lf 855785093800116238) (lf 2072813) (lf 2072813)) (node (lf 3506547) (lf 120958090985520) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1646727) (lf 102263641767994) (lf 1044956073788506192) (lf 1646727)) (node (lf 34637904994319) (lf 8412643141396086767674) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071971074416656526) (lf 1022424878693253158) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 141304224653501) (lf 1153035863748902932) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 14027071633) (lf 95668115505198) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 8412679181188222074958) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14564384969) (lf 1022435875957178438) (lf 14564384969) (lf 14564384969)) (node (lf 3195173) (lf 1153030366593335322) (lf 3195173) (lf 3195173))) (node (node (lf 102815008776339) (lf 125354929684580) (lf 102815008776339) (lf 102815008776339)) (node (lf 140200551768223) (lf 139646433362010) (lf 140200551768223) (lf 140200551768223)) (node (lf 7047274537) (lf 846777894411141132) (lf 7047274537) (lf 7047274537)) (node (lf 3473749) (lf 1153024869706203172) (lf 3473749) (lf 3473749))) (node (node (lf 3154436131) (lf 1135002771931316270) (lf 3154436131) (lf 3154436131)) (node (lf 13490512069) (lf 1022401787874983958) (lf 13490512069) (lf 13490512069)) (node (lf 139654017433774) (lf 1153035863346249742) (lf 139654017433774) (lf 139654017433774)) (node (lf 3473789) (lf 1044939579503476798) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 286731) (lf 10603888647) (lf 1153025970828460092) (lf 286731)) (node (lf 12416524453) (lf 927840484922605620) (lf 12416524453) (lf 12416524453)) (node (lf 927853687049044106) (lf 1022420479841370138) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023603) (lf 828750302298767380) (lf 2023603) (lf 2023603))) (node (node (lf 11476885643) (lf 125353251864660) (lf 11476885643) (lf 11476885643)) (node (lf 8781505959233624260750) (lf 102262098313274) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933443) (lf 103366442049596) (lf 5704933443) (lf 5704933443)) (node (lf 1153061709118619838) (lf 101165136855062) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 3556941843) (lf 927843788423544890) (lf 3556941843) (lf 3556941843)) (node (lf 94905178124558541550665770) (lf 117653784674388) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17248788689) (lf 140753059471464) (lf 17248788689) (lf 17248788689)) (node (lf 3359031) (lf 990888685782564896) (lf 3359031) (lf 3359031))) (node (node (lf 88521357615255) (lf 837765193840148526) (lf 88521357615255) (lf 88521357615255)) (node (lf 14161600707) (lf 1022420478901846028) (lf 14161600707) (lf 14161600707)) (node (lf 811083) (lf 140752253452300) (lf 811083) (lf 811083)) (node (lf 3318163) (lf 990906278371524646) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1089541) (lf 837765197128482862) (lf 1153035866567475262) (lf 1089541)) (node (lf 11745452195) (lf 963869283820683316) (lf 11745452195) (lf 11745452195)) (node (lf 130306155323533) (lf 124806919094304) (lf 130306155323533) (lf 130306155323533)) (node (lf 7852564533) (lf 990888684977258516) (lf 7852564533) (lf 7852564533))) (node (node (lf 96217938911371) (lf 117655261069319) (lf 96217938911371) (lf 96217938911371)) (node (lf 417811) (lf 927853680941187148) (lf 417811) (lf 417811)) (node (lf 52232775721043) (lf 17181925560) (lf 52232775721043) (lf 52232775721043)) (node (lf 3227913) (lf 7969714100451206758426) (lf 3227913) (lf 3227913))) (node (node (lf 118208171548823) (lf 1144026466142371916) (lf 118208171548823) (lf 118208171548823)) (node (lf 4094124085) (lf 138546787434580) (lf 4094124085) (lf 4094124085)) (node (lf 1859779) (lf 666609716973174796) (lf 1859779) (lf 1859779)) (node (lf 3522881) (lf 990895282852429856) (lf 3522881) (lf 3522881))) (node (node (lf 270361) (lf 927837186790375470) (lf 270361) (lf 270361)) (node (lf 1026932878649892996) (lf 1022413881966198798) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1663147) (lf 6936696425724523053070) (lf 1663147) (lf 1663147)) (node (lf 3457387) (lf 846773493277622320) (lf 3457387) (lf 3457387)))) (node (node (node (lf 1630343) (lf 1026919680013271092) (lf 990906280519008326) (lf 1630343)) (node (lf 15906349221) (lf 9372080995515052818484) (lf 15906349221) (lf 15906349221)) (node (lf 100949364644900102929432590) (lf 1022420480512458788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2072827) (lf 1153024868632461332) (lf 2072827) (lf 2072827))) (node (node (lf 5435957261) (lf 7517028357) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740181) (lf 1135019264605732940) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116066455) (lf 124809335259198) (lf 135804116066455) (lf 135804116066455)) (node (lf 3326229) (lf 120958628347930) (lf 3326229) (lf 3326229))) (node (node (lf 14563877015) (lf 117658348109910) (lf 14563877015) (lf 14563877015)) (node (lf 4228341807) (lf 1144031961552830550) (lf 4228341807) (lf 4228341807)) (node (lf 57731273252903) (lf 7969714092754625363980) (lf 57731273252903) (lf 57731273252903)) (node (lf 3490125) (lf 140752253616160) (lf 3490125) (lf 3490125))) (node (node (lf 10773132748219717271556) (lf 9298122879135705120814) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 963883583311200390) (lf 1022420479438716948) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 8523751535) (lf 101164599984142) (lf 8523751535) (lf 8523751535)) (node (lf 3408249) (lf 1153049059767681072) (lf 3408249) (lf 3408249)))) (node (node (node (lf 1646725) (lf 102263507779642) (lf 1153049061915164752) (lf 1646725)) (node (lf 97318524510351) (lf 9371873833230728282170) (lf 97318524510351) (lf 97318524510351)) (node (lf 62127843434573) (lf 124809335062566) (lf 62127843434573) (lf 62127843434573)) (node (lf 9445872513900345131228) (lf 140752253517844) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1543675923) (lf 95668115652654) (lf 1543675923) (lf 1543675923)) (node (lf 3422871575) (lf 9371909873022863589454) (lf 3422871575) (lf 3422871575)) (node (lf 12765696389844703002650) (lf 140752723689542) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3162407) (lf 990910675612794906) (lf 3162407) (lf 3162407))) (node (node (lf 102265185853586) (lf 138549069316198) (lf 102265185853586) (lf 102265185853586)) (node (lf 1144019321196232862) (lf 1135032458745348196) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 7584161865) (lf 972878683977744396) (lf 7584161865) (lf 7584161865)) (node (lf 3490135) (lf 6936768496512700645414) (lf 3490135) (lf 3490135))) (node (node (lf 783718705347707014) (lf 9372080992216517935150) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399365) (lf 124806919012374) (lf 14027399365) (lf 14027399365)) (node (lf 13577312605488510992432) (lf 1044913185855619086) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3383707) (lf 140750643200068) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 1138821) (lf 10604036101) (lf 1153035866433257532) (lf 1138821)) (node (lf 15637881001) (lf 927840486801653812) (lf 15637881001) (lf 15637881001)) (node (lf 12249124497688531386380) (lf 1022431474957811738) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 1859763) (lf 7674566191972782178324) (lf 1859763) (lf 1859763))) (node (node (lf 9887797105876965343236) (lf 8926396500) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7583703087) (lf 1026922977138868282) (lf 7583703087) (lf 7583703087)) (node (lf 6107586579) (lf 114361558130768) (lf 6107586579) (lf 6107586579)) (node (lf 17249059068) (lf 1153024868766679062) (lf 17249059068) (lf 17249059068))) (node (node (lf 46732801155093) (lf 1026922980225876026) (lf 46732801155093) (lf 46732801155093)) (node (lf 94905178124557991190806554) (lf 1135024762163740756) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564335777) (lf 990869992742436876) (lf 14564335777) (lf 14564335777)) (node (lf 3522871) (lf 855785095008075808) (lf 3522871) (lf 3522871))) (node (node (lf 105014166282391) (lf 837765195048108078) (lf 105014166282391) (lf 105014166282391)) (node (lf 46734412161093) (lf 1022431474018287628) (lf 46734412161093) (lf 46734412161093)) (node (lf 109412288176133264657432618) (lf 990873291411587086) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3391845) (lf 936849889374634032) (lf 3391845) (lf 3391845)))) (node (node (node (lf 565253) (lf 95666437783598) (lf 140752253861950) (lf 565253)) (node (lf 12550758539) (lf 98963563429940) (lf 12550758539) (lf 12550758539)) (node (lf 8707854109071898132676) (lf 1022424878290599968) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16443547829) (lf 882806691967041556) (lf 16443547829) (lf 16443547829))) (node (node (lf 6420178585566483398790) (lf 125353251864666) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550824099) (lf 112157031825484) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 1022431477239513148) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 1153009475872096282) (lf 3195149) (lf 3195149))) (node (node (lf 963853893275631750) (lf 1026933975342153806) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8389107771) (lf 1144052852273938516) (lf 8389107771) (lf 8389107771)) (node (lf 107598678076773038304280644) (lf 5903651734897633214476) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227973) (lf 990896382364074016) (lf 3227973) (lf 3227973))) (node (node (lf 88521290481808) (lf 9371873826633658515502) (lf 88521290481808) (lf 88521290481808)) (node (lf 56630687948871) (lf 124809334865934) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584194637) (lf 828753600431046670) (lf 7584194637) (lf 7584194637)) (node (lf 3408241) (lf 1153025970023153712) (lf 3408241) (lf 3408241)))) (node (node (node (lf 598033) (lf 98963563118599) (lf 120959567380550) (lf 598033)) (node (lf 1062952877965000868) (lf 8412634134196832010298) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 131405666967751) (lf 1022431475628900388) (lf 131405666967751) (lf 131405666967751)) (node (lf 1711436586065756268) (lf 7674728321559367811092) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 9731956877) (lf 139646433280005) (lf 9731956877) (lf 9731956877)) (node (lf 134702859493557) (lf 9372081008709192351820) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076770979996205891734) (lf 1022425980218163268) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3277079) (lf 990895282449776666) (lf 3277079) (lf 3277079))) (node (node (lf 12416458905) (lf 1135024764445753430) (lf 12416458905) (lf 12416458905)) (node (lf 8523341871) (lf 125351171489882) (lf 8523341871) (lf 8523341871)) (node (lf 1908841) (lf 1153009474932572172) (lf 1908841) (lf 1908841)) (node (lf 3178833) (lf 990883188492779556) (lf 3178833) (lf 3178833))) (node (node (lf 12148056227) (lf 95665028546606) (lf 12148056227) (lf 12148056227)) (node (lf 5973286983) (lf 1022435872601735188) (lf 5973286983) (lf 5973286983)) (node (lf 7449927759) (lf 1153024868229808142) (lf 7449927759) (lf 7449927759)) (node (lf 3506553) (lf 972880885953790012) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1384601) (lf 1144016568860000314) (lf 17181671518) (lf 1384601)) (node (lf 105015240155279) (lf 102261427175482) (lf 105015240155279) (lf 105015240155279)) (node (lf 12396576851988690042896) (lf 124806919225392) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089087) (lf 990876590483390486) (lf 2089087) (lf 2089087))) (node (node (lf 5570256915) (lf 837768497341087796) (lf 5570256915) (lf 5570256915)) (node (lf 170427658059798) (lf 1135020364117262414) (lf 170427658059798) (lf 170427658059798)) (node (lf 16980353229) (lf 1044959922079203408) (lf 16980353229) (lf 16980353229)) (node (lf 3326247) (lf 140747823890458) (lf 3326247) (lf 3326247))) (node (node (lf 2214813709) (lf 1144052854421438588) (lf 2214813709) (lf 2214813709)) (node (lf 4228259873) (lf 139646433362022) (lf 4228259873) (lf 4228259873)) (node (lf 15638233256) (lf 7674692288364302270476) (lf 15638233256) (lf 15638233256)) (node (lf 3277145) (lf 846777896155971622) (lf 3277145) (lf 3277145))) (node (node (lf 1384489) (lf 837768492777685044) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 1022431474689376278) (lf 15638077641) (lf 15638077641)) (node (lf 958515) (lf 7305586274501646270484) (lf 958515) (lf 958515)) (node (lf 3506559) (lf 120960239206480) (lf 3506559) (lf 3506559))))) (node (node (node (node (lf 1204359) (lf 10604118023) (lf 1044956072446328892) (lf 1204359)) (node (lf 3959808043) (lf 98962086985780) (lf 3959808043) (lf 3959808043)) (node (lf 114912724082829) (lf 124804905287706) (lf 114912724082829) (lf 114912724082829)) (node (lf 1024117) (lf 8560009907512451268628) (lf 1024117) (lf 1024117))) (node (node (lf 1171471) (lf 139646433132549) (lf 1171471) (lf 1171471)) (node (lf 11879702697) (lf 1135009369001082938) (lf 11879702697) (lf 11879702697)) (node (lf 48933972369477) (lf 15235514552) (lf 48933972369477) (lf 48933972369477)) (node (lf 3260675) (lf 1153035863883120662) (lf 3260675) (lf 3260675))) (node (node (lf 810731505810817156) (lf 1144016570537721914) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911276699) (lf 7516930132) (lf 105015911276699) (lf 105015911276699)) (node (lf 120960776274080) (lf 6493920523659648335884) (lf 120960776274080) (lf 120960776274080)) (node (lf 3473723) (lf 101165807943712) (lf 3473723) (lf 3473723))) (node (node (lf 105014032031887) (lf 918829987132964910) (lf 105014032031887) (lf 105014032031887)) (node (lf 97926681079912863791333380) (lf 124803965763596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1941675) (lf 7305586271203111387150) (lf 1941675) (lf 1941675)) (node (lf 3359079) (lf 1044936280431722544) (lf 3359079) (lf 3359079)))) (node (node (node (lf 1613957) (lf 95664357097477) (lf 1153030369411907652) (lf 1613957)) (node (lf 11476967565) (lf 1026919678603984948) (lf 11476967565) (lf 11476967565)) (node (lf 8707854107422429315212) (lf 124809335013408) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 206715971502168) (lf 1044936278552674324) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 7600842271574514024582) (lf 139646433181701) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 29140480991253) (lf 963882477289128012) (lf 29140480991253) (lf 29140480991253)) (node (lf 12617969311018801217558) (lf 138003474776124) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 3211535) (lf 6936768489915630878746) (lf 3211535) (lf 3211535))) (node (node (lf 2214797335) (lf 1144027565653999694) (lf 2214797335) (lf 2214797335)) (node (lf 8389107765) (lf 1135024762163773526) (lf 8389107765) (lf 8389107765)) (node (lf 134705812644005) (lf 693631314737446924) (lf 134705812644005) (lf 134705812644005)) (node (lf 3211591) (lf 990899680899006496) (lf 3211591) (lf 3211591))) (node (node (lf 11208532131) (lf 95664357408814) (lf 11208532131) (lf 11208532131)) (node (lf 98531217821735768226848774) (lf 1022401787740766228) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16980484325) (lf 7674638246268285353998) (lf 16980484325) (lf 16980484325)) (node (lf 3359091) (lf 990906279042613296) (lf 3359091) (lf 3359091)))) (node (node (node (lf 79791760605869320014184452) (lf 1144013269854748679) (lf 1153049061244076102) (lf 79791760605869320014184452)) (node (lf 1062952877964951692) (lf 9371864826031473524794) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 131405532684431) (lf 140752723410980) (lf 131405532684431) (lf 131405532684431)) (node (lf 14020088513050675347516) (lf 1153029266679037972) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805715085) (lf 810743601041932334) (lf 10805715085) (lf 10805715085)) (node (lf 103915996881045) (lf 113256543453262) (lf 103915996881045) (lf 103915996881045)) (node (lf 5973401685) (lf 124807723860036) (lf 5973401685) (lf 5973401685)) (node (lf 3440925) (lf 990899680496353306) (lf 3440925) (lf 3440925))) (node (node (lf 3959644179) (lf 10604118106) (lf 3959644179) (lf 3959644179)) (node (lf 8523341871) (lf 7517028442) (lf 8523341871) (lf 8523341871)) (node (lf 7584161895) (lf 828759097855049740) (lf 7584161895) (lf 7584161895)) (node (lf 3342673) (lf 882806693040783396) (lf 3342673) (lf 3342673))) (node (node (lf 15369412773) (lf 1026916380069101614) (lf 15369412773) (lf 15369412773)) (node (lf 7047028805) (lf 124804502634516) (lf 7047028805) (lf 7047028805)) (node (lf 7449731119) (lf 990900779202691086) (lf 7449731119) (lf 7449731119)) (node (lf 3375485) (lf 140750106329148) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1006739467) (lf 112159112429644) (lf 1006739467) (lf 1006739467)) (node (lf 105015105872015) (lf 963872580879171642) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027448525) (lf 1022431476434206768) (lf 14027448525) (lf 14027448525)) (node (lf 14093884496544365527102) (lf 990879889018322966) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 14161191059) (lf 963869286907691060) (lf 14161191059) (lf 14161191059)) (node (lf 12416614568) (lf 9298185947122674466894) (lf 12416614568) (lf 12416614568)) (node (lf 69825364451407) (lf 1044959922616074328) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244337) (lf 8560027928508030550048) (lf 3244337) (lf 3244337))) (node (node (lf 4093861901) (lf 7896017207143898185774) (lf 4093861901) (lf 4093861901)) (node (lf 1441185969645944864) (lf 1022399588180606988) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 128108407095464) (lf 1153024868095590412) (lf 128108407095464) (lf 128108407095464)) (node (lf 3440987) (lf 1044936279760633894) (lf 3440987) (lf 3440987))) (node (node (lf 3288670245) (lf 9371783757939645825076) (lf 3288670245) (lf 3288670245)) (node (lf 5302231115) (lf 1044959918186889238) (lf 5302231115) (lf 5302231115)) (node (lf 13651140117477859147826) (lf 6936669407425293664276) (lf 13651140117477859147826) (lf 13651140117477859147826)) (node (lf 95668115193861) (lf 120960776077400) (lf 95668115193861) (lf 95668115193861)))))) (node (node (node (node (node (lf 548869) (lf 113260301967438) (lf 17181671608) (lf 548869)) (node (lf 12416524455) (lf 918833287546896436) (lf 12416524455) (lf 12416524455)) (node (lf 13758980235) (lf 1022413882771505178) (lf 13758980235) (lf 13758980235)) (node (lf 2056439) (lf 1153006176934510612) (lf 2056439) (lf 2056439))) (node (node (lf 11476770955) (lf 113258758193230) (lf 11476770955) (lf 11476770955)) (node (lf 8781442908838841073806) (lf 9371909862027747311674) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 140754334122032) (lf 1728595) (lf 1728595)) (node (lf 140204310388927) (lf 6936768487716607623190) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 14161240211) (lf 1135006072748081204) (lf 14161240211) (lf 14161240211)) (node (lf 1531963) (lf 1135020364117442638) (lf 1531963) (lf 1531963)) (node (lf 14832836817) (lf 17181925596) (lf 14832836817) (lf 14832836817)) (node (lf 3424565) (lf 6936768493214165762080) (lf 3424565) (lf 3424565))) (node (node (lf 1279055281669750796) (lf 9371756733043346669614) (lf 1279055281669750796) (lf 1279055281669750796)) (node (lf 13356277955) (lf 1022413881831981068) (lf 13356277955) (lf 13356277955)) (node (lf 909411) (lf 990910674673270796) (lf 909411) (lf 909411)) (node (lf 3211615) (lf 1153025969352065062) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1597587) (lf 139648581017726) (lf 990899682912272446) (lf 1597587)) (node (lf 1400995) (lf 1144013269855010868) (lf 1400995) (lf 1400995)) (node (lf 114912724033677) (lf 1022408385615937568) (lf 114912724033677) (lf 114912724033677)) (node (lf 8389566549) (lf 990883187419037716) (lf 8389566549) (lf 8389566549))) (node (node (lf 9961593105863934074886) (lf 117654589980679) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 3959857203) (lf 927853679062138956) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623764) (lf 17181376611) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3383707) (lf 828750302701420570) (lf 3383707) (lf 3383707))) (node (node (lf 1237015) (lf 112160790069324) (lf 1237015) (lf 1237015)) (node (lf 9224218816401005428890) (lf 1135032458745249876) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 827491) (lf 7674512144379207122956) (lf 827491) (lf 827491)) (node (lf 3408193) (lf 7305757417884556427296) (lf 3408193) (lf 3408193))) (node (node (lf 855771900802154638) (lf 9371864819434403758126) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 8412634141899923931268) (lf 1022401787338113038) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859787) (lf 6125039686479826386958) (lf 1859787) (lf 1859787)) (node (lf 3539303) (lf 7674692308155511570480) (lf 3539303) (lf 3539303)))) (node (node (node (lf 1171591) (lf 837768495663366196) (lf 140752253911108) (lf 1171591)) (node (lf 15906349233) (lf 1144013269855158324) (lf 15906349233) (lf 15906349233)) (node (lf 52232238784527) (lf 140754333990944) (lf 52232238784527) (lf 52232238784527)) (node (lf 1040507) (lf 990895282047123476) (lf 1040507) (lf 1040507))) (node (node (lf 5435957263) (lf 125351842578439) (lf 5435957263) (lf 5435957263)) (node (lf 11363716799950764670996) (lf 9298185946023162839116) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 119311441649815) (lf 140754334220348) (lf 119311441649815) (lf 119311441649815)) (node (lf 3195157) (lf 1153018271965249562) (lf 3195157) (lf 3195157))) (node (node (lf 10268893333) (lf 10604118100) (lf 10268893333) (lf 10268893333)) (node (lf 138551150198964) (lf 9371972927815693402198) (lf 138551150198964) (lf 138551150198964)) (node (lf 8707908163813707907236) (lf 6936696424625011425292) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3375437) (lf 1153035864554209312) (lf 3375437) (lf 3375437))) (node (node (lf 8338730055520019054755) (lf 8412679163596036030510) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 927851487757353094) (lf 101165002678292) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 1941709) (lf 891813890819145742) (lf 1941709) (lf 1941709)) (node (lf 3539315) (lf 1044956071641022512) (lf 3539315) (lf 3539315)))) (node (node (node (lf 1187973) (lf 102263641817146) (lf 140752254009424) (lf 1187973)) (node (lf 34637770711055) (lf 927843784665448506) (lf 34637770711055) (lf 34637770711055)) (node (lf 1071971074416623758) (lf 1022425978204897318) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 141304224522429) (lf 990910675210141716) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14027202705) (lf 963865988372807726) (lf 14027202705) (lf 14027202705)) (node (lf 9002857884217955877012) (lf 963883576800755790) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384921) (lf 124809335324742) (lf 14564384921) (lf 14564384921)) (node (lf 3227941) (lf 990906277566218266) (lf 3227941) (lf 3227941))) (node (node (lf 102815008776331) (lf 1135032461027147876) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015844126878) (lf 1144052852273938522) (lf 105015844126878) (lf 105015844126878)) (node (lf 7584161893) (lf 855785093665898508) (lf 7584161893) (lf 7584161893)) (node (lf 3490133) (lf 990896382632509476) (lf 3490133) (lf 3490133))) (node (node (lf 6912598055) (lf 1144009971320274990) (lf 6912598055) (lf 6912598055)) (node (lf 14027399367) (lf 1022405086409916438) (lf 14027399367) (lf 14027399367)) (node (lf 62129722695761) (lf 972855591146553358) (lf 62129722695761) (lf 62129722695761)) (node (lf 3506557) (lf 140750240546878) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 548875) (lf 10604306516) (lf 1153029269363392572) (lf 548875)) (node (lf 15637749925) (lf 7896134304032744914996) (lf 15637749925) (lf 15637749925)) (node (lf 1679437) (lf 1022421579353014298) (lf 1679437) (lf 1679437)) (node (lf 2056419) (lf 6936696429023057936404) (lf 2056419) (lf 2056419))) (node (node (lf 13624369291) (lf 6845792261) (lf 13624369291) (lf 13624369291)) (node (lf 1450033) (lf 1135009369000984634) (lf 1450033) (lf 1450033)) (node (lf 5704933395) (lf 104465953480766) (lf 5704933395) (lf 5704933395)) (node (lf 1153061709118554302) (lf 1044936278686892054) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 5704425491) (lf 102265185271866) (lf 5704425491) (lf 5704425491)) (node (lf 94905178124558541550665754) (lf 1026938369496236116) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832771233) (lf 5903597691702104670220) (lf 14832771233) (lf 14832771233)) (node (lf 3408183) (lf 792721501656055840) (lf 3408183) (lf 3408183))) (node (node (lf 88521357615247) (lf 7896044228741662457902) (lf 88521357615247) (lf 88521357615247)) (node (lf 14161633475) (lf 1022421578413490188) (lf 14161633475) (lf 14161633475)) (node (lf 811051) (lf 140746884366348) (lf 811051) (lf 811051)) (node (lf 3342687) (lf 140752253665318) (lf 3342687) (lf 3342687)))) (node (node (node (lf 106501) (lf 918829990421299246) (lf 1153040264614051902) (lf 106501)) (node (lf 12550791339) (lf 9298122882434240004148) (lf 12550791339) (lf 12550791339)) (node (lf 121509793800333) (lf 846764697520144416) (lf 121509793800333) (lf 121509793800333)) (node (lf 7852433461) (lf 1153018271562596372) (lf 7852433461) (lf 7852433461))) (node (node (lf 113810124955787) (lf 117656804786262) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550840499) (lf 9298086866831360507980) (lf 12550840499) (lf 12550840499)) (node (lf 48934106587207) (lf 855787289937690684) (lf 48934106587207) (lf 48934106587207)) (node (lf 3260681) (lf 990879889286758426) (lf 3260681) (lf 3260681))) (node (node (lf 118208171532435) (lf 113260301549646) (lf 118208171532435) (lf 118208171532435)) (node (lf 499771) (lf 139646433280084) (lf 499771) (lf 499771)) (node (lf 1859747) (lf 8559955859918876213260) (lf 1859747) (lf 1859747)) (node (lf 3547567) (lf 846764697184600096) (lf 3547567) (lf 3547567))) (node (node (lf 270353) (lf 927837187595681838) (lf 270353) (lf 270353)) (node (lf 1630279) (lf 124806918946830) (lf 1630279) (lf 1630279)) (node (lf 9224444023323630321834) (lf 7305631307199385174030) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3539307) (lf 8560136023695180660784) (lf 3539307) (lf 3539307)))) (node (node (node (lf 139271) (lf 98962892029957) (lf 8560226107782356140102) (lf 139271)) (node (lf 15906152589) (lf 918836584202731578) (lf 15906152589) (lf 15906152589)) (node (lf 100949364644899552838074382) (lf 1022421580024102948) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2089211) (lf 990896381558767636) (lf 2089211) (lf 2089211))) (node (node (lf 3288604689) (lf 8926396518) (lf 3288604689) (lf 3288604689)) (node (lf 103915996995733) (lf 1144026463994691660) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108004270019068102) (lf 138003474792510) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 3162391) (lf 140749837647898) (lf 3162391) (lf 3162391))) (node (node (lf 10805780629) (lf 1026938373388664918) (lf 10805780629) (lf 10805780629)) (node (lf 8523341883) (lf 1135024762163953750) (lf 8523341883) (lf 8523341883)) (node (lf 13208364209916567371846) (lf 990879888347234316) (lf 13208364209916567371846) (lf 13208364209916567371846)) (node (lf 3440975) (lf 140748226543648) (lf 3440975) (lf 3440975))) (node (node (lf 10773348921001831055364) (lf 9371909855430677545006) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1646665) (lf 1022424877485293588) (lf 1646665) (lf 1646665)) (node (lf 7584211023) (lf 1044936278150021134) (lf 7584211023) (lf 7584211023)) (node (lf 3424633) (lf 855787295641944124) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1253521) (lf 102263641997370) (lf 120960775340120) (lf 1253521)) (node (lf 105015240155303) (lf 963872580610719802) (lf 105015240155303) (lf 105015240155303)) (node (lf 62127843434569) (lf 124805710594086) (lf 62127843434569) (lf 62127843434569)) (node (lf 9445872513900345131196) (lf 140747421237268) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1812111379) (lf 95668115734574) (lf 1812111379) (lf 1812111379)) (node (lf 4228177943) (lf 1026933971449757774) (lf 4228177943) (lf 4228177943)) (node (lf 12765696389844702937114) (lf 1022435876628267088) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3211559) (lf 120956614590490) (lf 3211559) (lf 3211559))) (node (node (lf 102265185853578) (lf 139648580960358) (lf 102265185853578) (lf 102265185853578)) (node (lf 139650795946142) (lf 1144039658134306916) (lf 139650795946142) (lf 139650795946142)) (node (lf 7584161833) (lf 120958628233228) (lf 7584161833) (lf 7584161833)) (node (lf 3178841) (lf 990888686185218086) (lf 3178841) (lf 3178841))) (node (node (lf 92370185240710) (lf 7527109350565335220276) (lf 92370185240710) (lf 92370185240710)) (node (lf 14564270277) (lf 1022420479572934678) (lf 14564270277) (lf 14564270277)) (node (lf 13577312605488510795824) (lf 140747018584078) (lf 13577312605488510795824) (lf 13577312605488510795824)) (node (lf 3408255) (lf 936857586492899398) (lf 3408255) (lf 3408255))))) (node (node (node (node (lf 1204357) (lf 10604306534) (lf 972880879913992252) (lf 1204357)) (node (lf 8560118009301034123428) (lf 9298086853637220974644) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12249124496039062568972) (lf 1022435873004388378) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1728691) (lf 7969714097152671875092) (lf 1728691) (lf 1728691))) (node (node (lf 13758472331) (lf 9060614228) (lf 13758472331) (lf 13758472331)) (node (lf 7583703081) (lf 9298185936127558189114) (lf 7583703081) (lf 7583703081)) (node (lf 14430134467) (lf 124808529903696) (lf 14430134467) (lf 14430134467)) (node (lf 3162371) (lf 990896381692985366) (lf 3162371) (lf 3162371))) (node (node (lf 5704687637) (lf 102265185419322) (lf 5704687637) (lf 5704687637)) (node (lf 105016045559987) (lf 1144031961552699476) (lf 105016045559987) (lf 105016045559987)) (node (lf 17248755873) (lf 5682263784414951669772) (lf 17248755873) (lf 17248755873)) (node (lf 3359035) (lf 936849888300892192) (lf 3359035) (lf 3359035))) (node (node (lf 105014166282383) (lf 837765195719196718) (lf 105014166282383) (lf 105014166282383)) (node (lf 55531042054213) (lf 1022435872064864268) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958125) (lf 666610816484802574) (lf 1958125) (lf 1958125)) (node (lf 3424613) (lf 972878686393663536) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1155205) (lf 95663149137927) (lf 140750239809598) (lf 1155205)) (node (lf 12685025451) (lf 1135006070466101300) (lf 12685025451) (lf 12685025451)) (node (lf 8117504253868195217548) (lf 1022425977802244128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 138554908639412) (lf 936849887495585812) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 7600770206283894702214) (lf 6845841413) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550824083) (lf 112157702914124) (lf 12550824083) (lf 12550824083)) (node (lf 48934106488855) (lf 1022435875286089788) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 990882088310046746) (lf 3244301) (lf 3244301))) (node (node (lf 963857191877664902) (lf 113260301697102) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 499765) (lf 1026938369496268886) (lf 499765) (lf 499765)) (node (lf 107598678076773038304280612) (lf 6936669403027247153164) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260741) (lf 8560145022098342395936) (lf 3260741) (lf 3260741))) (node (node (lf 1335331) (lf 963865983540953134) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 124804099981326) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8389501029) (lf 990883187016384526) (lf 8389501029) (lf 8389501029)) (node (lf 3441009) (lf 990899681972748336) (lf 3441009) (lf 3441009)))) (node (node (node (lf 335897) (lf 1135006070465789957) (lf 140752253927494) (lf 335897)) (node (lf 1062946280492531852) (lf 918836585410691130) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 114912858267791) (lf 124809335046180) (lf 114912858267791) (lf 114912858267791)) (node (lf 14020088513050675347516) (lf 7969876226739257507860) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 10805715087) (lf 138546787516421) (lf 10805715087) (lf 10805715087)) (node (lf 101716973625493) (lf 963883575726997582) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108004270018969750) (lf 1022431477776384068) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 3293463) (lf 1153024869035114522) (lf 3293463) (lf 3293463))) (node (node (lf 14563942553) (lf 1144031963700510806) (lf 14563942553) (lf 14563942553)) (node (lf 4228341807) (lf 125351842578522) (lf 4228341807) (lf 4228341807)) (node (lf 62129454243941) (lf 828752500785184780) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211601) (lf 828759099465662500) (lf 3211601) (lf 3211601))) (node (node (lf 15369281699) (lf 1135002771931217966) (lf 15369281699) (lf 15369281699)) (node (lf 7047028807) (lf 124809334915092) (lf 7047028807) (lf 7047028807)) (node (lf 7449927727) (lf 990896381156114446) (lf 7449927727) (lf 7449927727)) (node (lf 3539321) (lf 120958897029180) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1646745) (lf 1144016568994218042) (lf 140753059414120) (lf 1646745)) (node (lf 131404458762415) (lf 102262098264122) (lf 131404458762415) (lf 131404458762415)) (node (lf 101553901283135817486237712) (lf 1022420481317765168) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 1720444884832075870) (lf 1153006177068728342) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 10134659219) (lf 918833290633904180) (lf 10134659219) (lf 10134659219)) (node (lf 170428463366166) (lf 1144027563506221134) (lf 170428463366166) (lf 170428463366166)) (node (lf 16913244364) (lf 140752723771472) (lf 16913244364) (lf 16913244364)) (node (lf 3440943) (lf 1153049058291286042) (lf 3440943) (lf 3440943))) (node (node (lf 4093911067) (lf 6862999539014284247086) (lf 4093911067) (lf 4093911067)) (node (lf 4094042145) (lf 1144052852273938544) (lf 4094042145) (lf 4094042145)) (node (lf 128108407095464) (lf 990895281510252556) (lf 128108407095464) (lf 128108407095464)) (node (lf 3293529) (lf 855785095410728998) (lf 3293529) (lf 3293529))) (node (node (lf 2751782949) (lf 837768493582991412) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 1022435872735952918) (lf 15638143177) (lf 15638143177)) (node (lf 811091) (lf 990874391325884436) (lf 811091) (lf 811091)) (node (lf 3539327) (lf 114361558089808) (lf 3539327) (lf 3539327))))) (node (node (node (node (lf 1204363) (lf 10604306544) (lf 140752253845564) (lf 1204363)) (node (lf 3154468875) (lf 1026919677798547508) (lf 3154468875) (lf 3154468875)) (node (lf 121509793849541) (lf 1044959918455324698) (lf 121509793849541) (lf 121509793849541)) (node (lf 958565) (lf 1153009475469443092) (lf 958565) (lf 958565))) (node (node (lf 43433863553039) (lf 139646903238740) (lf 43433863553039) (lf 43433863553039)) (node (lf 11879702673) (lf 1144016568390041658) (lf 11879702673) (lf 11879702673)) (node (lf 48933972369429) (lf 14765457531) (lf 48933972369429) (lf 48933972369429)) (node (lf 3326211) (lf 1153040261929697302) (lf 3326211) (lf 3326211))) (node (node (lf 83572884127876) (lf 112160789921868) (lf 83572884127876) (lf 83572884127876)) (node (lf 105015911211163) (lf 138546787336276) (lf 105015911211163) (lf 105015911211163)) (node (lf 140752254075040) (lf 828743704692031500) (lf 140752254075040) (lf 140752254075040)) (node (lf 3506491) (lf 1044936279357980704) (lf 3506491) (lf 3506491))) (node (node (lf 105014031999119) (lf 7896125293534955274286) (lf 105014031999119) (lf 105014031999119)) (node (lf 97926681115941660810297348) (lf 1044959917515800588) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1958115) (lf 1153003977508569102) (lf 1958115) (lf 1958115)) (node (lf 3408231) (lf 140749837828144) (lf 3408231) (lf 3408231)))) (node (node (node (lf 122887) (lf 95666437931054) (lf 7969930296323065118788) (lf 122887)) (node (lf 12684976269) (lf 9298185932829023305780) (lf 12684976269) (lf 12684976269)) (node (lf 8707854109071898083468) (lf 138003474546720) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 25233883240) (lf 140749837598740) (lf 25233883240) (lf 25233883240))) (node (node (lf 1187857) (lf 139646433181703) (lf 1187857) (lf 1187857)) (node (lf 33538661720085) (lf 112157702963276) (lf 33538661720085) (lf 33538661720085)) (node (lf 12617996332616565440534) (lf 124807186989116) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 3244303) (lf 7010555466210603302938) (lf 3244303) (lf 3244303))) (node (node (lf 5972893719) (lf 117658348077140) (lf 5972893719) (lf 5972893719)) (node (lf 12685107381) (lf 1144031961552732246) (lf 12685107381) (lf 12685107381)) (node (lf 128108474179749) (lf 8559982881516640485388) (lf 128108474179749) (lf 128108474179749)) (node (lf 3227975) (lf 8560172043696106668064) (lf 3227975) (lf 3227975))) (node (node (lf 11476967587) (lf 95665028497454) (lf 11476967587) (lf 11476967587)) (node (lf 113812943986883) (lf 1022405086275698708) (lf 113812943986883) (lf 113812943986883)) (node (lf 15906676941) (lf 990888684574605326) (lf 15906676941) (lf 15906676941)) (node (lf 3391859) (lf 1153035865627951152) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1187975) (lf 918836587625283642) (lf 972891875030270032) (lf 1187975)) (node (lf 1433647) (lf 927843783457488954) (lf 1433647) (lf 1433647)) (node (lf 1071971074416656582) (lf 1022413883576811558) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 141304224719069) (lf 891794096388620308) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 11879456909) (lf 837765198806204462) (lf 11879456909) (lf 11879456909)) (node (lf 6936804533563976614036) (lf 113257214541902) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 5973385289) (lf 1044959921273897028) (lf 5973385289) (lf 5973385289)) (node (lf 3490077) (lf 990900780007997466) (lf 3490077) (lf 3490077))) (node (node (lf 3959644171) (lf 138549069316186) (lf 3959644171) (lf 3959644171)) (node (lf 105015911243935) (lf 138546787434586) (lf 105015911243935) (lf 105015911243935)) (node (lf 62129454243913) (lf 6936768482219049484300) (lf 62129454243913) (lf 62129454243913)) (node (lf 3375445) (lf 120958628429860) (lf 3375445) (lf 3375445))) (node (node (lf 8412526037914533249156) (lf 9298185929530488422446) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973352521) (lf 1044959918052671508) (lf 5973352521) (lf 5973352521)) (node (lf 17114718415) (lf 1153030365788028942) (lf 17114718415) (lf 17114718415)) (node (lf 3391869) (lf 936853188446388286) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1812045835) (lf 1135019265209892940) (lf 1812045835) (lf 1812045835)) (node (lf 131403384938639) (lf 8412679170193105797178) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027448521) (lf 124809335144496) (lf 14027448521) (lf 14027448521)) (node (lf 14093884496544365527102) (lf 8560009908611962896406) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 10403111059) (lf 98966650437684) (lf 10403111059) (lf 10403111059)) (node (lf 12416614552) (lf 9371972923417646891086) (lf 12416614552) (lf 12416614552)) (node (lf 69825364418639) (lf 140752723837016) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260721) (lf 828753601639006240) (lf 3260721) (lf 3260721))) (node (node (lf 2214764557) (lf 810743596478529582) (lf 2214764557) (lf 2214764557)) (node (lf 175926021586976) (lf 1022401787203895308) (lf 175926021586976) (lf 175926021586976)) (node (lf 909421) (lf 990896381021896716) (lf 909421) (lf 909421)) (node (lf 3473755) (lf 140749837746214) (lf 3473755) (lf 3473755))) (node (node (lf 7046766629) (lf 7600977391653600460852) (lf 7046766629) (lf 7046766629)) (node (lf 6107537483) (lf 140752723296278) (lf 6107537483) (lf 6107537483)) (node (lf 2023669) (lf 7674539170375017906196) (lf 2023669) (lf 2023669)) (node (lf 95668115922990) (lf 1044953873154637912) (lf 95668115922990) (lf 95668115922990)))))))
set_option maxRecDepth 524288 in
private def p33630 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xc9e32883268a8f14ac2a3454b8a56152a339c64d0ce519c632686708cdf1934337466d8c9a19b28d8c6452361445602591148d2f1a5c009438d879214b41c68618846b16a411a82330c3246ee24b8499005546e62d485a7012244028dbc5d30aa146d622891b387160f1a8d8c6490c8e2d9a8d7c04d09a13e1e293852916d137666ec82631f0d46b676381751ac546ae71f81731d9d45b6011840b22d946a66bf8e4f02fe3cd28d3c3e907de0e42731c17302fe34ea72fc15905f53626734817f1b11365e7318d97088a397a8d2c01b003a05aa8d1c5750f25468629485d703ce15428cfc6250b6e195e3228656a33b100483e519b82f2300283dd07b06f5466610e91408cb3191432c519783ce4612845c21d2115465670f81791aa9464e11b85aea323387c6aa81791d69463e24884fb09d91d463dd8750a31b13ec33b4d479a6e351c0bc8ea89a6f05cc0bf8d36a3171fa48c4c6a506f113062608618a30f0a9c16047998e264612384c7990f761c228c2c2a505e1460e37c871ca15342a42fe518183ee31c28bfc26d04ea0ca28bed0a30e491aee3dd8798814700fc3ec86bb014545ee01f80a2a2f3174c2a746ad8f921ab402e517788f245768ae805ca2bf01748af81cc8f2f1e5c3e887e284df09bc0f651758ede1b3e3ec86cea2e71e8c3bf516382aa458a3dfc7e10f7e17f23b8c7710d8f1f6c363517181da04a285ec64f217945be0a68130a2db0f24234516b85e61fc4388c7d10e211f063e887c10bf91c163f08704a2d31f6435d5153a2d2454c59e516989f613fc57a51678f461c723abc7570d6b1f6c35a516582ae458e071807aa2c301740e7915f8dca1aaa357c05d0d5e1dd28aed15d0d591dce3b9915d8f921d628adc2bb05f54566023828ca2af1afc373c7c90dcd455606d807a8f0341ec1bc467f82b201ea0b7c4fb092213b43c087910e3e1fd4188858b0cfd05b60b7801f02d9454e27e8aeaa2a341f431385830ca9453e0fe81cca233193c2f091188e431c8439787828cf7192c1ac867a8ed71f443b547538f221d4a856c64b02c242b28a6c72f0e411c4e38987a38f761e8a86ec64b06b243728a5c35321e1452685187dca28f07848a2c5ed22870a3c14251418c960d2c86e513f8ca219bc3028320a1c714a4871513d81b202da89dc3b50a9d44e61088304a26f100c21a513587e201ea899c6af00b944c632883610d1d44be3538676a25b173433b50df8676408a3d6c7ad0b291fae31c86888fbf191433d46a18d421f7a3bdc46d0bdd1a9e32487eb0fde1a9c35087dd0ef6437c2c1865aa2571944339860504520c9a894c22f0b5d449e328822f06c21784348860d065144960598464a247194411783610bc20c8430686908ef31fb43bc467d8c8e19f226bc65106c61a42268c4d70c16134233cc5db0c8e0d7433c512188161024015511f8c8e195486a911d8c8e174c33c45538a52154a88dc40321e544661b0868aa22f08241018544a22b14bc0f646a38d461e02889c4fd0c8e444432a87dd0d4e1fac396511189fa10042ec86470be619dc85084eaa21f1f843bd4407880e1014015510d8cee4286850877aa217009c0b5438f8c32023c1c78107005544261a185c504a9441e13782a0a20b155c2a851038f421fc2880c52d0a5e00aa87fc4ff0ced43f63f2874b8f761d2a87dc4f50b8619c287cc46b08c943de2f690f58fbe1f843da47b38aea1eca879c5c71df943c62e690ef8c8e19e2876c64706a619e2875cf391ca205fc6c050e9838607ca873c0b3045e0d7c14450e58a56170477e50d5a1aa1faa3d0c7d10f410bfe17f8594a1c70ed42a950e181be0a8286fc64909d617cc32c50dd85560c3286dc21d05560c5233bc6470ced436623585eaa1af1de486ac7ed0fb91be63dd86f8823b00dc868811c8d5f1ec435750d3870e0f1a174c03b040606f40ef42df85be181417450d181fa03ec30c50cf855e0c82866c3e708aa1212865c60d0c2e133a864cf0504023c7a863c03902a201ea7a2c20f0af13cfe102820304a93cee79d8f3f07b23d12862cc3707a630e279dc3e107ba3cea781c3e507ce10d277ec651045216ba000c00f0002128c1cd4ef99df23c0c0fb8efc9df307ec0ff8ef8a18703e408e436786ce17841b550c182aa06d285fc04d07d601ea7a3cf510bd23d1a85ec65106d542ee16882faa173026c85bc5c704a905a618c8168a16b0c0c03b857a8dcb1f6c37250b38406012c0de81eea163012c10381ef003201ea857c04b040a07c239dc7d90e7542b618985fb09e142ae114825b04aa0c9c04280df01351c5e32685bd0c6219ba32ed0ab0cba1f7435387170f7a0c342c785fca15716042c285fd061a42a63e087d10e35429e07b8122a14b178c23450a38fda1c5a850c6a10fdd427e1e1802aa13b0cdc1a9837aa13719441a185c50cdd426615782e6a12f068c13a81a08a8714ac2a150958da61f2435f472d8c8e176433b46a58d4a1cb2849c65b0b0a0c32848c3a30055423e323867aa1130c3c2fa9088a11b1fbc38cc7e10e31422e153830ca1130c442c28656a10f0fc42bd50858c8e1de43bd86a70d421f743f786550afe19da841c6bb0fb21d523d5c65104520c8217fc7e10f550bf617f807505f9420630e85bb0cad41fe3118640a0fb192424584eaa0f71c942bac7ed0fd515ce2b980790ae9) (ReplayFast.packedGroup 6 0x14da93fc2a50f8149f62c98314a4f718cc33752798b0a195a93bc22504b149d61128288a4e708942d75271891613b2937c5e106c21a42936c3990a7149ae0ee82e6846b0abc11a90cea4d310042ee844ea4cf0c6c30c51d58c6a4752932c65521aa423a931c235064d0bd60f382f4a4771a34347860d247549862df86350a85497e2c684eaa4bb020c015525b8bb6278a0b7c33502c205ba8ffc62923fd491e1559246a4b313742525257828e04c292ac1dd0a89494e0f391a10e271c4c17852518a521f02927c33d0c521962926c78f0c81492e35887dca4931ab435f5247854a27e2922c5ad04b1490e155830ea483053409b523fa47e29241998aa0a47f0cf419a89f8a47b1c2c2fe523b8b4a0c8291cc073074d0e3e3428683071e3bf291bc155060548d619d865aa4670abc1715231863205b2126c24d0b5d48be0a48130a45b07742e0854aa457160c32a5229868219ca913c5e30b5d48963c7871aa4470c641b55221855e18628aed15d08ed487e3f786a10ca948762db86250ca9486e11490cea433075412a47e189161f8290bc61d210b421427585830b12195486a8676a42718bc3e047e18c4e1f8484284eb0fde484a90ac72f0eb1484e2c48676a423136c31e520fa1aa195a906c6572417452418751cb89ea472a904c7c10efa13aa903c15105f50b3616681209cdf128c7375205a21e13aa901c1b50a4548061d7845ea3ff0cf432b51fd87361ce402e51fb8b7a18c433651f98c3e14d28fbd13b0c7a47d63b487caa3e708bc14647af8d461eba8e6c5bd239947c604580b4a3df1a843e651ed81fe052c09851eb8902148a8f4d151004e0f1a2bbc2150aed479e30f91e58ab218fa8f1c78f0ef94786144828b045a07ba8efc4bb0ed61df28eec1510241476e1178320817b022c05e51d98ab2453e2dc914ea2c7458c83e51d788fa13d429051d583ba0b828e9c7ef221e41f28e8d0d70cad1f8688786a10fc1473e367869ea39b18c42a151cb8b8619b28e4c08b016d471e23e840308bd47162f087eaa387178434751c18a6a12943b3879aa37f16ec32a51b78c3a45e62dd9179231f435c32a517f8bbe1faa8bcc49122e30ffc275516d880213aa8b1c4a50ec61df28a8c4d1099e1264098514f873214d286dc2130af542ee2ef86888e9f1d3c3b584baa173036405d44618b46118285ac387079142b62ac863c8d2f1a5c34f50ab89ba18f283ec3ff20f9424e32890aaa117191432e50898c8a424a69bc01b22d91fb61ff90ac82df192c0b747e18c8a454208ec14f02391f6e01b90b88fb3191484447d1842242d23e7c4fd0e591f2629491b68f8f19448bf47c5830234da3e1c64b21151ef602091708f7714a48bc426f809609ba3dcc21122c51ec6323918e8f3b00cc8a7435786ae436a000c3db00011e5610690ba82d302140b443118c960c4229ac5270a69153e294854e839f00cc0e741d1806607420e6c03303990e7601a839c873700d41cd439f806a0e7a04ac02f012904a60208128823300c408c40a1807e0282052c03f0149029e01f80a683d3010c0f443a1806a0e820e9c03303a50ee602283b8877701141dd43b7808a0eda1dec0450779154629485508e931f843a447618fc21d823c8c7e10f291ac63f686b08ed31fb43ce475b8fda1da2386c7ed0e191a763d8869c8e6f1ec439b46f18f621bc2374c7b10dd11ae63d886b88dff1ec437f46c18f621b023a0c7b10eb51cfe3d887408d371f2434d47358f921cd2369c7c90da51b263e486c88e5f1f2439f47158e5e1c52385c72f0e151b8639786e08edb1e443b647678f221d9a3a6c7910e991b7e3c886de8f5b1eec3d647a98f761ee23c7c7d10f9d1c1e3e887068ec71f443b147238e461e3a39cc7230e711d76391875c8e8b1c8c3a2478d8f1a1ea2380c78d0e011bce3c686f28dd71e3437546998fb61a62399c7db0e651a5e3ec86968f0b1f643c246ed8fb21bb22fec7c70bf91ebe3e285fc8d671f0c2fe46b18f7a17f22cac7af0b290176359805c8d571ac402e46a98d56017234fc6a900b9004e34f80128d3b1a74009469b8d36004a34cc699002546f61cc85b90c56105c049825b039214e2882c5cb0a524412186c64b06190c563258314861f192c18743138c960c4a32ac6450ca9196e322865aa103191484044ef8c9213ba279c64909e513ae32484ea89db192427644f18c9213c229bc5270a6d14e62938538a36701348d951b5809a46d28d3c52d234d45be024916ea27b011c89e51318bc244c23f5c64f0fd543a602590e8a22f14ac88b50d3809a434a884c2292211439e2f190e6a1f7193487d50ff8bb243fa867c651219d430e01c90c283db012c0f641ef809607ba0f9c04b03e50f2602683c8879b01341e643c7809a0f1a1e2c04d07890f2e02683ca8d1b193c346468b8c9e1a2a347c64f0d1d1a2632786888d23193c34841f1809607c2194c6510651026e01b809a838f14bc0e343918a5a0e42091c0390245047e01c811e8173011c05c40bd808e02f2853c039214d04ce0248132826b012409a4137809204da05dc047017502d602380b4816f011c05b412180720482098c0490261049601c81248a8b14ac2a245498a5615220efc03b03bd0e9e01e83a6874b00f41d243ab807a0eaa1d4c03d07510eb601e83ac8643194419043238ca20c8a192c6510649)) (q (ReplayFast.packedGroup 6 0x16a4a12825898bf317c64181f918e1317e10081fb18bd32d665a818117a550962cf85a708ca035404184f50135508e36a8128a8432f7c5e98bc5178617a45e8941f88861534580541d82e63072a0dcc3502e63042a0ccc3902e63052a09c0772825505e2f48c7ea82b14ac5a0856716911ece2d887b2a82701e41824ad7888612cc56b54118292503e0ca81b4a81b053c092540b827e12d48bac12922ea138a90ac4b32429502607c8122a80f0f4c35453e38a5614bc9f153fb868a0bf49fd5405a1461c0aa01c01f0135500609e8128a7ff01140208bf2961f14ac5888559161d4ff6304861309a54fee64e866719514fe629781eea7ef0c4c2c984f0a7eb083c12b51c18b720e648e053f399c2128c67f53f1986a128c61d53ef8a5614b41d4479986a246840f38798a7db10941f683a6a7c300e49f053eb99b6315c2998d02a7d3054409253e78fde1c6418753e582b201ec108820d04ad4f8e10681de99f718b429982c0855333a467d84b717f5043608682a905854f8607c808522014f5e3188672a4ab18d492a53cf87d64f5a6cfc041279e367a357c6af09c548561ef8443076e485423a53df83860ae29eec2e927b717042a15311829a4c429ecc14d098e13329ebc2090af14f561c383a8a7a7138c1cf93d18e6e1dd2266c3e909d1132e26584cd0c314f3e0218db9279e4b4c6e853cf840e37429e6c20703dd4f2e07b814702694f2615a823306414f1e2a5820f0a854f162e3825aa6f7187c9bd53c381ae47c29e0c049008e06a2926c353211e49343f853bf82aa0c129dec34124f54eee27986a30fea43fa33bd20f0ced44ee294913aa773435c27853b78caa435c8b653b58bbe135a9d9c65523de18f22b4c1ff0ad147de2e785290aba47da9d8c14b026d4ebe3b487dca75b1f943d485eaa7570d4c88e50738b820962824c5670c7939be8248e6f20e54ea68a687f721dd4e9e9bc863ca74b18f48fa854ea747177c22f53a18b8a19c29cfd0ef0b160c329cec7070f1e1f04161849f0c814e6e31f93998f1e1eda185c58f06161efa9cbc1b109ce148a9cad2c321dd4e4e3df87cd0c7d47ae0d991eaa7234bf4152923ca71f1aec3bf474d8e9a1e6a9c6c2a50d614e2e1c98412a2fb45f41bc5389842a0c0a3d9c5cd0ace1ecc877513788fa44da9bad3750fe54e1e157909905c2054408f53858c1a0c9a9c1c1dd0b8209523c8c7910f694e0697987f0a6ff159c29b937da6f218fa9bdc5670a694de63c887cca5031aec94053778aaa4dd63d485eca6e70d644c452558b82495211ac65104691ece3d985eaa6e3009400f812b259d4dbe868935ca6db04d49b5c103020218629b4c08301aa026c98480b526cf100c2f19340a6cb1d143615363894603b408c443f8b2e168c21c4437887e166c21b53618866108c2d7535f856a08cc193535d829e047a9adc54d03d14d662e085448deb15340f483bd0e8a1bd29abc02f019a1a7a9aac45d078d4d4e26283c8a6a316742d6843aa69f00940108170a69b055406b9134a6971d1436c470189460e141cd446780de026a230c46108cd1aae3558701053515a60218033037245840f486ed0dc61a7c2b481cea6934d144a6529980ea4a629a3c5e91ff54d162f083650d1d4d0e2cb85a308754d062e392728d9b1ce4366533f8e4a0dea8b0c0330abe155c8b0533d87ee15ea99dc15906054ce636787bca66f1a941bf40a38102028a99ac2a10416096a8b7c0ff22dd4cce07b811ea1ef16cc87b533187ae1ab2997c07905414cb62d991fea657166c2d68254a65317143198672a64f107421685aea64b109c070802301354c8e0828085063605c2990c6c90d7d4c7e29f83a8a63b041430c531b89020f1298cc1c103bd4c5e29e81dea62b080c0f653138a7e15f2988c4c702694c3e07c811ea61b021404d46bd8d6a1af2985c5c10b5e08f42a240a580fa029229dc53b07514c2604180d5016d4c1e392857521dd4c162fc9303a1de42341865301810e4bfe070809aa13f46ec96784cf025e427a87bd0f70ca94bf615282c0a5f704f497380f10d7e1b4c0945135807a44d297cc3df01a245da97bc53f07594bd61b480b306d54bce3c7863ea42f13ec90b449b89361862978c161030d4bbe2488489163d4bb62bf90eea5d71ac43e54f0b818a030c78552e982a20b4c18252e7810245ea6d4c0d1018e36a2972c031006a00cc71152e387be33d2970c15105cd4b7e37586aaa5bb2fd425a8cf2a5b701dc03c8302a59301c496452d980e24b5e0378304a5ab12442448b20a5a7052c18152d18c42188c51352cfa376134a966d11d22061eea965c60d0c2e134a964c06f06054b1e10e8268a58b01dc18150b587ca42d2961c78f0fe14b060dc81cca57708a495d909aa57f054c09252bd84520c9295dc605064d4ae686a865aa56f0adc19352b5a1aa1962959c149026d02ee06b80baa56302140b552af8e0e0b0a956c63306820abc337859d064d4aae31792a9854a4a9e08b82c2957f420455f52a59626045c51652a383fe44ca950c361045e44643068328a53f187432c529d8b7249b294dc2a7065a0c3a94cc06f05414a5e1178328a52b0ffc20b5293822e12a2948c7790db54a3e19b8a22a51b041c24d802302d54a2e15183268eaf1d5c04a528981fe04ca943c5a506514a160e482c6a507171433752818392) (ReplayFast.packedGroup 6 0x4d561f58017004e31dc63c80bf217e055478380c901a2030c6af8fa71b7608f422b9355264e1212a66c1dd0e630e7c7d283eb0af10e7e7158027298e53347d4839f263e3e8a1cfc13b01d600941c284a329a24d8c15d81df0a620e7ca678730a9a303ac36294cf8d9e517aa66d4c929970c0c7c854c982b23e42a63c3d129723e8aa62c4b91f5953062158faaa9774d2c1dd54b9804e4c7aa3fc13b0082015c00f83f507e23e9c7d1935728c2357a02bc0571f214c5e0ab84768ee308f49b0809a80af4c5c74381f5004e52e47d282fd05760acca5d947f1c561dc4173931f00ad1dc6a3f8e2b29760bf415d94b91f4a4c5c74381f5004e18d4a5b80579f46530425b805b00ae4d8c2518770a9770094a5d54c3831e4da2a60d33b1f514f4e02d805727a54f469e884e2a97707d4a6154b983ea0094a5c8fa9297651fc715923705fa3c1c15d82b305ce5304a61cfaf03f65282a60d3171d0e015c0758027263e3e8c9b186c50d9e500498b8e87297f12d47d6547f83ea00940a8830128fe5282a5dd4bb05f952f60f68f6ca977180c2ff8c7718f20b2c31a8f5903ee07fc7b693cf1f5d52e60fa933aa96f0fc41d454b587d60f22a59d3db03bd52c60bc8d5f295f0374a56c42f013552ae0ac94a987ee13a2a53c0dd013552962598faca94705cc78353179f22052c0fa83028207040c012936b05964c5aa50c1ef1ed9527e25183a51f4552761c383e50749526e31c87c2a9330f4c1db5497842a01eaa4ac18d2511524e03e80c122f5524607f8134a91f01c4a46c3031fb9522e04180d50135522625c83b6a90f03dc0cf8132a90b144c7d8473588ea1d643aa873522d20e6c007917a9053425497348279052209c03d54838bbe1a3aa40c5171f6151fe0fb8f9105ae3d62a3ec0850fb551ee07c9456a66301149985479802e007403d41c183820ae2a3bc015003601ea16cd0d1023d0b2e16c82cb0c3151d61e9844308e951ce21783a4a3fb01141c291fca8e30b4c8ee4087810e02242d7546f888e45ea98fc3f1263d51b6222917aa8d7098c050546983264da2a33c3850a9a0ee2a32c19d23e11d5e0a6928888ef00dc06e807a88b30f64063841100fa1d5c23b445388a611642d747c38bbe1a423adc32d069a1f0a25ec4890c4219043e5875b0979518e1a9878121dd4ca61a2932884f3116c22e85ae84db09b413c85aea8c30f3c03987310e02103c04d545f896e04a2989c3f12625517603980710752516e01481dea54700cc09f804107c64a8a3b8c77109c5516601180b8a8af054c08f41d183ee06e40e85455842a08342a2545380de01cc27440f381e203cc3d784f0a8a30b6c182544f806a0f6c899544d87da10941d24d17810202823e2c7c51a2e05dc690544b8c6618c40ef544984aa096c06f809aa88f022c88052fb81864beaa22c04700be0a341504c8b8696247215fcc4b19160afc5e4544381862ecaa1fcbbf028630eaa1dc55d164546062b3855915960e645954cb58a5628ec2ae8a3c996732cc66f83d919e9316e65a918118b550e615f92c0a7f705140a08bd4a5bf035404180b4816350e49fd85a90b8a02c496f825b0416096296fc5c527f602c40388601287619ca058c5c50c024fec33980b100be4b7ca1dc4f526194b7e02f801d003617149fd85a90c2a09648d2817106420d7c15040b1a7f602c496f943f19160604a1d5441a6721a7aa1fd3fb01624b7c6458183171550f601d803704b550ee9f08bc8a84f16a430a852b0a5e180412c825527c2509aa1cd2df01624fec6458177181550de645837718e950d606980c5176550a61f783a8a84f0b8c0ef53f18a5614b45e05333828e4cca970c3650d214b7e05885c50c024fec33786730a2230b2058c0b1258b14ac10a92c50af1457e1c29214998310ac04d4cb785fa4b841814cb583fe07ec62441d3a5be074a659c3e107ba335a606c1b922bd2f365e6818102ee2ef25e6cbcd02e630325f7d2c3223902c62e2860127f619bc339851101612eee06480d1172902c62e2860127f619cc2d480b1196a095412d8211177605441814bc1885e0eaa5ddc6150a5614b430082e728260c140ac814b177610bc1d34bbb8c12184c26a852b27e22fbc5e88bdf17762f3c5ea8bc1096e14cca0a855d16852fbe309860909aa06046608cb317de32c465b84b7283f128c58753f18c26180430484d50c2a0b9c6188bbf186e30945f393f1187612dc15f8a1a996b171430093fb0cde19cc28693e305ae4fec65a8243283e509c5c6817f1799509e0c09426a83f30c45df8cbf830a2e0265ad3e305ae083405893fb0a5e07bc2cf85a708be5084a1a8cb5285206046608c77197e507c65954358b3e169c22f8c43187230dc6138c411852507e2f4941ea863006c02f809aa843167c2d3845f28422f7256bc6090c26133c2cf85a708be2efc61c8c3718764fc456b8c408163171430093fb0cde19cc2d4850d016250c412a943385ae4f8aa18c5c527f61804339866f0a1a02c4a17c151285b0844181542ba806047aa14cc6303022f0a5d5c043007e2eaa79fc083017102c629680b125b60f1a638cf3f03dd02c62e2860127f619cc2cf85a70b521854638821109ea119406c82a1016209d4059809b064205b4a148c31170205f460054298f8a2f34a13c18316f550969cc85ec98e3171430093fb0ce6))) (q (q (ReplayFast.packedGroup 6 0x3ebc013810301f603f41cf825d1e0e034407c8ebd004a36ec8fe8fa50d96111435f872f07f20ee28fec739006a3e8c01383e5074a1ce401a8fa3020603e475e825d1e0e05d4a3f8d5e8e73009c08180fb01fa0e7c12e8f0701a203dc743813d01f23af4020805701d61a7c8b486cf025212ac39c8fa523fa36ec9738441078a01dca6551fd820603dc743825d1e0e04f4020802701f603f41cf80d100ae1a7c39c8fa501f23af40ba8d5f003a005c06a91fd1f52054c1f4807aa3fb03ac02b810301ee3a1c12e8f07004e03ec07e839f027a0104068869f0d9e520239cc10301ee3a1c075825d1e0e04f436794c502511b2e040946c8743009c08180fb01fa0e7c12e8f0701a203dc743813d0082015c07586cb0d3e1b3c1d081291f4a12aca2f8fa902a652a2365c027006a00cc7d1931f1eb10e861f580eb020603e475e80f71d0e0974783802702ea357c068813d003a45a4367812909560f147c88441218e4b9c06a8dba873f0f3c1f083d31f5e3e9463b8c7907b20f7c7d18fa90a764d4c30c42cba5ce04a422084ab078909767d585111f61040e00f8e2b04ba03fc75e8739073e3ea408184a31f4652c47d541038e724c6c12e80ff1d7a040c7d7839f1f520f8c1658e2b0062015c075801f004a31dc63c91fd02f201cc6af8fab294e51a4a56840f1b763e8c01f91330d521b2c39983a102311ce6715825d01fe1ce298dc0bf04ba007400b931b04ba527c9988fa504ba03fc75e81031f5e0e7c7d483e31c56007c01283ed1f460e140bc8d5f28c21ceca5283f9077552961cf8fa926625286a528fa4a93f31dc63c8fa701a203340638f071abe51a46dd533184ba03fc75e8e2b18ee31e40b9817923fa3c1c6af946907ce527a98dc07b02963e42660c40f08e90fe62a694a084bb3a1c02081031f5e0e7c7d483e3059638ac0188057004a09747d284b707f23c1c98d8fa3198202fc06e80d701ca4cc434f8d5f1b763e9c35f873b088a02941de825f0a9a52f298dc39f1f520b2c71594d126364d8a660ccc129733e9ca55c50f1f555216213809a9983040c7d7839f1f520b2c6608e2aa673357c97fd4ad1f55330602083e300ae007c7d594ad1abe4ce49ab43f99f5e3ea41f1801f02fe330497f8d5f1f560fe403994ac84bb3a1c0818faf073e3ea41f182cb1c5609741f28fa3094652fca4243a187420aec298853303be3d62a42c4e326721dba12ece870082040c7d7839f1f520f8c1658e2b0062015c00e8017290a12ac97f8f0729561b5489980bf04ba01eaa55c2cb0f7a38aa97fc03100ae009c0b9817f1d7a357c7d594b925fe1abaa42ce87290a009c1e2804102063ebc1cf8fa907c60b2c715803100ae007c00e80170daa44cc05f807b29563e9c22b8dbb0182357ca60809aa957034412e8f06a93f3e9c0638dbaa90b3a1c1cf8fa9059603aca40d4bf02510e7e16581031f5e38ac018805701d65204783839f1f4a0fa4a428fa701a20f848fe8e8700821a7c367812909563e440ac84e8a77f4924973535588923eb21cfd4811e0e0e7c7d39317803e38ac660c17f1abe3eac398c0e119810e7e71594811e0e1cc402281031f5e0f5c71580310596015ca408f0701a21a7c36794c50f790b2e715814102864b5c78341d187ea17042be410382063d6471582cb0226045c9aa93171abe05e475e8fab01fe3a1c9df839f008200c402b8025004e128ca4f8fa3084a0ea47d38531019a0f7c35486e503a2528298bc01f003a037404d93171f52128c7d1947f885e3eaa98bc3f7262d4d56089803100ae03ac00f80271e0e05cc0bf8ebd1abe3eac07f94b91d0e01041cf92ff1f5251cc7d193551f4e0f6489986d5280212aca5585091fb94d56070842b26021f6a97fc4a3293e10bc7d142cb9c56007c16591fd1d0e4d54783817302fe3af46af8fab28fe3ea4a5c94c707be0f6c7d38fa3084a4bfaa63c13b008200c402b80eb22661b2c08c82bb05fa3e42a5cc0bf01a24c342158fa6a91f12aca00547fa99251e4284948ea6ab38ac16591fd1d0e3eac12e947926aa4efe2858fa8a6ab03947d380bf02760104018805701d60f7c89986cb02324c6e15d93bf1f2109760aa8f9084a7094c2ce825ca3fb007407f8ebd02e605e47838d5f029211da165c073079e0fac1fa83f707e23e947d38fa91f46050c1cf8e8701fe0b2c39cd4a31d790e7e1fb8fa902860fac7d283cf01d6533ca3f42cb8062015c00f8c7718f203fc75e81791abe51a404d8dbb081e47f2081ce2b0062015c00f801d18ee31e41658e8701fe3af41cf87391e0e0524081931b02f2357c7d5847701ba51a404d842b29620fac6dd840f1f4e3e8c7d291fd818e47f298dc027263e3e8c25192d7a9023ea2081cc7718f2050c7d48f9102061324a5547399c560b2c398ce8701fe05cc75e439f85963a1c01383cf298e3e94a5c8fa307b60f647d48fa7029a131c98d9478859738ac00b839f1f4a0faca5c8fa305960f6c1ec8fa91f4e1cc478392d70e7108f611e85aea5af0f647d380e102fe357a398c15701ca51e2165c39f1f4a0fac013873126a64b5c0378f91003e007400b802518ee31e4a5591bb05960c0296bc0170e73532485f4731873e3e94a5c8fa31c563ea42518731299a3e44298813b008200c402b935500ba1ce41d0840f25ae007c00b90bf013605546af817f1e0d) (ReplayFast.packedGroup 6 0x322a985c52b26154be60a292f8871b01341c6546b80de4c3a9aac3df26a93e962d98fa4a6e30204a3544bd89ba12f292bc06926e1164607b925686171644185533d842a4cf2982c5872609458e24591628d97031c36554bd81960252a33c3dd28cd517e09f945ea87307dca1c545182a251429a6c21526991c061ea8700a6c704fc9b1535b83f64d6a9e8c20f27a11ce61a08738a90f051ca435313841e4c4aa5cc20903dd51ce1f79472a58307dc960537b8b624dea89dc5d522754aee1a192ba814b03040524f0b818e3c2a6d4c0d31b511ef609d87bc84df081413743578c960d5aa58c14f261d367e01f8d9ea7ab0f949ea4f3f81aa3cfaa55c3ef27dd48b631a922ca36b0f9c8da50d387ca434aa54c5e301660a329d4c359275243723adc32d052a1d6aa52c339052a462c996521fa43e43ba925c2b32495483e90790eea30f188c8c354a3a682108412b475b869a45f43ad54a1a29a1fa432c527b868a49eaa4fc4fd09dd52261a7816127520c42a42d0a10cf952062bf8585260519fe108867ea8ff1efc38782f0a8df054409282db05b151b61ef80d30d3d51861f984e8a89f170c339505f865a417aa26c041027e1ab2a02c447014d4bde1f892f6a7af084494c8302a7a314fc0ef5355888e11d29a9c0c100fa111ca37908308e94ce62d285ad08d14cc6070842b26194c7e13d85aea63b165c2d28254a637036c05c408d811e02342d75317811e103298ac0e129094b5e88b81eea4970ac4015522181ce12128fbc1bd262937166e283191b85417e153875b280a0b0a1cdd3d10735414e32892209f5f0ce48cf91ef23cd3ea615882b322413e9e87a85ee9f4b0a542f64fa3a3fe0a949254f6d8a5a184c30484cf1eb30f9c1e34ebd92ae24f427c89609d0f193c2f086890c1216ba6f3c14f03690a2e06186bf06aa029a141c28b0b4a0a0a6ddc5d104d131e62ef85e1135d1dc62de93d68e73433c31986f58b3a19ca374c7ef0e32490a33bc5c7086914ee0eb81c687731aec29c425d81ae4722127c4dd23ed08ae30e8676812308ac048423d9bce417c222905282070f641c28443291103f685a846080b30e94a4e838908bd0046081807900ea004425583b900225284013810300f2004425583c880af093c11e401182061ce40088fa301fa3a1c07b8e2b01fe3af40818071003e05e499c401181fa3a1c008812f00ae3ea407b8e2b0946251c2ae8944802300447d2810300f2009c1e4405780223e9407e93d91d0d004607e8e87020601d403c802718ee31e400883d507a20f5c7d48fa31f5e14ec27484c926d5004608187711f2200446dd801f020601c402c80b504be02dc2208057041a08547ac8faf03721bd202cc0fd1d0e03dc71580ff1d7a064ca514011a6aa03f4743804500b203dc715803100ae097400883b70e761a7c06180c729723c1a12ec10304ba0ef42a6873884bb03f474380ff1d7a0204022805901ee38ac018810300e2015c075801f0e7a1cec34c869f070a031c0608fa31f4e52146af405981fa3a1c07b8e2b01fe3af4081807500e201e402b801f00b201440a18fa91f22081c9ec820d042a3db47d28f591f5e15340dc84e9095604bc7d6825d1b760204224917b26ca0ef212ec0b7016a110412f86f481fb03f40818079095601d412e83b989d23ea21cfc10726390976a5f80fd81fa0974a558f0681fb09747838fa701fa04fc96b40fd8082040c038805701d6007c01383b91c5603ec07e839f0dd204a436a86cf05964d5c99c8fa28dd3009c1dc8e2b01f603f41cf810300e2015c075801f019a031c6af8dbb2916103c09486d70da21bac39986e91eda080c1048f591f5e3eaca568fa30a660e747d0c011039d1ba663c80c71b7603346af8c7704ba3c1c9b4819705de3e821fcc38529310ee612e8f0707f21ba406680c71abe36ec98481971f420ee41778f6ca5ff110ca4c43b98772040a374c3f900821ef436a803100ae44cc0818079004e0f4c1e38fa487f300c4020810300ae0fe4374913307c21ce67d782151f211ba60638dbb019a357c02a83f90dd21cfc0818071003e3eaca568fa30e721dc61dc8f6c8e73040c038801f088231dc63c87391eb2083c3b88faf08ba519c7d247398206015c0dc81cf1f2214cc39c51fd80ea01c40da4739842a3eba1dcc07500e201e48588f9084bb010402b8027027a097475e8107020a03e4715803107723e9c068839f28810fe636a87bc8773097475e80f9262d0e86993809a84bb010409e80eb2802097436a42cb806a0f64899425d820601c402b801f004e05cc0ba8e2b1abe3eac07d80fd25fe026c7d1842b006a3e9c068839f2265040e12e8f07020603e475e83a11f4e0b2c7d483f901c205d46af42cba3fa097478387391b76030c1d08fa7020603dc743813d01f23af4020805701d6009c1dc8fa51f5651347d1803507b6513c34f86d522d20b2a1dcc25d1e0e1ce46dd80c3020603dc743813d0082015c075945f0daa513c1dc8fa2a3fb097478387391b76030c1d08fa7020603dc743813d0082015c07583e707e60fb47d28fa91f46517ca2786d48e730e847d387391abe5304a4547398206097478380f902ea3af21fcc01d002e054c1f9807a87730e847d38027289a3eaa1d0c25d1e0e040c07c8ebd003e05d46af8739006a3e8c1d080d525fd0e8639c80070742)) (q (ReplayFast.packedGroup 6 0x21c04d4fe9aa3e51722a2c2c70a8a0ddc7068ea782f63a9a384ce311faa128c7e840e786861714073850909ea197c288850d1fd21c24114839704864a6489c828f2812056ca2e8dc4a8db27ac268545d866e28e4505848b07fe13c43c186a506fe4cd60c081831a3d37167188f1302fe3592384c22904b24c34a4580bf25b250246e287091c5206047824dc59f2237147188fd91e263f547e98295052e00fca028031028245a4a364fe9a5a208a4193832505460adc09182fd06de3fa494c93350342049c09a90cb293a54b429b856728b954be97594d0aa5b150c2aa945caa3f05ec0be8d1ea8bb18fc179870d0f954cd6a4580d926693fa616385450e130a5419b89868a8b3aec0bd8e28858f3b2471881731e25039e16383430452171433986050642039c1b74397a892021412d40e786861dc494c9139045217143398605064e502429b832102ce06741cb856701ce096c06f900504260a82073c20b04860a84a2e80e7086d0e5ea24820b04860a84a2e80e71b963fa48018d6f1fea0e641cb93528a6f290419b951e858f44240e48229068617143398605064e1dc496894092a5a16c42a28295130e159c08b83370a6e1c24163552d9482278419b8117052a38aa9c7d38f0a7154ae2019124aa530e242d755278b2e168c21a510596b62b24310848b07fe13c43be878f220a18faa92c5c3226d548631585b10ace122c1cc83ff2a4214d2a91d4d106f21a943eb5521a71e13c2a8fc1171c611bd637a8326aa3b17442f6551b8f9a1c14161454585fa3e620ecc5bf0a8607642a2510b8046442aa8cc3890749545e8878726aa2b0d7ca7c55079aba060c7c8550580ba1d7423a45498a8a15241f283870b7e0e9296bc07325ab01dc0da516389ba19028a3c5550392151251fcf0d1c5a05cc76149e79d9a3c6c0b98e3a85d738ec76681791add023e1a4808f147e279c349921b22460baa4f3ca3f011e0d2490d914712e60bf44f35147869208a419283212436059c8a38b71149a0cdc8b151478c0a1714a279449263201c4105809b04b1279e2b9910513ce144480251058ace23ca64fc07909d128fe0478343193e0cfc11483490ae60bac2f0912728120bf451f8b7316da292408b85591c7928fe17e8f870c4228fc2d885670c7e1f4c3e687a30f524b542e5914722094b565af8a45054a478a51fcb69147e045c2ae8e3c85d73e1ca8282eb2a0d4a16a7f8b44a2c7045c3158527054a0b0c38191b116ce445e24586b0993f0d0c34a4c9981c606d24abcc9f19361ac2479c55d16d514fe03c81ee897b3ff471d84a31fd1093e7cb83751e31023e1a48651222e18c42de8693011e0d0c9e48771289e14242888229243650f4190832525a20bf430b82b702b6059ca248acf0056255c96b89eb2952432c582824f07f612f426e8a31167e122c2788337250912f67ea83731e31093e2958349072209b41c9853f034e049c4f3824f0aba2c2425e8b50849f23cc1274b0584b2522c14149e79fb60dcc78f496f891613c24abc2a312de279c4f585290aba432c4ab92d509ba18f43e68c990f7d2b3e0248047034d27aea4e854307d64f1a4f3c35113cd25be1a889ea92af0d444e748f396c22d3427c8b04849f2d845a68acf09ba458a047c6930b7a18c429583490ca20d0c3b8944f0a1223cc8ed822f29f225cc3068617056e0c94968816b0046023c2d785e32a1201dc09884d312ae25bc127893caa270ad4a678328aa23012c8ac48f386a223caa84c3a5278f4f1c2bd8542a22f0d24a8495110452486c19083250c1a056c34a93b52246541488b9506aa231a54891835111e1543e2e5855d0aa247d431f5509867e1a541a490872a0a541c29482eb8b9618842ae863f0fa61f343d185512a120bac8f15509946e1e644eb51e38c92122c3df51178b96478ca845087845217042f0926f0bfe543414290b3222e1514843854aaa1b170412085450a96542e1f890daaa13285c57a89b30c5e122c14a855d0c7e1f4c3e687a9221e17b42c184f0897b0ed425e51e386a2275c24584010c42157427891e30c7d541e1a889e8aa0b0d444f2550386060b92a80c075040e047c17254ff8c42093a942c1170c5e1df43b1870709520e4c942854aa12302cc0d241d983b24242892c5e322491fb6117835f065116561ff85950f5a45343bf87eca40b463424884fb240a1fbaa7ec61f29a24894921544f89ea513a940c5670c3e16c49ba90f1051e1fcc9408254a433089c90c54fb86960d4c53d54f9845e433aa7bc29526e902a60548460826703dc09953998c4a53d49cc94d0a9eb159c7d254f38aea428c877858b228153c62c590eea9df16dc3128536a9db187439387250d4215d497686569f4b17447d254eb807601ac01c806906060b7aa74ccb705c1539e0ea81c6a9cb19041bd84db03561472a71c22904a95386a67935ea9bf159ca6353758b9a16c4878856726e9537653b81611639536e198821d233e53668a49140a9af15648d054d58662195c3ee90a3069e45042c5920ea9a718b4a68c5670c7d533e010802502d553362e885db1665532e9cd85eca27f1714114913ea9930d74a63c63f258643c2a62c557234150ee2b3943aa9130cbca4440f3892a03ca8b0c56122c1498e3289262a98316cc90f54bf8b66483a1cdc3db073551160319444a84f1664a134c8b86a6) (q (ReplayFast.packedGroup 6 0x236c31085e1044a0d943488a9d0c72543c54281e129fe52a453548db95422664aa98a9c91af16c42b3942529a51bde37b864b0d26193c31088d70bc208941b286910c7232447c388db16da2dcc5a7855905563afe2449392992348b492a950b2945236e31088db16d24a14a8781e12951236e3108ebf11b612245a548db8b96159c2d891e72a1e1f4c0f087a92289235e3498c91065e0d2c31082ab29ce236c46b89e9043a0c3438d90a30e221e3c39282f105e619041bc837b03f203c409e84dd09be0a4caacd1cf2801539e155834b22fa05844eb517d843a0a548be830c9d0b14a48f14c918d260d2c1978e85069618846484ec58aaa4952158c2b129cd324692194fd0e36428c3c787250c7e0de42aa925519213a164f4835705561c6c38882f103ce2dca37bc6930c9e2a8437b85e1044a0d9476286910c1218e454e9341150a100ca7f8a6a8def1a4c55086212ab21f5c35289991d0a1bdc1a8837902ee0dfa37bc693151e2a8431095590f9a443c3c7899906a23a1424595310dee296aaacc63f29a2155492a8a968def1bdc3be84f10b2610046dd8a6b013a55562ef95068e57023c3958693123625c448382a7065a0d2c9c8871b061a0454245895ea7230d2c196954106f20a643ad82a70c42555208ac34b065a55041bc82992aae1d6c153864b0c42163c18585fd27221c3c3e6870b0229555e3ad832d054e18841a5954124860de438d82992aab1c1c388878f230e045616181152a51553e325877d0f061f048a6858f0629550619682a70c961ca4393939d0e32163c8a0539d8c424e72a94c63f0ad246129bbc3ef074938ae57a8b3d29fe2d7a395c08f1c56553c14786930c4225c4197834b2a52548c1bc85850b16259c395937724a94a165b4928515f954be245840109e154a68be9140a9cf089ca73550788065502715c6930c9e023c71585e1123625c41a5832f2946259ca7e816112bd528e11293790b8e0894295922d03ba528a762cec526f314ac2e0922d2a5249aa98fc403263e5502762caa114b62a5c760c621073253449bc937a9d7f149c32582ab2a5d38ae04795070d2623c434989710d2638ac14a954f065e257c10e869302c2122c75f83111d861a1438e871f0a1a3b1437c86a31d8236ec2788447013a0fec232893aaa9f1a4c48d554b88ca0fec3d65507811e05b2935d22d24aa0fc41d24f158b6a16c45634e8595420a544cc4e3388fa100c21d4e2b92360d344784d678c6a49aa648cb6d052a277a5e2c9570e051c2696c90c081cf391c6bb817f1e59023e04780e70d261c245e2836106c6357a206c1851e590e261c4840c978b55445e2912728121c2414785e124ea08a432882fd1922359ca4593611fc5357e4b8829511e12f16349955105fa1c246af8229178a502408b8e329abf292414a89849a8713dc7f14bc586523b2c15b81231c663f8c0b98f148e131c241b0955105fa2f14aa79409224609146b34bc58e120d84aa8954a8e1355541b18e85063255645e293d725324c3c64c82df03ba076c12182a100e6442c1d48709266a31de70681851a891c267eb85090e112f1618c83630d0a08a432895072592430468e8bc51e0e382c61481851a86555c7864bc58632194463b8bc49a3b05449874bc5978a38ac0c18e2d2aae347263bc3190ca206040bf8c771f56357caabd3612619541eaab8f91030238a407c92b12a0d5566aaa8e8506320d8c349940905fa55647189539866e241a742d55506c61a0c11486931f2e0bf47429299024a3264a9c83272ab638346fd817726fd556e7cb9559822e241aa9cc32b06f21ca438392ab120d3e5e11482af067e0c9a742c69305fa3aec7cd9559024a048c95f933300c2495c7cb95391d09556671481732aaf3c142888f98aaa715743cc4d67aaa6359aaaad5510d26553ca04954b05fa38cc8578f77022e26140f38a44aaa738cc7f1817f1e2b144478a5551867e486aaa7c22906520c9415782b72a960bf409182452a9b359c71981791d95552e17e8f92aa931004279477b8b9e1deaaa3c6212a8b079ca8755438aba17b2aa0c47d08c954fe1b0822f064954f603892d283b318d40ec553b8c1a1a42a9cc4b512a954de5b6855916e554d67168ec302f23582218c421086216ba94bc361252d039e04780e70d2954ce29481e728fd4e3e3158399271e54c62458544aa5b3b3478d81751add0ee694c8c9881cf08a41a185c5287a039c310953109ea2b4c5b2848b07fe54b415783272126056c0e481dd09e22dbc3bf83990b720ee2a96ca4b066e045ca96937f856e048c9bf553184520d0c2e293290ce61814a96c32714965024a36c337022e4dfe17e8e30a37b1aec3a591bc81cf17141a1822901ce0abc3198327289e056c1cb81c903ba18848828fe98b624dfa564c181030634ba35ecb5b159215161ff84f08a6f1af405240e78686039c17e80b10b8a08a43288545281214dc28484f50cbe14441cb952d221654c4a36828f04863fa2a36d4cf072e0964042930d02d601c407f839f03be51b431d5531a8120bf438483a500e64c346e2552da8120d0c17e835f1f9e38cc0c08f14a8bb27ac8654537a8120d0c17e87710a6e159ca2e551f8f1e5342a2ec3430ee215cc802454586860bf411485c50162194419383250c0a0adca278673024614441638545051e0a7c13b8fe92273) (ReplayFast.packedGroup 6 0x1a4420ac78f2522183431c8329064228b4952940906560a945e3939c85ef55443138653081e16ec32a87e30f1e13dc31f82fd1a861904100835106ea136c26f84e11e361464a068ff5097a38ec069949d00623fc402286aa820f0d8c20f836111de0d2404793f70fd21a9464d808f06c6189c9fb87e30f1e190426d92910e0e1a0c17b89290676041c9548904820f0a3c2e382291f2e0cfc12c809702d6041c07f84d312a50bde1488293011e189c9fb87e30f1e190427084df25221fa435287dd0ef21c443f2874b0692194c20785bb06760dec27b94e508d6106464a82f707fe54c40ba8414aab70a949ce53f78c4e4e4e19d8658a10f056c2784ff782b63e5a4e8c5cb0aba154220fc41f011e27443138ff712ae2a2a7fbc5b327ed274631389d106920d44a94954f0fc61e3ca6889d316aa421c89149d18c4e4e4caa787e30fd21c1c388878f0d4a4a44a68863f0c821554270833b06f20a647fb89d1224649bc19f86391451553e2d99234aa5316cc4ab93f78f9a1a8491a53938b6631e614a8c7924694a5e2e08546a037495448a4ff7854a54a416049d192fe49544e842f785ee140a64acc95067e0bf4801850d1fed325680d850d2025106601a802f08310bde3c5878905ee44ca63cc7e90d4a326a17bd44d00860bda569c5bf0a8527fe549925513ed260601880350951255e2ae863e883f27fc04786270b6619543f1878f0916534431f855d15a626042e386270b6619543f1878f0c7e15742aa94d10fd21a94245864f0ca64a5c4ca85e1044a2a4c295925526820d1c4ab841f0846150c12c85ff051e1a441a48c9a9303189c245815b1f2e16cc32a82fd12ae143411485c718f2056c89386270b6619543f1878f0c7e15742aa94d10fd21a943b18645067626042f4838106f205cc1a484a906520e4c4ed86050a85260664a927f130131e63f486a5252d2b4e2d986550fd21a943ee877909e20fec200929718f2193c5698995268214ac5494ad398f22b4c879860924dd4a5e14a835119370cec1bc4ad398f243944ed49ff811e194c27b848b0c4e27fc56989578b6619543f486a50fba1f8c322865305fa326c4ab927f05464a5c1a3833b1fad4a5e0ad8229252e0ca4193834906c60cac1bc829511b92b4e0ad86270b6619543f1878f15a63e5ca68863f0aaa49549c9899293ff189c2d986550fba1de43f1848b0c8a54c427883fb0b1a10049fb89ff24fe27ba9fbc6270b6619543ee87792a621f8c3c794d10c7e15542ae92551585280e2ae8fa493ff1e3ca68927f140627fc2ef90e4a7271784a68929114fe18e4348836512292b4e0ad8f970c4e16cc32a87e50f5253d47d285550aba495454946bd9d8a2952118c161065e1ca2116d0d102450456118822d0055023e08a808f0d7a2a8c9c98ad314954e4e1978621054e045c16187030ef2428c5b2848b02c24fda569d39315a6548e27a9328aa370d3410e831095a7023c08a86bd15462b4c5b2950b865e05848828783229a1ca61a5924286170cbc31082ab06960de439487270e221e3c38c82f30c824a448a0924309c20884111815d061604a424694e78d3a1b523a6c74d25291e163c28504a9a70cbc1a6821d284b0584882872106214e4e08a8694a15718848555391822e546c948537989e2164c18852918c42458a92cc48924b13a163108e848d2f138434b5285854e4a9a8c3c39926f545160428170a20b0584a98505f832206d27e7c39f02e132bea98929103112c1623685ea8f23173c2b385b1073211b49bd87910bd5269e10382828e57490caa7871b09e216343e046bd8d7a0bf408a872b0d2a1884155834b134e0cac333917d160a5504aab811706f6056c16181ab035a1c0c385952d0e1a1f5c1258f5f035e54a2582c62105fa0d2c51c82ab0c96122c0b09243193642a24d3c72b06960aac35e82fd022a1a542e28621011e269c1128b050a1a0cbc6448fd3195e0a3c1bc87272a82478c51c4caf99120aac31082551f2207242f4863f0f9a1c148f1918714712c161a585c50c421dc458281c904aa0a3c197952306f255045204b058c423fa4520832d1fad269e1a582fd06d20cbc7e746bd8e56045434a808f068a18cca2785c50c9a1884155834b0d7a2db44d38225160a0a3c0ee832f195e0de4a91872723c62d6a0eec1dd24d6008ca244b6d86962db24d3c9d9134e122c0b0905e8d7b0d2c155862106d2089435e828f04ee4de4197952316b6058488246bd8c424e0c12a81c91fd22d6c24581612a9e1af28a1c16112c1417eaa79530960b089458290b304a91cae08a8695011e1caa715d40911b74ccc0d1472b8e562a7a3b0c48b15211cae39589fd054a1884294855d0c7e1f348f18a908e5718843198345289e297454885b51d82122c1ff8a99245a49541c985550c7e1f4c3e6874b221e1d8420b953102f212a237bc1e122860de208ac08f0d261cac37b88db022a292419682a70c42192c17e834b2a820de41478e2b13d217841128365050a1a4464781e10c7251fc2448b4e9c571884648c11720bd045604786930e561bdc46d82ab1922178411283650d2218e47158a4516960cb49c884890e3604548a04e2b8c4214a42ae950f0c7e07843e694a923c638aa648c693011e1cac37b88db06962db44c2832d27221c6c8a081150916275a5b6c2ab065e45f246dcaa113f6))))) (q (q (q (ReplayFast.packedGroup 6 0x19f42c484f2800b0014376832b06b24c1459890f10fde1c649218161163d4c1630e95fc90af157489d4005868a001431186ed06560d6451190f10fde1c649218161143921460b092428eef02cc143400590ae0d141ac82ab065653cc392837906f6033cac9871105e21e3c32082f3027e17f425880410c7e07ec1f193030dda138c3578777000a2144379895703d1232637986eb03d2479c0e7485786560d6415585fd2b261e3c38887070dda18fc161864105e603b409d83e3096245d2376c32b06b20aac310960329e617f4ac993050f261c943e5871106f60de4320863f05e604f406784df093a155415583592b261c44179804105e207e4a4093032bfa215c34f86ab0dda17344ab93a9044207a242bc03310ae14e492a88c8aab3010409e88b92ab1580e310832b06b20aaca7985fd260a1f2c2458345146a255c51956018bb22852affc5d909fa19f23dfc62105561efaaf8c5db2be157f615594d586b25352afdce4d1c3e05dc0c18e07261a34c2afcc225050d57de1998984abeb147ca308520abe705f46aa55f18bb226ca9c1c219051e4e0aaf7ca5714ce54c40ad9090abd716fc20395eb005541ce1149072abdb4ccc26955eb874610d2aaec6212ab916062458580abd3178c93955e7a1aa48723dfc11706660b0a2c0c7bf0b02161c90f537b8c420e649bd55e58b6619529c3c2af05ce03e49c355e38fc6493aaf0c03d006e10f2aefd2af0fc54fde244852909ba18849fb530586b20aac3259304abbb079c38d871105e1576e38c86a124f20c328d0c55d1d7d0d5e2ae835722ce4682aecc3352115575e0a58134a9831734a6053a7844a4e0a9bdc567274e4deaaeacca727194ef61a090cf0b3a4ef28ecc62123b1082610481f0aba7079c4e847bf8c8a1efc3e087ef0fc64bb2ae8c55d0a9d573e3d890a1231908d63198341046957362e6918c811b02340b84ebf8c423afaae5d08d21e157262b98d0caabb1224aae55c7810a529a9fbc6b10ebe1f2c9fb530386b6176c10e9302ab8b02cc2f191250b5a0a22addc09d051942a60f0950e9937100464d458d8916045c31082a702c20cccadd84f10b2616348548312ab8702cc0d355c18b4a0962976d2ed0ca956fe79f81a487230e8c1c8539f8aea428c9cf522ba21e1a84915896eab7b1f9c927518fa31e4672addc2a70c424abc3be55b9866a1962adbc1ab034556d631c8618ab6742548bd424f849e3f82099c147026556c6aad87e2ab5f443483e55ada1e2468c8c355ab81660a0aad4c211246d569e1d695a59cda41c42519046ab474284acd55a19fce199c7f1559f875e56760f38552ab3713f48ce55879de605cc736525fa21e497a2fec6470bf95356a4094d4aaf31224ac3864b0e3255e2accc5db21dd52fe2e694beab2f42848b65595869e191c153832d260b4c149ce95938e36564a2fed3050bfa1f048a695938fe24e7a742d11d1d0a1fba982c58f26091f262ac91e723ea1f22ac8c1a70346022c05c52b58bb60d5419d92b521dd563e80c900f09463932ac6c07d0182025224bc4d309a2125c1e3558b9e7e068208ac4d309a218443098499092e013408a55898c9e178489455878f9a4a42ac2c55d2b070a5487b532f80e64cbaac0cf4d1cda05fc6c644198c420d2c20c557f86c61a32abec2fd200d55ee1148328894f122426e84a6aaeb0cec26e9574aaf354ac3df44d78c72135a08ac1150b5d55de1f683acaaeb1964ab9d1ef0c81129e3108117094d4dfe9bf82fd2ae54896310848b244955ce7189409064d473e8e781288f870d943e154f9868253e2912c32f02c21cae325834b05561caa394d2250e513f3e0468fce9a6b061469a44a7894e1d9c3ea8640aae30d0c3b852a9a47a4aa2ab7c3430f5548969128640aadb0f1c268556b8c824e343e552eb8c960aac9758640a4e717140589272aa3b0a54a8e556987de0eb2a73d4e70251559e31c92e08bdf0a542e885eeaacb00f401d854aa9f30d84a7c52e18bc24b82ab1c2fd1fad55863f1878f2521557e29485d508021eb237fc34b0dfd557626e93f7a1564fdc25255438e161fa232ec3310c8a0d2c155865ca1170aac313908aaa57163c2fc830ca1171224845439d8a660e72a72c1791a9d53662f18464a7ef15541c98542a54b11f4a954983845e0d7c192410782b654ba047c08f0ca61a54047810713060d2c1988627254a196437fc7e90d4a1f7485187e30f1e1c441988627055618fc39482f305e24a44320837b06f2057409f812903f606bc14d86ff0da94a9610e83310c4e536432c4c9b8bba1eb264ac4430a9d260e083834b1305323e0b0952e9307023c0838627066221562d986570fc61c443c787dd21461fa435284188de3428c3bc848b02c24de220cc2ab0e52450431f929106f6255c179917d05e208842b7815d035a04a420c81e8883f16b412b44198de21b5217bc5cb2a85041e20f808f020e2a34313833b0cb21f8c3c7848b0c8a18fc2aa8a9b24a2479c92392551529041e20f808f020e0bda20ac3af0aa50bde17b95510452189c32282fd067619643f187e9082a1a941bc926f06a2260a17bc2f72aa2189c32282fd0832178419d86590fc61e3c31f86410402137c27088551307260c4f185292ab521561a88293191e3f8c2868fdf08f61d64aad885510a21ab220cd55105fa08a432293f70fc6) (ReplayFast.packedGroup 6 0x23241cc874c8ec3137c395832b05fa04341a182a50c424a9c381808f1956329c3b086b089c319242458bc70d625034092812328123024615806f003e05d404d8b8889bf1cac195862109be1384152939089c31884aba8a4c89bf1cac1a3808f0656188417e8c8d149a216c42e8a310c8a329c9c990070fc61f743f4878f0ef21a9431f864109be138451c84f709161ac41518d451c7e5034853812502465024484806f003e4e5c3f681a108fa02e26a2c40f09463fb421784251ae23fec0bf8179019a0e04a9785e904024572646cc8d054a023c31082fd0c92122c6a295d50e052f1e2458649022e35145e3923c991b023c395832b05fa18845b391b12726329cad8472b811e0bf47ee83370e560cec526472b821a32344fe872b04521714207808f0e2e4aec520815b072e16e40e4938f1471351619b92a6991b0a94395840f0c420bf40478717066e045c6468c89254e38c438192bf281a04940919409271a3f54789807700de007c764849d02ea0eb404d8d688e570bf43958a0b011e43ea395c621066e0a9408b8fd7191a38c464492a7257e5034092812328121c0c7ea8f1300de007c764938d02ea127439594ad1fa122860ad9520913b01bc090472b9aca05dc6a24729845e489a38dc49109f245b2001d17500061aba086c0f3000a227459a9285144e4b44590810d065e0584248872a821b0cbc1a582ab01e621440b0871b0e521c1c388878f021a0bcc86e94e6913b0cbc00280f3114222741a582ab0c3a4504936870f0e4e1f3417982f106f60de431f813d03f206bc1f186af09621972942c633000a03cc197834b05560d142e2944f16662c848be8161138653f411281dd165145061989140a4f312c4179527387fe1eb2936c61d0c821f348a0c7190d4249e48a05257866253448f7919ea44b14acae4520b8c4e56e28f1c3dd073910360bf840ca2cf08cca89514f86aa53da89fc0c726a9422e06394049f4703149b84f1580c2495a75fc62b2539362631c868c9583189c8df4a3d8c9a49ca464c62b229d22f62d98f1491770d0c89f48b9808e4d321c7c651071d21563148fa28faf01c42be478d8ab22dba3c3cd891e911dee8cc91672ba51c2e15595dd2331163e3be87830f8245342c783128e0b0fbc27446ff8c7217f634483670d19123603b848c8b0f18cc8e545718aba156451e448f8b7a5592246c06f090910662d9920c861b48749d794d684430e4c0f2c5552399057e4b6855d12e1057610e830c81e70cbc91282ab0696161c002808f0442057407986210ae2197432c95db06161064247848d0dfe1c3c3e6815f117222ec0f2457196c62bd43108b5f2a8a53fc4eb91c51679140e2da877a88330d2c3108854844305741a58621000a0aac9128b6716ca0cc432c95db0fba1c3c39387cd214610620aec2ab06964894002808f02ba0cbc2c380f30c4215c48e285030e321c14186821d24f60882281c70f0e4e1f34179837b0c82049c0d584db0a06148a2b8c34b05562cec8be85708a0718e426883e7092d08863df897e82bb0aac1a58005244a023c2fe85870c42192c45f8b65117a03d415d955705fa329caad90090e36140c18687bf02ba057c3c382210e061a6424686b08bfb0cb407a430b8662482c32c40f3a44a03cc1a5862105560c2c198865d2bb6422c32c848f0e1e1c9c3e687dd05e60bc41bd83790c82428c0d781f909be1064aac430b800a023c3108b6722fe2cf45af92ef09ba14a497540f5a4f628e2079d225000a023c1a586210556192c18580f5065619ac33480f322fa161c2fe834505fa28e46539285273a5504381870b0e361c343eb84188bfb45fc2b845878c4255e2079cb6501e645fc59d93f716b903d618584f5244a001404782ab0c961c5c07980f5217617fc94140f581ea2d6a185d225000a023c1a586210556192c8fd93a1065603cc8be830b22fe55e42b8d34913890c2e3268b5b13b202c49b380f59d822b02079cb6516ae45fc2938b3b16ba156475f4005ac12582c31080f50c9a0d6400290ef0b0e16242bf8679223a19ec87882ab0c960c2c24591e309f61ac4975947f0e1e1f343c984df09c20bcc31f80f303f604a436b878d119215c49368acb13c602c49b3430bac1218841ac800521e20aac45c88bb065e0c2cac994f30bfa1c443c78725091e122417982f10c820dec0fc84df2c0d582eb048359000a43bc2ec90f1244a2bcab04c359000a44748788b2aa1bb0f8c8ba40f5a60a0d64002911d21e22dca002c7ef0e3200141ac80f50c3e1884311960921ba214458c560990a2287207ac7f70d4a1fbc38c87f10f1e1c441ac82ab01ea18fc32082f305e24a441f181fb065e2144921837906f610640ae9607819e556207ac7f10f1e190431f83e305560d6438882f30fde1c6419792430bfa03d42589174a7070cb4160530586624c1286ec32f21b921461978850a1bb1fdc35287ef0e320d6486e938306f149f638c910f24f958162e685eaa5db1f343e586a10aea4bb28bac13f22e911c6238844a85f3010c02082f8ac0706046fb527da4fa13ca9e8c1bd27a1539e311863e83cb0bc4179864103ca04fca7350498c3e4122affc78f2b2557a632695e8a3a7474c33e5597abfe13f4acb527b8b8a49ea3bbc5e30eed52062f19274919306e446453a9875e1eea376d14d0fee1c7c351849109f6)) (q (ReplayFast.packedGroup 6 0x24fa847c353000a1a2c90f85b70c36423c88f84a4a11f423c319951506be350e16a8d42a43f18cc345861b2509423e16d868b0c66487c58f84fd15c22524952908f1381487e90f8353266e17344a3521f8c361a2c2db921f24ca482c99b834906aa55444c653378d164baeaf390eea4cb0cc41a7920b241d487e95283530d16186ca6f8adf0d1616dc30d85d9243d0b6e16d868b0b6e186c93242db8c364bac92684db0cea18d431986030bfe4cdc26793d50d2a402416d8e6ea66f1a2c30d835325d6493426e94df0c662d3a975c6350c66186c5408a9d16614a760028a8ea347468c8ec528586a6537c598526586a6499291ec00514d5489e0028aa0a42f0f0c22f520b8b9a176c4df508fa29e2cc27d5d12d258641227c0c353211d374e7d58dd304c63e028d8c16d261a08a412c514781be4c32144c28f0511421e10e8c9a9e8b47448ce4c9589160e642544b6b8c0617fc26c474d87321d3475f4b238fba15d48a54a9f811e42ea54dc08f0d1127860838f96937732542f5468b953e18d43458a9b13760d444f08a7306621c2c59149e18d1618d44f08b292aa20d8c4a149e18d1618d454d89e113752c9e86b9392953718d434589430d1618d42ff8a9b25c22ca254dc00520fa29ca532c4db0c81295e2ec90ec8fc30fac7a2468b8d161f844f0ca9f0c364ad23f0c7e10c6a1a2c5b58a9f0c364e4c3f287a313c2136c26e8b470bae180c2ff959f099d278630d8a9f2ae64e4a475c5a50d211f8633a808f0bfe1a2c31a861b0fc223acaa2896491d71a2c2ff8635153e1f842eb861b2afe561459347e192c603ccabf84a48d1718d43f0868b13c2023c31a85ff01e6264cabf88ea8d17295c3f086350d16554454d468b8fc217fc2f0808f0d15295e31a87e114ae2a6c1b28635228d295e1b0835f12d11f8684387e106922a7c31a861b2362295c252920b066a1f742ba86f114c946c61a48a9f0c6a0d7c30d896314af295c88e47e1a10e2a7c31a861b0c0a0d4c3f091b11512476c19586590fba15d453251b1953e18d43f08a650fde1a849054a65a23a2d523f0c0f30c6a1f84aa889148fc32a7c3f084fd0c6a186c30291b1223a447c3f785bb2456056c3f68a55254a29928d8d551094945e60798a64a28f03cc48a5087953e18d44ed83530c36447c2d989dc9a8b16cc2ae93b2964f03cc54a4a9f8c6a18cc5938a9f0c6a18cc4b38d4513be41f61af95509a8b18d43198d4516e219e43f8878f164e186c83e9163168941f631a86331a8a2dc433c87f10f1e259c30d86030bfe190426d84d32aa2066c7cb47b189f652143d84d458c6618d459385ff0cea023c6a28a972afe259a6a2c6330c6a03cc5934a9f81e62a5a54ed38122592a6e0798a9895172c942ac8b2a95032cc42b38b2694eb1f943d48fa494cf19d40474a57a1aa4e4a4cac3e90791245e1fd93408fab05b4779474987ea525a252c4a5122d16f61ff9204894b29d40f2ca8b0e92129452b84f503ca2a042de8a9f0d26472c83a85ff09f242ec53345bd83ca2a043a484a514ae137427a84fb20ea41bc28b8d44894b079454084890e92137431087d5151612941c98399152616f431891cd2aba15543e987cd0f52443c83e84fb153e1a4c9a28995153616d4a8e47d58ece1f5431081e522c62a024ffc3c908d11d2654e9087067606ac4ff8a9f0e92295c2dd865b0fd21a948a3808f14e91d2619d929f0e92299c0f28a810fba1de438d8a8aa28f4d144ca835106f51d2695287491329421e0f28a81153616cc30e8749132a421c52b92a515164574533508795161d244ca89ff153e2a6c8a3861d03ca2a0424883ff221a46fc53387dd21221de48434749953616cc3a4515d892213e49db51478b660d944ca87498ba21d22886c4f922f143760599125214a11fc1e44c8d8d4248724ffc1e515022a2c4fbc491242d140e20085d9240907965458a7503ca140c54f84fd191a4434acd41e5951629d40f28503153e299c952899506a22a6c4fb829513fe19e40d593370fed079686e8a7514ae32341a990ef0fde1a845608a9d03ca2a6a86ec503153d0df614a837c93ff11f427a914693ef2a6c86e8a9c83cb452c310848b0fe61fc43f786bb0ec61c443c781e5221e136c26e959b1502299c4fb8a57230e2a4c2de863113d6134409383530c7e0bcc2aa82a513fd27de310848b09ea170c89b83930952045c4fb51478a3a136c6a2c48b1536451c4ca81e50efa1fc4acd90f10692351448b41e58c421d8c3c784a5209218f41c981e51525451e310914f0cf22a4c3f887630f1e1294110863ca1bb16cc86e49f7a65227da86eca9d1536140c54f8fd1a296359619d92b89a8b57bc9528a66995712640b845039536323431c9567132a140c3468693153a16cc3a4c3510e9131e634991ca8a070d24ab389951536323463c8a570b6a140c54e8749a7320a5430e94cb294a15544ff45039536295c2da8995052a18e43498a8b21760ffc533846d14ea3b0431094cb0a062a4c2aa87b5239a1d249c54c79aace265414a8c8d18f22a7434984f50b0e47ec4fb88d7152531e6ab389950b660d2463c4c8d953617342e88a9f2ace2652606c1f7181930ae03e80a09813103ca4e4bc79f8638bc2518fb890bb188c383878f25fa451ca734761829e430a395c3751fcd137e086872b09be1d841a189fc90b7) (ReplayFast.packedGroup 6 0x455661a8b9102ea304286cc0ff288d41e6263845e948f29042ac8a46a0c7041c86c83049be30fcc8aa46ed8dda1fba43bc5b3222521ce30e92b490df3f2481a83751e9921ae5d08be102fe311202cc3f100b1219eaef865690cb16ec30e855d275a46fa430c5ff0c064e8242fc87310ca217c430887710cd217e439804d008e136c230905b0a26141c437885f23f64dec43548779be221dc82ad5a30f9d37c6026804700c6019434984a50af621bc2ae90791be2112482e4de9a0c637a42229054a0b711f42304873a0b621ca835cde50892414282dc4a510de136c6a2c61d1a8937be835905b088a37baa3fc5df080611a2a02c40124094fde1f483f308bd0dc630e85b30b9a4fdca0283712995501630e94c6a7ef16cc30e92110cb54ede19e924f2a860b129d7c3e92622131c01383c4a7530d4c8c253a589be2cca9d0c049009a13629cec62725694a9e31492a72a864e4a9cdc5c7226d4e46af48368a7170ddc1ba900ca19b0f9c866848508a216ba9c0c2ab0696079c389c71321c54dc62d6859d2bc14d562e28672a69b066c8b7534983c256ea8b9d17321c54cde152862f28fd4bce17e8fe6a5531924245862f25514bc61a190faa25717141a1912aa4fb056cae74d738d42493a376d10f2345162e0bf8d72862b13ec24886ed24fa0c543f7858b0cf94bae3ee87790a894b362489548a56f100ca6c52858e0e564a936c3e70791484e24592128af314ac2bc526586b243c292bc5b30cad19ee2dc86250cad0ad635187f50cf508ce15a8233065147fea8b8378a3b3041c17382e3041a48da8eac2fd2b41438e2ea90e2a10b124427d9084a3471004a4f51198c5e045c1624d678246502495b4c8d8b7647fa582c35129491f4e19f8f97055e359c68e91d48d17021401546358bf617cc19894d48c670cbc19d8aa4861b041c01d803905c90b6e083806b007600e4034950285ab03cc48841e5840654020ddc55524c1041e30d868b061a06ec26e81072ae64872083c68b0c6a18cc08385672a6d041e0dd830d09ba079408382d50d1618cc30d85ff0c7a1f4c3d4808f12e216c4a8e88f1223203cc48d41e58d1606ec18681e50c3632348b141e58bfe18cc16a810703762a7c186868b0c36023cabf80f309ba079416d8a6a861b2c140dd868b23b2468c079830d094947668ec91a2a16f08a419f90b6a3b31a2c90e87e50f52041c58281bb05aa17fc04794f52afe0c344b551a3960a1a2c31a86330c36468c5b995370c7e47d4a6b51a3960a1a2c30d85b10ace468a582d1d9160a06ec08385ff24ae272c88c80f31505495e08381bb0bfe471407989972afe23ba8ecc1bb05aa023a892c0f31321447e0798912981b03cc5504b05a23e06ec08382d50c6617fc0478b05238a03cc478957f13312c164e69119150303cc5424837808630323e1c33124d906ee89281bb23b229c20ddca810d1616dc892861b24ca0cc432d87e30f1e534408381bb0bfe4b844a341bb8f862a0434591250576186c0dd898d0bba29dc2b39582837716dc32285270662196c3f29087137e149c32285b70662196c3f29087106e20cc3f386df0f521aec20085670b9e2c14a7785ed0bd61eb44ce81c9051e0a6414b81bb08de08642e382570dca024c35481ad25e11f0e5409125020e1a2c2ff91d9121e297c3e1898d273229da8ecca81020e1a2c30d85ff23b24b8492b8946a3b316dca6d89bf0662476432d5265a43e29da540c63324ca270434586350c362cc454085b12345499631985ff020e4b844a451e58bf613ca16dc3b50baa0b6a8ecd51f0fc544968928107128e47061b19550a24b1a2c30d85b10ace44948d1d39b2a39449688f81070c6617fc93789c0a23f1a2c2b392cc820f041c16a8633223e2cd2582c5cf1609041e08382d50c6625d488fd11f0d1506ee0fe81bb0399041e3458107223f447c966410785aa18cc847868b0c660b545bb85b1223e44943db951d13da041c7608ad4a24b447c93241078c660b5488f861b0c0a2d9c31f87cd221e4a943f681071615323664687cca23f1a2c2b382d50ab22dd286cc6030bfe139c09684d2a11f03cc552425d831e09726a1d1a322391da686c912485ab0b5434586330c361da44b6855917dd1da61a9868b0c3616dc88f94df12d60b5600282d485b715649d242d585b60b543b44bef86a62fbc31f47698c661a2c30d835329be2d8a16dc2d523ca18cc847876913ca0b6c27e8633159a4a945814769881e423c8f282d50ed218cc4f2951506be350a847c68b0ba60d4c87792c323cd1da684782db09f613f4245868b0c66186c30185ff133229ac54292a514b607942ac91d923821e4c26d87692752133a2c4c9c509fe26b216ac2d5250a1a2c847921d0fba1de41a992eb0b123fdc4b752cda43a1f8c932c78f24c94a16345908f243a1f8c3c792650ab20792932c61b0c7d0b56847861b05aa4e4c3ee857506a644740f242d58c361a2c16a921f8ace4874908d2f30fc5350e1a98d4285ab479416a951513a90b564ea82d50c660d7c33a83530d2a3f9a8f2c68b24221a2c30d914f0cf21fc43c7863f0c6a18cca9b4b058ace2c12847d21f0676423c345921f0c36467c3f187dd0f1e15d433c91e513794846af38678a11f423c1a982db0d16186c30185ff24ca25142ac92cd223a0ebc3f884cf0f1e4842932c94109f6))) (q (q (ReplayFast.packedGroup 6 0x335e2228c3499632e44a5586090c26133a63dcb9302f22f425c8d3ed0b3e169c5c84c6580162ec49f68c15013a304c2228c130b4e002c9f6859f08c652ac60b86090c26133c60e8c35896614d25f8c07727dd220604e800b0b3e169c2ad888117231194869488183c6002c2ad88810a5614b45c894ab178230645f8840f001614ac29683aa97e330d46718ce517e2420c89f4c3599e21b2c361875d227e33e25f8c0c725cd2e46295852d17823402440c55b0882434c055455b8a5614b41f694d883c70274005859f0b4e078c2ad8b91010a4c5423290d3015618245c887750c26002c2cf85a7013a021498a846521a61364440803d17e230466808ce709722fe25f8c59f0b4e0274232860911062f5c6808cf117f21ef449886d5032253d43608691199a29848458bcf86b61e325c8c00b17222ec6a2393ee97230274005859f0b4e4fb423290d3172202ae0558cf3088a33a25c8c00b2956434c3098609099e2e44154853580161444971853485532ec4154453595d60cec29a4bb1976212cc25a8bf29763339425c8bf697230524a4a45358a562b945738aeb0b6e189432b87e50d76156429a455b83c600fc04e800b0c12167c2d386130a5631045df80310d16119461c90d3018e111c61b90c5187a52ac61d84cf028612cc5728ae70a4622045c081851862199c57585b70c4a48743f286bb0a6a155c2ad9176910314ac2968085085e48e4a564775809203fc2bb468ba7da30f20f1c00b026703e49f78077023d02ae223844919c5002e66d868b01562f3c2958bf1182251ec66c800b07c65612005c00b1962335a005c0ab179e2fc4608947b18f6338461a80ab179e022c5d88cdd088e167c23585a708ca336407c8133018606ac30486130a56049c269893111022b944418ae7034e002c9f0834909c62e440478d4326a5002e01f852f0ede1dd48b486cf226604a40fa800b03de02840f18c6497e302ac5e7933317e132c62868ce097e333748ad8cd917e255e40788ce10a1a335c1ef9175011e05dc33a9501196131ee0558c7b179d456e2848ce0a2ab18243098049009a135288ac04724b9335607b910099930aec853408b808e022a649c52d24d931ee09e8c35a6662fc2099ccdd01562f3c01c859f0b4e14b4255957909662fc466a804902660f34a529100815702ac649468ba2b630d22bbc52f0a5a00dc3454131840a09c488a40bd8b52166412b40ab815604c405e8c34826304c4055817f17224cc466d41cd84ea5192098d41b015602f62878cda815702ac372810b0062184c30a852f0a5a547c63280430aee073463d81f9280e30d40a08375199250e412f82631762011c05e8131006e0354041802b237202d2098c0bd280e455205ec1cd18f6547c6328031008602ac372857703f2501c61a814119ae04c41ba8cc92872098c5d8825f2b261ab43ac819d017a110423c543999ae564c09886aaa80f336c8adc51119c141e606e8cdf82aa417a628d44d0d7d073662881cd186a337c12281811961337e2d38599087202c427b8cda98a34f8c12182d11722061465841cd81561b94a8f81cc83ef055464c41cd98ca31440fb81b902aa08448ad81cc8aef335c06980cd18f62e441228243196250e46284131879e04c2055d51f01562fc436887bd2af23372098c52b2b3d02ae055958318f502aeab98cc90296319402180310b3e16a4296828f03f2337c143819f026e04c400f94d70aee01cc05580d701b60f1c61a8cd719aa0504a034577829655cc66485a90b3e0a3c66f8287033e04dc098801f29ae31940fc8043006214ac83c8c35028215da83cc14b2ae633242d4859f051e337c143819f0262007c05b813729ae31940fc80430062182483c8cd922a2050c22b86a907be335a83cc59f0b4e145483c54d78c1202fc06980cf016e335c61a84570a2a454266fd5731992337c05f80cb019e03145c88c351762020c0ca80b499bf31940fc953d2ae633246328043006214acad085778d520f3ca6b857719bd56860a58141281e30d2acfc577196555ce1a49572ab2714ac2f495858ae6337aac1c14b285955e6255852d096a12e466c899519a9550602181fb0d51535e1e7954107ae535c66a55738c12167c34883530f19559606180cf17591e3605886950f1943d62f690f524ad556e0cb81b48f1b14ac2b9878caa2714bc10281eea2b3544c025859f0b520d7c8ac95138c2a544a6f3c0d71bcd022e01c852f0a5a022c07c802aaab30c641a3555782e6219a8dcc19f02110c3630a8601061a0b841718243237155265f58bfd0a9a2fca847d08f16694b8e295852d0c02472c1d54b75aa9230da479c44121a51e3668688f30a561e345ba4cfd99fa0f8c1f08cee99fb4b8c67e53ed8a5614b49f65549984e15346215517aa2e3432aa0c3dd07c63362a8fc52f2799314e66a853318a5545e639854d19d9544ea7a87ecaa07043453d55018cce1a52a7ec2d327d153de6868ce10a663172a7ac16502ce4402a6dc3f729e52ef6a6d817f02ea2ef2a79c2130af153be350919ea7e74fcc5f054dba3362efaa6cc427074d535e29684c707913126624853318c953560a481b4a94b02bc2325417a82e340a479c5670a5623caa4fc5e91909525e58b8ae309f22c828dcc0f7237150dea1b8c2ca90b315c2998cdaa88f169c29585990a5a0fb49bdc43b0755) (ReplayFast.packedGroup 6 0x4ac62a8881026231a40dc8047006e020c88080eb00a2014c05f86130c2a09d45c3946503c62fd408490c7039e33cc1f486e319de1b3c25a81288a6b04ac0688c968257030c09584d5175e084412186150c02091465b412b8256058e22b8742825713540959331008e1dd401b8083220203ac1fa81630a6a2fe20b1c6090c261dd426c84d5008e056c01b8083220204c405f913d01720594970878d02c631b4681854d19cd058e26a824300160e4c25293eb0a562d045aa835905560c52095c047006e020c88084d502620fd4121804f017e18542b4812b0172097c3e386f30e861cf4075800b17ca2fa45f58bf32a9206e41c2935b094a058c37747438a5a3d6239ec08309aa00dc65f824517991bce26a80830ad200dc1fa86f2825715a401b808309aa0fd409586f397fa307c65f817317bd04ae26a8243010615a42208457017e04ac098800b0c12167c2d48615180a300c5f28c1328ce06e45c3854d0e861a441948c0f094a1bcc3c6835b26b504ae26a824307ea020c0238037220203ac2b4844108ae1f2430a8609026202fc00583930b3e16a45498b870d220ca439e878d016a04ac624853318a6313c2a68c328257115c02380370106440430486130a56256427d894f099e04ac14e8df0970f067c13a80b495271cc45fc473d810600dc22084570c2a18240d5859f0b521a440d183290f1a32fc39e817317a11cf602380370106440407584d50262090c027873d02e62f0a39ec00b070a1534a3384a50e7a058c1ac8c4e82c7002c01a852b037214cc34c816316a91f2630a84d50262013c00580350b5214ac6378c59183a2fec6748d0903720e14299854d28ce258c5aa873d033e1a64194816315250fd61fa94f28ad3020c0238037220203ac39885688af30e141db456989aa04c405f8c6d0a6a02e413a82ef199914d6093805100aa002c22084571822339c09483850daa1cfc1db44d5819e0344ab28b8718fa020c3988c7e80ff0f4c899400b801652ac005807f07e253cc00584d500fe0fc4295852d074e10bc2d4859927ea15e203fc535171615a403f413398be090c62d407f8a6a04cc0fd87c900fe2e54a8f8b8a972b2f0c0bf8b84961f03640e645698ad2090ca8f8c5e8f9314d45c594330ad3547c62d45359716002c26a807f0a5614b429a8569178205445cb930f02ea305a2b4c53500161354295852d17aa0eac2178c35172d14d6005852b0a5a336400584d527da01fc5e484d500164fb467e8b8b02661f2460c8bf100fe051462b8c9d0a6a2e5402e875d02ea15a45e88d1d182515a69f68cb5286605449f78b0f261e01cc03c847b088a300c5d385e9180e04c41508c0504be15a265acbd308862f725cacbf100fe051429a805d0eba2e5264ed3f10015315e26a800b27da33f45c587c917e201fc0a2852b0a5a00c402e875d186a2f045cac00b27da2e545c99475173930d60bf807e98332fc403f814500164fb4295852d27de0eac03b842f177614d402e875d08ea2e540ba817f161d14d60188033005e14d45bd4bf1aa3e30d25e4c0bf11022eec04194ac8f931f240054133979204cc5cf4bc980164fc426a4b8b801613545e4852b0a5a0eac2178b8a826701fc005817f02ea2f7c0998c1e979301fc005817f02ea2f240998c0a961f2f4c9878c148f9314ac9ea455b842a44d226ac00b09aa0fb49f744d5801614ac296859909aa169c9bd4535970650cc5c544d580fe002c2ad84d501a233c226ac00b17e214ac9ea8cb50ab601fc68184d5183205cc5eb44d58c2618243ba84d50a6a2c3c67893fb19fa14ac6828bd70062060408b8cbb0496091462b9417106e2d0c5a487c9011d2fc65f8930f193a0bf464e807f05a630640bb8cba997f012466a4bf197e2002a3b9c3df08ea1dcc2714cb580160fc42bc82151939319e0318578970f033c0648b8697ef051409e8bf6986b01140218c668a6b14d4673488181a2510a0f1c59f0b4e117c79f407f801630d403f81e317e2035c304859f036a065c34880b10d291adea0a855d0ab22d0a345ccb50ab2159c52141e383c630d403f8511176902f6078917480ff002c0f18ba90a5a14aca5b868b188632fc61281ff006614bc61c83e1017a52ac61d8881185230b4069807f0dce51345f393cd184e3324960407f8116300435b8c3d0a5614b45e083ab1702103c03f94bc98670d3c2524881817a50bc61640bd977e22045c080bd007a466c0988c2701b2011c86c8be705de073461940bd910232fc05e4cd9881e0eaa66bcc330262309c1778be691032204a454cbf985a4f8ca1982d1177e30f465f842f291532fe65f8c30986b31140058cd719b252ac304859f0b4e184c29593d5099e117c6768cf719fe342c2218c3499b352ac28d4cd780164fb46824c658a5e14b4023808318c932c622b90d298cb00ac30986150326063c0844bbd99ea11146754bb1aa2e22a25c8c59f0b4e1192440c42f18791d5607281b48a6b33e425b8bf888c703740ab81b483c7002c0f184630a6a4fc461e40a388ea028c3aa453598022e045de817d186253f4616446383c60274005859f0b4e22045d894ab27da2e442318cb118ca4ccc15480ab0a6931ee686949f19ed3196005809d17622e446328cb10b4e4fb42cf846318f6002c9f694ab19b205e45cb8b9519ae2e7266cc00b27da52ac5e98bdd17aa)) (q (ReplayFast.packedGroup 6 0xa9495a882a8603189c00a83010dde4ad441643018c4e0c02184c03b007a16fc2a54301866257f215ec5750e0507360348039007a01ac24f849d060638d200ac301002a0734329867500d200f403586950a6a0af42e385c110fa23141cc83031fd90af629a80150cea07343298695044a0c0430e8647006e00ec12b943d051e0cac15e88c5233e1fa43528698857b01a401c803b007a01ac2a3922d0aaa0c144298e3f0c7e329c7f68f63057a0c2229ac225002a073430e85cd0b6614d4a1e832b06a6483a29ac1cd0c3a171c2e0921f060200540e6887909ab2c8c5604301839a005401d803d112a0dc42aa8567252e22320e6c535039a14d40e783010e7a1bcc26a806b00d20c1401c806d10d2218c436857d0ace045c71e46f3839e005401b803b109a212411285c704ae0734429828f0de6211a39ec5350e770d14a7546f3869e4dd229ac015006e0894180887f0b8e00ec12b88d90b9a0a3c9e2832b28c51356002801486030c0429a86f3039a1352379c53501e63b040e6886c8a6b073c00a888d0c3e0d4ca6f88948943128c82243019136188400a864700d200e401b803d00d614d4377885906021bcc6b48d1f17121284251956a8de7226c29a86ef00d601a41808859007200f439d86f3007200f425e84111fea144c803473b913614d4377806b00d20c0442c873b082200e408b8e370a1a38fa39dc039007a1bce08b8e348ddf0abc16d469986a60de22b4ce171a9a05e4756454d8b66196a1ddc5090d110a3670c94e51d5d00561dd80150519117e6908e0f02ea37f200bc0b3267252a200ac3bb08be005c00a817088bf0eec22f854d268a202a2a6d34501e6200a22fc3bb011e117a29ac0f310e11356079848f90d2073c438445f88be0d94405445f90c601a401c803700d60d2c181954c877707a41dd836123861a4c44d861d0676225492b87e30f1e255c44843bb83d20d8404791c2839b0d0c0e643098f96128435841e9913e07a426f428d913e03cc43a41e985b60434157887483c70f1c26c41cf8c62123a0e6c2250b8a50f20dcc04b008e16b42d1828c82c7204427f8806826344d4916412b8a663e848f140b581b60f9c22b9459078d027e06382ca80a34afc08382d8809f19343288346802702b40098be700a2002c1c985a70b320c245fa80c7174a522c21a851117fd004e00981cf0026014405f804f025602d40aa809f006e3194860409fa85a027a095c00b0726169c2cc8435291633c40638bb4816b02d408ac0b109ed02d6027801300a2002c1c986090b3e184c30a8601016a090c17284f50a16144426986890f1a091415f93f3143a286c4fb8a24816b013c0098051006e02fc04f808318ca4c2405a86090b3e169c2cc852d0a16045422f92d50791013e0288013009e04ac05f801f0b32169c0058393013610d42888ca88257053c30a86010116048404f8243048a0b8208dc32102e1013e009804f26b9027ea1a8bad018e31f2027c013017e014400f85a9286653f4ad487da8027014405686130c2a04c408d80ad02623004078812b015a30040288037017e022c5d480c5010230a412183f5184a544c009804d19260f9c9fe867f1859004e00580ad186e0e14621804f00a600d46138b750372004c34c87450dde519c04f81e8826302b40288163026230e20b1c0ad017e031c0698ba91852073466b4131a66230f2095c0ad00a2007c3988c3c823730e406380d3175230a40458243048a042409586150c020b8408d942c82574fa4616408b806e14bc296911480a3058c0568051011614542838c3c811703340568c390a2e33da028c6090c26134c0b180ad011604ac09881e300a22f9c184c50f17f1078e61d850f19f104c600583930b4e166421e850f0a1a3112028c0cb018202b40288055001614ac0e78ba9185230dc1fa8131070a12dc5ba83bb157a2d0439d83990ede138a0e7c5190a1e3412095c08b02c6032c06080cd015a002c1c9859f0b4e166421c8c3917ea2ecc63e8cef0262073c679845f0255073e6348197039d04ae02a80bf0256472460a408b82c6032c06080cd00aa002c1c986090b4e185430785990a5a180464994b5079a0e3421c8bf5176631f46778cf519e612d40f1812b182a022ca0f8bd283c7169c29690dd265d058e0568b81174214445cc412b896a002c29580f122ea253c1cc8920815b015400580c9018613540958bbb16f20fd40988b9f170a058c5c983850a9a02b45be81e316fe03c418483bb26965002184c163172612e45ce41e38016058c5c9838501162dec5ce84b929761ef2056c0c9025613545dd83f5173e030c5bc8131170a058c5c9854d03c6011c86c80ac83c7002c295803b0a6a230a056c12b019213540618b7902622e145dd83f5173e058c5c9854d008e002c30486130b5218542958b7f03c600e40a380ad171a0c9c2528309171e067ca4384cf1be2082c4b185358a662e0a056c1e3007232fc09580c909aa030c5bc8131170a2eec1fa8b9f02c62e4c2a6800b0a5609045c18533015a067c4b140ad8c12167c2d486150a562e3c19484a512c602b43488bcf13b5078e064812b16fe05cc5bd41cf85de332a095c0d10256002c26a824318aa073c2998cf50fa2325a0e7c0d109aa04ac440813118d200dc0418245039e332c1778bf50eea32fc5e641cf89aa14d410880d10486) (q (ReplayFast.packedGroup 6 0x2f123a3c65b21ae1c6a254c33b0e8e12943cb88c10fa6213c3148033006a00c492793b70fc617ec3b184a9111d1d1e3a38885116e1004198802f006205840c486db0dc21de43f484f10be64e4a3cbc5b7233e1e5c44f47478e8e233244fc033006a189429c4747913e21ec3a388b6913f22d4252889f116d22d601a800b0ca222d49b3883c916b22d43f98403006a002c87985df0cf2235245ac8c30c4a22d446048c38d76100c2d98035001600cc29c88c10b7e1ca441e8efd0fa6177c42788d5067a0d74a5f48b58c521f4c4274747913e12942d9802f006a0ffc20b87470e961de43f291bf0be618a42788ff7109d227e46685b3066a227c8a687e90cb5227e8cc883d119a16cc0178035113e21ec1ff865b21fa105a44fd2a51029226e0f881f300f200a41e3474f876a175427c840109221d3c2254015802a32fa44ac01522b1224600a94f4911b0054af54235802a08d20ecc01503b1220600a8fa890ff0054925467f802a19fa43ec01527c921e600a909e90eb00549314871802a4b3a436c01523750e3e00a838e8f7300543dc4869802a4482203c015080d218e00a910090b7005485f4859802a424a015c015005501ee00a807a8f63176c3d848559ac23ef42088fb68e93539c3a487ca90a7193cada48518bc207b2426d44b0cdd01fe022807e90971924909412b83fe04aa41bc033106d212633a8a9a908f192484348458c4e463a420c6271e89079608381e48e531944394409f807e027a41fc62124b120ee3158c94907316e442d474d8b721d3241ac62724551bbe2dc938e8af3036c37743d187a215e2417c4f52a4920b60608c2a9057041c9194823820e414a170c10705c10b9e08382e685c7041c1714637820e18da40dc18f2785202e311956a9007178c98f47f98c8a21520eec5c103b911c62e784708fa30a9c9c147c9820e4e1a2c6c6490b191f1e3248c9a8e93188c9c647438c4649fa39ec61f1fd11cee30f94de8e57187ca6847218096511238fd18100151c2e00a83f70426459203fc0d100fd0ede09d80ed0972003ca1142e5820e0b92166c0150e9101460a98050801f1b0439f917b001e0eda0a8c15105991bce01780c10d3d1bbe22b80b68d63026c124808682d303fc0cd81688aaf01cc038857a896302cc2f1835f23e5127627f894c891f0f641f0903a860b13fc7d5430184ca098c7c242f19b7e36dc1308dd685b739340bf8d7c83d3008c0138170839f1cac79041cda582455c7d141bf820e0acc173406d827e04a2035c71f229a1a8c3f484f10b06196a034c5c504a609640df81de80cf0ddc6e182631ee900f66d58eff04c63c1201bc8510e421512016d02b1afe104481340198c4e47444b74015802a00b400c8037107500660338015005a20b4155806900320cc42db8625093a483201bc037007a48b2034c067002a00b41a5882c805b0d440348067007a00dc9168869003253ac195919f0fd21a943f1878f0e221f7431285270ff2191401682db05460bcc178863f0c821ac41bc813f03f20f8c25881cd05261aba034c019006e0cc41a6861d05b60a8ca50815c80cf1bbc01b4019806e073c01e922d11b2073c00a8845052a073c465801500ce01ac036857d0542073c0358015003207b442288d30aae079c7b8403b94ea4cb201cc5ad087100de01b830103d100de01d862300d200dc0e78015052a211499687e30f1e00e2034c81b00d601a4182870b0de60d8c247886c8de701ac00a801903da21043798f768e1700541a88840806f00ec0e7801500d2019c03582a1006e211446c870b05f60d447c983630eb621c2385c1cf104600de00a806700d60a840348019060a00dc42081ed1ed61bce0f388ce8073255c41f403780764cb43f486a500d601a41828339002a019c1508039006e38a46ae869982fe0e0201dc1cf002a00ec01e88591056214c2d985d1052a18749cc94cb109a155494b4581892213c226ac34b0e15123e07988948613079c87141cf839e0c2444681cf061222d426a8879039e005441d865300ce00ec03582a12212534c2474309839e0054035806d061215f42c084d5105d160600a8841107220d42b385b1007200f4a90885b073205e472d44d58b8a00540338037007601ac27a937109a90c2600a806700d60a8430f8309052a16022cac6490b29160601d873b2212214c4368c9111290c2618481cf0d3213d4379806b00da15f42c08895073221f2379c309007a3ee234cc309039e01ac036857d0b023f1c2ac88ce8b03159c7e6430986021a4c047889e8603160418083090e761a62184c01500ce01ac150858100764422180c01500ce01ac150858106120c0401d914f0de6442424746f38612453c2c081cf0eb61cec4264699861221b44298333093d160618088d906120a542c0464782f23b1a2c0c30111b20c242c088cb06ba4dd22c0c30111b20c2401d803d0b82152c2a3861b0aaa532229ac1072131127e1539302893b058441c4309802a210400a806700d60a8400a8301108a20e42e68037007617148848257105a0864a4443018a6a12741848301002a127c416835929810c2630d86270c4a0c244464535893a00540338037007601ac2e3822909ab0a8412b449d893a127e1aa861d29820c0224ec301002a20bc26a883486032254180849d10960ce415292a6893b0d4c31380150b02) (ReplayFast.packedGroup 6 0x2361cf83190119343e7ed83771f39342e1b1816a99cb33947a54d098cee026a67ece4302e63b4a67acf4b203a06047354cf39e0e17a47944ced8b364912206c5972b81039e20680e703060604695440d9c3210346a74ceb86c6069a674cf311c3a06146a94ce5a03a060c6c54ac38ace15745614c159e963bc40b98e6a97ff2ffc60a4c959e6e325473f424d87d20f2a11dc23b04992f560a68bd4997732ec2b98f9c99c332ec7ce4cdd9f3232ec2f48cdb86ea3f7a21dc5c7087533662f48a3e99af52440d34cd599363d2a64ecc9d19aa31f663e8f1699ab0dd47cc441f8b36107a51dc5710ace28ea666cf171fbe0dcc7e94ccb829a52425b4c55d0ace2da23a7c4a5150a29ac3a78a8e999331f47a14cbf806200d40178d2497a301145e84c15982a383265dc3751fc932d60fa81f11765319623083e918c932767d990330bd240aa64dc5670aba258a247c3d3091d325e1778f7a992b0bbc77f4c91806200d472a4c7f8212218a5e7c0d501062f3c9844c7d9e1a17a47a54c6f81aa020c98480b918064b82636c29511c611b44704c35808230d2634cfd306ee3e52632c5df08ca118420483c8986f010461b4c5f88923fba5fec0cf17f931662f091e0989f313c70a4bf197e22ff25ffc14117fd2fc60698bf098af08040fe8c531ec13156a5980290791314e9ee8bb2989f382c2f48e1c98933c142f48f1e8de71bcc8b480a4987b3fac0ff8f5c986f01140218e80986b010c01f8d9898673d7c0ff90049857012c102807a984f11ac79d83e107a642d47a04c259c7a07fc7104c1f83fe07ec7a94c1d8286400260cc0cd0182379260ac141027639e2609cc87190a186206cc04701b13046608906d07ae4142608c3e107a64172607c0c1019a36f216fc20b04220b7a365cdc10d963eea603c869214930166028c07019a031c6874c079a9603046d84c05819203440618d1298071a5434181a297ff04f46f94bfd9e1636a46de4bfb841608441724bf98b66187487a4bf39fba0ddc7904bf1818a36c25f4c04d07ca01ea5f2c0f128152f5632781350d064daa5e8c03f1b392f3e97080b897933d441bb9024978b04345484bc18b32169c21c43d1888a1b2c9b283d09777010c01f8da697672ecc10081f91ef92ece7b581fb1f392ebe7bf81f91f3d0ef625b945f26960ef23e2c45f03061f125d6c2f3027e19025d2c55d0e912e7e0bd817d1a31117e6a3845e973b05d40b98d30876f11241db40bb832e02ea5cbc3d308860eda5cacdef088e110c6ef46478c8e358a5c9c1fd24912e3e349927a971b187431f4b8b8ae60fac86993c6971312448ef871a970f1fcc110c5b50f521d2c20982210bd52e1631792929707101c8794b81a76a177c304911a859b055407282cc96ff08945bec52b0b8216ba07cc0f925612dee0a181451c192de61f181450d5d2dd6217930c9683041c914431582c20c52560cf351c9e05cc76c41c3838607ba55ec5990cd92a6e0b089189527450c48e40d981b201ea53ac5cd2c0128762e885cf0b9626ba50dc1850306386a4d3c48108fe01ea4c0c59b0b2e011c02684688f3b18ac3178a408b17162c6a48f23030a38422c5c58b03021e724b7c35913f125366bc8e4902fe3cba46cc60d064123567638eeb0bd23bda469c59d0b2e5442468d47728f205c2467c2a513f9138638182fd09c11bd608382af06821bd2466c33728c5162e2c58e4091971df42a246e9a3de255a188c21d06b60c4201dc55d007518f63749264895f1e843c792510a9e12bc31e48c583023552461c5d72b3923066ac81831dfd1e7670881831a451bf6107821505c91bee1a790ef211a4a6a373c5d30b9a496a29dc2270a75003606286fd0df61b9c8b4879d001a028245bc211041a094a45ac42707490e8604383a0914b0d4c83d8f80913f166c2d18423010e529a447c67f134d22161b1923a90f7068c97a81a0909f082c170430f8bf60c3a41ec3ff277246fa39ec1c90e7920560b0874c8ff70d3419885848e9b0cc4a8d914d00d61fa42f986588dbb4254a4945858b660a548c5865a8aff19249394539805e00cc01a80311c4a346c2178e22846b16ec11a44d789f244ba254c331069e43bc3f787190d4219642fa9088890f0d348be432386a6565a189c1b1036601ea162d13b220643fa11ac02f006a4a520c4c8b703120cac25488d1066e213c083944f03120cbc2528337109e1f4c460802f006621ec3a6888e831300bc01882350b0a160c16284a502c2062436d8779214613c42fd8312858b0b1411484a911a20d0c018937e858b08d42c1857f095223443268035001600bc0188107055e3e5caa8815b0692062436d87790aea13c424384910c3243bc452863911a908d611a8621111d08d60178031046a062436e8763111e122c4c04235895223440ad8161102a129411a888509ae23549da8363058a183441e832306a20d048ea44d782c2129425488d1005e00cc01a84d70fe61fc435d874b0e0e14e494a92fd118221ec42786310682513a26bd14b119908d611a88d506a6565c245888e846b0584252881502b612a446887fb06c60b1441e889f0e36229431c84d7046a1694192835123a9227e25488d1005e00cc01a877f0d761d2c29c9295118221ec3188c78858b12a4468803300621fb4a7c953f2542559c151884f0cce229416282fd0922)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20c5e84c9d82f205ec6be4c958b8e096263fc17f1a8131f61a3824126760b92637cea31d1217a474e4bfd8bd240e25f8cbfd17e131b61778fe69893090c94b4c3784ea42e25f9cbf31f3d309e64d9076982b358c6c885e91b09107e8c88c9b1a46107c7034c038c1a04225eace2f1ce217a47324087813609440434bbda0ce3f242f4907696fb38bc2f48e70851b34ac1464ac9a8322f4a180ce6d1e9a05cc77942f191aa1a040b98e64846f0c0417882371f6521f671781731d8d1d5e7308d8302f23b9a340cf471e2116760cd87568073167401c46379e2e336c7ca4541993633d2233cd1908ce35dc0ba8ed488cf05dc68d443b959233a220fc17f1a7d0ea62cc85a70869091e6798f30846f099c7b740118cea136c20f843b0a12145c349801102a64c3c95f933309d23e5c1f7939b18de068412340118a1210ec00885df238e42d49cd40119a9a00420ebc64f073e342c7e74011993e08dc20f843b1ab2300c1d4868508ce1a0c3498d61002218dc0eb4467a1c2448c1b2816c83af171c3279427073e119c9958d2e802310ec60183a90d0a107c327852b0022090c11c8431252d004621d841f18060ea43428d591ac208dca1385090a261a4c28b85c70cea136c0088efd011e2ef467a4011812e4cac0eb888d18d233d463e85e91a3e060400843a98876107c6ac8d61046e327c28b85090c9e19d41d490e10bc22df21d4c5170a2614243278675284e0ea42ff868117aa353c43e43a9812e193c34885a50b464c7433b83a90a82075c1cf888c9807327c6a686931ab2107c11b867509b6300c60a90e122460d941234c158a2e144c284823719b1300e34985170a12107c21d82370cea136c95e8c030d022f3c0d282469807193c33a8b7d8d2217fc5be8bd5a7b610849854bd18c2a184c63f44678b8e015c2339219080d0ea633b83ef075200a468981e8893705ec757446783be4c640148025093510ee20f85130876054c2668467291611825dec55d094a1f0c59644678876054c27483f7083e4c3c34985170a1208dc33a8bbd0c6e353c5e88683179e3d2c64f868302a613a41fb930f0d26145c6ac867509b6119c68790e12246091a5e8c6930cea2f440478943123e250449f8949125e187c8864bd1a796068a5ded255257d10ee6a686750a2e142411b843b16fb353c67a487d999a3384624443b8876107ca29852b0c9e170434291388877356492a8e5f0a2e1424289841f087617848708c9c85f70bec5be443b8c9e1a442ff843b27b5151e995846488cf06849708bd521c250da21dd56905f64c2a20fc2370cea107c0a984e907ee145c28492bf24aa353c672441f846e145c28480e6846f19d411b852b1a9a14246a78d02846f1a4c233947b046e094421d8ccb1a9a107a21dc6850d0655640838d48883f327c233945328f608dc986840f048a356428b85130a12193c20f93692aaa316412681f119ba30dc5d98bff189e3c5c5f88031184e1ab464a87590bd211d478784431e11107e28b846728f6514c11b930d047e092c12285130a12193c33a8d5308624a5c6a78ce1199108de6a685090a26145ca2984671ac208dc21b83ef26a2171c43e841f048210ec20283a926861a4c92a8c6d26b1107e21b843b080a0ea42e393510c9e095c989854103ae101c1cf8683193908de6a68236848f023c4a487c3121d08ee0208bd0846f1424327823b0482091c11b8d4b0bc216bc17d8547177a19d420f4bbd8a2e142433a8d4f1e950bee1f795188477356423385170a2614245de823b00ee05b418c816d067e0bea11dc467177a145c28985090cea13a411d816d199208a412b85c1083f353c60a423b82b2107c28b85130a12193c11d86851939107e2338bbd18063564349841f1976533c0b6833f03bd2ef623394530a2e35e45de85090a26145c2338c0319aa193c6b44d798a12144c28b846718063354a29864f029a354c6b4c23b199235a460a4c0387de300c0a684e89ab301e46ac4d698cea35a42e08d4e9ad319d42a38d4e9ac3019403084e89aa7178434285df2b2133563498675199230546a78cbb8b46166c92a854318db55642ff8690982b362c0bf8e6a9807145c289846728a60fbcab4949d074a546488593a324aa1704349955903d25624ac844679a9a354c12286930a2e1424327867508ce31b460a8051266653f43418c031a9e32ec66a4c158d26354c2338c6d0a2e142433a8d4f182931b6128823f0496193c92a93590a8e0d1c30284310d0a55ea233cd5304a2092c12294530a2e144c284864f0cea522c233809b0a8e021c2f086850bbe06946a78fc718da4192233c3ef074a13a401184669abb2ecc61b86ac9ab301d42744d53993e142428b952c9a9f023ca1d4d4d87ee13a403a857a993f056464f933a9a974cbc94c84e89a93193c04686909a8f0dd47f14851837a214269ac2472325315e62b8f5703fe3e72695ce631c0605d46954bbd8bc21a142ef94912b212ee65de8bb89a5f3bf47e74b9f8b661d1a3e2ce15030a352a22fc7c508be2e7c69a8df89a4f0cbc19d891a95932b246bd817f1c9534960c081831a4d348e0b981751a5d34862e093c69a3f38a41bb8e3085f70bec64e4cd999b231a268dc1831a7534667968d4f02fa3aba180c30105e1344e86781de8e9f0cbc19d874e98d331a478b4cd999b233d20e1c2050385) (ReplayFast.packedGroup 6 0x5e47584d3d9a7a38140ba8d2c9a7b05fc0b98d3c9a8f351c78d4db9869e0a9caff907e9a8f351c7cc4287a53a2d9a0f5c1eb050d36de023804d08c136c60f393369b530d8c6c44da386aa23c26d0c1a7063206820aec34d02b91f3e88886590fba15d43e74d998d4e3e026c9c67913a9361610e85949ab3356471f4d7b878600aa36ecdeb20ae419c22286dc84c3376413082651b7135e67288d8102f23b6a323c6471c5d35a691888bb02d935660bf8d7099c333847174d4d82f223526a5c0f1280134de1029106953f1924aaf48cf8556233a0a8c675153d03ee07d8150893b13f424e48b5866e4aaa424c63910910f5e06e83d6913f0fb445a48518b56227a1c8c4050721080e1018850871f0c741c74003827e000a697c6292aad084e8e584848263084c098430d80920c32632c33d254d219e314886690cb172c4324bd980e207ba2a1cbd90a8630fa5fecbfd205922062308c6508ca013444046fd80f621fc37e4d19834e2b3c07f802a9a2b0c641b44d0b819e03447de4abd8c022af23abc757088e04d266ec3191b55327e0f483c698fb37ac83a844720cd1b766c68e6d1bd63a8436e87bc839f073c7cf4c538c9a0d0c6294c6588c22e442604c5787d20f1a629ccdd02e131266298c56986f194493346b58f7a1b4435a958c8b5b16b40e388688e9f110c2238d928e0b0d549b946b1a6124b7ca4584032bd116761c9800b050209ec218424d849a3b9a2cdcea51d6617a4755454382e6306a074c0e91a31150614f829d00f5126e2a0849b1c3205dc701449b8a82060424d45419c8e3cb40b98ed488673eb481085e920250ae67778e6902e63d220e2ccbd02ee306a0e0c1c10572071412a424d9d8617a477840918816024209acd951a2a05e46d04011802204d40a98433049a150409a81530bbe13348e384f68a830044126813502a613a41f78d4d217617fc2ef93f70b36150ca4195f51ad2309a22ac0db23e1107e7a68d8d02ea3bca17dd32d23de41fa126c011026a054ca3082fb083e30dc12684db1ab210ce93d8124883f4d146a542fb8022093409a815309b6518420f82fb261e35e4afa84f5266610cc9848d5888674d14ac5441fa8a604d40a9942b05f50f5ea01935c85f704d40a994610022353460a8d790d0251ec6d1426b9a5e413209ac01104d604d417d94832482067c63242fb802209ac20f8d4b04d6004417d83d70d62167409a850708a90f5e2858135802209ac20f814d07ae04d42ef84cd238d107e9a29240826b0bec20f801104d615043588245029a04d42ce810104720c9c1eb90fb09b64f5c290846b08651ac68e19241199656fa2a0c41f04d60bec2a080df029a503a2a0c0110a2a09ac1eb814d0d1e1c14a9344338e9e3f721ebc2fb083e037c1eb826a883f09ac0a69461002235345de43d7829a500c09a426b85f600441eb841f0a8210cc211826b1a950fde1fb90da8a830bec1eb801101be026c124823901123a1c6a5441f993e004420f8d0b05f60f5c06f864f0022107c85d86090bbe1ac220fc2fb07ae327c63e8011083e35342908427048a31242a0426ba38609ac743441f80220f5c64f841f0a41342e23e852087af31f417d80110c9e0f5c68590bb0c124da46324d0b85f60f5c2838c7d2612004412684db1a1613d46ac4d0b85f6342c69b4d59972a366269bc3d70a0e327c00884559a9a0bc21ebcc9f05f600446ac8d7b07e60f5c126845508ae34dcaaa809a87af004417d8c9f1ab231f43278d7b07e60f5c85d85df0c124da4a3f8d3701350f5e6bd83f300220bec64f8d5918fa4c242428d4d07ad35ee64f80110a4121f643e8f10993f0bec06e815718fa06d25cacb9520d637ba63ec011268a327c6a580111af62fcc17d8d851b524c8c0088d7b18fa35349a28dab03d2265427a91d70a423cfc1ebc42707ad36ae1a3824b05c931f69a2836318fa33aa6d4cd7b1b0a00449a282fb0c9e06840238f3f01062f442ef840316f90f5e73690771e9a3f246f58ea120ea415c1eb80cf076d369e0638b969b23031c0698dc09b0b0beca458d7b05f6342c0d04d83a61a06826acc0e10a4131f6a418f3e839b3e3c7798deb039a3da217dcd8300220bec6c28d911b4e35646a584f5226205b42fe860d18fa117a6bcc0111af1107e1f9922085f7193c0088d4d1b22352c2f091c304d644c46c185fd0bfe0bec6c2816d083d0bee17d93da986f30dc8e190b89b2336442838da79b0a0044ac04da382ea23526c8cd4d1b21366649d8d45126d36460088d8519e5362e06580cd1f7d36162858d849a9f353c3464c0f8196303a6c2c51502ae360c00881b51932155c5de4d838022356499d8d830a0e401a6c1c011268a35346a58cf31af700449a28d4b1af3353428a850b17790b6e16d8f3298cb141c6324d698a2a065c6324cf399e61a0263fd191173a31fc7034d5386c655fc6a7c68f0c1a4a1a6a4cb0308022d7a69fc5b31f4e495a698c183030234c21ebc3dd07ae40f2697c4491bc134ae9b681a09a473bcc73681791b19346e8c192c69a334fd403d4d138422397a688c87f05cd342ea29930c99e730540bf8bd499d3033406980c71a2133860bf8d6299bb02c41cf4cdb9dd2368c2228ee299b3025c5e88b7c99ab05cc0c08ed696fb171c11f85ae85e31a0446a82f102e62df2664c5cb0ba223b265dc04726d2)) (q (ReplayFast.packedGroup 6 0x282396c9bd0eb6288238ac9b9161a4e0458d46438d264d1407989a915b22b9c56e459589fa1a8c3fa872c8b271df438387be856b176415a458fa3ea255a15ac161080213f415a422188da08822c1c08f1665157e318955c86230cbc18844a98b2a0cd62f8858e82df0cd4254816f0cea157c38a93448abf266453c8621094a551455042698b6a0a542e8849106a25474a6587b70f6a17d4388878f221e0bcc32184b522e105be19a84a902de2a9413492a514b62a14547849109f645c435187f5150a2a3c27d8f8084d30cd42548aa51332231455084a902de0cd454284a5081e0d542ed8441052a19e43f986f90f522a3c3d892050b26160c134951d0bde157c05148c593322a941aa8a8514f2176c52d8a8f09f6474a254c33502de12a433a88cf268a4a94462808f25de2c7c55c847f82c211fa467c335065e03cc46749d19e6635f40ba8ed6919f2704596877b166123165408b14908f57ec46282da902b4ccc63f47f99b1a407c0c28e6c89530cd425447df96d254da254c005211d11fe1a58036866b05bc25483350cea18743ef8365268a129419d808f0cb211fc53b47df866a18743ef8a772aea2a0a3efc61d2bca1f8c3f4878f0d4a1f7c4c7954509491f7e19d91630ed71f644c64335866a19d43b5934508e24a7c04787dd17f22c323b5c33508e218743b592570fba428c243823113891e961a581611cc512a63d287df16a22a8c2548b328fbf1e940868a870c6616cc0b7854d15221f8c3ee87e909221e3c3bc86a50fbe4a9452e85450ff21874395863f1d8a2a623fcc63313fa233c1a387f9197234bc6618511185d1f7e4cd87d986a23ab23d2c753260a2a0c1a98a8d0d4f0cec27d86a68edb03fc0b847538b663f4231ac6350cf2263a31ad18d1bc9153e2948d8488ff1f943d180178b9615744e8854f03c20ebc00b4415816637f4112847f295211840f08414856b0cbc15a91e51c390c3e19d8d9880d718d41a7806b0fb2435c18745f9a1c6099c934458f8bee17e42c784f08def0cec3e746a78d4e1f7a32ed0d5253d05be0b7865d0dee2a145358aa1151e173c24884f9080220544cc8365094a12fe1da88570f3e1e9488787530eda13cc22784bf02b6027409381a8902b12ec25247a78f3e443c38d4715811e29e237bc6f7160e2d3c6b28b628def211c1b285e10e2a2cf45a5834b04620cbc38e90a30f461c9411286f713a11c56730832f1ce2215c3cf87a70e321c5435282ab06962052738cd6516bd39860798ae095cf05841ab4847908e2db44e6484796da275c6b289b2902b490c179837b02b6049cadb465d8cba20542f38a82902b205459d81610c3a0d2c155830a902b16cc19a861d0cb61f8c3ee878f2146255c1188b388ed72cec40a89ca8dd3255c573435b943a26ac1ad8ae68cbb11c42f38a8d14d21c6c19d8e608bcf0cec11184a48ac30d4414a918a89771c6c0f3917288e318748a087c30cba0aac1a5870f24f111be50e89a906b62b72225c9bf27022caa111c61d0dd2495a050c3b50baa14a424884f9080239c43bf877d0ea21e8c3b5844f089611c489d84bb097e179c2378561289a211c54f86bf04460282760c71b1cc31a8c3f3929e89af4284896416f82de135c5438b3f16a60cd45a88ec117f3428c11844d789ae2cf48a98aeb0bb22a141ac8bf90cf9135e26b8b3b15062ba419a87ce89af16cc0028a7d222629820b7c16f09ae2c2c5528b671acb398473844d78c6604345368aa30b661d1c54844a9869657620b7c16f000a29ac55084ff225a1fbc887871b151d05be0b784a90b6617346b2918d21fe298a254ca69151a0cec26b416f869e0cd40b78e2315e617642544e239c4643c2738c4f91ce13b063ee854c89af176426b4ebb854a1c4a759c60d0f553ac692985f52a893ab614a8378890f0aac243430f861e4de2752c7432bc53a1e24884f91d0e45b2389c1e706a21c4a751c55d29cd16161a685849d3b49f47cb4e878d4656f2740c3370c464bf2051c0c70145212e3f887ef24be212a73fc4910e9139ee591854c9cf3406474a84b520450af68a582bd1169163e325858e9ce305849664bf9a11a08c2257c4af0fc50d6e14a855d17f10c461ad95cb062139ae05994809ccb16dc312920e9cc7124401b4e618f064534118463b8c760e3272fc5e322712e765ce9194918b06144624e5b854a0d44a994c31979a30c272ace4d1e6605cc76b4e4b851a199c22f4e179a3e05cc70b4e41a35a3c4271ec01f0136107a71bc295119938d61a192bc9bfb02cc6fe4e3186864d5270ec34f27ce19f26fec5e30a8249d26a8d333212d286e70e8f1c8f0f1e1c333894d94362532696cdfd203d286e50d8d51030234b266bccd703491bce01f86f29c5316842d584649c4716cc95c4bfd97fa3ed2043cb7d010d35365ea8d4d1829387670e8fd89c4312d42598e7a9783002c1c98bc09c23384478c4e1d86ee3e6a70dd38b1f620dcc7da4e179d760ddc7644e119faa0dcc7f04e0b875a0eac03c945a896f41c475084b720ad381620093ba9bfb3d340c08e6c96ff178c5bf4df981c24c323ebc0730fad0b5616a893e9be757dc4cc4df18b9a56ba6f7c6791319379633c89909bc3243c48a83991215377e00280f3166537660868aa2973730fc0ba8b9a9aff393c76c81791afd36f61aa907b0cf134f669e8e1b1aa2) (ReplayFast.packedGroup 6 0x284a01dc03b138a2ce430e9545167500ee1b1955106c600ec2ec88850656189430e92570fca1e8c42b85fb13a518964ea85fb86a24bca2ecc675067613b4281c08f163913b62d984ed0fca196a276c7a310ae023c58d403b942226b4578803b15e508ae01b822b0bb217ec1af84ed2aa21a9a276c0370bf617641158503055e1fb40ad84ed0d762baa276c5fb006e08ac2ec8503055e1fb40ad91530922381415784ec8a07176411591530a062bac3128a2e8a0708ac2ec9153006e17ec2818491142e2c1c2e695cd2b9e056c3f682a310962b822fdc5d9045600dc2fd867d16162ddc5a9871b0efa1e3c3e9872b16e119f6af891530e0a2bac4e683550cfa1fbc8878ff723451c16af88e9c8bf7176411585fb0d4f2c2c5268b530e361df438388b5166917ee2ec822b0bf62bac51791530c4b0cdc27545fb84561764af894052be2285c4d98e37160d176601b85d920fa00dc11585d90bf618945188aed116622c419d862908024a7c3f187dd0fce1fa4383878f0ef21b7c35288b50d1e056c3f682a305820b0ca738641022205cc1f181ff07021abc14c8b508c4b189438d86a30fce1a76927954f1495189650c833d253e1f8c3c7929115c517ee11586f713ee283c92787dd0aea0d4c8788ae88bb308ac34a80370bb21a9c01b86250802554419f87d31f2e0d240ad81910e0a22cc45889cf168e0cec29385b7233e1f943f187dd0f8e1c443bc821f043613c42fd8493092a1a7436a82f328023cca382c4f921bd1896576833b2aa20cfc3e98f9715fe066c312919f0fc61e3c5328e788bf30d448cb45d9845617642fc8a3116a24cb43f18707116a2c5a2fcc5f91432292c19d8b9e8bf33a1c4da8b051611176611589f70dee283c4d5862925690b161da85f8845700dc11582c520fa0b145b389d706aa2d8c3e9873b16b10b165b39153167a2bd42ec835f146e0cdc5b38353058a2d8a2ecca3716ce2bd42ec844d93ae2d9c71b8b62845700dc115844d20fa27643e98b5b27322d9227fc3b50ea21e8c227934921c5113601b86950456113419d9551067e1f4c1a490230eb613fc3f794ef166d113619d95510fa60d241af8704845708ac51c82a518ca2c82115c6950e2a1cb41a4875b0fde1a84115924f145108ae19d84ff089a08ac51a444d889a1d6e2ec90ee8e5b0d4c979471595e62844376c62916464e4a35dc6ed22a63e02276c7ed02b62bac248915309da1a8c3fa8f808d4f0cec3e795510fa60d241af86a713561aec5724705935a2bbc35dc5db1cc913ae20082a51f0222943f887ef0e0e443c27585f3058605cc8d1468f89e217eca73907f05820b0c1f181ff02221abc0d7818701960e02226cd730fdd0b1687f87f10e221fcc3a885d928c6461414781e105062d7c04e82c5076a17a422646438a9a2afa205c08f157510260478ae283b315540ec422b8b9a16cc1154305a14e430c037959082df522c986806f19ad00de0b78221006e016434985df094a1a3c1a4934524f60c144c789f32aa62a0a182c2fd0a520c143248491081229dc4cb8db113f11026008840909ba4002204c529174a27c2182ca8d1322554c4fa4059806e08840b78305150e016493d89f314de0af454140598b8a2a0c5378059131e4a94af482250812102c15e89f326520d14935851114fe190c1a4928080b32a0c1aa8295229e19e453f87f70d4a18d44f9952326520d1492a922d0a1a07742d280588c6b0cdc1bc43058d7649ec382830513fa129c53d4305860a18d2382c9f5094e29c235dc7150e0a1aec182d5e907f613ec90285cd060a29da382c6350d77023c53d463589f618d44cb8a770bb619e4ad786bb2a46296231ac5c5092213ec2e686350fe21fbc3b1878f221e45c435d81072a46293c4c4955d229e295235dc4fb09221fbc88791710fe21d8c35d8705105e0e4c41f471595222a348a587f10f1e4a44538470593de262426e87052b324b0c83f46bb94ee26346f789f106aa0a543fb83372311190eae1876d2121157e27d8df0806f08840b7810d0bbe1a4c34493450bfe00dc3499283065603cc4db84d5162100de34985df0d1217fc63c868f06924d1493d92830656157c079849102c200dc5008ab70eb626722afc0f313722c6c3bd8b1c89af1204a29851c88975024986884687fb514c8f54357944e1d6c4e1422182de0d5c1108693268a12941fe844b14d22a0c25d899688972a341fec693094a4d141fe844b09ae157caa3898e8abf0ed427c84dd1711135e34984a5268a551c4c5444b94de297c3d3885687fb12945318a7d29fe29c2110c35704422a8c1ab83fd0896135c82a8a6089af0d5c11083fd0a0629a2225c3fd14de140c52f43fd94fa298c53884ff060b188426e924c84430d5c0b7822114da2a1c53d8489152213e48b6877d0ec61e3c41f839309ba42ac8248555239a2a62110c35704420c145308a6f09fa135cacd4305892213ec2e6918d0fde443c8b685cd231a1fc43c7929114bd08861ab816f044229f453185c321fe1fc43b1878f14e21374182855f151108860b783570b9a298c2258a6f14a20ff43c88a7f04421fcc8a5444b8b9a43fc3f987f10d761e3c22583fd14e2461c1108a8888974a44527435782de0434349934506ae190c079844b1625190e1ab80f315bd0d5e34993450c8603cc38a927b02c21cb41ab89b71066))) (q (q (ReplayFast.packedGroup 6 0xf217ac5112b8e44aa033cb6114722d94aa989d8807b00f40338d1f03023e42162c259051e0b0e1bf933506f108d60478b2083c300dc11783632aa200620c4c55d06a23ac200cc22f003200dc1b193b50c1a55ec0ad8189046a0b0c32493b50c1a17fc1b18b810f560bd40f08a49169e2b4415286230922494446541e185ea14a42ae85cb06b6439c258828f2a1a07841628ac72a1e18b4504435b8c92261473f89cc85eb19245a58a4513ca2b3424890e70a8a54343be8f870e850b0e1b18235276a1834abd815b0c924ed4306836317021eac19582c305ea29245a786230922396a17ac5d70aba0a54162879914110b162da85ed29961ed42f9910f0a890b0e5a58b73159a124414a835123fe151211acb63146e113c5af8623215212c20c4c22f003200dc9da860d06c655ec0ad8363290619d4047833b276a182430685ff0bbe11043288b810f5608d41618189253e1f943f187dd0f461e3c3bc82c5092216042a283fb1a6a439487389a11f5e25e2162c61d058a439c00b950d145a3ebc5a142c592ae272a0c4c33b0ca2187494f87e30fba1f9c3f487070f1e1de436f86a503120fec1ff8d3521ce268a161c33b0c861f8c3c782c30c3a479c4ab8a35095e2d5a161c9d316ba439c395950d16a908d619d82c3046a0b1494f87e50fc61ea43888a030bf2281a162cacb160a281211ac33b0b760ffc84087e50fc61f743f387e90e961e8c383878f0ef21b7c35282350a8a13bc2c085f30bee124c24a85050f1206242eb857f043e086c34d80450086154a0c4c58103110b0e19d86430fc61c443c782c30c3a255c2fc8a3485872d745828a32845f00dc00c811105861a54aa887d31f2e0d241af8191045e11ac23e82c505ea27a43d989de85eb176c33c87f30f520bd45a78b630b7a2b4217ac8bd0bdd0b165a98b7713da2dc45b38ad50ace09a2161c1110d2a006401b9551067e3e5c0c8822f08fa0cec27b901e845f148c7cb833f28f614d441581db26750816013935c8223044401b820505fa1a541178a2f0c460cdc15283531fba3f9c18c835f1d9e273433c8dbd0fe205cc957422f85fa402427d8b63146e1734117844c840b04440dbc4df1669044634a81110676006401b820513ee187416181b714590b0e17e803700320814314924f210a1f742ba92b52296272c117c35306be3f9a102c33b040a39ec51a420586761bb4161865d1b2506de1a994be82231a5417a86450d3a1f8c0888b510922292c17e8ca70e85044601b80190d2a1a743f486a506760bf48048111045e1f644c3411184520cec7ee878d0ca20d7c87384b10bc60a3c39082050386090469a81e103de1fb47b183fb036e056c0198110845f0bf4653822f0c520b143f142f596ca28e499687e305fa329c8048b3f0c520b16322878f054a1f04256907e85870cec25892a503c2190c3f1871127510b069758c8c82234a9422081110a9a1f943f187dd0fd21e8c38387790d4a160427884ef14622d342f9850525fa172c20a85510aa634fc3c5838103fe04e403f411196c222fc51c86430b9618a43f187e9054a43dc69f87070d4a0b04161838101a204448b0422f94622c144e7422b811e270a00cc03704560d8caa88019045600dc1b182c525c2178411791230bfe0bd41ad8aeb16962d3c51785cf0c46543c0f08285051e543446b8b4486b7192411785e109220d6c5838a4916e6100427c85d50c4614a415284ff0d650d6e2488649224e056c17e822f0bc211bc29485cb0aba12fc20084f906b512fe3a48a1688df12443248b031a92291427c8623054a13cc65187ae86b713fc3bf84f2858b0064162844f06b60bf42378b07149227a475d8b7288df402427c846e889f2d7c4eb8a372aa62d8a162c019045600dc17a82c506b727345a58b4f2aa628ba162c363092212fc5838a4913d22dcc20084f906b60ed42ee84f908021dfc3c187510f461a9422782c521c6098c31a44bf89220d8c33a8a1d011e11bc20084f9097e2cb2237ca171366554c581435b89e6056cabd82a30e250bd65af8af5167a28dc5b1855d10ae47d4a734019845600dc1b19551003100ee2e7835a803300dc1158019224e056c891832b268a4b842ff803b05ea11bc5168b491f5e493c5a187e3095f170442e446f8b6615343f287e30fba1f9c3f487a30f521c1c3c787790dbe1a9430e86e90802173ca9784ef03120d6e2ae89ba831328ac0c488a70d1d0bd6893815b22460cac44a85e10ca2124417a8ec10bf50bd624885b30a9a1d1c3f187dd0c3a1e3c3bc883d12ae160448b8aaa807700ec59c8a29167618742ae9211265900ee19586750a0613b43228a1115e218a499685cb0aba0a942574019845600dc1b19551006e08ac01d836305ea22146a7832b02b60bf423780190ac6272a00cc5b30c3a57941ad87e50fc610043d4878f00321892237c2fd08de3b044d8856386a23f9a237c5b30c3a57943a387e30f1e4a4423742f5806e08ac01d83630cea176433e89cb15d228b445588ad1692100419e8629249e023c3f187dd0fce1fa438387110f1e1de436f86a50c7e1a3c83f856302b602f4abd82a305e919f630e95e50fca1f8c3d4878f011e1896588855d1f4a539c4be435b86760d6a2ecc4910bb218742fd8b270e3517ee3228b01142a14a475245d98b66187432a915d0fc61e3c4ab89af160a) (ReplayFast.packedGroup 6 0xd6c20a44e39d5236b479283d11e4d113e05884b0882b33f4226435b86b605dc0c08dfe86b73aac0bd8e14841305fc6ba408d866e105201ec693003208241ad80190c7208249da85df293600f43278535064a113c21f84f10cc21994058808c889f18e42ef864f0cc6197c27186670c720c942274535803218e410493b5007a0d1c19b83252ac6177ca4d86390c9e142428684f71b6e541c0ce819f015e117c4388bd1044e4d82281c9c101e62662279cc0d166113b64cb80f3137d12062ae856713b5082634982090032559c33a84810cea023c5128a2314421874aa242098d260822271c0b11f9d135e33980e70c0a046e042811a889f0bf4276443f85fa279a1d1c33709ad0c1606f80b12271082601e8305214e113c0cd84e304120bf407e824f848a351a104c4e3068e13dc2868509089e059c18d80190c720c140cd86910b3e0664853812d00920bf401e95670cea12ac04785030ae6155c10484f30a76346443683a3186e133c21f853d10b6091429c81f517e2093a281d5670956140c86985348a070cac31c86910b4a559c25584cf10da15442a981c704822fc428188990f2e14ec4454553840642bc29c8bf10a051546022803f1b8d14d644d84f30a6a09141258bf125ca140a29ac89b09e6301465f8503265e09041e383830aa22dec29a8f171ff2307c5bc45519e3238e40bf8d6c8a6b32fc1ef86af187a309477c93d302fe072c6ab4503996a093e127863716f613fe1ef86ae89e7010c01f8db489c7138c278c2fd09df0cdc7eb44e3866e0064182844f0336066485382fd007a19d425585090a1a33340478e1116f60f7c2718fd91b861dbc2238784889f0c1485382fd007a113c1b1834709db0cdc16344d79c2e3c4a227c03d003218e434881a50b4a2f3c22f828d068e142428683292196434c21f84f6860b00f400c8639060a0d8c3428347066e0c9422784d7010a13b41dd956289db18e465584d289af18e41928337068e12fe17e8dc4889f06845e7845e864b049409192bf1e290c1617e803d0032559c31c81a3060a069cac88bcf00e6125c28480fc807b1a4c01e8019064a0d6e31c93b5089d00f600c83250c724ed401e43258d260c941b1835b0032113eab38675097e1202192c693003218e434885a505fa0d6cab38675281a144428b8481089e06340c984bf06520c948748237048a0baa25fc415011e28944f885851445113e00c86390d221694ab3849709a2134c227932f1136185c194818f046d1206047897a889f0d1c20a8fd686b70d6c1b1803d8d260bf41a3833700790d6e1ad82fd003218e434885a30b4a559c33a85110a32145c0d98481031a429c0c98233065207cc86590d32a4e023c2278079078e008c68482ea889f0a8411b844f1fe9120631c85170a32144417e86910b46165cab38675092e1344269932f11363c0c30b957b031e3fd411b808f089f26744df846d13510d6e34982fd0032559c1ad8347007b14447eb40198032120401e844f006d12c611485c5081a33b42d744af84724d82256c1791c8d12562ff957e8927354c01b4481807a1a4c00c446f9c7e3b3c0bc8d70889f0d0c442444d9e86199c794444b85fa3c6a088c6c1292500f601e8110882b0cbc19d89fa807b00f402c440182f2399a1fec2a7069e4e7c99f43bf800a29e21bfd19922924a7a1adc33d247e0ccc6f995530949078601b81e106c61a4ca4142c3800a2a32033c5d11b0900f6033803c82df303c6748d6a81fb38ec78d817f1add00f61a182290b8a359c07e871711764aec978835f0322056c1cb803d03920bf40e1824317e503f61a182291ace03f41ad81d505860d7c8ed8605289e05bc1a9858a85870d6c0ea8165068608a407e8d670b8a02c416184f5289e55c40738605013255bc1a4803d22120a3c69b9299265e43840e384e900c62e0c28e85c9084e43bc3f887f70f1e1a9417e8635097a288c3958a1e85870e5c01e816f129a162c1aa837e807b47dc17e8349033a0b0c1218a1b007a0dfe2c484fb09fa26aa161c2fd04b20a3c1618dc50e4a0cdc2ba8a7521dd0d6e1a1822901fa359c2e280b10ca238d48958983064e0d2427a865f0a220a8c3068e4b1e7e0684695812700de44e42e482f5a2d643ba0eac3430a2206449aa86052add03f617e8343081203f496884010c92023ca4b8a27162e0cdc152849119124822033c1e1006e019c1a08107289e0abc32885c52aa2426c7cb932910b206740b281670a1a07546db846100560efc31d406783c200dc033834311764aec978819107fa112a0e1c2fd01fa371419b8a0b144e1bbc52040fd89be2c8206cc1a3214e392a054c28d063246a2033c34300ce0d7c87384b10386476a033c37f068608a42e280670152522c17a80d901fa08ac1ad834902de38d21adc6e706b616f44d0928113490d6e4e4899f136e350c4e340fd84520d0c6b382fd07020d5433c87f70d4a0d6a06cc5c50c6255c44f5850d08c102a62e2825b04b2082c94c932f0542036486d8481036602a426b80fd0cbe31521c0c583011e289caa98b2e80cf08a41a18d6705fa019c373835321de1fc43fb878f0d4a0d6c1c0437f868613d4417944f225642d4302905b033a55ba1adc34304521714162948b05ea0dfc1ad438193a62754751897e86ff0a3c06f837906fe4c340bb81811bf50d6e1a191092166)) (q (ReplayFast.packedGroup 6 0x9140588343053a0a0c9ef84cb05fa3fd480182f50411000e0e3803d0d2a145c00c818d09a2000c1e08029009a06440d881d51bfa0a74016c2fd1fc5000e0e3818d0032145c26890d3038e00f434a81d503d202c43328661031a0064115851709a201340c78191009e06c428c8029095610dc98b82c5051e090469a854b005a0a742a08273079e0fac61a82fd1866000a016c437005a40ac6eb90310816111c22642c5838e146401482fd031a006428b84d1031e12ac5c581c318920b12001c2fd1ade12f47458ffd1b96030400142c585fa12f4745816f1ffa0104001422b8032071c28b818d007a00a40d58519036606440c7822b048a5714991869505fa55bc14e8fe2845713449869323048a0cac34a956f03d2434c1e3952700f2478414e822b0dce41ec87741c7858a071c01480190a260ba4233849b214e0c949fe81a303421344303948b236a02d4140934085d3071c2898019058a00a401e82e9214e0c949fe81a30342134430380db07ce115c34a8cb1236a02d42428665087a0a045be42e9858a00a421f42c5a8120ba40e385130052006407382c50032071c28982e90052039c6fc847d1eda107401e90f3060a0d7c2f24305838e0ba401480e7045205946fc842d007a135c34a42e9a812071c2898019007a0ba4aac819b06321344182845127210c1600c81c70a260ba418c819b09a20f9c64f42e9838e144c00c802905d20bf407e82c583d237e48a2847d09060b12174c03d063655bc34a42c5825e55b208dc6170932046a0e3c0290a3a071c17e92bf01f908ee26284c0838f0064014851d257e00f411d81c7048a126a0e3c51d09ca139c06f8c2b048a4c3411c824904861a549aa87710bfe180c3028861038e0b1426b8407033619dc9ea8b6a858b1394013812f28520e8a11dc0290a3a4afc21f82fd070206740cd839b06b60064014803d04761dc49aa8b6b07ba006428e93d5257e0d5c5f88bff09560ba43f08bb319ea0b140208c691a3e0f84a20423b870206745f880190052147495f819b17fe02141cd835b09ce139401e84ab0cc2199418c914503d20da400e80eb0496314c12f84c504760c1498683a52a121f5c9728c491fea123c34f91690d9e5004746908b1b350c1604c807b03ea103c5f88539060a09ac80143059fea0c147f8426b85ea09aa1eed10926564c7451e8368874720bc21a840503c50e6e014844a870300a46a3435b807a1a521abd6031d250c161e99504806700c40198e0885eb110c2238ddc8387070c2ab906107ba40fa0bfc17f1a5205d4700417f82fe05cc69c427789460e6a123c47503870f7c2c041c1a63a151a0d3c86d10f2300c01540d9821a29b2014c03d0032154406c86950a12199c331865f005204bc0d3819b010a4c340b8807101be4f24ab7910928ba077a0d3c03d0d2a02c401490a7003204bc093865f0cc6199c326850d0a12154406c851129160d6c0d281a706be096c0e084cb08c20e04112864d0162522c0d2825b04aa0d7c1a482fd048e0e8c17e8e1704ee4bdc0e18a43144628d49238e8484ef006425584e3239a0cbc2aa84a513e218845f7425b81be09dc89c4247844a06941af80190956095470b83a31c16138c1978573038627e20d3c36904520c9c86589eb06d208a419390cb293a0a8c1a482fd0d2a1934a4581a7060a172417a822a834f2fc48848a1b1c2e0b148fb87e11776432479d81c30b06069c27e83a31469070e2cd8c4f02f6091a0d3d17716f63c62014c03d0d2a197c33186670a1a142400c855101b21444a4584ab0342069c268815b28124c34a4e807300e202fc96c80df03860d7c88491f713d615ec0ef8029078e110465a8c3517fe286c63482c506ae096c11543818812160c236840a84b71b9c12d43579a1e3c7a162c031006a347c709425b87c201748bb95050e4650ec28085892a6108ae1c0822a83874c340388369269e08944f581df072d03662a8803d0032144434a85090c9a199c331865f01b2070c02490a71c96066c0b38891096208a4ab794492196082c4f5931884130d4c20441c381b200f434a8667038608a46b341c38aa200f434a850900321344a4e804d01b20bf432f86630cce193428685110956392c3c38209197e2ffc0b3889106ae0d241af819d063e3014258825b265e082c8fb8c3513d615cc0ef843b00520f842c283c70d5a070c22087890a0245dc245943a8387527465f825b0fc210ec1f082fd23ee16143568789039200f434a8e4b02b6193400c84ab03860b1422095050a021b9c2a285898d461fd487642c5a62e16bc2e482c48b0b07ec4608dc4858b0bf498382c4889b2ab49ba8aa886af134402693c91d6621c206cc03d0d2a199c28880d9214e392c0cd858b29f60d4c047429d86a63764047835714f5036601e86950cbe198c33385090a22154400c84d101b20bf401e869500321344725934f13d611342c58369044a49dc14e81df04b511362b9843b089a0cdc6e240d9a812049409180d9034201dc01392f5078d154601e85508b030f641f090428aff15fc022803f1bb515fe35695050eb208f4a3a8563888e376a2abc3db07c641022a9c031006a39622a8c4f50d2914ee31494c08a6b51549ea44f189e2383c0a18f2a89e305140a08e44889b291c51d896e8413082469287c4882b37ec0bb8e0c8413390c104844c86b7) (q (ReplayFast.packedGroup 6 0x134200cc2f5058d000e01c80030032024403e8175015e401c0c78441095613d4ae390091fce37446b88353022102be01c8003012205d403e940d0032401c9e085c50162193425584f50a1e142c05781931b3e11841e0949d062607d471f8dd11fda3fec80080310286031c11940afa78206a405784d082eb01f40ba818f031a006400180390b8a024445d8d8904e619b41048515034d09ce0018039012222ec0ba807d031e00646c4827282eb000c803807d000600e400c80911b1205d40c988bb04e7143c0d3d0091fce37447fd8353088e03620bac003007201f4a06809108de06a4a4584f5200d046e7bf8c6d1d2101f600180911c5601f40e74091800600e408d81912576065c0ca80b10b8a193400c81b1036604940ba917f06d2200c2f191391a46142c28784d1012236dc1e0807a82eb00e42e28003023606c409281b30032065c0c8819502ea18e4ab387eb0b46069c8fd866d16d608241f493d5078e145421a80230136348a0d3c4ab0a1613d428784d10412125ca4e889b17164cbc5d981a7045700c401a8e5c834f367c13941758072000c08d81b1024a00640cb8191032a12ac237900725760da405885c50c9a13d4287825b034d046e01c800302ea4bc41a192bb0236451c5f941758072171400180b10c9a00640ba917f23ae4bd41b482c50bc6089421d807d086e4d3c3bb8bd9227105d601c80030162193400c81750c720c94228843b086e3f748a2839f0cd2401a0bac0390b8a000c058801909560da412f8175045610ec21b8e3f033606747488dd1200e1ef499886d51ff61b04845422ba14e4afc09282c5064a134403b8281063505d6001900882df3f9c1778f7e8237502420440b5816a57cc75a40b582ee060c6a040819e423b3c0ba8d708073000c04090a70072046c0c680b5048a11ba05ac0b50102046c0ca818d257902d6001843e8103000c80380b50072046c0b782450032000c040818f095613dc2078e3f1d2235c435a8dd0816b05bc08d8019089602d4285822908d905bea06811b823600e4001807c823700e40018415003102d6001811b0ff10206001846e80fb114421b82451fb900e601c8003200d00e600c8003016a12ac2878039010206343b0818f1ae205bc71f8e9120123fec6e887bd00fa111cad940818072000c237940d016900e605a850f0a1600640018039036612ac125940d0102063cae38b750a72367c1398f9f03fa3d8a040c0b5281a00e4125850f0a16000c11581931b3e40247678f9f1c7e40047fd8dd11ec600c460e83df1b2202042238b9322f509ce71f90011ff63fb460e84a31b2213fa119c4a309fd08ae05a850b00720d1c00c8003045606a4abd82330106116a115c50f0956065c0d3cffb201236447678e91089a374201cc0b5007206540c692bd089500e605a8003089600e408d81a70ec21fe20d3c003281a0f8208dc01900065034114822b0a2a0f840c8818f02ce0594ae393c90642046c139860d27420e0426c4039889602d400c850b0a1e134411583570322063c0b38165279209cc0d390d30c1a13dc01c832086af006405a844b0a1608a41ab422b84520d5c0c888d90455112e046844a88db0d5c0c8816727920c8422dc60d034d0d5e268804d06ad10de6ac8f20816b10dc05a95590006073a05ac019000610dc1a3843b28120c9430687ed0169114679081811c7d10fe1a3843e889b03c422392e70d7e1b4c03687bd20024afc71f444b80063f7221fc08d1fb910ee8d58f20886f000c5f9442da6621022088c50502221e2a20ad4090829108666a817b1d69105685390970169102620482da816b429c09282c5257e4e5c05a84d0881334c46aa81851c3d0fae0bb8e0687c339b4779817b203d05fe0bf856884cf2f8c6118173188d09861308fb51ee6099c6e043dd9bea05cc7394357a70a0d5a1d1c0df07450f0e1ef83e11ffd0e8e257913887431b4c036438988420e221cdcc971d150e06869802c86b703841d0435789a6082430b887486a33f5c766817d1add0ba66e2933505d10c6e30391b3078e16bc011802704f6227405c430586a60d44086899a85eb10540c08ea685d331dc78942c5a14e50240d041c7847e09442d74003838e5034001429d87be2f92141c499056e0422139cdb71af611820d3c4d1009a21c2057c3c3015e09e411381a684830014538422b8322063408d84d2841317fc30184d283d7031c01ec44725cd00a66bb84ad1da9000e0148003038e00f434a87710032145c17e81eb27aa13440c68fd71c7605ec76641eb8052000c0e3803d0d2a1dc428b857305fa1dc40f58fd7200a50ec94741eb85fa12f20eace69094241ba016c4070ced000e0e38517003200b4268804d03aa0f04189803d0d2a000c0d8802904120d0c048819701660a746bf409189a20f0c1e0804d035202441b481a70bc608942a081ea841300640e381d50a2e00b4268804d0006013c104948b08ba116c66c4209838e00f434a8665009e06cc28c81a917220d0c1b492b71cbd075601481c70a32145c001802d003212ac26882fd1d163fd47668ffd01e20f7c8ba90d3097900b602481c70a32064c016846100320f0418981f508820bf4001851700523fd47668e3b1ffa372c018814307be00fc06393be805b0bf4001802905d600f401481c700321a540ca802d032604bc330804f0a32) (ReplayFast.packedGroup 6 0x1f4c51a438da4c22d6a1c4c5cd0ba62dca1b9c95f12e2246c410837287030b1c49b437792b60b1c4ae437392aa24ec050896c86af043448e433da4d60eaa03bc123024a009c03b4325a2160e9a03bc07707490c361f18c5085cf0bcc05e864085870b0c5b242138b1e084a163c61d2a510afe3fa90f085530cbc31e406b82c201aa13bc34f122509ce34a852284df023c598425b9bbe29da109c5cb2ba107ee0478948838f023c48741339212252c4ba833d022e0a942d98866822b0024124825a82130ceca9c40b1811e252a056c009038d02ae19683fc80d70cc4035404380f2010a009c5130025022e1968db8811302241c4404380c6223a009c3f30425002e1ea83bc801300240098abd0016144c30486130086022a005c0130012002c1c983a90a5618042b985990ce633c46808d03015610445cc948b176a2e4422380ad04965212056c52b15f2157457d40ab8a562b0c56285591595010e02195ed1925010e0048d010a5615cc6818cf90c12184c2678ce709661ada009c013001214ac2b98d030086299c34a408b8a5615cc004800b19f2340c5eb84a30085004e68280098026142c00980090a224554163804d00960124045401380120b1c026804b0092182430993a10026141c286808b85522ec2009c59f0012011c2d3804d08d2184c30493a1058e012429580130a120aa445188a9110615645dc40138012184c30493a100c2019427485228013002404583f50a1a141c009850f01621664300866f001614ac2978c4519fe331468680ad07b6051465480ab0fbe50cc137833908b502c60098009011614342568ca881170024009850d0a1e0ddc287850d0116123c654408b86ee1cc400f94711951004e00485070a1a0422004c00b0a560024284808b178202c408a94db0026343208ac5090a1612641bb401399ee2e8438f8411002502c604580090a12142c435408b801202c408a947b0a12142c045411580121424654800901620454121861505ce344a08ac0b1001214242858376816300242848499048a092c284852b0b3e15cc63d800b072632cc285846d0c120eec3c6852b0ae6002c01a83930c12184c30a8601016231145f08c131a1a53dc62e814103fe010c3ef88c7273a1aaa084c00b07264fcc021922481570dcc66840438a5650ec08440098162002200ac1930b21002625080090b3e14443048689002a13dc0a480dd012e218c0da812f045d0056309860909a603742cf868906ae32a2009cac315890026250800900864f840098015028e429c04180ab285a0c32009c0430012112c00580350c12184c2d486150c1e14ac2cc852f0c02004c1e084d3022a15cc121942f05c231c41c081fb0d3e1b3c092812300ee03ac1c682a9185a50045f641158012010c055c5a90b3210ec12a408b988a33140bb8c208087002402187750649010e21f8009089616a430a852b0b3214bc00980430ae6090c173808b057e31c4228868b04ed022e30a824305ce0bf2021c009286e002402180ab022a10fc042808b0b3e15dc30486950d2213dc2078099026651940ce912302d904ce15d86130c12134c07580130896002c01a852f0a5a2e441e693ff04e64f3409994210d5215fc3638414811716a49f1808a822b4b14a1b40ab815604546544277988606045ef4115842218541218601196d02ae00583930a5615cc63d80ab27e604262958a8a815714ac2b98bc91905022e96c87da80870c94004c4a10a4600249f082452666092ca7e81150c12010c0458bcf0d29022e20786130c12134c1e0844d08da112c00580350b3e185430786010882471c1c6807927f20e0434f950518161b3c61c8bf519de4b746a540438c261824269852d0155002612285230012010c27b840f0c2a1dd46d585a90c2a0ca4236843f0896002c01a86090a5614bc2b9869506c649bc0f992df196a2eac02e875d00160e4c5648401086a111c12340438012148c02186090b3e185466e86910d29010e04585228013148c12580090c2618243ba84d30b3e1a543489231063200da004c4f7081e022ca8f846d087e112c00586090b3e14ac2b9869518b61a44969807905fa0aec0848bcf033e110421084ab095e010c0048c6b04ee2f0a257c00b006a541456441098a5615cca8f846d087e112c005803507261824309852d17222eac1e386a9099e2b5ca1086c72bae05cc0758415182d022e30a86130c1214b408484d3011602ae0d08b91079a0aa449f80ab011d12b610892e8891f0b4c24744a1978213da24cd4fd195107ee65281fb18c10dde6428c4506ee3312247c5a90b324f8c12b446d815a30e40698c2888b7317441b8c7288a3313441b8c62889b31d40fe8c4a87832fdc1e0444b80160f641ed8cee887f4feca1f443ba86650da21acc41283a2f72210c60f276232ea20ac4a3023110065d38ba902e62e8a055c52d17220f34055893087d71b94399812a815702ac24e8bb6878330ec09f8be68703010c0208bea86af08bc860427380162fd46718cef04e62f4a192cc31179a30040bd8bbe8643000c0da431b803a018408f41c5838a30fa17ad2c910550b1e0328c66858b1b3c0364273a6c61b3438042339b0e100477641a785a6351a0bace5508420fac70f41119e7239440b98eda816b02d44e840afa72a1902048d48b1b0501f638b806880070bf4001403989ca))))) (q (q (q (ReplayFast.packedGroup 6 0xffc291846b19161734ad690f1170e2452184c947121e17340b086fb24f623ea15fc34f02c20d6a058c4f501620afa174c4d108c216442258e4a857f24b44b0894b123a44142c9927b12110a8e3c090f083b3020427a81d905d2198c333840b0452247c49482a31ace51b447b42a3845255443e98349250224920ecc08109ea076418486630a1a199c1518229057e359c4a0946d11fd0afe11495510fa60d244ae928112b10a8e33394e10cc6197c11482bf1032251c40e905512720ddc4828d67022e0cdc7248e0f1796390c72292a909f64be4151895303ea21641dd81de86ef251c7cb87d30f92056c4b281c90ddd0afe1ff82290b9a481415f83810c4241541c68377237a54841de876502f220ea1bbc94f126a0ddc1d7821312c50ef62b38838871b0afc1c6833711fa0eec47c438d84520afc6b384bf01260e341dd88f9022e2f2c65792a902b64a2a1ddc9eb06ed0e36a45893113d611821c0c2291ace23ec4068809127e188c19b84f1070213f44978377075e084c4a24381a026405c54e84730ade13fa15fc2292aa23e5c3e9834902b60e04a9886a3057d0e06940894286ef08a432684612196112cab78327161e113a1b9d30f10550c7e1a1826886130204174c34309ea09a6a7085c504524aec1cb884d041701c410591b083b3020405889610a46252c4b981d90682137a0ecc71703b222844b441d9816a05d4398927b003e048a0a5c42d02e903660b0890e810307ec28680d90102052c0b380370c72362427b84830856125c0cd881482cf45fc0f0414b8a1a4d141b18da91aa6520c0b3931b19d6335c0a59299039d05fe0bf82691a79059648d80f3129102060ec80d903f60594286830901021434174831f238a0dca18fc95f12e224ac478891b12da349c50e85b50a9d0c26286816d05d344c44b888f1058f06244b641bb960e0a544d9416583f6143406c816502da06ec040c42b071a02020ddc50d037617f20b2c1d903f6143406c846b09ee106c2418429085605946a7864f058e31fc2348080858f1a1c1dd4165a2620b1c6c4868d0bfe0ddc1c0830909f20592163d10b078e44c43279231063e0c3c34382c7251a116c17e940905d10b1e24b915123da4a645f941bb8bfe18e40dd4269896a12cc1ee8e2083b303640fd850d217617fc8bf847d0376257ca41917f03b20d8449589550f4a246a0ecc97112562554478815f04d106ee1bb846b037607644a9895110ca24820ecc49103b20b1c494847f12310766252847f124d06ee2359131037605960b2895283771874322846b0922059449488ef12d620f472d815b1f2e24120b2c61d0b663324af287e50fc61ea42f58c9b0aba17043e989030212217206cc3bd0376036427b8b1f0c422d9c5b18003050e0d4c271873b298e05940b381d916b10ef606c81bb12bd0ea60868a98871b31fca7e80b4856b127449941bb83f6143406c84f7085610940dd82fd086e502404041bb88fa11ac30e81bb056a1f742ba914b14ae2bca15ad5e507520b0a0ddcb6515ee16cc2e795e50fca1ea42f585550ace0e3206cc1fb01b213dc23e81bb211e48f415a905514f106ee0fd84f7085611f421280d90a1a11ac1de800309c6056c26b850109fa2b8458383530c421ecca6381bb15f914067a78d8f03060cfc81144d7966a2c2c5bb952f0c421df43c784d689c73e5c00144d78e5618fc0dd8b70877b0ef44ba435b86d63b6a004c00906b508ee004823a874700241d140878012021a267c0092271132e0048b7c83af00240eb40578012015a260c009170512c600488508863002421844af8012530a256c0090e511286004885280a30024028449980124332116c0090459123e004958888db00249b34469801251ba22dc0091045114e004845284db00241364451801251a21cfc009073d0b6600482d884f3002413c444d80124daa225c00926d110fe004936e887700249a0443580124d82210c009264d0e3e004838e88030024868411d801204721ddc00921e50c3e00485ae8267002430c40d983f611ac27b842508fa036409983bb0006041c18784fd00d629a42d9954f22261f943d496050aaa159c569917915b504ce06c81fb09ee10a420d847d0676002432887cf253e1f742ba914b21da19e42e49129136103660fd84f7085611f428681330c66108430e86590fba1de4a81952f01b104ce215842502660cec1e687e30fba1e3c3bc840116662c24a97842182b62e7404094fd13a1100630e8003020e10044f0863f0e5615545698afe8803255c5974133867604cc94f87dd0ef2252c4f0893c826704cc4b943f58f461ea401d42738012177c88d41fb84e619d40fd83f50a46100433a808f128229c458e80370ff6559c4dc43f584e60ff41fa4401811e2c7a1fac1fb04e619d4291808f128107ee139867507ea10040fd80370a46559c1378503011e2db453c440187fa07ee33a81fb0a450fd6139867508020fd401b85232ace023c210954f0fba1fa485186a5067608c43b5442194ee53743a689be880309cc1fa83fda382000a1fac2730a4619d404783f486130fd43138381233a1dfc35187a30fce5794477896b0612254a1c0c38112710fd64a382c712890f3619d929e8783262c07989a8877b0ef42ca893a877b2524acd893a8777349c3e7806b12190eae88f89408753579490e924f16ae) (ReplayFast.packedGroup 6 0x4ccc7888fcb1f7e38bc06880310282056443e8ce10302066407f80851f62367c6e08169088e04ac7da84c90986131c7dd83d3001e1e2c28281cf05161ab4991816b03ea418c0994199833210a20acc4ab00fe3f0c285803d1d124ccc717812b9e2200f4744814d02e65244763407f807a3a2402484db00ce143c7df83df1f96321c03f84511b82111c0958ec70146103ca53801f26ba0cf47cf412b81fe02140c6816a80ff00f4744804909b6019c03f8647024f03fc0c6922e80ff00f49998e88807b049c01e8f111f9201fc7df85071f963f0c25a8067008e006c1b987311022358c01b81831b423ec203fc07f025600f47e4831b00cd01fe03f8dc1025600f4788947b02a63f2c763844725f612ac25c84cd1f7501fe095803d1f92321c02381590896019c95f947b1f2e00dc01e8fc902b204aca45842f1f7200d40238067257e041c6439457080203ac0a980d51e2204f425584e5098a04a4a3c8fbb0daa07d403f4159808e04ac01e8fc91c8251ec033412b807a3c446708e2f007a3c440958fc302e63f2c763823b095612e47dd8f9f02b2133211dc03d1f963c440688c870f7a1b5436c87410d821c8c0c08fb108363eec1f484251b82111c845850506aa3ed499192310632000c01b810704751096225948b0496171c11f8003216e09e464f441b972e116ca3a412b807a11ac26d8522807b10947df841b1d8e03c47e4850b1f963f0c25a83df22ea01b436a86c1007a38bc5e381791ac652bc2178083293a1b2a01ecfc90a163f0c7e584b508363b1c078806d0daa1b042128fbf029e0c6c0958d631b1611a406b803d1b8111a61ef813f008212d403686cf26ae07d436a874108d210447dc8be9226a3eec7e684430aca002a234c1f528ea11ec7dd856f10b63f32095cfc90a163f0c20d8ec701e23f2c25a814f024a4d7400f806d0da21ccc36b86eb294e52bc2078fb9245a15cc7e68f9f02560b5c7ad438b80460e2c684445b9b82103ca45441b9f9252c4717841b1f7210947df850b1f963f0c25a83df08b637046c883b70f7a3eec36a949d0e82103c89f445b81ae063c8608f9e88370e4ca58841b178e142c7e4441ba96238bc09d84251f7e116c643846908e612bc6b18d8b1f92142c7e5841b1f8511ce2128fbf08d2116c1ec8dc11b221cd2234c44104ba37042238fca88b7103c20895c71ac5116621d948a886f068c0d08f3f04f60a04210442d820e0b62214cc870b22112c67044258a1e3f2219ec15501ba38bc2128ec701de3f247e5850f0a1606d47df8fc30006050c1ef82bb067a04645f286c51d1245a40c98dc11b2200f219ecbc7295a10bc011833c884b3f2464384af1b8203747e593311f7e111c6c88085295e571c2078e2f2182142c0c68fc3178e3a240a1841b896a1dca205c21510b50f767fd8d711fda11646e843bd877a371c2218dc8877b111c62f43bb89be289a1d7c16109490e8e407884110250e3600185110a16134401b8493255a08ba1c0c49300b10dfe8bf801106ef019c28f424984920e8a18fd2f1063d0dce02491ae86bb48043dd435b869a346c0ae43458682000a19ac6932689016602c822e8623019c28e42f583223e5a174c33106fd02be1a980ae80b3000c37a8058857f0afc2ac856713c50afe24089dc801f031c222800e817306840d1836501710ad630e93b2855307fc7b242359d7a0ad475e849d09f624c20eec0f3151d069608394e8812324bc27c893e805721a490b802a8103096c4cc40678102019c00c86930611006600c8067010213d4001809105860cd43338235034a090411281dd000a294c54483532b590696161800306d20d4c0d2815b03d249ac17482a9057d0ba6538831113710afe5298a8913220d74ad6425b8312129200cc0670102000c5c78018822b0d04442401980ce000c04084f5003249ec205825b022a18840868a5906a61cec35e94c684b70d143268f972a2a02c422782bf261904560868a4e8033096c03380910102000c93d83450b8a016427a864d011e0ba40d28369044a0bd4a45811503420954096933303b60c0c00c42f580060d1493d85c51c96354493b42e987fe056c0f4953124d61dfc35187f505ea19e42768225237a001454a425b80ce0244001808109ea0cd4331866706b608940ee950329f6096ca6e8161250229ca12dc2e92a06096c2e6837286b70d6c1b481a583460694999948b1c950d6e001815b03d249ac174835b2416096c1b9c3ff0c9253ec87787f30fde443c2a285f70f5a0864940810d14e50d6e1ff89c314f6533410e832f09510cd60408067061349ec00142f5aa621a8c3fa914a8123019c001808109ea3e5c00183412a2a1934aa8819b0162113c04882bfa8d60bd2058d29927ae0dca033c08101620afc1d584f500ce242c079891e80cf1a4c033848b08fe1a4c03384f524f623d431788b5054a1382033c3ff128e243c2da8161065e0cd4184806711c90c268e287a5127d0ba62da85b916490afe04080b109ea0766349831e816302040ec80b102da13d415f850d0cce0eac174892912320d6c4a342e985d20d3c197816106d63b42174c90b121e157c82a86211222243417483af04261292174c64d05d10afe05882bf1226250493d959511fd0afe27a80b106120afc494891906b744141a7832f0d4650943fa94f0857f05b415f84f51216)) (q (ReplayFast.packedGroup 6 0xcb415380ab0116127c9cf82cd028a1c943e581cb06f2539c067856b0d55090615c89b904822c844a09567066a0bdc58f42418542090215cc25f05cd0a8615c8b21062226e415087d31632453c58e42b985720a82188c94120fa000a17bcb0d163a078456c8b1b042718741da821285cf2c744dc818916350b36153834f065a4a143e8412b820e554493d836302550ae6aa8836312810a860018940851749ec99482278a1a1444284826a803b007421d40138026089a144c01306fd09ae0098310847b004c1bb402b802600aa00cc0130031019e00980668477004c166402d802600b2111c013062508860098dfc843b004c2a040e9802603a20dcc0130df905fe00985ac82e3004c68841698026301a0b1c013098104c600989a6822b004c2ad407b80261c2a032c0130261018e009888c80c3004c43f405f802619fa026c01308ed012e00991348093004c436404780261ee200ec013080d006e03d8013803a006c349801b022a004c030805f02c6207c00892028037006c08a88110006041c023804d0026118400e864d00c9006e00e864d008e01340098461022a017c00d80630092201c00181070095058e001927b003901260248047009a004c0018107003a1934230811500cb017c00d8063009708841a0944f2a2a026c150844e8093011c026801308c20454030805f00c601944138163002601340238049047a13744074049822a358200ec047009a004c230811500c2017c0318065009200741178807104a209c43b8812803b0454023804d002611840b4801d009620420b4c1150092011c026801308c2201c443822103720624418401d809204540088013009a007400d804702d2209440b85b3076a05c418d83a302d6365c0bd8ee082e3004c026804704d612d41454169822a011c026801308c2012e001822105fe5542024c047009a004c2308889172a207c08a806100be012c0248063044208bc67582ff03720c0c28893c1054205a44214115822a207c009804d003a006c023806300ca15ec6db881706e605ac403855d0636336c11d821d02ce1d3c22384430a1605cc6d74115808e01241b9811502e2145c17b81a082e3017c1b981150c724e8430b864f0006018c0308303061e006c18d82e50496559c15080650af6004c00e8da910be05c46a680f3112d04561b98115021a217a08ac373022a145c285831b009201340098047000612ac03182af246e0b8c172824b0db90456023804903420c6c030805f00c6019418188d10006011c0248da11055004e08a82e7051205fc009850706e505fe08a851506e50456030805f044606d40bf82e700c2007408a932902410456030806300be019408a8223104e204440984fb003600740b582b902ff088c408804d003a006c024850f0e62141c0b5831b02fd088e1738223000600dc9de850d0e710456173833d00061a4c08a8036867b0b9c111801d003605ac3498d4f101e03cc40242e7867a2094173846b102e172c2d9833b0aba4eb432d433d8446018402f806300ca000c9e0955111a10b9e40f8223009a012456785150a1e146426882e7115d052e0a58d2c8447088c8d2834d0446018402f806300ca000c08388d105ee0c6419e8485289e08bc1b982890a0e0c6c696433d8006041c026804913020d5428685070cde0cf21aac01b00be0134023905b0136018400e811f01cd0d36111806100be417a111c06100be013402482230a2a143c28c84d1070206d2111c34d06aa0d6c40f8d27104a088c40b435b808e01240d0435586aa018400e9329023e0d6a1aac64d069a018400e812100060d542e2835b051a08fc1b3800886b70d5400d87310cce31fa1a6c34906990d5622f849b085650c21a6c047009206842358f9710020d3495d850d22550d3619b881f00c2017c0318065104a4cb42d986290fca1ea42f787ff037252fc413433d89a208ba187c05105c50bfe1b1822085ef018402f801d0036011c024806300ca05ac67588d08513144c1b940138a3e017c144866d1302004a0dcc36103710a26030806505110b9e0268049096d06e60dc88d3091d0a2e2b1904a85132184274426b809a011c0248e9b088e367211dc04d008e41646f6844520d108760268047209e11246f141bd86a63f8a0b3c26b1bd1005e0b381e10bbe1facab3801707fa19d4047809d14ed059e1fe801709e502761988b2b09aa26fa00bc017037a19d404e9345011e0d2c0ae409d8bbe005c0de8167052a02720b3c21d069219d40b3808f02b9087633a949b2906023c23889b682bb0aac19885b30c3a11c48a0920d0e1e1f3431f856d05cd027619885b30c96174410e834d0476195c2f885f506b6057404e871d0f521eb42f783fb21f108ee10e85d10c961f943ee86f90f52428c6dd85ef2a560274235954a837b06f40f04237938206245964227820e21fc09942198b8e089c18741bdaace177c00b8849065e066624389c0802f0ff40cc85b30c8a177c25281bd06ca005a0dec3fd094a19d40de808f02cd06f60c4898c83330ff4040956703c1005e00b87a10f6e02cc0cc82f704320a220ccc5290b96157400b879f0f420bfc3db83fb0ed105a612f82371036351a0acc42f07ad04ae1a094e10b8a55447cb91a5071d03de91792b30c72113203fc1bd297100f607b935c801f3f2401e8e89190e01fc7e1850b0a0e) (ReplayFast.packedGroup 6 0x11c808407787ae0112025c1f5008a053c068840f0822403c03b8fdd00960b5c154902481a3014c80c83df007a3a540618ed701e2034423d8e7907421d62068c053203200f474a80c31dae03c4022814f204639e4036856f0daa40943a08fdd081651d480840c3a9620112051c045296202d480c803d1d2a12ac022814f198e3b5c078902300da1b543a080c3203e18e4287940d202a028c1eb840f1f2e44fc6ea844b032e4034182833d25b63f72051c045016a4064255803d1d2a3b5c078806d027e028c80783db203e143c80a86cf029e01046be935703ea5232061c045029e331c2168124816b0d9c02240a3808a0d9c01e84d107ca0e1c0228cc7014635f406e81590a36109c98083a70b821262051c03d09a2406425580451d2a52c4a4e8ed7081e03c403686d50e82407c287901507be03344798474812b0b1434f407b840207fc7d882431ec9011611e8153007a3a547999023198e0114255811f28f6014401380eb098a500480886d5203e02d439f850728e64054807844307f10116811823d02a600f474a8f33023e51ec013801f01d6265480884b9016a500480f87310daa51cc80a873f0206403a01ec07b2032011401e8ccb018501ee01e84db04790176064807b1af9011625580a3007a3ccc04a90150a4603442639011008a0f4c1368e4d006205040a6950500ba103c3a28370829b00f404a852309ca05340fa801b033600f404a852322de030a0cdc03d1e6609b406184090336037c70d437187f25264807838326ed09b604a803d0a4613246638050812b00f404a42398a0e407a051c03d0146025604a901e814700f42209023202a148c221826c807b00f41b3901906ca40541ef9023047237542238371031a000c76b901f0146103c93d84f684733934663845104710dc67268149036a037411ccc9d04710d9e285901e847708ec7ee426da75e404211cc1271dad045696980712181030e9998174812b141c033407b998e034406780c3202a3ec46ea948b0b8e107411c845304da3cfa000d0151afa03340aa80e300024094205811500f6404480790190822011e8af902280031cdc80a8d7d019a011c10880011eca0d9c80c92a325a63a52000cd7d202a011c108809506e2000204ad01104220254726837185ae481a04ac6c1202a35f40aa8c9d1dae025464c818f2926375204ac441088a09746ea40018e6e1ae40668e4d07d20f9480c900f0822000404a4367879e0fa41f79011201e0e14208839c85c30acc17043658a1e407a1add325113d0d562878066868314dcac6433d843a08942e38c9504aa02640ed801a86731e3c5c643338a36147c24687548033141c00c42a7844e38c2152d09b092a0c7a00cc50f00310a86a7081de83f7006428e41b7a57e50340fd412b825606dc17b93a4836f0eec19e81b70a621e742db83390cae1f8c24585270c921d0a095c4df01560a9c53d82a107760a940958b350b720ffc19c88670cf61f943f187e90e961c1c3528cfb082e104c59985e90d310a9e153875f05420ccc29983bb04260cf2199c333054f0eec153862d067a149c324911686670eec3c983331d7e0cf2199c703054e2aec199911885430cf4150800312590a861dd88c90f361d9c1cc821389162e12105c28b039504ae0e5814502562cca0ecc145128d072e19681458516051433a8003054207620a2c28b028a089c1a04145839614c40a2828b0b8a0d0c895800304520e5ca70820b03bd072e1458343069a089c3b89355143e2ca430283370426072c151434d85160d06001831e828b103c0a2433d8006252a19ac40309590cb6001894686374afca06806685db0bb43498675011e29e42f38a768627037486042eda68a0c4c196831b0956129429483352566142c48c8913121e192431084dd2a1e3a7c17691a0866b019c0088918865b49ecabe431386264d144894313a68a246c18d8313268a46dc27c890c8627005c48d801706250c6e8e2934512210c4e2f38918807700ec01b88de82a326344bb803b094e263a01dc03b133205444cd898d132e12942ae85291322122c32486930e9249ec4bb4151894a265c4c686210aba0c4ca63403b807619d44cb83710aaa159c4c9831b060a388a01dc98d133618e40a8898b132e187425295e5132e16cc3f287a30f5200ec42289908637194c92a808c86270c144c683490cea023c6c49483131e1294a7f898a8623000c19b832f11e90bde20782b905160bdc978808f02890bde15c82fd00060dac549816d19163b2a15cc2b90516103c0a282bd000b000c00288f485730ae4302956f020e0d2431883430452103c2e29281028a43c43f88707000622d448042e7822e381a166c295057d08c6aca8a8c828b0514055823105410ae61a1944e8543000c4a582fd00061a4c978824102da03647674231aa4602aa0a2c0ab09ea05141189329000623ea118c2bb00060014487414589ea17342e18b41028a000c46688fa84270d243d54145828a13d42e18b4103970a3c00189430e7a44220a2c4f52ae102ae05587f10f1e072c0a28ab9156e0d0c3958ab30e2e089cab841cb81561fbc38c8a4f04620902055cab70156452c55d4145956e02ac3a98aba8157247c0558693157205145588ab703c22a9c1098ab48157247c55b9345015626720a2c91f2ace267455b80ab83122ad2045c61f069e))) (q (q (ReplayFast.packedGroup 6 0x177c182802b8052134428b9034803f522c79f84030006041c2e3808301aa086402b847d036244dc8e3802917d200ac29a82e0803b0104005948b001a011c00e85ab00710076a4585c70006007c112808308b2007420282b3008a053c19e807903de06941218284808b000c159817105c6076c91b40418016522c2d085a3005a114401cc1b10006171c19e8f03007200a2016c00d11b6126a00fd21904e20ac200ad49b06090036005808301aa007c0018197033e4ca47cb801506d2002ca45800d003e065c00185c704ea09ec016825509360b5c78d81771fad00b6005800d003e065ca45819f005a02cc21b859d04ea09f4001824b0082011473e81731bee0b4c745404580060aec0228f0d1e7a3d0c77d83d901a620dc09d8f1b05a63862022c17300060aec02292c11c4a0b4c7af40458dc61b3c02240419eaa3dbc7418f011f123e340fe80cf008204f416586d5008b01542558d4a805b002c00f8197000607142a182d31941007e85e844a801b002c04180d51836112c0018197033e4ca40068015802e02e2006c00b1836112c0cb8eaf033e39d409e804100063e5ca45836910f6425c13e859d086e3b0c6858eb905623b740168ee703f203ac16580550daa523a005c00d008a002c0018015003e119a02ac05900b50056005800d008a035c00a81971db239d40a782ef1d9a015475c400b801a379c022800d08ce002c00fc2d31d99002e022800d0016007c8ee8ecc80170034091800d01d6011469d8eaf01921644017800b257e0032005ceef1cea3abc09e80411dda12d403686d50db2147439180db0af202dc76f84d1088211f41ea88fd1242002c28289532266157431185d30b6a0a5ca654045801a011423394fd008a54b202cc1e100b1016e17f805880a71474290868300a10116022800d01ae053caad404b95362572022c053008e003402e8053008a2e6c2c8804b214d014e02e805b001a014c10392e880a7016c022952d001a035c0a781b500a600a203dc6070c22134a029c14f01ae06d428b807b0166014c0f9407b89a24d7401380250a7e0f1a02ec351001a119c06b805b040e03ec860945100060b5c65b405b801a016c02e814f00f601fc16b942d04a501fe1a8807b801a017402d82d3008e01de1cd8fe280970b3c0839329028e1a54014804b09410176006805b08ce0b4ca96405b80b60bf4a96405b80b60032022c00d083e36340be804500b60b4c803405b829e035c1904053804a4d72025c60b05b10036006828d01ae011c029804b032e35fc17782eb02aa01546ad81791c4d014e6fb81791a6500a60018f97006d00367018d3b0216024c1468179001a035c0148d7f00a639d417782eb1d72055402ad2db2161014e0858093001a0a34023c0d703265352014c28d032e012a006c10b01260a340bc8135001a015402e8e7500b6524c01482330a2a014a014c1790216024c1468055001a017473a804702f2042c049828d00aa003402e8e7502aa061401487951d6e04d406087bd0daa4a8c9c48ef080bb065408a404782f2011a02dc1790216024c02a86bf0da61ef4255805b008e08ca02dc10b01260a3496490c10a2e0e0202ac10b01260baa029c7571ddd00360858093026a0bac049810b1afe0614014828d02f2055402a81b500060aec1688eb7001a50b4761400d82aa0304147826503fa003414d8ef30a32014a02ac093051a055406080e301ca4b64a9a82bb05a2099475b81fd001a0a6c029d3890499012e14680d721820baa023c4b51ddd00f696c81b48003000401e805d1e6500f6000803d1baa031c025403d8002015405f8047203200f474a8045198e014c25780831dae39e480f94ad2b1e02f2029c0011afa03340254001808e00f473c8047203200f474a80451c9a03b402d917500ee07d47ee805b00a61d640239019007a3a540228e4d01da563c80f806d0daa019c0aa850f2046405403d8dd501ae00045f4818f071901ee0239019008a393401e8e95076e44fc60490108003331c45c844b204a0004100800e80ef016c0239019007a3a540228e4d01da04ec01880410129016e0239019008a016a029c04720320114029805b87be0f8c80a90250476052a029c03d1d2a01147268047203200c4a2681f5203e3f7491b8066808f011c0299010808f0d9c02290230296405416d804700b63ccc02e803d1d2a3934076813b088612e45cb81291baa1b54a4587411981014e022836705b60fa402980df00be3f72029c047001e07e410081fd1f06409403f8f64808f0d9c799805d007a3a540228e4d027600c402080471baa052c16d8175202a014c81186ad088e1afca829177014e103c14a91471f61011e023805304724052029c3d307b24044807838706ce011416d94731a59011e1b38f3300ba00f474a80451c9a04ec01880410d3e05d402386cf000606743de9551095600da023c045198e112c16d4045808a011c025c3652029011e022804701863b5c05f80d71baa02d480c803d1d2a03c48118e79088e20a40364047816a40641ef803d1d2a0104023813f009635f49ab86cf01863b5c07880528097011c022901f203200f474a813f01863b5c0788159201e012c6ea809f0daa014e73c806c8097030c0518045198e112c0cb92bd006d011e80f9019008a053c0fa8053009635f40ac900f00ee103c03d902510b6) (ReplayFast.packedGroup 6 0x47f434987610006400c71d8ff51b9635bc7fe8f99011a111c0a183df2ab231647f1857b04ca4014477856f0de502360468fd68153000c031851125ae47f4026803d014f049417540638152000c8fe92d7036a039464c857b01ae013401e80a7024a018a053c003193206d407292d723fa00f402680b5024a029a05ac03d024a02d2053c57b0006353405383472ab244c46c4813703e205bc6374063a012146c00184f5016a35340538bd5221648c40b686690cd654246c4948303b204dc1e281171476018a05ac003120a251c08b8e3e8153142c01e9006811b0104046403d800600f2053cbd5182a0614000409b80e24c3424d40759ace13dc24d815b00ea239446e88e911e2238424582c080eb374c03a81811b663c041318f0c80eb38b471382631b29001e01a800709c500d61148007064e18147cb804125ae00d403a85c7085e095469080a680eb001c01a8511257613da031cff91b9e3a3c6d38ff2806b08a400383270c2e183415b922f008203740da815709a64b5c8fe8651089643043028f97023a4d7c895806303be538c2e383ad012a14640e080352005018e1148007064e181402086511f2e183408e80dd036a055c8958617056e48bc26992d7016a43049af85c100c614640548427278d018e2e0844b0692146c031809b099e008c34283a507920dbc0b48167046a075403a4063812e018a003c0b5008203740c88007045251f483c80f9105602dc28880a70ee21a52003c0b50322010405b85112216146406e81b502ae04e483c80f910564b5cae385c7081e5044114947d0ca212bc0428675224609cc34286830d2647dc21881d7186a029c29e8209079200d46e680071f8900d625e8090800f031405c8031006a001c2a98c911cae485472940b9818a070c5d98d5d0eb202e413180bf0d56023c048843281733de41238445088e3e2a05bc04101ba02d40c881b502ae41e407c882b045251f432884af2b8e4bc405c80b70406448c000800f1ba23dfc05fc263066e0cec4c240918122090205cc421086a146a05bc04101ba571c05a9079032250442e3836f066a06d40ab92d722160f1c2688235201102d602092bd2aa21eac04282b7000605aa054c4f7200d029e8fe82a0812b01140004075941a2b7c570853b15c5010603a8095008241cc05385730d2a402a053d073012a01043ef869501470cec000409f800235c40c28e3e80eb22dc91b8095116e010434a8074812b08a464a8ced081a41cc04a836300b2183431c8683064e027c05188b7246d028e891881b25ae028c053802d08ca0f2c05a8325015102d62b9800f059a402a054d009077a0f72053d10b13fe0cca051d2d702ae13a204fc059081a02543418bf3116e01d699d823c80b310343448041012a08a4113836304a641cc6768c9500ea0c9c885912300b2146440d92d723fa11941d39237078e059c7eb833b155e06ec42a4059881a1a2402080950452089c129907300ea0c9c1b18349224647dc12c865100b201441358455013e028c672820f03a1028e6e982be813f01140ed81d119ca0cec0af40598d12089c02c407586c60c7415b82af263201d48fe812108bd0256a9d87aa81270efc8474083a19e337c193407fa6ee0e941f6851a80fb08d41a2803680c3019c292405da652000c0e5824101b21f52019d3290006103c2e28671068601f4019805d2b8e1c2412080d91d99017602e8f4c80671714338807d0496091432693290006112c030805d081e47ec03f8e191b663c340198efb0226045c01f80c503fa020c79e95772ad21492041c399072a074a03fc07d00c2103c994800323f64b5c23195a680fb171433883432652000c0b68d2300c3103c994940d00c10176207932903560174030d409024a048c0378e3c80bb171433883432652000c0b6958680b749ec03e40598152039a02bc61f215901560f082fe808f193c07b404580060422021c14308290106328844e807301c4021402d8a0e0d52014c1071101007e27e84ea803b3b6c0bd8e50802b36040c28e50802740bc74c902d1db60a7481b400d8b8e193caaa800d002e112a006c2271c65002e005800d0026112c66786510c9e322a009c00b003a091400a8047003e004c61f83751901004e014800b003a000c00a8047001a55449948083025a04bc00980410072185c016804880834ca431c86950a3d00e6005801d000600540068047048a041c09982c91a8d004e08382450496522c04180d509864c442648013072204cc20291a70592132c00d80390ae6085a01cc27f21d1007e0058015003a000c023800d048a069c56040158016007400681a3002a00a41258f67010603542558e970006554499482bb0362007c016803905a63f8a01ccdab1c9e4f343de8f850dae1bac960402d804a0ac408f81e5060636aa00ac015001a068c0019329036200a4ab3802d0606081c34a8f8f05de3a82016c00b01aa020c001800d034600749949551002a00a400f95670356092c195809305ca042c0c586e10fd24a7c015c353211d007e306861700c213642698515003d0056006800b0006554479f802b002a00a2015c00d0346002c00e823f2916171c66782790055007e1c3838a803b002c00692bd003a112c3588d2719790076005800d257a00b400e8039003e193c1828cce8073002c016801d1e7e011c00692bd08ba)) (q (ReplayFast.packedGroup 6 0x23dc03195950041018e0028043051604ac00189688097010497840218516000c002801f121500661cc862b0ace018a002c041009e0c7c00284f500ed00160278041063e05b493d80190086024418d806d000a012c04f8021004715cc17840218082013c93d831f0636027c11285c50482010c28594a725ae47f402684b1004600841d681492bd20f1c0ef8e6f09a201f412a409f848a02761888000800b010493d831b0482013c18f809d022e001407a409d86da05b47038a9304ee394200cc0190123013c020831f00ef0104994804f008601b417b8033124501b61208077046228d2021c28b008247ec18d84f50e2e0d0c001806d0122010c48e894b12c22424549809e808701048fd84f50636010c38b834300da000c048809b121e0af447a409b8006173404d824111f6036437d409b8006026ca8588fe8137000c1a7811706d63942048c0030156242c47b892302c20b9a025cc7f007a11ba021c043008247ec27a80478006012c4a389291232241404f895c808701041a187168083013c020804300120d5a021c041011e05140238041844e4ca417e8041008613ba020c2272652010402789048083010411380430ee20024994935501360bdc048409ba6520bf49aa861b0c0a17142e6912b045255bc1a4928121e21fc4057870709b64ca4a0485c50ee20bdc1cb81c91c163a0425e8a1e8123186c00189150b62159c6f0806281130d4c39d40438516000c113800900860bf41b581bc80871984153403f923203cc4a34025836606c476181931f8a36fc01f800f0a32145c7de8fc1018e111c0f586bf0d861d7423584db07be146c23c86c91f8238b4018814301de1ab40448fb700860aec012408983ea006c1f8856f1f8d01d6004869480e70cfc0004071a5ae47f42bd4069a44e2dda02cc12722de08f2029c1f10235013e1458002808f00242c14041821a002633a80090082071c0208675011e0024349816506960aac30e833108e21f0c8a0870f0e4e1f341798bad05f20de41bd863f0402033c1f186af017a1064449404180120104ab38036808319d404780090d260104022809d04dd01161a5815d046d010653b803584b600ea006c4f3033229e2004c00d008200d40048045245e4acc09381010c7223ac1944045806a0bf40208009044e47f48b38068806b00340239409001200d400682270d26011407e824f1fad011e01a822713ce0024006864f2af61814306822c80830034001403585fa0036aa880098d061a141138693001a002418c803505fa01147eb4035863a0c641b183610c9e041c1cf803500b20c3c053826b265e4a64910804f026100d6a6781628013003401a826b06c60d8434282270d26193c020800911e10106235864f008225c4004c33b04523e5c17e952d1fae09440044041852a1744163861d067634fa01ac00d06c60d8434182270c9e19d40478051128e239424d828d052a091451f400d86c20d8c1dc800d063200d2006c04106c600348fe92370a2e1a0c023804d0292134c113867500a6400a023c041281a00341b185170a321a141138603008e185c8fe923725ae193c175807104520c9a038c0ad04960944044854b0afa3b3425e8ffd1fea400c74583c317c901061b191fd246e1a0c32781070081014e0478090801b1a0c0068363020e47f491b864f008310fc19f882a801b50343418693001a01641b08685044e013494c80a900820bac18b83610452193ca4580ad0496094400484cf08c201cc038806f01ba09ac02984e927b20a0c0f8817e8083089c349800d01520d8c1b08229006a01049af948b1ace01d404d81ec81530d8c1b08229063200d4020948b1bf207048fb8074814f0abc19f8f97061e00d40208df904d501661b082fd25924f5c19f8f97261a0162052d2bf0636503428f409582c20eaa017c201005e032c186882c809f0844427401f809e000c33a8095003e0bdc48c9595128d007e001804f003e20bc1c980950b860cd405288ef0cf21fc43b18213128d029615c804e812b000c33a8094803f000c0278675003e025617b8904803f0cdc00f80030cea0bdc49c404f800601140278095120e007c49d4095809e0114001929f0dee1f742ba914b1271013e0228003014a241c31186750d2a25c404a815f009e531c2368da2814b100c23e800300d64a7c43987e50f46029447a890311ba178c19a835d0b7e15c2052c7e90d4a1f8c3c7847d0cea41fc26d81fb0356427204fc5932a6102360018915120216344a14063a6fa47e201ec1550079016e21c850f0879013601e800319324b5c8fe804d004a0494031805b00da11ba03bcb6502562dba036c0031ad1018e0928025000606d496b91fd009a00f464c80e501ae003c23790071c7e027c7fd8dd11ae2142c60e9559201240047f3844707be09941a086f308222ebc10081fd1fda402c9e88f62804b144401e90030a2200f40318fe30006326401e92d723fa01340da80d701ca145c2888063004a1d84036812709563a2c71d8ff51ade3e643de86d50d82372c2238265014901b600192891c763fd46e58d6f1ffa3a2c223949301da12d484a806c804b0bac8538121004a01a60f7807680c7000c288806325ae47f4026803d1932029c001851123fa488c34a877100d1018e00181b501ca035c96b91fd009a00f464c80630152000c28b851125ae) (q (ReplayFast.packedGroup 6 0x386c79c81550072013400a82d704a500e601c832b1c363ce47f3800f0676014c189921b013e0cbc81b809109fa027403782951cd600ea01ccfe70656386c01e8f38801b003402940078a2e010c00380010156010c003805f0136022c0ab81b3044642c4106931d00720da40cb95f880bf139405f92d6800f010c003822901c6017ca0982af0105010e045804301c6017c27280a703ed010e91b933d0116145c285851505fa0cfc01c8349177a02ec6ec806b058500e628b850b206a47f403c808b0a16055c1828221008600e204dc0e325b6017a045c053001a01548fe933a8103022c066809b01020112066c0c7017102861a9861d06764bb4a76837b0c8206ac26d80a080d7187419d86590fba15d4035911d0949030606080a080e70cec01980731bb1032619f925507510286019823c80af467c8f7805680a700248e180091b12014c06480a112b9032605080091b120324477896b127212ec4a940cb842a48da050c0091b120284029c68d00a600da050c0091b12004411e80091b1202848b39551256607cc01e811a81430ee4004800f0192362414a803b11ce23b447487fd0142238a040c18901010316004800d04790166004805300b208f41b186390022011431c800900a6016411e80110c3a0d8c26d8361069223bc4b5833b0c82079c06287cb120a1c348c2405980a60d8c1b083b9007d014e00491310196014c85783fd0012353c02c811a80a70ff400486390196073c95991fd00a5032eaa882fc81930024a4140c786c200cc8e140c5aaa20cfc3418000818725840018bc501830bd4aa840bf814e00dc28b8884817b0f5c28f852102a60384a1540199d42006481a81950a3d007e00f851e80330d240968019003f063400f8ef280d30aac0374005800a01a2049c005012502ee00284f2817300140b240b7800a0e2205ac005211d02b600282868157001469340a9800a140a053c005045d02960029558813f0014319409d800a29aa04dc00511e102460028a8e811b00144a4408b800a25d2040c00512d901fe00289ec80fb00145524077800a2d3a03ac005160d01c60028b7680df0014550406d800a2d8a031c005120d0176002896680b700144ef404f800a2a5a025c0051661011e0028b2c808300141a34025800a13da00fd33320ea064c6f584ab004a007c28d80c7088e07ac26386bf0d86415c397875d07a64bfc1e884750706411c207807e804b40d402085150a32064c0ad81b1009a0aec8388deb1cda348c0778143048a0d6c01295a5018a099408c93211a2d010628c815b07c1007e0199066801b007c006800922fe18e496b8041092e01bc8f4922e80834b5ca088496803f001400680090fd6168c2cb917f0c72193c0ca83630362134410492cb092e0b6486983e725b6000c28d91d909ee36ac02d400d82ae003464c803e801b139428a80090fd618e4327822306c60104001800d05be007a022c00512e10036004850b0a2a45fc8e280bb001a011463e8a68808b003400284db0f8613ca006c005001245fc8e2832b03560d24022800d0a0602040ee837d0de21c92022c0050b66196c02387dd00760f043bc8045191e4492023c37d0e4e1a842a6403f8012003c01f8947008e471414a88e4808f001401f894712920024007893f052a23942389131121d00fe0028009001e00fc025804f008e2552027c005009600248e280471abd012e4b589530012471447782930522001400491c511de45fc49c89710c422574245804b0b6e25940028009238a23bc4b886450dfe1f4c72d89048097001424589710a52191440c881d0c4219543f287e30f462a7c3c787c11186086c10f82ad0c820ec41d98696808f002431082950b66011c8bf91c511da238c47488452bca0fd43f2404791ce44c416a403f800a0024007803f1abe44c40b2403f80121374007864f007e351414a85b305f623b415a89030bc2528c64d403f92ba25ac29484dd0912191401f929110161f344828ff71069010e12e800a808300140db935d020e1002019c00500e900ae002802a802f001400b402181e6129200fc1db263900661a4886f285a401a002c021008249ec0028003075500160028041054a0064020801f009e05b406c8ef4803f013c002803309ea007c00c804102da3bd493d806c806700640209074803f007c0208309008249ec0218033120a0014310848b0032192402082bb022e000c18d804702b62a6c950896b1cb623ba023cbdb0916192493887430ef900ce02093290066000c49440438082161c27a80030086012c3ea40438082161c00180428033001402080190b0e472c87d84f5000602942ff863100ba1a342b99231184e241408b8e0300874bc454d4019808249ec01080470042010c2e28005000605b402080a5003201b4779802d0cd2018a036c00302c20ebc48582ed02a2172c2ae86210b6a0a54a6540639c0e3bac08b806311aa3bdca868a3a80c7000c2b989eb1dca110c038828911f1010e002800300824a0c2ff85fc804301041a640198416006200fc04124f60cb200cc04124f6000c0b6804101b20bf4767400585160014031801f00320a2c020800304d20064020828b01390066031828b008601041a180190156017418d8003101a23ec48788091286026c0454019800a00841458343008602342dc8019008d00861a1828b0006) (ReplayFast.packedGroup 6 0x280330012001c0018001060e011c0208037020e4e5c005930f001e0184290802509ca171c0d0804b001a089484b8281067a0b741698257195a10d2007c00900020c1c0208037000e011c0838003272e002c987800d001e05847798025254a0e3408f8027078e4b6c767400f860e006a006c369060a004a004d333000d0006003800100aa010401b8047020e000c9cb80090017193c31c82d880130cec023832b005600540278369274e495414f80648003001c02381070002193c0048041006e18e40214001808e000419f80070002011c169804d001e000c050802b054618849a394c6800f001c02a8041006e002c006801106d2009400792a50036122c00c8017016a0c8c04e401b815a0284061401980aa001c0058041006e00440ca800d004a011c28592cb23b20cac207800f032e06441a481ab09561bc40b086db1cee381c6d286b5030d004602a8041006e002c00680110056005e050804c8023001c005850b205e000c81683df1ca200c40a18055008200dc00681b3272e12ac012800f0946043c814842f1af23604093818f1832134474c8d9f17d207d48e7400faa060284049400b800e0154020803700ce004400584e5004a000c9cb8017060a087400781cf06ea4cf43404017808e000c08890eb03d245140428099020a006c0dc8bfb17f90046014801d0069002e02a8041006e001c01285c700ce13940019397001631fc204819d1a2a089410e80e90071002e02a8041008e00dc003806709ca009400193970956108c2178099012e08ac916801b03ea0da400b833d043a003c14c800b1b3e00440f49145269a06e4075868118de06b462b8c11239d00460018022801706741408267010d001e00185210a36001c80340038082006411e80030022029a001c019047a0fcc001802d09ce002c010947b2b0234b412580851bf20d6c00f805505624e6c0f49145009203fc0f140218602341c028401f87e651ecac08d2d26460082005c019047a139c1f98003005a1834264800b28f6007cac090b30043038485882e48017002c0d0401f803208f4001802d28f656046968df904960d6c20782e5267a08ac7a68f8f20ee411c7b481ad035e15b41f59540803300640938045005a14540ca801e803314540d981b1005a006491b80cb25b650b4858820d005e014c05384d1007a115cad582610042043401d403d80a6029c2688003020e0f1c8698549004e047cad2943b20ed00be0d8942d001e48dc10681b325b642c400182bb005a06440cb81cc8033145400180570322065c01e803f00f64b2c2688f9706d20f9c8da822303b60b9400c8205078d00660d883e7043a003c112825f0a2a00b423e8b7f0eee02f49e78deb003241c46c6802f20ed015e28a800300a6029c96584d100ae115c0d4811b216652c417240578a2a014c05384d107ce088c9658003078e009c0f2811a809f013c39d807c8087014421f823c807333cc002401d803a010c020401d8082559c004803f09b600e400e8189015100e60798d4505d226f2009c04b00ae142c288850f1db640bc0098025007239442518179205210bc6c040398a2200e4a7e8fe680af010400581a880ab011c019833f000a015419f8229219e3e5c020835f0161015611490cf001e01541af804080ab00241b782950041013600280b5008e00cc051804d0aaa159c064404d816a0f3419c87e28097068c02040478006010200bc0b30bc6118426280168083001402380410012015426f894a808300cc0258041008f0134023804b000a16cc30e92350fc61e3c31f872b0aaa406a02ac7530095011e023804a809b012c026834b05560c2c1838094809b1874025c005009601740448080809702e43e9806300961c1c45a808c809702041a987f121e20012020c04101450086001833f0042000c02580050fa6022402d404b801201fc0018047867e008601980a28013031c0108005008e0ff400495432a9d002600480a3067e237445a88e4808f19d41fe8080804300cc02680050cea0204010861d0ac2495a022c493014d00fe0628052807b015405340298012471200bce290051001600280a1008a011c01e80050012005c9a2804d13620ba4534403d808e00cc02b804d0cea00fc01e8005009629dca6e874c80af00fc01e80050dee2cca026c0592afd012e01e8947137e4d145994047807a251a022c03d166500fe120803d800a0cec01e80450142023c4b9864f00a6003431c803f047a25ac000824509b601441fb805718fe259492a80a4808b00144a99561079900f601e80a700870154029403d800a0cec313929f0fc61e3c01e805314ca031201ec005007a01cc001403d8142001201cc0150001001601980450072001401e8070807300e431c80bb2afe011201ec0b7007a0304001403d89b602bc310804a807300e4022803d07fa01c201ec675014e011201cc03900e201dc037835900d20c540364039808a005c03a806f00ee359403640218cea0cec040401d8042011a00ac0151e7205dc0c08edb1ca234747f34015802a05547f3401580720054195804d2436090c01e801d037e451201ec33b0656005401c804d24360cbc81b8053013e024427e809d19a6129481a93ab049205643f985e3245a1e8c037803b298a013a00acd81002a060c0be8f3929623b6a01cc32b1fce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33630 : (runProg 6 (evenMask 217) (s33630,get4 s33630 0) p33630).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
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
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4081 := (m.poolC true [14, 41] [1] 0 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4083 := (m.poolC true [14, 41] [2] 0 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4215 := (m.poolC true [22, 41] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 55] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [2] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [1] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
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
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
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
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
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
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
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
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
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
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6125 := (m.poolC false [9, 27] [48] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6157 := (m.poolC false [9, 46] [48] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6495 := (m.poolC false [27, 29] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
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
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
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
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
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
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h28 h32 h46 h60 h64 h78 h86 h91 h96 h106 h109 h111 h112 h115 h120 h124
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u22 := (R u86 Z1076 86)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u59 := (R u60 (R u57 (R u27 Z3003 27) 57) 60)
  have good : Claims4 f s33630 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4060 u15 15),(R (R Z7726 u28 28) u64 64),(R u1 Z4 1)⟩,⟨(R u4 Z989 4),(R Z5353 u106 106),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1885 53),Z6234,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u121 Z2932 121),Z7063,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u1 Z186 1),Z4517,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1175,(R Z5554 u115 115),Z1175,Z1175⟩,⟨(R u112 Z2065 112),(R Z6480 u46 46),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3242,Z7220,Z3242,Z3242⟩⟩,⟨⟨(R u65 Z427 65),(R Z4946 u15 15),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1444 u91 91) u124 124),(R (R Z5743 u115 115) u120 120),(R (R Z1444 u91 91) u124 124),(R (R Z1444 u91 91) u124 124)⟩,⟨(R (R Z2423 u15 15) u48 48),(R (R Z6690 u46 46) u111 111),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩,⟨Z3550,(R Z7419 u46 46),Z3550,Z3550⟩⟩,⟨⟨(R u14 Z664 14),(R Z5203 u115 115),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R (R u32 (R Z1632 u28 28) 32) u64 64),Z5970,(R (R u32 (R Z1632 u28 28) 32) u64 64),(R (R u32 (R Z1632 u28 28) 32) u64 64)⟩,⟨(R u53 Z2722 53),(R Z6855 u64 64),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3739,(R Z7593 u46 46),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4113 u15 15),(R Z7766 u111 111),(R u65 Z29 65)⟩,⟨(R u53 Z1041 53),(R (R Z5377 u106 106) u115 115),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1957,(R Z6290 u64 64),Z1957,Z1957⟩,⟨(R u60 (R u57 Z2949 57) 60),(R Z7084 u28 28),(R u60 (R u57 Z2949 57) 60),(R u60 (R u57 Z2949 57) 60)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4587 u106 106),(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R (R Z1233 u96 96) u120 120),(R Z5582 u120 120),(R (R Z1233 u96 96) u120 120),(R (R Z1233 u96 96) u120 120)⟩,⟨Z2145,(R (R Z6520 u28 28) u46 46),Z2145,Z2145⟩,⟨Z3331,(R (R Z7289 u46 46) u64 64),Z3331,Z3331⟩⟩,⟨⟨(R Z490 u106 106),(R Z4993 u15 15),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1495,(R (R Z5767 u106 106) u109 109),Z1495,Z1495⟩,⟨(R u112 (R Z2504 u111 111) 112),Z6738,(R u112 (R Z2504 u111 111) 112),(R u112 (R Z2504 u111 111) 112)⟩,⟨Z3596,(R (R Z7443 u28 28) u64 64),Z3596,Z3596⟩⟩,⟨⟨(R Z753 u111 111),Z5252,(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1738,(R Z6026 u64 64),Z1738,Z1738⟩,⟨(R u117 Z2743 117),(R Z6928 u46 46),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3787,Z7643,Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4238 u120 120),Z7806,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u86 Z1113 86),Z5407,(R u86 Z1113 86),(R u86 Z1113 86)⟩,⟨Z1977,(R Z6338 u111 111),Z1977,Z1977⟩,⟨(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),Z7128,(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3075 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4673 u115 115),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1310 u28 28),(R Z5686 u109 109),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨Z2217,Z6562,Z2217,Z2217⟩,⟨Z3386,Z7337,Z3386,Z3386⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z5013 u15 15) u106 106) u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1533,(R Z5802 u115 115),Z1533,Z1533⟩,⟨Z2606,(R Z6778 u64 64),Z2606,Z2606⟩,⟨Z3647,Z7472,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z845 65),(R Z5275 u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1796,Z6114,Z1796,Z1796⟩,⟨(R u117 (R u86 Z2786 86) 117),(R Z6981 u64 64),(R u117 (R u86 Z2786 86) 117),(R u117 (R u86 Z2786 86) 117)⟩,⟨Z3837,(R Z7678 u46 46),Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z4380,Z7835,(R u68 Z161 68)⟩,⟨Z1134,Z5533,Z1134,Z1134⟩,⟨(R Z2025 u111 111),(R Z6406 u28 28),(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨Z3197,(R Z7159 u46 46),Z3197,Z3197⟩⟩,⟨⟨(R u68 Z373 68),(R Z4925 u15 15),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1336,(R Z5715 u106 106),Z1336,Z1336⟩,⟨(R u60 Z2258 60),(R Z6626 u64 64),(R u60 Z2258 60),(R u60 Z2258 60)⟩,⟨Z3458,(R Z7380 u111 111),Z3458,Z3458⟩⟩,⟨⟨(R u14 Z609 14),(R (R Z5035 u15 15) u109 109),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1594,(R (R Z5831 u109 109) u115 115),Z1594,Z1594⟩,⟨Z2673,(R Z6825 u46 46),Z2673,Z2673⟩,⟨Z3708,(R Z7520 u28 28),Z3708,Z3708⟩⟩,⟨⟨Z917,Z5302,Z917,Z917⟩,⟨(R u4 Z1837 4),(R Z6166 u64 64),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2847 117),(R Z7023 u46 46),(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3875,(R Z7700 u28 28),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R Z4081 u15 15) u106 106),(R (R (R Z7731 u28 28) u64 64) u111 111),(R u1 Z11 1)⟩,⟨(R u68 Z1006 68),Z5361,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u117 Z1909 117),(R Z6249 u28 28),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u121 Z2936 121),Z7068,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4540 u120 120),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1179,(R Z5560 u109 109),Z1179,Z1179⟩,⟨(R u57 Z2086 57),(R Z6493 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z3258 u111 111),(R Z7237 u64 64),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨Z436,(R Z4951 u15 15),Z436,Z436⟩,⟨Z1450,(R Z5749 u120 120),Z1450,Z1450⟩,⟨(R u112 Z2492 112),(R Z6702 u111 111),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3568,Z7427,Z3568,Z3568⟩⟩,⟨⟨(R (R u14 Z677 14) u46 46),Z5223,(R (R u14 Z677 14) u46 46),(R (R u14 Z677 14) u46 46)⟩,⟨(R u65 Z1692 65),(R Z5985 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u53 Z2728 53),(R (R Z6878 u46 46) u111 111),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3753,(R Z7608 u46 46),Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4120 u15 15),(R Z7775 u64 64),(R u65 Z33 65)⟩,⟨(R u117 (R u86 Z1058 86) 117),(R Z5382 u109 109),(R u117 (R u86 Z1058 86) 117),(R u117 (R u86 Z1058 86) 117)⟩,⟨Z1964,Z6302,Z1964,Z1964⟩,⟨(R u57 Z2953 57),(R Z7107 u28 28),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z316,(R Z4604 u115 115),Z316,Z316⟩,⟨(R u57 Z1245 57),Z5657,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2161 u46 46),(R (R Z6530 u28 28) u64 64),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3351,Z7297,Z3351,Z3351⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4998 u15 15) u120 120),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1499,(R Z5778 u106 106),Z1499,Z1499⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6743,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3616,Z7447,Z3616,Z3616⟩⟩,⟨⟨(R Z757 u111 111),(R Z5258 u106 106),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R Z1762 u106 106),Z6042,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u117 Z2748 117),Z6934,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3799,Z7647,Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4266,(R (R Z7816 u64 64) u111 111),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u86 Z1118 86),(R Z5413 u120 120),(R u86 Z1118 86),(R u86 Z1118 86)⟩,⟨Z1995,Z6350,Z1995,Z1995⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7134 u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u4 Z345 4),Z4685,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1315,Z5697,Z1315,Z1315⟩,⟨Z2225,Z6570,Z2225,Z2225⟩,⟨Z3415,(R Z7343 u28 28),Z3415,Z3415⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z5019 u15 15) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1553,(R (R Z5807 u115 115) u120 120),Z1553,Z1553⟩,⟨Z2610,Z6784,Z2610,Z2610⟩,⟨Z3672,(R (R Z7483 u46 46) u111 111),Z3672,Z3672⟩⟩,⟨⟨Z864,(R Z5280 u115 115),Z864,Z864⟩,⟨(R Z1815 u115 115),(R Z6126 u28 28),(R Z1815 u115 115),(R Z1815 u115 115)⟩,⟨Z2806,(R Z6986 u28 28),Z2806,Z2806⟩,⟨Z3854,(R (R Z7684 u46 46) u64 64),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z4398,(R Z7840 u111 111),(R u68 Z165 68)⟩,⟨Z1153,(R Z5538 u120 120),Z1153,Z1153⟩,⟨(R Z2029 u111 111),Z6426,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨Z3203,(R (R Z7167 u46 46) u111 111),Z3203,Z3203⟩⟩,⟨⟨Z384,(R (R Z4929 u15 15) u109 109),Z384,Z384⟩,⟨Z1340,(R Z5721 u120 120),Z1340,Z1340⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z6642 u111 111),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3493,Z7386,Z3493,Z3493⟩⟩,⟨⟨(R Z646 u78 78),(R Z5046 u15 15),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5855 u115 115),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2678,(R Z6831 u28 28),Z2678,Z2678⟩,⟨Z3716,(R (R Z7563 u46 46) u64 64),Z3716,Z3716⟩⟩,⟨⟨Z940,(R Z5308 u120 120),Z940,Z940⟩,⟨(R u68 Z1853 68),Z6178,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2878,(R (R Z7031 u46 46) u111 111),Z2878,Z2878⟩,⟨Z3879,(R (R Z7708 u28 28) u46 46),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4088 u15 15),(R Z7753 u64 64),(R u1 Z17 1)⟩,⟨(R u68 Z1013 68),(R Z5365 u109 109),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1937,Z6262,Z1937,Z1937⟩,⟨(R u121 Z2940 121),Z7073,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z225,(R (R Z4570 u106 106) u115 115),Z225,Z225⟩,⟨(R u32 Z1187 32),(R Z5565 u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 Z2095 57),(R Z6498 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3263 u111 111),(R (R Z7247 u28 28) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R u14 Z452 14),(R Z4970 u15 15),(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1471,(R (R Z5756 u106 106) u115 115),Z1471,Z1471⟩,⟨(R u112 Z2496 112),Z6719,(R u112 Z2496 112),(R u112 Z2496 112)⟩,⟨Z3575,(R Z7433 u64 64),Z3575,Z3575⟩⟩,⟨⟨Z734,(R Z5227 u109 109),Z734,Z734⟩,⟨Z1706,Z5998,Z1706,Z1706⟩,⟨(R u53 Z2734 53),(R Z6883 u64 64),(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3763,(R Z7633 u28 28),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4212,(R (R Z7791 u46 46) u111 111),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u117 Z1065 117),Z5389,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1969,Z6310,Z1969,Z1969⟩,⟨(R u121 Z2977 121),(R Z7118 u28 28),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z323,Z4617,Z323,Z323⟩,⟨(R u121 Z1270 121),(R Z5663 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2193,Z6538,Z2193,Z2193⟩,⟨Z3357,(R Z7304 u111 111),Z3357,Z3357⟩⟩,⟨⟨(R Z540 u91 91),(R Z5003 u15 15),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u32 Z1504 32),(R (R Z5784 u106 106) u120 120),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2560,(R Z6747 u64 64),Z2560,Z2560⟩,⟨Z3632,Z7451,Z3632,Z3632⟩⟩,⟨⟨(R u112 Z791 112),(R Z5264 u120 120),(R u112 Z791 112),(R u112 Z791 112)⟩,⟨Z1771,Z6070,Z1771,Z1771⟩,⟨(R u53 Z2754 53),Z6940,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3823,(R Z7651 u64 64),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4297 u120 120),(R Z7822 u64 64),(R u4 Z152 4)⟩,⟨(R u86 Z1122 86),Z5523,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z2004,Z6370,Z2004,Z2004⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7144 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u4 Z352 4),(R Z4701 u115 115),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1325,(R Z5703 u120 120),Z1325,Z1325⟩,⟨(R Z2237 u111 111),(R Z6598 u64 64),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨Z3424,Z7353,Z3424,Z3424⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z5024 u15 15) u115 115),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u32 (R u27 Z1558 27) 32),(R Z5813 u120 120),(R u32 (R u27 Z1558 27) 32),(R u32 (R u27 Z1558 27) 32)⟩,⟨(R Z2635 u59 59),(R Z6790 u111 111),(R Z2635 u59 59),(R Z2635 u59 59)⟩,⟨Z3684,(R Z7488 u64 64),Z3684,Z3684⟩⟩,⟨⟨Z888,(R Z5286 u109 109),Z888,Z888⟩,⟨(R u4 Z1822 4),Z6142,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2810 53),(R (R Z6991 u28 28) u64 64),(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3861,(R Z7689 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z4414,(R (R Z7845 u46 46) u64 64),(R u68 Z169 68)⟩,⟨Z1161,(R (R Z5543 u106 106) u109 109),Z1161,Z1161⟩,⟨Z2040,Z6442,Z2040,Z2040⟩,⟨Z3208,(R Z7172 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u1 Z398 1),(R Z4935 u15 15),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R Z5727 u109 109) u115 115),(R (R (R u27 Z1363 27) u28 28) u59 59),(R (R (R u27 Z1363 27) u28 28) u59 59)⟩,⟨(R Z2320 u46 46),(R Z6658 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3503,(R Z7393 u46 46),Z3503,Z3503⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z5052 u15 15) u120 120),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R u32 Z1608 32),Z5862,(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2689,(R (R Z6838 u28 28) u64 64),Z2689,Z2689⟩,⟨Z3726,Z7576,Z3726,Z3726⟩⟩,⟨⟨(R (R Z968 u91 91) u115 115),(R Z5330 u106 106),(R (R Z968 u91 91) u115 115),(R (R Z968 u91 91) u115 115)⟩,⟨(R u68 Z1860 68),Z6202,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u57 Z2916 57),(R Z7036 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩,⟨Z3883,(R (R Z7714 u28 28) u46 46),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4105 u15 15) u120 120),(R Z7762 u64 64),(R u65 Z22 65)⟩,⟨Z1023,Z5372,Z1023,Z1023⟩,⟨(R Z1950 u46 46),(R Z6278 u46 46),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u121 Z2945 121),(R Z7078 u46 46),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u86 Z270 86),(R Z4581 u106 106),(R u86 Z270 86),(R u86 Z270 86)⟩,⟨(R u32 Z1202 32),Z5576,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2125 121),(R Z6515 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3319,(R Z7264 u64 64),Z3319,Z3319⟩⟩,⟨⟨Z464,(R (R Z4975 u15 15) u120 120),Z464,Z464⟩,⟨Z1476,(R (R Z5762 u106 106) u109 109),Z1476,Z1476⟩,⟨(R u112 Z2500 112),Z6733,(R u112 Z2500 112),(R u112 Z2500 112)⟩,⟨Z3591,(R Z7439 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z742,Z5233,Z742,Z742⟩,⟨Z1729,(R Z6014 u46 46),Z1729,Z1729⟩,⟨(R u117 Z2738 117),Z6904,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3780,(R (R Z7639 u28 28) u46 46),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4222 u109 109),(R Z7796 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u86 Z1105 86),(R Z5396 u109 109),(R u86 Z1105 86),(R u86 Z1105 86)⟩,⟨Z1973,Z6326,Z1973,Z1973⟩,⟨(R u121 Z3037 121),(R Z7123 u28 28),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z330,(R (R Z4633 u109 109) u120 120),Z330,Z330⟩,⟨(R Z1282 u91 91),(R Z5670 u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2207,(R Z6553 u46 46),Z2207,Z2207⟩,⟨Z3376,(R Z7328 u46 46),Z3376,Z3376⟩⟩,⟨⟨Z546,(R (R Z5008 u15 15) u120 120),Z546,Z546⟩,⟨(R u32 Z1513 32),(R (R Z5791 u109 109) u115 115),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2585,Z6774,Z2585,Z2585⟩,⟨Z3641,(R Z7460 u64 64),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5269 u106 106) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,Z6094,Z1788,Z1788⟩,⟨(R u53 Z2759 53),(R Z6970 u64 64),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3829,(R Z7666 u64 64),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z4306,(R Z7830 u111 111),(R u4 Z156 4)⟩,⟨(R u86 Z1126 86),(R Z5528 u120 120),(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z2013,(R Z6390 u111 111),Z2013,Z2013⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7149 u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z366 68),(R Z4714 u120 120),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1329,(R (R Z5709 u106 106) u109 109),Z1329,Z1329⟩,⟨(R Z2241 u111 111),Z6610,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3430,(R Z7366 u46 46),Z3430,Z3430⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z5030 u15 15) u109 109),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u27 Z1566 27),(R Z5826 u109 109),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u60 Z2668 60),(R Z6807 u28 28),(R u60 Z2668 60),(R u60 Z2668 60)⟩,⟨Z3691,Z7502,Z3691,Z3691⟩⟩,⟨⟨Z899,(R Z5291 u109 109),Z899,Z899⟩,⟨(R u4 Z1831 4),(R Z6156 u46 46),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2820 53),(R Z7008 u64 64),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3866,(R (R Z7694 u28 28) u111 111),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z4490,(R (R Z7852 u64 64) u111 111),(R u68 Z173 68)⟩,⟨Z1165,(R Z5549 u106 106),Z1165,Z1165⟩,⟨(R Z2055 u48 48),Z6456,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R Z3233 u59 59) u64 64),(R Z7191 u28 28),(R (R Z3233 u59 59) u64 64),(R (R Z3233 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4941 u15 15),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R u27 Z1367 27) u59 59),(R Z5738 u115 115),(R (R u27 Z1367 27) u59 59),(R (R u27 Z1367 27) u59 59)⟩,⟨Z2412,(R Z6674 u46 46),Z2412,Z2412⟩,⟨Z3540,Z7398,Z3540,Z3540⟩⟩,⟨⟨(R u14 Z657 14),Z5196,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R u32 (R Z1628 u28 28) 32) u64 64),Z5954,(R (R u32 (R Z1628 u28 28) 32) u64 64),(R (R u32 (R Z1628 u28 28) 32) u64 64)⟩,⟨(R (R Z2716 u115 115) u124 124),(R Z6845 u111 111),(R (R Z2716 u115 115) u124 124),(R (R Z2716 u115 115) u124 124)⟩,⟨Z3733,(R Z7582 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R u4 Z976 4),(R Z5336 u120 120),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1865,(R Z6218 u46 46),Z1865,Z1865⟩,⟨(R u57 Z2927 57),Z7053,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨Z3919,(R Z7721 u28 28),Z3919,Z3919⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4066 u15 15),(R (R (R Z7727 u28 28) u46 46) u111 111),(R u1 Z5 1)⟩,⟨(R u68 Z999 68),Z5357,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1900 117),Z6238,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2933 121),(R Z7064 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z202 65),Z4520,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1176,(R Z5555 u120 120),Z1176,Z1176⟩,⟨(R u112 Z2067 112),Z6486,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3244,(R Z7223 u46 46),Z3244,Z3244⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4947 u15 15) u115 115),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1445 u91 91) u96 96) u124 124),(R Z5745 u115 115),(R (R (R Z1445 u91 91) u96 96) u124 124),(R (R (R Z1445 u91 91) u96 96) u124 124)⟩,⟨(R (R Z2424 u15 15) u48 48),(R Z6694 u46 46),(R (R Z2424 u15 15) u48 48),(R (R Z2424 u15 15) u48 48)⟩,⟨Z3563,Z7421,Z3563,Z3563⟩⟩,⟨⟨(R u14 Z666 14),(R Z5204 u120 120),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨Z1659,Z5974,Z1659,Z1659⟩,⟨(R u53 Z2724 53),(R Z6870 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3741,(R Z7596 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4114 u15 15),(R (R Z7767 u64 64) u111 111),(R u65 Z30 65)⟩,⟨(R u53 Z1043 53),(R (R Z5378 u106 106) u120 120),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1959,(R Z6292 u64 64),Z1959,Z1959⟩,⟨(R u60 (R u57 Z2950 57) 60),Z7087,(R u60 (R u57 Z2950 57) 60),(R u60 (R u57 Z2950 57) 60)⟩⟩,⟨⟨(R Z303 u15 15),Z4600,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1235,(R Z5583 u120 120),Z1235,Z1235⟩,⟨Z2151,(R (R Z6521 u28 28) u111 111),Z2151,Z2151⟩,⟨Z3337,(R Z7292 u64 64),Z3337,Z3337⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),(R (R Z4994 u15 15) u109 109),(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1496,(R (R Z5774 u106 106) u115 115),Z1496,Z1496⟩,⟨(R u112 (R Z2505 u111 111) 112),Z6739,(R u112 (R Z2505 u111 111) 112),(R u112 (R Z2505 u111 111) 112)⟩,⟨Z3613,Z7444,Z3613,Z3613⟩⟩,⟨⟨(R Z754 u111 111),(R Z5253 u115 115),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1744,Z6030,Z1744,Z1744⟩,⟨(R u117 Z2744 117),Z6930,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3789,Z7644,Z3789,Z3789⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4240 u120 120),Z7810,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u86 Z1114 86),(R (R Z5408 u115 115) u120 120),(R u86 Z1114 86),(R u86 Z1114 86)⟩,⟨Z1982,Z6342,Z1982,Z1982⟩,⟨(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),Z7131,(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3077 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4674 u115 115),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1311 u28 28),(R Z5693 u115 115),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2219,(R Z6565 u64 64),Z2219,Z2219⟩,⟨Z3390,(R Z7339 u46 46),Z3390,Z3390⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z5015 u15 15) u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u86 Z1535 86),(R Z5803 u120 120),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2607,Z6781,Z2607,Z2607⟩,⟨Z3649,(R Z7475 u46 46),Z3649,Z3649⟩⟩,⟨⟨(R u65 Z851 65),(R Z5276 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1802,Z6118,Z1802,Z1802⟩,⟨(R u117 Z2787 117),(R Z6982 u28 28),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3839,(R Z7681 u64 64),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4382 u106 106),(R (R Z7837 u46 46) u111 111),(R u68 Z162 68)⟩,⟨Z1135,(R Z5534 u109 109),Z1135,Z1135⟩,⟨Z2026,Z6410,Z2026,Z2026⟩,⟨Z3198,(R Z7160 u111 111),Z3198,Z3198⟩⟩,⟨⟨(R u68 Z377 68),(R Z4926 u15 15),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1337,(R Z5716 u106 106),Z1337,Z1337⟩,⟨(R Z2264 u48 48),Z6630,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3488,Z7381,Z3488,Z3488⟩⟩,⟨⟨Z619,(R (R Z5042 u15 15) u115 115),Z619,Z619⟩,⟨Z1595,(R (R Z5833 u109 109) u120 120),Z1595,Z1595⟩,⟨(R u60 Z2674 60),(R Z6828 u64 64),(R u60 Z2674 60),(R u60 Z2674 60)⟩,⟨Z3710,(R (R Z7521 u28 28) u64 64),Z3710,Z3710⟩⟩,⟨⟨(R u27 Z922 27),(R (R Z5303 u115 115) u120 120),(R u27 Z922 27),(R u27 Z922 27)⟩,⟨(R u4 Z1838 4),(R Z6168 u64 64),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2848 117),Z7025,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3876,(R (R Z7701 u28 28) u46 46),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4082 u15 15) u106 106),(R (R Z7732 u28 28) u64 64),(R u1 Z12 1)⟩,⟨(R u68 Z1008 68),Z5362,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u117 Z1913 117),(R Z6250 u28 28),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u121 Z2937 121),Z7070,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4565 u106 106),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1180,(R (R Z5561 u109 109) u115 115),Z1180,Z1180⟩,⟨(R u57 Z2089 57),(R Z6494 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3259,(R (R Z7244 u28 28) u46 46),Z3259,Z3259⟩⟩,⟨⟨Z440,(R Z4967 u15 15),Z440,Z440⟩,⟨Z1464,Z5752,Z1464,Z1464⟩,⟨(R u112 Z2493 112),(R (R Z6706 u64 64) u111 111),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3570,Z7428,Z3570,Z3570⟩⟩,⟨⟨(R (R u14 Z678 14) u46 46),Z5224,(R (R u14 Z678 14) u46 46),(R (R u14 Z678 14) u46 46)⟩,⟨(R u65 Z1698 65),(R Z5986 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u53 Z2729 53),(R Z6879 u46 46),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3754,(R Z7615 u111 111),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4190,(R Z7783 u46 46),(R u65 Z34 65)⟩,⟨(R u117 (R u86 Z1059 86) 117),(R Z5385 u115 115),(R u117 (R u86 Z1059 86) 117),(R u117 (R u86 Z1059 86) 117)⟩,⟨Z1965,(R Z6305 u28 28),Z1965,Z1965⟩,⟨(R u57 Z2954 57),Z7108,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z317,(R Z4605 u120 120),Z317,Z317⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5658 u115 115),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2189,(R (R Z6531 u28 28) u64 64),Z2189,Z2189⟩,⟨Z3352,Z7301,Z3352,Z3352⟩⟩,⟨⟨Z523,(R Z5000 u15 15),Z523,Z523⟩,⟨Z1500,(R (R (R Z5779 u106 106) u115 115) u120 120),Z1500,Z1500⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6744 u46 46),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3617,Z7448,Z3617,Z3617⟩⟩,⟨⟨Z758,Z5259,Z758,Z758⟩,⟨(R Z1763 u106 106),Z6050,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u117 Z2749 117),(R Z6935 u28 28),(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3803,(R Z7648 u46 46),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4282 u109 109),Z7818,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u86 Z1119 86),(R Z5414 u120 120),(R u86 Z1119 86),(R u86 Z1119 86)⟩,⟨Z1998,(R Z6358 u28 28),Z1998,Z1998⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7135,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u4 Z346 4),Z4686,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1316,(R (R Z5698 u115 115) u120 120),Z1316,Z1316⟩,⟨Z2230,Z6578,Z2230,Z2230⟩,⟨Z3417,(R Z7344 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z5020 u15 15) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R Z5809 u115 115),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨Z2611,Z6787,Z2611,Z2611⟩,⟨Z3675,(R Z7484 u46 46),Z3675,Z3675⟩⟩,⟨⟨Z879,(R Z5281 u120 120),Z879,Z879⟩,⟨(R Z1816 u115 115),Z6129,(R Z1816 u115 115),(R Z1816 u115 115)⟩,⟨(R u53 Z2807 53),(R (R Z6988 u28 28) u46 46),(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3858,(R (R Z7686 u64 64) u111 111),Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z4400,(R (R Z7841 u64 64) u111 111),(R u68 Z166 68)⟩,⟨Z1157,Z5540,Z1157,Z1157⟩,⟨Z2030,Z6430,Z2030,Z2030⟩,⟨Z3204,(R Z7168 u46 46),Z3204,Z3204⟩⟩,⟨⟨Z387,(R Z4931 u15 15),Z387,Z387⟩,⟨(R u27 Z1352 27),Z5723,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R Z2316 u46 46),Z6646,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3495,(R Z7387 u64 64),Z3495,Z3495⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R (R (R Z5047 u15 15) u115 115) u120 120),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5856 u115 115),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u60 Z2680 60),(R Z6833 u28 28),(R u60 Z2680 60),(R u60 Z2680 60)⟩,⟨Z3719,(R Z7567 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z944,(R Z5309 u120 120),Z944,Z944⟩,⟨(R u68 Z1854 68),Z6182,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R Z2880 u64 64),(R (R Z7033 u46 46) u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩,⟨Z3880,(R Z7710 u28 28),Z3880,Z3880⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4092 u15 15) u109 109),(R Z7756 u111 111),(R u1 Z18 1)⟩,⟨(R u68 Z1015 68),(R Z5368 u115 115),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1945 u46 46),Z6266,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u121 Z2942 121),Z7074,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z228,(R (R Z4573 u106 106) u120 120),Z228,Z228⟩,⟨(R u32 Z1190 32),(R Z5572 u115 115),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 Z2100 57),(R Z6502 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u112 Z3293 112),(R Z7253 u46 46),(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z4971 u15 15) u109 109),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1472,(R (R Z5757 u106 106) u120 120),Z1472,Z1472⟩,⟨(R u112 Z2497 112),Z6725,(R u112 Z2497 112),(R u112 Z2497 112)⟩,⟨Z3577,(R Z7434 u28 28),Z3577,Z3577⟩⟩,⟨⟨Z736,Z5229,Z736,Z736⟩,⟨Z1712,Z6002,Z1712,Z1712⟩,⟨(R u53 Z2735 53),Z6894,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3775,(R Z7634 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4213 u106 106),(R Z7792 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1067 117),(R (R Z5392 u109 109) u115 115),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1970,Z6314,Z1970,Z1970⟩,⟨(R u121 Z2979 121),(R Z7119 u28 28),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z327,Z4619,Z327,Z327⟩,⟨(R u121 Z1271 121),(R Z5666 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2194,Z6542,Z2194,Z2194⟩,⟨Z3359,Z7305,Z3359,Z3359⟩⟩,⟨⟨Z541,(R (R Z5004 u15 15) u109 109),Z541,Z541⟩,⟨(R u14 Z1506 14),(R (R Z5785 u106 106) u120 120),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2576,(R Z6760 u46 46),Z2576,Z2576⟩,⟨Z3633,(R Z7452 u64 64),Z3633,Z3633⟩⟩,⟨⟨(R u112 Z793 112),Z5266,(R u112 Z793 112),(R u112 Z793 112)⟩,⟨Z1777,Z6078,Z1777,Z1777⟩,⟨(R u53 Z2755 53),(R Z6942 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3826,(R Z7656 u46 46),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4298 u120 120),(R Z7824 u111 111),(R u4 Z153 4)⟩,⟨(R u86 Z1123 86),(R Z5524 u109 109),(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z2007,Z6374,Z2007,Z2007⟩,⟨Z3158,Z7145,Z3158,Z3158⟩⟩,⟨⟨(R u4 Z353 4),(R Z4702 u115 115),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1326,(R Z5704 u120 120),Z1326,Z1326⟩,⟨(R Z2238 u111 111),(R Z6600 u64 64),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3425,Z7356,Z3425,Z3425⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z5025 u15 15) u120 120),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u32 (R u27 Z1560 27) 32),Z5816,(R u32 (R u27 Z1560 27) 32),(R u32 (R u27 Z1560 27) 32)⟩,⟨(R Z2639 u59 59),Z6791,(R Z2639 u59 59),(R Z2639 u59 59)⟩,⟨Z3686,Z7495,Z3686,Z3686⟩⟩,⟨⟨(R Z890 u22 22),(R (R Z5287 u109 109) u115 115),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1825 4),Z6146,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2817 53),(R Z6997 u46 46),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3862,(R Z7691 u28 28),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4416,(R (R Z7847 u64 64) u111 111),(R u68 Z170 68)⟩,⟨Z1162,(R Z5545 u106 106),Z1162,Z1162⟩,⟨Z2046,(R Z6446 u64 64),Z2046,Z2046⟩,⟨Z3209,Z7181,Z3209,Z3209⟩⟩,⟨⟨(R u1 Z401 1),(R Z4936 u15 15),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R Z5728 u109 109) u120 120),(R (R (R u27 Z1364 27) u28 28) u59 59),(R (R (R u27 Z1364 27) u28 28) u59 59)⟩,⟨Z2321,(R Z6662 u111 111),Z2321,Z2321⟩,⟨Z3505,(R (R Z7394 u46 46) u64 64),Z3505,Z3505⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z5053 u15 15) u120 120),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u32 Z1609 32),(R (R Z5864 u115 115) u120 120),(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨(R (R (R Z2713 u115 115) u120 120) u124 124),Z6839,(R (R (R Z2713 u115 115) u120 120) u124 124),(R (R (R Z2713 u115 115) u120 120) u124 124)⟩,⟨Z3727,(R Z7577 u64 64),Z3727,Z3727⟩⟩,⟨⟨(R (R Z969 u91 91) u115 115),Z5331,(R (R Z969 u91 91) u115 115),(R (R Z969 u91 91) u115 115)⟩,⟨(R u68 Z1862 68),Z6206,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u57 Z2917 57),(R Z7042 u28 28),(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3884,(R Z7716 u28 28),Z3884,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4106 u15 15) u120 120),(R (R Z7763 u46 46) u111 111),(R u65 Z24 65)⟩,⟨(R u53 Z1036 53),(R Z5373 u106 106),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1952,(R Z6280 u46 46),Z1952,Z1952⟩,⟨Z2946,(R Z7079 u111 111),Z2946,Z2946⟩⟩,⟨⟨(R Z276 u78 78),(R Z4582 u106 106),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R Z1205 u22 22),(R (R Z5577 u115 115) u120 120),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R (R Z2131 u106 106) u109 109),(R (R Z6517 u28 28) u46 46),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩,⟨Z3321,Z7272,Z3321,Z3321⟩⟩,⟨⟨Z469,(R Z4977 u15 15),Z469,Z469⟩,⟨Z1479,(R (R (R Z5763 u106 106) u109 109) u115 115),Z1479,Z1479⟩,⟨(R u112 (R Z2501 u111 111) 112),Z6734,(R u112 (R Z2501 u111 111) 112),(R u112 (R Z2501 u111 111) 112)⟩,⟨Z3593,(R (R Z7440 u28 28) u46 46),Z3593,Z3593⟩⟩,⟨⟨Z743,Z5234,Z743,Z743⟩,⟨Z1734,(R Z6016 u46 46),Z1734,Z1734⟩,⟨(R u117 Z2740 117),(R Z6906 u28 28),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3782,(R (R Z7640 u28 28) u111 111),Z3782,Z3782⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4230,Z7801,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u86 Z1107 86),(R Z5403 u115 115),(R u86 Z1107 86),(R u86 Z1107 86)⟩,⟨Z1974,Z6330,Z1974,Z1974⟩,⟨(R (R (R Z3050 u91 91) u115 115) u124 124),(R (R Z7124 u28 28) u46 46),(R (R (R Z3050 u91 91) u115 115) u124 124),(R (R (R Z3050 u91 91) u115 115) u124 124)⟩⟩,⟨⟨Z332,(R (R Z4635 u109 109) u120 120),Z332,Z332⟩,⟨Z1288,(R Z5671 u106 106),Z1288,Z1288⟩,⟨(R Z2210 u59 59),(R Z6554 u46 46),(R Z2210 u59 59),(R Z2210 u59 59)⟩,⟨Z3382,(R Z7332 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u4 Z548 4),(R Z5010 u15 15),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u32 (R u14 Z1516 14) 32),(R (R Z5792 u109 109) u120 120),(R u32 (R u14 Z1516 14) 32),(R u32 (R u14 Z1516 14) 32)⟩,⟨Z2600,(R Z6775 u46 46),Z2600,Z2600⟩,⟨Z3642,Z7462,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z817 1),(R Z5271 u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,Z6102,Z1789,Z1789⟩,⟨(R u53 Z2761 53),Z6972,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3830,(R Z7672 u64 64),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z4309,(R (R Z7831 u64 64) u111 111),(R u4 Z157 4)⟩,⟨(R u86 Z1127 86),Z5530,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z2016,Z6394,Z2016,Z2016⟩,⟨(R (R Z3182 u46 46) u64 64),Z7150,(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4715 u120 120),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1330,(R Z5711 u106 106),Z1330,Z1330⟩,⟨Z2242,(R Z6614 u46 46),Z2242,Z2242⟩,⟨Z3451,(R Z7369 u64 64),Z3451,Z3451⟩⟩,⟨⟨Z599,(R (R (R Z5031 u15 15) u109 109) u115 115),Z599,Z599⟩,⟨Z1568,(R Z5827 u109 109),Z1568,Z1568⟩,⟨Z2670,(R Z6814 u46 46),Z2670,Z2670⟩,⟨Z3692,(R Z7511 u64 64),Z3692,Z3692⟩⟩,⟨⟨(R u86 Z901 86),(R Z5298 u115 115),(R u86 Z901 86),(R u86 Z901 86)⟩,⟨(R u4 Z1833 4),(R Z6157 u111 111),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2821 53),Z7017,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3868,(R Z7695 u28 28),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4493 u115 115),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1169,(R Z5550 u106 106),Z1169,Z1169⟩,⟨(R Z2056 u48 48),Z6462,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R (R Z3234 u59 59) u64 64),Z7195,(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4942 u15 15) u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z5739 u120 120),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨Z2413,(R Z6678 u111 111),Z2413,Z2413⟩,⟨Z3545,(R Z7407 u46 46),Z3545,Z3545⟩⟩,⟨⟨(R u14 Z658 14),(R Z5198 u106 106),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R (R u32 (R Z1629 u28 28) 32) u64 64),Z5958,(R (R u32 (R Z1629 u28 28) 32) u64 64),(R (R u32 (R Z1629 u28 28) 32) u64 64)⟩,⟨(R (R (R Z2717 u115 115) u120 120) u124 124),Z6846,(R (R (R Z2717 u115 115) u120 120) u124 124),(R (R (R Z2717 u115 115) u120 120) u124 124)⟩,⟨Z3735,(R (R Z7584 u28 28) u46 46),Z3735,Z3735⟩⟩,⟨⟨(R u4 Z980 4),Z5338,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1871,(R Z6222 u111 111),Z1871,Z1871⟩,⟨(R u57 Z2928 57),(R Z7057 u28 28),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨(R Z3954 u115 115),(R (R Z7722 u28 28) u64 64),(R Z3954 u115 115),(R Z3954 u115 115)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4068 u15 15),(R (R Z7728 u28 28) u46 46),(R u1 Z6 1)⟩,⟨(R u68 Z1002 68),(R Z5358 u115 115),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1903 117),Z6242,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2934 121),(R Z7065 u111 111),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4533 u115 115),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1177,Z5557,Z1177,Z1177⟩,⟨(R Z2079 u120 120),(R Z6490 u64 64),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨Z3246,(R Z7227 u28 28),Z3246,Z3246⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4948 u15 15) u120 120),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z5746 u115 115),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨(R (R Z2426 u15 15) u48 48),(R (R Z6698 u46 46) u64 64),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3564,(R Z7423 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R u14 Z669 14),Z5206,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u1 Z1663 1),Z5978,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u53 Z2725 53),(R Z6873 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3750,(R Z7601 u46 46),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4116 u15 15),(R Z7768 u64 64),(R u65 Z31 65)⟩,⟨(R u117 (R u86 Z1053 86) 117),(R Z5380 u106 106),(R u117 (R u86 Z1053 86) 117),(R u117 (R u86 Z1053 86) 117)⟩,⟨Z1961,Z6294,Z1961,Z1961⟩,⟨(R u57 Z2951 57),(R Z7091 u46 46),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z304,(R Z4601 u115 115),Z304,Z304⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5586,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨(R Z2157 u46 46),(R Z6526 u28 28),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3339,Z7295,Z3339,Z3339⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R Z4996 u15 15),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1497,(R (R Z5775 u106 106) u120 120),Z1497,Z1497⟩,⟨(R u112 Z2506 112),Z6740,(R u112 Z2506 112),(R u112 Z2506 112)⟩,⟨Z3614,Z7445,Z3614,Z3614⟩⟩,⟨⟨(R Z755 u111 111),(R Z5254 u120 120),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R Z1760 u106 106),Z6034,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u117 Z2745 117),(R Z6931 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3791,Z7645,Z3791,Z3791⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4246,(R (R Z7812 u46 46) u111 111),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u86 Z1116 86),(R Z5410 u115 115),(R u86 Z1116 86),(R u86 Z1116 86)⟩,⟨Z1984,(R Z6346 u64 64),Z1984,Z1984⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7132,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4678 u120 120),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1313,(R Z5694 u120 120),Z1313,Z1313⟩,⟨Z2223,(R Z6566 u64 64),Z2223,Z2223⟩,⟨Z3412,(R Z7340 u111 111),Z3412,Z3412⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z5016 u15 15) u106 106) u115 115),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u86 Z1544 86),Z5805,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨Z2608,(R Z6782 u28 28),Z2608,Z2608⟩,⟨Z3651,Z7477,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z854 65),(R Z5277 u109 109),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1813,Z6122,Z1813,Z1813⟩,⟨(R u117 (R u86 Z2788 86) 117),(R Z6983 u28 28),(R u117 (R u86 Z2788 86) 117),(R u117 (R u86 Z2788 86) 117)⟩,⟨Z3840,(R (R Z7682 u46 46) u111 111),Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4384 u106 106),(R Z7838 u46 46),(R u68 Z163 68)⟩,⟨Z1137,Z5536,Z1137,Z1137⟩,⟨(R Z2027 u111 111),Z6418,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨Z3199,(R Z7162 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4927 u15 15) u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1338,Z5719,Z1338,Z1338⟩,⟨(R u112 Z2273 112),Z6634,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3489,(R Z7382 u64 64),Z3489,Z3489⟩⟩,⟨⟨Z637,(R (R Z5043 u15 15) u120 120),Z637,Z637⟩,⟨Z1599,(R (R Z5834 u109 109) u120 120),Z1599,Z1599⟩,⟨(R u60 Z2675 60),(R Z6829 u28 28),(R u60 Z2675 60),(R u60 Z2675 60)⟩,⟨Z3712,(R Z7530 u64 64),Z3712,Z3712⟩⟩,⟨⟨(R u27 Z928 27),(R Z5305 u115 115),(R u27 Z928 27),(R u27 Z928 27)⟩,⟨(R u68 Z1848 68),Z6170,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R (R Z2857 u115 115) u120 120),(R Z7026 u64 64),(R (R Z2857 u115 115) u120 120),(R (R Z2857 u115 115) u120 120)⟩,⟨Z3877,(R Z7703 u28 28),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4083 u15 15) u106 106),(R Z7740 u64 64),(R u1 Z13 1)⟩,⟨(R u68 Z1010 68),(R Z5363 u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1919 u109 109),Z6254,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u121 Z2938 121),(R Z7071 u28 28),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4566 u106 106),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1181,(R (R Z5562 u109 109) u120 120),Z1181,Z1181⟩,⟨(R u57 Z2091 57),(R Z6495 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R Z3260 u111 111),(R (R Z7245 u28 28) u111 111),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R u14 Z446 14),(R Z4968 u15 15),(R u14 Z446 14),(R u14 Z446 14)⟩,⟨Z1469,(R (R Z5753 u106 106) u109 109),Z1469,Z1469⟩,⟨(R u112 Z2494 112),(R Z6710 u64 64),(R u112 Z2494 112),(R u112 Z2494 112)⟩,⟨Z3572,(R Z7430 u46 46),Z3572,Z3572⟩⟩,⟨⟨Z732,(R Z5225 u106 106),Z732,Z732⟩,⟨(R u65 Z1700 65),Z5990,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u53 Z2731 53),(R (R Z6880 u46 46) u64 64),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3756,(R Z7619 u46 46),Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z35,Z4198,(R Z7786 u64 64),Z35⟩,⟨(R u117 Z1062 117),(R Z5386 u120 120),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1966,(R Z6306 u28 28),Z1966,Z1966⟩,⟨(R u57 Z2955 57),(R Z7114 u46 46),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z321,(R Z4607 u120 120),Z321,Z321⟩,⟨(R u57 (R u27 Z1251 27) 57),(R Z5659 u120 120),(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2190,(R (R Z6532 u28 28) u64 64),Z2190,Z2190⟩,⟨Z3353,Z7302,Z3353,Z3353⟩⟩,⟨⟨Z526,(R Z5001 u15 15),Z526,Z526⟩,⟨(R u32 Z1501 32),(R (R Z5781 u106 106) u115 115),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6745 u111 111),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3619,(R Z7449 u46 46),Z3619,Z3619⟩⟩,⟨⟨(R u32 (R u14 Z770 14) 32),(R Z5260 u109 109),(R u32 (R u14 Z770 14) 32),(R u32 (R u14 Z770 14) 32)⟩,⟨(R Z1764 u106 106),Z6054,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u117 Z2751 117),Z6936,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3806,(R Z7649 u111 111),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z4290,(R Z7819 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u86 Z1120 86),Z5417,(R u86 Z1120 86),(R u86 Z1120 86)⟩,⟨Z2002,Z6362,Z2002,Z2002⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7136 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u4 Z347 4),(R (R Z4693 u115 115) u120 120),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1317,(R Z5700 u115 115),Z1317,Z1317⟩,⟨Z2235,(R Z6586 u46 46),Z2235,Z2235⟩,⟨Z3420,(R (R Z7349 u28 28) u46 46),Z3420,Z3420⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z5021 u15 15) u109 109),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1555 32),(R Z5810 u115 115),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨Z2623,Z6788,Z2623,Z2623⟩,⟨Z3677,(R (R Z7485 u46 46) u64 64),Z3677,Z3677⟩⟩,⟨⟨(R Z885 u22 22),Z5283,(R Z885 u22 22),(R Z885 u22 22)⟩,⟨(R Z1817 u115 115),Z6130,(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u53 Z2808 53),(R (R Z6989 u28 28) u111 111),(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3859,(R Z7687 u64 64),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4406 u120 120),(R Z7842 u64 64),(R u68 Z167 68)⟩,⟨Z1158,Z5541,Z1158,Z1158⟩,⟨Z2033,(R Z6434 u46 46),Z2033,Z2033⟩,⟨Z3205,(R (R Z7169 u46 46) u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4932 u15 15) u115 115),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u27 Z1355 27),Z5724,(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨(R Z2318 u46 46),(R Z6650 u64 64),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3498,(R Z7388 u46 46),Z3498,Z3498⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R (R Z5049 u15 15) u115 115),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R Z1603 u96 96),(R Z5858 u120 120),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u60 Z2683 60),(R Z6834 u28 28),(R u60 Z2683 60),(R u60 Z2683 60)⟩,⟨Z3722,Z7568,Z3722,Z3722⟩⟩,⟨⟨(R Z966 u115 115),Z5312,(R Z966 u115 115),(R Z966 u115 115)⟩,⟨(R u68 Z1857 68),(R Z6190 u28 28),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z2881 u64 64),(R Z7034 u111 111),(R Z2881 u64 64),(R Z2881 u64 64)⟩,⟨Z3881,(R (R Z7711 u28 28) u64 64),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4101 u15 15) u115 115),(R Z7758 u64 64),(R u65 Z20 65)⟩,⟨(R u68 Z1016 68),(R Z5369 u120 120),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R Z1948 u46 46),Z6270,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u121 Z2943 121),Z7076,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z251 u22 22),(R (R Z4574 u106 106) u120 120),(R Z251 u22 22),(R Z251 u22 22)⟩,⟨(R u32 Z1191 32),(R Z5573 u120 120),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2102 57),(R Z6509 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R (R Z3312 u96 96) u120 120) u124 124),(R Z7256 u64 64),(R (R (R Z3312 u96 96) u120 120) u124 124),(R (R (R Z3312 u96 96) u120 120) u124 124)⟩⟩,⟨⟨Z456,(R Z4973 u15 15),Z456,Z456⟩,⟨Z1473,(R Z5759 u106 106),Z1473,Z1473⟩,⟨(R u112 Z2498 112),(R Z6727 u46 46),(R u112 Z2498 112),(R u112 Z2498 112)⟩,⟨Z3579,(R Z7435 u28 28),Z3579,Z3579⟩⟩,⟨⟨Z737,(R Z5230 u115 115),Z737,Z737⟩,⟨Z1723,Z6006,Z1723,Z1723⟩,⟨(R u53 Z2736 53),(R Z6897 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3776,(R Z7637 u28 28),Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4214 u106 106),(R (R Z7793 u46 46) u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1069 117),(R (R Z5393 u109 109) u120 120),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1971,Z6318,Z1971,Z1971⟩,⟨(R u121 Z2981 121),(R Z7120 u28 28),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z328,(R Z4626 u109 109),Z328,Z328⟩,⟨(R u121 Z1279 121),(R (R Z5667 u106 106) u115 115),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,Z6546,Z2196,Z2196⟩,⟨Z3373,(R Z7306 u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z543 u91 91),(R Z5006 u15 15),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u14 Z1510 14),(R Z5788 u106 106),(R u14 Z1510 14),(R u14 Z1510 14)⟩,⟨Z2581,Z6764,Z2581,Z2581⟩,⟨Z3635,(R Z7457 u46 46),Z3635,Z3635⟩⟩,⟨⟨(R (R Z805 u78 78) u96 96),Z5267,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1782,(R Z6086 u46 46),Z1782,Z1782⟩,⟨(R u53 Z2756 53),(R Z6960 u28 28),(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3827,(R Z7659 u64 64),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4299 u120 120),(R (R Z7827 u46 46) u111 111),(R u4 Z154 4)⟩,⟨(R u86 Z1124 86),Z5526,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z2009,Z6378,Z2009,Z2009⟩,⟨(R (R Z3179 u46 46) u64 64),Z7146,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4705 u115 115),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1327,Z5707,Z1327,Z1327⟩,⟨Z2239,Z6602,Z2239,Z2239⟩,⟨Z3427,(R Z7358 u46 46),Z3427,Z3427⟩⟩,⟨⟨(R u68 Z589 68),(R Z5027 u15 15),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u32 Z1562 32),(R (R Z5823 u109 109) u115 115),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨Z2666,(R Z6792 u64 64),Z2666,Z2666⟩,⟨Z3689,(R Z7497 u46 46),Z3689,Z3689⟩⟩,⟨⟨(R u86 Z895 86),(R (R Z5288 u109 109) u120 120),(R u86 Z895 86),(R u86 Z895 86)⟩,⟨(R u4 Z1827 4),Z6150,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2818 53),(R Z7000 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3863,(R Z7692 u28 28),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4418,(R (R (R Z7850 u46 46) u64 64) u111 111),(R u68 Z171 68)⟩,⟨Z1163,(R (R Z5546 u106 106) u115 115),Z1163,Z1163⟩,⟨(R Z2052 u48 48),(R Z6450 u28 28),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z3211,(R Z7184 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u1 Z405 1),(R Z4938 u15 15),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R u27 Z1365 27) u28 28) u59 59),(R Z5730 u109 109),(R (R (R u27 Z1365 27) u28 28) u59 59),(R (R (R u27 Z1365 27) u28 28) u59 59)⟩,⟨(R u112 Z2388 112),Z6666,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3506,(R (R Z7396 u64 64) u111 111),Z3506,Z3506⟩⟩,⟨⟨(R u14 Z654 14),(R Z5056 u15 15),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u32 Z1614 32),(R (R Z5865 u115 115) u120 120),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R (R (R Z2714 u115 115) u120 120) u124 124),Z6842,(R (R (R Z2714 u115 115) u120 120) u124 124),(R (R (R Z2714 u115 115) u120 120) u124 124)⟩,⟨Z3729,(R Z7578 u28 28),Z3729,Z3729⟩⟩,⟨⟨Z970,(R Z5332 u109 109),Z970,Z970⟩,⟨(R u68 Z1863 68),Z6210,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u57 Z2918 57),Z7046,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨Z3885,(R (R Z7719 u28 28) u46 46),Z3885,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4107 u15 15) u120 120),(R Z7764 u46 46),(R u65 Z25 65)⟩,⟨(R u53 Z1038 53),(R (R Z5374 u106 106) u109 109),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1954,(R Z6282 u111 111),Z1954,Z1954⟩,⟨(R u60 (R u57 Z2947 57) 60),Z7080,(R u60 (R u57 Z2947 57) 60),(R u60 (R u57 Z2947 57) 60)⟩⟩,⟨⟨Z281,(R Z4585 u106 106),Z281,Z281⟩,⟨(R u86 Z1209 86),(R Z5579 u115 115),(R u86 Z1209 86),(R u86 Z1209 86)⟩,⟨Z2138,(R (R Z6518 u28 28) u46 46),Z2138,Z2138⟩,⟨Z3323,(R Z7282 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R Z487 u78 78),(R Z4978 u15 15),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1485,(R (R (R Z5764 u106 106) u109 109) u120 120),Z1485,Z1485⟩,⟨(R u112 (R Z2502 u111 111) 112),Z6736,(R u112 (R Z2502 u111 111) 112),(R u112 (R Z2502 u111 111) 112)⟩,⟨Z3594,(R (R Z7441 u28 28) u111 111),Z3594,Z3594⟩⟩,⟨⟨Z745,(R Z5248 u106 106),Z745,Z745⟩,⟨Z1735,(R Z6018 u111 111),Z1735,Z1735⟩,⟨(R u117 Z2741 117),Z6910,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3784,(R Z7641 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4233 u115 115),(R Z7802 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u86 Z1108 86),(R Z5404 u120 120),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z1975,(R Z6334 u46 46),Z1975,Z1975⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7126 u28 28),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z333,(R Z4645 u109 109),Z333,Z333⟩,⟨Z1296,(R Z5675 u115 115),Z1296,Z1296⟩,⟨(R Z2213 u59 59),(R Z6556 u46 46),(R Z2213 u59 59),(R Z2213 u59 59)⟩,⟨Z3384,Z7333,Z3384,Z3384⟩⟩,⟨⟨(R u4 Z551 4),(R Z5011 u15 15),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u14 Z1519 14),(R Z5794 u109 109),(R u14 Z1519 14),(R u14 Z1519 14)⟩,⟨Z2601,(R Z6776 u111 111),Z2601,Z2601⟩,⟨Z3644,(R Z7464 u46 46),Z3644,Z3644⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5272 u106 106) u115 115),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1790,Z6106,Z1790,Z1790⟩,⟨(R u117 Z2784 117),Z6976,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3833,(R Z7674 u46 46),Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z4311,(R Z7832 u64 64),(R u4 Z158 4)⟩,⟨(R u86 Z1128 86),Z5531,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z2022,(R Z6398 u64 64),Z2022,Z2022⟩,⟨(R Z3183 u46 46),(R Z7151 u64 64),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4921 u15 15),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1331,(R (R Z5712 u106 106) u115 115),Z1331,Z1331⟩,⟨(R u60 Z2245 60),(R Z6618 u111 111),(R u60 Z2245 60),(R u60 Z2245 60)⟩,⟨Z3454,(R Z7373 u46 46),Z3454,Z3454⟩⟩,⟨⟨(R u14 Z605 14),(R (R (R Z5032 u15 15) u109 109) u120 120),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u27 Z1571 27),(R (R (R Z5828 u109 109) u115 115) u120 120),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u60 Z2671 60),(R Z6818 u28 28),(R u60 Z2671 60),(R u60 Z2671 60)⟩,⟨Z3696,(R Z7514 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u86 Z908 86),(R Z5299 u120 120),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨(R u4 Z1834 4),(R Z6158 u111 111),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2822 53),(R Z7018 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3873,(R (R Z7696 u28 28) u64 64),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4498 u120 120),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1172,(R Z5551 u109 109),Z1172,Z1172⟩,⟨(R u112 Z2058 112),Z6470,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3235 u64 64),(R Z7198 u46 46),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4943 u15 15),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1442 u91 91) u96 96) u124 124),Z5741,(R (R (R Z1442 u91 91) u96 96) u124 124),(R (R (R Z1442 u91 91) u96 96) u124 124)⟩,⟨Z2415,Z6682,Z2415,Z2415⟩,⟨Z3547,Z7409,Z3547,Z3547⟩⟩,⟨⟨(R u14 Z660 14),Z5199,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5962,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R (R Z2718 u120 120) u124 124),(R Z6847 u64 64),(R (R Z2718 u120 120) u124 124),(R (R Z2718 u120 120) u124 124)⟩,⟨Z3737,(R Z7586 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u4 Z982 4),Z5339,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u53 Z1874 53),Z6226,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R (R u57 Z2929 57) u59 59),Z7058,(R (R u57 Z2929 57) u59 59),(R (R u57 Z2929 57) u59 59)⟩,⟨(R Z4053 u15 15),(R (R Z7723 u28 28) u46 46),(R Z4053 u15 15),(R Z4053 u15 15)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4080 u15 15),(R (R (R Z7729 u28 28) u46 46) u64 64),(R u1 Z7 1)⟩,⟨(R u68 Z1004 68),(R Z5359 u120 120),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1907 117),Z6246,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u121 Z2935 121),(R Z7067 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4536 u115 115),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1178,Z5558,Z1178,Z1178⟩,⟨Z2083,(R Z6492 u64 64),Z2083,Z2083⟩,⟨Z3255,Z7228,Z3255,Z3255⟩⟩,⟨⟨(R u65 Z431 65),(R Z4950 u15 15),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1447,(R Z5748 u120 120),Z1447,Z1447⟩,⟨(R u112 Z2491 112),(R (R Z6700 u46 46) u64 64),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3566,Z7424,Z3566,Z3566⟩⟩,⟨⟨(R (R u14 Z676 14) u46 46),Z5207,(R (R u14 Z676 14) u46 46),(R (R u14 Z676 14) u46 46)⟩,⟨(R u65 Z1689 65),Z5982,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u53 Z2726 53),(R Z6874 u46 46),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3752,(R Z7604 u64 64),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4118 u15 15),(R Z7772 u46 46),(R u65 Z32 65)⟩,⟨(R u117 (R u86 Z1056 86) 117),(R Z5381 u106 106),(R u117 (R u86 Z1056 86) 117),(R u117 (R u86 Z1056 86) 117)⟩,⟨Z1963,Z6298,Z1963,Z1963⟩,⟨(R u57 Z2952 57),(R Z7103 u46 46),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4603 u115 115),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u57 Z1242 57),(R Z5653 u106 106),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2159 u46 46),(R (R Z6529 u28 28) u64 64),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3341,(R Z7296 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z493,(R (R Z4997 u15 15) u115 115),Z493,Z493⟩,⟨Z1498,(R Z5777 u106 106),Z1498,Z1498⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6742,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3615,Z7446,Z3615,Z3615⟩⟩,⟨⟨(R Z756 u111 111),Z5257,(R Z756 u111 111),(R Z756 u111 111)⟩,⟨Z1761,Z6038,Z1761,Z1761⟩,⟨(R u117 Z2747 117),Z6933,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3792,Z7646,Z3792,Z3792⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4258,(R (R Z7814 u46 46) u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u86 Z1117 86),(R Z5411 u115 115),(R u86 Z1117 86),(R u86 Z1117 86)⟩,⟨Z1986,(R Z6348 u64 64),Z1986,Z1986⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7133 u46 46),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4679 u120 120),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1314 u28 28),Z5696,(R Z1314 u28 28),(R Z1314 u28 28)⟩,⟨Z2224,(R Z6568 u64 64),Z2224,Z2224⟩,⟨Z3413,(R Z7342 u64 64),Z3413,Z3413⟩⟩,⟨⟨(R u68 Z574 68),(R (R (R Z5017 u15 15) u106 106) u120 120),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5806,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨Z2609,Z6783,Z2609,Z2609⟩,⟨Z3671,(R Z7478 u64 64),Z3671,Z3671⟩⟩,⟨⟨Z859,Z5279,Z859,Z859⟩,⟨(R Z1814 u115 115),(R Z6125 u28 28),(R Z1814 u115 115),(R Z1814 u115 115)⟩,⟨(R u117 (R u86 Z2789 86) 117),(R Z6985 u28 28),(R u117 (R u86 Z2789 86) 117),(R u117 (R u86 Z2789 86) 117)⟩,⟨Z3841,(R Z7683 u46 46),Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4392 u109 109),(R (R Z7839 u46 46) u64 64),(R u68 Z164 68)⟩,⟨Z1146,(R Z5537 u115 115),Z1146,Z1146⟩,⟨(R Z2028 u111 111),Z6422,(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨Z3200,(R Z7163 u46 46),Z3200,Z3200⟩⟩,⟨⟨(R u68 Z379 68),(R Z4928 u15 15),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1339,(R Z5720 u115 115),Z1339,Z1339⟩,⟨(R u112 Z2275 112),(R Z6638 u46 46),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3491,(R Z7384 u46 46),Z3491,Z3491⟩⟩,⟨⟨Z639,(R Z5045 u15 15),Z639,Z639⟩,⟨(R (R Z1600 u91 91) u96 96),(R Z5837 u109 109),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨(R u60 Z2677 60),(R Z6830 u28 28),(R u60 Z2677 60),(R u60 Z2677 60)⟩,⟨Z3713,(R Z7535 u46 46),Z3713,Z3713⟩⟩,⟨⟨(R u27 Z935 27),(R Z5306 u115 115),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1851 68),Z6174,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2871,(R Z7028 u111 111),Z2871,Z2871⟩,⟨Z3878,(R (R Z7704 u28 28) u64 64),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4084 u15 15) u106 106),(R Z7747 u64 64),(R u1 Z14 1)⟩,⟨(R u68 Z1012 68),Z5364,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1924,Z6258,Z1924,Z1924⟩,⟨(R u121 Z2939 121),Z7072,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4569 u106 106) u115 115),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1182,(R Z5564 u109 109),Z1182,Z1182⟩,⟨(R u57 Z2093 57),(R Z6497 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R Z3261 u111 111),(R Z7246 u28 28),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R u14 Z447 14),(R (R Z4969 u15 15) u106 106),(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1470,(R Z5755 u106 106),Z1470,Z1470⟩,⟨(R u112 Z2495 112),Z6716,(R u112 Z2495 112),(R u112 Z2495 112)⟩,⟨Z3574,(R Z7431 u111 111),Z3574,Z3574⟩⟩,⟨⟨Z733,Z5226,Z733,Z733⟩,⟨(R u65 Z1703 65),Z5994,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u53 Z2732 53),(R (R Z6882 u64 64) u111 111),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3757,(R (R Z7629 u46 46) u64 64),Z3757,Z3757⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z4206,(R Z7790 u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u117 Z1064 117),Z5388,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1968,Z6309,Z1968,Z1968⟩,⟨(R u57 Z2956 57),(R Z7117 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z322,(R Z4608 u120 120),Z322,Z322⟩,⟨(R u121 Z1268 121),Z5661,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2191,Z6533,Z2191,Z2191⟩,⟨Z3355,(R Z7303 u46 46),Z3355,Z3355⟩⟩,⟨⟨Z532,(R (R Z5002 u15 15) u106 106),Z532,Z532⟩,⟨(R u32 (R u14 Z1503 14) 32),(R (R Z5782 u106 106) u115 115),(R u32 (R u14 Z1503 14) 32),(R u32 (R u14 Z1503 14) 32)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6746,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3620,(R Z7450 u111 111),Z3620,Z3620⟩⟩,⟨⟨(R u32 (R u14 Z772 14) 32),(R Z5263 u115 115),(R u32 (R u14 Z772 14) 32),(R u32 (R u14 Z772 14) 32)⟩,⟨Z1765,(R Z6058 u28 28),Z1765,Z1765⟩,⟨(R u117 Z2752 117),Z6939,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3809,Z7650,Z3809,Z3809⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z4293 u115 115),Z7821,(R u4 Z144 4)⟩,⟨(R u86 Z1121 86),(R Z5522 u106 106),(R u86 Z1121 86),(R u86 Z1121 86)⟩,⟨Z2003,Z6366,Z2003,Z2003⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7141 u46 46),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4694 u115 115) u120 120),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1320,(R Z5701 u115 115),Z1320,Z1320⟩,⟨(R Z2236 u111 111),(R Z6588 u46 46),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3422,(R (R Z7352 u28 28) u64 64),Z3422,Z3422⟩⟩,⟨⟨(R u68 Z583 68),(R Z5023 u15 15),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1557 32),(R Z5812 u120 120),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R Z2634 u59 59),(R Z6789 u46 46),(R Z2634 u59 59),(R Z2634 u59 59)⟩,⟨Z3683,(R (R Z7487 u64 64) u111 111),Z3683,Z3683⟩⟩,⟨⟨(R Z887 u22 22),Z5284,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1818,Z6138,Z1818,Z1818⟩,⟨(R u53 Z2809 53),(R Z6990 u28 28),(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3860,(R Z7688 u28 28),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4408 u120 120),(R (R Z7843 u46 46) u111 111),(R u68 Z168 68)⟩,⟨Z1160,(R Z5542 u106 106),Z1160,Z1160⟩,⟨Z2036,(R Z6438 u111 111),Z2036,Z2036⟩,⟨Z3206,(R (R Z7171 u64 64) u111 111),Z3206,Z3206⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4933 u15 15) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u27 Z1358 27),(R Z5726 u109 109),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R Z2319 u46 46),Z6654,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3500,(R (R Z7392 u46 46) u111 111),Z3500,Z3500⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z5050 u15 15) u115 115),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z5859 u120 120),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨(R u60 Z2684 60),(R (R Z6835 u28 28) u46 46),(R u60 Z2684 60),(R u60 Z2684 60)⟩,⟨Z3725,(R Z7574 u46 46),Z3725,Z3725⟩⟩,⟨⟨(R (R Z967 u91 91) u115 115),Z5328,(R (R Z967 u91 91) u115 115),(R (R Z967 u91 91) u115 115)⟩,⟨(R u68 Z1859 68),Z6194,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R Z2883 u64 64),(R (R Z7035 u64 64) u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩,⟨Z3882,(R Z7712 u28 28),Z3882,Z3882⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4104 u15 15) u115 115),(R Z7760 u111 111),(R u65 Z21 65)⟩,⟨Z1018,Z5371,Z1018,Z1018⟩,⟨(R Z1949 u46 46),Z6274,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u121 Z2944 121),Z7077,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u86 Z264 86),(R (R Z4576 u106 106) u120 120),(R u86 Z264 86),(R u86 Z264 86)⟩,⟨(R u32 Z1200 32),Z5575,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2123 121),(R Z6510 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3317,(R Z7261 u46 46),Z3317,Z3317⟩⟩,⟨⟨(R u14 Z459 14),(R (R Z4974 u15 15) u115 115),(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1474,(R Z5760 u106 106),Z1474,Z1474⟩,⟨(R u112 Z2499 112),Z6732,(R u112 Z2499 112),(R u112 Z2499 112)⟩,⟨Z3589,(R Z7438 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z739,(R Z5231 u120 120),Z739,Z739⟩,⟨Z1726,Z6010,Z1726,Z1726⟩,⟨(R u117 Z2737 117),(R Z6898 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3778,(R Z7638 u28 28),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4215 u106 106),(R (R Z7795 u64 64) u111 111),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1104 86),(R Z5395 u109 109),(R u86 Z1104 86),(R u86 Z1104 86)⟩,⟨Z1972,Z6322,Z1972,Z1972⟩,⟨(R (R Z2998 u106 106) u124 124),(R Z7122 u28 28),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z329,(R (R Z4629 u109 109) u115 115),Z329,Z329⟩,⟨(R u121 Z1280 121),(R (R Z5668 u106 106) u120 120),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2198,Z6550,Z2198,Z2198⟩,⟨Z3375,(R Z7316 u46 46),Z3375,Z3375⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z5007 u15 15) u115 115),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u32 (R u14 Z1512 14) 32),(R Z5790 u109 109),(R u32 (R u14 Z1512 14) 32),(R u32 (R u14 Z1512 14) 32)⟩,⟨Z2582,Z6769,Z2582,Z2582⟩,⟨Z3637,Z7459,Z3637,Z3637⟩⟩,⟨⟨Z811,(R Z5268 u106 106),Z811,Z811⟩,⟨Z1787,(R Z6090 u111 111),Z1787,Z1787⟩,⟨(R u53 Z2758 53),(R Z6967 u46 46),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3828,(R Z7663 u46 46),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z4305,(R (R Z7829 u46 46) u64 64),(R u4 Z155 4)⟩,⟨(R u86 Z1125 86),(R Z5527 u115 115),(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z2010,(R Z6386 u46 46),Z2010,Z2010⟩,⟨(R Z3180 u64 64),Z7147,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4713 u120 120),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1328,(R Z5708 u106 106),Z1328,Z1328⟩,⟨(R Z2240 u111 111),Z6606,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3428,(R Z7361 u64 64),Z3428,Z3428⟩⟩,⟨⟨(R u68 Z590 68),(R Z5028 u15 15),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u27 Z1564 27),(R (R Z5824 u109 109) u120 120),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2667,(R Z6795 u28 28),Z2667,Z2667⟩,⟨Z3690,(R Z7501 u28 28),Z3690,Z3690⟩⟩,⟨⟨(R u86 Z897 86),(R Z5290 u109 109),(R u86 Z897 86),(R u86 Z897 86)⟩,⟨(R u4 Z1828 4),(R Z6154 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2819 53),(R Z7005 u46 46),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3864,(R (R Z7693 u28 28) u46 46),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4420,(R (R Z7851 u46 46) u64 64),(R u68 Z172 68)⟩,⟨Z1164,(R (R Z5547 u106 106) u120 120),Z1164,Z1164⟩,⟨Z2053,Z6454,Z2053,Z2053⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z7187 u64 64),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4940 u15 15),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u27 Z1366 27) u28 28) u59 59),(R Z5731 u109 109),(R (R (R u27 Z1366 27) u28 28) u59 59),(R (R (R u27 Z1366 27) u28 28) u59 59)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),(R Z6670 u64 64),(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3539,(R Z7397 u64 64),Z3539,Z3539⟩⟩,⟨⟨(R u14 Z655 14),Z5194,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u32 Z1620 32),(R Z5871 u120 120),(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨(R (R Z2715 u115 115) u120 120),(R Z6844 u46 46),(R (R Z2715 u115 115) u120 120),(R (R Z2715 u115 115) u120 120)⟩,⟨Z3730,(R Z7579 u28 28),Z3730,Z3730⟩⟩,⟨⟨(R u4 Z973 4),(R Z5335 u115 115),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z6214,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u57 Z2926 57),(R Z7049 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨Z3886,(R (R Z7720 u28 28) u111 111),Z3886,Z3886⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4108 u15 15) u120 120),(R (R Z7765 u46 46) u64 64),(R u65 Z28 65)⟩,⟨(R u53 Z1039 53),(R Z5376 u106 106),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1955,Z6286,Z1955,Z1955⟩,⟨(R u60 (R u57 Z2948 57) 60),(R Z7081 u64 64),(R u60 (R u57 Z2948 57) 60),(R u60 (R u57 Z2948 57) 60)⟩⟩,⟨⟨Z291,(R Z4586 u106 106),Z291,Z291⟩,⟨(R u86 Z1211 86),(R Z5580 u115 115),(R u86 Z1211 86),(R u86 Z1211 86)⟩,⟨Z2140,(R (R Z6519 u28 28) u46 46),Z2140,Z2140⟩,⟨Z3327,(R Z7286 u64 64),Z3327,Z3327⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R (R Z4992 u15 15) u106 106),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1487,(R (R Z5766 u106 106) u109 109),Z1487,Z1487⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6737 u28 28),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3595,(R Z7442 u28 28),Z3595,Z3595⟩⟩,⟨⟨Z748,Z5249,Z748,Z748⟩,⟨Z1736,Z6022,Z1736,Z1736⟩,⟨(R u117 Z2742 117),(R Z6916 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3786,(R (R Z7642 u28 28) u64 64),Z3786,Z3786⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4234 u115 115),Z7803,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u86 Z1110 86),Z5406,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z1976,(R Z6336 u46 46),Z1976,Z1976⟩,⟨(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R Z7127 u28 28) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64),(R (R u60 (R (R Z3074 u28 28) u59 59) 60) u64 64)⟩⟩,⟨⟨Z334,(R Z4647 u109 109),Z334,Z334⟩,⟨Z1305,(R (R Z5683 u109 109) u120 120),Z1305,Z1305⟩,⟨(R Z2215 u59 59),(R Z6558 u111 111),(R Z2215 u59 59),(R Z2215 u59 59)⟩,⟨Z3385,Z7334,Z3385,Z3385⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5012 u15 15) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u86 Z1531 86),(R Z5795 u109 109),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2602,Z6777,Z2602,Z2602⟩,⟨Z3645,Z7466,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5273 u106 106) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1792,Z6110,Z1792,Z1792⟩,⟨(R u117 Z2785 117),(R Z6978 u46 46),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3835,(R Z7677 u64 64),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z4376,(R Z7834 u111 111),(R u68 Z160 68)⟩,⟨Z1129,(R Z5532 u106 106),Z1129,Z1129⟩,⟨(R Z2024 u111 111),Z6402,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨Z3196,(R Z7155 u111 111),Z3196,Z3196⟩⟩,⟨⟨(R u68 Z372 68),(R Z4923 u15 15),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1335,(R (R Z5713 u106 106) u120 120),Z1335,Z1335⟩,⟨(R u60 Z2256 60),Z6622,(R u60 Z2256 60),(R u60 Z2256 60)⟩,⟨Z3456,(R Z7379 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R u14 Z607 14),(R (R Z5034 u15 15) u109 109),(R u14 Z607 14),(R u14 Z607 14)⟩,⟨Z1593,(R (R Z5830 u109 109) u115 115),Z1593,Z1593⟩,⟨Z2672,Z6819,Z2672,Z2672⟩,⟨Z3707,(R (R Z7518 u28 28) u46 46),Z3707,Z3707⟩⟩,⟨⟨Z914,Z5301,Z914,Z914⟩,⟨(R u4 Z1836 4),Z6162,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2846 117),(R Z7021 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3874,(R Z7699 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4506,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1174,Z5553,Z1174,Z1174⟩,⟨(R u112 Z2061 112),(R Z6478 u46 46),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R Z3237 u59 59),Z7200,(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4944 u15 15) u109 109),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),Z5742,(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨Z2418,(R Z6686 u64 64),Z2418,Z2418⟩,⟨Z3548,(R Z7412 u28 28),Z3548,Z3548⟩⟩,⟨⟨(R u14 Z663 14),(R Z5200 u109 109),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R (R u32 (R Z1631 u28 28) 32) u64 64),Z5966,(R (R u32 (R Z1631 u28 28) 32) u64 64),(R (R u32 (R Z1631 u28 28) 32) u64 64)⟩,⟨(R u53 Z2721 53),(R Z6852 u46 46),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3738,(R (R Z7587 u28 28) u64 64),Z3738,Z3738⟩⟩,⟨⟨(R u4 Z986 4),Z5352,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u53 Z1879 53),(R Z6230 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u121 Z2930 121),Z7062,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z4056 u15 15),(R Z7725 u28 28),(R Z4056 u15 15),(R Z4056 u15 15)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33630 ok33630)
