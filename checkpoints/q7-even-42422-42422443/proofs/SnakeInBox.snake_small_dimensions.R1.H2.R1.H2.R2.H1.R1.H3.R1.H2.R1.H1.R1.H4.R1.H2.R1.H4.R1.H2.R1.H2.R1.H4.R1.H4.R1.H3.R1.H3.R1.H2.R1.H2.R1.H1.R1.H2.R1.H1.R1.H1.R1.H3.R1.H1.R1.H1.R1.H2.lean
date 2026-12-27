import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s34238 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3482023) (lf 103364428627994) (lf 90117)) (node (lf 10805829785) (lf 1144013272002838580) (lf 140752388227152) (lf 10805829785)) (node (lf 12249124497688531386380) (lf 963872580610670650) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 17248936113) (lf 124808529952848) (lf 17248936113) (lf 17248936113))) (node (node (lf 1384593) (lf 117656670355500) (lf 7305658340891777351716) (lf 1384593)) (node (lf 3959808043) (lf 1008905279020367916) (lf 3959808043) (lf 3959808043)) (node (lf 12617969311018801217558) (lf 8265123247394833252438) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 1007675) (lf 120959030886412) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 117656804573238) (lf 122060555993126) (lf 12013707411)) (node (lf 9002857885867424645268) (lf 102259816349742) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 140202833862815) (lf 1022407285298987028) (lf 140202833862815) (lf 140202833862815)) (node (lf 3178773) (lf 972855591817641998) (lf 3178773) (lf 3178773))) (node (node (lf 102815008776339) (lf 1026940570734198874) (lf 122059750867024) (lf 102815008776339)) (node (lf 6778593349) (lf 8043744285419708792884) (lf 6778593349) (lf 6778593349)) (node (lf 108203214782563847118798918) (lf 124805576458276) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3227973) (lf 5903651740395191353366) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1597573) (lf 3506557) (lf 122060555894810) (lf 1597573)) (node (lf 8338730055520019054755) (lf 1135009371282964538) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898132620) (lf 8412724206189379584058) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 974947) (lf 138003609075782) (lf 974947) (lf 974947))) (node (node (lf 10403045515) (lf 98964972404782) (lf 122058408493092) (lf 10403045515)) (node (lf 11142049619144025096206) (lf 1035930175722176556) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 999917328870719638) (lf 8486529214475047567450) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9445872513900345000124) (lf 7674512145478718750734) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1237015) (lf 963872580610506757) (lf 122058542809136) (lf 1237015)) (node (lf 1531963) (lf 123151745400878) (lf 1531963) (lf 1531963)) (node (lf 1585320401054597152) (lf 1022418280549646358) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3178785) (lf 6051225691885624573972) (lf 3178785) (lf 3178785))) (node (node (lf 14832328845) (lf 1135032458745249797) (lf 122059079794758) (lf 14832328845)) (node (lf 98531217821735768226848774) (lf 9372080995515052818484) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 892971) (lf 140752723427366) (lf 892971) (lf 892971)) (node (lf 3178833) (lf 990888685111476246) (lf 3178833) (lf 3178833)))) (node (node (node (lf 565253) (lf 10603560967) (lf 1153018272367902752) (lf 565253)) (node (lf 30239724216359) (lf 139648580960334) (lf 30239724216359) (lf 30239724216359)) (node (lf 15101206729) (lf 9298122895628379537484) (lf 15101206729) (lf 15101206729)) (node (lf 1126034062429536434) (lf 16846143708) (lf 1126034062429536434) (lf 1126034062429536434))) (node (node (lf 79174434898054) (lf 126452897726510) (lf 140748495061028) (lf 79174434898054)) (node (lf 3691405331) (lf 981902372551442476) (lf 3691405331) (lf 3691405331)) (node (lf 1794139) (lf 15235252347) (lf 1794139) (lf 1794139)) (node (lf 17249067233) (lf 6789122473134578204686) (lf 17249067233) (lf 17249067233))) (node (node (lf 5972893719) (lf 1008918475777507404) (lf 120958091067440) (lf 5972893719)) (node (lf 9224227824150619963546) (lf 1144037459110920238) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 141302345474209) (lf 1022435873004388378) (lf 141302345474209) (lf 141302345474209)) (node (lf 3457325) (lf 7231862348601457147924) (lf 3457325) (lf 3457325))) (node (node (lf 990895282450497676) (lf 98966650126380) (lf 891820485338775620) (lf 990895282450497676)) (node (lf 5973352521) (lf 125351037091894) (lf 5973352521) (lf 5973352521)) (node (lf 1958091) (lf 103366441852984) (lf 1958091) (lf 1958091)) (node (lf 3342681) (lf 999907978994302998) (lf 3342681) (lf 3342681)))) (node (node (node (lf 335889) (lf 126454441230341) (lf 990899680899006496) (lf 335889)) (node (lf 7046766631) (lf 1144039660281905252) (lf 7046766631) (lf 7046766631)) (node (lf 7852466245) (lf 1026938369496236110) (lf 7852466245) (lf 7852466245)) (node (lf 8523800631) (lf 999881590043754508) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456911) (lf 1026919680147488820) (lf 103365233934374) (lf 11879456911)) (node (lf 103916265447603) (lf 1135033558256893996) (lf 103916265447603) (lf 103916265447603)) (node (lf 9224371956382669815962) (lf 1022431474018287628) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3211529) (lf 104466222268430) (lf 3211529) (lf 3211529))) (node (node (lf 14564139161) (lf 138546787237893) (lf 120958627938360) (lf 14564139161)) (node (lf 21475295280) (lf 8264979113515059462196) (lf 21475295280) (lf 21475295280)) (node (lf 1859747) (lf 124809335013408) (lf 1859747) (lf 1859747)) (node (lf 3178809) (lf 140750106034196) (lf 3178809) (lf 3178809))) (node (node (lf 122606218076303) (lf 10603839534) (lf 990910678565584966) (lf 122606218076303)) (node (lf 6107521035) (lf 1135030259721961526) (lf 6107521035) (lf 6107521035)) (node (lf 2072813) (lf 114361826566224) (lf 2072813) (lf 2072813)) (node (lf 3506533) (lf 1153009475872096282) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 286727) (lf 3473779) (lf 120959031001114) (lf 286727)) (node (lf 1008894837821472912) (lf 119857371365430) (lf 140752254074968) (lf 1008894837821472912)) (node (lf 114912724082829) (lf 1135009369000886330) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906513073) (lf 1022425980218163268) (lf 15906513073) (lf 15906513073))) (node (node (lf 1646761) (lf 123151745122311) (lf 846773497975144484) (lf 1646761)) (node (lf 12550758539) (lf 5234933804) (lf 12550758539) (lf 12550758539)) (node (lf 119311441748119) (lf 9298167937122211463254) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056379) (lf 990899679556829196) (lf 2056379) (lf 2056379))) (node (node (lf 14161207443) (lf 125353251864630) (lf 828759095439196208) (lf 14161207443)) (node (lf 30239992635415) (lf 1026922976333217838) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202699579551) (lf 124807187431444) (lf 140202699579551) (lf 140202699579551)) (node (lf 3293461) (lf 122055320993806) (lf 3293461) (lf 3293461))) (node (node (lf 120409073901723) (lf 1135026961187028997) (lf 140751985410136) (lf 120409073901723)) (node (lf 125907840344261) (lf 8265123228703135580212) (lf 125907840344261) (lf 125907840344261)) (node (lf 130857387704518) (lf 103365233893414) (lf 130857387704518) (lf 130857387704518)) (node (lf 3211591) (lf 6789122477532624715798) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1597575) (lf 3408255) (lf 990882088712699936) (lf 1597575)) (node (lf 55528894341157) (lf 981896879556739148) (lf 55528894341157) (lf 55528894341157)) (node (lf 12322920481182758551622) (lf 8486529196882861523002) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 811059) (lf 124809335406672) (lf 811059) (lf 811059))) (node (node (lf 1155085) (lf 102263641554990) (lf 122058542710820) (lf 1155085)) (node (lf 1450033) (lf 981896874993221676) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 9371981937213971415130) (lf 53332287348809) (lf 53332287348809)) (node (lf 1720444884832141422) (lf 5903633721598635327502) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 10256777044238889312262) (lf 1008908577555300357) (lf 7969885249331675054128) (lf 10256777044238889312262)) (node (lf 1414197357163397146) (lf 139646433083438) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 123710025212065) (lf 1022425977131155478) (lf 123710025212065) (lf 123710025212065)) (node (lf 3359011) (lf 846761402273316884) (lf 3359011) (lf 3359011))) (node (node (lf 14832378005) (lf 1144039658134208519) (lf 140751448555600) (lf 14832378005)) (node (lf 1035937878814244998) (lf 1035930175722176566) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 909355) (lf 138001327194160) (lf 909355) (lf 909355)) (node (lf 3293521) (lf 104466222333974) (lf 3293521) (lf 3293521)))) (node (node (node (lf 1613957) (lf 98966650806324) (lf 990893083829141536) (lf 1613957)) (node (lf 88858040197222780681601030) (lf 1144031963700510806) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 712787) (lf 9298140910026889052236) (lf 712787) (lf 712787)) (node (lf 8389566517) (lf 17181925598) (lf 8389566517) (lf 8389566517))) (node (node (lf 1140973581) (lf 138547525812270) (lf 7969786164642314584102) (lf 1140973581)) (node (lf 12148170899) (lf 1144031961552699436) (lf 12148170899) (lf 12148170899)) (node (lf 12765696388194831515674) (lf 1022399588180606988) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249050849) (lf 1153009475066789902) (lf 17249050849) (lf 17249050849))) (node (node (lf 3825475609) (lf 1026932874287022156) (lf 140749300367408) (lf 3825475609)) (node (lf 139100906021045) (lf 1144040757645852718) (lf 139100906021045) (lf 139100906021045)) (node (lf 141302345375905) (lf 124804905369626) (lf 141302345375905) (lf 141302345375905)) (node (lf 3440943) (lf 846773496901402644) (lf 3440943) (lf 3440943))) (node (node (lf 105014166282395) (lf 10603839532) (lf 999913479639531588) (lf 105014166282395)) (node (lf 14027399367) (lf 981902372551442486) (lf 14027399367) (lf 14027399367)) (node (lf 2056395) (lf 1022425979412856888) (lf 2056395) (lf 2056395)) (node (lf 3473755) (lf 1153035863883120662) (lf 3473755) (lf 3473755)))) (node (node (node (lf 598057) (lf 139648581017726) (lf 1153030366995988512) (lf 598057)) (node (lf 3825606697) (lf 3624255532) (lf 3825606697) (lf 3825606697)) (node (lf 1531287650886631492) (lf 1026940568519524430) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 17248985305) (lf 7674566187574735667212) (lf 17248985305) (lf 17248985305))) (node (node (lf 14026940557) (lf 1135006070465789957) (lf 122058542727206) (lf 14026940557)) (node (lf 103915996995733) (lf 98961281417262) (lf 103915996995733) (lf 103915996995733)) (node (lf 14832853197) (lf 138003608600588) (lf 14832853197) (lf 14832853197)) (node (lf 3326217) (lf 120959030902798) (lf 3326217) (lf 3326217))) (node (node (lf 1270064576834265106) (lf 139646433083399) (lf 107764891746372) (lf 1270064576834265106)) (node (lf 4765294659) (lf 918833285265195060) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 140752723378208) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3391803) (lf 990899680093700116) (lf 3391803) (lf 3391803))) (node (node (lf 122608365592727) (lf 125354929586222) (lf 122060556255302) (lf 122608365592727)) (node (lf 14698504387) (lf 1144039658134208566) (lf 14698504387) (lf 14698504387)) (node (lf 16980484301) (lf 14765490275) (lf 16980484301) (lf 16980484301)) (node (lf 3457383) (lf 6494001596149522546714) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 548875) (lf 3449251) (lf 882790196339834906) (lf 548875)) (node (lf 3422871587) (lf 139648580960310) (lf 17181688028) (lf 3422871587)) (node (lf 114912724033677) (lf 8486466146488078221370) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857723101360) (lf 124809469526084) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 1812045835) (lf 126452763508780) (lf 792723701350400036) (lf 1812045835)) (node (lf 59926403915789) (lf 125351036895276) (lf 59926403915789) (lf 59926403915789)) (node (lf 122609976631495) (lf 9371972927815693402198) (lf 122609976631495) (lf 122609976631495)) (node (lf 208915598884980) (lf 1153035863212032012) (lf 208915598884980) (lf 208915598884980))) (node (node (lf 1220629) (lf 138547391594550) (lf 891816092124102704) (lf 1220629)) (node (lf 3825655861) (lf 112155421147182) (lf 3825655861) (lf 3825655861)) (node (lf 1144037465621479582) (lf 1022435872601735188) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3227927) (lf 6051207677487115059220) (lf 3227927) (lf 3227927))) (node (node (lf 10805797013) (lf 1026943867054456839) (lf 14899708008) (lf 10805797013)) (node (lf 1026932878448541828) (lf 9371927873127721943092) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 57731273498697) (lf 1022425978204897318) (lf 57731273498697) (lf 57731273498697)) (node (lf 3342663) (lf 1153009475603660822) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1335443) (lf 3539327) (lf 999890387479085088) (lf 1335443)) (node (lf 125906229469349) (lf 1135019266887614540) (lf 125906229469349) (lf 125906229469349)) (node (lf 53331750412361) (lf 9372080998813587701818) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007267) (lf 140751447810128) (lf 2007267) (lf 2007267))) (node (node (lf 13758472331) (lf 117656670355502) (lf 7969885242734605287460) (lf 13758472331)) (node (lf 11879645328) (lf 1135019264605519916) (lf 11879645328) (lf 11879645328)) (node (lf 12691792317210438467608) (lf 9298194964217533874272) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 1720444884832141422) (lf 7305586271203111387150) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 7895918115861830975622) (lf 1035930177802911802) (lf 999913478297354288) (lf 7895918115861830975622)) (node (lf 105016045559963) (lf 1144031961552699438) (lf 105016045559963) (lf 105016045559963)) (node (lf 141302345490641) (lf 138003608682518) (lf 141302345490641) (lf 141302345490641)) (node (lf 3309861) (lf 846764700808249364) (lf 3309861) (lf 3309861))) (node (node (lf 12684796045) (lf 1135033558995271782) (lf 14899970238) (lf 12684796045)) (node (lf 1646665) (lf 963882476215304246) (lf 1646665) (lf 1646665)) (node (lf 109412288176133264657432618) (lf 1022431476434206768) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473749) (lf 122058408378390) (lf 3473749) (lf 3473749)))) (node (node (node (lf 319495) (lf 112160789856263) (lf 120958896832544) (lf 319495)) (node (lf 1035920284480454790) (lf 1135026963469008986) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430134467) (lf 9298167931624653324364) (lf 14430134467) (lf 14430134467)) (node (lf 2072821) (lf 846754804666581004) (lf 2072821) (lf 2072821))) (node (node (lf 2214731789) (lf 918833289090400308) (lf 1153018272770555942) (lf 2214731789)) (node (lf 1482805) (lf 1135026961187029036) (lf 1482805) (lf 1482805)) (node (lf 121510733439179) (lf 1022408384273760268) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227907) (lf 999890386271125518) (lf 3227907) (lf 3227907))) (node (node (lf 10805780631) (lf 1144026463994478599) (lf 140750106329144) (lf 10805780631)) (node (lf 140200551866527) (lf 1008905279020384308) (lf 140200551866527) (lf 140200551866527)) (node (lf 9445746396616225063072) (lf 1022418281220735008) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3391797) (lf 7305739396888977145876) (lf 3391797) (lf 3391797))) (node (node (lf 122606352326807) (lf 125354929586220) (lf 1153040265016705092) (lf 122606352326807)) (node (lf 14564335817) (lf 1144031961552699446) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 124806918635576) (lf 1941613) (lf 1941613)) (node (lf 3375457) (lf 120956346236950) (lf 3375457) (lf 3375457)))) (node (node (node (lf 1253511) (lf 8925921324) (lf 1153040262600785952) (lf 1253511)) (node (lf 11879653543) (lf 117653515911212) (lf 11879653543) (lf 11879653543)) (node (lf 1531287650483863572) (lf 1026943867054456910) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 17181868248) (lf 846773496364531724) (lf 17181868248) (lf 17181868248))) (node (node (lf 7674638256168252850316) (lf 1144013270325116980) (lf 1153029267886997542) (lf 7674638256168252850316)) (node (lf 134702591025317) (lf 1144013269854748718) (lf 134702591025317) (lf 134702591025317)) (node (lf 16980386013) (lf 124807321600014) (lf 16980386013) (lf 16980386013)) (node (lf 3260685) (lf 1153029266276384782) (lf 3260685) (lf 3260685))) (node (node (lf 10671579275) (lf 1026938371845161046) (lf 14765506748) (lf 10671579275)) (node (lf 13624729795) (lf 8486421107193269551156) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260036) (lf 103365099675684) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3522875) (lf 999913476418306068) (lf 3522875) (lf 3522875))) (node (node (lf 8191210140627843104918) (lf 98966650142772) (lf 140752388145222) (lf 8191210140627843104918)) (node (lf 44535388921925) (lf 918836583800078394) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449927727) (lf 16846143676) (lf 7449927727) (lf 7449927727)) (node (lf 3260777) (lf 846773497304055834) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391869) (lf 990906277566218266) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 981886983952089146) (lf 12013838499) (lf 12013838499)) (node (lf 130306960629901) (lf 8412697184591615311930) (lf 130306960629901) (lf 130306960629901)) (node (lf 974965) (lf 1022431477910601798) (lf 974965) (lf 974965))) (node (node (lf 9597722763) (lf 139646432804869) (lf 990893084097576996) (lf 9597722763)) (node (lf 11068532859376786292748) (lf 963872580610506796) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 999917878962176198) (lf 8412724223781565628506) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 141304224522429) (lf 140752387670028) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 10268876947) (lf 918836583665713157) (lf 122058408591408) (lf 10268876947)) (node (lf 11511025036863824265240) (lf 1135019264605519918) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 53332287299617) (lf 124804502716436) (lf 53332287299617) (lf 53332287299617)) (node (lf 3195163) (lf 7969669061156398088212) (lf 3195163) (lf 3195163))) (node (node (lf 10403094669) (lf 1144037459110920197) (lf 120959433949252) (lf 10403094669)) (node (lf 56630687948871) (lf 8486529193584326639668) (lf 56630687948871) (lf 56630687948871)) (node (lf 1621353596925313064) (lf 124809335062566) (lf 1621353596925313064) (lf 1621353596925313064)) (node (lf 3359055) (lf 990883187553255446) (lf 3359055) (lf 3359055)))) (node (node (node (lf 1089541) (lf 119855827861509) (lf 7674638256163890004000) (lf 1089541)) (node (lf 1026919682161262724) (lf 123155906297934) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12396644407632368042000) (lf 1144026463994495052) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2056371) (lf 138003609223256) (lf 2056371) (lf 2056371))) (node (node (lf 9961593089371192508422) (lf 125353251864622) (lf 122060555976740) (lf 9961593089371192508422)) (node (lf 3557187619) (lf 123151745400876) (lf 3557187619) (lf 3557187619)) (node (lf 14564384921) (lf 9371981942711529554020) (lf 14564384921) (lf 14564384921)) (node (lf 1148555359906676926) (lf 1153003977508569102) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1253401) (lf 1144016568994218042) (lf 999917876343930928) (lf 1253401)) (node (lf 105015911211163) (lf 1144034160575987758) (lf 105015911211163) (lf 105015911211163)) (node (lf 141302345474265) (lf 103364428587034) (lf 141302345474265) (lf 141302345474265)) (node (lf 3309863) (lf 999887088138846228) (lf 3309863) (lf 3309863))) (node (node (lf 846764701211852940) (lf 1144052852743716988) (lf 17181687998) (lf 846764701211852940)) (node (lf 7047028807) (lf 1144026463994478646) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 140749300326448) (lf 1941707) (lf 1941707)) (node (lf 3473751) (lf 999906879482658838) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1368199) (lf 119857371734106) (lf 120959031050272) (lf 1368199)) (node (lf 1384489) (lf 1135030262003892320) (lf 1384489) (lf 1384489)) (node (lf 981902380672499858) (lf 9371972922318135263308) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16980549813) (lf 5903624713299868942348) (lf 16980549813) (lf 16980549813))) (node (node (lf 5436088337) (lf 1008905279020367877) (lf 828753597881057318) (lf 5436088337)) (node (lf 11363716797751741530148) (lf 1144037459110920236) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 9224371956933029675210) (lf 124807187365900) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 990888684574605326) (lf 3514795) (lf 3514795))) (node (node (lf 12416393365) (lf 119855827861582) (lf 999907981276004408) (lf 12416393365)) (node (lf 139650796044446) (lf 1144013269854765108) (lf 139650796044446) (lf 139650796044446)) (node (lf 811043) (lf 1022424878290599968) (lf 811043) (lf 811043)) (node (lf 3522869) (lf 972880883537870868) (lf 3522869) (lf 3522869))) (node (node (lf 87421577519247) (lf 98966650126382) (lf 140752388128836) (lf 87421577519247)) (node (lf 6107537483) (lf 1135026961187029046) (lf 6107537483) (lf 6107537483)) (node (lf 8389501005) (lf 16845881532) (lf 8389501005) (lf 8389501005)) (node (lf 3514795) (lf 6051252716781923729434) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1253509) (lf 112159112134700) (lf 140752387833888) (lf 1253509)) (node (lf 12416589993) (lf 138546786975788) (lf 12416589993) (lf 12416589993)) (node (lf 65426915254343) (lf 1144039658134208590) (lf 65426915254343) (lf 65426915254343)) (node (lf 17181638840) (lf 104466222252044) (lf 17181638840) (lf 17181638840))) (node (node (lf 3422724115) (lf 102263641554998) (lf 999913477626265638) (lf 3422724115)) (node (lf 9002857885867424759972) (lf 123151745204270) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202833862875) (lf 138003608616974) (lf 140202833862875) (lf 140202833862875)) (node (lf 3244303) (lf 936826794798612494) (lf 3244303) (lf 3244303))) (node (node (lf 14698111123) (lf 1135024762902249558) (lf 120959433932868) (lf 14698111123)) (node (lf 1613893) (lf 1008905279020580916) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1022425978070679588) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522881) (lf 122060555845652) (lf 3522881) (lf 3522881))) (node (node (lf 1318945) (lf 1008905283181477940) (lf 122060556337232) (lf 1318945)) (node (lf 44535388872717) (lf 8412634134196832010298) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958119) (lf 17181728956) (lf 1958119) (lf 1958119)) (node (lf 3391851) (lf 999900282681229338) (lf 3391851) (lf 3391851)))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 140750106083354) (lf 548869)) (node (lf 10805829777) (lf 102265185058870) (lf 140751447851088) (lf 10805829777)) (node (lf 12249124496039062568972) (lf 981886979388588090) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040730801) (lf 124809066823768) (lf 16040730801) (lf 16040730801))) (node (node (lf 1646737) (lf 119855693643820) (lf 7674593222366639472676) (lf 1646737)) (node (lf 3959775267) (lf 1135006070465789996) (lf 3959775267) (lf 3959775267)) (node (lf 12618104419557713788950) (lf 8486484176279750525014) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2072827) (lf 122058542514188) (lf 2072827) (lf 2072827))) (node (node (lf 14161191059) (lf 119852807667717) (lf 140752253665318) (lf 14161191059)) (node (lf 31339772796967) (lf 963872580610506798) (lf 31339772796967) (lf 31339772796967)) (node (lf 140202699612375) (lf 1022408384810631188) (lf 140202699612375) (lf 140202699612375)) (node (lf 3195157) (lf 1153040261392826382) (lf 3195157) (lf 3195157))) (node (node (lf 120407194820755) (lf 1026940570868416602) (lf 140751448539216) (lf 120407194820755)) (node (lf 6778626117) (lf 8412679166894570913844) (lf 6778626117) (lf 6778626117)) (node (lf 108203214782563847118798886) (lf 140752723410980) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293509) (lf 855768601662275606) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1138823) (lf 3539325) (lf 140752253567002) (lf 1138823)) (node (lf 1351717) (lf 1144016570537721914) (lf 1351717) (lf 1351717)) (node (lf 8707854107422429315212) (lf 8486511182484352008250) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 974931) (lf 124807858159686) (lf 974931) (lf 974931))) (node (node (lf 11476787339) (lf 8925921326) (lf 103365099716644) (lf 11476787339)) (node (lf 11142328842871013457958) (lf 1144016568389681196) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 1777753) (lf 9298185953719744233562) (lf 1777753) (lf 1777753)) (node (lf 9445872513899808129212) (lf 990873291411587086) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 10256632912558071889926) (lf 963872583899070522) (lf 140750240481328) (lf 10256632912558071889926)) (node (lf 32439015923739) (lf 125351037091886) (lf 32439015923739) (lf 32439015923739)) (node (lf 1585320401054597152) (lf 103364160151574) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3211553) (lf 6125012668180596998164) (lf 3211553) (lf 3211553))) (node (node (lf 14832607387) (lf 1135032459349426276) (lf 140750777466950) (lf 14832607387)) (node (lf 127008023060679) (lf 918836583665713206) (lf 127008023060679) (lf 127008023060679)) (node (lf 909411) (lf 1022418282294476848) (lf 909411) (lf 909411)) (node (lf 3211601) (lf 999895884366217238) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155205) (lf 10604306476) (lf 7305739403486046912544) (lf 1155205)) (node (lf 56628003282983) (lf 981902377114878038) (lf 56628003282983) (lf 56628003282983)) (node (lf 15101206673) (lf 9371909871923351961676) (lf 15101206673) (lf 15101206673)) (node (lf 2007157) (lf 15235514472) (lf 2007157) (lf 2007157))) (node (node (lf 86871083442310) (lf 138546786975749) (lf 6789194543922755797030) (lf 86871083442310)) (node (lf 3959840787) (lf 1008923970718318636) (lf 3959840787) (lf 3959840787)) (node (lf 1558312547387064394) (lf 124809066274904) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 17249067233) (lf 7674566188674247294990) (lf 17249067233) (lf 17249067233))) (node (node (lf 2214797333) (lf 1026932871938015237) (lf 140752253747248) (lf 2214797333)) (node (lf 9224218816401005428890) (lf 1135032458745249838) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 141302345441489) (lf 124809334964250) (lf 141302345441489) (lf 141302345441489)) (node (lf 3522861) (lf 990882087907393556) (lf 3522861) (lf 3522861))) (node (node (lf 990895282853150860) (lf 10603642924) (lf 1153030369411907652) (lf 990895282853150860)) (node (lf 7047094345) (lf 126450682937398) (lf 7047094345) (lf 7047094345)) (node (lf 1958059) (lf 124807187726392) (lf 1958059) (lf 1958059)) (node (lf 3359067) (lf 1153030366324899862) (lf 3359067) (lf 3359067)))) (node (node (node (lf 598033) (lf 126454441500774) (lf 1153029267484344352) (lf 598033)) (node (lf 3288670245) (lf 1135033560538775654) (lf 3288670245) (lf 3288670245)) (node (lf 5973254165) (lf 1135024762163740750) (lf 5973254165) (lf 5973254165)) (node (lf 7986798679) (lf 7674539165976971395084) (lf 7986798679) (lf 7986798679))) (node (node (lf 14026940559) (lf 1035926877187244037) (lf 140750106181670) (lf 14026940559)) (node (lf 101716973740197) (lf 1144040757645852716) (lf 101716973740197) (lf 101716973740197)) (node (lf 123709890977997) (lf 1022435872064864268) (lf 123709890977997) (lf 123709890977997)) (node (lf 3227913) (lf 120958896685070) (lf 3227913) (lf 3227913))) (node (node (lf 1269787) (lf 138547391594574) (lf 140752253812792) (lf 1269787)) (node (lf 21475295264) (lf 8486340042399976734772) (lf 21475295264) (lf 21475295264)) (node (lf 1876069) (lf 124809469231136) (lf 1876069) (lf 1876069)) (node (lf 3277113) (lf 120959030951956) (lf 3277113) (lf 3277113))) (node (node (lf 122608365592731) (lf 117658348077102) (lf 999917877820325958) (lf 122608365592731)) (node (lf 13758980291) (lf 1144037459110920246) (lf 13758980291) (lf 13758980291)) (node (lf 1941709) (lf 124808529936464) (lf 1941709) (lf 1941709)) (node (lf 3539301) (lf 7674584209669826576410) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 548871) (lf 3506547) (lf 122058542628890) (lf 548871)) (node (lf 2617548835) (lf 123155906297910) (lf 122060287049816) (lf 2617548835)) (node (lf 121509793849541) (lf 1144016568389845050) (lf 121509793849541) (lf 121509793849541)) (node (lf 17248690353) (lf 1022431477776384068) (lf 17248690353) (lf 17248690353))) (node (node (lf 7379454317793767374980) (lf 125353251864620) (lf 7231916400593078714404) (lf 7379454317793767374980)) (node (lf 102266058326154) (lf 117653515976748) (lf 102266058326154) (lf 102266058326154)) (node (lf 122610110881991) (lf 9371954913417183887446) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072701) (lf 1153029266142167052) (lf 2072701) (lf 2072701))) (node (node (lf 12013756563) (lf 126452763508790) (lf 1153022671488221232) (lf 12013756563)) (node (lf 11437512781245968695334) (lf 1035930175722176558) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1144037465621479638) (lf 124807321649172) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3326229) (lf 140752387686414) (lf 3326229) (lf 3326229))) (node (node (lf 120409073868947) (lf 1135026961791287386) (lf 14899970236) (lf 120409073868947)) (node (lf 918844288368394372) (lf 8412697181293080428596) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 130857387704486) (lf 124807187578918) (lf 130857387704486) (lf 130857387704486)) (node (lf 3227975) (lf 7969714098252183502870) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1204363) (lf 3441023) (lf 738678306798600224) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 1008918477321011276) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12322920481182758551566) (lf 9371972912422530613306) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 679987) (lf 124809469624400) (lf 679987) (lf 679987))) (node (node (lf 9887652990688889487364) (lf 112159112134702) (lf 140750240383012) (lf 9887652990688889487364)) (node (lf 26941189365801) (lf 1008918473160097836) (lf 26941189365801) (lf 26941189365801)) (node (lf 53332287348761) (lf 9372081016405773746266) (lf 53332287348761) (lf 53332287348761)) (node (lf 1720444884832141422) (lf 6124994650483552600078) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 118208171548823) (lf 1008908580172857402) (lf 990900781484392496) (lf 118208171548823)) (node (lf 11585104749883086422042) (lf 981902372551442478) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 123710025179345) (lf 1022435872735952918) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506467) (lf 693635713455046676) (lf 3506467) (lf 3506467))) (node (node (lf 12684894349) (lf 1144039658738401380) (lf 120960776126552) (lf 12684894349)) (node (lf 8486466154191170060422) (lf 1135009369000722486) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 811083) (lf 124807321878576) (lf 811083) (lf 811083)) (node (lf 3342673) (lf 882808891124514838) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1105927) (lf 10604306486) (lf 1153022670414479392) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 1008926173902405722) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 745555) (lf 9371927886321861476428) (lf 745555) (lf 745555)) (node (lf 958565) (lf 17181728872) (lf 958565) (lf 958565))) (node (node (lf 2214731791) (lf 139646903238702) (lf 990888686185218086) (lf 2214731791)) (node (lf 12550824099) (lf 1008926169741606956) (lf 12550824099) (lf 12550824099)) (node (lf 122610379350227) (lf 1022401787203895308) (lf 122610379350227) (lf 122610379350227)) (node (lf 2105569) (lf 7674584203072756809742) (lf 2105569) (lf 2105569))) (node (node (lf 5972959257) (lf 1035940073541779532) (lf 104466222612536) (lf 5972959257)) (node (lf 16980091067) (lf 1144052852273938478) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397716005191840) (lf 1022407286104293408) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457327) (lf 990888684977258516) (lf 3457327) (lf 3457327))) (node (node (lf 122606352326811) (lf 117658348077100) (lf 936856481612562500) (lf 122606352326811)) (node (lf 14564270279) (lf 1026938369496236086) (lf 14564270279) (lf 14564270279)) (node (lf 2056363) (lf 124809335210040) (lf 2056363) (lf 2056363)) (node (lf 3490139) (lf 972859989864153110) (lf 3490139) (lf 3490139)))) (node (node (node (lf 79791760605869320014184452) (lf 139648581034110) (lf 990906277968871456) (lf 79791760605869320014184452)) (node (lf 7046832169) (lf 102258474074156) (lf 7046832169) (lf 7046832169)) (node (lf 1531272257321074708) (lf 1035947767908483150) (lf 1531272257321074708) (lf 1531272257321074708)) (node (lf 17248985273) (lf 990879888347234316) (lf 17248985273) (lf 17248985273))) (node (node (lf 11879587985) (lf 1135006071070359604) (lf 140750240399398) (lf 11879587985)) (node (lf 103916265447589) (lf 1026919677798285358) (lf 103916265447589) (lf 103916265447589)) (node (lf 16980353243) (lf 124803965845516) (lf 16980353243) (lf 16980353243)) (node (lf 3178765) (lf 122058542530574) (lf 3178765) (lf 3178765))) (node (node (lf 1270064576834265098) (lf 139647037456462) (lf 108864403374150) (lf 1270064576834265098)) (node (lf 13356277955) (lf 7896125296833490157620) (lf 13356277955) (lf 13356277955)) (node (lf 107598678076771388835266596) (lf 1022408385884373028) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440955) (lf 1153029266679037972) (lf 3440955) (lf 3440955))) (node (node (lf 122608365592719) (lf 126454441230382) (lf 120959567462470) (lf 122608365592719)) (node (lf 14698504331) (lf 1135033558256894006) (lf 14698504331) (lf 14698504331)) (node (lf 1957999) (lf 15235514556) (lf 1957999) (lf 1957999)) (node (lf 3178857) (lf 7969741122048971030554) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 1153029267081691162) (lf 286739)) (node (lf 87650737709102135901454371) (lf 918836589168787514) (lf 17181671528) (lf 87650737709102135901454371)) (node (lf 121510062301325) (lf 9298122885732774887482) (lf 121510062301325) (lf 121510062301325)) (node (lf 1153052362329948336) (lf 138003609059396) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 1812062219) (lf 126452897726508) (lf 1153018272636338212) (lf 1812062219)) (node (lf 11068262641749675245580) (lf 138546787041324) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 122609976631447) (lf 9298194958719975735382) (lf 122609976631447) (lf 122609976631447)) (node (lf 208915598884972) (lf 1153040261258608652) (lf 208915598884972) (lf 208915598884972))) (node (node (lf 3556941843) (lf 138547525812278) (lf 936852088397889584) (lf 3556941843)) (node (lf 31339772813353) (lf 963882476215304238) (lf 31339772813353) (lf 31339772813353)) (node (lf 1144037465621446814) (lf 124809334915092) (lf 1144037465621446814) (lf 1144037465621446814)) (node (lf 3277079) (lf 6789077440436839301140) (lf 3277079) (lf 3277079))) (node (node (lf 10805797005) (lf 1026943869403299936) (lf 17181687996) (lf 10805797005)) (node (lf 1026932878649892996) (lf 8412724202890844700724) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 13282128667113555558440) (lf 1022431475763118118) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3375437) (lf 7969732112650693017622) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597587) (lf 9060057093) (lf 747685506053357600) (lf 1597587)) (node (lf 810740302977712260) (lf 1144026466142371916) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 53331750412305) (lf 963882476215320652) (lf 53331750412305) (lf 53331750412305)) (node (lf 2007251) (lf 140752723771472) (lf 2007251) (lf 2007251))) (node (node (lf 13758505101) (lf 117656804573230) (lf 1153030367264423972) (lf 13758505101)) (node (lf 1466419) (lf 1144026463994478636) (lf 1466419) (lf 1466419)) (node (lf 15101272279) (lf 9371981940512506298464) (lf 15101272279) (lf 15101272279)) (node (lf 141304358756543) (lf 7969669057857863204878) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 963853893275631750) (lf 1135009369605242938) (lf 936845486496284720) (lf 963853893275631750)) (node (lf 103916399648939) (lf 1008926169741606958) (lf 103916399648939) (lf 103916399648939)) (node (lf 123710025113761) (lf 124804636934166) (lf 123710025113761) (lf 123710025113761)) (node (lf 3162407) (lf 7674566191972782178324) (lf 3162407) (lf 3162407))) (node (node (lf 14832279693) (lf 1144040758115811430) (lf 14765506664) (lf 14832279693)) (node (lf 4899528773) (lf 981896874993221686) (lf 4899528773) (lf 4899528773)) (node (lf 1958125) (lf 1022435874480783408) (lf 1958125) (lf 1958125)) (node (lf 3490133) (lf 140750106050582) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 112160790339660) (lf 122058408460320) (lf 581639)) (node (lf 1035920284480454790) (lf 1144034162723766362) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 14430134419) (lf 9371954907919625748556) (lf 14430134419) (lf 14430134419)) (node (lf 2007269) (lf 7674485122781442850828) (lf 2007269) (lf 2007269))) (node (node (lf 3288473613) (lf 963869282075574277) (lf 855785095410679846) (lf 3288473613)) (node (lf 29140480991253) (lf 1144034160575987756) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733439131) (lf 1022413881831981068) (lf 121510733439131) (lf 121510733439131)) (node (lf 3260675) (lf 1153012773601722382) (lf 3260675) (lf 3260675))) (node (node (lf 12416393367) (lf 1144026464598868044) (lf 122058542874680) (lf 12416393367)) (node (lf 12819316894) (lf 1026919677798301748) (lf 12819316894) (lf 12819316894)) (node (lf 827491) (lf 103364831240224) (lf 827491) (lf 827491)) (node (lf 3424565) (lf 7969822183543728963604) (lf 3424565) (lf 3424565))) (node (node (lf 105014166282383) (lf 126454441230380) (lf 122060556238916) (lf 105014166282383)) (node (lf 972891882211819716) (lf 1008926169741606966) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 8389501029) (lf 140752723574840) (lf 8389501029) (lf 8389501029)) (node (lf 3408225) (lf 140752253534230) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1384583) (lf 102263507337260) (lf 122060555943968) (lf 1384583)) (node (lf 12416524455) (lf 119852807602220) (lf 12416524455) (lf 12416524455)) (node (lf 1531287650886516756) (lf 1135030259721961550) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 17181868216) (lf 7674638245168773726220) (lf 17181868216) (lf 17181868216))) (node (node (lf 1204243) (lf 1144013269854748679) (lf 999907980068044838) (lf 1204243)) (node (lf 134702591025301) (lf 112155286749230) (lf 134702591025301) (lf 134702591025301)) (node (lf 16980353229) (lf 1022424877082640398) (lf 16980353229) (lf 16980353229)) (node (lf 3326221) (lf 1153030365788028942) (lf 3326221) (lf 3326221))) (node (node (lf 12550660251) (lf 1035945571099918422) (lf 14899724476) (lf 12550660251)) (node (lf 14161600707) (lf 9298077846437966217268) (lf 14161600707) (lf 14161600707)) (node (lf 1099008066820260004) (lf 124807187562532) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3350935) (lf 1153035863748902932) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627843104910) (lf 918833290633904180) (lf 140750776762438) (lf 8191210140627843104910)) (node (lf 44535388921869) (lf 7896125300132025040954) (lf 44535388921869) (lf 44535388921869)) (node (lf 8523735119) (lf 12617318499) (lf 8523735119) (lf 8523735119)) (node (lf 3309929) (lf 7674638252865355120666) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 1138821) (lf 3416479) (lf 1153035864151556122) (lf 1138821)) (node (lf 11476983971) (lf 1008908581716361274) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132676) (lf 8486484160886587736122) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 958563) (lf 1022435875957178438) (lf 958563) (lf 958563))) (node (node (lf 10403029131) (lf 139646903238700) (lf 1153022670682914852) (lf 10403029131)) (node (lf 11068532857727317475340) (lf 981886979388424236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 999917878962176150) (lf 8486511200076538052698) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 139104127525053) (lf 5534689832924518449166) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 12147925139) (lf 918836583665713159) (lf 103365905023024) (lf 12147925139)) (node (lf 12416622761) (lf 1144026463994478638) (lf 12416622761) (lf 12416622761)) (node (lf 193520556769360) (lf 1022405086409916438) (lf 193520556769360) (lf 193520556769360)) (node (lf 3244315) (lf 675621314945531924) (lf 3244315) (lf 3244315))) (node (node (lf 12684845205) (lf 1144037459715145824) (lf 122058945577028) (lf 12684845205)) (node (lf 98530627489893313900199942) (lf 9371972909123995729972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 909421) (lf 124809469280294) (lf 909421) (lf 909421)) (node (lf 3440975) (lf 999890386807996438) (lf 3440975) (lf 3440975)))) (node (node (node (lf 106501) (lf 138547525812229) (lf 990888685782564896) (lf 106501)) (node (lf 1026919682362613892) (lf 125354929586254) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 14027432137) (lf 8043744298613848326220) (lf 14027432137) (lf 14027432137)) (node (lf 1859795) (lf 124809066119256) (lf 1859795) (lf 1859795))) (node (node (lf 87420906365067) (lf 125353386082350) (lf 120957285761060) (lf 87420906365067)) (node (lf 3557187603) (lf 125351037091884) (lf 3557187603) (lf 3557187603)) (node (lf 15101272265) (lf 9372081021903331885156) (lf 15101272265) (lf 15101272265)) (node (lf 17249067261) (lf 693632414920163342) (lf 17249067261) (lf 17249067261))) (node (node (lf 1677910037) (lf 963882476215304197) (lf 972874283515314224) (lf 1677910037)) (node (lf 102816351084699) (lf 1026943867054456878) (lf 102816351084699) (lf 102816351084699)) (node (lf 123709890961569) (lf 124807187480602) (lf 123709890961569) (lf 123709890961569)) (node (lf 3375405) (lf 1153009475469443092) (lf 3375405) (lf 3375405))) (node (node (lf 990879889287708812) (lf 1144052852273938439) (lf 17181425768) (lf 990879889287708812)) (node (lf 5436416069) (lf 117653516173366) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 140752723509296) (lf 1941675) (lf 1941675)) (node (lf 3490135) (lf 882787997316579350) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1630343) (lf 123155906617440) (lf 122058542678048) (lf 1630343)) (node (lf 2751782949) (lf 1144037461258649696) (lf 2751782949) (lf 2751782949)) (node (lf 5973368901) (lf 9298194953222417596492) (lf 5973368901) (lf 5973368901)) (node (lf 16443547829) (lf 6051198665889813790732) (lf 16443547829) (lf 16443547829))) (node (node (lf 5436219409) (lf 1008905279020367879) (lf 1153022670817132582) (lf 5436219409)) (node (lf 11363716797751741530132) (lf 1035953265466703916) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 9224371956933029675162) (lf 124807321583628) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3547567) (lf 1153018271159943182) (lf 3547567) (lf 3547567))) (node (node (lf 14563877013) (lf 123154362794062) (lf 1153030368606601272) (lf 14563877013)) (node (lf 17047216286) (lf 7527109350565335220276) (lf 17047216286) (lf 17047216286)) (node (lf 1876195) (lf 1022425977802244128) (lf 1876195) (lf 1876195)) (node (lf 3408183) (lf 120958896734228) (lf 3408183) (lf 3408183))) (node (node (lf 105014032031895) (lf 10603642926) (lf 7969930297422576746566) (lf 105014032031895)) (node (lf 5167996939) (lf 1144034160575987766) (lf 5167996939) (lf 5167996939)) (node (lf 8389500973) (lf 107764756799556) (lf 8389500973) (lf 8389500973)) (node (lf 3375461) (lf 7305631313796454940698) (lf 3375461) (lf 3375461)))) (node (node (node (lf 1384581) (lf 112159246352428) (lf 6494001601647080685604) (lf 1384581)) (node (lf 1400875) (lf 139646432821292) (lf 1400875) (lf 1400875)) (node (lf 48934106488855) (lf 1135033558256894030) (lf 48934106488855) (lf 48934106488855)) (node (lf 1024123) (lf 120958896668684) (lf 1024123) (lf 1024123))) (node (node (lf 1812127763) (lf 112159112134710) (lf 1153035864956862502) (lf 1812127763)) (node (lf 9002857885867424759956) (lf 138546787041326) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123710025195679) (lf 140752723230734) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260687) (lf 1153035863346249742) (lf 3260687) (lf 3260687))) (node (node (lf 12550627467) (lf 1144031961552699397) (lf 140750643232836) (lf 12550627467)) (node (lf 5167947843) (lf 1026919677798498356) (lf 5167947843) (lf 5167947843)) (node (lf 1892455) (lf 1022431475628900388) (lf 1892455) (lf 1892455)) (node (lf 3547567) (lf 120956212019220) (lf 3547567) (lf 3547567))) (node (node (lf 6509830169) (lf 1026919681690992692) (lf 120960238551120) (lf 6509830169)) (node (lf 59928820162573) (lf 8486421110491804434490) (lf 59928820162573) (lf 59928820162573)) (node (lf 2089199) (lf 17181409403) (lf 2089199) (lf 2089199)) (node (lf 3457387) (lf 104466222366746) (lf 3457387) (lf 3457387)))))) (node (node (node (node (node (lf 90119) (lf 3391859) (lf 891817190159335450) (lf 90119)) (node (lf 15100813471) (lf 112160789856310) (lf 122060556402776) (lf 15100813471)) (node (lf 12249124497688531337228) (lf 1008908577555464250) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 17248919761) (lf 16846143678) (lf 17248919761) (lf 17248919761))) (node (node (lf 1384601) (lf 119855827861548) (lf 747687705076613156) (lf 1384601)) (node (lf 3959775243) (lf 1144013269854748716) (lf 3959775243) (lf 3959775243)) (node (lf 122610110882003) (lf 9298140915524447191126) (lf 122610110882003) (lf 122610110882003)) (node (lf 2089211) (lf 104463000731660) (lf 2089211) (lf 2089211))) (node (node (lf 10403111059) (lf 119855827861558) (lf 140752387883046) (lf 10403111059)) (node (lf 31339772796951) (lf 981886979388424238) (lf 31339772796951) (lf 31339772796951)) (node (lf 122610245099679) (lf 1022413882368851988) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 122060555796494) (lf 3227925) (lf 3227925))) (node (node (lf 102815008776331) (lf 1035947767908483077) (lf 120960776110168) (lf 102815008776331)) (node (lf 97926681079912863791333380) (lf 9298122882434240004148) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108203214782563297027211302) (lf 1022413883576811558) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3342661) (lf 1153006177068728342) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1204359) (lf 3359103) (lf 140752387784730) (lf 1204359)) (node (lf 24741763391523) (lf 112160789872716) (lf 24741763391523) (lf 24741763391523)) (node (lf 8707854109071898083468) (lf 9298167921729048674362) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 974899) (lf 140752723689542) (lf 974899) (lf 974899))) (node (node (lf 13624270987) (lf 9060139054) (lf 140750106165284) (lf 13624270987)) (node (lf 11142328842871013457934) (lf 112155421147180) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 6510288983) (lf 9371972930014716657754) (lf 6510288983) (lf 6510288983)) (node (lf 9335178535360133824700) (lf 999880490666328078) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10256777027746147745798) (lf 981886979388424197) (lf 990899681972748336) (lf 10256777027746147745798)) (node (lf 1414197357163462698) (lf 126450682937390) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 123710025212121) (lf 124807187447830) (lf 123710025212121) (lf 123710025212121)) (node (lf 3244321) (lf 6493947549655459119124) (lf 3244321) (lf 3244321))) (node (node (lf 10805747853) (lf 1135032459483644004) (lf 120960239255632) (lf 10805747853)) (node (lf 127008023044291) (lf 102259816349750) (lf 127008023044291) (lf 127008023044291)) (node (lf 1007727) (lf 103365904982064) (lf 1007727) (lf 1007727)) (node (lf 3244369) (lf 1153018271696814102) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1220741) (lf 10604306478) (lf 7674674284960909033504) (lf 1220741)) (node (lf 30239724199971) (lf 1026938373388664918) (lf 30239724199971) (lf 30239724199971)) (node (lf 1008921229187940496) (lf 8265123241897275113548) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8389566565) (lf 17181728988) (lf 8389566565) (lf 8389566565))) (node (node (lf 86871016292486) (lf 138547391594542) (lf 846773498109362214) (lf 86871016292486)) (node (lf 12550840499) (lf 1026938369496236076) (lf 12550840499) (lf 12550840499)) (node (lf 1558312547387064346) (lf 1022395190134030348) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 2105597) (lf 990879888481452046) (lf 2105597) (lf 2105597))) (node (node (lf 3825410069) (lf 1026932874152804428) (lf 122057602695216) (lf 3825410069)) (node (lf 9224227823600260169882) (lf 1144039658134208558) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709622460577) (lf 124809469181978) (lf 123709622460577) (lf 123709622460577)) (node (lf 3359023) (lf 990883187419037716) (lf 3359023) (lf 3359023))) (node (node (lf 88521357615255) (lf 102265185058860) (lf 7969930296323065118788) (lf 88521357615255)) (node (lf 7047159881) (lf 138546787237942) (lf 7047159881) (lf 7047159881)) (node (lf 1859787) (lf 124807321944120) (lf 1859787) (lf 1859787)) (node (lf 3391835) (lf 990906277297782806) (lf 3391835) (lf 3391835)))) (node (node (node (lf 335897) (lf 138549069389948) (lf 990900780410650656) (lf 335897)) (node (lf 3825541157) (lf 1144052854421438588) (lf 3825541157) (lf 3825541157)) (node (lf 7852466197) (lf 1144031961552699470) (lf 7852466197) (lf 7852466197)) (node (lf 7986798647) (lf 999883789067042828) (lf 7986798647) (lf 7986798647))) (node (node (lf 10805715085) (lf 1035926879268028468) (lf 882809991709884454) (lf 10805715085)) (node (lf 101716973740181) (lf 1144052852273938476) (lf 101716973740181) (lf 101716973740181)) (node (lf 15101305051) (lf 124809334849548) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 122058408312846) (lf 3260681) (lf 3260681))) (node (node (lf 1270046982567772170) (lf 138547525812302) (lf 140752388030520) (lf 1270046982567772170)) (node (lf 21475229728) (lf 9297996781644673400884) (lf 21475229728) (lf 21475229728)) (node (lf 57731139018789) (lf 138003608764448) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309881) (lf 122058542579732) (lf 3309881) (lf 3309881))) (node (node (lf 105014031999119) (lf 119857371365422) (lf 972886378143219782) (lf 105014031999119)) (node (lf 14698520779) (lf 1035953265466703926) (lf 14698520779) (lf 14698520779)) (node (lf 16980484325) (lf 118759873077336) (lf 16980484325) (lf 16980484325)) (node (lf 3408231) (lf 7969732114849716273178) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 155659) (lf 3539315) (lf 104463940255770) (lf 155659)) (node (lf 2885984291) (lf 125354929586230) (lf 140752388292696) (lf 2885984291)) (node (lf 121509793849485) (lf 8265105217603160948794) (lf 121509793849485) (lf 121509793849485)) (node (lf 140753462198480) (lf 1022435875822960708) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 1138699) (lf 125351036813319) (lf 7969786163542802956324) (lf 1138699)) (node (lf 24741897609229) (lf 119852807667756) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610110881943) (lf 8486529212276024311894) (lf 122610110881943) (lf 122610110881943)) (node (lf 1711436586065756268) (lf 7969885229540465754124) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 14161240211) (lf 126452897726518) (lf 104466222546992) (lf 14161240211)) (node (lf 11437512781245968695318) (lf 1135009369000722478) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 1008928926708973726) (lf 1022424877485293588) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162391) (lf 140747018665998) (lf 3162391) (lf 3162391))) (node (node (lf 120409073868939) (lf 1135026961925505114) (lf 14765490280) (lf 120409073868939)) (node (lf 8412634141899923931268) (lf 8486484157588052852788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 127008761233574) (lf 124807321796646) (lf 127008761233574) (lf 127008761233574)) (node (lf 3260743) (lf 990879889018322966) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1335435) (lf 3473791) (lf 1153011675298037792) (lf 1335435)) (node (lf 88255274414891845003001860) (lf 1026932875830526028) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1712209) (lf 9298194943326812946490) (lf 1712209) (lf 1712209)) (node (lf 111830139851395718072385586) (lf 138003609157712) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 9887797105876965343236) (lf 8926117934) (lf 990899681167441956) (lf 9887797105876965343236)) (node (lf 3288719405) (lf 1026932871938015276) (lf 3288719405) (lf 3288719405)) (node (lf 6510288969) (lf 8486529217773582450784) (lf 6510288969) (lf 6510288969)) (node (lf 210015244730486) (lf 846759202847375374) (lf 210015244730486) (lf 210015244730486))) (node (node (lf 118208171532435) (lf 1026922978548154426) (lf 1153030368069730352) (lf 118208171532435)) (node (lf 105016045559987) (lf 1008923970718318638) (lf 105016045559987) (lf 105016045559987)) (node (lf 141302345490649) (lf 124809334931478) (lf 141302345490649) (lf 141302345490649)) (node (lf 3195173) (lf 1153006176934510612) (lf 3195173) (lf 3195173))) (node (node (lf 14832377997) (lf 1135033558256893957) (lf 122060287754328) (lf 14832377997)) (node (lf 1035945575462789254) (lf 1144016568389681206) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 811051) (lf 1022424879364341808) (lf 811051) (lf 811051)) (node (lf 3375445) (lf 972880883672088598) (lf 3375445) (lf 3375445)))) (node (node (node (lf 122887) (lf 102265185689658) (lf 104466222415904) (lf 122887)) (node (lf 88859811120682653817520134) (lf 1026940572411920474) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 6107619411) (lf 8412724216084984234060) (lf 6107619411) (lf 6107619411)) (node (lf 7852564533) (lf 5903597691702104670220) (lf 7852564533) (lf 7852564533))) (node (node (lf 3288473615) (lf 139647037456430) (lf 999895885439959078) (lf 3288473615)) (node (lf 12550824083) (lf 1026940568519524396) (lf 12550824083) (lf 12550824083)) (node (lf 122610379350219) (lf 1022405085738827788) (lf 122610379350219) (lf 122610379350219)) (node (lf 3162371) (lf 1153011674090078222) (lf 3162371) (lf 3162371))) (node (node (lf 5973155865) (lf 1135019265344110668) (lf 122058408656952) (lf 5973155865)) (node (lf 16980091061) (lf 963869282075590708) (lf 16980091061) (lf 16980091061)) (node (lf 9445746397716005126304) (lf 1022408385615937568) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3309873) (lf 1153018271562596372) (lf 3309873) (lf 3309873))) (node (node (lf 88521357582479) (lf 119857371365420) (lf 1153035866970128452) (lf 88521357582479)) (node (lf 14027399365) (lf 1035945568885194806) (lf 14027399365) (lf 14027399365)) (node (lf 1663147) (lf 124809469427768) (lf 1663147) (lf 1663147)) (node (lf 3539291) (lf 1153040261929697302) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1106053) (lf 8925855788) (lf 1153035864554209312) (lf 1106053)) (node (lf 7046897705) (lf 112155286683692) (lf 7046897705) (lf 7046897705)) (node (lf 1531287650886631444) (lf 1135026961187029070) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 16443449529) (lf 1153009474932572172) (lf 16443449529) (lf 16443449529))) (node (node (lf 14027071633) (lf 1135006071204577332) (lf 7305793449980110340134) (lf 14027071633)) (node (lf 103916265447573) (lf 1035926877187244078) (lf 103916265447573) (lf 103916265447573)) (node (lf 139103322218701) (lf 1022413881966198798) (lf 139103322218701) (lf 139103322218701)) (node (lf 3195149) (lf 140750240202766) (lf 3195149) (lf 3195149))) (node (node (lf 10404369013426299748362) (lf 981902375571374166) (lf 114361961513040) (lf 10404369013426299748362)) (node (lf 13624713411) (lf 8043699249423435006004) (lf 13624713411) (lf 13624713411)) (node (lf 130307497435301) (lf 1022413883442593828) (lf 130307497435301) (lf 130307497435301)) (node (lf 3473723) (lf 999907978860085268) (lf 3473723) (lf 3473723))) (node (node (lf 7010483411371519295630) (lf 138549069316142) (lf 140752253927494) (lf 7010483411371519295630)) (node (lf 981896882577490058) (lf 1144040757645852726) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 8523735143) (lf 14899708003) (lf 8523735143) (lf 8523735143)) (node (lf 3211625) (lf 990883187821690906) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 7969885237237047148570) (lf 548883)) (node (lf 11208532131) (lf 102265185222714) (lf 17181687912) (lf 11208532131)) (node (lf 130306155323533) (lf 9371909862027747311674) (lf 130306155323533) (lf 130306155323533)) (node (lf 140753461969072) (lf 124807723941956) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 2885804043) (lf 138546786959365) (lf 846777896021721124) (lf 2885804043)) (node (lf 11068532859376786292772) (lf 139646432886828) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 118211661586583) (lf 9371981935014948159574) (lf 118211661586583) (lf 118211661586583)) (node (lf 1711436586065756268) (lf 140752253452300) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 3556974613) (lf 139646903238710) (lf 972880885416919088) (lf 3556974613)) (node (lf 3825655849) (lf 1008918473160097838) (lf 3825655849) (lf 3825655849)) (node (lf 1144036915530088606) (lf 124809469132820) (lf 1144036915530088606) (lf 1144036915530088606)) (node (lf 3326231) (lf 846759203250028564) (lf 3326231) (lf 3326231))) (node (node (lf 12684894363) (lf 1035951068658057312) (lf 17181409384) (lf 12684894363)) (node (lf 1630279) (lf 9298167918430513791028) (lf 1630279) (lf 1630279)) (node (lf 13282128667113555558440) (lf 1022435873809694758) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3457357) (lf 999889287296352278) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1597603) (lf 9060139013) (lf 1153012774809681952) (lf 1597603)) (node (lf 1026913085091496068) (lf 117658348077134) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12396576851988690042896) (lf 981896874993238092) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2007219) (lf 124809335472216) (lf 2007219) (lf 2007219))) (node (node (lf 918813498284261508) (lf 119852807602181) (lf 990906278237306916) (lf 918813498284261508)) (node (lf 3691421747) (lf 117653516173356) (lf 3691421747) (lf 3691421747)) (node (lf 123709622509721) (lf 9372081019704308629600) (lf 123709622509721) (lf 123709622509721)) (node (lf 1153061709118554334) (lf 990874390923231246) (lf 1153061709118554334) (lf 1153061709118554334))) (node (node (lf 963857191877664902) (lf 1135009369739460666) (lf 1153035865627951152) (lf 963857191877664902)) (node (lf 103916399648923) (lf 1026940568519524398) (lf 103916399648923) (lf 103916399648923)) (node (lf 141302345490593) (lf 1022407285701640218) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227943) (lf 7969714097152671875092) (lf 3227943) (lf 3227943))) (node (node (lf 14832607381) (lf 1144040758250029158) (lf 17181671614) (lf 14832607381)) (node (lf 5436416071) (lf 1026932871938015286) (lf 5436416071) (lf 5436416071)) (node (lf 1941731) (lf 124809335144496) (lf 1941731) (lf 1941731)) (node (lf 3359063) (lf 120959030968342) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1171591) (lf 10604306510) (lf 103364831281184) (lf 1171591)) (node (lf 126455112851590) (lf 1026943870946803808) (lf 126455112851590) (lf 126455112851590)) (node (lf 14698569923) (lf 8486529206778466173004) (lf 14698569923) (lf 14698569923)) (node (lf 2007221) (lf 999877191997177868) (lf 2007221) (lf 2007221))) (node (node (lf 5435957261) (lf 981883680853491717) (lf 7231952430489609371686) (lf 5435957261)) (node (lf 31339638464533) (lf 1035951066443415596) (lf 31339638464533) (lf 31339638464533)) (node (lf 122610245066955) (lf 1022418279878557708) (lf 122610245066955) (lf 122610245066955)) (node (lf 3416479) (lf 846773496498749454) (lf 3416479) (lf 3416479))) (node (node (lf 14563877015) (lf 117653516173317) (lf 140750240546872) (lf 14563877015)) (node (lf 17047216314) (lf 1035926877187260468) (lf 17047216314) (lf 17047216314)) (node (lf 843875) (lf 124807187529760) (lf 843875) (lf 843875)) (node (lf 3473717) (lf 990893083023835156) (lf 3473717) (lf 3473717))) (node (node (lf 122606352326799) (lf 138549069316140) (lf 120959433244740) (lf 122606352326799)) (node (lf 1663051) (lf 1026940568519524406) (lf 1663051) (lf 1663051)) (node (lf 7315693645) (lf 12752224355) (lf 7315693645) (lf 7315693645)) (node (lf 3473761) (lf 122055857864726) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1646727) (lf 102263641554988) (lf 120957017325600) (lf 1646727)) (node (lf 11879653541) (lf 123151745138732) (lf 11879653541) (lf 11879653541)) (node (lf 1761367) (lf 1144037459110920270) (lf 1761367) (lf 1761367)) (node (lf 140753864687800) (lf 990888684440387596) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 1543675923) (lf 1144013270459334708) (lf 1153030367398641702) (lf 1543675923)) (node (lf 103915996881045) (lf 5234933806) (lf 103915996881045) (lf 103915996881045)) (node (lf 1135030266232520908) (lf 1022431474152505358) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3162383) (lf 990906276760911886) (lf 3162383) (lf 3162383))) (node (node (lf 14698143899) (lf 1135024762163740677) (lf 12752224360) (lf 14698143899)) (node (lf 14161633475) (lf 9371864822732938641460) (lf 14161633475) (lf 14161633475)) (node (lf 1062975421309026468) (lf 124807321780260) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3375425) (lf 999917874464882708) (lf 3375425) (lf 3375425))) (node (node (lf 8191210140627843072142) (lf 963869286907691060) (lf 999917878491414608) (lf 8191210140627843072142)) (node (lf 42336231399437) (lf 8043699252721969889338) (lf 42336231399437) (lf 42336231399437)) (node (lf 8523735087) (lf 15235252328) (lf 8523735087) (lf 8523735087)) (node (lf 3342697) (lf 792718203792261146) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1204357) (lf 3441021) (lf 972862188887408666) (lf 1204357)) (node (lf 12013854883) (lf 1026922980225876026) (lf 12013854883) (lf 12013854883)) (node (lf 8117504253868195217548) (lf 9298140900131284402234) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 958547) (lf 124809335324742) (lf 958547) (lf 958547))) (node (node (lf 11476770955) (lf 139646432804871) (lf 104466222448676) (lf 11476770955)) (node (lf 11068532859376786243596) (lf 1008908577555300396) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 972895731106496662) (lf 9298167939321234718810) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 9445872513900345131228) (lf 5682263785514463297550) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 12147957909) (lf 918836587625283642) (lf 140750106263600) (lf 12147957909)) (node (lf 12416622745) (lf 117653516173358) (lf 12416622745) (lf 12416622745)) (node (lf 193520556769312) (lf 1022407285433204758) (lf 193520556769312) (lf 193520556769312)) (node (lf 3277083) (lf 1153003977911222292) (lf 3277083) (lf 3277083))) (node (node (lf 14832328853) (lf 1035953267547095140) (lf 140750643249220) (lf 14832328853)) (node (lf 98531217785703672605851654) (lf 9298194940028278063156) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 893027) (lf 138003608813606) (lf 893027) (lf 893027)) (node (lf 3457359) (lf 1153012774138593302) (lf 3457359) (lf 3457359)))) (node (node (node (lf 172037) (lf 139647037456389) (lf 999895885037305888) (lf 172037)) (node (lf 1368103) (lf 126454441230414) (lf 1368103) (lf 1368103)) (node (lf 15101206733) (lf 8412679180088710447180) (lf 15101206733) (lf 15101206733)) (node (lf 1859763) (lf 140752723837016) (lf 1859763) (lf 1859763))) (node (node (lf 711647915559436422) (lf 126450682675205) (lf 140752253648932) (lf 711647915559436422)) (node (lf 3959873587) (lf 138546787237932) (lf 3959873587) (lf 3959873587)) (node (lf 15101272217) (lf 9372081023002843512934) (lf 15101272217) (lf 15101272217)) (node (lf 17249067261) (lf 1153006176531857422) (lf 17249067261) (lf 17249067261))) (node (node (lf 2214797335) (lf 963882479503720524) (lf 1153040263674527792) (lf 2214797335)) (node (lf 9224227824150620029098) (lf 1035951066443415598) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 141302345474257) (lf 1022424877887946778) (lf 141302345474257) (lf 141302345474257)) (node (lf 3391789) (lf 6493992585651732906004) (lf 3391789) (lf 3391789))) (node (node (lf 990895282853200020) (lf 1144052852877934716) (lf 7674737355146901635140) (lf 990895282853200020)) (node (lf 5973286981) (lf 119852807864374) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 140749300523056) (lf 1958115) (lf 1958115)) (node (lf 3227993) (lf 7969885235038023893014) (lf 3227993) (lf 3227993)))) (node (node (node (lf 204807) (lf 125354929856612) (lf 140750240350240) (lf 204807)) (node (lf 3288670247) (lf 1035953269224816740) (lf 3288670247) (lf 3288670247)) (node (lf 5973368853) (lf 9372081008709192351820) (lf 5973368853) (lf 5973368853)) (node (lf 8523800679) (lf 7231790286609372577804) (lf 8523800679) (lf 8523800679))) (node (node (lf 9731956877) (lf 1026919680013271092) (lf 104466222465062) (lf 9731956877)) (node (lf 93091568007182266614972436) (lf 1135032458745249836) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 9224371956933029609626) (lf 1022424876948422668) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3383707) (lf 7674674275065304383502) (lf 3383707) (lf 3383707))) (node (node (lf 12416458905) (lf 125353386082382) (lf 990906279579484216) (lf 12416458905)) (node (lf 139650796044446) (lf 837768491972378676) (lf 139650796044446) (lf 139650796044446)) (node (lf 1892579) (lf 1022431475360464928) (lf 1892579) (lf 1892579)) (node (lf 3424567) (lf 122058408362004) (lf 3424567) (lf 3424567))) (node (node (lf 122606218076311) (lf 102265185058862) (lf 936857581124190278) (lf 122606218076311)) (node (lf 6107553867) (lf 1026943867054456886) (lf 6107553867) (lf 6107553867)) (node (lf 7315497005) (lf 124807724630084) (lf 7315497005) (lf 7315497005)) (node (lf 3424613) (lf 7969714100451206758426) (lf 3424613) (lf 3424613)))) (node (node (node (lf 1646725) (lf 8926117932) (lf 6789149506826970382372) (lf 1646725)) (node (lf 3154485291) (lf 918833285130780716) (lf 3154485291) (lf 3154485291)) (node (lf 65426780905495) (lf 1144040757645852750) (lf 65426780905495) (lf 65426780905495)) (node (lf 1040507) (lf 122058408296460) (lf 1040507) (lf 1040507))) (node (node (lf 10134659219) (lf 112159246352438) (lf 990910676418101286) (lf 10134659219)) (node (lf 9002839869819446395028) (lf 139646432886830) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 140202833862871) (lf 140754333843470) (lf 140202833862871) (lf 140202833862871)) (node (lf 3293455) (lf 990910674807488526) (lf 3293455) (lf 3293455))) (node (node (lf 14698111115) (lf 1144031962157006934) (lf 140750777450566) (lf 14698111115)) (node (lf 6778560579) (lf 1135006070466002996) (lf 6778560579) (lf 6778560579)) (node (lf 57731273252903) (lf 1022435873675477028) (lf 57731273252903) (lf 57731273252903)) (node (lf 3178821) (lf 140752253517844) (lf 3178821) (lf 3178821))) (node (node (lf 6509830161) (lf 1035926880945750068) (lf 140752254009424) (lf 6509830161)) (node (lf 12249124497688531386436) (lf 9298077849736501100602) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114718439) (lf 17181925564) (lf 17114718439) (lf 17114718439)) (node (lf 3506539) (lf 882808891392950298) (lf 3506539) (lf 3506539)))))) (node (node (node (node (node (lf 155655) (lf 3424627) (lf 972881983452151834) (lf 155655)) (node (lf 15100813457) (lf 10603839542) (lf 120960775422040) (lf 15100813457)) (node (lf 121510062301387) (lf 1035930175722340410) (lf 121510062301387) (lf 121510062301387)) (node (lf 17248919729) (lf 15235268712) (lf 17248919729) (lf 17248919729))) (node (node (lf 1646745) (lf 123151745122309) (lf 1153012775078117412) (lf 1646745)) (node (lf 12550758563) (lf 112155286749228) (lf 12550758563) (lf 12550758563)) (node (lf 119311441748167) (lf 9371927891819419615318) (lf 119311441748167) (lf 119311441748167)) (node (lf 2056411) (lf 140750240186380) (lf 2056411) (lf 2056411))) (node (node (lf 12013723795) (lf 123154362794038) (lf 846777896827027504) (lf 12013723795)) (node (lf 31339772698647) (lf 1008908577555300398) (lf 31339772698647) (lf 31339772698647)) (node (lf 140202699612319) (lf 103364025933844) (lf 140202699612319) (lf 140202699612319)) (node (lf 3277077) (lf 140752253468686) (lf 3277077) (lf 3277077))) (node (node (lf 120407194820747) (lf 1035947770123173978) (lf 122060287737944) (lf 120407194820747)) (node (lf 125907840311491) (lf 9371909858729212428340) (lf 125907840311491) (lf 125907840311491)) (node (lf 131407143297191) (lf 1022418281623388198) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 6051252714582900473878) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1335431) (lf 3383707) (lf 6125057710773940551712) (lf 1335431)) (node (lf 55528894308389) (lf 963882481047224396) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535523106831) (lf 9371954898024021098554) (lf 44535523106831) (lf 44535523106831)) (node (lf 811091) (lf 1022435876628267088) (lf 811091) (lf 811091))) (node (node (lf 7453250302387237781643) (lf 102263507337262) (lf 120959031083044) (lf 7453250302387237781643)) (node (lf 11142328842871013425166) (lf 963882476215304236) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 5973401673) (lf 9298194960918998990938) (lf 5973401673) (lf 5973401673)) (node (lf 2089087) (lf 1153002877996924942) (lf 2089087) (lf 2089087))) (node (node (lf 84023517546404981246148614) (lf 981886982408585274) (lf 1153029268558086192) (lf 84023517546404981246148614)) (node (lf 1414197357163462682) (lf 138546787237934) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 123710025212113) (lf 1022424877619511318) (lf 123710025212113) (lf 123710025212113)) (node (lf 3277089) (lf 6789095454835348815892) (lf 3277089) (lf 3277089))) (node (node (lf 12684894357) (lf 1144039658604183652) (lf 122059750883408) (lf 12684894357)) (node (lf 963880284776317062) (lf 1026922976333217846) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 909387) (lf 124807187660848) (lf 909387) (lf 909387)) (node (lf 3260753) (lf 1153022669743390742) (lf 3260753) (lf 3260753)))) (node (node (node (lf 1351813) (lf 98966650789940) (lf 7969822190140798730272) (lf 1351813)) (node (lf 56628540203047) (lf 1135024764445753430) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728595) (lf 8412697194487219961932) (lf 1728595) (lf 1728595)) (node (lf 1024117) (lf 16846143592) (lf 1024117) (lf 1024117))) (node (node (lf 1187857) (lf 138546786975751) (lf 7305703377987562766374) (lf 1187857)) (node (lf 12148170915) (lf 1135024762163740716) (lf 12148170915) (lf 12148170915)) (node (lf 1558312547386998810) (lf 1022398488668962828) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 17249050849) (lf 720654012684435470) (lf 17249050849) (lf 17249050849))) (node (node (lf 5972893717) (lf 1026932871938015239) (lf 140752387964976) (lf 5972893717)) (node (lf 12685107381) (lf 1135033558256893998) (lf 12685107381) (lf 12685107381)) (node (lf 141302345441441) (lf 138003608715290) (lf 141302345441441) (lf 141302345441441)) (node (lf 3408175) (lf 1153012774004375572) (lf 3408175) (lf 3408175))) (node (node (lf 88521357615247) (lf 112160789856300) (lf 990906280384790596) (lf 88521357615247)) (node (lf 13490512069) (lf 139646433083446) (lf 13490512069) (lf 13490512069)) (node (lf 1859755) (lf 1022424879901212728) (lf 1859755) (lf 1859755)) (node (lf 3440987) (lf 999913476552523798) (lf 3440987) (lf 3440987)))) (node (node (node (lf 598041) (lf 138549069406332) (lf 999907979665391648) (lf 598041)) (node (lf 7046766629) (lf 98959536537644) (lf 7046766629) (lf 7046766629)) (node (lf 7852302357) (lf 1008926169741606990) (lf 7852302357) (lf 7852302357)) (node (lf 7986667575) (lf 6493974566855176880140) (lf 7986667575) (lf 7986667575))) (node (node (lf 11879456909) (lf 1035926879402246196) (lf 120959031099430) (lf 11879456909)) (node (lf 103915996995749) (lf 98959670804526) (lf 103915996995749) (lf 103915996995749)) (node (lf 139103053766861) (lf 124809469067276) (lf 139103053766861) (lf 139103053766861)) (node (lf 3293449) (lf 140750105985038) (lf 3293449) (lf 3293449))) (node (node (lf 1270064574753816586) (lf 139646433083397) (lf 140749837238328) (lf 1270064574753816586)) (node (lf 1597507) (lf 9371783757939645825076) (lf 1597507) (lf 1597507)) (node (lf 107598678076773038304280644) (lf 124805308022816) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3359035) (lf 140750240251924) (lf 3359035) (lf 3359035))) (node (node (lf 122606218043535) (lf 123155906297902) (lf 1153040265150922822) (lf 122606218043535)) (node (lf 13758980235) (lf 1135032458745249846) (lf 13758980235) (lf 13758980235)) (node (lf 15906676941) (lf 124809066807384) (lf 15906676941) (lf 15906676941)) (node (lf 3424615) (lf 999889287564787738) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 286731) (lf 3252619) (lf 140750240301082) (lf 286731)) (node (lf 2886000675) (lf 138549069316150) (lf 14899970152) (lf 2886000675)) (node (lf 121510062301381) (lf 8412679170193105797178) (lf 121510062301381) (lf 121510062301381)) (node (lf 140753462198448) (lf 124809335308356) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 1006739467) (lf 126450682658821) (lf 990888686051000356) (lf 1006739467)) (node (lf 26941055082509) (lf 123151745204268) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441649815) (lf 9298185951520720978006) (lf 119311441649815) (lf 119311441649815)) (node (lf 1711436586065756268) (lf 1153030365653811212) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 7748434236364146507923) (lf 138546787041285) (lf 882808892869345328) (lf 7748434236364146507923)) (node (lf 1515577) (lf 1144016568389681198) (lf 1515577) (lf 1515577)) (node (lf 9371954918371161194654) (lf 1022431474555158548) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 3211543) (lf 5903633724897170210836) (lf 3211543) (lf 3211543))) (node (node (lf 8043618172539877081226) (lf 1144034161180262490) (lf 17181671612) (lf 8043618172539877081226)) (node (lf 1026930679425286276) (lf 9298140896832749518900) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1071983720075411622) (lf 1022424878693253158) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3293511) (lf 720658410730946582) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1597579) (lf 3506559) (lf 990883188224344096) (lf 1597579)) (node (lf 125906229436579) (lf 1035940075085283404) (lf 125906229436579) (lf 125906229436579)) (node (lf 53331750412365) (lf 9371981919621785370682) (lf 53331750412365) (lf 53331750412365)) (node (lf 2056437) (lf 124808529248336) (lf 2056437) (lf 2056437))) (node (node (lf 9887797121270329483268) (lf 9060335662) (lf 1153029267752779812) (lf 9887797121270329483268)) (node (lf 11215841098488869093392) (lf 1035940071326973996) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510288921) (lf 9371972933313251541088) (lf 6510288921) (lf 6510288921)) (node (lf 210015244730478) (lf 7231799294908138962958) (lf 210015244730478) (lf 210015244730478))) (node (node (lf 711652314142883974) (lf 1026922978682372154) (lf 990906279042613296) (lf 711652314142883974)) (node (lf 105016045559979) (lf 1135024762163740718) (lf 105016045559979) (lf 105016045559979)) (node (lf 123710025179297) (lf 124809469149206) (lf 123710025179297) (lf 123710025179297)) (node (lf 3227941) (lf 6789122476433113088020) (lf 3227941) (lf 3227941))) (node (node (lf 14832607393) (lf 1135033558861054054) (lf 140751985426520) (lf 14832607393)) (node (lf 1035945575395639430) (lf 112155421147190) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 614443) (lf 1022425978875985968) (lf 614443) (lf 614443)) (node (lf 3424597) (lf 120958896750614) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 112160789856261) (lf 972880884343177248) (lf 188423)) (node (lf 92370185240710) (lf 1035947771666677850) (lf 92370185240710) (lf 92370185240710)) (node (lf 14698602707) (lf 8486511192379956658252) (lf 14698602707) (lf 14698602707)) (node (lf 958517) (lf 6493893502061884063756) (lf 958517) (lf 958517))) (node (node (lf 5435957263) (lf 98965106638900) (lf 792724800862027814) (lf 5435957263)) (node (lf 837768498751226002) (lf 1035947767908483116) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610379350171) (lf 1022407284762116108) (lf 122610379350171) (lf 122610379350171)) (node (lf 3195139) (lf 7305658328797149446158) (lf 3195139) (lf 3195139))) (node (node (lf 10268893333) (lf 1144026463994478597) (lf 103366441893944) (lf 10268893333)) (node (lf 138551150198964) (lf 981883680853508148) (lf 138551150198964) (lf 138551150198964)) (node (lf 9445746397715736690848) (lf 1022413883174158368) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3375413) (lf 7231952420594004721684) (lf 3375413) (lf 3375413))) (node (node (lf 105014166282391) (lf 123155906297900) (lf 972885278631592004) (lf 105014166282391)) (node (lf 14564270277) (lf 1135024762163740726) (lf 14564270277) (lf 14564270277)) (node (lf 9224444023323630321834) (lf 138003608961080) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3318163) (lf 122060555862038) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1187975) (lf 98964972404780) (lf 990910676015448096) (lf 1187975)) (node (lf 11342766245) (lf 5234868268) (lf 11342766245) (lf 11342766245)) (node (lf 12544308436063285182484) (lf 1144034160575987790) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 17248755897) (lf 7231862344203410636812) (lf 17248755897) (lf 17248755897))) (node (node (lf 14027202705) (lf 1144013269854748677) (lf 990899681301659686) (lf 14027202705)) (node (lf 101716973625493) (lf 1135006070465789998) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101305037) (lf 103363623280654) (lf 15101305037) (lf 15101305037)) (node (lf 3244301) (lf 999906878945787918) (lf 3244301) (lf 3244301))) (node (node (lf 10671579283) (lf 1008923973335646294) (lf 118760008024152) (lf 10671579283)) (node (lf 14161584323) (lf 8265060178308352278580) (lf 14161584323) (lf 14161584323)) (node (lf 134705543946405) (lf 1022418281489170468) (lf 134705543946405) (lf 134705543946405)) (node (lf 3506491) (lf 990906277163565076) (lf 3506491) (lf 3506491))) (node (node (lf 8191075032088930599054) (lf 139648580960302) (lf 122059079090246) (lf 8191075032088930599054)) (node (lf 1679437) (lf 1144052852273938486) (lf 1679437) (lf 1679437)) (node (lf 7449927759) (lf 15235530940) (lf 7449927759) (lf 7449927759)) (node (lf 3228009) (lf 747682207518474266) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 548899) (lf 3375485) (lf 1153030366593335322) (lf 548899)) (node (lf 11476967587) (lf 963872585442574394) (lf 11476967587) (lf 11476967587)) (node (lf 121509793800333) (lf 8265123232001670463546) (lf 121509793800333) (lf 121509793800333)) (node (lf 140753327751344) (lf 140752723673156) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 5033385995) (lf 138547391594540) (lf 7305739405685070168100) (lf 5033385995)) (node (lf 90673421184014633310388236) (lf 918836583665713196) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 122609976533143) (lf 9372081014206750490710) (lf 122609976533143) (lf 122609976533143)) (node (lf 208915598835820) (lf 122055186776076) (lf 208915598835820) (lf 208915598835820))) (node (node (lf 10182836929063844724740) (lf 139647037456438) (lf 120958896963632) (lf 10182836929063844724740)) (node (lf 3825639449) (lf 1026932871938015278) (lf 3825639449) (lf 3825639449)) (node (lf 1843297) (lf 138003608666132) (lf 1843297) (lf 1843297)) (node (lf 3162395) (lf 855766402504769556) (lf 3162395) (lf 3162395))) (node (node (lf 14832378011) (lf 1135030260460388448) (lf 891820491110137924) (lf 14832378011)) (node (lf 47834058006599) (lf 9371954894725486215220) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621353597059530792) (lf 120957419937830) (lf 1621353597059530792) (lf 1621353597059530792)) (node (lf 3490125) (lf 7305658333195195957270) (lf 3490125) (lf 3490125)))) (node (node (node (lf 7158066364012550996100) (lf 117656804573189) (lf 846773497706709024) (lf 7158066364012550996100)) (node (lf 8412526037914533249156) (lf 119857371365454) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12396644407632502259728) (lf 1135019264605536332) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 2056419) (lf 124809469689944) (lf 2056419) (lf 2056419))) (node (node (lf 9961448974183116652550) (lf 119855827861550) (lf 1153035864822644772) (lf 9961448974183116652550)) (node (lf 3959857203) (lf 119852807864364) (lf 3959857203) (lf 3959857203)) (node (lf 14564384969) (lf 9298194966416557129828) (lf 14564384969) (lf 14564384969)) (node (lf 1153061709118554302) (lf 999881590177972238) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 963857191810515078) (lf 1144016568860000314) (lf 990910677089189936) (lf 963857191810515078)) (node (lf 105015911276699) (lf 1135026961187029038) (lf 105015911276699) (lf 105015911276699)) (node (lf 123709890961617) (lf 1022413882771505178) (lf 123709890961617) (lf 123709890961617)) (node (lf 3260711) (lf 990879888884105236) (lf 3260711) (lf 3260711))) (node (node (lf 14832607373) (lf 1144052852273938437) (lf 14899724392) (lf 14832607373)) (node (lf 5973286983) (lf 1135019264605519926) (lf 5973286983) (lf 5973286983)) (node (lf 2056429) (lf 124809469362224) (lf 2056429) (lf 2056429)) (node (lf 3424599) (lf 140750240268310) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 117658348478550) (lf 140750106132512) (lf 1237127)) (node (lf 126455045701766) (lf 1035951070201561184) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698569875) (lf 9298185946023162839116) (lf 14698569875) (lf 14698569875)) (node (lf 16980549861) (lf 1152999579327774732) (lf 16980549861) (lf 16980549861))) (node (node (lf 3288604689) (lf 981883683873701940) (lf 999900283486535718) (lf 3288604689)) (node (lf 64325255864341) (lf 1135030259721961516) (lf 64325255864341) (lf 64325255864341)) (node (lf 122610245066907) (lf 103363489062924) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 7674638246268285353998) (lf 3482023) (lf 3482023))) (node (node (lf 10805780629) (lf 117656804573262) (lf 1153029269094957112) (lf 10805780629)) (node (lf 139650796044446) (lf 1135006070465806388) (lf 139650796044446) (lf 139650796044446)) (node (lf 811075) (lf 124807321747488) (lf 811075) (lf 811075)) (node (lf 3506485) (lf 104466222317588) (lf 3506485) (lf 3506485))) (node (node (lf 122608365609119) (lf 139648580960300) (lf 140752253911108) (lf 122608365609119)) (node (lf 5302231115) (lf 1035947767908483126) (lf 5302231115) (lf 5302231115)) (node (lf 7315693613) (lf 15235268796) (lf 7315693613) (lf 7315693613)) (node (lf 3490145) (lf 140752387751958) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1187973) (lf 112155286667269) (lf 140752253616160) (lf 1187973)) (node (lf 12416524453) (lf 125351036829740) (lf 12416524453) (lf 12416524453)) (node (lf 48934106587159) (lf 1135032458745249870) (lf 48934106587159) (lf 48934106587159)) (node (lf 16376332472) (lf 1153018271025725452) (lf 16376332472) (lf 16376332472))) (node (node (lf 1812111379) (lf 102263507337270) (lf 990906278371524646) (lf 1812111379)) (node (lf 6936804533563976614036) (lf 119852807667758) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123710025195735) (lf 124809334865934) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211535) (lf 999913476015652878) (lf 3211535) (lf 3211535))) (node (node (lf 12550627475) (lf 1135024762768031830) (lf 17181425852) (lf 12550627475)) (node (lf 8338874188302428700867) (lf 981883680853704756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1099004218327990436) (lf 1022424878559035428) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3408193) (lf 1153040261795479572) (lf 3408193) (lf 3408193))) (node (node (lf 8191210140077751713934) (lf 981883685417205812) (lf 972891875701358672) (lf 8191210140077751713934)) (node (lf 59928820162629) (lf 8265060181606887161914) (lf 59928820162629) (lf 59928820162629)) (node (lf 7449731119) (lf 17181409379) (lf 7449731119) (lf 7449731119)) (node (lf 3359083) (lf 1153018271965249562) (lf 3359083) (lf 3359083))))) (node (node (node (node (lf 1335429) (lf 3473789) (lf 1153040262198132762) (lf 1335429)) (node (lf 12013887651) (lf 1035930179480633402) (lf 12013887651) (lf 12013887651)) (node (lf 8707800064226900869260) (lf 9371927876426256826426) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 958515) (lf 124809469542470) (lf 958515) (lf 958515))) (node (node (lf 13624254603) (lf 139647037456428) (lf 120958896865316) (lf 13624254603)) (node (lf 26941189316623) (lf 1026922976333217836) (lf 26941189316623) (lf 26941189316623)) (node (lf 999917878962077846) (lf 9371954915616207143002) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 9445872513900345131196) (lf 6789068429939049660430) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 810731505810817156) (lf 102263641718842) (lf 120959031181360) (lf 810731505810817156)) (node (lf 101716906541208) (lf 119852807864366) (lf 101716906541208) (lf 101716906541208)) (node (lf 193520556703776) (lf 1022408384944848918) (lf 193520556703776) (lf 193520556703776)) (node (lf 3293467) (lf 5903651739295679725588) (lf 3293467) (lf 3293467))) (node (node (lf 12684845197) (lf 1035953267681312868) (lf 120959568166982) (lf 12684845197)) (node (lf 98531217821732469624815622) (lf 9371981916323250487348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 893003) (lf 124805710676006) (lf 893003) (lf 893003)) (node (lf 3490127) (lf 846773497035620374) (lf 3490127) (lf 3490127)))) (node (node (node (lf 303109) (lf 10603560965) (lf 792721502327144480) (lf 303109)) (node (lf 30239321546787) (lf 138549069316174) (lf 30239321546787) (lf 30239321546787)) (node (lf 14027432081) (lf 8486466156383682871372) (lf 14027432081) (lf 14027432081)) (node (lf 1728691) (lf 15235530972) (lf 1728691) (lf 1728691))) (node (node (lf 711647915559436422) (lf 126452763508782) (lf 122056797388836) (lf 711647915559436422)) (node (lf 3691405347) (lf 139646433083436) (lf 3691405347) (lf 3691405347)) (node (lf 1008925627905540248) (lf 16845865059) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2105599) (lf 6493974567954688507918) (lf 2105599) (lf 2105599))) (node (node (lf 3825410071) (lf 981896878013235276) (lf 122060556075056) (lf 3825410071)) (node (lf 9224227824150620029082) (lf 1135030259721961518) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 123709890896033) (lf 1022431474957811738) (lf 123709890896033) (lf 123709890896033)) (node (lf 3440941) (lf 846766899831537684) (lf 3440941) (lf 3440941))) (node (node (lf 990895282853200012) (lf 10603577388) (lf 999907982081310788) (lf 990895282853200012)) (node (lf 7047028805) (lf 123151745400886) (lf 7047028805) (lf 7047028805)) (node (lf 2056431) (lf 140754334122032) (lf 2056431) (lf 2056431)) (node (lf 3277145) (lf 990900779739562006) (lf 3277145) (lf 3277145)))) (node (node (node (lf 204805) (lf 125354929872996) (lf 7969876233336327274528) (lf 204805)) (node (lf 3825541159) (lf 1135032461027147876) (lf 3825541159) (lf 3825541159)) (node (lf 5570600981) (lf 1008923970718318670) (lf 5570600981) (lf 5570600981)) (node (lf 8523800663) (lf 7674512144379207122956) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715087) (lf 1026919677798285319) (lf 120958896881702) (lf 10805715087)) (node (lf 11363716796102272647188) (lf 1144039658134208556) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 9224362949183415074970) (lf 1022425976460066828) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3178761) (lf 1153022669206519822) (lf 3178761) (lf 3178761))) (node (node (lf 14563942553) (lf 126452897726542) (lf 122060556140600) (lf 14563942553)) (node (lf 3825606689) (lf 8043618184630142189620) (lf 3825606689) (lf 3825606689)) (node (lf 1859779) (lf 1022435873407041568) (lf 1859779) (lf 1859779)) (node (lf 3473719) (lf 103364025974804) (lf 3473719) (lf 3473719))) (node (node (lf 105014032031887) (lf 112160789856302) (lf 1153035867104346182) (lf 105014032031887)) (node (lf 6107521091) (lf 1035951066443415606) (lf 6107521091) (lf 6107521091)) (node (lf 1941733) (lf 108864268427334) (lf 1941733) (lf 1941733)) (node (lf 3457381) (lf 720660609754202138) (lf 3457381) (lf 3457381)))) (node (node (node (lf 1253521) (lf 9060335660) (lf 855775199671664676) (lf 1253521)) (node (lf 3959791659) (lf 963869282075574316) (lf 3959791659) (lf 3959791659)) (node (lf 12618104419557713788998) (lf 1144052852273938510) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1007707) (lf 140750105968652) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 9060335670) (lf 972868785957175334) (lf 10403094675)) (node (lf 9002857884217955877012) (lf 918836583665713198) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123710025162911) (lf 1022405086275698708) (lf 123710025162911) (lf 123710025162911)) (node (lf 3326223) (lf 999917874062229518) (lf 3326223) (lf 3326223))) (node (node (lf 14698373275) (lf 1008926172358901850) (lf 120960239239248) (lf 14698373275)) (node (lf 5167980613) (lf 1144013269854961716) (lf 5167980613) (lf 5167980613)) (node (lf 65427854647335) (lf 124809335046180) (lf 65427854647335) (lf 65427854647335)) (node (lf 3195205) (lf 140752387735572) (lf 3195205) (lf 3195205))) (node (node (lf 1297089471455625232) (lf 1135006072748081204) (lf 122059750178896) (lf 1297089471455625232)) (node (lf 12248998395249496195084) (lf 9371864826031473524794) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17248936145) (lf 124807724646468) (lf 17248936145) (lf 17248936145)) (node (lf 3285391) (lf 122058408411162) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p34238 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ec03e85070a12262c4bb8963074e23141278911089a17dc2c489af0732091c2c090810aca43b2878c553008e012484385830aca43c29bac27d05451f0e3e188270fa2146a9b9c4b30ce14dbe03b807b112e4dbc4d785f926e30ac4307536f8cba231433e8673061e48a29b6c55b0ca615c29b5c07700f60ac29b4c8010fbd1b8e40786e300d54cce999806aa6cf19142e9855305fa088c2b4868f26cb1f74408881ca6c7054c04553618916123c0fa5347a68e12c2386c8130e194d7e25e808aa67b057499e480590362014316534583fe4d143884703902a1c0a9aec06b01564d6e9a086e0a6b303d4092529582aa04ba376d2950dd94d5e5318399147d4d56221808aa6a719743328beea6a30adc15e8b56a69f0c34415934d90221d729a5c64d100f2044403862c8ea3206c3a847bd901e1ef29a4c7210deb204c37a53478f7a4d164078724a68709fc95547b9a6221db22c0c66308fe1ee42c05341902a1bb299fc15f267b03ac045533181da022a317c62f266219ca99dc39912b94ce637688150e1d4cde1bc84689307260c4c0808aa66b01ac21c93338dc6203c3d253318b7e183c30680ef265f09e4158472f901e1cba996c9a71356022a995d22706c14ca60b0808aa64f09fc194468da45a191c2cf868ca64b113c1b983a6a6470b3416592c4a6431dc43bd87cca63f1a043e25261a4c21f0a141c27f050608aa98ec0eb04111ede40887b6a6371294904531982c209e498bc0ef01154c563bd8770a6271d7c988c8010fd14c3e15682a4a61b20943b3930b8cfa1aac3128324a6131f4c28e5307a4ca205a955c68125554c1622684c2a607206c3e945858aaa1612980c5c50c76137a97fc3990b014bf6344921d0686487c16582cd25911c5e4098716a5f71c9c372c6e500d5487634485cd050e0a2490e47658f9e1d9236ec6dd0e751fee2f1860c8b631fec2d852f98bf61ad297bc67b0cbe1ab2963c6890c7e0b2c16692c709c14bd634484db0c7e0d1236ac6d510314ace33f83d90bb24aca979c6450d294bc641387c28d5f19f4357418d8d120a240c68342a5df17cc35752538d12494a349c67b0bb60ab434983650faf206440d87768f3349843cc47c58cc21ab2263c67b104a20a436e86d5102e1f1426346d98db21f5a263c4c7098a167c30e868c826f041409b52ed894a120a96dc5db25b61aa2975c68906a21ae2974d2a10e894b9e344818925754b962fa92e38cfa198435552e18cfa1a3495792df8cfa19742f686aaa5bb176434bc6470d2d4b6e9578692a5b309bc2b947f78dba1fdc2d852d789fe153a3fcc5b105461fe440d8746a5ab16c440b88270fed09462ae856104a11f2e36c87caa56b1a2495a52d38bb24b4633e92cd0d1a4b3e40b86dd0f8620943bc52cd87ba17cc33e86190c3a1aa492f84c2a597206c3e252c987d64b1e1f48036a58b0f9c1f18036a5871aa492fd25f0f894b063f3882aa57f188c35452bd8abe158401b52bb889e141427052b98cbe1aa295bc81f0f2b20043ca52b586961a92959c8290daa1f1441286dd102e1a3430e84c2a563156c32b85e50ae54abe95088248daf19f436b47698cfa1ac441486d50ed20a0495547e790221f9a956c281054516161cc85848f731fa440087b88daf09f436b474b8b621f2440087fa8daf1ac441686d70e960ab415152ab857a0c92954c44908fd1aa633e86a8a54b4a943e152a7904a4a964138792a5471f0c950c827102d4a7e400874aa53b03f408f529b80b2093a372c7ff0dc94a661b583a88603011c1378215046d0bde17b863506014a5e02c8271049d4a5640a872282d7113c26d416982d600340b45293820604043205291858a0cf2947c5350a66184a946c4850c814a2e022815901154a262ae85870b9d4a1e10a8234a50b195417d503380b60dc41d35027a04e40cc12d902aa04f09841339026a5070164139808aa5030f942e7527f863e49f632a82fea4f70bac18f5279834a06ac17f472d902a1cb293ac26f24e949de0ae8208a4eb016410a8252a4e7016413882548f0f204c3c346958dba205c34a52718d06179432b869ea4df49bc34a88170dba1d9c40183250b5a18b2937c59d0b4218b4192926d900e20443b5526b80fe12fa3fec7970b621b643fe52698892129423f52678306061c01b5265904e1d9a931d2490a35498641387d0a4bf1b544144401885e0f5c200521ba436138291cc5530c9a175c91c525d86220d8a92dc2c505fd49662a985d5070611cc16a856aa4af129428d52558ab615c2929c33f068218d42dd86a4a4a31c4440786f8a49f088c1548294a49b1a1c1f284de8ef319f42f983dd0d52188c26146db8db61de2925c3cf0ce1492691287d0a48f1a4c2d08324a48b0e1c01b52438c92176c347523d8cfa490a91ac67d247a1b7440b92350ed21b5441492438d5a1abc30c859b0d1d48d6193861f24694906414923f90361da291ec67d0ece209419386250d5948ee15b8324a47308a42b55237885e146a91ac3290b421a3a919c67d0f861f1436e86d5102e20a4346859b0d5148c633e85f504fa1aac917c5b11052206c3fc522d8cfe112c261522b86d60f1c329838ea4530ab42fa83610d56489e3ba9225904e2092911c5db0d25488636c882ea43f137c31f8342a43b137c90dc45508ae00da90cc371075d485e1eb83990851) (ReplayFast.packedGroup 6 0x4bba192c68106490c9e340832686571a0419544c38cfe130a262c67f0989132633f84c88ad3154c2b4456b8aa615aa9c6c05b2719456e2af915aa52b015c94a48eb8d0a23aa992c05b26494be634292f8a74b09bc94d52d98ab64b6294ec04525394a6602d9298826f015c09b53a38be64ae295dc687257505ae343816aa5231a24948528784de4a1a129c05904a5095e02c82568757016c1d543af80b60eba1d4c05b07510e9e02d83a6875b016c1d6521980b6486235bc6850d6d1ad634286b48d731a1435c425580b2095211ac0470469137634384dc89b71a1c26d43458d120d12270c68709c1136634384d889bf1a1c26f46a18d061a82110c56104410dde2af83768183015406040c580aa03122c7c55d0b1d04c602b81308267015c099413580ae04d2061c055018502fe02a80be816b010c05a411f808a047a097c057025d15ce2ad85728aef156c2bb458d8aba16322c5c55d0b1516262ae85888467011c119423b808e08ea11bc047046d08e60238238871b01241c6438b80920e2a1c8c04907210e3e024838e872701241c9433d8d120cf219fc689067d0d06344834086871a241a152438cf6490a2bac55b0ae915e62ad85788d4b1a0c35246a38d061a8a34fc6830d3d1a76341869ca6eb19ec9ba4ea5808e3a929d0c5df26d94c06343930084a30164128522b809248aa366c6cd00314e7e29784be817b02f4051939d814a173a9cdc06b022e1c0c3705399860e3e929cbc3ab0abe0dcc32053958c82043c9ad53938b8e0a241438641272311442298036a71f415c8c1851923114d6e2e385c5014e4af2910d0c5220e0c1c7cf5097a0ae45441af911ca0fb00ac22c409b838606f404d80b48d630c449ad8229212e15f483e442b8cfa17cc21586b10f3f48843cf538d86e20ea29c5c6310ce14e26329855b0ae619cc13b907ea6ff194c338537d8bae08a414a53758cfe19f46555227a44e4dc602d849ea6bf154c2aa8cb6a61b0f5c217842aa2cb45941af9078a607197432f8c92a5e73bb414f90eaa173483c85c856523a515c6329924b0ae14a3e83085652051489e24f849b06e60ea28adc3cb079e0dda878c4bb26bd43960aa81530ce941fe33886731edb058418f4ea580e6009c11b49779ee23a942138f6c8ee31dc43bd93748d2b19ec34a4819a60620623b3c67b26191b7636e876691cb1d3c16c830f0ce522c632285d30d1f19ec34748258aba25da3f4c7550e8320043a0475da14a3d8416a91508d574d3440e424f849e16f403b807b26e1160e1ee922c8b0334246b982d51b85093e2c0804926da18bc3ae85830fd21a9c036801f00f6093c1aa897721d622c42fa867b108e198412386ab133a20942e992f2915b0d1c45647e98b0601249b6806d003e01ec127897700da01ec00f824f0fd222c645c87b9117d1fa633d8045008e1fa4472890b0caa0b1433082fd061e48a444848ad808a011c32a925a8fd34b7c41688010fd219742fa8847048e43c4871834711b9211e484864511611ee632288ac8b07211c036807b003e093c4bb804926da160c97c85fb11d60d4c28081e303ae1ee2498c66724dd1ee603b80450086006c00f807b00fa06ec158828b0c264df42e7458380da01ec00f824f008e012448a88cb134e26cc1aa89370aa617c4332824721ca41fc140856525561ee42c14847a2b623ac022804712620d44423515b808a011c47889318caa4dba3aec58100924db4036801f00f6093c4bb89310eb9434e9138362926301e4168807b063e24c24c5c71702c924c6036807b003e093c3248931117222b445f49318c9219ec4588661062248a486d8247112122c6484890b115b174c970475d80da01ec00f824f12ee01249b6807900ee18bc3ae928f00f20b4403d831f00da007c12789151196269c4d98311048e262a3aec06d00f6007c127897700f20b4418f85810c5e4dfc3ae891506aa232c86989b28ebb23ac1a9886500da01f401083ab00f20b4403d831f0eba228c45f88b1115a0c441cc915a8ebb192433d8691102e1d74413890b12621d9c9c3c28125551a4633d86908ebb207440b8811104e1d743b3923b11ee19941239166a4770a0491d537f80f601249b680770c5e0ac49bf92f90bf623ac30980450086006c010938906620cbc0dd85cf099a4e1a9c4c0450086006c01081c30372133c19c85cf270f101c1f6537fa6fe269a9c2c5db25c14a3e97c85fb11d6075c158928f04114e0e11e82a905454e062fc860ea6ff01dc03d82b1008e232c44d82ad0452424a9bec40708894c3634792a1a5424c329bdd37b22e91e76400879ca6f715948b446958d2a1d9a9bcc8230db60d829adc22926b54dde1678640a1a7091c18890d2a6eb20c496f536f858a0d1c17f535b8bae154c32682b5062215a416c87df8fbe20043aa47dd8fba204439f526d855a4dd28b3c2b506220c2a8abc2ad112d43b694f876ca1ab49b4316509b873246fa3a2c8270e8916062c080471b061604024936d1346385c2b28e4aa103096c6cf49b9a6b601aa475c5fb0d6d1606488858100924db447589a29317011c024907d21b2159486a49778bf2162a475c65511d601e4023804900f60c4418f9167213615948ab48658a124be22c0c04926da268c317936f13724be42fd8671094616044324963a4ca1dd22c0c55300da007c01080470092)) (q (ReplayFast.packedGroup 6 0x536e9a080aca9b30244055816729af1c5c37554d58132037405f530ba44a499498554d38d0253442d8876d105a4c2aa68c6210c52533e35494cda4820c92a65c275046d532613b8234a98f0ad418882d8a98b04f4a5b80fb0df21c4409254c3813202d2a60c44f093552fe86a880aa927524c1b04567a6ca159aa5ec625064952ee07d8122a97303340659038a96f024c05c54b581b2033c75f54b3807a010401f8f408f531f3c3d454a784f2529aa58ce1b1b2a15f471d54af81ce4cba89bc6e10f9e1662897d03b226e146489742a585020a9291dc3c7247552b6105822aa9570e3c20d54a98c922e2aa53c0e10561529613c94a381060ac2a50c689058a19541a185c70c81527e224846ca93b054409a549b81be030aa4cc117292f1c0c38754958bea1aa2a49c73d0eed524615a945aa91f099c37254738baa51caa46c3d90805522e0828130a913188c2d384c2861b0c4415a830ca90f20bc410923ca90b128c3385483845219342b454818bea1abaa3fc7cb28fb2084a3dc6470d21511e32c869e8d6f511c35b869ea8f31684347547784520b62a3ac44b098951ce1c1856aa8e30d6ca2c546f868e4a42a2cc34728b151b61629393252151ae34792af0d5951a69c98342a8cf196c92a54658ca64b62a31c5ab0985518615a864928b5517e0a7812ea8bb091c1515313a6260c2aa2dc5550cca201aa2cc2c5067d515e2fb9246a8ab0a241a054538c921a42a28c59d0d1d513e3748816a5db11249764327857a0c9aa26c1550269512e3ac862ca89309cc12a46b78b661adaa23c6350d6e170c19e5445855a0d82a21c2c505f551060a8812ea87f179c1c7543d8c8e4f0c951921ea87705fc97e543982fe50d2a1bc44908d150d61f284e909bd50ce1628640a6674ccc21a541d889650729d5c3e5275550c61ca8498a847191c32f84a528461472a17c641285b0dbc1c5542b8d1e50a695786a8a84f193c403541d8c8e48ce9ee9233098620a4a0e54258ef61e92a11c7d30fa21b5491294218d1e166c354541fa44a130ca0ec5a70d511ed61c1864b089211a43d687b508fe0e542c454178f96131296cc5890b1a16cc96c94172535506e10c8232a8331ebc4105417842a15caa0ac36b074d504e9e1842f27674ecc41054118d1e503e98383268f631754252864b08920e0c23483fd0f2a1ec29e7d40f0ce113b627693cea81f17f41e58588a81b081c2a8506d89e21a72834d06d20d2109c764540b82b20c7aa04c21d2535501e96584c2a80b19c432a831ea807179432b869c8713179c1c49254a803201441453ff8f961caa9e9c5e527a54ff61c193e8a7f704149fcc153025d4fde32893b0a6134f7498453f5868e0d0a9f9c279063d4fc623f87b70f8d4fbe13086e29fbb0adc1934fdb9fb611ec7ee53ed845223929f5c0a1018945968b29146a4df175493753e9a67a487a9f3c8292596487a9f2c5db0d1d4f8e2778550a7c30e0c8eb53df89d2106a9eed2cb0daa1a329edc383094a11243258468a7b31b3c37b53d7824e4f5638686d2a7a7195c92a53d189e21a829e7c5e90d394f3605080bea79716e434e5261a4c214729e4c469278f1ebc3f053c589d61a729e1c5d90d1d4f062f484e70d394efe9518690901b10bc40653bda5461a3a9ddc0e301854ee63ce87c8a76f17a434f53b589e617a435153b38db2146a9d8c5e909e61a729d7c44d275b0f6426153ab89c613629d4c81f0d1d4e9e13a823aa6cf1944339535987ba130a99ec469264f1e143e35305806604ba97fc105025d4b6e2ec92e088a7127c24c8453025d49ee22784d8a4df0e0c2b3479b8f361edc23f525981c2030a923c27d0b6148ee1b583aaa4531f2c26152238d9a1b4a90fc3d92459239632688e4a43719ec9b352178cf64b6a432c67b24dd209e33d92469037193492c40bd80aa02f2346c67b0d192056343921a902719f491445718ab615c2408c66325fd1b5e2fa86d6901f1a2490f480d8bde485a405c68124752026027935890071a14432480184f24cf2141c03f05051ffe34093268feb19fc98247f18cf6488a3f7c153063d1f1633e87c48fb309dc93d43298d020ca22b3c5530acd045e01e8116845b00fc116422b807e08aa1c2c041070902ae01d80aa815b00ec05640af807602ba093c04f024d049602781248253013c0944123809e048a05bc04d016d02e602680b884970144125424d80a20932124c05104910e76029839c873f014c1cf439b80a60e6a1d0c05307411ab633e86ac8e7b206c39e46e9904e1ba2373c8270dcd1ed641387b480331ffc00c47378ffe1cda378c7ff0de11eee3ff87f08df71ffc37d47a78ffe1e9a3c6c7ff0f191b4640786d08f17203c3f74781901e1e0239ac80f0e691c4640787108e0b203c382477b901e1e2a3acc77b0eb11d0e3bd87428f671f643dd47af8fb21eca3cbc7d90f2d16c640085b08ea720443a9478590221eba3b9c7730f091fce3b987f48f831dcc3e047ab8ee61eaa3c8c7730f211f3e3e787f28e9b1f3c3a647398f9e1ce2398c7cf0e611b3e40a86ce8eff20543bf4719902a1c62366c8130d991cce40987328c5b2034316472b901618b2394c8090c591ba6401862c84271cac10946e78e52084a035c6e900d51b86373806a8dbf1b8403546d38dbe01aa00cc6d300311b4636880188d9f1b3c00c52ef8cfa) (q (ReplayFast.packedGroup 6 0x446476a81e7017d59860a8815d2441597e23d9415222153de08694f6acbb118cb1a8417221d596e06a96599ce2595e0d69116acab02fc76a5653a22a594624783a6ac9f057c0769616ac9b0354889564b8242009400e8031018e022c0b0929b244159262099116ac8f545c1cf5645a4a2048ab1dc2590062446c130963aab37566c0ff56438a32444c1e483a6ac83105cb148e70ac7f4454337911cac7b009400e83cd266158ee94d90c4ac7319b4084563784a64312b1ac4630716443ab19c36b078e0e2ab18c411088958be1e784beac5b06a488b562b81aa0fe40565629812202b29a2c13d268a0492b13c273063d58961e7808aac47072c1045621811e032405c561f8bbe183ab0ec6bf11d5586e1e583a690d321ac434808aaa0b014ca8256198caa0b149465617803a009404556158036008c04542f185e20b8c320560583ba5812acec3d12b39584e1e88825075158461e8848b074d08de171823685e7047c17282f30c81027e04e809f0b9d58162469604ac1f0f440aa848d097d56561379594ac1b109c05c560b8102022405a802f071558261b4857d0739581e0ef93ccac0b0554a4556038086039404556018e3a1bc405655ff8cc20c4499586a8abfb0dbc1c855fb83ba522aafcc47b024910260748409013e02d214ec0f705aa045a149c2930b420a72afbc035046d57d609e80fb268a048aaf9c02f018149ae041926aabe3096c105822cabdf09dc2b955ed8bc6108aa0ac3c7282957ae129802d018157a602083bd0dc9579e1e694eaabcb024c05b54c59b4e0d7c6e14e019c0614647004d418196531269fcd410a3234faab5c44b2ad5578e0658cf4abc333fc0a38d5eabaf04ec07a8122aba7574c70a83bb1c5d4206aeb90811b01577e0a581431a21577606895db812202aaa65c55b0ac2532aaeccde30a32379aaebc26704c235aaaeac041007e35daae9c3c3077e382a670c0d101b23382a78c6e30dbe1bbc38194f0aba300f40208d0cab9f0bbcae255cd81320302ad7c3cb2b5d572e6b18e2b0a3238daae4cd110a32343a685cd0b08c637faae3c0d1012202ac376c6ed03fd57162ad85611ba5570e2b28d58ab8304f409255bf80a6013c69455bd8c7615742af83a9093956ee6b08e290a3238d2adccd592b6f118c6af55b5889a1312ad9c55b0abe0e3aad8c7cf0dc156be2ae855f09160eaaad6d23f064938f671e8e330a3235a2ad5c40f079a0e32ad4cd811a320b546e855a79ade15946e355a59ac2372c1af8db4830f03a42224183830e060c95e4dd384ee08da6ddcd691ba60d7c6dd55a384e2094aad0c6bd25f105e60be8179006d237e02788df1d71567e0aa848f0265567607684449de3195494e4cfd86d60e3a46fc0531de6237c24b8f0a91bf237c7818cfd2b3204ca67eccfd01fa3a9c0298ef32456118c77848df80a63bcc0288ed31e1a33f40aa813301fa1954915866d0ca63a9c7788edf06023b3416a856511bd33f60298ef319fa33ec3388155091e54aa24ac4950c81566e3918703022d56660a98678ab2f09cc129529d829e4a72acac21504652bae324864515d5564e16582870679428673e90a1051e4462ac8c66b0c81563e0bf84e925f9563606f93ccab17182430185ceab13560c1a1558787ca138c26e55858312560c1a252c78c7e4b1aac1c5cd050e0a2440a558187ca1362abfc277047555f60188236aaf720949c0954f04e25552abcc1e30a2155de37d871ca88f17841a49446aaeb197c2269232aae708a4a254617889a55b230ac6170b661852ab8c5e3087a1832408c555102155be31f84cb09ae48741a2556d8d1e4a8c9ac556b8f864d62ab4c2b50cce1ba2ab3c15302694b1e27083eb258d55962278498aac7135c97e556187ae10a2aafd2e7031217341a2555da44a4b7aaadd31510621aa2aacc4f702d5555e13a82b0a75713dc9d5555581de0ac2aa9c6a90b520c92aa8c3fd085a1832aa7c5f90c1955362d88728a897531c15a944aaa974da43e447978f2e1f82925d24b0725552627c86b4aa8f09fca67554587324e8c416879d0851550e9ac95418f96208434b496392c60d82a9fc27f064954f610a929aaa77057ca9cc0ed041154de91286a8aa6b0b2408d82faaa6715f4909553182b612faa97c17f2a5b113ca1a546d8d1251b2a95c133021304240838640802b0054006842701720e6c37fc7910dfd54a60e680be884b547c369441d8b66170420f4419884a16e420e440d883210342e75527858e0c7aa92c2cb050e0d0aa91c57d0495548639281feaa3f1c34091551d80760354369551b85de047aa8cc65b0af1545e3c88714aa2b014c0278fc08e9b1b84157c74d055d544e28c920ca80b0f440448087280954460448085097d543e0918013049154360ba84da963b11ec58e550b8b66170421054d981ee5362a84d1432a0f06bc88e550587721b8aa81c6490d1d540632c86a4882b102420a85cea9ff099401f804f027e1b92a7ec14701ea11ec09354fb891612faa7cc40f0889530e06e94c2a9ef042c32054f581c60302a79c537097d53c608b800d015553be3298572a9db1bbc05554eb881e0e2aa74c0a30181539e24b83a6a9cb003405654e38e1a2022384c7310e115386183820b0499536e04794daa9bf4d0437b5497822e525c09254db8172536c37b54dd81f6059c09287110e35) (ReplayFast.packedGroup 6 0x81e10396111da94886910910eac23000c04095e980560302a75c20b0491488688b8003011200cca75477b80820eec3724207819603ccae087130df61c3c9a0813d009e000c04080892c7600cc9a285172232046488883a70916445428c95e92226443ca7c91168233145c0498081011259e4889844507de02b4b248e70800758ec0798033040e03f47cf804f244240dc09e800322261dec76a80cb02324454b1280e91ce200ecb0891112c6e570438986e50766443caf39116ac6f11d488c852b24d55846001911302324454019961122310466b1b9221206e1dec76a80cb0006444c10380fd1f3e04f4027963b01e600cc08c9111222e579c88795e90e26596208cd221206e1dec76a80cb0006444c10380fd1f3e04f4027963b01e657e41db87130dca57a401d910f1ce203a408c5637a44240dc3bd8ed50196000c889820701fa3e7c09e804f2c7603cc1e483d1079a444488a910f2bf257a4389477b8006444c10380e30ef639c40d991168ef7081c00191132c4a445408c910f01fa3e7c9109037027a013cb1d80f3006603443bd81ff2bd21c4c09295f908ea590c8885625804a00740ad83d101151dee08c910f0082081c07e8f9f244240dc09e804f2c761c9439386e32bd20ec488a815b2c2d04660019113040e0f3408c96168007488481b820701fa3e7c07f8ff12c7603cc06c96772cca39c4b3f8041221e000c06e877b222a14649a284752cbd1dee012801d02b65892001d67f0006446c1039677244240dc06c80ff1fe200c476a9685222259e421386f90ef658dc1ce5685acfe01048878033078e0e2cb3f8041221e03ccb1d820701fe3fc407e8f9f244240dcb3b96651ce2105c88b567f8066081cb3b9221206e036407e8f9f027a013cb1d80f30da61b943868727024a11d4b3f9111074e0f2cb409114ad070f2c04556818a3207fab3fc20701fa3e7c0799221206e03fc7f886f52c7659dcb328e7101b24464b3c8ed529aa07ac886567981265832b3bc3c322355996048803b01b204f402786d30dbe1c3438b9341024604940b381652bba02b4226934326424eb2b2cc12508ea0e9ab1ec66d25254886b1682079e92081c88a92212cfe0544b2c91132c7a59dab2cd2212cfe054410391151e92118c887965900a601348888ed5078e037cb0b56599e9248840828ff12cfe081c88a965922360f14b32803d2c7600cc36f93412cf2020c07296351ce20fbcb1456799e9200ac91081051fe259fc103911508c6443c88b966522360f14b1d9659007a1b4c37a8151004a007404581ad078e39c488880912c1a59e2b3fd6592442446c10391152cca3d2481b967f222659dc28c803d2c765a041e391112a0a5482b40d1170a3204147f880332c6a59741f78e7101221bb637680acacff488408281b91e92081c88a96712ced59ee06580d11daa59f47385659818e4884012801d2cb2022c0a890370196034476a8e712cfa4462b2cd659010e00ac910967b1ce2031c88c967d1daa032c81b853303a20822b3ec1e729a959ee06380d1019240dcb3cd5291da9596688980d901aa596481b564d88c6443c88b83c72c665974207964d1ce1488610391151e924884b3bc463221d53f60ea94d4a4433e7c88d8207222a59947a494fd244240dc1e2967729fa013cb3c5677a9fa013c01e963b079a444c06c9676acf3445c1e2803d2c7600ccb1a965d081e39c488980d12cef1464b3ac6e50f7e12c2a7ec03308ea11ec88883c7074d4886b2c92211f3e446c10391152cca3d2488883c7078a00f4b1d80332c6a0e3c2b194fd222659862079116a9fb013c06a9136a4433e7c027911b040e44541e296651e9258ec019922129fa1c3488b81ad1ce2547488983cd081e58d2910cf492236599410391151f3e013c1e2803d2c7600c4b1b92211ce2598476a96712226109c06783a12ce71e440355671806659be1e6966d88220e2ab30d10d03a65352910c03125364882a71d4e30da548867cf804f2236081c88a83c52cca3d2401e963b01e64884b30963d063e444c16880d5273558de2bd857d2c6d081e1039651a2220f2c01983a709164462b25c6e52c071c9c0ff4f6d80665942103d66522363d2401e963b040e444c1e88f6d1f3e0554b0b80c72a0a1c94b01960f22313db67a4820722260f44b3280f3004a00740188f6d018e592c045812302c21c3c8838703022e0b4416a823321113db67a4911b0772014cb32803d2c763db2b34c0e3017d081e6d38da9040e3e7cb2dd11d2c9f19a4084420780a6446c1dc8f49007a5994b1d8207206e03647b6c6d30e1a03cc09180532c76446c1dc96651e9200f4372870701e6045c16883111eda441ab01c517040e40dcb3281fe840f599488d8f492c76009400e815f2c9e444c1e182071f3e013cb3491112cb6580c0458e71018e037ca8e8ed50dea109c04780b8acb70f3c887965b007a58eca8286ef222e06b40cb8e711fe20244b155669a2324e7e1e5815f09164e7a103c15f004a0074b3491110796123c0458207097d59a60828ff12236593c889815f2cca3d2401e963b004a00740199669221e0f3cb01808b1ce2031c04895052cd71bbc05683ef071559a602981051fe20f0c01e963b2cae39c4b33c09101aa26e4b1556659e9204ec0a381451f3e4454b329106ac9f0f44b2756659b4e36a4b1c5663884e)))) (q (q (ReplayFast.packedGroup 6 0xa8c94f875ea70717e43089383104956260c49588826303f409856a78cc2489493286a90b524aaa2b4c5d30c8a15a2964c3e509b90b2631f82c925921382b52c4fb2d471394b50d69d02f25a7e26d84dd08ae0fac01b569d88aa0fa426c569b86e65a1ab4cc2ad04fa4df2b4bc28111624c1c95556958d1e205c9328661255616a4a155661902e16a4b30569389ca50ea9d5c44f27555a460ba84e0ad1f1d0c411568d8cf25a2e2a28614a6ab11049aa553f856e54faa34c68928d148be33e922eaa3f04fca8f42f382b20bca9c9c68927254e5e02d93968ed317d43b4555b8cc2556ab1dc3c52c7550de3239436ac331a24b0c534581f64d12b32c0fb2cc95a2609e81fe802b033c00a55458be65512ab1c4cb2ac553462d194d0a7d3112c9f453fd8c964ff2b43c5fd0b1147d602b91f4853b051414e5679819e59e2b06c0cf2c1958261df9608abf30504afc5685827a571aaf5c0e12bd5536e06494daaa470984a9142138ab2084a373c5590dcd44461a69110846f09dc11b560f8a56583aacec5452b3952b612d94acaa370564a8d48118bde2042b3fc5df2a9d539e1e494e6acf709d411a54b9819e52e2a5ac0db2969202609d880889db1b1c27654e981c253a246fc04d11bd33f61e38cfcab9b0374ae65677879e56ca9c6c3c9271918be2db862ea74b08549d25299878e4a62943c047250d556eaad92aaa45f155491792deac230b24b08496392c6202ab36d31510461a42b31c2030402022ab30d2650649597e1f284e909b959762fc965bac661622b2cc59b0b42533a994c2792651595e1c6802f0169595613a8232aca7549494d5651900a1d6c18554e38716538c1c7564d87920eb2b24c089010e4a6c0188132ac8b013c0a086e2a8cf08cca338234a9470224a51539d81c20304a74939cac870f242c4564181c658fe0f093ccac7709b4b1cc14d0dc558de07093ccac6b0a7caf2562d81d258dab12c3ef2c65584e2089632ac230b1c01b5585806a08d2a1fc36b2bcd50ce0718444a66320540c58036a4f717641ec83fca3eb054499851158d7e4be2889c68928654446279950082ef05ec0bb92bca21f0f5c1fe44ed8ca213b2883c3c907514316a5b80fb2c8940de41886ae9fe3137426f844f0a253e7ea1f84209e9318fcab795849dff3bfc8fa842723c53b562fc85889ce3137c0e584d89b5317e430843a18a0a49ea103c1670e2e1c0208cc1c903ae1372001cda71b52081c7cf80032cb64452001c11908ea58941038f9f01fa3d2401e81051fe2000c044963b00660e84b09963522260fbc88b965d1ce20354b1486ef0dc6014cb0843a1876e0e84888426fa68258a208cc11922220e84b1282071f3e03f47a4803d020a3fc400180892c7600cc76a9115206e443c883826f218a0144b2696350dbe0fbc88b93412c81441e81b910f1daa445408c9111074258941038f9f01fa3d2401e81051fe2000c044963b00664224b26963507de445c20b8e712c521bbc38286e3053a014488382732189446e2ef8572a06f081c7cf8ed5222a03f42318f489dab0464b2843a1840e3e7c00180890066446c1e29652823304641dc911a823344641038f9f01fa3d2401e963b00a658940018119218a09bc8448273220e04147f8829d0e0e1b94040802b2cf640dc0e883a12cc658b488943a1840e3e7c07e8f49007a58ec02996250e0e1b94b3d903703a21c043c38003010200ac1cd8369221e58e4b2a41198006020401581191daa02fc1038f9f03ce446208cc119040e3e7c88681e9223104661038f9f0006020401583a12cc6444c88c82071f3e04147f880532c4a03f47a4803d000658ecb16903701961b9437187270dde1be408c81feac5b000c04280810a6608221d0c2071f3e014cb1280fd1e9200f40018085010258ec1d0801707361e1c36980cb019e40dc8899613222a151410443a1ac5a0e842be911aac73000c040802b019e03248898e712c6f104405a562d840e3e7c0828ff10126014cb1280fd1e9200f400180892c7603cc01987890f0e1b3c3698369019e032488791132cda39c2b12c2071f3e03f47a48da71b52051c0a291152c72441aa8fc3192a3e1d82296d5b10b29081eb16820708ea000c04480852c4a445488c852d040e4464b168475000602240429625222a19a425f852f212d14b6339852d097d58b6b1f9625840e11d40018089006611ecb08c3a7222148860479636840f081c81b92212c5a3d22910d611222a4884b09c003011200cc23196352cc2443ab08d611220e04fc1039037244215140908003010a020404480f30056009400e8031006608240b784bf1fe24e44092870f26821c0cb1281d5222e06a47a4829d211212841379612ac4b3fc42a29624ac6f032405656259daa024c88b81ad1ce2032405683ef2b39584610390372442151409080030102443493b81d7005600c400e80250a8a000c0448085097e4e4413980332c261282910d113244204ec09f81411e92441c88a8da91b4e58f2a71c5e70ae548869108f49040e58b481b5221807a013cb1d9611244259dc372522181aa39c41039657206d081e027963b027a081c7f880ff1e9200f4910911301b259dca7156118e262022910c2071fe203fc7a4813d009e03ccae08713244200f40018081011258ec2319115222e14dc22284131ce2446c06883bf0dc9) (ReplayFast.packedGroup 6 0x525e09d9496afb305d40f757d789fa4be2a4bc0f5292d5f561408324a81f503c34846a389e21a8abe9c4eb2f0d554e9a69552afa30dac1c657cf885a1842ab0c42f2ac15f36216851aaf971a042fa82810b61196632c86a0a63f0af4340844b263d5f16be2882eaed75dacbe157c9878a1b8abe3c6a925be17cc63d57c58db248da9e5c3f90dd9136e26d84dd0c664f2abe1c5f30d515efe2fa97beaedf0af4bb757c18b72170430757bf8be62c9abdec43d0c290e8e2fc83a30b111cae2a983830e55495627297868cb7156415f86e8870f179c32d9255070e15cc11792452722584408d816f025a043abdcc5e7258a5ee401b57bb829e04cabdcc38708355ede2ef96bb8cb65aeabdad65928551676225859caf630094bd8579b8d2a0c922ced79b0b3a168ca1557b38ea60b62bd8c071023d5ebe13c928aa89f154ca2788b083170b340c5833eaf5b015c02a81ecaab709fcaad57ab848e1dac9a6830aaf53112c2248c80af4f20ac35457a5a7864abc9d157a382a604cabd0c2810fed4c7e98f94631056168c403579f84fe1fc49838324a4a70d2c92946b786961adabcec68104fe5b4a273c3e509ce0e82b69c3d72da5557e0c48505258e557abcdc67b100a201c4149799903a5082a31c67f0d5220aca3188288fbf08a4a4187df05bd533e2fa8281299d54061a69500af2f201cbcac7c709854c9e236932709855e4e33e85550bda5532bc8d2650fb55e3e32c834d0d3d1fde2fb83d70fed5c4e1ee9712ab0313a4ac0578d903a1e14236578b870e0dda0bec17d07d61382b78c5552de10f4e1c883d2abd709c4af5578981be02fab1ac0cd2c695e1e0ba977e86db0db4afe84e0ae7b5cf4415578587260f34308578383125dfabc0c5e10d7a1a72bbfc50502d55dee2f99764a88b1774a2256bb8af25aeab66c2e70c81136626c81a309c1517613e82ad28b9494e0bf84eb24a65b3435986a10c6618d4bbd577d889e140c270577b82fe13ac1a197798b9a137aa69c047008a0bfaa22c5f307ae534a3ebc7d728895dde932953e8263053c098522f8bda48ba9f3d3e70d59596e2fc965a8ff315542f882470ff14b0e961921eacb7596c92a55518baa0e0c1ec85fb0bc2487c3e487952aa15dd63b797738f96487abb8cf7d2412118c8eb5463900e4b2ca31462d8cfa18b2bb7d6592d295db60bf965eaed317d4bb454298bea50a2a49d699055a524abb5d25f26b1554e3b595528c5b53443168807262a554e4159552a9a316b4a6840a183ea07c405080c0aed317cc590566dacda202abb3d18922f6118c7b057658bb650aabb1c63309415d8683b916306be450abafc27105615d762aa83dd2de15d6e1a3958eaeb310ec1c7575782fe4872baac5030d695d4e05982b0ad97141c1a881892d954bae28492eaaea3141cba7c1752cbd5d361e68392ae970e0c61057498bb23132930d2610b055c1e07a813b2e0d4f569ea8124874b0e942c4574782be0822ba2c3cf07251ff63fe910e8f8710bc3e1921e8af301240238578ad775aec2b9574386a25cca9fec44b27f95d061f28420ae7f2074b9ec78508d15cee0ac811eadd7176c9f282ad04fa5bac40f573982fe0d1c0df57378aaa17bc1ee85b0a49f177c308924f0ae51d66348875910455cd602d9391092a043ab99c17328b14bee0ff805125f55cc655982ad16355cbe06b826b2c955cb61548610926319ec15e8930ae570b24b94c5c50c81219615e864710c95c9e32a82c527264fd2ac3c4e32b0d0b2616382c8ae4b5844320572388925b92314c5ad0c520c92432c44910c95c865698583157d5c7e25e84b302655c763198676a7eb0b149fa571b87861b8a701c383221d342e6858e02ae33014402682a6adff0e0cb7f57178c6a19dab8ad30727c95c4e2fb85b090cb199c432571186220b6ab87c05900b6163a39bc2490e6e1c4ab86c22304415c2e0448252adbb112cb6e555989ca05fcaac570981724d269a481fe8ddb024406886ecae0f5264091570581ee045aacdc0f70286566ab81c03d008211c23c0c7a50f020e12b72c5552dc94dde019803526ed1d5e3d78756ae034f1c2b556ff88e2523408880a90371435634082bd2686199c86a432985020ca2b7ed4db05315bee231906e8e5711a43d7872aadf305d427d84daadef4c8419456f5889e1902b79c4f72ac95bc62f787f6addf0e1c92a56ed871e1062888c5e922215bae3a08298ab0f13ecac3969d24cd5ba61bc842d08355b9e27d81752b0d5b963318806adc703fc08f56e1822a0b6ab6fc3cf07155b761ee84c8ad5b5ab40c756db8eee0d82940c5e325015b66042807f05615b5e1eb8402adab039c05a56d38bba16c2b68c23d22cd5b3eac192c706855b3626d84dd0c7e17341a152458cb64912b65c3450b861ae2b64ca63141e091c4f656c78aaa19941239650ad8b112c1ec84c8ad8716cc2e0841a86db0db41c856c1879e0e3ab5fc1c301ce026ab5ec7c9243d49162f39255248a15cab5dc22f006d5abe92a96af07155ae61b6838aad6f0d6c19f56b58ae615dc1e3836b0bce0e2a3a8c7510eed14b61e1852cad67056c08f43a580b60e9401b56b18b8213828f1c39923c50dd61ba8458a5eb4bd42e684dcad5f02241198572ad5b00bc22c56ab8cfe112c40256a9ab064b1c1a25245845e4912a03d2b9089a501c414475f8616)) (q (ReplayFast.packedGroup 6 0x189c9ac585387920eaac28c61f0d1d5df63318584ae4b195434385c507d65c9217fc1a905fd5ca6343972909c15cae32a8687089e140cb95977c8c5b112432f862caf57135c35a56bb88aa115c2dc96ba8cb30d3432c575d8cca5eaa920d2412745509e22594268d2b02c42114323889a1a04b7283232eb9101634a832a87ff10142cf83feb05f60bc40b56958c8a5a52a66c27f0ecf1d9cc28861f2999614635486190ecd613e2f0978eb09b1f2c41787cd262a52f2c25d387048e43b415158498caa4e9494d827305f1611e16582870689611618887d6aa6f1864a9b47f984fa0ab43fc57b5851e33322c2c5ef0b095bd63a994c6acc31a1cb7a46238c56188c30e96592f6a598434757eb8caa011c02282fcaa6b05cc9fa525b8caa54d408d94c924b55aee1f596baad0f17f4bf59686b087177414a5841a5b25faebf5858ab07f1b0c97c576f8e0a1b4402e8116ad63154cbb747fb8bf61fea26dc5d3085e136a35cd6b10d714ace07b92b2b053154cc1457a18d025e82c1ec2170515159e2e98567116160e6c1c841ab077174cab64407880e1832c1cc1b7083d60de306860f01de1112c1ad1270aca424a25ac4ff0c6612d4095849ab0670384baf41c7838e5632c18c38325ba5064a1b582fa44a4b92c16c189249960ae14d80d30529507e978941ea4bf160c92f97c2b053175ca2b582789ca5de60bf977927e9609695786aea93f1294a4f4c298b5e30a2c11d2df085152f635786ad0b5252f2c10c4631ead1ff61c187fcb03f0a04b8951d98d864762bb7c3830baa5dba9f1c43d27c560760438208afd31124bf4581782ea50d2c0ac44b070611c29bdd37b2139526607a813b29315fa62528468aedf10bc3fe572d87b2112c2ea83830cfa154c50f921f27fa1f243e393690f2a16c43c2926f08060ff42f6847104ce0f0c06a814718354c7e330931eadff197ca0e556d889655b2b62c44b2dfd56c6330976e8faf1f5c9f2540790321a42951d6c525464b723c0c44b103a205c3c292f108d24d6491683bb086a0f7c3c05319885a5cb2959c1fd022e1c0438387170dca00140b3498b93161c028ecc5fb2a91138e271924ca0db178c5564c2f87ba501a611c653184530a614684028f6310bc1eb87b0984717ec5504c1bab62165a608c65120d9287e90f954b28e510a62148a1e980f0f2c1d54bfba566521c35687cb0c464eb2550c5df2c3e4dfc2b8860d09cf4c6433944db8c8a1a3c40c851e8853139c5508c23085213b45fd44299542308c27383ef0d8e136c60d83d90852301c614838309ce2a8461186c70ca2492c8ec4c0789ce2a8461186c72fd110a65508c23085230442808c2f180e501e2f9940689b72a8461184db09cd4f16283911495432a8460353c18bc21b1432893c495432a842148c112782306c9d792f10fa250c29e0caa1085230449e08507185e604e9d1882f2f031b64a18c42f24ad4f06550842f08523044252851b0fa248949d19115185d30b693597ee95432a8497884e717f6194436293c11836160c6034aa195422fea5b1c3df07c26012550c4291822129422487d10f5a139c2f48aa108d20de42798b631836146c216841b07aa1fd460387cb105e4e8c61786512f012d8e27384f30bd20f94be6841a9543139c327911116c5139e61684e7102e6052273caa109ce30ba550cc2d222a50c42ed8aa0a86310a46088507180e306c5d4c44d2a852c2e280911489cf48942148c110cbe2c2a214c4e7185210a461184b30d964dfa3bcc5e10d39139e2738429184630b42e997d7185e301c968981689cf194427384291846178483644e788521b1c61144298ef230b46039813286230bc21484a3303e306c2738bfb246e1f44912981c8853301c3bc8c2d286230bc214844f18361e7e2c187cb105e4bba214c429303e306a214cc070ef230b4a188c2f30261414273849917f62ea41ca83d7085e1984214879f0d51607e6038779185a50c461798130b061f2c417981d8d5219845d455a18d8a1a72a18c5092b411de6603943117f6603c6179815102e4bc491287791836604622785052b0150c6c088c0725a6306c282844f085e0f5c2ec98130d2e191c40f94130f3a128ca188428b0370ad43278804b0331abc9ee8828961752545855817a4aa306ac0ac7f11541604e58585f5302330bcc07c50922296036138980b84364a6aa87c7110e6a543ac04c08f016d601e084812eaeaf194434e5071a27a3d342319126a0c7418c83884631e754ffe33f93af089a4ffa352c6a509d65d5ac02c0190e3a0592bd9d24304525ecc40e5803889a4d62c00d75d102d5ffe2b4936511611f563ea851aaffb26e4aee5715ae2a4d0abfdc3d90b6124c62268930a8f348fc36a947925555d7633f975caddf179cb7752818d0e4a0200ac3b500295fe62ef8da8adf31394b7c54738c9651ca937c64b24dd520e2eb9482846f086411b46a589d60d2c0bf83430c6a1a9440757f78bc6183abfacb2f168e0e6459357f3814203840fa57f18baa5f92bd5c2bd2f564e1a26dc4f102ea13ec26d57ef87a21112152d4db05495fb6216842089f313e4ac057eba74a5ad2bf4c4f128055f9e2258449190d15e62f28578afcb0e0c88757e3903e5f863ca910eafbf1b7419247fd87ae1ff2887c42f221d1a962dc86a4afbb4c1c9c357db81265372bebc6c32fad) (q (ReplayFast.packedGroup 6 0x116c68c86cb195e34046ca84af19863444233845f1c6a1a6465d947b0b3220743f6945b0e5a0ad464a44af88c612bc689913703fa06bc67f4d959a02343470681471c1e44dc0fe81af1ab134061df83c51c19325664a8d012be2340e6ca84631a0532566bb95f11b1d1646230855d1a3234fc6b5845b1c4a24ac2c8865b0afa0ee431d866f0d9635f46598e0d094a1b1464a94ad093a0b443f7492b82b224aaa56c55d197a191469f8d6b21020c3c33785971afa1fac3f68d770e661cb4105824b0fae52b2712c31b2b86346469f8d6b1c4a196c2be855d0b6a16f413c860f0c962fb41dc80512102575422d830f173e1b1433782b5197a35f468698792f6606dc0d181af2ff9570e68c845b256706d4c3c4e258b7a16d413c860f0112346469f8d6b08b615742af866f0b220eac176929d2b7934fe2ae85612b2d164622d84610cde574468c855d00a209842c88d7d0d9634347068cb3078a051cc3c85970fe606bc03581fd2b85164623086cb08c2116c3378d190d8a1644130830f0b7a16d471298ab098261e40d181af2b8662d4043808907920c7c30882d1055234fc9bc8cb49a7f577cae88d3f25665722c5ac55d0abe0ea2c55c4f530f138962e285b51b0715742af9107307133061d48e088cb738242b28d7888c316d42de860f30fa18340778279280a156c9c581611b064cb222dc6311c4a19c4c5595cf0d8a389468c855b0aba37741df8cc11ae6379c133856508b6118465c8be91976166434886650fda207440b872d28b6196c15a822cb1573894c554d7d8aca34066be84631a0162ce2ad8561299138ee6718463198d389633781611a3216f42da855d0ac2157c318860d0c1e1a7ca02827901de094cb0b9615049e00dcb4189b51b4336842be8e249a33392c3378df51c2a38ecc5084631a3162c648b89b5048e2332adcd5b919fd360e7258e170aca360ac57d5c31acd62b60c08185257962ae6f38ddd1b67118c6844d059a0a36cac47c5c70c7a623ac54c1e30685629ea419791af2254fac52c5bd0b6a1842c51ccd91bba0fe46f158a1836a390abdac5bd0b6a18326a5cccd1a9e0a3c6a54d3786be5ed46a54d359a6a34dc1478ccab13f03ac158589d81020214104589b8b7a16d43074dc98c6219da6d7cdc906be36bc2be8d849b93361c2be8dc89adb35b42b28dacb13315742af848f075535ae6b585651b1d625e2ae85612b4562560bb8344b1270f34ad95379a6f222c2c48d3e52d1e5a62c47c1770685570eae18d4aabb357646aa46958b8a16d434a58858ac2157cc42588d856e0b62682cd0508c636b2c45c07d00ea18ec31e86370c6206a40cb9394b11306b420d5887839e0822c42c1792601620e1d484a0b103065c1a1587f869610a2a62d4c51aa961f62ad85612cf55f7e13f82b706be5f7c9be587b8c6219cac3ccd7f0aca383abfecd5919ba34f406881432ff961de6e28dab06be355aa69c5bb0b86183aa36c65529a651b2c38c0eb265d619e32e976aaa9319b4946492b85da0c7a3c0c6c12a911de6c38986712561e0402d80550ca21b1c48f98730a6e1de2c38d867125612ccc3b805500b61e0448f8935124661c4493987930e547a68fc8f05084e47a2c3cd86712561b04b7f8938b0e361c4c33892b2dce2132c3bd867125614dc2a18781242161c6c388934b0eb14dc9085871923a61c43c098671256015402d891f0d9661ce90091f1084e3c2ac38c0550f02619c495891f00ae1514c1f893925a6249cbec884cb0db091c45458678a2e01c403a84bf30ce24d4c3684f30f02016402b921122023f3c337915f060e23e2c36c91d0f02128cc38892730e661b448f5873a46e247ac38c78130dd619e3c0805b00ae619c4939871089e1282c38c517125d61be227985cb0cf1e0402d911512723b54c33586d87ba016c02b87d325964d643fa84470942248ac33c42930cb1974a0e492f80ea01c425f4781923e24bc49a86470f0124be341892f0ca6156cc32892b00e201d425184bf251a619c28d87d32596160c49385051099619e3298027085a1b1495886730c2a49c417096548f03128cc32892b282624bc2b1807100b6016403a8691102e208491286d90a3a146c06c858d097e10a43c092df124e140c49c492f925e24d4362892f126a01d4037986530ce4fdc222492fb0de24bc02c882530da10a2c37c92f0ba61914c3789230c2e249c283884cb0df140cab68926b0cf24bcc33893500b22094214986d0d7e1914c32892b0946504c3fd891cb0db174c49c986ba5be20a436a8696b0d31b5445858678d8a2134497865130ca01c403a84a3097e141449393fd276224722fec5fd2e1d619648f884d0a0213fc27d8939124630bc493569fad3a499cb4f4f6d87963db4acf586384e64a6ac30c27d0bb617d433e83d90fe2207c40b85b1244a1884a4a530f84fa4c3ac2fc66122cd617602b805b09415c3611e970ca7b34f6405c56878ca65a1ac22c17525755b2e32498448d730624b65863f0d713f5e23d8fd6ae13023cb84585b82825372a2fc0fd28bd5a0e02d96828fcb091cbbe87e5247e4e1ab58c27f2d611cae325872aabf7054cafd4f5ba2f23d6c2319184ae2720a491f953e8dbb202c36e9698854f19fcaa186272e250a8615385a90541616615a864f2ca30c44b28584b8be2612ac2bc27f0ecf17d43b35855a5e2) (ReplayFast.packedGroup 6 0x9744d48d59028637fc6c3829f19e601540ef8d8b0086037404c8037173e02fa6c5c1df135234fc6c78d371b5a097402895d3007a337469497fc83bf34dc6d68d3f1b1e00f4028881b04ba26a46ac81431bfe361c14f8cf303be4faa6c3d5d30dc61be43a68d291bba33742e285b53072067ca618d3d2bca33ca4d4cd371b5a0eac40d9341135234a4aed8d3d1b03065c7074d298ab615841478d289a6f360469b4d85ac8a1be26c0d4a719e652bc66e808f075634fc6c7881b00a2574c7059341007a050cc3e8d772442096c37187250df202e421781fe9af361c46ac456981ee15a26a6c5c50b6a06dc20d94c29a4b068c707481b9c16033c06a80d919e6337440d8d58875734fc3878111007a363c0288d4d1a4e04ec69283ab0dbe35e470580d51b0a33726bccd4d1a4e03d46bc870f07a20f246c08e0c9b0b18f42ad856101b603646d68d5904f259ec0d5815d24fd35e66a68d270e1e03d431e86370aba18c46bc8e0d2b7a4e5c6c0d5f91c1135e66a68d270e1e058440484751c2235be29584be8757349c2ae855f076238541dc8e09075635b623a88089aaf0324c044d4d9bfe353488a86b31c2d35361ad81e91c2134de6ac8ddd035e383a694d4c91aed349612d825d1a3335dcc3e8dac9987014413086de8ec3074409a412981d604a41838d271bfe05443b09887026a5f5c1ad4761839e37fa094d87d1c2a35dc105825f061e15742af8631313e022433b8cc306321d843868733049a15f470483ab313211d40948d269a23026406380be9a0362647044cff81ea4e6a661c2d12996330c6bb4cf18e0e574c3724cc39bba0b540d38d0c9353337448bc1ab1bb9206e2e285b53112530a2b4c143022d05c60b892bc895f032c06b8cec85b726a416d84af122a245cc47834986aa375a16dc4af0aba2fb42ad8be906921b145f786cb17c60b6c31886770946157c458882110461b6436d8cc30ad249d4c3e8daf07960ea22b4c4af0ad22d642ad8be906920b6c318867709461b2c5f186c517de22c441086d910461b6c66181f91036182cad29677036e2a54ad38d371ad9206e257855b17d20b6c3188677094622c440e8785103e4da42de85c50b6a184415493792cee60e440d8bb8998716f42da852326320d922b4c4af06920b6c31886772cee0b6c31e863105fa156c9598be8869312bc2ad8be91c0e15a45f78a951bea0d246c08229069a2d621a4c55b0ac208e41a483548ad312bc2ad8be91bea22c440f93690ad2088cc50855b17d20b6c31e86312b52486c5ac4c959c02355a4d4c2db30f51d6615e827f2f3512be257875913520d1c53d855b168a0b6c2b0823919862bc24d4c4af13522d2c2ad8b450c8a2c3cb8a8a7a973f079408749a9935216d431895a093531d6434c82db26cd1d666eb835505b6370c3ac89a9062223c4c4749a98c7a171c1a18dc30eb2157431897eb05f20becc56927513511d6602b80590eb126ce68f8d330afa34a24d4d45f0eb112be4d483551bae15742b0825713520d546c6824705b637141888b9f095e0d3465e44af8aba158412b89a906aa36342ad824719725a5c25749a9935226ccc3e8c95048e15742ad8cb90c7a171c1a182db068e2e7c5718cc3862208a46b74c958c7a171c4d9834313520aa42ae856104ae0b6c2ad8d8706220d2c1a38a85173e2e6c5d0827d0be20a8cc348746936715742b08257136636341988d8a93671574c588247136605da4d4c2db0aba26a4c58824713663254c56835b30ee36acac6829f19e132562ae824705b6171c31e834506b632546d183112a6a2e7a64ac55d048e0ab457149a98aba158412b8d8d1b0a0d6c2ae856104ae0b6c6c3835f1a9a075c6cd47599a4a0c1c6c544af8852091c58742db85b612bc31896770ce112be36584ae8b23021c044831e895f12bc16d8591010e022418f855b0abe44441c842ff8c7a16d4318834d05fe5402257c2db0ab6157c1c88d3f0aba12bc65e82db0b220f341e389a92cee52c41d88083196a26ecc5990810c760fbc2528c97093a12643ac892b03a249da4d4c9a91c3124ae4958d5a8b2356cc16d44af85b659dc16d855b19fa12bc2c882a9061e15742ad93791971164616d85bd0b6a624c30844af85b634fca588591095e3254c4989a8992b0edc0298d3f3166420416d85bd0b8a18f42ad85b50abe18c4216861104f256cc043831f07220fbc210875924f224aa3acc14b0a3203644cc9334895f34fc16d8c9513521d6427a85bd0b6a0b6c64a861104f234fc4d495b3010e0c7c3ac83b700a662cc84083790c7a156c31883ef095e24ac0d782fe895f146406c8999095d32562ad855f2b5526a6717857d1b251d66c598d3f0b7a18f42da8631085a184413c87590a3224ac0ae81af05fe0c7a495cd4d0afa359a3acc2db0ab6157c3ac83ef07211d662748c528b230b6c2ad855f0722387427482db2b660f3470c855f0ab60e4470e841719be03541f798b31af200fc69f8d9100a2388c1e2908106f212bc04185191ab6387c93b81d103aa622a257c647195e327c21c88b108961e9440e86e30f0a051c23844619b42392a22dc5610ab608d216dc45b05b60bacae242db88b60c3c2de855b0b6a16445f4846102220bb44958b9b04f20ad430786c5197619243ac82da88c3118433784610ab616445f4855d197226a469f90812baa))))) (q (q (q (ReplayFast.packedGroup 6 0x34326adcf391ee214647ba4d4d8bc6093a697c6c5309d347699586ae8c1317843044d0fb09a4eb2686d24326ca48e2682c64b2e5933eec2f8cf5847a2092676c0492742268a671c825112115d62ef857488e30b4c2384ce1870608a48564cdf809e4f5a66ec5532695336e83096fb1e6d3356947907499a305247a949a98732479a498c6471261251e1cc92a8911b24b42bc89329117174c2ed888a8ee3023c06489a93011182636297568b670e0c91c45798cae15e22c3c7712a7d10362c385e30b0e54542ef8cd10b663f1c0288f9b0b0e177c9438f95081a39841fc89470aca3f522d9c0511f36161c2ef92871f2a1034730951507921824be88fa31faa3ee41478565111910360268eb70b0e16ec2d98d311a5e530c2068fce99a33ee41e397d08b0f013475b8cd101c6038404080511f36545412a85870c2133460268eb700a23e6ca8a8d3119970304017802d01460294944970b0751332666280c10b0e0f9c05185ce998b038c1e495f307511c26384829c85ff472421391be82af055c25782ff198a06dc6aa4cc5895e358217fccdd02af12bc0948379198a034c17f81571a9e36d40d48d0482af055c17f8c8d8c164e2a5cfc63b19921272495cd9f060e37420abc2ff1256331406480d5095e031c0948d5d19ea389c5cf815708c6343a17fc2ff198a03540648cf5095e35740af892b018e2e7e10481d51c550bfe4958cc501a6032406383d1173e0bfc6768d7902be18ec10481d519190bfe66280c9018e2e7c17f8cca999f04a41bc85651ad6569c1838d1c999718c4663c60b0ce5323625084be85ff0f443058cfb02be09e42da8055265261f418f82ff049d2e7e66280d3095e353c3058d6892573314257892b173e151429b8d60973f03542578d5d0a8e38ca495ccc501aa12bc31d892b093a126c6bc8b9f1ab924ae66284af198e332c6468ccf1256346c29f8d2c999f357c29f8e34991b04a41bc85c50b6a108c29f853d1ad124ae06984af0252156c2ae8ccf1a9e356cc4b847b125630fc1c18c8c999f152429f8e449997331406a84af1aba38a42948e2a99930f24ade4cc78aba157c1d74cc599ca12bc66681af19b112be031812901a2032c2578d0d19c23314c4b8ceb19a235e466f83690afa336c6648d87199603ec6638ccf073e545cae04ccf9af2337c23a847b19ce338c29583d12a61331e68680d119b633240318ce101963314257989719a233ac6bc8cdf0afa3534094836900aa031c31e855d0c62331c6bd847b19c60f44994987d19aa0bf466782d5060e2d526c3d64119cd35eeb2388089a9b04a42ad855d008e26742b28cce99b7343406884af01963314c4b8cd119c233ac6bc8cdf0afa04a42ad855d30fa333c2b28cdb03ca2972686cd7b01b2343409483791a9a378a6bdc0cb1af612bc3058cfa9b03018c03087cf0b29196e09483790cb615f46b54d7b8132031c0604d798aba157c8834d7783ca02fa669c36907351cde39b8122895f035c06c84af19a636c46da841329853566168855b0ac20b5411c8d7a9a7b0ed43724d2787721b92094c1292cee349a3d5c0e12c0d1bce37987ab087109be13786de9a5734fc69247df8c9a1f7a693c1293126349a669c0d701a2334a694c14b027a34aa693c5bd0b6a18440948dc9294a56ca692c05300a23642679ccf31c3934669a495e49a1b0364af147398d7e0d520b8c52f2e8d05be0b781708dfb1ce437e4d01876e58e2679ce3508f634b2678c44908e133760d681ab1bd533063598510973f14d471945678c8a159a4d4d4df0155245e1e598989037049438a87c18f8212c2380c0d126890eae31d82fb80ae016c24e425187a212fa094c1291c1d077e2ae855f30a504a60948d0d036a3772094c12903be371c13482651a3104a609481df1b8e05141288d2701ea0eac08b881b05f50eae0ef8dc70ab615841688cc085f7013c0ef8dc7028a00f4678425183be371c128870705f635dc14e83ab1a790bee0ef8dc7028a094438381110c7a18c46bc82d105f6045c07b8d251a791bc604c952884a304a440d81291c161bc40ef8dc7028a00f437280511b1e1c0404482508e0300f40948e0b0de2077c6e381450dca014cc5a8e088de30ec41e083b51a023832094c1df1b8e0514088863d0c622e7c69e80f702520b4417e811730fa1c046d686f50de233cc2ad9635250e363a378c1df022218f4318812905fa61f46d68dc70ab61584071835f1ab2385c6ff81d30a92082404282348253077c6e3812913523562094c1df1b8e05142ae85610de204a4ad18d8e8de335e46bb8b9f1a7a03dc0ef8dc7028a34a408b87070de236b448b8cdd051e34da6bcc55b0ac208e269bc09101a602aa694c1df1b8e156c2b08cc185aa08e46bb4b9f973e36046ac4b9f83be371c4d4c35f173d077e0ef83ab9a4a37720efc3ab268234f44d48cdd198236b40ef8d789983034c69495da83bf34f44d48cdd03be0eac9a095dd1a522e7e6d6860b1c2d26a669e80f7173e0eac38189171ab2050c08b82d12b8a35dc66089a904ce3852660c55d0abe0ec470a83b919812e7e0288b9e935326a4a578dac935335640a18d3d007a035c37186f9135233ccaf2829f173f34fc6c749a98086044431d863d0ac2157c02a8099006e043cb3e8e1083bf044401e863b0c7a15842af8d3f1b1e014440d8d371b5a) (ReplayFast.packedGroup 6 0x49da705c1c906b538261238ddc9c0717ec1ad4e018036623c68c4dff8d0a19026eed77d25824e8a6e8d4490cf120162a9864d056a20126e3c5a10b5260943474dc588aa113c1d74db5842a59ec2ef94669b63006c1e893169b5f00f4bb74dad8bf26102499c053126536ae33f94269a03014c6804d7d9afa04a26d1c2c528d936862ea8e029b3f192cc1d4c298b4230a26cdc03124b5365633f981e9b271924bd949af8c8a26ba3efc5d70fbd226e029889a9b23174cb4a4d8f8c96605249bc13b126d334e1d98cd29aef03846bb4d8b84b653aa6c3c503298135ae06595e48d730d4435c4d4d8bbe41b269ec6552885346632a911285f3195417c440d809e1032676c50330dd338e35e9550935f19eca27459d8c8e16724d3c65d2f25268e32a9278933b1924b3649818bbe596a4a2c6cb2d191da63308768926f03d408b493381b234f2496c3f910e5245636a923f056e540c2d08324922360bc9e148fb8036171cc4a45ad8b5e16b433f844b284e5e5246ec651256921ae037802301691d66435875910b600a403a885510be2374429838d085e0e0c8e348dd8eb223741f2802900ea178ca5548f79cd641ac1fc90608eb31d6447b805b1092232e3248ed510c64b7c41486d527ca210a3acc8cb11ee213432388430bb61d6442548cb90aa23744658513089e5de247bc8fb11ee219a47dc8fb10cd242602d80571211242e11980449213113c24e48fb8cae009c014807300ea4f4c11994e291ef1794a8048dd8a222372478c07100de082246ec8551197016c02a91e8918b487caa5926e91734ebc9dc880c85fb195417e48ad891a5132455c66b0211229e06f92769147054cc03401d8bc63b54412855d0c5e4e04aa7801d301a40ccac548a184ba013c0a083c50e99226e1dc878084df00ec137439b81963462008c6fb0f1a02e4008839a912f00ec06a86e0911b09dc177957d2a35220e1dd804101b2052436f488180760324369487da71a562a43cd19f1dd2109c8d2487381a258a2438c3bb07864702437c29f21cd21b61af915490bb054c423c7ef0caa601a0edc1db27f51e0601f948e88e70504092446b88e6187423544e78ede4c543e58823099201ee2cf869680f31b2cbde40498036012203bc01b09cd01269948672808f41147608427208501162ef94ee803f006c02b9362803b178c2fc843b0c19006e03b80470092006c00f801d1171007e3c0801b114e228c02286452e2a21b200dc84700f2006c3c0801f00f6587488a929b10e20d4c2848ce311021f9443e484780f21e04439407980f24dac15680450f02211c496937911ee01ec00f929b00361e04b0e86bf222a0d4c0f4939921a1211e03c827d055a011400f807b10ba22c494d8909108e35aa42ec077102e208c93286db064a0d84159830f2fd500762ef9518803701dc00e885d0036269a42ec0450f02007449b88cb2d2e24523c0c8ad00ed15e640f8696808b01dc32a8045008e4dbc3c085791266244403d801f253623144238825135d1e062bc9157118915d62e6841e849f475c2b290bc80fb068c8a1407780ee01f4450801d11e21afc9b5886f055a452203ec01d00ee23c44508047009201e446e86bf26d621bc156983480f3011c024857480ef15e402493a100ee23144d1864d112e5a64114873f0ea6531c488407780924e8400e807900ee01ec03e824f11964cb4446889a849f01249d0911510f2093ca1e89810a0e2172127c87926d615e435f824f0bc617ec03b807d1aba50f444186150f02111243cc5790d7e093c2f1864900924e8443c88ab128a5a64114873f0ea6531c2bc801d122a23ec35f8d4c91cb54fc114926511c9223632498908af301b41a68578908f0a04c254579869615e234fc64d28ed15e62bc869f0e8b0d4cb0e469f8af21aec328807b00f20c7c33a82ff00fa200c25f4579803a15e44d3889b108e1d14114869f11e1211e00e889b0af2269c465834d069623c436e89368e8b0074465889b055a4dac02390888d8f5fc4952858285ff1b1c2f08c108523091cbbe404385fe3bba01cc6510d8e4f42010d34703fd0076423801d0e8a008413e85f5055a2234a4a882d253e0a8c4859719261e4dac02280430072011c02486c521263d348938e771b72204c13282910192023c0a2923107ea02b4377872f0dc60e04af8490b847a20944d782471221223642386611222197433085e10d8a55ec48547458042007415685f5108e223432e87450bc215e49b580470d8a55ec849822913391d164d78ced104a5a6411e873b0e8a49b2446c01d0042211ca4a882d10521d0491f9699101622346768891869601b2010c021108e225c036c5e10ca201b2010c8470042225a203c407306d00861a6886f0bc20074362957b11224b7c414923f10160d2c439401d908e231400e80210d3f178432a806d8d8a1a7a010c847118a0d3400ec847118a15e445c8049003a1b148bd8383276a22aa00ec847118a0d2c4508847118a15e445c886d0452229c15b953f24ca194436288e4803701b400e801b00425eda45fc65f28551d9e14087669117191cab64847911601ec00f929b00924e8441288469117222c323807b003e4a6c41288bf0bda1984bb2886c91174b9441486d500924e84323888b0d1d35ee123985e90f3178c43c4d6b80924e84412899c9ad30ad466e4d5d8706)) (q (ReplayFast.packedGroup 6 0x192c3278b9aa403544c90052518aca27427c1c229143d39be0ec81b89bff010401f803b1cdd2eb6330830a95bf03dc07a8f8295bb14dcbf74acd806600d41674abb8aca0efc89b48dd975a0ad45b34039869600e22f4c5e909e62372556d09d22960b547ab4a9fab9a07b2548cdab0f8d27465488a9f15ba274456f8d4d0f892a7e4488aad153d29de2278dfe93a31afc53b911513a2141c566850915753d0e225985881870314061802d01024a6a6a6c82915b71b54a3d4ac5856e0c92556c6c527822b344e88ac515be1824c2684f3243e2ab2562c80314ee2aee55d8a9090330fa4937451f8a3e206434b4abb958a23ac9288a9f15761f9456d957b0bc235347a18adca4a30d444e8521b8ca21aec9db50d380fe0c7a0c0c2cd03020cfa860c223061e0be2859d29b04e619ca843c383279251ca316c661057a5a9cb2c88170d2d093632782b70c59005e2be85970fd61e1c399839d002e09327a1c5d92a824eba66ec2b719b936be175823282070dbc1c7400b89be040c08f400981d6555a003c5e10bf61af430640058016002400380051b5e53b27a0c03b01a61b92744c0df2c7d206e0a0881a9c030354b144cf1a1a61f124d6c5a70b465e5a4d0c0fb02cd25ee2ad86530c8125d6a0b859a92c35dcc2cd49558b361ab435787cb2911250ea4293fc927700f40a180d70da51cde12e950f0df202dc006800f0e6d24960ad962e92431234487c1d10261240e0eb931c91d309d417c48d58cc2166c3e5867d0896130c2d385ab0d52606c41448d38ca619ca2cdd4870b3522d61e494328d37122c285459b8b3620bc45a459b8c12166c469869b0d3220bc96f876f0d5e52f42f5987f0ca24e04aa7970f0ce201de1e8807691a701b42cdc82f10424bbc35686af0c32166c2fa868f164d22d6bdf86ae912b0d2c27a488fadee5b7243bc5e10d8a55ea273c329262a139c411861d0d2121869289620908f027c05a483b84e2209241cc64d04525f7cc468837aeee1d3a37ecd6b0dfa0922419c5df0c21209e33f97fa8af31044058921a89f30f8c1bb446f807600fc020803d1e86396c20b8f4085bb0b7427c87570af200fc365846f09de10f42f180792ae2209c2e0950b083602cc94c975f218242cc2be908688df11bc4a185d30c8a211c3f087af111d209e36584ef087a01e4ab8950b04ea5d4a2bcc46f0ca6209c41b857907121b2c9f18079100219e22bcc579106520de25986cb087a011441c87fb107a5bfc41b4839897612f427786cb087a01e4ab882752a1602cc04548278af221da3aac277063d1616221940c8ad71aa4414923f0daa1a4430f882689f30b744308647008200f43aa947b103a205c3c2926508d65c0c67884a3088e20ec31184f912064e1c45a44f989ca13e42b592992de624ec2c289548eab191c020803d107233c43c287549073191ca3d881d0f0a5c0c2238895107223541a38e00912b5564c1388d290c3191c3aa803f007a4aca41dc9251242139425996f3275658cc2b54755903a51ea2c2c5d9254a4adc34744f9a75613e44bd45798c8e223ca0c87f08ad70104744917888df17642bc886085bb0bfc3ab883b05ba128c25989750cc61b2c44a846f1342308c4b089b707324aa43d9882f256911be01f80410c96175c2b593c708dd0b763ab8961135a25d448786cb0b0a1d5416e88e9257b195433845858cc64c442c2824711850b7601f803d06220ad432782dca56b525446149ad8eae258436597d70cf24dcc4db830f0c86195432e88e9121e00fc01e82b505ba1d3c91297c2930b4a4cb5948e3861e19e2430c03b00825232237c041007a128c259846f089225d23efc2b70fbd1d5e3ab898510c226b427588610c1226b245ec27f056e00ec01f803d2a7e1db43b587410ea60a6c16f86192cb11d5e45e8429256a238c15b803f007a112c32797030eae0b7a744c03b008200f474481b11ed14ad64308d2f13591e5e3cb9238917b218444889ac911f112cb814861917a238c44785db007600fc3f8881f0e820a6c13d827f085254d443048bd911e176c01d803f2486207c3a0829b04fa22f2959c7850ea65c0c31582dea54b00ec02096d68af31e542bc4847807e0104322856a82df054c0e788468037006c0b7528f803662b20bbc01b02ed4a2600d988ea507006cc42527980365caa937c01b2e49499e00d9662a4b7006cb41524580365aa2918c01b2d3d487600d943a9847006c6114aa180362a82352c01b0d490e9600d83a4870f006c1c3521b80365ee28fac01b2d9d472600d9266a38f006caaf51c180365cd28dfc01b2b0d455e00d9726a2ab006cb51511380365d6a878c01b248942b600d96bea113006cb5042c980360b22836c01b2d49411600d9692a087006cac4503380364d527e3c01b23e93ee600d96109f47006c9984f9580364ca27a4c01b1e913dd600d958e9ee3006cac14179803605e20c1c01b03053d4e00d956e9e73006c9634eef8036558a760c01b28d13ade00d93909cc3006c9c9409b8036026a725c01b272938ce00d935a9c57006c8784e2580364cfa400c01b1001386600d93229c2f006c90e4e1580364bf2708c01b2589383e00d92bc902b006c40a4e0d80364a0a01bc01b006d022e00d808a9c172c4c1568aa6839307241ad8e0b01d603b435f86149c1719540e48e0b0d7e445433986710a5e) (q (ReplayFast.packedGroup 6 0x218aa2ac65d2585513e242924d0a21510e16a94969f7f014c7df528f8d2e191cbc64f6f8a121ad2767cecf1edd08c6118834e9fab5b0467e845109413f1619985ce9edf3dbca4b8fc49f8307b424681f290c33a547be8f071fa6218440443358d120cd494786409f373f047ea857d1f35268604989a0a2a74fdc1a74ed98196035c76c50c3a186454a77bc0d901963bda728c0cb01a23942a1dd3a504ae0b1c17c4f5582863d529e6c0e3279924c649889569d7f034c75f542798f60f746534e2d881e070a68bcd171c593c760a1813d1e394c8e991856d0b9d506e0b084bea833032c0688e56849f27441279212a82f135cb56540dad36116284cc4cf0a193e2676e964b21323e2281ad04b1f220c1c81a484b90c6091c42553fb86221c142b44fa78c6218f431d8e4a9a2f035c68b4e39827a05247d34df19c7237c29f8c25f21c1258e18889628d43194435053eb81ce01229f1c27728354f5e1479684a16b60d48a4507f8c8219cc170907e9d9f42d47678f6ea7a3038402453c98b824ede0738846a72343b4956486f90de447a173c2e728351cde09f87368aeb16ec2ba4f9f818207ba1f3c419005e0f9c7cf538d899e13d29bbc3e7014d3efe0278fbea4a316d42e2841aa3f716d42e28422a3e7564c0c0938c821f18f431d810ea37b03f4bdd4737860e1cda8b0c15f2c4534c60278d30a1333b7484c964aa2bb0f3cb5c4f2f82aa16fa437c86f1dd139267248f2ea2730f2c1d650c3a2420d7c82d50bb8aa6155465c418fac2e58540c75099877e0ee48de4ecf85aa4572734c05300a201347674e5d807a010401d8e5c843b09cc10e4e539ca639a27c4d1dd0766472a698c0531a613cbe7c48f0f027e3cba806c25904aa430a729c0d71ca539a672980db01a639a272dc03d007e00ec72d4337866e19026a5d8af1a962742438c3b510e1383e806826504da42ea087c10f1c1d3e5e2af93768ef70364027813d0ef6580a755c04f1d553b7606c81ff0e4a1c9c371893310e13b2e0278f969c73035c71c4ea181b2032c7508ecb1db937c66f88e389c93050c7244df181b637c281cd4d702c9086610c82390ac219027cbc05300a23e5a755c051009a3aaa806d09904ce4582754c04f1d51401602c8271011526e602689b89d6b013475a4fc98a3244e2754c04d1d513e2e13382612105334697e8cd09c8303647204f89828a050c09d8f889e6701547994f859fee39dc49691269e33585405a4f13a01a220c8024ed7860e0c62761cec324060ee48ef4ec387860ed48f94ebf8192035476b4e7384ea09e417b4e678caa0c6c33b4e539ca6034406c8e729ca7399c06a90389c5b38b475f80c91ccd39367298ec301aa033c7264ec39cd203247614e5381a203640658e529d63032c9a24e4f9f0a3f2475c96791f8539260a4813d1e25391e2be8b249c83032c77d4e39a97252d476b4e2d81a2032c7274e21979a1aa2709c5b70b92108267cc14319f137c60668ec29b9f0ed48f24d9d80b60f1c0454d6da3f614649034d47851e2742698c04d1d61349e14792509a2f03340698e4c824f03d40934cf9828e04ec7c54ce9827a052c78c488380a6349a2dfc10502651626381888285af0b5c2df85891c921a1c34185171c5a345c06c85191c7239041e5815b033a33e40d98d4709ea12fc674866f07de123c7238dcf10e610340a493910ddd0b5e2df8e4905ae38b428c866f1c710b5e6e782d70b7e050c01e85890a2e38b406c85191c7239041e58df1036e068c6748d471a621bbc25f81551c8e10349c84d31925a3804b128e1285af16fc2c484751c5a146471c8e41091e34c46f880f5028606dc0d18ce91a8e024409294dd292e1c3c16b9341125a4fa470045bfa76e35922cbc04f007a1b4c3868d6d097d16269e485bf276e392434386830a2e35947168e2101b239049da866f1b9e05242c48e4704da13d41f7859719f300f401d8d17036633a22cbc3b500a61b8499987cf084e165c67c857d2bd636729e4d3b71aca38b428c8e38a78f15f4183890ca76f4edc72053b982be58ba9dbc1af1be14ed62df85b70c214eae5de862d18054e6e1dd9666a73316d42e2841ea213109cb3c86ff19a5436606a86d30dc61bd43779621085e02b22b7c56f072505be0e7816f0d121a141ab50c3a732430c135825d21b1430e9cc90c304c244229ccc25f04da09a486750dba1b609748855395842a4a5a9c9c41501694e46136971a9d970b4416a96551d954e36a2a803692eb112c4ba4737853e1cda9b7c1d329354dae8fe8e9507f2475a9b2cedb084e44b2747ce57084e3a3a9b1c26504d2424a9adc1af00d94d563b88400a69726b4a314e119daa10a21bbce1106ee00da9a4c44d27e2600a96bc4b325ad4d1e13f85db30a20c92550c65315414cfe223981698471afc61153358c924b6a998c6552d994cb698a97d4a657176cc2b53298cbe1ab2991c21704654c6607d83c110354c5e136803d028a541297ec1470296053479752c7884e59e437f839ca58b00f4a7852c181d20f34b1852b582be12fa129c22926fa1f74a39421d843a094a80dc2b7057a2d625e6c6610cba197c5e64f778a32406a799c0e10115397e7b98f3b0a323dda72ccf331cbe036472c4f3381aa034479952b38cba36aa952d17b2e9a460a10cc2190471239615b88e48f2f5fc41c18796a4df) (ReplayFast.packedGroup 6 0x12dc2518ab71b8e1b143288609096e0d342798f5118e230145bc88e51571371e2f086c52702313e30486c50ca20d342798f511b8e313c5c48c9911ca2b2a627c5f30896160cbb587c90f8e188432e8c4f2f3a2b526e3cc1716c22fdc6e38c6b8c9e4fa255bc623016620e42f086c5270218241a684f324c24a3c6358ab70b0e2dda947c44b1a1e25545b4971315494986601842917e23b762f69454907317843629381096e128c1c386090d8a0d342798f511dba4bbc41786d9246e14745b68aa91072311a76ec42917ea5f1496f4623816617843629381096e188c6138c9f196631d461ac3dd0d021b143288609069a13cc5cb8ad91ea2314c15b827f195e1774b7893ec8c4702cc25b84a30462182436284b7069a13cc7a88c3918f231bc5bf8f83157d08c62f086c5270218241a684f31ea208c461a86230f864984559883918b130d63408ca915a6312c65285ef2d61188e5ba86c7173508c660f8bff0d8e30aa03dc62312aa613441484c30daa01ea059d2a1016502ee07880ba816702cc1188c3518d1371eba58bf698d331cc60286472b622efa61ac4a31b8e3b74947864728f620743c28c030c4611a41bc93a1186a0e0c634528f98da3b7676e907fa7ba4f2276ec44b1812343c61b4dc7894633ac9d58c6c99d7178c4b38c09283a33ac32e842d1b5210a24b3c44b309a166c4aa84c30db21ebc41485af07aa146c91f842d064a60e430f9336846302cc2f9823112ce327460b86470ad61a44312881724ca5f5459949678b064b3cc268c24846302cc2f984a3046225a44b3842f18922fd469fc6471b8e51ea4b4c5830f864b3cc268bfc846302cc25185e304624e841bc83870be6259c21697f91a7e329c4b492df0c56187cb9e4231816608c425185e3070e19a42f98967085a4ed430885c10bf260e41bc96c108a2190415989691a7f191ca3d881d102e1e1491292bf08d125a660e8ca7283e2cda4b3c51b0a471f44202d22525dd0e1e07c956b0bf25f3a118c5e309464e0407c8615085a40a428d8ca72aba1f4207cc58324be613432e8428816702cc63a84a3096e12e405994c918de31fc22580f90c8e51eca4293a081f3178c07c86110b8260e463f837928fd03e6225842d087e31fc4b3896912d631e4045864728f6174c12c8d3f10424a3c1c086d90a4607f40fd86df0e0631fc605834f157e0b4413f8569022e03e420240b3894602cc65a8c27193e191c225947b103a1e142348379274232bc2a994ac8167128c05980f11956312c05d947b0bb24e8440f83792fc103c62c187c30f9651f462e40bb995632946258edd28f502ce25c84b7094641fc02293a106f208c4a2780b3011626f44c78647267902ce0378203016603c405d8387069d513e216843f2ad6263c045507f8bc6513c83f86690946537c9da86110b82535cc1c54df885a55ac6558647289e2b4cb8a94b4a9af0de4b6084510c820acca60864728f64cf440b8b3929974994bea54c1995632ec325933ca0ff41fc63a907f09465302a64cc6f18fe50f461c54c198fe51ec41086d92f9a1852a5cc8b10ba6365440f54ad9162174c40f8d95168141fea5684f50c2a5fbc040862f069e195483f8485242152d65f78bdb1b3e2fa2a58c76f262a1f2c41185830fe232aaa56c4b9096e0d3c32a94ad008a0bac33954ad8caa529c30a8673087e52ae18d808aa94f26f44d58d9f131d51fe3238d3ea67b112c99e8582a89f307c6189443a8fe160a967d2cd259e1a42a17d6610cd25f02a0fc65d299d501e1888cf0a543113c0ba8505257661bc40c834e9b8f371c95053c9905225525a7c2bd056e2d3a95bd43d144a367c51652b394621b1c52f5029a76651ea7a8c62f0ca6177c17395ef11a53d3e2e989d0989f2dbc6268c45189e0adc2a992b2934f17741ec844b134d3c9e76a848b09b13b7695b97f09c5f28cc6ae8a6085cf011432993a105ce50ba6b3cc051a662a72675c51b19d61f4430e8619283d352669f8b9115a634346524d3f889611a43d6878525e220742c188b118f12a8e60f8c0b154634ce2ed888a99d7501c28d499982520de4ae98d671c5e33ac6a496651a6511862ad855d0c6234fc03b805b08c2267a494d6d5037523667c68f372052510c82443e387c6108245ec5110376513c9e48ff0910f26644948887117a236274fcedd0292050c7a78f271d3e44247a853d180aa4f42a52cec32c954b1e07080c103ca00bcc41519782be4c72825cc7b18ee1ac455e43e387c65bb226cc44f09b1218678391ed23fa109c4305035877e0ee48cb502d80ae04b40f28e329b0760e427a4d3f8c6234fc33944a18c7618f4318972909ea171431d85b51b061282796c3b5258d16de2db85c9083d393e3698f1d0dea1c347278125101203ec7964f9186d20ecc1cf4f1f9012049407d8f1e9e773cec8258f91205a40d416a9706a91f1c84391870d26825394092548981f65702a42c3792e7d51de227924ca17f050c85f543ba89250ea8b0c52f22c133460a18cd0a03719fcb9b48dda0362372002c0d1000922060268880a8db096ca704d9b868e366a093c13b024d33a60a18ce8a4f30f8cbc54daf84ee36ba47dc63d11f533b667692788d73141c35c54698baa5b128e0c0312381228601f88a084df034413750bf81a25c227f3c28f1fcd3a5e85f828f1d2d518e433885930ca)))) (q (q (ReplayFast.packedGroup 6 0x32f45f78ae517421ac465d437780ae1224247812d06ed18e66a494c118fd02ee9f480bb0c1213ac44780bb0c7212dc32886c50bc20d349fb957b1ea2259c4aa8a4d139a23944fb495592c225544e3971313e5259e21485ed0cba284c9618a18911f02ec31c84b709461b141a693f71ea2288c6288ca515a62ce436e8b908c7302ec2e4c0b30c1206bc25b86510d8a03e69e89028817702ec07c834f0caa11acb3082b309461724a3d8817244a18e4bcf862d138518e63e28a028b934e04291446b894611ac2e4807b12d1172650c92cf142911ae5108a51188a178c4b340f981762994511947b102e49944eb9343142103c64c680f912c902ee95080bb01e251ec40b922524ca52f4174d47b102e48944aa92ef180503c605992a101760ba41a784a301e2181cbdf984d08d62b44aad8bd888d7259c4b08583186d0ba69508c1d0b361f2c2c18c0881e3195425b82e8817712dc05984a3285e182c30380f101d606ac0d782b104ea01141f180bb299103c6059942f0c0e1804305866f09460d3c1548aa3111e172431c80f10c8e51ec40f881d102e20843a0878525e21b6428d97210bb609fc14c82950152088c17e8111036a11ac2368e1307f2112c62540f199562d2c5728c7f296203c4bea98390c3e0de499e488f911e4e74323865527924a34320848906aa07d29e4c2b306aa3f040b1940e911f2b945a58281195619549ce8c7f2792223c946864102c612240f74aa3954630c2a17c4b701660d3c32a82e98c5e0ba4075941f8092500603982b085d312dc32a93d120520ba4430c07300de0ac2174c4b70caa4f4423a807727d64844246848b251a0ba443053c9986209fc1598325296231fa814c1a306aa3f02059c0b30d0a4f2481485fb0d7e23ac88a88032c3e5d54196928d0ca25fdc52c92b714954fa635f88030e894f26814834b205202cc2fd86bf222a200cb0f97552c321854bfb84f52fde5d14040823b276b4acc52689cd13ee338451452b3a56e4acc51f53218a064452814d0290e8a02ca814d80f01653c9e227834f10321362687c6472e2908c640593210b0502ce11893c1016520e696e87f1155502ce68780b310722964a3d8817244a02cc9778a389a1f20e40598a5a907308c441c8d0f0166128c291947b102e489481492df085a4a3c9778f271479148e5188a3f0a4648da41ccd0f046202cc25185e32a5e20e49c0ca21147e4bbc414923f2a5a058c3ff89d4907351ec41086d910714926532947b103e1e54a979248a51f16e42e086109a1f02cc532947b103e20843ca86d91a1e492651985d91482443cbf8837927422982687c2310946178c41cc3e509d254b40cf97ed0a3508c6118834b016608c441c8d0f1a7f2944a3d8817244a4bbc51b4d0f816608c441c8ceb8f3e41fc51f4c698f96166a41cc34b03ed0e1e1bc93a0846308c405984b709460e1c2f086c5270220e46348c4f18cd31a6225938114ae1974bb58a38907302cc118838718d220e451b4c69846212dc059838708961b1432885e1094630d4bc78f5118d2343c4f989c711ca28b2634ca1327fa28721c3c387149631a49678a58870f0e1c4b4ca370be6294469f8a18870f128c1c38969188b112c622807b287a284a622ca211a1e28c24b4c4a319d50e1e1c385e312d108c605984b7188a08c463786c5094630d47a88c5194664ff45304c3589e61822118c6c50bc24e041188c27193e30d46594231894608c2622c0b303ef290452985830f962084a3d8a64816702cc0fb850503124b9cc378f39285d07de059834b03ed0cd697292df167907de0598335188a07dc628947b103a205c9a6922524922f0c5de88251daa08f4243985f1a322dda924d43d0f8a2eba0fbc1f717873144a3d8817244a1f1496f8bc298a32f1463688d5068e2df2622c3350be64a3c9248c510c8e4b3c6228bd30cc21764a154c5197c2327462893378cc24b0a924d28f066a17cc25187c30c8e4b3ca098aa91766198490b47c38f8631245ec923724921f123e1c7c324be19845db528f81664a3c19a52bf8cc25daa947c1f70be6188c9308bd915a2329c3e2882d253e517459b5261a8f6205c91292df0f8a2f5a6e3cbd915a22e3c330831110262cda311d2cf24be198432e8bea866b02cc1a5833501660d1c63f8bc7157e2dfc32383110fae2ca219ac0b30696188a0fbc5e31daa17e4b87938103ee121c3348334930307d419881ee8c474dd405984a3068e188c6648cb5193e314c5f18ad9172e191c22587f11aba0ad440e8caf28b6194c4c08cb29993498405d4623816605cc9ba81f70c4632d464f8cb317c62b641ee85db0ff22d02311c17303ee0d1c9ba86890946188c334926124de52d46648641088e4a3c2f78dc728b60ad45d08b911736174caa14dc78e922074a3d8dc6a51f32f46548ae30bb6550a930c0452742088c1bc92610c8e51ec99e881d17b65bd45c8526199562e84327933c99930ccc2f183470d12529c9378e190b9e17fcc1c83791a925302311c5e3068e128cbfb8615271217ac21690bb24de52d4664866524c21d1c96586230b060ad45c85261aad62b4ca2e8b389b8f2b94a2e8b4a999355ac65446238daa5aaca3d8caa83ef178c34488251daa17e49c0848b091e121c30886690c8210fc664832d03ed02ce05997d30c452ade33e865d28024b7a311c6230166) (ReplayFast.packedGroup 6 0x1574078937908c102ce004859d1c7e19bc004863b30ba12dcad985c50b6a06bc6c180b30c16430a2cec0090c7661741f18e3e882b626c00443e3896e0024ad985bd0b8a16d43188d8300ee183a198cdb706be3732173c50509b1093e274928281f347ec34a81b1021d02ce00d81b7205a1282004c0f92782002407c9321089e0cc468c84b70166093ca97868705ce10541f18a5910724abc2ce43e381f261bc1f1459d89164b7c76a8a5687c703e499083312a5e05fc25b8f3909b259842dc85c107c5105665a8ad9172e314c6ae8cae85cf011413a82e6866300241988647082a1de448395b113351056004834f0caa03e4b3082b30662113c3439331008a093c793848b1daa105450d979f0b391056613979f15b10cc60048a59049f03e49508189066103e607c834b0012093c42d80b3049e12e400480f9082a4454611848b2c324fcc76a93a724e6273c52b8a0b14aa1ac44fc44158012093c5258009049e296c20a8487a59e28e220ac00914b2093e07c80b300120d1c1548415049e2e245e995ff0be6319a127c41501f200241a384a30896121c323947b259e20743c2875308d20de49d0824e8b3b27443dc8ad48a47198415a859c849f2efc55c8b79049e31c2243c44b0166105407c8009068e01249ba82a917c22e5433083112bfe0d842d1981b0eed105600480f90092327c22580490012128c65a8be315b2191c3f8881d0f0a1d4c2348379274232bc1a38b97049f08a4a6341f790521aba07cc00901f207dc127851110b61b14059865100ee001a127c1f70e8a002407c81f709163b5452d824f193a2b2c64d86472709093e52c986514ad07de0fb80f90a1217220fbc0f90a1200242458ed5017505ae98a903681f3002488a80b3096e128c07c86c50bc2093c0b58a5b189e28e20b5c0f9222a172207cc0f9016600241a78655222a02ec41d88251daa121c1ac929b058e381432040f98166002488a80f90c0202ec25c84b710763b54b878f3324ce0d549b040bb817605ac0fb840ba8f6205c9129265297903e6059911501f248420fbcc9d089632c4c338c7281f306bc25b834f0caa03e20b5cc171ace309205dcc27193e32d46598c7515b209fc2ed98010fe10026004834b0175002605d8009089e346434480b3096e54bc0bf8331232e05ac28181f71fe216e42e088bd130a0f8e334983683ef002405d816b0d1202cc26681f70cd218043038fc5251907de00480bb2a5e12dc7a884a3017600240bf952f066205ac281848b1daa113c68c92490a4651ec40b922525be27f44e98a5d147a1e5c517416b817605fc25b986f02d607dc26c4331896e1414bc192e730de07de79c85b90b82598433484068013002405d8689016612dc2518347232e07dc2fd86bf11d644541968331065e12142459549251a25ec76a8643274e49cc1f185fb0f864acc2f187fb0b9e10541ea81bb0222102a3e1ca4d149e27dc4e686b11411102e225932687c71a2444a85e3080e173a0fbc0b3001202ec1a3868907c619a4337860b130a1f0c0fb9197097212dc28892591c9241cc8fc8f79241e457c7e78ef7078609b42cb41f7817600241f186690f8602cc303860b112a144492c81f7081606dc0d18895068e611cb2a80451faa360c2ba83450c7e617470c440b836e068c30386010cd20d1c344832d065e19042e79377090e102c76a93a128c64e9c75b927304411f0e34484b9300d0f8e00483e3017622541f781b7034606d405980090a22496419090251e163a647bf80932442107607b903887c71444908400981760124004424f897220ec2fc970f1b62553a024c5fb25d5002605d8347016605cc00498472caa011425b84b9083a03ac8028825035e06ac25180490c16181c1f1824e809302ec1a380b302e60024c239655096e12e420e80eb200a20940d781f927e6128c024848b0c7201144128347111e4c246548623a3da54cc8814049835e4842004c4b7097202cc20e80eb200a20940d780bb0356128c0e78903001201147ea80490c161064127c8711786188c93087c2809310740e780b30972240c05d8009008a3f5407584b7056201cc802832f104a1a240d781ab09460124bb1887d083201141278871868e3324a64441d817605cc0598689083a19a4300860710e24e747e0487182e61a241968641251a12249ce81ee883b02ec1a38689083a261432996b300665b0405993a700624a740d881b5096e12e49f99297104a37fc1d48ecb1c1e475c74a921320ee42f40688e391575093e1a38bc30be61abc1278623105a498459b874119465a645c7441d817605cc05984b7083a3f049e8863529d20d1220ec0bb065e107443880b3017612dc25c81730376039c158827504b24014412834727e61a24ae6895508ea2f0c90888df0c46123424592611c923cec761898903fa393a438c0bb112a178cabd8639868e2f0c31192611b8d107625c84b7017605cc20e81bb016611d407382b100e64fac321834727e6234c13a8259200a0cbc34484a32b9a18e41bc804112aa4844246848b1c923b3c75588d910e20364727495581ce11143018414883b02ec197832d096e12e4059834727e605cc2518895036e178c9c4957b274e49cc110926f0c720de420e895527a218cc9634955a6ee0ddc0f7441d8bc64e24251848b111e1a4441086d90a3610b420e860c911f)) (q (ReplayFast.packedGroup 6 0x515a210c43d0bc610827bbc1891e72410a7a8c5f5055a49b4b8682948d3b1784364869c956f155455b47fd8aa61ff27a7c65f25853d1e32a8f468b7f4d4c9818cbc83eb07d42df81f29e8f225433a4f3b82a654aa78bc4491e2d3c9e3de84b09e2f1a0415b864f297d3bf62a994b89def199c12393132ef90f7e1ef98049deb0e2c2c886788e970f743a598029d9f01146ac86789d870c444094eb3808a274274fc2bd2aa62eb2748c6490c8a2e4a73ac6530ced39b618882b52d8d39ae33382bd100d1ea61e185990f5210e272ac8b1195d385670a9052830718ec0c14e4f87ca57b2725c287059608820c1c63d03065ca271cc0352c351cde06687369c4716e42e0860c9c3f19543394e198c6619ca69fcd3f221938568a6835f2231384e6748cf91e69373612f826921a1371ea0c80c91d9136de168834e802f098400b4c6b827631acb824c0d8126033c60689a1085e58026ccc12906f24e626b6c289014d359e7a984de821b0434a0b4d6384d209ac8a74d5984ee08ca6a4cf771fc1351e73685191d21351690090789a7f4dec84e8d471cf133de10b967a99d70f34a164ce7809e01347594cdd81da49da664c141028e3c5a64dc051009a3b42638c3bf07664792308c5bb0b861842103c0f7040e5c12634d6d5005a5952628c687099a53a42e74c4f85e60404ac84c4581ee081c2b44c0d819230164d09577296d300e06880cb1ca92f4e2e9974897873b84a6d8e78977f0e4c1c880892bed2de61e283b923c12a8e5518efc957748247e9847b23d92ae607d95f895473bd428c8ec494bb0ee48ed4a399ada41d2517cbcd0d59280e2ed8f4e93fb173c04f983c93a709ccc054989a356469428c9058801737ac00549558312385247dcf8d20ca11ec83748d98d023372005c06d0015165e36a92dc8017165c90e800b12aa002c46c90511bd2462c47d8c8b196a2b64323844921aa2f8a47dc989191223ec6394989a2e207a491a8faf0c5a463cafa80d901ae45fc305911692d317b44b3c5db299925566068c270cbe309454e85db180a17cc481c647285523ee56b93a3105248fc9a18be091b3002c50d800b139e296c52c85db299a17cc51c48bda47e1b549a34895863a52aa005d18b0016223e8c290510a3245fa005c597231e002c289487d8c6619c2438c43f0876022a005c68702ea06fc0de840901d218e426f83e508765c7494581590636002a31cc5ff0c71217e01f804d1073099c55d47c382ea137234ac26b0dc918e6302860f81d2211a2e4d2cd2ae916f611180448b47129477f459d98d24eba2cbc50b23151366604842f17f90b6e2ff82da894309ac131825d210911ae753829f1e8d118616a828f14f910562ff96c287c710842ff85ce86ef112c9a542e788120b6e30285ce849f03a49c94177a3e248542be910481f303e481d80d31cd503e606b80d11ce903c61e8943281770f4430a401b82520efc1d98e228013006c3048009003613cc34c84b708c102ce4c983831281006e05984b7001256cc09485c50ab6006c4cb89930ba60e0c4a0895b111625fc173932109d203c200dc0b3096e0024ad985bd0b6a05dc00d80bb0cde03e4308953b2b4903e609480410ab661f48cb860b2ba6390c6e58e0f1ac261e40a484af132244da05dc00902ee391200dc00902ee4a0c0598129008212dcad9863b0c6e156c31884750036093c33786bf01f2350c7218dcb077e09b416d8917017638741a388fb00a6086494e902d039e0794c3c8d13030e358474f8d5917250b6e094804102ae34b402785a28177157405d40f98036158434a837701f1093e004817725061054245859c82ef00242de85c50c7618f431b85b50c6212dc0da81a3036e0b6c17384d9049e12340bb8e4a85b706dc0d181af036a12dc00495b3025217142da855d0abe12e41f184f51b0619bc35f83ef087e022c1d4825905b614446738d151c3e35146e68d63028a014c1d9826e85b712dc00495b30b6a17146c183e30c1619bc0db81a3035e06d431d863d0c6e18c416d84a11c9607acc3b42dba05a61da059c4b7001256cc2de85c50c7618f431b855b0b6a157431880b305ce4c8426c82db091a03c40da84e9034606dc0bb8e4b10be218c3dc886688c316f42da983682ef50cc92c861081e34c04941819f00de1d648fd8444816703c405986bf08d502ce07880090c7602cc2ad86370c620d1c10c8129097212dc230817700ae016402d806f2f62055cba38d7f1b3235846968e1d1a26096c09e83b30b2d05de05980f108c2002431d855b0c6e18c41a38219096e56cc0bb85c9222a123407c93b48b9303c4235c00905b633ac69f4461868e12dc00495b30b8a16d425c81af112a360c1f1843f00e60ac418f8dba81e3002405985bd25d60b6c2ae86388167002405980f10d7e11ac16d40f181e2391400440f1816600242ad83e310b2215442f8d9f10cd02cec0780090aba11d4059848d091603c433784610b9201646cc8d2d1c3a390c9e38dca8b9356fc0ab81290082006c6968e1d1c86372c6a183b304da168e09f80fb27a9118600482db096e56cc2e285b50aba128c6c1842d0a361f4c3e8923f244a4b7ca5e842881e300240788e44882b00240948631096e11d400d841527a201dc67b8e291a86442470e40f180120b6c25b95b30b8a16d46c183e3313618c4339830f0552) (q (ReplayFast.packedGroup 6 0x37ac057819d0b8e006c31e834303be006c35f8348815f0cc40ef860b0662006c0948379015e494485640af82ae12bc198801b015e04a41bc85c50b6a107cc3e80b10342245c69d8d551a12370c6b98df51bc63c14059858882af006c036853909ea0cc4057863d0c6218ec2b0855f02f25ca4ad780b300364a240ef812906f2574c25786bf02ae357c6eb4157b0fa1604094804102ae3484c4b90810dca35546848d3b0e0e15a229cc6cb03bd043ec3e82f8816302c40d0810e895f02bc00d845b8cde37e2198c0af03be006c33794c483bf37e400dc55d0abe02bc0048c070662006c22d860b0cde12bc0d880b330fa077c0cd81291ac238a46e58e0f19ca350c0a483f904dd12be0ef855d0abe02bc0048c0708b602ccc3e812900820cc43378d611afe3cdc72184af1071116e05783310cde077cad243319c8a077e0da81de801312cc00441df8c62077c29c8cc7015e14e429b80090662544422d43318d3206dc0ef812906f2156c1988d4a8d33266405785390a6e002435f81b703460f4429b8699132126660ef8dba8d3314dc07884e90a1514e631881df0ce61afc0ef98a50c6219cc057853900121a6409483790b8a18ec2da81a3191a26640db81a3173d323631e987d05fa171c1a2834e973f24bc31b851303d207ac7d3499989c2360a4c8c637097e24bc0aa8fa68b13162414e41df815e077c29b83d10012506a0efc0af023719bcbda40b3b12e3492057cdc9015e02cc0cd811b1bd502ce08d8991037e046c05980af2b9e0564176929d023e2e7c07981df1a56386c68d81571c6a35fc7218d2d1c3a1e0438995f89323046c8fc80ae823702bc05981b50366573c9c5860b0d6502ce05780b3033637ac057819d016702bc4c880b32b7606fc176929d1a3604a46b08e291a864f2c67240b3815e02cc0da95d881674e2c36291c5132202bc0da863d02520de42e285b5083e18ec2ad86311bce046c27a80b32e5238cc6d981e728bd26464c889991ac1264671380af2b9e471409480410ab612bc4cc95bb1c6a35fc721814b04ce15944c8964a933306cc057c0af1e1d1ace6d381290ab633646b98d271be902be05781a31a5102be78780af00da02bc31886990ce102be057938b0d7e171c31e834302520de41aa8d0a815f266464681b7133239648e2863b2716333464a94351aa202bc0948d1508c638da057c3ef0b8e18f42ae85610d660d141a782eb2b2e42046bc8129008234ac70d86df2682347c057826f1a69347e71d8128992b06dc31d863d0c6213d4b9486bf192933362578d4f01a6333264ac129008215742b08c95069e0bacacb83551aea381c6c680511071325664a807500de1112681c50d06a2142a359c6b30a1614448168b9e992b171c31e83450d6632540f4835a992b18dc5cf8fa703d6144a4cccf0f1a52068c68195d91a0638f4ae598a504f206dc4cc8d1f0d7e357c64a4d7d892e04d26afc1e906ad347e1a387ee933361f4c4b90811c4e3964094804102ae347c4cc8d7d226d340e69498a51c4e3964094804130fa06dc6af8d51312e340c84092faa40307a4ab34cf399e604a42ad893d070625c28fcc1b11bd547ce17697b0a39f07bc42b51cb81d202d270dce1b02514716365938a9bcf4a746d9cd1b02520de46aa98a319b21bb469d4d29825236cc6f34d1b9a52346a713c12907760ef47134e59abbe57826afc129095e56dc72c4d039a0604a26a8c12906f256e268dcd5f0282346a68fc051009e347a690cd211aa204fc68d4d21827a052469051af83d204c28c3c71308e542162139084a1b746a428c91ae9b9b373486d501f8a2251dc2894437876a0e74a1284369a93352480f515f879244fe20981869c370ecc1de8e1aa2034ac49e98233006a0e2a87fc5e32e81439ebac8e4e9b9f0f0c1e08dcea14f126c3384185a3e6061401b509584c2220a450c86f223e439c85391b31f6a3ba48d580cd114141260608980867b62a419e4e93a2963ea418390dc8e6f1cdc8af4d479a8e3a4a7e7c3b7077a470a7aac26d27e13c16136826721291cde782913f1f9e1cdc8804f379e6e05247aa4f37a092051479b4da98bc6103c6d49298a0bf452c8fc910ca0a74374886829f1dc1411e829918699f3178c947841e99d333a467c4f8d878a0efc82f4e7599fa48ac6ce95ef1ce9126e319849a9ef73dec903846323a93c3e0948d139a26118c71a4e13a0de206c7c64cf999f2384c0a08f0e9e6b3cd48e591f7077e471279ac3c121fd334666892fd1e693cfe01e803f1e7d3cd6823814502923cd287fc3bb0786473a864d0c92276097487f50c984c209ac86451cb877a0f148e551fb897212dc0454ead809e0134756504f8cc24d3c9714f31a3f63cc40a3904ea3f7052c0a18f58a3f33b847d4873721b9479628c9318a3b70d44b0e51a5a5e2600a869c08121a53c560a38f14a05319942f89028a32f0ad41888ef68f3350c43cc880ca29f0d548dc49478cc6251a829d1810a32414a548ca910b05084e3e58212a29b38245ce511782d65f52842c3b5266541ce2ef860c9ee306247b843898ca60e22832cb391952091c5ed5051a7422742821c5550be2209a7e0c65f1f8140de331866717d940a612382b506221d7a6b4c6671ad13fc66438fe196564b945e44fd58be251727e2c2ad04fa0a527e0c5f5056a516cbd34f7f8bb6) (ReplayFast.packedGroup 6 0x460678427002102ce04780b286bb0d744128ed50d96171429b84b30c2a20ec71c929a8b0329042c18a5286bb171429291150a6e1b2c1ae84ef09ca1b0c58f8b230b012ef658d8b7518b25a645594b23a742011483996df0b8600d4a9a96548b0305cc93984bd097612cc33d8a03164607bcb8f80311b3659ec2c04b23940649cc33d94e91e6654d413a85818c8e1a3c40b9225145e1604a1e8d0a8b0316046254b1fa22a2f5a31dc39926910d762e28525222a1b2c3618355097a12cc31d835c8d87171429b86ab8d96185231dc1f52fe60384af4971e8b8b0d2436192bd0b89094e156827d04a517161a486c3222a149c33c8cf30c2912d63559166869313c42e2863b14ca13c427285c50c7632ac27784b50caa1b2c63f834930064dcc64b434997de31743e487c70f2a1e1458f8c3102e60d1c1a48cd919752c7e3e6931526862b9225ac4f10b8a18ec5d0864f09ca32ac22584ef18ba4dd425a87c7243d12d63658ba117de524465e88250ce219e4b13937f096a32ec6b48c968c7717142788b1f0c76283a58fc5c509ca13bc278863b17b21b2c5e285830f921f349b49315257a2edc5ab8b1f152633642d98be6963f2eac4058afa8c7713c427785c50c76112c330976b186e5efc99b463b8b8a139427886cb0c764af45c7463b8d96198459b9495056a1984415934d22ce18ec11e8825194d2c462ec85d3188d171627885c506aa1b2c95e834f22ed2bce5ed8c6f167232a477b8c868b8b2bcc58886cb09ca13c49ba84ef1646336468486470d1e207c40b8795244a339421685c5163e4b945d94b1f8c8e24445ea8da11779171657b85c5163d339696b92f71fe1336636593a11a0a0f342218ce4964734246258ad318de1fc41eb881f253e2f6c59c87f90bee49b467a8ca895e71b2c2778cd91a1a10b4221844119ca112c57992d325ba207c3ca927b07062744c308b229a1b336458886cb09de4b5cb7f943d283a19845d84cd989de3362685c63d1566316461c8b1b07ba60a49d44cd98c7a3362682d0730c2a170ca5186792a6a434c672d3a1008a0e2c33c8035112a35621aec35d23712c4658886cb17af0d6c8dc4453a44e56642294b119622149c36584e509de33941ad8dd11a0a191c5eb8d098bb617645544bd7a8d64b845eb4d05a0ca43aa679d6d927e5339633888250caa185433c96d92c4d2c46277844b287a28cc579cccd15e64afc5884bd78cc22f5a160c2c130093366a1e888b1871333e1a38d3c88a7114c1e49107260a489a666c5f53031331e75b8916992b08a4087401b80363cea646c01b276d314600d8c508c1f006c30742db80360b6a638c01b2b21313e00d8c4e93fb006c4fe4639803618e2173c01b05cd093e00d824e87c7006c1f14c0780364c8a5d6c01b2a552e7e00d933082df006c0b74a77803629da423c01b108d261600d898490bb006c42e48a38036228a455c01b115526ce00d9660935b006cc034999803647024c8c01b250124ae00d939c922f006c68c48cf8036586204fc01b013d20e600d94f68de7006cb2742f180360bc2179c01b05e51ace00d963c892b006c24a41098036042205ec01b01791a6600d92928cb7006c94645cf8036173a320c01b0c8118f62ed85d9156518ee12388e3175918de2f1954e8c6316ec2e1860c8b8f00bc01a83e910290cde00d8685066d17162f992e28b6b0f146c245a58c5a608a2c4d49525c62bea0c2d5930309156e2ad8a648b03176433d90bb195232945c88ad3167241941148d0d116217c413e908307e24b522bcc1df2139158600d82c52b2234f22afcd911801157631a86748ab728fc52389ed141e382453140b3877602ca29cc5f5222d12be6b392f488c302a46e34129827e04a222dc65f206d108e1de8c70880f1514a9d43ab809a43621a4c64b28d100860a58020866316e42034251807a4e6a0efc03f1071065620b8578830716944d6415784e236d2094c25f1dad043e3259086802f0ee400b40b387f20354379962a816303bc1e88f94815f09fc682401b803602bc6f5401b8166002405780b100ea006c95a852f1c7d02be05980b100b6016402b801b0c7a156c2ae81a9015e19bc0d792851d4a160447088e7119e196c49589b2815f02bc6fc40b3803604a4059810f034a344a087c0b302520de405885c50b6a108c08740b381663722087c05700b60eac67940b3803606bc0d4863d016201cc2b0855b046a01c493f40b182ae043c31881830162182c03b40b18162006c0d480b30ac218f4942855b035a08e435941839b9202c600d810f0a7e02cc66e8197035206b40588dee821f055c059801b021e057c318853b032e06a40d68d99032a4c74058818300da006c29d84f4832b006c0d681a90c7a156c2b0845b250a08e40ca410f821e37220cac63d250a366409483791b4e34246b98cd9314611846e1410f821e055e0598dea821f006c0ae80b30c624e2c2a08197035206b46cc810f263a02c40c1811b80da13d2087c01b035a02ccc5986b28167006c059815f0012043c2a28250821f02cc004801b02be18c408786730a8e06ac0d78195034e49ac1048e3f016318dc058410f823602ce00d81a7003606bc78740b183aa07447d340af835e006e31e801b066212bc087801b066212bc05797b100b2015c31e855b30fa0bf42c088cf11c2333c6fa40af8036)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x410423887a70fba44d43fd912d07f60fbc8a18417224e42d41b483850efa1e1cb0495cd26c90fee89a87a704ee424c0408089010a3834868914304b206847fb83fb028606cc7a643fb81b200fc02886d30dea59e41fd47fba21611c43d38277212600fc0408089010a383486880512a1241043ee913501b209643fd83f32c9614648a3913d0916506a3fdc13d0296050c7d2913d1e9a03f4acf47dd88e202241f9913f22851e9e8a483f307860efc89a92c1224d11c688595092082020404480851c1a434402891491cee448c3d3914703d2078c7d28ff70fba0f141df83b908e11f7612c808101120fccb32826f226a0fbc22247a7a08204f47d281e9228d1ca60da91428dd3052cbe4448989120bca1f9d14307e612d6a839040887309b444143fba9863b6a1f9c1f907e63e9402b83fb226a14dc2e243fb885a18521f9d14307e644d4293914687e70fcc8a181b31cee0fcca84904101b204f428b81ff0e421c8c386934107f658ac056912707de58cc8969147228606742928ff7157244f21fdd143012206747fb43f3aa12410406c9143027a145c6de8db91e9a03d425a8e7703fe1c8439187270dea1c349a087030f4e5704aeb89370892199c15a864f0dd21ca43d683f31db601542e284a308d20eec1fc843887e748846ab9621011e0fcc1fd9457015512d68a184b5227a14948a344b5aa1241048a18517096a06847fb44b5894603649a2847508f612d483846b188ea505225ad415225912ce133826121264e948684471a27a44b4893848b2829114e09e81431f4a517c7a6436f908e177cb2b4349a0424064298902285f70bec1a4836f0843177c365938886df2c2c0d58047287a1a9462c88b1102e469461c434985f60d24a1e836f0d1610821b7d1150bf61b2c9bf852b20e50d260238a33287a0bee17d8b0b0c8e06ac02383492d0e290c22489f7162219ec347881d149a35a450443498c8e0d245918c8317022cac5e485d90cca091c25a868e869327dc22486470cf628241a4881d25ba22c449f8c23188d0d2615a96e5149d0bee323867b0356011c365862f190e5f9c6258b910bb21a3c40f881d26d21e1417d8ca92dca0acc1b78ca5070611c4a3942fb9896263c5c885f9154232946ae8ad2835712cc36581ab09661b2c9b9863305f65f5c22983490aa1114e22984ff0d965f5c293835b2369114e25986cb26e618cc17d8aa68843011c51892b7145106ae33c987109661b2c33c815d0c2a110422185331c1a2094102845280f3259447f89591262247a021c04312ee118c77f4047808e01e4365843d1c4613bc21087fb03562c54297820506b645ca276c0e72aad011e03c86cb087a388c277842101ce5004023419f92f223244de896513623824489404780f210f427786cb0aa212f425d8e230842178c20d80e71c5609d4a77838f006a00cc7ca8e1904b24014259854d0c6e4a641bc860d0bd61fec16e84ed0a2e5c7c0cf91bf008e19549f54047ab9a047c72487dd1cd21ac45a78b552096011c75094a48d63280c32389f116d60c4415a8af311162afc63c86b118f92dae5bf888b17212d561888b4f970a2e84577914d16f91f762718b4f15262f9c57d96990fba48e25a7ca030c8e27c45e3888b17b527c65e6942a89c72d5c5a98b590f722d520cfc2750a2a0d6c2718199033e39cc7498aad13e12c5633c98710aa12c4e04980f50e421c8c37a870d0e2e1c0caf2880902ca24dc3338f168757023c02680d100760eacb254aab9da60c1c75c4aa78b8a152a2b9c6992a3615ca54ec67b1efd289e2ed93e52d1e0a522f2c05726e115c64bd86530aee5c5c17893e284a71adc35086bb27ee094c2f2857126da0e2c0148c2284a74454283806d0d764fdc328834d04a6289c5ee8c9916763134bba9386944f289c5b78aab0dba2c52513c553128617545c48b4f1596319c59997a127d9094e5838bf716c22a741298c208d431adc35d8a1b0d420d344fc89cf04fe4fdc5158651158a23943b78a550f96500c90f84eb14951a8635d93f714561944350927109d629544a18a4a8d6f194435d86b70696494c9fb9271149628ac4a18a548d6f0d4435b483b856a0c443f4d6990fd21a7a3d9d8612df913c6b2f84e9203d0f7e412959522350dde22788192575025e44880971a5e0ddc352865f0c1221dc27884eb16e22dbc5b685ed25be29f42cd955b105209fc3d787b3247e20ec30f832486ef093435240978d4a2bfc04b8d2f16b5025e328809717ee13c434e40978cbe525441588290f6e4b2c30489191236197c33e84eb17ea112432792ed28ea0ddc261809701f60ae41ef436f8d964e844bd937f06de5b7a352ca270d4a2a9c6978c40954f1a2c5eb9535058a0d1c13d8aa71c16176c49ecb1f28f51a9661f86a518822dac5539243102e48945d892e516251a965b586a518662fca352c93d0d4a30ec5d88b2311aa310a619c32117ae382c589828100da2c8c6218c3310160d345b54bd797e62c4c6208bd7187a174c3b38c3f98862c8e5918a2697af31045f98b1317ae310c9958aa6986717d43b69315253e20c496f82a319ea30fa5ebc93d18452c8e49e8c33162644542838c3b2c3a308c1a88bb1187a2fcc14083dd0cfe4aac3b69829154d2c7e41186db103e1d0414a90c106c1294e9df84c29077113497684a52e0e11b2361d2f32245) (ReplayFast.packedGroup 6 0x15c75c813d007a049c76f805b1de6016476980571d7201c4039831f05a224dc094870685470fbcace419b8e3605a209fc0d710c20062094d0951e19049e02c80571d722aac09482f5027e049c753413f860e395c01d805b1de60fcc230813f07723c3209fc12900b2015c7698eb9027e0a8c07d8ebd03363b9a1f9c1a91e0d0c1e0d88ee6825304a417ac2d1004e01ccbd88ea705aa08cc766412980ae3ae402c8ed305ea0c1c3b18128860f016c7798efb076a016402b8aab106a3ae4785847b1e063b4c12f813f11be24cc3728ec90a5e241c21988fe860b075c47842f580b63bcc02b8eb908f63c0c03a807108ea35bc7854127a932049a151c25f060e337a141c2ef2b29091602981de841f01449f741839de206e200cd143003212d203ec0e52e8d006688e801900fa3fda00cd11d041e006205cc4310dc900663948e77030644f41fd8fa5003202e41d883d1226a0a0cb3240b9830644f41f982a3283500668858f4d01ee39dc00c8453048a00ec1fd8fa505ea449c182962906fe117438d86f90706058c7c2913507e64e8405c8a5488bb013c07b87050e221b8c2b4831302450c1637783050e221e9a1fdcf4d05ea058c0c1913d03f200641f98dbf02aa117488583fb048a058c0c1913d07a20f2c89a9149225a3e14232d3170ddd11760aa866d13590bd673b8163030644f40fc801907e60f3c17a8fa502aa517c1fdc4bf001206e217ac0fb030644f41e78379048a006422983f30546506c492910b1e9a0bd409183052c520fbc4699744860b4fec37742f581f6024438793410e061c64b148c6b02cd0a8e0c1847122790a0e25991488173060c00c842d0a364eec3e98edb259648fc04980b91ad605940b393590c565f520c1c183223909160688e770032032c6888eda8307083c73b807d1fee450c0da81830a3244d42519071081e4dfcba641839e9a03dc04880d1094600642298dbd1b72566c0ff86ed2b8e0914232845d0e421c942ee912d0e2e1ef41db816502ce12c413f82b707b211e40c1954c848b006422986ed07de58cc838423181c622d42f18cca8033451c00c8edb03d6448a107c1b72285006600c8ff700fa447200cc2310caa0c147d280fb2a12410409e8163224609141078093019601341fd83f305061c6c38e87110df652243d380b908ea0a8c885815905de0bb4849803f00324344b2982550ce20d549e784be854711d4a8483fb061e0c1c84b90d105ea4a6c849803529fe0ec41cb872e850708c41689509060a3e9407d9041027a091404980cb009a26840b282a303fe12a46a094b7218a199c22686f9057a1bf48859097062a0bd4141909289530c147d280fb01260594118824509521bf488544a9841e17dc11882d1060a3e9407d9509048a0c3c84b82f526c6547c140830727224aaa151c20f060a3e9407d809302ca0a041189509208204f412280cb009a1c8439386f50e1a02e4a4487a70bee0af43ec86670bee442c3af82ef003200fc8494231841e1d442fb950920820c147d280fb048a024c06583fb2816442c25489a102ca0a043ee874705460c1c12f82312a3d1f76965858289535424820813d07f61c6c38e87190e221c8ca44824903fe434494d93a50062424cb5994ff095244f23ecc7a7057a092495690ed2fa91d46a849041060a3e9407d813d048a083c04980cb009a3504a5b90c5180a113437c86f70dea199c38887190e4205940ff875112c60af48858249062a434414193a5212509161228fa5060b451c0f49122848b3d34a849041019636e412287210e1a2c4c3d342459e9a03dca8490410286083c04980cb03fe0c1437c871b017205940b382450e1e1c0c1189704848b083c14085f72a1203dc8208143007a024c065804d29121e9c15e89630ad21c1c00c92ad2b5a1d1a00cc47504820914372801907620e5c1b3872f874e44b2182d50920823d340a183f30e0a1c44b8294890f4e1294168831108ea44f4885830182c2164425f420faa1241046de8db91ad61be437b87050e221c64107823d06023e9409e94890f4e199c1828f4d2e0a3d0c4d043058fb2442ca8490411ad61bdc107911d0e5e4d8c84983011f4a1be438887a7060a522433380fb027a1c6404980cb009a0e6c4d0816506221134141472f85ea5652141c4750e5e0fcc01f82830dc60c94254876b227a1edc492847f0766449a3ecc7510dfb0bb488e43018e520c02332c1532c4d0c06a8490411ad63d340a186f90e0a5c14168820f07f61fbc885829d2126234c1804249860e1e9a107d5092082024c6b5820f21a2092484986f90e6a096c105824b0cca1bf4394c72922391d460ac83fb063d1bf637b87190df21c14a8490411b7a36e47a6814301ee5c1414e81670896606cb6d4249aa1241046b586f70e321be43828093044609247a6814301ee5c140b282b70c9e0c441b0875105b1092612482f52239092694e8fa5060e442c108c1590ea9083e8689509208235ac37c87350e22362c84987a71f4a083c00980f704923d346e682ef2539083ea8490411ad61be438887a71f4a1cd48688d8b21261f646e686fd041e084488e9509208235ac37b87192682024c0b29143064a06dc3b68e770e8221ccc2195dc8fb3054c3ec911c8f4f04f4a5d43fb87f60fcca888471801244721fdc8e3010a0204044910b1c1a09dc86891492a12)) (q (ReplayFast.packedGroup 6 0x109c2178e8f0166470a182c04300b626f44b585e1098e3b549fb889105fe26ac4da89531272266c2ea85ef113e1a0413f842f0ff902e605c804310aa168c02d8ed51096211205cc05b1daa010c05c85fb222a200c283835120e60c1447f891f115e5a5c4ae43058b460c14214986d11f10c1619185530ba622c4182881f120a3654452432380e201bc039807512e2260c1fd88ba860b0af42e988b10c8a5a5ca08881d102e22cc45b8323118102e60bb896b0086168c02a805b30e6075c8348e4103c63b544da883d0096015c4668243048e0c147e191df202e04f43d395f501721c4a182c05b1daa26d402a812700b2109c18292028b470154093805b00b243d421390fa898f5e3c01380292806195c27996ae860b109c2be90fa82ef010c02d805900aa3b54182987302ee257a182c6a70086131c9fb80470b921a9c023830489b725649ee8964898f1a9c02184c709b6172403686510c1213ac28584e7801219c226dc4c705fe25940d584c700b63b5417f9303129a010c014807509b61394435838b26d5136e2f992c31319131e02d8ed50ae620bc36c88290daa4b2c021807100de00a40398075098e136c458838b2742260c2c1895c89b706ac02d8ed50ae620a436a802900ea13941c593a1116247b44b8933b133d131e02186a70d16131c45884e70a26075c26d44e780b63b54353802900ea24241c584a32742139c4a4923712b9131e02a812700b600a403a850b2af211d427a838b204647b48fe910923ad010e02186cb0d421afc2638305860a136c02d8ed506071ca418188290ae74b7c977895e86071b5432393dd0605136e2b984e907ca1d641d084da8ae7016c76a807100de00a4039807507164e8427385730a26242425188690c8e214c96d941312bd15ce28285a30ae6257c4b9894b0f62267a2d1c96b12fa254c3d889aa8ae74b7c3dc882f12922574bc0897089cf266c4ca8bd330d5136e0ba868700e2009c01480750bc60f94c0b841b0c6612fc1c794e30cee15cc2d144c780861b2c35086bf098e136c02d8ed509ce1adc4af92df10521b5437e46b780b6015443c44e780861b2c35086bf098e136c02d805510f225aa26dc07100de08240fc805b1daa00a403a84e70a0a13a41c593a10d6e266c4a9896b09b626aa35bc6470d6e265496d89408d6f508c4ab86a509b625c2273c05b1daa139c35b8729931e510c4b546b78cba17b496f856b10521b5445887f10d6e507449346b7804e01ccb9982331d65139e4c3895f1a66224a263c4c700b63b54038806f00e601d4434886325be20a436a87f11085131e02d8ed52f5a058c0ba8173098e26d491a8428898f058c263898f1272139c46644c7a46a4b7c26389268d431b2c02186c50d7e17264de805b1daa26c432e89970b9225e4350896524be263428287508d43016c76a89b125be20b43ca802900ea25341c593a1134a5fc44b245c9a5be20ac3db84a5128e25922d1cdaf03790c0e9f288848087445436286b700860c0c36586a10b92266c23a807100b6015403a85a28d431b1402183030d6e1a844be85e50946191c6cf933d070e26aa350c6c500860c0c35086a380b63b54a0e865d12e51a8602186c50d6e0c0c02d8059259a1634c2e84472466198432e890c86071adc4de925f0cc2244a021c6c50606263435b805b00aa1a844cb804323d11a86397886686071b1435b807100b6015403a86470e52145c8f48043131e0c0c4b685a3897e168a181c05b00b21794337985d0b1a1a842238987156e1a8c48290f306064562021c02900ea13a41c5986f00ea01c428b84bf00b6015402b8eff008612940d4819d239d1ca636286b70e52266c4bf986f12de4e8c41486d525ba2504ba7875189d21d62394c6c50d6e015402b8729131e216410281ef02c605cc91a89268e5f015402b82052fb11ca602d805509ca47a235bc6b70d96256a382c20510a91ade4b286b712d51bf63f8887e8d6f015402b86b712ae5bfca11895903f25f6442a46b780b63b54c37895f30ca2562351c05900aa15f4768842721f11a8602d805523de3c2421391fe8c57016c02c858c8bcf07a445144b5a7661a5a259c5d92fc61a5a254c44f0d0e25ea244c5e726d9121e30385ce88f35f7434844718caa3ee432044618c9e5c8a22ec5fb132110169e18405102d114e2ef938888670d2c35143fb87ba1134c018a530f9a187c99643f3ad6e0d5a1a6d0db20b90c7e0de81c1060f039410442f585ea286c183806d0c1221dc1a684f309d6295c4fc89cf0d4228ac52582b70c9e09fc4d38a5a860f296417a8a1b139e5e7c15e8a0a85eb0bd418f89e71416216c6118a550caa27e441d89ce85eb0c7c35b830705ea549452c885b184629542e989e714161afc32390b3104a295c4e78fd525d21a3a17ac31f0d6e296442d8c2314aa174c32393bd05e90c7e4488a590c8e0fcc1fd8a2b25ba20743a9881f0e820c7a218c2ad163d0c7ea38831e87f7296c448830714b2216c4f385f51eea606452543f394b605fc2438a4a863f273c4fc831f008a2954b4c89e6863f27e411194c714150c1e4e7834713f2296432387f1103a1d4c50582b50622531c6c98223008a295217ac16302fe51d45254105820a510209fc3cb0a4a53ea094c0fd091204ca093cee7024e06bc78341279dce049c76f8ec9027e04a48f98ea68253) (q (ReplayFast.packedGroup 6 0x1954342805500af4be432d867080ab001cb0e8351008e445448b8eef0a1a445201cc4ab03f61472014c5fb0b9d008e09e814b1f99001e02c80230072001c0148055040a215a02ac05500ae473a014c02300b2001c03789790052215c27d86a312d9001e03780230052001c27f84f710b221549678866800f0154003802300e6049c02c85170072016c02b849f0a8a14dc81190771d623f4a037c023000e01c403780738a8614c42f240718046016401c800700de015402b85490a62473a037c5e11822008a02cc00700460164011800700de61d4038406f805201bc01180570072015403981ef274620a436a80070d9210f443392dd10a501ce01180070a8a1524038c05b00ae48347eb91f080df008c01c806f0e0a015402b81ef10a901be011800700b314c429585270129010e8e581ba804b498c3544023804a008a013d35b0c110096003806f00ea30d422240238c56009c0148913004623b44d892df10564d34012985e804f18ac01180730052009c02188e70f72242c47040438052010c003862b007210b403780750c92016448685ed0cba111447f92cf285624142cf84e92efe55144804059805201646a692e30bd617ccb87895e80b3353496f40438052016c46588490047010c00380230c0600a4353800700b6016402a85f90bfe0d548d190eb23761b0c2be88c08047008c021802900f224d447c88a925ca20a4038887480f301e433082bd299e18b446440799226229403d8767120a17644c888fc8047010c0118027051501c636a87f0808700e49fa85cd0086516403785c300521a9c003805b00b2008c03a844509e213a4a9681192e72163cb168573033e20a436a93a10097280c34b4043805200e41a386a700b63b542b988292596528426d844706064d644c6403980f20b4c01c84fb02ed00e603c82d302c600a401c885902e613fc4ac892712da4904021403985a6058c014807100de01cc03a804b031e2154b6e87cb290e00e443342d385a6012e0b9817502c600a419189750096249a191c609034601b2169c07900521a9c288817782c600a4267817f109a48d4304886680f301e401486a702ee21640bf82d3060b0d648d842d3800e01bc03a84e509d211120bbc16312ea00a203cc02900b6015c0ba817300f21de4493849f1246197c226976b123d01e60ba816302ee068c0368079005105de014860900f325d4025d2351319010e3ff8884805300a43658079113e01bc0038075005201e40bb86c5137a11144b5899b085a176c25a84a3008613a4484804a82ef016c76a89b480f31afc014c02900f22c2c8ec97d7000e10f417f85fd10ce21544318859108a210c42988570cf617bc2aa827d0bba1d2a03cc02905fe001c01481770a56149c03c809512f905de4de8177005201c4037805500ae01cc03a88690e5e07bc4c781632546254c277921082ef00a4038806f00e601d4102886880f301c4037807300ea13fc434404b9336016c4be892f073212948f04029800e10b40378075009605dc22284e909e6103c9d08079100621649d085fb0d6a10b403c88030052160c3e5882128f6219a03cc5fb0d6a58742fe892f0a1a340c03c82d3060a25fc6cf8992860b0c146cf956b094a25c2182c05b130e25b44ac84a513510b4e2fe89b100b6016440189790732009487a41778bfa05dc169805b00b2188c4b942d38bfa200c02d80590c46218a0bbc475125e025602d80571575012e025805b00b2163431189b4809702540bb804b000e13d4207848882ef012c4c78095137a26ac458881725e2160c4b54095800e01bc03a809509e6111204ac02700e61964a01889f046623d44d582292179012e003807100de01cc03a844510d213a44cd981112fa24bc98d4025804a2322021c9bd12d6222c4c740298a122152012c9b1048e244a003c0072c3a05dc4b58177000e010c02d802900aa01d409391a923460ed40128f67060a0fbc169838b2339009601282d1000e010c8d4805b2346015409380cf00b243ac02b8fb7007a04ec49b8707212a46ea012c007008646a402d91a300aa049c067805921d6015c7db802502ee012c0138073012a59fcbd88f67007a04ec191908504b608cc855432380b6468c1da8055024e033c8dc83230df252dc8078bfb236a133c4c3933511ad0c8e02b8fb7027600f402c90eb041e46ea182c0cf086a1e843d186f5268252dc910900f03323a1a04ac02900ea3a948558095071e467204ac05921d6096c01f805b2346015409380571f6e012c1b480952f623d9a169c3f9236a06cc7434095876a033c09d806b210a191c3c892db073900960bb8007008601c402d805900960094014805500ae01d409389650bc25e3cb0e84c7023e3a941c794b31f6e46a487591a31ece42ac8ce80cf076a03d409d820b04b60da403586df210a1b3c3c883f107060fdc04a839d245e26aa0bbc00700860154093805b017346a421391a2816709f4821400782ee02e418280b3000e2592059c04302ee02e418285fb00de01cc05985e30562184a059c04302ee02e418285fb20e602cc4a6894910f61784bc788910ca22344472891c816701c4037807500e63c64014838d004e08d402185a302ee02e418285fd00b600949b580b323be42dc8e683831c6226944cf85e12f1e13ac2bf811f11c2260c7b982d3152102ce02a812700b6) (ReplayFast.packedGroup 6 0x11d43b08dec803f378465f85570aaa054c13c8069003e36746f983cf1bbe08b46a980651a72217479681cd19dd08b613c801f076215642ab85550aa610dc68391bd08ea4a741cf82d105de1e246b8872d04ce08b221bcde51bc2146406c85570aaa146c66b857519de109c21b457585be535228dc1111bca378428c81f90152146c6778e6f03f2159e0a992ff0371146e21390be80d3378402f80eb01c2039c6a98cef19ae146c6f283c100d20eaa28dc5570aaa37b4b02848d1a723cb4247d4151bbd01a603480e719ae0384677808f01d6354c06381531bc214642478d071bda4fcc65f82d10caa228c0ee959b1a71123e65f85570aaa46f423a929d0caa0b9424a8ddf073e1bfcb0644358b2a37ca201c5590aa60b54116432b8aaa154c13683c50b290b7e0f38dec84e30f44a7941c584e201e209cc48f1bbe014c02f8105077259ca094c0d901ae37846d282710b4504162ab855508ea123c6ef83b9073d019e1308df280bf017c6a9813d1a46050c68381491b82052c6f28139197e04a202fc05f00ca348c09d81911a0d01960e2810480bf34e41958d070276348c0a38de501ee017c02e85590aae100c66b80e500ca1fac366809319de073416f40659be6019c03284338aaa154c2ca44039a720cac6838df301ee017c02e806700ca15642ab85550aa6024436787ed0b290f660488381834a335a1bec1911a710cae0d48de885bf02fc0159294857360848b4429b8aea4dda14bc0250c32504a113c44f2aca127428288a2841b0c5c0fd8362830b06240c7418184fe511208ac1810309044e0898c35022a08345bf8c7f24862afa106c11511620f7422585530cfe4d643e48ae50bae515c5a54115822a2afc40b92f10b05045640b92f10b06207c3a08b7f2d322ca2089c113041a193414b822712a2253c5598bff0bae08a415b827f06560ae49be982b04d60a6c08a883705bd0ae615b82290c9a1cfc3a08753103e0b64187924318ba1b149b3429b84fe08a42eb86e30dde0ae414d97770e750ae615c80ac8657112c1e283bf0ec50ae604883e10655089e1068f83070617541ec8113041a193444c889d0572089c57242b9841a0bfc7c18ad90d8e2afa14bc2970572224462e42b9956608342b19243103e1d045de42978226083414b8899113a0ae44488ae485730e0c2ea83d90c9a089e34792a3103e20749b487950f0a51cc201927b0ef2089c04883c301aa4d7214bcf830419044e08988c5041a130414b82fb18b90a5e2f086c908660ae2089c8c5041a044c14b84630ace317444882b99566629c5ff4297841a16cc4488ab30fbe2ffa089c8c518a608344a789510896193455985d70452520c3b187db0fc21f8c1c0837d25e21b643d787430b06130c23685af07c20454089851d0a36036421a93330f4a1e8c368934105721b9cb15825d052d16ce62e97ff04522aca013c6c50c1201b401381b520c508365ba820d0b651de622583831b1e051c234420d8baa0e0c1ec88ef11e6154c90f88c527fa287c3e487c70f96099c1e287950f0a20841fe948d1b1e10b406a81470dbe1cb410688270bd61de44588ba08ef31b242f0860c841b0834614822a8b672dd45cb86c716fd1326bc885b28657112c13f82b706561dbc3e584c88bdb198476145298a5214942e242bb8bda2c3436282ba8bdb1de458789dd0bda2c0c58087a115fe60449678b048f431ef458384b306f20e0c9d08b088bdb17b43628b0d0f7a2c1c3bc8b0f0f42197c40e88170f6e489493492df072a38422f6ca6b05762c343de8b070ef22c3c32f92170fe217b440e84290f6e3b541ca926885771de458793f70c1221dcc2784eb08522c142f682ba8f7b1ef417f8b0c8f7b27743bc81ab16062c0458793a310521b54b7f92dd160a5b9c57f47a18c8e4f94535477996021de45838b0b13b91de63bc8b050b061f2c410852716121b1c57f86bf28f64fdc5864779a78a27723b1c64b2e0211a23afc09718a51d66914859a8577112c2aa865d25be4b0c41588291232246c5ad8dab25960ae415d947516c6130a3a8c42f0be60092397c1512a711ca60ba83768e0b0d1c29846fd8caa0b1404a95348d873b5432a86710ce6122ca88926b063a496a35bc27f144d1a8e30f86192a8d1a861e083c523b902f62e185bb01c602f2345c2b70a7111c634c973a800f001c2384659800e2a9a1bbc00706ed195e0038cc68b8b001c2e2435d800e0d722e3c0070b8d061600381848163001c058462b800e3d1a311c00723f5184e0038f708c07001c7bb44af800e12ba2fec00712a917be00397ae8bcb001c44a400b800e002a2e9c00710e1172600393ea832b001c0ca45a3800e36c203bc00700ed167e00388188b1f001c933458d800e5aea2bfc007248915ce00392308a63001c90e4527800e308a288c0072f6d13de00391f489b7001c8e444c7800e471a255c00722ad127e00391548913001c88943fb800e43c21fbc00721110b2600382c887e3001c836438f800e41121b4c00720650d660038fa28607001c7ca42d3800e3d220bcc00702f10a2e0038f52833f001c6d1418f800e3ce20bbc0071ddd049e0038ec0812b001c730408b800e38aa03cc0071c4901d6003880080e7001c70b4071800e205201bc007006d01be003808a80ab1afc02a405b9f9244c202cd1ad0a32469a02ac347058a)))) (q (q (ReplayFast.packedGroup 6 0x1bac09c8cef01be01bc12c86df076a58a4b128dde8273000469180fb025104de0d68de8810b007c6ed80651bca0f3c0428475256a14bc6f640858002348c0c88d0701ea00f402785590aae202438786cf0326335c04781c719dd01960328d53010a341c0008d23026e03ec1be413780ca354c0428d07013204dc0c883d91a7104de0008d23009e15642ab84730e1e1b3c01d83808253033c00f8ddb0002348c027805f0ab2155c36781350e1e109c09286b11bbd021600f8ddb0002348c0428128826b15642ab93d8825337b40008d2301ea00f402785590aae202438786cf1bd206b466b808f012233bc7448d3880cb378406c851900ca341c0008d2300be07fc390870d01322022072c05f0f81026600f8ddb0002348c042c47508f6123a032cde10a3203641e0801f1bb60004691805f03fe1c843c3803f1bbe58cc1f7941508ea4d14a4780991a7100fe2ab855508f60e7a00fc5570aa6007c01f8de5077a118c1c28d0700ca00fc6f28de908c6341c0008d230aaa067469c80fb035202dc6ef85c5010902deafc951701c9021600f803f1bca118c68385570aa60ef41c283ef1bd206a46a980011a46067469c80fb0082013c02f8559116a0f248af8cef088a335c728809301de1b3c3668da50dee1b7c3758d370556355a01fc01f0aae154c05b8de1007e354c0768085070a0fbc56e8de8807f00fc6e0866f1bed00fe05b8de106be00fc6d240b78aae154c00f83bb070a0fe466b8de9016e06b46a940b79be603642a9804106f20004691804f00be1554296826104d6099c6c48da502ae35c2035c19d1a7101966f083f900c3335c0d98de8803f021400f8d530efa1c340008d2300ca37940308d0702b601ac06b80d9025202dc6d28de11b1234e405882491b8104ce0828da480d70004691804f00be1dcc020806b0efe37cc66182671b124e946b8406180821dcc00f8d5300ca37943bf87230efa1c343c380011a46013c02f85590aae155407a86cd00c201ac099810519de36940478cd701ce04d46e080b1060637841e58ddf084e0e7209ac26504be35c49ca8d8880c3007c6a987730e161e0c39880011a46018406b80d101b2369466b8de1016224dc6e082d11bd2100c2098c691ae104ce0008d23101211d4aeb870b009e017c03581051b4a37543d58d390ad25a2416883130a2e0c046e0410584d637ca032c06508c6341a072c47b1f2102de06880998332335a032c0410efa019469c8067833a37a2032c0011a46013c2ac855701f61b340468093012233bc66b80dd0181007e3be8041003e379423180651a0d007e04287730efa01040008d23009e017c2ac8557003e031c07580df01ca01ac6d28cef19ae019c1348263011e36246e08d710d9a0a0c07a8d06803f1df40208ded003e05c2042c3bf1be501a66c48dc128da35c2032c0011a46013c2ac8557034a064466b8d39012203ec366401f8002348c02785590aae072c0ea8d3919de03ec0994001810a517c68380011bb601a42318de4800300046f0808500ca007c6a985191bca01a64568dec803f37cc042949d08ea054400f8da5000237842ab85550aa609ac1e185930fd61e1c6f6839f1afa377a032c0011bc2007c6d285550aa601943dd8df304d60f0c2c940659be61efc0428065293a11d4a2f8d07007a007c6d280011bc2036c02f826b078604e42588de480cb021400f8da5197e354c1af8dc11bee22ac9fc4001800237940348d53045a01941e6929528be00ccb37838b081e0702034c0011bca055465f8069016e007c6d280d7000237942aa8df71bd2103c33797450cd237cc6b192d90eae04e2000c3cd003e36940828d530002021409a8153013104d6a2f806f25fe03a40dc40b786d6539c6f640859bda07a46ea4001803e36940828d53010a37cc12c83c500023624139809986be3702000c0d700be000416f8cee800301442ac8555053e092c39987350da61be400080b6810b09640428081020a354c1e6801f1b4a15642ab92ff025e04d4a2f8d39005603cc0838d07013200f46e08e0d1be636241e28051017e24ec677813381261b32082c3cd003e369402f85590aae05447e3806501da096469c822d293a5104a2f802b01e6041c683803d013237047068df31b120f1402880bf19de03340499222813309646f98d07005611d41e68cbf0aae15541e2832b0fd61fb43c3872d073e100c6ef8de91ae22664207856e80d304cc3798df6803f007c01fc60b1bed007e034803f003e11d46a98de11bca14641e080d91bca00846a9401f813233bc02691bd1a0e00f40348d531bc200fc6f2851901b2007c6e0805f2a4258ec6f94099820a335c04c8d771ba904168de80691bc200fc054810519de0f1c09b81b8878f46f473741059aa646f46838de50a3242fc213848e807f01a46a9801f1b8237841e78df302aa036402f85590aae09b41e1803f1ae209d40378f3301ce33bc66b804d0076547404781390d9a03cc099403f84da00fc09c8f2f237a34e46838709080501a600f8dc100d237941e78079038a37cc7aa82751ae20414a26822d839e3752082c03f0aaa154c08281391b021e3a034c0eb02a2007c6e08de100be0f04034900500de362412c827500a237cc6b8832b007e1fcc3e7806b112e033c66b86f119dd01a61e081510aae15541e38df31bbe0cac3f58787073e) (ReplayFast.packedGroup 6 0x355c05582ad2fde03bc88e4085a32602140769160810b0f44035c4bf283646548a89057019601947b0805f1f66013c136811b010a45ec1dc806a823745440328f6100be3ecc02783bf04da0212032c0652326046c294918e8237415c0a681452006463c0d98e7f029e46249c7805f1f6637f408d847508f645f41e483a700660dcc17986788237024402f8fb3027a5224a6e870f09824d0443983ef0235053e04880d10076017c7d980fb231204f402786ed2d0a1c04afa81ff08ee129c0a787212c9645ec38b83f506f6059c0b286cd098609fc15e823f044a084a0a7d18900be3ecc23a847b00d505368c9814d0a4a463a0a6c15b00be3ecc82b813d029a463c0ce81b3200639fc068870103fe11d4391892504e24d048bd892d230505368c790570196056c8c9805f1f6604f46fe819d027e400c8be814f097e249413883b122f6460c8ca8245214a05348a8826d06be599488e84ed1cfd053e82b805f1f66067480180fb2326056c09f917d094604f423a94890e1e1c4c0d993410e321e3473f809110e65774a6e816507de1774260827f09ea49c4ba2917b19a63e44496901b0fa90536359951a828b06748c741398196415a099c537231d032e06880cb1cfe5734773402181b20f040104129839a526a082d767079a53e2072c53b231d01f60d68e7e80bf464c02f81d1025245440729003020a14bc24689211ec205149cf917d00a6583c8c18079026601f473f413384a24ee48bd410580be074409981051cfe03548c185330e5d04ce0998e7f020b041402f413380be04cc8be8497121e04dea0a9766826703948018091007604a48a89189029a017c0e88053076e04cc68086e50dc21bbc38387cf015a0fbca2f8f612ece0a74b8290a505a22efcaca91950ac6438c2be8594826701e4094c05f03a237f4451863522ee07440b7956703b6627427e83f2824739fc082c1ad231d0396030805f824604e4082814f20ae017c09b938f2312463c072814b024604a409881b92cfa104c46f8132829f017c8c785170246077484c4137a2ee07a4456405f824604e40a7917d0246054402f81e7282a04c4bb3405f829e45f40a8918900be415c091812911be04dc8d7917682a3053c7b6917c829f053cb02900302a23d8482b8143007a0554091812903fe1c8439386f52c1e460c8ca9679126642541358ee704b2438c88e96491e65054609191bc829f048c8de9189076e415c0298123025204dc09cd20122ed04de03c91891ec200f482b81358296592a099d1511ec200f48ca826d0dc21f3cbb3974d0ac61662091c123091a19e2097c1a1231d048e09a8dfd0266228c0978123091a462424b917d076e014c82b814b08ea04a48c79767082e195425887bf0ca646545df8781214904d6099812f024612349c793f92ce25d9a099c12f091a462424b917d076e415c23a812909fe00848c7938f280a44fa097c1050246159a094c0d1019639fcb3e8ee68247053c07e812f020b07a48bb405f8782017ca73918281cb0f148ca409981f6013c06c8424810b415c8a88149007a1b7c38186d30e1a05547d980f5126e3ecc82b915102920c440914079a2a209b48ca406ba82a45f2033c0670a56460c034c3c32329019e0b084bf091645f41dc919480cb06a48c7406385de0842030c197231d017e1db83bd22fa0dac8bd403f84ea01e200fc3d10a8a4ad2000c06900ce379404c80011a4600fc68380f500ca007c6ed851708e61c3c38a805f19ae584c07283b71bbd017e02f80011a4600fc68380f500c2019402785590aae1b3c048808f1a724f34677405f80d2145c0338de50002348c04c803f1a0e03d4239870d0e421c5402f82051aa607fc03180e480d30004691803f1a0e03d40338de5013211cc38785570ab20004691803f1a0e03d4030804f0d9e007c6ed8065079a4b0466b808f1bd233bc207943280cf019c032852b1bd9019e01f806500d601a46778067003e376c71680f080d7007c6ed80652b3a103c6f440698aae15640008d23007e341c07a8061009e019c66b808f0d9e1c3c37b86cd00d2377c032805f00d62024aeb8d57072e22041208d89274a35c408282651b4a02c46e0406b8002348c01f8d0701ea0184027806700d6335a034c01f1bb601a4032406b8192023c09a4067803e376c032966f005e019400f962d1bb500fe00f8ddb00ca0f3401f815b00ce335c20880e92c1601ba033c067003e376c0328df30772377c034d43f1bd1019e03380610002348c027805f00d61ccc0348da501a61b843e78df300ce10ca034c03f02b6007c6ed8065079a00046918555016203bc2d1900504ea01a2035c0670aaa154c3f5843480cf00fc0ad806504b2168c099403f80ca007c6ed80011a46379404c8de9287e377c1db803f03521e446a98715291201aa032c06500c300f401d80611a0d01966f680651bca019c2928de880cf019c04281e11bd237dc2678cc11ba9019e0428de10002348c67780671a0e03d4094808f19ae06846f440859a72021438c801f00ca16ac30d862708d21eb49789265098618a40b44085810a354c0008d2301f6378406c80651bca007c6ed804f00be1c3cae087a708ea50546fb8ddf0cde0ed46e083150dbd021600f8ddb00ca37941e78de10002348c027805f0ab2155c0af80851a7203ec09b8cd70076035404886cf0d9a)) (q (ReplayFast.packedGroup 6 0x58cc9a2847b23d5047e1e2811f1f42449440d963308f644aa08fc26b01ae03348eb40bf804617140af811f017d057e023803d00820b74b2e8f68823f1b2c0a784430882171432c80230356145cafd8153240238344378f631dd2416480491ab028e0e6a05fc5c50d96484c2e280bf04d6099c130908f274a432a05fc5c519d21b2c0238517017e3b64066811e825f013c75a411f8b8a5dc2066d633027e3efc2b18b79226d02fe674906f1d5240ec76283c5019a59d447d963319b5008e365862f008e06ac28b815902be053c221844106d217942f78e0d10fa096413b85c50cb246f4a698825008a1824b2682dd025e047cb71813f0056059405f851524261a9c2fd824f1a2e008c17d8cd514bd05960ac86cb02be053c22184410bca047c08080f3005617bc1b48277008a011c09f96e30b8a383441282dd03565934a6991bd04b2145c58580c103da0d541a181b11a2e484c0118f8d11f6384a0afc047034a1b2c0d591bd0c5e06a410281a710fa4dfc179888d006600ac1c880bf1f5e013c84f918d230a39ec8bc8ee3028204d606481de817f1b2c2c280be80473b2c011815f078a04d20afce8d1f7a42c489493d72029008e1dc80232c9505462a9864d056a594204dc4bb0d9618bc02386150886054404d412f82b217bcb71812e817302e477641518bca19b44c2412faf82137a042c2ff0a760d7429291150a6e128c3658047035613940428cab18ba325c22593ad27fa1f1c65d87b72cfe31fc4a38cbc810b06ac02386cb094612f425d85250a6e14ec1ae84e502be02140b7812f0c29021630a812f02a2315c6248ab11632154c2eb85f504fa021461b412fa22a41cc02285c304ea04bc799953506aa07d20a8c65f09465d140a888250bf21ed411e89d10dae2d0a0a8c3ad02a205949fe8383213631b20b2c165194505be64286a527fa323a0b2c63b18ed057e29d835d0a6e128c36580470356291c5188a510cbe487c9fe87c714be1edcb3f93572551055e70c84e082a3329c65b93fd18b5053e2a885290a9d053615b8460826304c4a4581b8828b0d3c0004071899601c209fd74d0c2904e67e791d10766479a09bce2f13ad04ce50194290d2d04be11993a7006a0e2c9d041258d0e089a091c6811cd5046e330977a820b1a242b040f18cc23a7a077c5ff05cd0396039880e81bf0edc35040bd8b9602f206ed0e721fd03663118678819719f47e040858cfe1d2a03ecc07047501e62e0833080d71a244d6406983724e340e140679976044c65540658bc6106a02fd1ab1ec6118c8cc402183760bb40df4001800204e48c9805f1dce0754a7e802080bf000406481228043000473f80d52776460a000c0012312017c7d980651ec203d401080671dce01a48c1938f231e12940cb81ad200639fc239870f0e264d0437d8e01085e5882034c0210a2e464c2168001231201947b0976708c60f34960918f081e111495280ed24e24e340dc4067a32600840009189095a00840008067271e075406f80012312017c7d980651ec25e24a6a802f011a39fcbb3806900d6096403c815d00dd01ae01e96452cd501a606f80210a2e6072033c0e30a2e00040328105231d00860009189004245f41db80651ec2019c02f8fb301ea206a010c001231201947b08067231e5d9c02f8fb32c660fbc2078417230639fc1e0802100d2400c03586ef2442071c773406b8002462402f8fb300ca3d8409d8f2680d303d4b14933908e5008603280012ece46248c79633081e460c010905680cf00048c4805f1f6611ec8be847500ca04da000c05f1f6601947b0813b1bf60004030851700ce415c065806903fe1c84391870d0e062024aeb89370892193c15a83132ad21d3c16c8267232901a6030806720ae032c28b805f1f6601947b0813b007a013cb2580690266460a033c0e500c301848c1805f1f6601947b0806701120ec41e783cb22f645f422f8467231e01f440495d708fa01ac8ca917d22f6017c7d980651ec204ec6fd8001010a438ca9e82452149021609d803d19861c0c122944b126d01f68ca918300be3ecc0328f61027600f438787130e0601ac84a889b0872438c8529151042a24dc1688d5880d7036406a807d20ad019e030918300be3ecc0328f6101ea04ec03392b508ea0494389808500d6525a042c05f1f6601947b0813b007a013c03a8019232a036c1e1869480d7017c7d980651ec204ec01e804f22a21d7401f801901b609a403486e480cf463c035900300c2460c82b80d92326133c033909722ee1eac0f18ee70a1a017c7d980651ec203d409d8475091604948be871300230ed4008406780c2460c02f8fb300ca3d8407a813b007a013c0b0941b00ce04fc23a919522fa049438986e5002209641358ee71e664472035c06502c606e482b80651ec201848c1805f1f6603d409d803d00d611d409287130df6464c245917d2cf224cc773825901ba188a030c06507a201848c7808503f244fc0dc4085a31e017c7d980651ec203d409d9057035a39fc00f8475024a1c3c9a0808522ee074c77382a324410216203905680c30184042847520ae03bc078812f1cfd03c61f7805f1f6601947b080f502760494387934101a248840568ee7011a53d2077c08508ea017c7d980651ec203d409d81250e261bec387934120ae04bc73f80d101de03c477340ef811e) (q (ReplayFast.packedGroup 6 0x2dda129c27905064f0432888771122094c5fa8aa911ca311a129c449094a19441298681056e0a5c4728212852f112425293c113a22b3c331872a84f30a0c9e0984f17224f0462593c115a6329444884c9183d025e697822d04f202bc32f84750d5a20a49658097089a4eb414b40978cbe1ab441587850ca211d49e085e10d8a4ec4bc7809727b62e2a13cc0af08ea09e414bcc35012d09e61268449094a197c9f3825391224f0454d8c95183102be23a93c105fe1944697825305060a5c3628891276209e43af80af05322b2c64c84c9182d0a6623a82ff1a5e094c1418297112209e432886c527621d7c05788770cfa487c0f487c71842053465640afa7820bfc46d8a8117122e4c0578b60852f4f0417f8c9f022632ba141cd2f045909e617f888684a70bfc12942698cce1934ab94265a09a452c1af910c84bf1a2c5384259957e2b243cc8ae284a30b842ae424f89a2167a125c1551759048e224864b0245092621785f3052d091691f86d52faa187c34841fb8bb60a043f88693103e205c41181fb0e82499436d8299052a0ca4bea934306c20244161826502ce0c643b2871e842708fc0ed82130a4e182443b8bf90852177415d84eb0aaa17c413e8c19104e5af2109c6bb042508fe35d82d1064208fc8a9921a847f09fc304852710ee2b14275876f0f9604c4188823f2eba315490f8ca0847f2c5c90f8b3483cf079c10c42358d8a01b432884e6845b1824279822785fe01b436293a126fe0024a8883cf22010896a4a82ba84270d2c00041f58b5a1dac56241e98ca2250a0f3d57f1c31078e36e8b38827f0e4ca51813e83c354d41ad419f8cf60f5c96a92dc83330244260857f1b6e081a0c6c65505c2190202dc05b2079057e4e8811315a503fe07f82f2821f1124087415984d600ec06985b51aad04c60938be702622f2c0ac8be90bf61af47b78a0c82b328340938be702622f2cbe98bd50d8a21dc9fb8be51dba2ed2093c15917d204c45e581ab024d05665068131301e2f2a093c12717b904c60ac8be70262057c0938be882bf05645f38647026212945068bc128262ed4ba88bd51406185a0acc87717ca198c2aa86090d8a1784bc784eb09e622445a98bd5176a2e9c32782b727fd04c65ee8a0d026214045f48bc109f630bc5ea413197ba04c45ea8a0d02b22c2c5f44159adfe0bfc5f3413197ba2834272974f2df22f045da86330d3a47645f38be90c8e5e92093cbc1024e2f5450192d0824f2f040988ba70a2e1a9c0bf8647080a2ed409384f0826305645da864702610566506812700f62f52098c4051781049e0ba83e509d26044a1a8bc11796111c32385f30cbe12940b88469004a178cb74409b8276078202bc06f0c2a0b1403780570c620d0a02bc05702e601bc318809a80af05cc0af811d0332015c098817f033a03fc16281e700de195402a85fb0d6a5874293924b2c6e0cdc7268459281a00d412a967b02b6145c093917f21be3ebc8c6917904c21dea093c8f720d641d48138cd50f51015e16286550d12015c0cf8655058a0564093417b858a063432a8689068654942e680710c81057e0bd85fb058a057c35a805524fa13b4a2381c30a524e320afc2c524fa01bc0af834282f70b1493e817b09da06e20bdc2c524fa01bc0ac92910b86057e8398cf682b305cc1ad40e989ea14a4c1f409b86b64a42037c06f012b0c7408e8d3c80df01bc18d809b0caa19da037c09b058a1954344806f012a049c4d9864108a2174c344817b03d219c2037d55503c644541b485d300da026c162806f2a720564b5b406f83c644541b485d300da026c162860300de011427a800b2a6a268c2dd85c321422744bc290b880df078c0af85d305de03a403783cd274207d4a69953481d303b407481730371057e0f1911506d2174c036809b1a7a057c076800b0426180c27a4213833a51c20afc2c505f234f40f1911506d2174c04d806f079a19e49d081f52a72057cb5b41f58d12180c11a8035005a085c0f4c3ed05b5078e1b482c50caa1a240ad81770c8106461e2913682b7142c681961c81370b1432a868903c6026c942927d02c202c413b83690cde1904a6992910686380c1ad86b52f56196c681409b8caa026c30580768137078c34482c50caa1a6432081e902b607d49fa8191033a05fc04d88cf042344541ad409b87a20dd425f82db013619ca0fac2c502b60f4432a8289067202540fa801f04e210f48e581be83d3056c1e886552522564c1448657097e110c2a1941f29a5078e0f483d1058a05cc0fa81e301d2080c0dc41f582b612ac25f41e98d12151429b843d2a6a05cc0df85bb0b86183a0f3c27911d1078e2f2928483c3013c01e8cfe83bb128c0b741db8d764fda0e3c449101a0e64252879a83272074415942082e31eb43c292252f3105be36580230cf105967a58f45053e3a8a0afc19d00150566005817f09e9053e0ac96e2823f178c20f40298d0a00a207cc42d019b016482d40238d964af401140bf875e0f4a011c6cb017e0574011804727e61d5430a80450a7e14ccba691d31ef2118c90240bf8d96053c22184410bca33cc365814f0cb2171401181ab017e590406681e72acd0336365815f008e33a47be811f20de40ec83a826b08c6418406695cd01f1047e36592090d96053c21680470a2e0d2407b8463023e3f448a091d501ae) (ReplayFast.packedGroup 6 0x3eb409d8f5880e3050478a4059a2da39e47fd8ee1181a3ea2008c47b002101361c98d3e800701c4365866b0cde000c679809d02fe4a3c30883210b22434c34384c101ca13dca9283410bce01640268e030bf2618c97381eb075a06cc6f88ecb064233a405b810101f6037c6e791f68203432408081690e321c8c083903f2d0244ca083c25d21c104067fa825d1fdd03ee07d90010dc6066a07dc03d1ebd02de6748df11d9618441a195250642041c08580fb0212057c89b85631ba602dc080416d9fb63c7a0afc03d1e51042613582611fd103ee07d81690e361c443c58109046e158c2cc826b04c24324afc90c682170f0c1e28a5c82131c7438d87811e7e083c371826b20f5041e6f88ecb2a4a356402281091f5602de20b9656809b18442608991106602d40d994c32cae35640468df11e6a02dc0838fab02120134673410999d2077c7c984631e21041e67480db0203013c7fe81df1fca118c79040db809e52cc07d816d0e361c74371878104d63cf48458463211902dea598f351be233a405b8101020e013c06d41079e564044231901c81b703ec0b6871b0e321b8c391905503fe428c13184a5227502de67480b701b6040678d8fbb08c63f2a06dc0db1df23aec8f28f0081b75f6c800404d809e013474d84631d5d02de7638fdf2fb63e3a04fc26b18350276001817f00e2184400190d30d9613dc1a0805909ee05dc343810680b3075c93b400380e21b2c35f86870cd619bc04e809f0d3220e4084802b0b22434c34380030c02181c03a85cf06aa06f406084cd03da0bd402c904c8007115c0188591251e000c26f835522da45d48b78fa91eae0f0406d826b1992013c01e91370ac6374c9bd84e90725027e04e859100e21afc343866b0cde0d548b6917522de0f04679910d01b609ac04f82cf18e226cc22a801b1f52013c0a080b7132220cc1c68d590af245a205bc5f930c64c9486e916b0afa1d5c60d409fa2ea45b42c890d3006a00b404f85f9018251241d48ee121ba414c8b584271c8d027e4c88833016a0e34abf8d3e813b01c4679861080e304040ba80710bfe18142c8815f0cd61a1c04f801b0b9e182c35f866f0216115c22a809d042e086ca7183a706aa45a48ba916f1f5243747fd916b0afa03ec05b409d806e356404e804529c60d5469f410b8d961644869810b020101c636585ff0c0a16440af90d302021a1c2e781890bfa0a2414380710217605c2224107989e06e2080c6cb0cde027c35f8cdd00161a1c30285ff02be173c2c8810106ae041c63884cb22e5041e10f913f03b5040601386bf0d0e18142ff815f0b9e182c1878289050e4eec6ac835b13a601140c59053006e115463882b313b227a44df8d9313d9027e30286870bfe057c2e785910d961afc260866b0cde11d44d9821f03ce078c04f966902020ceca96863882030b3c1ab8ee122de0404085810719923fecbed8fa883cf4aec9738acd09b5078e66e90d3088a087c227943903b70b3c080810b0371057e2c886cb07ca434c22240cf9dda033c8d4410da53e08f493640ff837e070c08680fe802b009cb644011802200548c3414d87ba490c40f881730aa2a72093ca89004e29a40938a95152617d40a68a8f1386057c54681ab15164e8cb7388290b2e2a1a0afc027024e2a54c0c8a92829b0534093c127301e270a0a6c9c3004e2a540af8a8b03b62a345448a930c8e05320edc027152a2a4c9678a8882bf009c54a8a930cbe076c0af8a9483b750745464127824e2a220e3c52713a1049e0138a8b1526149c50181270c8a185c54693c51385057e544802715264e8c41786d910521b5441587850c8e604c34b92572fd22a1c2e8842d06f20f949ef414d804e2a4c2029811150d05160138144827f4274886828f1cf102be0138a64812f1a945528a6d155e2a1c7048ab280db009c5a58bef052232f2013cc3500da025c35d80270a4e200c4e889c700da009c9e08ce31399025e013809727822b0403686bd0a4e4fdc4e88ce30d4901b611a8027012e34bc53f80af00da0d2c12f8a9881670c5cb7040af804e4f0430484f31a5e089c0af4027986a02bc04b88910d8a4f042f0978f0c12089c09f806d036a0c8c43b80b316da2d7c4fb8b8d17022e2c2ee838304fe200c0048b91245e009c8098f6b07b63112059c6510166053426484e70d4905369e0823f194a161c65040b38ca24f043418bf518320e0c11481e7215d02be69780b312c202ba059c0af012e02cc0a686bb19c608b45c1880313f505361168252816702bc7c1864f089619fc109889110ee08b40988c2b19724d0ca48876a815f025c11a86a4812f02bc04b81c70cfe11340f1814d04f21af40ed865110ee22440f4826911ca2e8c9d780b30f9107a6057809703c609e44488877038e05340ed86bd089a07a45578a970cc60adc46c81f484f305341688113038d0536168814d04f230d41168c5884f30b441098278829b0b440a68279845a27420a6c213029902ce2ee842901660aea0a6c877038e19fc9d787c705a208b465c8891029a30aa134c55304d1078e6978c35015e025c0e38877045a078a129c1131735078e25281e316e2198c31d8b6883c712949fe8b9911722dea0e3d3c10506071c88881e303b62e420f1d3c10bd24fdc35d8ad3194a078c60f41c78d8a094c9e08877309e2e345b68663038e))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c35f800300b60234b4e86870ae600b4003858d063a0c6ca9383e50cd626cc33780930a92170407684452c860f24a9a830f03f20d8c3bb8775247e1b54912804b086a109416c810126860d12049d871251d0236001808d09aa167a046c00303aa07440eb85050396016c18d86870cde39c416d858f011a18fc04989a3274a20946e288791f6a46ac8cf886f1639024e1d8845508ae43fc05380370a2202fcafe857b104a08546ff8e811f6a46cc097911f23563afc0a0809e80b7000c18d86870cde093c049805b0996075c0e881d518e20634163929b00d706b4829809880b7000c127806b0006093c049805b2d2102667d48ee11cf245bc8ba81592219024e343808d8c02121a035c68705b5016e3358003035e1a1c0d4844f00360c6c168858f035a0ec401ecfb11cfa46447ae911923020354135809a8007000c035819b016e18fc169832f007a05740eb80df035e15ca01ec003033601ac05b82d30b22113c22b97a3065e19ac34381750c7e1154337803d0996134427481b713020b6c1c593a100b64c9476a405baafe1a1c2388e5d1e6a434c9978e5319d2164419084c1272e5124765816d0182023404c805b09421b4c049874d0e2e05a474b80d31cc902660ff81988127397479a8e53012606647c484a104b64332049ce5300b6356c250893b0dc61c5c37782ad02d202ac732403d8006066c03580b705a6434c0ba932f089e115cbd1866b0d0e11c43378ce90b220cbc22386b90642130418781bb264a024c05495cd09ba34c427d8ed505b651246f8803d132220cc1b7957f29663cd40b68099020e17d406d81371a39041e06d8b9715b2524c65740dba25e2a8c14f816521fa118c8774099813251ec40b8823244a1b6c517836114f62bc4b988ce1168900f635c85eb007a0264a3d881d102e48947108af116922bf433d946081330eec1a583b9062a193c15a8ab6807b1ae401e84350132032e09382d9043e07a4704821a81330ab4409912f069d00f66f8803d013244bc51c8aa3021609ac14f816501363e6204cc6472dd62a0201ec649007a5bac0938ac315aa032c56c409387d61354824403d8c9219ec67484c10b8217fc30084dd147244bc0f5810b04d62a8c14f869102ca40bc7f68d971f3243dc87e8817007a024c04c956930b502de335819b0d0e01ac0018c71065a131c00d8175020e06140d781ed016e18043038c50816f1a1c035819b000605d4638832d020e0ccc0c284cd05b619bcc0b866b0b220b2c6d7804507263cd40db81b51cb6131c00d81af03da33a486983210982394c060802f011a0e9c76a821d1d96036c0b680b703ff3e24250826704b6433a0b6cecb19d2409c369870d0e2e05a40b68f80816f394c79a8e5b19d202da06dcecb1ca63cd472d8ce901b602dc0cc40db99d240ac7c380db1fb106667c481ff09421c9483d820f2121009e013819881d3009c0744067804e019a034c02700d110d601385be8867009c2ad4429804e138a213c0270b11109601397c6883f009c26c441b804e509a20bc0272fe9104601397be880f009c9af4403804e4c0a1fcc02726e90fd6013935087e7009c4dd43ed804e230a1f4c02719750f6e01389b687b3009c46343d7804e2faa1e9c02717550f1e0138bd88783009c5e743bd804e2cda1ddc027168d0ee60138aee876f009c52343b5804e2cba1d9c02718110ea60138c62873f009c51f439d804e2df21ccc02713d90e5e0138a0e871b009c64e4385804e304a1c0c02716c90df60138a5086f7009c60e4375804e32121b9c027194d0dae0138be086b7009c5ca4359804e32c21a7c02719690d2e0138afa8693009c5e24345804e2fba19dc02718490ce60138c88866f009c5104331804e298a195c02718e50c8e0138b3e8633009c63d4317804e2c9a18ac02716950c4e0138c928603009c64b42ff804e30c2173c02719790b7e0138c7e85bb009c62e42d9804e2b92167c02718d90b0e0138caa8557009c1a742a3804e2d5a14ec02717410a6601389fe852f009c5c24291804e2e3a145c02715050a0e0138b9c84ff009c27a4279804e30da134c027163109860138a3084bf009c624425d804e2eda11fc02716e508de0138bfc846b009c62d422d804e2ac2113c02714f108860138ad0843f009c563421b804e2af2109c02713a907d60138ad683d3009c57041e7804e297a0f1c0271685076e0138c76837b009c62b41b3804e323a0cdc027069e000a0c5d0d30b221112080c429184e30540808c0a81a7034c135803b19d2171c19084c10216027c89b8f9b0ac655fc1b6822106b202340af80db1fcd057e069935c80d7009c001806b069d037e3aa9627044101ae33580df02a601aa06fc17f01bd04de06b8f7b04d63e2206fc02701be27b435f89ef28f6205c91287c513b5037e06f81098d960bd2083c073308e12bc1a283e907d60396166803681bf037c35f80030b220d6cc23857f051636bca1c80450725037e343866f061e041c6c3844f0ae2009ca9780e50bea037c68e8a03055a2752083c5170d7e144c1ad857e820312948f140fba862272a072c027140204dc53240df804e17d4a408d1d10520ab436a869713a902de05b90c9094214647c59132816f1b9436f871d268205a480385191cc63f8c7f9828f015502761ab8d3e802345bc7d4916b22da0044770407180e2) (ReplayFast.packedGroup 6 0xde49d08ed514761ee451e4159824a0bd41cf8a35026e51ec40e87850a4e587435f91151476000468193db065e117451241418c8e0e7a09bca15073e191c4f08479140d04bea6e830c824b06ac51a8047144a0e7c32392dd089220743c2816f094660c42348387147504260d58109024751ec40b92f1244a52044f2858313c10426084947b103e205c3ce922505ea54bc96f948113d627844ef85f32ac204661ca8ed4821335349778a15017a278204dd26b0135041e0138109008e041a085c2050d9618bc0d584fb02ea5be41f8854b0a9a18cc016824b08863e7a084c027040a04240d580470d960d740698a0313a21a5c40b922502162b0435284fb02ea0db49f0410b8cbe4e8ca4a8a6e82134b3c0858817244a04242fa92b903562ad2085c8b113a21b2c069410983565bfc5384107961606ac5598ac925ba20743c2816f094650dc1bc838320a1040632980a681ff05e4a1a40fb868e0002076c823106248f2035c7cd10461a32013c06b13ae009c2938a02804f272403589d71116009a059c17f28e101aea3d8817244a52044df402781da03fc083812701f6040441f8841138a0af4013844f2b02271c2ec92dd103e207440b88230f2a1d4c93286db064e4aac0b1828519da27044e486490622531c05984b306fe10040358360820f140c013c12701f6009c4e240fb820627040938311020605fc0808517139217ec07d80731322271c21786bf23fa062c8b140fb820213a4a3d89c710421b6499080fa820705fc382834702f504068ec82f481ff4f14076c0ed139a1afc8ed814481db049c0768a9b14e65a5c0e340edae86273201ecd3d063600f206fc02f20f9036e2a9812281ab4db4a0a9464810f191c0b8846c80ff021c03f84b90c5502f62fa80bd0ad6205c30c869081a7194c023862f274201149bf83cf0ce61084a1682f0817f245441494bd260e48f205ec2810bea4c2a02bc34700ad02de5d180b717fe2fc42f98661046e1aa441486d50c8e4f9454b40b7942602dc9e28bf4816f08dcc0786a5089a2fc49ac87cb1042149c4588bf8814f19dc001867080b3016460f8bdb057a0b0cbcf8ad280b3029c5c8834716720b1456982ad0586176c02c80ab84f624f2053cad30156207c3a080a715a502ae92182c2814f2ce416185db055a5a6413e8ca50b7a0a5204fc2b52e210276c238341067e170c14482cd0749026ea8882b080db0c0403682de811b1a240b9824b03dd01ae131815e80bf03dc4c5970480b30784a37403d8c7e1164ac2927c804f21944e5400b8a0e14140054003807a000c3438059004e133c265818d189e13a40dc86390d7e00f43438059004e132c627866f000613a4267818d0372530c638805f058e1a1c0c6891706363cc41aa929b22da41348b78ffb1dc2414c28c839a80bf18043038c8c804f000c02c824f007a0b44343866b0cde13a402f82c90b8e26cc00d8099011a026c17682eb036e33a472d806b0d7e01141ab8391019a3d9430585ff05b62b7c08b87070b8e0c3c05e89d31a2e162c7558433075e280c34b88230db60d842508f130dca009c81a8e8480d7000c01e866b0d0e017c16489b300360264035409b8006017c04c866b0d0e0b244d9801b007a01ac001805f007a19bc3438059049e13a43358099011a026c0dc82ef09c2411c3058ceb0aee1afc04e409b8c72411a04cc34709ed023601e866b00061a1c02f82c91366006c084806b8e7207c202fc05909d205d40d184d3034205fc35f866f0d0e000c17886cb007a0d5c02282f5019a182cba68d3e80b31b2c01e80030cd619bc35f805f00b21c140358175060901ae1fb802d09ba4b240dd84092daa4a3a02cc66f0cd6000c01e86cb0d7e017c382805880bf1a1c176869905e6113c00540598d7e0d543358003007a1a1c02c850502ea008400d8a9e80b319bc3358003007a1b2c35f831b063a1a1c02f818d089e016417a89890ba618e202fc31d0d0e0c7c00584d7024a0bc4b5a8cfd00bd00860ba802080b31a1cb9c80ff05da063426b81ba809b13ec2b9403d8d96000c026803d063a4c7466e928e809b1a1c001831d0cd600f4337804d006a00b4018800700b20234365830704123374041809b071601ac117857680d700d418e8209010600b4018830719ba026c1c5931d00d60bbc04c409b88320fec0814099abfa017a046c04d00b2000c01e870506a5016600180350d0e00b4003803d09a6132c0d7952506a645ca026c03d00060c740268541060e229c66e81af0352065c02d835300b1016e082817709ed01663438003063a19ac4d684c100b20bd2026c687000600f402d808d09be0634178831d0412020c66e931d060e072487f80450099023601e800300b60fdc337831d0412020c66e88a7263a0c1c18d845708aa135c01b80a71ada0f9c2dd838b06a64db4a33806b80be069c69f405b8a6a0fda01ec08d00b616ec001831b05a21a1c3358175035e163c0d481ad06ee0ec400d806b0592171c93e821728ce579cc38803c80d7023402d806b30e21842049cc01075218b45dd406b80061a1c2658c7103aa075c335817506ee006c18d858f035e016c2e1866f0c16590c10e806a811b016c2e6800306361a1c335866f074239c408c801b02ea163c26e81d530e2274c308843b19d618e404682ed00bd02360e082ef027e228202dc05b011a)) (q (ReplayFast.packedGroup 6 0x4960098d0f142102ce1908744802b1afc0a24013872e04a400a81e70aa6192c09283b700260984224813d01660a62009c4490026198433e813b10561edc403804705ea12949548483072a0c2476a83311bba00a2092c129072e04fc32a82c5027620a496589b3026d02ce009812512c202cc1be413f802a079c094839700260a6409e844708960df4aac82f52872098401485d52fca4a9c977413d8026198433e8805105204ea00ac213008a004c1cb866107324e9400a86d68277004c3309495073104a61cb8337057a004c33094cf07310056412801481e308f4078411b85220c441e340fb801a476c061811b01f629d42ed8b41058a1954a9a834704f6170c143806f30922be44128b3d066a1ee44168b3b0e82493a07dc6cb01f5046e00691db023629ec3f891db0236030c094818906ee2cc441086d909122c6ca188b288253030c37e91db02362ce40068a7b0bb62cc45d48b288237003409d811b025104ee08180c2825304a4006411ba7ba20a408d412995ee29cc3f88817244a1f1208dd2cf0f8a2bd2085cb2d2dfe2cca061c10b0236299c08580c3001a41fc53940c3801a19245378127080a4bbc33082b514da4cfc061411ba3b629ea085c00d23b6046c5788afd0c92490c40e8753298e088c022810a823700342ed812915ce61ac5768825274a0114575811b15d104a600685db2486207440b934d244a003432492e125de04a467d8b2482534bbc57a410b968a08a457840fd80020064004809a809318c4a9a400d844e0034b998351062a00341628049076a05cc1a395352a4a612441283bb082e0d1c037865f25be20ac3db86310d9649a4191400d801a476c18a400d80920ed41dc865f07da0f641a5831708221ab415a8311280e57fc416882b26221d4c9a687b70d3e617c0f1823d008a209411183bb082e531c408800d0c3a11fa075c4e502150126024834b062a1bf41dc80eb03560c8c46a83bd089e12a4c0b81e3062e1e5c13440eb8dfa0ee4024831502e60d2c46a83bd0a0a063a072c2cb01c903164fb8a4d06220312005c4fb0015019e1028066813305fc04c4095868e0252002c0051935038613e8f50819b178c1f140c5856a1a7a061c67b105620a440386d528a1019e27d817503e5017616282f880a70bec0334005818a030c06293a5000a573420681e5039a076402e80532342402c7028e8321523db4c199121051e571c28b82310199001620681cd1aca014c83395cd03ca0314c198005218619940a9865505c212545d640c5881a04a4028840d018a079487440c580a240c492c80c5219a00ac028840d27f20d7c86b40d187f20164033844b0226094c3238be9168a39b465c40af8c6a26142ae40ad86a223aa030c20501a100ee1f482d9069e0a7416e879705bd009e1da8301004e0a5c16283c10cc217d4213882d253e05cc1a39525043e61247ea88250625009e1e085ed043d007ec38801f0a8e5a2a00fc027003e19bc0048060804f19bc30a80eb29460c0a009c125015d003e0138212801b052c06b826b032100160008265000a19bc8b7400584ca0014826910d0026003473c803b01ae052c8ba826b078a003c09f91370ac655fa007c26b01ae00ec37486ef078a052c007815f1a6e14640478ffb22da45ccb208ee08027014402790dd0cca3ea2007c8892e5d0036000800d0a7a1aaa006c265000a06fc0a781c2800b44348268265000200147d480ad027a013c06b800f01c20032007ce79027e4274131800e800b41340008e791bb2035c32a826501c2004c09f80ad000a3d5c07e82e50cde45bc0a5800f00a645ac24a97a2800b035c1688143000a003a009c265209a0004070865505c6004c056800c81c309ac8ba40ad8cde45d41e2916e801b0bbc7ab8143000239e406b800f055a0032009cdd900a645ac24a801a801b035c16882ef1eae050c73c803b0caa24ec7a086e30e661c1c3778117001a004c05683ef0cde45bc15c963322ea45aca9190dd250e0854acb856d2cb5003e01d82d102be1b84962800f0e623d5c11582ef2139034604285c480ef176c35b8fc50c3e532c39d40238d9600040a4802302de14bc0a04023808e06ac3658001029201dc428884f0d4a18bc28b90770c8e51ec224881d0f0a034400c815901ae008c33688a30946484c7e9846d08d209ac09d83bf2c950346a3d88230db60aa4068830f06c103463658001029241dc07080d0829306bc1ae407780ee038625e816e80ef1b2c03b815925ba208c36d815d20ee03463659163029205640b7921304da034422180e701c247f474a8f0707860eaa068c4bb020e011c365808b200a09d48818045217a0144ba291d70aca077c4f480d10c8e5baa0aec2a903f20d920acc6cb22c600641af894520ed01de3658047004619b425d80d32e8a01dc30a852b042246d203bc0770b924daa0a0c6cb242104de1be8583005104963a28137053201541308655024a0df429386bf1286079a09bc52703ce0e641cb8311056a1fa410941258e8a049417a93210a4e1afc1db81e700520e641cb87b104c2015400e8299232e0cc2092d1d906fa149c02381e704c207749fe4029826e0e7c092810928f6290440b93210a4e587435f92f1146e0004916832f256e0f542f18028824b28d4224812505ea12940ac8a410cbe05041cf81930f6e11fc1ca81712fd2) (q (ReplayFast.packedGroup 6 0x9c405884bf0032145c1b4831b04e609dc90991d720ee006c4c2804f29660efc78e972e808f05841e784bf008e034cba240afa2e202bc00a8354815f14c4029409baa2212fc2e983cf00c9005600a86bf024602bc1f7809a815f1afc091926b2a2217ec02482b12fed005635f92bd02464454062815b0029026e616951124d60ac430a408d85b20ab418a408b835e6202043cc5f18ce31d4b7f832a80c317747e24053801e00ac04d80528057476c365802a80a7056c344805300c2020c04480bb07960f443348ed5251e18441258255010e18fc8ad80e50116385419690c2811705cc045834126de35b40d6873681170cb40d791b0810f1a2412581730c820d0c06f80c1011a06bc39b406180a6056c0b9868924d612fc95a815522ca385486181ef0cd20cb406080df0c81014e3378161010d00ce5018e91285500ae102817300c200cc8de816f0376011cb8f802b1252472c30a4033840a0184014817300a6161422190d3011618c4019408b8376039cbb04033840a153402380490d1202bcb59833d006606c4b6f936a80a708140308047005205cc02994c3018206ec01596b302dd014e102817303de05bc0238049005203ec1fc808b0a56185413a80d7008a014c2fa8e21105a20a436a92dd080e009c0658f4f04fa5b4c1674107861a0a2a05bc21b0b060882056c44b0eb102ae2d385af056e05ac1924097820e2b62035c0fb05750126007804900d60b7404b980f0d49025e007806b00920b7404b91db016d025e035804905ba1afc035827900920b74062825f089a19fc04b825d0cce445429381bd04d21f9411a8825047a0544361823e812f01ac024812305b901ae04b804900d62dd45599243103e1d040248097163601ac559863d02862ef2035c06b016e02b40bf809700920d1c16293f5156618f4b9880aa815b025c02480ac828716f47e24013802612aa0a0c2bf058101ae0a1809700922c6c0a08c4b28f6091403588170e8e4c5497897d50fea600c55997310c3e169c15296ea8283012404b814118a62c6c260899d15665cc40fd4143828651ec40b92650d4a05040078049012e2c6c194899d02c62dd41bb827e82871a940078049012e5e1c0564141801e025c02480eb015b312ca218c38812f191c0628691102e4bc404b8baf0b062eca04bc6bf222a025c3528509001d025e43280b7015a003a024c00f0d4e053c41486d5028605cc0a08049068e0b14a9a95250512612432b88250fe2025a024c14f10521b540a081490c921fc453e4029805201220a7c143290203ea0a4c6910281050e05b840b028308b412e87c5105a4a7c134825d0cc23f5436b823d104a08d209fc729001d04f6294827e82771954117911a804b12942fa8024826f33dc3084087817612fa033cbb917da2f444068bc6809b388c0ab40438caa0944320402d805a13ec007402d810e00b2018d61b2e3900b60169255001d00b6018849f005a010ca7a97d9001d00c6018804389ca1b2c2a64031801e139402680430062150cb7c97a31c31010e007804d0a9600b4a7a80670d820d548de849f005a13940bf976d008504961c183fc82472c2c00740c5a22a141c00740a3a1a6062c062405580aa53d405182da80ef0ab403b410982ea003a074d691001d035e41280c5aebe1852059c6551b5902966d48cf8810f08140074055814a53d2028c0fb001d013e028804f1f3900a61a3806e80473c9474e829f1e45004e0b9800f816604240918013001e035c50b401382460424009802305ea01544fa947b0892129432f881d102e021c3db922509061f14b83400f824604240628029024a004c01182f5025251ec40f881d0e821e1400780e90bb64e84022837904463f14bf489e281d3004ca3d8817244a003c97b80e8825305fc27841238212031401481250026008c17a80b314462924a3d84a5103a1e14bf4837902fe4e84530983109e228ca084c029002604245088029002604244f780551402049418887d7001d0316014801328f6205c97885810246004a014c0550d7e051400986bf0002149cb0e85fb00460bd419780c52eaa2644014947b103a208436c81370252003a09bc01300460bd4a3d88210db201544fa943113e504a607480130cf650c42248a051ad228b2074c0130d4a357452240c5802651ec40e87530a4e015401480e91412031400740e9a886004a04ad85f0eb61b54a2940558166015404a8a230026035c0848a1681af035c40b92250166197c11240d7a8f6004a04ac74500ab004c011834700021afc1a3806f05ea035c162868900aa195404a888f2316196c2874095812a0d1c162931d2d6e0d1c03781c90c2251ba06bc70500ab04a408180130252035c02a947b021212ac40b80590896058c97884c480ab0b1432a805514ee03a2094c0d70e8a02cc00981091445035e00980d7025213bc09b8347000215041ae41378166004c50c943d016d04a606b82d10166004c17a8129142e28649ee87d3007251ec40e88170c8e1e14978949f2b6a1fd402fc3e100bd04a61a3800104fe0154287806f28e206740cb8ccf0cde411a06bc4e509d20bd4081801328f620743c280b3142e02dc32393db2fd20e1c50e409fa4ca4aac14294790eee0c4492e809f298e0d8406b80f704c6059c157871e824b191c00940b3801e02cc00988bd10520494bcf86250d59) (ReplayFast.packedGroup 6 0x80c0e881d5008e06a40d78061003e12dc311819f0cd23b5400380811bb23e5c73982f724ea417a040c01f29c649d401f905e800f081401981f900c2128c28e87d1244a067c76a81af035a01441f781d5032e4e8427c829b0b6e001c06892ef17850186100820300a2178c0e881d50352065c0d781ad093a39d4052811f053616dc1b8800727420182038cf5722d2118c8b74061a74e3ab47708e7900e245a48ba813521390146102827e808f06a40cb81af035a08140239733022a01440ea81d102ce0cfc31a95250642027412b827f1d560d9cb77823908de3b847ab8e791ff6437484e808f01ee082cc024051835e45cc023c1af032e06a40d6820503ae073c0e9827f07de0c847d88e7d1dca3ffc7ae80f5012240e4910403b8a2e00760b391b080330014ba785c7000611140c3838b2e3a031c07193a12a1a5a440f78019104a3b54053824f047a0e540c18ef10556334407d800500065c74b4883d52e9e0124305842d003a4b742ec881f0f2a1d0494f83fd004a0ab4030914510be0a82012c38313a100760248033003a00ea011c349073a17b410d401d8bea5204416929f0f3a49b4ab0821a80330014001971d2d2217341ea80e303e607bc0be93a1018e0204ba780490b8e1304305842d0066441c80680bb04aa0c8407d953504764a747258dff006e03cc0968019004e00ec0e080248033334473492dd0bb2207c3ca83fd08461b7c381871902d2008c7fc811706220142002d211006603140238d45000a003c853812b003a44fc0968097064205cc07d80290cf2589c0c593f32e7620941f7887d0932331468b90251d3200640489629083a11aa00ec0830112501406c4005801e025c01480fb02e600cc06280471a8a48440e4808d07de0074209840f087637441d68e99274200140689079241a04e48129105179a052c13781330482090c1eb408d812e003c0148033018a011c0468d448393003c04b8029006603140238d452e9e02360c58678802b00540464067802a019a094c0150251009e00a80268077005401d40d1802a0342036c01500d9016600a80588197005406541c7802a09620e1c01504a5044e00a81128383005421a41bf802a13c20dec015085106c600a845a834f005485d41a1802a23720cfc0150d35067600a83f8833700541f94199802a0fa20c9c01507b5064600a8b58831b005457e4189802a30520c2c01518c905ee00a8b3082ef00545c34171802a2f1a0b6c015165105ae00a8c0a82cf00542854165802a2f420b1c0151721058600a8c6e82bf00541a2415d802a0c520adc0150601056600a82fe82af00541734153802a0b7a0a8c01505b1053e00a82c28293005414e4143802a2dfa092c01516cd048e00a8a84821b005455f410b802a2b4a073c0151591039600a8c2a81bf005464840d3802a31e203cc0151735011e023804d00a6025a026c0090001011e00792112e9e05d40698add00f2011c0264079b08a12dc03c40d3810649ac03c984480eb06b40d7843b0ba6103c03a8277274234fa062d211018306bc00040bd9c32007c43e40bb802a0d5204bc015229d01de7e994971ef901460928130806701dc0198051017a025c05d948110521b5445889d1104a4e9402240bb8bea030430c80ba812f005402880c5002a01dc0198051017a025c2ed8825047a49b43a386d50e7a3f1411180451ca903162fb8c74818333d436b40bd817a2b5400a8cb30bea485a05ec015196619845ef40bba7ca207c086882480a3005403b805105762d0453a976912cd00ce007801500662d0403b806b12d229d2019c55500ee19ec01985f10176003c0ba9811257601241ea85d925ba207c2d8827d002a191c2ec92e115b102ee0078077006617c405d865d1a9a1aa205dc0150176309c6458c750fca2f8a05dc0150be2155405d84892a6a012413d85d90c8e067c9708c74817700542f880bb172e2a0432e9216817700542f886490176322c561865d2ec902ee33186490be219ec2248e6d01761924bb28126817700545f14087808e19ca03bc015069e0c8c03b835925be20b494f81f51faa0daa03bc015069e209411e81f50dae19841b54033802a00cc03b834f06461da41b54077802a021c64f801518ea2d0477e8caf008a088c03b8ad8810f02f459992cf164100ce00a800f00d600cc6138c17199a0cea019c015010e003c37e803315b207d45658a810a46049a019c015010e003c37e806b055a00cc1a7835b06d617d4aff4033802a021c00786fd00d600cc5cb96cb17c500ce2ed82ad04fa17d4019804504463f1451395370e7500ce0198e910cc2289c098822916a1021e00780c10176021c0fa8ac32dfe2b2a05dc00f018202ec05e810a81770ce4191865f292a0a04414923f25560daa043c0c100d617d4043838d1902176c32f8902810f01ac00a97a9018202ec3f883390cbe5dac04340bb8bea207c40b8741253e4bc4912926d261e160c11e882501760ab413e85db0f65030600a834f193e025c2ed87f1103e1d040608c2701f609f41568fc5044601146578113058a0d1c58f40c1802a0d3c645886517c502ee96f8358802b1afc00a8803001d013e2ec864728d5011e337801b8036185402780468163404c7b594d91d15013e042926b265d011e00d86151c46011c0328049295e4daa00dc0470c5e19b40b0801f07a2)))) (q (q (ReplayFast.packedGroup 6 0x6c2008c191024e5a640c6400d8026191c002800d003205cc061801102ee0c443eb80e68023004c019947b103a1e143238449293e5fa4333811106f24e8400d82b5002201e409193db0d265bac02481f9015213a40dd401ba69a004c33d8807135e069c03c96d110490066009803328f620743a98785102e191c33d81a10032219422497e9024a35a41bc93a101c90066932801302ee0624a639715281e202c111809f008a044c06f400d802651ec3238005001a00640c4847902f500660099535058a0d1c0bd80e704f6176c218400d8002004c019947b103a1e143238865293e5fa4333811106f24e840068173068e366c082805b007900360008033002651ec40e87850c8e5fa41bc93a1293e044422482d110421b6440b92f101ca4f6c4d780490566002401980590fea56d401c805e8013178c343800309d20f9417e8e4f082a27f2002c00500b2002400780130dfa030c3238691103e205c3a092f100a2176cb758fc5051a088c1538045008d0026009800500b2510c009817102d6191c23c816c800b003cc0898450092002400293a122ba0402002c01325ba205c932881f0f2a00cc002800d2fe203949a18130801300cc009800f3022012496e881f253e1d043ca88170bb261142e685b902ea0ddc32385052f0e063c30180c30952022c00481b5001a1f5c03a827d1f8a0e8c00c93831ab617dc16a8142801b004c2ec810d004a443a002c16b021a4d0c0b84001801e00d4014800500da00d4361800f0a0a05d4260800d006601dc03f801b0cf202040318021085a00049d080490bb20bb496e851f103e205c410879d244a499436c81fd00e228bc033934302d650c40c44063810200d403b8679063601b40078175000a141403f974d25820f34022858f05d6018c0dc4081806a01dc33c806d000a006c019800f001a05d4282807f00921b0c260808101820b446a48d47012200041768e5f0096051c103408180ee006c010c1b70001006e33c800500da003c28280350d8605d400d84df243217042dc807f0d0e1834307920902ea408c2608e95004202440e88fd31576616a00dc505003501fe274801b249901de01a8655000a01b4007850502ea02ec03b804909d20f9404d8201023a439454f81ba80ef0014036800f0a0a128c01a86c3001a00cc025c5d907de12d496e842f103e205c3ce9225145e019c0c2886502d500d60a2800500da003c282804b006a0122025c4e9003660b201ac00f01f600140368505001a00cc1f7808100964e8403b80352dbe3bd2025c04b00fe205a040c00f000a01b42828825014619e49358c2d01ad01fe912948100ea071a03bc00500da003c28280451d9e5444119407584fa176433d81a70fee034c6ae814280e327441c180b080df35745a6406d80da00040388009257a0512036c00f00020d1c190806b00da003402c84530226034c03c814d13a101b6190806b001a00041a3907f2902114c4148a030daa1a3c45894a8803f004c1b9841b0159003600f800d00ae004c14882cf02360f1c9778661056a20ac9a6830b047a20941b98d7b0779015e00980ad07ba0e7446a8348809b0a4434583bc8087004c056879f01560e72015c01307661e7c1bd401f803e015c32a82d1001a00cc317806d08ea01fc002804d0cea0c6c00082ed0086124c03b813d0ba600aa026c04d00db0034038402b81760d3200fc6550ce2007c339400d801e0014282802b00190056c0997e90c9e0e72006c033002600540068005290220ac3c285050036605c0248013004e4f6cc0981da803721f400d8e18802b00540a2402b8ca6021c9bf40158176004c00285050d86100c0ba803309821094807882f0db24af4251801b2272005443680fc802b148482e842d03aa07440678eed017230147db401382a2057c00a815926861db494f80130ca605746d68fd502ad0056009804502a2057c007817302ba00549d2827d104a055c7ea90290e9205243f384ab00d9004e03a81510332154c0af802b061e02040a7801302b6113402e81590c96435202ec34700de017400781372a690206007802b061e01d40a8819902be03ac0ba803306ee056c04081592686036c3b54081868e01742448223010100ae03a819902a2175c2a9815f0026056c325844921aa05646cd834700560e3c244803300921ec40a9402b82b20d1c162815b0892057c0cd8193033a053c029800f02e654d4015952502ba0a240199849006e1294412836702ae1fe412396c707c205047f5401380ea0544041801302b1020e0af93430ede003c3e580830e52053a041c58302a5020602484a5021d01d60cc814902be0ad40a883110fd20572038c16700090186c0b800e80a304342c1810a808f058408980d2807f1e5c09840118386058a003c007008e02ea003c007035e45ca003c20502ce01442f181af035a08040038633090a5c7405e80110c16174c20795ef04ee34fa008c1af000e12140e8849103aa0042003c205040201440e881d5035206bc0d6800700c2185431b8e23023e4a6424e801f096e00fc70f81c511a62ab474981bc80c30fbc0d481af035a01d433c819f1dc23d5c73c9175229645ac06484652441001e028800700c2103c0d481af00e10186102800700a2103c9d0860b03a207540d781ad003e067c3348ed500c250ec82f40619bb2086469f4007840a) (ReplayFast.packedGroup 5 0x4425f815501760282008c017001a003c00980010c1600240b383ef002238148db9121235a416c207841300aa0f14135814b1806466c7418eeb008226e49104017801a02ea00ad225290252f403540138012001c05d801180120072006c009000a003483f947b102e4894a4093291655003600284110012014c3578829259602dc00683bd0b060c5a006c009000a1abc41587b7105a4a7c0b3803324da08f44128403003e3f54006837524be0ea2006c4a524d2482c4a380168017177407040098212003c00480110002000c00a8455001a0064155800b00920044006801508aa00240008003000a00c476a8023179a00ba005c4e907ca57b4b2f80af1eb606940054011801e0054000800308aa003400c80130092002400880311da9004607d8005179a04cc008401382fe1a1c27483e52bda019403980ee801b005431980090002000c3438005274201140098101044613a41f28389015e54444c292b5001a085c155807d07be033409485eb015203ec710882d10521d0436a947b01960ab41494015801e005400d93a106f2177c00480050066605c06a8049145e20b441487950f3a1b5496e80290be610bcc09910f261a0ffc1c282970bba1a2c3b8401580364e841bc8009000a00cca1c80492c663b545e6800f01f6525441588290f0a1b5496e8015004d00be027802880370024002801b001e605c024802300524b7440b9225265231842af8bba80530ecc1d4824d0739008e019981325de20b441487950daa5fc496e81b2804319a4320401b801e50e40248009000a03ec2fa80110c8e176448888bf026201bc0934011800a00cc01398130045002600080030022017434380210caa0024412864100365022004c6870042004400480490caa001433e8bcd0052190415980a709460094395844901250086008800908aa012400080030042132c38280311daa00bc014c033000a00a425281b318c2191c202402f8042132c3828011001257f4024838301764662010c011001257f40248099004200d40178383233500d622a8001000600c2017c1310066001476a8029094a06cc3168c0e8053001409886610066009402581da804b1d440194021813202ea00dd5111ccd002603084e909120004001863f08aa037405d8019001246f408481a5153e06fa00cd6c12e39004e9d084552dbe5c72008c13b008a4e843438101016649ac1e7892524764ad40068b9f0b3e00440179279016a01a4074401181fe5b7a006c45508ae50b40bc84e9032a06ea002c00f000a004c019864728f6207c40e87410f0a1edc0068165094a1124a4f97e906f24e84098801105a25c1c24184810232)) (q (ReplayFast.packedGroup 4 0x166c056931f0f96169c35180b68007000c00980430029000e00280030026013400ac0130056000e009800f000e11d4002800100661304001981102ea1414c22804907aa00541c083d3083e0ecc3308311056a17cc0128ff919e2413c215814b2fb50056002803307ea00541ce82a3030210bc33096a70a7210acb2c879326a9005600294d100660054416882b105220c43ca879d269a48fc36d8fdd2a7e0c942d085a9050a005c98684012f961dc200bc00708ea00140198349041a19840974015800a4bbc96f834906320c4407888248027003c00380050066005400b98110a0a012431685d925ba1d9c40f879d00262bd200bc015000a01ec00c801716ed006600280bf002b001400a82e8802f17cc56d81f6802b003c003800500666044282804925ba207c40b879d244a004c5ae8ba5012a33d42d240138be60924ab084a3072a5592006c23d048e20941414009a0fe0012003c00d000e012400292dd102e489497b800d000a41fc0068009000e012496e8817244a3f84002400d800e01240048005001a25841ba400d800a002401980070092604c167859d0009001e00481670066003416b800f0bc6005c8d3803b000200cc00380f90cde430c300892b03e6068c8b9401181da4c54a3d8015102d0036007800902ce003421f843b0026) (q (ReplayFast.packedGroup 3 0x1c00180050dfa03ec00082a30516198400686d6800300140008009044223540934009800a001c001800101f61bf42f68057078d00060078007000654bc024817f0206113c3448005000200cc07d8505031e184c0be85c7136612a4010849b024204b401b800900261984972882d10561d0494f934d0016041a009c2a3069200fc0934009800e000c0bf8505031e26cc32184a9308a0f5400280fb0bea54bc024867d0bb24b740998911103e188492381268007003c00380030e52004c002800928f6205c91292ef2755002600480138006001c09f80050056004c97788292596160c1e387690779004e00282cf0692) (ReplayFast.packedGroup 1 0x1005a00040d580010d96000c0298085017646d2001c16f000300140078011001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34238 : (runProg 6 (evenMask 217) (s34238,get4 s34238 0) p34238).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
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
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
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
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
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
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2822 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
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
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3485 := (m.bitC 16 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3902 := (m.poolC true [21] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3938 := (m.poolC true [42] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4049 := (m.poolC true [14, 21] [1] 0 0 (by decide))
  have Z4051 := (m.poolC true [14, 21] [2] 0 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4075 := (m.poolC true [14, 37] [2] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4373 := (m.poolC true [28, 37] [1] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 38, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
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
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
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
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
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
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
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
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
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
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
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
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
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
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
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
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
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
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h30 h31 h32 h42 h46 h47 h64 h78 h86 h87 h91 h96 h103 h106 h116 h120 h123 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34238 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3830,(R (R Z7360 u30 30) u116 116),(R u1 Z4 1)⟩,⟨(R u78 Z785 78),(R Z4951 u15 15),(R (R Z7841 u47 47) u64 64),(R u78 Z785 78)⟩,⟨(R Z1948 u46 46),(R Z5533 u103 103),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u120 Z2894 120),(R Z6578 u31 31),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R u68 Z169 68),(R Z4154 u86 86),Z7494,(R u68 Z169 68)⟩,⟨(R u53 Z1038 53),(R Z5081 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R Z2211 u47 47),Z5789,(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z6852 u31 31) u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4336 u91 91),(R (R Z7627 u46 46) u47 47),(R u65 Z421 65)⟩,⟨Z1340,(R (R Z5224 u87 87) u103 103),Z1340,Z1340⟩,⟨Z2437,Z6114,Z2437,Z2437⟩,⟨Z3412,(R Z7029 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z637,Z4626,(R (R Z7756 u30 30) u47 47),Z637⟩,⟨(R u42 Z1726 42),Z5382,(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2634,(R Z6394 u116 116),Z2634,Z2634⟩,⟨Z3635,Z7173,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3878,(R (R Z7392 u46 46) u47 47),(R u65 Z23 65)⟩,⟨Z859,(R Z4977 u15 15),Z859,Z859⟩,⟨Z1974,Z5566,Z1974,Z1974⟩,⟨(R u57 Z2920 57),(R Z6644 u47 47),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4190 u87 87),(R (R Z7528 u30 30) u47 47),(R u65 Z212 65)⟩,⟨(R Z1150 u31 31),(R Z5110 u86 86),(R Z1150 u31 31),(R Z1150 u31 31)⟩,⟨(R Z2241 u123 123),Z5823,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3207,Z6895,Z3207,Z3207⟩⟩,⟨⟨Z493,Z4385,(R (R Z7657 u31 31) u47 47),Z493⟩,⟨Z1447,(R (R Z5261 u87 87) u103 103),Z1447,Z1447⟩,⟨(R (R Z2479 u47 47) u64 64),Z6190,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3469,Z7054,Z3469,Z3469⟩⟩,⟨⟨(R u78 Z687 78),Z4685,(R (R Z7779 u31 31) u47 47),(R u78 Z687 78)⟩,⟨Z1790,Z5417,Z1790,Z1790⟩,⟨(R u53 Z2725 53),(R Z6446 u64 64),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3689,(R Z7234 u46 46),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4051 u15 15) u86 86),(R Z7433 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨Z922,(R (R Z5011 u15 15) u103 103),Z922,Z922⟩,⟨(R u120 Z2073 120),Z5678,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u121 Z2945 121) u123 123),(R (R Z6692 u46 46) u47 47),(R (R u121 Z2945 121) u123 123),(R (R u121 Z2945 121) u123 123)⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),(R Z4236 u87 87),(R (R Z7566 u64 64) u116 116),(R (R Z330 u87 87) u103 103)⟩,⟨(R u57 Z1251 57),(R Z5157 u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2295,(R Z5915 u30 30),Z2295,Z2295⟩,⟨(R u124 Z3296 124),Z6935,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩,⟨⟨(R u4 Z555 4),Z4488,(R (R Z7683 u46 46) u116 116),(R u4 Z555 4)⟩,⟨Z1497,(R Z5297 u87 87),Z1497,Z1497⟩,⟨Z2496,Z6274,Z2496,Z2496⟩,⟨Z3531,Z7087,Z3531,Z3531⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4905 u15 15) u86 86),(R Z7801 u116 116),(R u78 Z703 78)⟩,⟨(R u4 Z1836 4),(R (R Z5458 u91 91) u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2744 117),(R Z6493 u30 30),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3732,(R Z7275 u47 47),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4101 u15 15),(R Z7464 u46 46),(R u4 Z153 4)⟩,⟨(R u4 Z980 4),(R Z5046 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u42 Z2150 42),(R Z5719 u103 103),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u57 Z3012 57),(R Z6761 u47 47),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4292,(R (R Z7595 u30 30) u116 116),(R u68 Z366 68)⟩,⟨Z1315,(R Z5185 u86 86),Z1315,Z1315⟩,⟨Z2347,Z6006,Z2347,Z2347⟩,⟨Z3352,(R (R Z6992 u30 30) u31 31),Z3352,Z3352⟩⟩,⟨⟨(R u68 Z592 68),(R Z4545 u103 103),(R (R Z7728 u46 46) u116 116),(R u68 Z592 68)⟩,⟨(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),Z5333,(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1628 u30 30) u31 31) 32) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6334 u46 46),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3581,(R (R Z7136 u30 30) u64 64),Z3581,Z3581⟩⟩,⟨⟨Z746,(R (R (R Z4926 u15 15) u87 87) u103 103),(R Z7823 u46 46),Z746⟩,⟨(R u53 Z1891 53),(R Z5492 u91 91),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 (R u117 Z2781 117) 120),(R Z6545 u30 30),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3782,(R Z7306 u64 64),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3839,(R (R Z7366 u31 31) u46 46),(R u1 Z10 1)⟩,⟨(R Z809 u96 96),(R (R Z4958 u15 15) u91 91),(R (R Z7845 u46 46) u64 64),(R Z809 u96 96)⟩,⟨Z1954,(R Z5540 u103 103),Z1954,Z1954⟩,⟨(R u120 Z2901 120),Z6602,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4163 u86 86),(R Z7502 u30 30),(R u68 Z173 68)⟩,⟨(R u117 Z1069 117),(R (R (R Z5091 u86 86) u91 91) u103 103),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2219,Z5800,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z6859 u46 46),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4346 u91 91),(R Z7641 u116 116),(R u65 Z428 65)⟩,⟨Z1355,(R Z5229 u87 87),Z1355,Z1355⟩,⟨Z2446,(R Z6130 u30 30),Z2446,Z2446⟩,⟨Z3418,(R (R Z7034 u47 47) u116 116),Z3418,Z3418⟩⟩,⟨⟨Z641,Z4641,(R (R Z7762 u30 30) u64 64),Z641⟩,⟨Z1750,Z5390,Z1750,Z1750⟩,⟨(R (R Z2660 u116 116) u123 123),(R Z6409 u30 30),(R (R Z2660 u116 116) u123 123),(R (R Z2660 u116 116) u123 123)⟩,⟨Z3644,Z7191,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3882,(R Z7407 u46 46),(R u65 Z27 65)⟩,⟨Z882,(R Z4994 u15 15),Z882,Z882⟩,⟨(R Z1998 u47 47),Z5572,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2927 57),(R Z6658 u46 46),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z228,(R Z4200 u87 87),(R (R Z7536 u31 31) u47 47),Z228⟩,⟨Z1182,(R Z5130 u86 86),Z1182,Z1182⟩,⟨Z2247,Z5831,Z2247,Z2247⟩,⟨(R (R Z3232 u47 47) u64 64),Z6902,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R Z518 u15 15),Z4393,Z7668,(R Z518 u15 15)⟩,⟨(R (R Z1471 u30 30) u31 31),(R (R Z5267 u87 87) u103 103),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨Z2484,Z6206,Z2484,Z2484⟩,⟨Z3477,(R Z7058 u30 30),Z3477,Z3477⟩⟩,⟨⟨(R u78 Z691 78),Z4691,(R (R Z7786 u31 31) u64 64),(R u78 Z691 78)⟩,⟨(R Z1814 u103 103),(R Z5426 u91 91),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u53 Z2729 53),(R Z6456 u30 30),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3694,(R (R Z7248 u30 30) u31 31),Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4060 u15 15),(R Z7440 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨Z938,(R Z5028 u15 15),Z938,Z938⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5685,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u57 Z2953 57),(R (R Z6708 u47 47) u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u4 Z335 4),(R Z4248 u87 87),Z7573,(R u4 Z335 4)⟩,⟨(R u121 Z1271 121),(R Z5164 u86 86),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2320 u46 46),Z5962,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u120 Z3304 120),(R Z6945 u64 64),(R u120 Z3304 120),(R u120 Z3304 120)⟩⟩,⟨⟨(R u4 Z563 4),Z4492,(R (R Z7687 u64 64) u116 116),(R u4 Z563 4)⟩,⟨Z1533,(R Z5306 u87 87),Z1533,Z1533⟩,⟨Z2500,(R Z6286 u116 116),Z2500,Z2500⟩,⟨Z3539,(R Z7108 u30 30),Z3539,Z3539⟩⟩,⟨⟨Z734,(R (R (R Z4910 u15 15) u86 86) u103 103),(R Z7805 u47 47),Z734⟩,⟨(R u68 Z1851 68),(R Z5473 u91 91),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2749 117),Z6506,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3738,(R Z7282 u64 64),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4118 u15 15),(R Z7473 u64 64),(R u4 Z157 4)⟩,⟨(R u4 Z987 4),(R (R (R Z5058 u86 86) u87 87) u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z5726 u103 103),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u124 Z3090 124),Z6787,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u68 Z373 68),Z4305,(R (R Z7602 u31 31) u47 47),(R u68 Z373 68)⟩,⟨Z1320,(R (R Z5197 u87 87) u103 103),Z1320,Z1320⟩,⟨(R u78 Z2383 78),(R Z6020 u47 47),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3359,(R (R Z7005 u31 31) u46 46),Z3359,Z3359⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4551 u103 103),(R (R Z7733 u30 30) u31 31),(R (R Z622 u14 14) u15 15)⟩,⟨(R u1 Z1663 1),(R Z5352 u103 103),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z6346 u64 64),Z2582,Z2582⟩,⟨Z3591,(R Z7148 u46 46),Z3591,Z3591⟩⟩,⟨⟨Z750,(R (R Z4931 u15 15) u87 87),(R (R Z7827 u46 46) u47 47),Z750⟩,⟨(R u117 Z1914 117),(R Z5498 u91 91),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2787 117),(R (R Z6553 u30 30) u46 46),(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3789,Z7320,Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R Z7375 u116 116),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),(R (R Z4965 u15 15) u91 91),(R (R (R Z7850 u46 46) u47 47) u64 64),(R u1 Z825 1)⟩,⟨Z1963,Z5554,Z1963,Z1963⟩,⟨(R u120 (R Z2908 u116 116) 120),(R Z6618 u47 47),(R u120 (R Z2908 u116 116) 120),(R u120 (R Z2908 u116 116) 120)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4170 u86 86),(R Z7510 u116 116),(R u1 Z180 1)⟩,⟨Z1095,(R (R Z5096 u86 86) u91 91),Z1095,Z1095⟩,⟨Z2226,Z5806,Z2226,Z2226⟩,⟨(R (R (R Z3181 u30 30) u46 46) u64 64),(R Z6873 u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64),(R (R (R Z3181 u30 30) u46 46) u64 64)⟩⟩,⟨⟨Z440,(R Z4362 u91 91),(R Z7645 u30 30),Z440⟩,⟨(R u32 Z1395 32),(R (R Z5247 u87 87) u103 103),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R Z2451 u103 103),Z6150,(R Z2451 u103 103),(R Z2451 u103 103)⟩,⟨Z3425,Z7039,Z3425,Z3425⟩⟩,⟨⟨(R u78 Z679 78),Z4651,(R (R (R Z7766 u30 30) u47 47) u116 116),(R u78 Z679 78)⟩,⟨(R Z1763 u106 106),Z5396,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2669,Z6422,Z2669,Z2669⟩,⟨Z3651,(R Z7201 u64 64),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3886,(R Z7420 u47 47),(R u65 Z31 65)⟩,⟨Z905,(R Z5000 u15 15),Z905,Z905⟩,⟨Z2035,Z5586,Z2035,Z2035⟩,⟨(R u121 Z2932 121),(R Z6669 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u78 Z263 78),(R Z4218 u87 87),Z7547,(R u78 Z263 78)⟩,⟨(R (R (R Z1229 u86 86) u87 87) u96 96),(R Z5136 u86 86),(R (R (R Z1229 u86 86) u87 87) u96 96),(R (R (R Z1229 u86 86) u87 87) u96 96)⟩,⟨(R Z2267 u60 60),Z5845,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R (R Z3237 u31 31) u47 47),Z6910,(R (R Z3237 u31 31) u47 47),(R (R Z3237 u31 31) u47 47)⟩⟩,⟨⟨Z541,Z4402,(R Z7675 u47 47),Z541⟩,⟨Z1476,(R Z5284 u87 87),Z1476,Z1476⟩,⟨Z2488,(R Z6224 u47 47),Z2488,Z2488⟩,⟨Z3495,(R Z7072 u30 30),Z3495,Z3495⟩⟩,⟨⟨(R u78 Z695 78),Z4704,(R (R (R Z7791 u31 31) u46 46) u47 47),(R u78 Z695 78)⟩,⟨Z1818,(R Z5445 u91 91),Z1818,Z1818⟩,⟨(R u53 Z2736 53),Z6470,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3712,(R (R Z7254 u30 30) u47 47),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4075 u15 15),(R (R Z7449 u30 30) u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z966 u87 87),(R Z5034 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u121 Z2123 121),Z5691,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6721 u30 30),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩,⟨⟨(R u4 Z345 4),Z4268,(R Z7577 u64 64),(R u4 Z345 4)⟩,⟨Z1288,(R Z5170 u86 86),Z1288,Z1288⟩,⟨Z2326,Z5978,Z2326,Z2326⟩,⟨Z3321,(R Z6968 u47 47),Z3321,Z3321⟩⟩,⟨⟨(R u68 Z577 68),Z4511,(R (R Z7696 u30 30) u64 64),(R u68 Z577 68)⟩,⟨Z1595,(R Z5320 u91 91),Z1595,Z1595⟩,⟨Z2506,Z6306,Z2506,Z2506⟩,⟨Z3564,Z7121,Z3564,Z3564⟩⟩,⟨⟨Z738,(R (R Z4915 u15 15) u86 86),(R Z7811 u64 64),Z738⟩,⟨(R u68 Z1862 68),(R Z5480 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,(R Z6526 u116 116),Z2753,Z2753⟩,⟨Z3758,(R (R Z7288 u46 46) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4130 u86 86) u91 91),(R Z7482 u64 64),(R u68 Z161 68)⟩,⟨(R u68 Z1002 68),(R (R Z5064 u86 86) u87 87),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R (R u42 Z2161 42) u46 46),(R Z5732 u103 103),(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u124 (R (R Z3099 u116 116) u123 123) 124),(R Z6819 u30 30),(R u124 (R (R Z3099 u116 116) u123 123) 124),(R u124 (R (R Z3099 u116 116) u123 123) 124)⟩⟩,⟨⟨Z384,Z4310,(R Z7611 u64 64),Z384⟩,⟨Z1329,(R Z5207 u87 87),Z1329,Z1329⟩,⟨(R u78 Z2390 78),(R Z6066 u31 31),(R u78 Z2390 78),(R u78 Z2390 78)⟩,⟨Z3376,(R Z7015 u64 64),Z3376,Z3376⟩⟩,⟨⟨(R u78 Z627 78),Z4600,(R (R (R Z7737 u30 30) u31 31) u46 46),(R u78 Z627 78)⟩,⟨(R u65 Z1698 65),Z5358,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2607 u116 116),(R Z6361 u30 30),(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3596,(R Z7160 u47 47),Z3596,Z3596⟩⟩,⟨⟨Z754,(R (R Z4937 u15 15) u91 91),(R (R Z7831 u47 47) u64 64),Z754⟩,⟨Z1925,(R Z5521 u103 103),Z1925,Z1925⟩,⟨(R u53 Z2819 53),(R (R Z6560 u30 30) u47 47),(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3797,(R Z7333 u30 30),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3874,(R Z7384 u46 46),(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R Z4971 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1970,Z5560,Z1970,Z1970⟩,⟨(R u57 Z2914 57),Z6630,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4185 u86 86),(R Z7518 u46 46),(R u65 Z202 65)⟩,⟨(R Z1100 u30 30),(R Z5106 u86 86),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2236 u123 123),Z5817,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3200,(R (R Z6882 u47 47) u64 64),Z3200,Z3200⟩⟩,⟨⟨(R u78 Z467 78),Z4373,(R (R Z7649 u30 30) u47 47),(R u78 Z467 78)⟩,⟨(R Z1418 u60 60),(R Z5256 u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2472,(R Z6162 u116 116),Z2472,Z2472⟩,⟨Z3443,Z7048,Z3443,Z3443⟩⟩,⟨⟨(R u78 Z683 78),Z4669,(R (R Z7772 u31 31) u46 46),(R u78 Z683 78)⟩,⟨Z1782,Z5403,Z1782,Z1782⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z6434 u46 46),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,⟨Z3680,(R Z7223 u46 46),Z3680,Z3680⟩⟩⟩,⟨⟨⟨Z35,Z3942,Z7428,Z35⟩,⟨(R Z915 u86 86),(R (R Z5005 u15 15) u103 103),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R Z2056 u56 56),(R Z5662 u103 103),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2941 121),(R Z6680 u47 47),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4230 u87 87),(R (R Z7561 u46 46) u47 47),(R Z303 u15 15)⟩,⟨(R u57 Z1244 57),(R (R Z5141 u86 86) u103 103),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u124 Z2278 124),Z5856,(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R Z3263 u123 123),(R Z6916 u64 64),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩,⟨⟨Z546,Z4420,(R Z7679 u47 47),Z546⟩,⟨Z1487,(R Z5291 u87 87),Z1487,Z1487⟩,⟨Z2492,(R Z6253 u30 30),Z2492,Z2492⟩,⟨Z3505,(R Z7079 u47 47),Z3505,Z3505⟩⟩,⟨⟨(R u78 Z699 78),Z4730,(R (R (R Z7795 u31 31) u47 47) u64 64),(R u78 Z699 78)⟩,⟨(R u4 Z1828 4),(R Z5453 u91 91),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),(R Z6489 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3721,(R Z7269 u47 47),Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4092 u15 15),(R (R Z7457 u31 31) u46 46),(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,(R Z5040 u15 15),Z970,Z970⟩,⟨(R Z2131 u106 106),Z5697,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u121 Z2979 121),Z6733,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u4 Z352 4),Z4285,(R Z7586 u116 116),(R u4 Z352 4)⟩,⟨(R Z1310 u30 30),(R Z5177 u86 86),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2342,(R Z5990 u30 30),Z2342,Z2342⟩,⟨Z3337,(R Z6978 u46 46),Z3337,Z3337⟩⟩,⟨⟨(R u68 Z586 68),(R Z4524 u103 103),(R Z7715 u47 47),(R u68 Z586 68)⟩,⟨(R (R Z1603 u87 87) u96 96),(R Z5326 u91 91),(R (R Z1603 u87 87) u96 96),(R (R Z1603 u87 87) u96 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6318,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3570,(R Z7132 u30 30),Z3570,Z3570⟩⟩,⟨⟨Z742,(R (R Z4921 u15 15) u87 87),(R (R Z7816 u47 47) u64 64),Z742⟩,⟨(R u53 Z1879 53),(R Z5486 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2761 53),(R (R Z6536 u30 30) u31 31),(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3763,Z7293,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4142 u86 86),(R (R Z7487 u47 47) u64 64),(R u68 Z165 68)⟩,⟨(R u68 Z1013 68),(R (R Z5071 u86 86) u87 87),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2197,(R Z5742 u103 103),Z2197,Z2197⟩,⟨(R u124 (R (R Z3103 u116 116) u123 123) 124),(R (R Z6839 u30 30) u31 31),(R u124 (R (R Z3103 u116 116) u123 123) 124),(R u124 (R (R Z3103 u116 116) u123 123) 124)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4316 u91 91),(R Z7620 u47 47),(R u1 Z395 1)⟩,⟨Z1336,(R (R Z5215 u87 87) u91 91),Z1336,Z1336⟩,⟨Z2430,(R Z6092 u47 47),Z2430,Z2430⟩,⟨Z3385,(R Z7025 u116 116),Z3385,Z3385⟩⟩,⟨⟨(R u78 Z632 78),Z4616,(R (R Z7744 u30 30) u46 46),(R u78 Z632 78)⟩,⟨Z1712,(R Z5366 u103 103),Z1712,Z1712⟩,⟨Z2611,Z6374,Z2611,Z2611⟩,⟨Z3619,(R (R Z7167 u46 46) u47 47),Z3619,Z3619⟩⟩,⟨⟨Z758,(R Z4945 u15 15),(R (R Z7837 u46 46) u47 47),Z758⟩,⟨Z1937,Z5526,Z1937,Z1937⟩,⟨(R u120 (R u117 Z2833 117) 120),(R (R Z6566 u30 30) u64 64),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3803,(R Z7350 u47 47),Z3803,Z3803⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R (R Z7361 u30 30) u64 64),(R u1 Z7 1)⟩,⟨(R u78 Z786 78),(R (R Z4952 u15 15) u91 91),(R (R Z7842 u64 64) u116 116),(R u78 Z786 78)⟩,⟨(R Z1949 u46 46),(R Z5534 u103 103),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u120 Z2895 120),(R Z6582 u31 31),(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨(R u68 Z170 68),(R Z4158 u86 86),Z7495,(R u68 Z170 68)⟩,⟨(R u53 Z1041 53),(R Z5086 u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R Z2212 u47 47),Z5791,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),(R (R Z6853 u31 31) u47 47),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4337 u91 91),(R (R Z7629 u46 46) u64 64),(R u65 Z422 65)⟩,⟨Z1343,(R Z5226 u87 87),Z1343,Z1343⟩,⟨Z2439,Z6118,Z2439,Z2439⟩,⟨Z3413,(R Z7030 u64 64),Z3413,Z3413⟩⟩,⟨⟨Z638,Z4628,(R (R Z7758 u30 30) u64 64),Z638⟩,⟨(R u42 Z1729 42),Z5384,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2635,(R Z6398 u64 64),Z2635,Z2635⟩,⟨Z3639,(R Z7179 u31 31),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3879,(R (R Z7394 u46 46) u64 64),(R u65 Z24 65)⟩,⟨Z864,(R Z4978 u15 15),Z864,Z864⟩,⟨Z1975,Z5567,Z1975,Z1975⟩,⟨(R u57 Z2921 57),(R Z6646 u116 116),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4194 u87 87) u91 91),(R (R Z7529 u30 30) u116 116),(R u65 Z213 65)⟩,⟨(R Z1151 u31 31),(R Z5114 u86 86),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2242,Z5826,Z2242,Z2242⟩,⟨Z3208,(R Z6897 u46 46),Z3208,Z3208⟩⟩,⟨⟨(R Z514 u15 15),Z4388,(R (R Z7659 u31 31) u64 64),(R Z514 u15 15)⟩,⟨Z1464,(R (R Z5262 u87 87) u103 103),Z1464,Z1464⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6193 u30 30),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3470,Z7055,Z3470,Z3470⟩⟩,⟨⟨(R u78 Z688 78),Z4686,(R (R Z7781 u31 31) u64 64),(R u78 Z688 78)⟩,⟨Z1799,(R Z5419 u91 91),Z1799,Z1799⟩,⟨(R u53 Z2726 53),Z6450,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3690,(R Z7235 u47 47),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4052 u15 15) u86 86),Z7437,(R u68 (R u65 Z62 65) 68)⟩,⟨Z924,(R Z5021 u15 15),Z924,Z924⟩,⟨(R u120 Z2076 120),Z5679,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨Z2946,(R (R Z6694 u46 46) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R (R Z332 u87 87) u103 103),(R Z4245 u87 87),Z7567,(R (R Z332 u87 87) u103 103)⟩,⟨(R u57 Z1254 57),(R Z5158 u86 86),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R Z2316 u46 46) u47 47),Z5935,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨(R u120 Z3298 120),Z6940,(R u120 Z3298 120),(R u120 Z3298 120)⟩⟩,⟨⟨(R u4 Z557 4),Z4489,(R (R Z7684 u46 46) u64 64),(R u4 Z557 4)⟩,⟨Z1498,(R Z5301 u87 87),Z1498,Z1498⟩,⟨Z2497,(R Z6278 u46 46),Z2497,Z2497⟩,⟨Z3534,(R Z7091 u46 46),Z3534,Z3534⟩⟩,⟨⟨(R u78 Z704 78),(R (R (R Z4906 u15 15) u86 86) u91 91),(R Z7802 u64 64),(R u78 Z704 78)⟩,⟨(R u4 Z1837 4),(R (R Z5459 u91 91) u103 103),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2745 117),(R Z6494 u30 30),(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3733,(R Z7277 u64 64),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4104 u15 15),(R Z7467 u64 64),(R u4 Z154 4)⟩,⟨(R u4 Z982 4),(R Z5049 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u42 Z2151 42),(R Z5723 u103 103),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 Z3013 57),Z6773,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u68 Z367 68),Z4293,(R (R Z7596 u30 30) u64 64),(R u68 Z367 68)⟩,⟨Z1316,(R Z5186 u86 86),Z1316,Z1316⟩,⟨Z2376,Z6010,Z2376,Z2376⟩,⟨Z3353,(R (R Z6997 u30 30) u46 46),Z3353,Z3353⟩⟩,⟨⟨Z599,(R Z4546 u103 103),(R (R Z7729 u46 46) u64 64),Z599⟩,⟨(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),Z5335,(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1629 u30 30) u31 31) 32) u64 64)⟩,⟨Z2560,(R Z6338 u47 47),Z2560,Z2560⟩,⟨Z3585,(R (R Z7141 u31 31) u46 46),Z3585,Z3585⟩⟩,⟨⟨Z747,(R (R Z4928 u15 15) u87 87),(R Z7824 u47 47),Z747⟩,⟨(R u117 Z1903 117),(R Z5493 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z6546 u30 30),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3783,Z7314,Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3840,(R (R Z7367 u31 31) u47 47),(R u1 Z11 1)⟩,⟨(R u1 Z814 1),(R (R Z4959 u15 15) u91 91),(R (R Z7846 u47 47) u116 116),(R u1 Z814 1)⟩,⟨Z1955,(R Z5541 u103 103),Z1955,Z1955⟩,⟨(R u120 Z2905 120),Z6606,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4166 u86 86),Z7504,(R u68 Z174 68)⟩,⟨(R (R Z1070 u86 86) u87 87),(R (R Z5093 u86 86) u91 91),(R (R Z1070 u86 86) u87 87),(R (R Z1070 u86 86) u87 87)⟩,⟨Z2220,Z5801,Z2220,Z2220⟩,⟨Z3158,(R Z6862 u64 64),Z3158,Z3158⟩⟩,⟨⟨(R u65 Z430 65),(R Z4350 u91 91),(R Z7642 u64 64),(R u65 Z430 65)⟩,⟨(R Z1363 u31 31),(R Z5230 u87 87),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2448 u103 103),(R Z6134 u31 31),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3420,(R (R Z7035 u47 47) u64 64),Z3420,Z3420⟩⟩,⟨⟨Z644,Z4642,(R (R (R Z7763 u30 30) u46 46) u47 47),Z644⟩,⟨(R Z1760 u106 106),Z5391,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R (R Z2661 u116 116) u123 123),(R Z6410 u30 30),(R (R Z2661 u116 116) u123 123),(R (R Z2661 u116 116) u123 123)⟩,⟨Z3645,Z7197,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3883,(R Z7409 u116 116),(R u65 Z28 65)⟩,⟨Z885,(R Z4995 u15 15),Z885,Z885⟩,⟨(R Z2001 u47 47),Z5576,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2928 57),(R Z6662 u47 47),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4206 u87 87),(R (R Z7538 u31 31) u64 64),(R Z249 u14 14)⟩,⟨Z1183,(R Z5131 u86 86),Z1183,Z1183⟩,⟨Z2249,Z5837,Z2249,Z2249⟩,⟨(R (R Z3233 u31 31) u64 64),Z6904,(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨Z526,Z4396,(R Z7669 u46 46),Z526⟩,⟨(R Z1472 u30 30),(R Z5277 u87 87),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2485,Z6214,Z2485,Z2485⟩,⟨Z3485,(R Z7066 u116 116),Z3485,Z3485⟩⟩,⟨⟨(R u78 Z692 78),Z4692,(R (R Z7787 u31 31) u46 46),(R u78 Z692 78)⟩,⟨Z1815,(R Z5429 u91 91),Z1815,Z1815⟩,⟨(R u53 Z2731 53),(R Z6458 u31 31),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3696,(R Z7249 u30 30),Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4064 u15 15) u91 91),(R Z7443 u64 64),Z88⟩,⟨Z940,(R Z5029 u15 15),Z940,Z940⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5686,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z6710 u64 64) u116 116),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4250 u87 87),(R Z7574 u46 46),(R u4 Z339 4)⟩,⟨(R u121 Z1279 121),(R Z5165 u86 86),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2322,Z5966,Z2322,Z2322⟩,⟨(R u124 (R u120 Z3307 120) 124),Z6953,(R u124 (R u120 Z3307 120) 124),(R u124 (R u120 Z3307 120) 124)⟩⟩,⟨⟨(R u4 Z564 4),Z4496,(R (R Z7688 u30 30) u31 31),(R u4 Z564 4)⟩,⟨(R u78 Z1536 78),(R Z5312 u87 87),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2503,Z6294,Z2503,Z2503⟩,⟨Z3540,(R Z7114 u46 46),Z3540,Z3540⟩⟩,⟨⟨Z735,(R (R Z4912 u15 15) u86 86),(R Z7806 u116 116),Z735⟩,⟨(R u68 Z1853 68),(R Z5475 u91 91),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2750 117),(R Z6518 u46 46),(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3739,(R Z7285 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4120 u15 15),(R Z7475 u46 46),(R u4 Z158 4)⟩,⟨(R u4 Z989 4),(R (R Z5059 u86 86) u87 87),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R (R u42 Z2158 42) u46 46),(R Z5727 u103 103),(R (R u42 Z2158 42) u46 46),(R (R u42 Z2158 42) u46 46)⟩,⟨(R u124 Z3091 124),(R Z6789 u46 46),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u68 Z377 68),Z4306,(R (R Z7604 u31 31) u64 64),(R u68 Z377 68)⟩,⟨Z1325,(R Z5202 u87 87),Z1325,Z1325⟩,⟨(R u78 Z2384 78),(R Z6022 u116 116),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3372,(R (R Z7006 u31 31) u47 47),Z3372,Z3372⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4552 u103 103),(R (R Z7734 u30 30) u31 31),(R (R Z623 u14 14) u15 15)⟩,⟨(R u65 Z1689 65),Z5354,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2585,Z6350,Z2585,Z2585⟩,⟨Z3593,(R Z7151 u64 64),Z3593,Z3593⟩⟩,⟨⟨Z751,(R (R Z4932 u15 15) u87 87),(R (R Z7828 u46 46) u116 116),Z751⟩,⟨(R u117 Z1917 117),(R Z5501 u91 91),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2806,(R (R Z6554 u30 30) u46 46),Z2806,Z2806⟩,⟨Z3793,Z7327,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R Z7376 u64 64),(R u1 Z15 1)⟩,⟨Z833,(R Z4967 u15 15),(R (R (R Z7851 u46 46) u64 64) u116 116),Z833⟩,⟨Z1965,Z5557,Z1965,Z1965⟩,⟨(R u120 Z2909 120),(R Z6620 u47 47),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4172 u86 86),(R Z7511 u64 64),(R u1 Z186 1)⟩,⟨(R Z1097 u30 30),(R (R Z5100 u86 86) u91 91),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2228,Z5809,Z2228,Z2228⟩,⟨(R (R (R Z3182 u30 30) u46 46) u64 64),(R Z6877 u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64),(R (R (R Z3182 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R u42 Z450 42),(R Z4364 u91 91),(R Z7646 u30 30),(R u42 Z450 42)⟩,⟨Z1396,(R Z5249 u87 87),Z1396,Z1396⟩,⟨(R Z2452 u103 103),(R Z6154 u46 46),(R Z2452 u103 103),(R Z2452 u103 103)⟩,⟨Z3427,Z7042,Z3427,Z3427⟩⟩,⟨⟨(R u78 Z680 78),Z4652,(R (R (R Z7767 u30 30) u47 47) u64 64),(R u78 Z680 78)⟩,⟨(R Z1764 u106 106),Z5397,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2689 u56 56),Z6426,(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3671,Z7210,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3902 u86 86),(R Z7421 u116 116),(R u65 Z32 65)⟩,⟨(R Z911 u86 86),(R Z5001 u15 15),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨Z2039,(R Z5654 u103 103),Z2039,Z2039⟩,⟨(R u121 Z2933 121),(R Z6670 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z269 78),(R Z4220 u87 87),(R Z7551 u64 64),(R u78 Z269 78)⟩,⟨Z1235,(R Z5137 u86 86),Z1235,Z1235⟩,⟨(R u124 Z2274 124),Z5846,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3247,Z6912,Z3247,Z3247⟩⟩,⟨⟨(R Z543 u91 91),Z4414,(R Z7676 u116 116),(R Z543 u91 91)⟩,⟨Z1478,(R Z5285 u87 87),Z1478,Z1478⟩,⟨Z2489,(R Z6226 u116 116),Z2489,Z2489⟩,⟨Z3498,Z7076,Z3498,Z3498⟩⟩,⟨⟨(R u78 Z696 78),Z4706,(R (R (R Z7792 u31 31) u46 46) u116 116),(R u78 Z696 78)⟩,⟨(R u4 Z1822 4),(R Z5446 u91 91),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u117 Z2737 117),Z6474,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3713,(R (R Z7256 u30 30) u64 64),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4076 u15 15),(R (R Z7450 u30 30) u47 47),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z967 u91 91),(R Z5035 u15 15),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u121 Z2125 121),Z5692,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u124 (R u121 Z2974 121) 124),Z6725,(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩,⟨⟨(R u4 Z346 4),Z4277,(R Z7579 u31 31),(R u4 Z346 4)⟩,⟨Z1296,(R Z5171 u86 86),Z1296,Z1296⟩,⟨Z2328,Z5982,Z2328,Z2328⟩,⟨Z3323,(R Z6970 u64 64),Z3323,Z3323⟩⟩,⟨⟨(R u68 Z580 68),Z4512,(R (R Z7702 u31 31) u47 47),(R u68 Z580 68)⟩,⟨(R (R (R Z1600 u87 87) u91 91) u96 96),(R Z5321 u91 91),(R (R (R Z1600 u87 87) u91 91) u96 96),(R (R (R Z1600 u87 87) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6309 u30 30),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3566,Z7123,Z3566,Z3566⟩⟩,⟨⟨Z739,(R (R Z4916 u15 15) u86 86),(R (R Z7812 u46 46) u47 47),Z739⟩,⟨(R Z1865 u116 116),(R Z5481 u91 91),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u53 Z2758 53),(R Z6530 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3759,(R (R Z7289 u46 46) u64 64),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4134 u86 86),(R (R Z7483 u46 46) u47 47),(R u68 Z162 68)⟩,⟨(R u68 Z1004 68),(R (R Z5065 u86 86) u87 87),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u42 Z2162 42) u46 46),(R Z5736 u103 103),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u124 (R (R Z3100 u116 116) u123 123) 124),Z6823,(R u124 (R (R Z3100 u116 116) u123 123) 124),(R u124 (R (R Z3100 u116 116) u123 123) 124)⟩⟩,⟨⟨Z387,Z4311,(R Z7615 u47 47),Z387⟩,⟨Z1330,(R (R Z5210 u87 87) u91 91),Z1330,Z1330⟩,⟨(R u78 Z2394 78),Z6070,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3380,(R Z7021 u64 64),Z3380,Z3380⟩⟩,⟨⟨(R u78 Z628 78),Z4604,(R (R (R Z7738 u30 30) u31 31) u47 47),(R u78 Z628 78)⟩,⟨(R u65 Z1700 65),Z5361,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2608 u116 116),(R Z6362 u30 30),(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3613,(R Z7162 u64 64),Z3613,Z3613⟩⟩,⟨⟨Z755,(R Z4940 u15 15),(R (R Z7832 u64 64) u116 116),Z755⟩,⟨Z1928,Z5523,Z1928,Z1928⟩,⟨(R u53 Z2820 53),(R (R Z6561 u30 30) u116 116),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3799,Z7337,Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3875,(R Z7387 u64 64),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R Z4972 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1971,Z5561,Z1971,Z1971⟩,⟨(R u57 Z2916 57),Z6634,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4186 u86 86),(R Z7521 u64 64),(R u65 Z206 65)⟩,⟨(R Z1101 u30 30),(R Z5107 u86 86),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R Z2238 u123 123),Z5818,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3204,Z6884,Z3204,Z3204⟩⟩,⟨⟨(R u78 Z472 78),Z4375,(R (R Z7650 u30 30) u116 116),(R u78 Z472 78)⟩,⟨(R u124 Z1435 124),(R Z5257 u87 87),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6174,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3445,(R Z7051 u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u78 Z684 78),Z4672,(R (R Z7773 u31 31) u47 47),(R u78 Z684 78)⟩,⟨Z1787,Z5407,Z1787,Z1787⟩,⟨(R u53 Z2721 53),(R Z6438 u47 47),(R u53 Z2721 53),(R u53 Z2721 53)⟩,⟨Z3683,(R Z7224 u47 47),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3966,(R Z7430 u46 46),(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z916 u86 86),(R (R Z5006 u15 15) u103 103),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u120 Z2068 120),Z5672,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2942 121),(R Z6682 u116 116),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z309,(R Z4232 u87 87),(R (R Z7562 u46 46) u116 116),Z309⟩,⟨(R u57 Z1245 57),(R (R Z5142 u86 86) u103 103),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u124 Z2285 124),Z5862,(R u124 Z2285 124),(R u124 Z2285 124)⟩,⟨(R u124 Z3291 124),(R Z6930 u116 116),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4477,(R Z7680 u116 116),(R u4 Z548 4)⟩,⟨Z1490,(R Z5292 u87 87),Z1490,Z1490⟩,⟨Z2493,(R Z6254 u30 30),Z2493,Z2493⟩,⟨Z3527,(R Z7081 u64 64),Z3527,Z3527⟩⟩,⟨⟨(R u78 Z700 78),Z4731,(R (R (R Z7796 u31 31) u64 64) u116 116),(R u78 Z700 78)⟩,⟨(R u4 Z1831 4),(R (R Z5455 u91 91) u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R Z6490 u64 64),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3722,(R Z7270 u116 116),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4096 u15 15),(R (R Z7458 u31 31) u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),(R Z5041 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u42 Z2138 42),Z5700,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u121 Z2981 121),Z6734,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R u4 Z353 4),Z4287,(R Z7587 u64 64),(R u4 Z353 4)⟩,⟨(R Z1311 u30 30),(R Z5178 u86 86),(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2344,(R Z5994 u31 31),Z2344,Z2344⟩,⟨Z3339,(R Z6981 u64 64),Z3339,Z3339⟩⟩,⟨⟨(R u68 Z587 68),(R Z4528 u103 103),(R Z7717 u64 64),(R u68 Z587 68)⟩,⟨(R (R (R Z1604 u87 87) u91 91) u96 96),Z5328,(R (R (R Z1604 u87 87) u91 91) u96 96),(R (R (R Z1604 u87 87) u91 91) u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6322,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3574,(R (R Z7133 u30 30) u46 46),Z3574,Z3574⟩⟩,⟨⟨Z743,(R (R (R Z4922 u15 15) u87 87) u91 91),Z7818,Z743⟩,⟨(R u53 Z1881 53),(R Z5487 u91 91),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2762 53),(R Z6537 u30 30),(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3775,Z7300,Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4144 u86 86),Z7489,(R u68 Z166 68)⟩,⟨Z1023,(R (R Z5072 u86 86) u87 87),Z1023,Z1023⟩,⟨Z2198,(R Z5745 u103 103),Z2198,Z2198⟩,⟨(R u57 (R u53 Z3110 53) 57),(R (R Z6844 u30 30) u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4322 u91 91),(R Z7622 u64 64),(R u1 Z398 1)⟩,⟨Z1337,(R (R Z5220 u87 87) u91 91),Z1337,Z1337⟩,⟨Z2431,(R Z6098 u64 64),Z2431,Z2431⟩,⟨Z3386,(R Z7026 u64 64),Z3386,Z3386⟩⟩,⟨⟨(R u78 Z633 78),Z4617,(R (R Z7747 u30 30) u64 64),(R u78 Z633 78)⟩,⟨(R u42 Z1717 42),(R Z5367 u103 103),(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2613,Z6378,Z2613,Z2613⟩,⟨Z3620,(R (R Z7168 u46 46) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u32 Z777 32),(R Z4946 u15 15),(R (R Z7838 u46 46) u116 116),(R u32 Z777 32)⟩,⟨Z1940,Z5527,Z1940,Z1940⟩,⟨(R u120 (R u117 Z2834 117) 120),(R (R Z6567 u30 30) u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3806,(R (R Z7353 u30 30) u31 31),Z3806,Z3806⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3835,(R Z7363 u31 31),(R u1 Z8 1)⟩,⟨(R u78 Z788 78),(R (R Z4954 u15 15) u91 91),(R (R Z7843 u46 46) u47 47),(R u78 Z788 78)⟩,⟨(R Z1950 u46 46),(R Z5535 u103 103),(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u120 Z2899 120),(R (R Z6592 u31 31) u47 47),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u68 Z171 68),(R Z4160 u86 86),(R Z7499 u116 116),(R u68 Z171 68)⟩,⟨(R u53 Z1043 53),(R Z5087 u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2216,Z5794,Z2216,Z2216⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z6854 u31 31) u116 116),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4340 u91 91),(R (R Z7631 u47 47) u64 64),(R u65 Z424 65)⟩,⟨Z1344,(R Z5227 u87 87),Z1344,Z1344⟩,⟨Z2440,Z6122,Z2440,Z2440⟩,⟨Z3415,(R (R Z7031 u46 46) u47 47),Z3415,Z3415⟩⟩,⟨⟨Z639,Z4629,(R (R Z7759 u30 30) u46 46),Z639⟩,⟨Z1735,Z5388,Z1735,Z1735⟩,⟨Z2639,Z6402,Z2639,Z2639⟩,⟨Z3641,(R Z7187 u64 64),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3880,(R (R Z7396 u47 47) u64 64),(R u65 Z25 65)⟩,⟨Z865,(R (R Z4991 u15 15) u103 103),Z865,Z865⟩,⟨Z1976,Z5570,Z1976,Z1976⟩,⟨(R u57 Z2922 57),(R Z6650 u64 64),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4196 u87 87) u91 91),(R (R Z7530 u30 30) u64 64),(R u65 Z214 65)⟩,⟨(R Z1153 u31 31),(R (R Z5127 u86 86) u103 103),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u42 Z2243 42),Z5827,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3209,(R Z6898 u47 47),Z3209,Z3209⟩⟩,⟨⟨(R Z515 u15 15),Z4389,(R Z7663 u46 46),(R Z515 u15 15)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z5263 u87 87) u103 103),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨Z2481,(R Z6194 u30 30),Z2481,Z2481⟩,⟨Z3471,Z7056,Z3471,Z3471⟩⟩,⟨⟨(R u78 Z689 78),Z4688,(R (R Z7783 u31 31) u46 46),(R u78 Z689 78)⟩,⟨Z1805,(R (R Z5420 u91 91) u103 103),Z1805,Z1805⟩,⟨(R u53 Z2727 53),(R Z6453 u30 30),(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3691,(R Z7237 u64 64),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4056 u15 15) u87 87),Z7438,(R u68 (R u65 Z63 65) 68)⟩,⟨Z928,(R Z5023 u15 15),Z928,Z928⟩,⟨(R Z2078 u103 103),Z5680,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u57 Z2951 57),(R (R Z6698 u46 46) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R (R Z333 u87 87) u103 103),(R Z4246 u87 87),(R Z7568 u30 30),(R (R Z333 u87 87) u103 103)⟩,⟨(R u121 Z1268 121),(R Z5159 u86 86),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2318 u46 46) u47 47),Z5954,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨(R u124 (R u120 Z3301 120) 124),(R Z6942 u46 46),(R u124 (R u120 Z3301 120) 124),(R u124 (R u120 Z3301 120) 124)⟩⟩,⟨⟨(R u4 Z560 4),Z4490,(R (R Z7685 u47 47) u116 116),(R u4 Z560 4)⟩,⟨Z1499,(R Z5302 u87 87),Z1499,Z1499⟩,⟨Z2498,(R Z6282 u47 47),Z2498,Z2498⟩,⟨Z3536,(R Z7103 u46 46),Z3536,Z3536⟩⟩,⟨⟨Z732,(R (R Z4907 u15 15) u86 86),Z7803,Z732⟩,⟨(R u4 Z1838 4),(R (R Z5462 u91 91) u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2747 117),(R Z6498 u31 31),(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3735,(R Z7279 u46 46),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4114 u15 15),(R Z7470 u46 46),(R u4 Z155 4)⟩,⟨(R u4 Z984 4),(R Z5056 u15 15),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u42 Z2152 42),(R Z5724 u103 103),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u57 Z3014 57),(R Z6776 u47 47),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4294,(R Z7597 u31 31),(R u68 Z371 68)⟩,⟨Z1317,(R Z5192 u86 86),Z1317,Z1317⟩,⟨(R u78 Z2378 78),(R Z6014 u46 46),(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨Z3355,(R (R Z6998 u30 30) u47 47),Z3355,Z3355⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4548 u103 103),(R (R Z7731 u47 47) u64 64),(R (R Z620 u14 14) u15 15)⟩,⟨(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),Z5338,(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64),(R (R u32 (R (R Z1630 u30 30) u31 31) 32) u64 64)⟩,⟨Z2576,(R Z6340 u47 47),Z2576,Z2576⟩,⟨Z3586,(R (R Z7142 u31 31) u47 47),Z3586,Z3586⟩⟩,⟨⟨Z748,(R (R Z4929 u15 15) u87 87),(R Z7825 u116 116),Z748⟩,⟨(R u117 Z1905 117),(R Z5494 u91 91),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2784 117),(R Z6549 u30 30),(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3786,Z7315,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R (R Z7368 u31 31) u116 116),(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R (R Z4960 u15 15) u91 91),(R (R Z7847 u47 47) u64 64),(R u1 Z817 1)⟩,⟨Z1959,Z5552,Z1959,Z1959⟩,⟨(R u120 (R Z2906 u116 116) 120),Z6610,(R u120 (R Z2906 u116 116) 120),(R u120 (R Z2906 u116 116) 120)⟩⟩,⟨⟨Z175,(R Z4167 u86 86),Z7507,Z175⟩,⟨Z1082,(R (R Z5094 u86 86) u91 91),Z1082,Z1082⟩,⟨Z2222,Z5802,Z2222,Z2222⟩,⟨(R (R Z3179 u46 46) u64 64),Z6864,(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4352 u91 91),(R (R Z7643 u30 30) u31 31),(R u65 Z431 65)⟩,⟨(R Z1364 u31 31),(R Z5233 u87 87),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2449 u103 103),Z6138,(R Z2449 u103 103),(R Z2449 u103 103)⟩,⟨Z3422,(R (R Z7036 u64 64) u116 116),Z3422,Z3422⟩⟩,⟨⟨Z645,Z4644,(R (R (R Z7764 u30 30) u46 46) u116 116),Z645⟩,⟨Z1761,Z5392,Z1761,Z1761⟩,⟨(R (R Z2663 u116 116) u123 123),(R Z6414 u31 31),(R (R Z2663 u116 116) u123 123),(R (R Z2663 u116 116) u123 123)⟩,⟨Z3647,(R Z7198 u46 46),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3884,(R Z7410 u64 64),(R u65 Z29 65)⟩,⟨Z888,(R Z4996 u15 15),Z888,Z888⟩,⟨Z2030,Z5579,Z2030,Z2030⟩,⟨(R u57 Z2929 57),(R Z6664 u47 47),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4210 u87 87) u103 103),(R Z7542 u46 46),(R Z250 u14 14)⟩,⟨(R u32 Z1184 32),(R Z5132 u86 86),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u42 Z2253 42),Z5838,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R (R (R Z3234 u31 31) u47 47) u64 64),(R Z6907 u30 30),(R (R (R Z3234 u31 31) u47 47) u64 64),(R (R (R Z3234 u31 31) u47 47) u64 64)⟩⟩,⟨⟨Z532,Z4398,(R Z7672 u64 64),Z532⟩,⟨Z1474,(R Z5278 u87 87),Z1474,Z1474⟩,⟨Z2486,(R Z6218 u46 46),Z2486,Z2486⟩,⟨Z3489,(R Z7067 u64 64),Z3489,Z3489⟩⟩,⟨⟨(R u78 Z693 78),Z4701,(R (R Z7788 u31 31) u47 47),(R u78 Z693 78)⟩,⟨(R Z1816 u103 103),(R Z5430 u91 91),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨(R u53 Z2732 53),Z6462,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3707,(R Z7252 u30 30),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4068 u15 15),(R (R Z7444 u30 30) u31 31),(R u4 (R u1 Z89 1) 4)⟩,⟨Z941,(R Z5030 u15 15),Z941,Z941⟩,⟨(R u57 Z2095 57),Z5687,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2955 57),Z6716,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4252 u87 87),(R Z7575 u47 47),(R u4 Z340 4)⟩,⟨(R u121 Z1280 121),(R Z5166 u86 86),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2323,Z5970,Z2323,Z2323⟩,⟨Z3317,(R Z6958 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u4 Z566 4),Z4508,(R (R Z7694 u30 30) u47 47),(R u4 Z566 4)⟩,⟨(R u78 Z1545 78),(R Z5318 u91 91),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2504,Z6298,Z2504,Z2504⟩,⟨Z3550,(R Z7117 u64 64),Z3550,Z3550⟩⟩,⟨⟨Z736,(R (R Z4913 u15 15) u86 86),(R Z7807 u64 64),Z736⟩,⟨(R u68 Z1857 68),(R Z5476 u91 91),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2751 117),(R Z6522 u47 47),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3741,(R Z7286 u64 64),Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4122 u86 86) u87 87),(R Z7478 u64 64),(R u68 Z159 68)⟩,⟨(R u4 Z990 4),(R (R Z5061 u86 86) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R (R u42 Z2159 42) u46 46),(R Z5730 u103 103),(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u124 Z3094 124),(R Z6792 u64 64),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u68 Z378 68),Z4308,Z7605,(R u68 Z378 68)⟩,⟨Z1326,(R Z5203 u87 87),Z1326,Z1326⟩,⟨Z2388,Z6054,Z2388,Z2388⟩,⟨Z3373,(R (R Z7008 u31 31) u64 64),Z3373,Z3373⟩⟩,⟨⟨(R Z624 u14 14),Z4592,(R (R Z7735 u30 30) u31 31),(R Z624 u14 14)⟩,⟨(R u65 Z1692 65),Z5355,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2605,Z6354,Z2605,Z2605⟩,⟨Z3594,(R Z7155 u47 47),Z3594,Z3594⟩⟩,⟨⟨Z752,(R (R Z4935 u15 15) u87 87),(R (R Z7829 u46 46) u64 64),Z752⟩,⟨(R Z1919 u103 103),(R Z5502 u91 91),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u53 Z2817 53),(R (R Z6557 u30 30) u47 47),(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3794,(R Z7328 u46 46),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,Z7378,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R (R Z4968 u15 15) u103 103),(R (R (R Z7852 u47 47) u64 64) u116 116),(R u65 Z840 65)⟩,⟨Z1966,Z5558,Z1966,Z1966⟩,⟨(R u120 (R Z2910 u116 116) 120),(R Z6622 u116 116),(R u120 (R Z2910 u116 116) 120),(R u120 (R Z2910 u116 116) 120)⟩⟩,⟨⟨(R u1 Z187 1),(R Z4181 u86 86),(R Z7512 u30 30),(R u1 Z187 1)⟩,⟨(R Z1098 u30 30),(R (R Z5101 u86 86) u91 91),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2230,Z5810,Z2230,Z2230⟩,⟨(R (R Z3183 u30 30) u46 46),(R (R Z6880 u46 46) u64 64),(R (R Z3183 u30 30) u46 46),(R (R Z3183 u30 30) u46 46)⟩⟩,⟨⟨(R u42 Z456 42),(R Z4366 u91 91),(R Z7647 u30 30),(R u42 Z456 42)⟩,⟨(R u32 Z1399 32),(R Z5251 u87 87),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R Z2453 u103 103),(R Z6158 u47 47),(R Z2453 u103 103),(R Z2453 u103 103)⟩,⟨Z3430,(R Z7043 u30 30),Z3430,Z3430⟩⟩,⟨⟨(R u78 Z681 78),Z4656,(R (R (R Z7768 u30 30) u64 64) u116 116),(R u78 Z681 78)⟩,⟨Z1765,Z5401,Z1765,Z1765⟩,⟨(R Z2690 u60 60),Z6430,(R Z2690 u60 60),(R Z2690 u60 60)⟩,⟨Z3675,(R Z7212 u47 47),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z3914 u91 91),(R Z7422 u64 64),(R u65 Z33 65)⟩,⟨(R Z913 u86 86),(R (R Z5003 u15 15) u103 103),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2053 u56 56),(R Z5655 u103 103),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u121 Z2934 121),(R Z6674 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4221 u87 87),(R Z7553 u46 46),(R Z277 u86 86)⟩,⟨(R u57 Z1239 57),(R (R Z5139 u86 86) u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2275,Z5852,Z2275,Z2275⟩,⟨(R Z3258 u123 123),(R Z6913 u46 46),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩,⟨⟨(R Z544 u91 91),Z4416,(R Z7677 u64 64),(R Z544 u91 91)⟩,⟨Z1479,(R Z5286 u87 87),Z1479,Z1479⟩,⟨Z2490,Z6238,Z2490,Z2490⟩,⟨Z3501,Z7077,Z3501,Z3501⟩⟩,⟨⟨(R u78 Z697 78),Z4708,(R (R (R Z7793 u31 31) u46 46) u64 64),(R u78 Z697 78)⟩,⟨(R u4 Z1825 4),(R Z5448 u91 91),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2738 117),(R Z6478 u46 46),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3716,(R (R Z7261 u31 31) u46 46),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z4080 u15 15) u103 103),(R (R Z7451 u30 30) u116 116),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R Z968 u87 87) u91 91),(R Z5036 u15 15),(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u121 Z2126 121),Z5693,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6728 u47 47),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩,⟨⟨(R u4 Z347 4),Z4281,Z7580,(R u4 Z347 4)⟩,⟨Z1302,(R Z5173 u86 86),Z1302,Z1302⟩,⟨Z2332,Z5986,Z2332,Z2332⟩,⟨Z3331,(R Z6972 u30 30),Z3331,Z3331⟩⟩,⟨⟨(R u68 Z581 68),(R Z4517 u103 103),(R (R Z7704 u31 31) u64 64),(R u68 Z581 68)⟩,⟨(R (R (R Z1601 u87 87) u91 91) u96 96),(R Z5322 u91 91),(R (R (R Z1601 u87 87) u91 91) u96 96),(R (R (R Z1601 u87 87) u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6310 u30 30),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3568,(R Z7124 u46 46),Z3568,Z3568⟩⟩,⟨⟨Z740,(R (R Z4919 u15 15) u86 86),(R (R Z7813 u46 46) u116 116),Z740⟩,⟨Z1871,(R Z5482 u91 91),Z1871,Z1871⟩,⟨(R u53 Z2759 53),(R (R Z6533 u30 30) u31 31),(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3761,(R (R Z7290 u47 47) u116 116),Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4136 u86 86),(R (R Z7484 u46 46) u116 116),(R u68 Z163 68)⟩,⟨(R u68 Z1008 68),(R (R Z5066 u86 86) u87 87),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2189,(R Z5737 u103 103),Z2189,Z2189⟩,⟨(R u124 (R Z3101 u123 123) 124),(R Z6825 u46 46),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R u1 Z389 1),Z4312,(R Z7617 u64 64),(R u1 Z389 1)⟩,⟨Z1331,(R (R (R Z5211 u87 87) u91 91) u103 103),Z1331,Z1331⟩,⟨(R Z2395 u106 106),Z6078,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3382,(R Z7023 u46 46),Z3382,Z3382⟩⟩,⟨⟨(R u78 Z629 78),Z4613,(R (R (R Z7739 u30 30) u31 31) u116 116),(R u78 Z629 78)⟩,⟨(R u65 Z1703 65),Z5362,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2609 u116 116),(R Z6366 u31 31),(R Z2609 u116 116),(R Z2609 u116 116)⟩,⟨Z3614,(R Z7164 u47 47),Z3614,Z3614⟩⟩,⟨⟨Z756,(R Z4943 u15 15),(R Z7834 u47 47),Z756⟩,⟨Z1931,Z5524,Z1931,Z1931⟩,⟨(R u53 Z2821 53),(R (R Z6562 u30 30) u116 116),(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3800,(R Z7341 u116 116),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3876,(R Z7390 u116 116),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R Z4973 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1972,Z5564,Z1972,Z1972⟩,⟨(R u57 Z2917 57),(R Z6638 u46 46),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4187 u86 86),(R (R Z7522 u30 30) u31 31),(R u65 Z207 65)⟩,⟨(R Z1102 u30 30),(R Z5108 u86 86),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2239 u123 123),Z5821,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3205,Z6885,Z3205,Z3205⟩⟩,⟨⟨(R u78 Z478 78),Z4376,(R (R Z7651 u30 30) u64 64),(R u78 Z478 78)⟩,⟨(R u124 Z1436 124),(R (R Z5259 u87 87) u103 103),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z6178,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3446,(R Z7052 u64 64),Z3446,Z3446⟩⟩,⟨⟨(R u78 Z685 78),Z4674,(R (R Z7775 u31 31) u64 64),(R u78 Z685 78)⟩,⟨Z1788,Z5410,Z1788,Z1788⟩,⟨(R u53 Z2722 53),(R Z6440 u47 47),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3684,(R Z7226 u64 64),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3970,(R Z7431 u47 47),(R u4 (R u1 Z37 1) 4)⟩,⟨Z917,(R (R Z5007 u15 15) u103 103),Z917,Z917⟩,⟨(R u120 Z2070 120),Z5674,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2943 121),(R Z6686 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z328 u87 87),(R Z4233 u87 87),(R (R Z7563 u46 46) u64 64),(R Z328 u87 87)⟩,⟨(R u57 Z1248 57),(R (R Z5146 u86 86) u103 103),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u124 Z2287 124),Z5868,(R u124 Z2287 124),(R u124 Z2287 124)⟩,⟨(R u120 Z3292 120),(R Z6931 u64 64),(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩,⟨⟨(R u4 Z551 4),Z4480,(R Z7681 u64 64),(R u4 Z551 4)⟩,⟨Z1495,(R Z5293 u87 87),Z1495,Z1495⟩,⟨Z2494,Z6262,Z2494,Z2494⟩,⟨Z3528,Z7083,Z3528,Z3528⟩⟩,⟨⟨(R u78 Z701 78),Z4732,Z7797,(R u78 Z701 78)⟩,⟨(R u4 Z1833 4),(R (R Z5456 u91 91) u103 103),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),(R Z6491 u64 64),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3727,Z7273,Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4098 u15 15),(R (R Z7460 u31 31) u64 64),(R u4 Z145 4)⟩,⟨(R u4 Z976 4),(R Z5042 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u42 Z2140 42),Z5707,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z3010 57),Z6740,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4290,(R (R Z7588 u30 30) u31 31),(R u68 Z361 68)⟩,⟨Z1312,(R Z5181 u86 86),Z1312,Z1312⟩,⟨Z2345,Z5998,Z2345,Z2345⟩,⟨Z3341,Z6986,Z3341,Z3341⟩⟩,⟨⟨(R u68 Z589 68),(R Z4532 u103 103),(R Z7719 u46 46),(R u68 Z589 68)⟩,⟨(R (R Z1605 u87 87) u91 91),(R Z5329 u103 103),(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6326,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3575,(R (R Z7134 u30 30) u47 47),Z3575,Z3575⟩⟩,⟨⟨Z744,(R (R Z4923 u15 15) u87 87),(R Z7821 u116 116),Z744⟩,⟨(R u53 Z1885 53),(R Z5488 u91 91),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2763 53),(R Z6538 u30 30),(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3778,Z7302,Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4146 u86 86) u103 103),Z7490,(R u68 Z167 68)⟩,⟨(R u53 Z1027 53),(R Z5076 u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2209,(R Z5746 u103 103),Z2209,Z2209⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z6845 u30 30) u47 47),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4324 u91 91),(R Z7623 u46 46),(R u65 Z415 65)⟩,⟨Z1338,(R (R Z5221 u87 87) u91 91),Z1338,Z1338⟩,⟨Z2433,(R Z6100 u64 64),Z2433,Z2433⟩,⟨Z3388,(R Z7027 u46 46),Z3388,Z3388⟩⟩,⟨⟨(R u78 Z634 78),Z4620,(R (R Z7753 u30 30) u64 64),(R u78 Z634 78)⟩,⟨(R u42 Z1720 42),(R Z5371 u103 103),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2623,Z6382,Z2623,Z2623⟩,⟨Z3632,(R (R Z7169 u46 46) u64 64),Z3632,Z3632⟩⟩,⟨⟨(R u32 Z778 32),(R Z4947 u15 15),(R (R Z7839 u46 46) u64 64),(R u32 Z778 32)⟩,⟨(R Z1945 u46 46),Z5530,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2843 117),(R (R Z6568 u30 30) u64 64),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3808,(R Z7354 u30 30),Z3808,Z3808⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3837,(R Z7365 u31 31),(R u1 Z9 1)⟩,⟨(R u78 Z799 78),(R (R (R Z4955 u15 15) u91 91) u103 103),(R (R Z7844 u46 46) u116 116),(R u78 Z799 78)⟩,⟨Z1952,(R Z5537 u103 103),Z1952,Z1952⟩,⟨(R u120 Z2900 120),(R (R Z6594 u31 31) u116 116),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4161 u86 86),(R Z7500 u64 64),(R u68 Z172 68)⟩,⟨(R u117 Z1067 117),(R (R Z5090 u86 86) u91 91),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2217,Z5795,Z2217,Z2217⟩,⟨(R u121 (R u117 Z3148 117) 121),(R (R Z6855 u31 31) u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4344 u91 91),(R Z7633 u30 30),(R u65 Z427 65)⟩,⟨Z1349,(R Z5228 u87 87),Z1349,Z1349⟩,⟨Z2443,(R Z6129 u30 30),Z2443,Z2443⟩,⟨Z3417,(R (R Z7033 u46 46) u64 64),Z3417,Z3417⟩⟩,⟨⟨Z640,Z4632,(R (R Z7760 u30 30) u47 47),Z640⟩,⟨Z1744,Z5389,Z1744,Z1744⟩,⟨Z2658,Z6406,Z2658,Z2658⟩,⟨Z3642,Z7188,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3881,Z7398,(R u65 Z26 65)⟩,⟨Z879,(R Z4993 u15 15),Z879,Z879⟩,⟨Z1984,Z5571,Z1984,Z1984⟩,⟨(R u57 Z2926 57),Z6654,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z225,(R Z4198 u87 87),(R (R Z7535 u31 31) u46 46),Z225⟩,⟨(R Z1154 u31 31),(R Z5129 u86 86),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u42 Z2244 42),Z5830,(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨Z3211,(R Z6900 u64 64),Z3211,Z3211⟩⟩,⟨⟨Z517,Z4392,(R Z7666 u64 64),Z517⟩,⟨(R (R Z1470 u30 30) u31 31),(R (R Z5266 u87 87) u103 103),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨Z2482,Z6202,Z2482,Z2482⟩,⟨Z3472,Z7057,Z3472,Z3472⟩⟩,⟨⟨(R u78 Z690 78),Z4690,(R (R Z7784 u31 31) u47 47),(R u78 Z690 78)⟩,⟨(R Z1813 u103 103),(R Z5425 u91 91),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u53 Z2728 53),(R Z6454 u30 30),(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3692,(R Z7247 u64 64),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4058 u15 15),Z7439,(R u68 (R u65 Z64 65) 68)⟩,⟨Z935,(R Z5027 u15 15),Z935,Z935⟩,⟨Z2083,Z5681,Z2083,Z2083⟩,⟨(R u57 (R u42 Z2952 42) 57),(R (R Z6704 u47 47) u116 116),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z334,(R Z4247 u87 87),Z7571,Z334⟩,⟨(R u121 Z1270 121),(R Z5163 u86 86),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2319 u46 46) u47 47),Z5958,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨(R u124 Z3302 124),(R Z6944 u116 116),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩,⟨⟨(R u4 Z561 4),Z4491,(R (R Z7686 u47 47) u64 64),(R u4 Z561 4)⟩,⟨(R u78 Z1532 78),(R Z5305 u87 87),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2499,(R Z6284 u47 47),Z2499,Z2499⟩,⟨Z3538,(R Z7106 u64 64),Z3538,Z3538⟩⟩,⟨⟨Z733,(R (R Z4909 u15 15) u86 86),(R Z7804 u46 46),Z733⟩,⟨(R u68 Z1848 68),(R (R Z5463 u91 91) u103 103),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2748 117),Z6502,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3737,(R Z7280 u47 47),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4116 u15 15),(R Z7471 u47 47),(R u4 Z156 4)⟩,⟨(R u4 Z986 4),(R (R Z5057 u86 86) u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u42 Z2156 42),(R Z5725 u103 103),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u57 Z3015 57),Z6781,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4296,(R (R Z7601 u31 31) u46 46),(R u68 Z372 68)⟩,⟨Z1319,(R (R Z5193 u87 87) u91 91),Z1319,Z1319⟩,⟨Z2382,(R Z6018 u47 47),Z2382,Z2382⟩,⟨Z3357,(R (R Z7000 u30 30) u64 64),Z3357,Z3357⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4549 u103 103),(R (R Z7732 u64 64) u116 116),(R (R Z621 u14 14) u15 15)⟩,⟨Z1659,Z5339,Z1659,Z1659⟩,⟨Z2581,(R Z6342 u116 116),Z2581,Z2581⟩,⟨Z3589,(R (R Z7144 u31 31) u64 64),Z3589,Z3589⟩⟩,⟨⟨Z749,(R (R Z4930 u15 15) u87 87),(R Z7826 u64 64),Z749⟩,⟨(R u117 Z1907 117),(R Z5497 u91 91),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2785 117),(R Z6550 u30 30),(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3787,(R Z7317 u47 47),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R (R Z7369 u31 31) u64 64),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R (R Z4964 u15 15) u91 91),(R (R (R Z7849 u46 46) u47 47) u116 116),(R u1 Z823 1)⟩,⟨Z1961,Z5553,Z1961,Z1961⟩,⟨(R u120 (R Z2907 u116 116) 120),(R Z6614 u46 46),(R u120 (R Z2907 u116 116) 120),(R u120 (R Z2907 u116 116) 120)⟩⟩,⟨⟨(R u1 Z176 1),(R Z4169 u86 86),(R Z7508 u46 46),(R u1 Z176 1)⟩,⟨Z1088,(R (R Z5095 u86 86) u91 91),Z1088,Z1088⟩,⟨Z2224,Z5805,Z2224,Z2224⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z6868 u64 64),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z436,(R Z4361 u91 91),(R Z7644 u30 30),Z436⟩,⟨Z1394,(R Z5234 u87 87),Z1394,Z1394⟩,⟨Z2450,Z6146,Z2450,Z2450⟩,⟨Z3424,Z7038,Z3424,Z3424⟩⟩,⟨⟨Z651,Z4648,(R (R (R Z7765 u30 30) u46 46) u64 64),Z651⟩,⟨(R Z1762 u106 106),Z5395,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2665 u123 123),Z6418,(R Z2665 u123 123),(R Z2665 u123 123)⟩,⟨Z3649,(R Z7200 u116 116),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3885,(R Z7419 u46 46),(R u65 Z30 65)⟩,⟨Z899,(R Z4997 u15 15),Z899,Z899⟩,⟨Z2032,Z5580,Z2032,Z2032⟩,⟨(R u121 Z2931 121),(R Z6666 u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R Z254 u14 14),(R (R Z4212 u87 87) u103 103),(R Z7545 u64 64),(R Z254 u14 14)⟩,⟨(R Z1205 u56 56),(R Z5133 u86 86),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u42 Z2255 42),Z5842,(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨(R (R (R Z3235 u31 31) u47 47) u64 64),Z6909,(R (R (R Z3235 u31 31) u47 47) u64 64),(R (R (R Z3235 u31 31) u47 47) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),Z4400,(R Z7674 u46 46),(R Z540 u91 91)⟩,⟨Z1475,(R Z5283 u87 87),Z1475,Z1475⟩,⟨Z2487,(R Z6222 u47 47),Z2487,Z2487⟩,⟨Z3491,Z7071,Z3491,Z3491⟩⟩,⟨⟨(R u78 Z694 78),Z4702,(R (R Z7790 u31 31) u64 64),(R u78 Z694 78)⟩,⟨(R Z1817 u103 103),(R (R Z5443 u91 91) u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u53 Z2735 53),Z6466,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3710,(R (R Z7253 u30 30) u46 46),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4073 u15 15),(R Z7448 u30 30),(R u4 (R u1 Z90 1) 4)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5031 u15 15),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R u121 Z2121 121),Z5688,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z6719,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4256 u91 91),(R Z7576 u116 116),(R u4 Z341 4)⟩,⟨(R Z1282 u91 91),(R Z5167 u86 86),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2325,Z5974,Z2325,Z2325⟩,⟨Z3319,Z6964,Z3319,Z3319⟩⟩,⟨⟨(R u68 Z574 68),Z4509,(R (R Z7695 u30 30) u116 116),(R u68 Z574 68)⟩,⟨(R (R Z1548 u86 86) u96 96),(R Z5319 u91 91),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2505,Z6302,Z2505,Z2505⟩,⟨Z3563,Z7120,Z3563,Z3563⟩⟩,⟨⟨Z737,(R (R Z4914 u15 15) u86 86),(R Z7810 u116 116),Z737⟩,⟨(R u68 Z1859 68),(R Z5479 u91 91),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2752 117),(R Z6524 u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3756,(R (R Z7287 u46 46) u47 47),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4126 u86 86),(R Z7479 u46 46),(R u68 Z160 68)⟩,⟨(R u68 Z999 68),(R (R (R Z5062 u86 86) u87 87) u103 103),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u42 Z2160 42),(R Z5731 u103 103),(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u124 Z3097 124),Z6798,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u68 Z379 68),Z4309,(R Z7608 u46 46),(R u68 Z379 68)⟩,⟨Z1328,(R Z5206 u87 87),Z1328,Z1328⟩,⟨(R u78 Z2389 78),(R Z6061 u30 30),(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3375,(R Z7013 u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u78 Z626 78),Z4596,(R (R Z7736 u30 30) u31 31),(R u78 Z626 78)⟩,⟨(R u65 Z1694 65),Z5356,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2606,Z6358,Z2606,Z2606⟩,⟨Z3595,(R Z7159 u46 46),Z3595,Z3595⟩⟩,⟨⟨Z753,(R (R Z4936 u15 15) u87 87),(R (R Z7830 u47 47) u116 116),Z753⟩,⟨Z1924,(R Z5508 u91 91),Z1924,Z1924⟩,⟨(R u53 Z2818 53),(R (R Z6558 u30 30) u47 47),(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3795,(R Z7330 u116 116),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3873,(R Z7382 u64 64),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R Z4970 u15 15),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1968,Z5559,Z1968,Z1968⟩,⟨(R u120 (R Z2911 u116 116) 120),(R Z6626 u64 64),(R u120 (R Z2911 u116 116) 120),(R u120 (R Z2911 u116 116) 120)⟩⟩,⟨⟨(R u1 Z193 1),(R Z4182 u86 86),Z7515,(R u1 Z193 1)⟩,⟨Z1099,(R Z5103 u86 86),Z1099,Z1099⟩,⟨Z2233,Z5816,Z2233,Z2233⟩,⟨(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R Z6881 u47 47) u116 116),(R (R (R Z3184 u30 30) u46 46) u64 64),(R (R (R Z3184 u30 30) u46 46) u64 64)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4368 u91 91),(R (R Z7648 u30 30) u46 46),(R Z461 u14 14)⟩,⟨(R u32 Z1406 32),(R Z5252 u87 87),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2454,(R Z6160 u47 47),Z2454,Z2454⟩,⟨Z3441,(R Z7044 u31 31),Z3441,Z3441⟩⟩,⟨⟨(R u78 Z682 78),Z4668,(R Z7769 u31 31),(R u78 Z682 78)⟩,⟨Z1770,Z5402,Z1770,Z1770⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z6433 u46 46),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,⟨Z3677,Z7220,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3938,(R Z7424 u30 30),(R u65 Z34 65)⟩,⟨Z914,(R (R Z5004 u15 15) u103 103),Z914,Z914⟩,⟨(R Z2055 u56 56),(R Z5661 u103 103),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u121 Z2939 121),(R Z6678 u47 47),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4224 u87 87),(R Z7556 u64 64),(R Z302 u15 15)⟩,⟨(R u57 Z1242 57),(R (R Z5140 u86 86) u103 103),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u124 Z2276 124),Z5855,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R Z3259 u123 123),(R Z6914 u47 47),(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨(R Z545 u91 91),Z4418,(R Z7678 u46 46),(R Z545 u91 91)⟩,⟨Z1485,(R Z5290 u87 87),Z1485,Z1485⟩,⟨Z2491,Z6246,Z2491,Z2491⟩,⟨Z3503,(R Z7078 u46 46),Z3503,Z3503⟩⟩,⟨⟨(R u78 Z698 78),Z4729,(R (R (R Z7794 u31 31) u47 47) u116 116),(R u78 Z698 78)⟩,⟨(R u4 Z1827 4),(R Z5452 u91 91),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2739 117),(R Z6482 u47 47),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3719,(R (R Z7264 u31 31) u64 64),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4088 u15 15),(R (R Z7452 u30 30) u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5037 u15 15),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u121 Z2128 121),Z5696,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2977 121),(R Z6730 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z351 4),Z4284,(R Z7585 u47 47),(R u4 Z351 4)⟩,⟨Z1304,(R Z5176 u86 86),Z1304,Z1304⟩,⟨Z2334,(R Z5989 u30 30),Z2334,Z2334⟩,⟨Z3335,Z6976,Z3335,Z3335⟩⟩,⟨⟨(R u68 Z583 68),(R Z4520 u103 103),(R Z7711 u64 64),(R u68 Z583 68)⟩,⟨(R (R Z1602 u91 91) u96 96),(R Z5325 u91 91),(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6314 u31 31),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3569,(R (R Z7128 u30 30) u31 31),Z3569,Z3569⟩⟩,⟨⟨Z741,(R (R Z4920 u15 15) u86 86),(R (R Z7814 u46 46) u64 64),Z741⟩,⟨(R u53 Z1874 53),(R Z5483 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2760 53),(R (R Z6534 u30 30) u31 31),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3762,(R (R Z7291 u47 47) u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4141 u86 86),(R (R Z7485 u46 46) u64 64),(R u68 Z164 68)⟩,⟨(R u68 Z1010 68),(R (R Z5067 u86 86) u87 87),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2193,(R Z5741 u103 103),Z2193,Z2193⟩,⟨(R u124 (R (R Z3102 u116 116) u123 123) 124),(R Z6828 u64 64),(R u124 (R (R Z3102 u116 116) u123 123) 124),(R u124 (R (R Z3102 u116 116) u123 123) 124)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4314 u91 91),(R Z7619 u46 46),(R u1 Z392 1)⟩,⟨Z1335,(R (R Z5214 u87 87) u91 91),Z1335,Z1335⟩,⟨Z2428,(R Z6086 u46 46),Z2428,Z2428⟩,⟨Z3384,(R Z7024 u47 47),Z3384,Z3384⟩⟩,⟨⟨(R u78 Z631 78),Z4614,(R (R (R Z7740 u30 30) u31 31) u64 64),(R u78 Z631 78)⟩,⟨Z1706,(R Z5365 u103 103),Z1706,Z1706⟩,⟨(R Z2610 u116 116),Z6370,(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3615,(R Z7166 u64 64),Z3615,Z3615⟩⟩,⟨⟨Z757,(R Z4944 u15 15),(R Z7835 u116 116),Z757⟩,⟨Z1936,Z5525,Z1936,Z1936⟩,⟨(R u53 Z2822 53),(R (R Z6565 u30 30) u64 64),(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3801,(R Z7342 u64 64),Z3801,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3877,(R Z7391 u64 64),(R u65 Z22 65)⟩,⟨(R u65 Z854 65),(R Z4974 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1973,Z5565,Z1973,Z1973⟩,⟨(R u57 Z2918 57),(R Z6642 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4188 u86 86),(R (R Z7527 u30 30) u46 46),(R u65 Z208 65)⟩,⟨Z1135,(R Z5109 u86 86),Z1135,Z1135⟩,⟨(R Z2240 u123 123),Z5822,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨Z3206,Z6890,Z3206,Z3206⟩⟩,⟨⟨(R Z490 u106 106),(R Z4380 u103 103),(R (R Z7656 u31 31) u46 46),(R Z490 u106 106)⟩,⟨(R (R Z1441 u91 91) u96 96),(R (R Z5260 u87 87) u103 103),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z6182,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,⟨Z3447,Z7053,Z3447,Z3447⟩⟩,⟨⟨(R u78 Z686 78),Z4676,(R (R Z7778 u31 31) u46 46),(R u78 Z686 78)⟩,⟨Z1789,Z5411,Z1789,Z1789⟩,⟨(R u53 Z2724 53),(R Z6442 u116 116),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3686,(R Z7228 u30 30),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4049 u15 15) u86 86),(R Z7432 u116 116),(R u4 (R u1 Z38 1) 4)⟩,⟨Z919,(R (R Z5010 u15 15) u103 103),Z919,Z919⟩,⟨(R u120 Z2072 120),Z5675,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u121 Z2944 121),(R (R Z6690 u46 46) u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z329 u103 103),(R Z4234 u87 87),(R (R Z7564 u47 47) u116 116),(R Z329 u103 103)⟩,⟨(R u57 Z1250 57),(R (R Z5147 u86 86) u103 103),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2290 u106 106),(R Z5914 u30 30),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u124 (R u120 Z3295 120) 124),Z6934,(R u124 (R u120 Z3295 120) 124),(R u124 (R u120 Z3295 120) 124)⟩⟩,⟨⟨(R u4 Z554 4),Z4484,(R (R Z7682 u46 46) u47 47),(R u4 Z554 4)⟩,⟨Z1496,(R Z5296 u87 87),Z1496,Z1496⟩,⟨Z2495,Z6270,Z2495,Z2495⟩,⟨Z3530,(R Z7085 u30 30),Z3530,Z3530⟩⟩,⟨⟨(R u78 Z702 78),(R (R (R Z4904 u15 15) u86 86) u87 87),(R Z7800 u47 47),(R u78 Z702 78)⟩,⟨(R u4 Z1834 4),(R (R Z5457 u91 91) u103 103),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2743 117),(R Z6492 u64 64),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3729,(R Z7274 u46 46),Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4100 u15 15),Z7463,(R u4 Z149 4)⟩,⟨(R u4 Z978 4),(R Z5045 u15 15),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u42 Z2145 42),(R Z5718 u103 103),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z3011 57),Z6742,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z365 68),Z4291,(R (R Z7593 u30 30) u46 46),(R u68 Z365 68)⟩,⟨(R Z1313 u30 30),(R Z5182 u86 86),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2346,Z6002,Z2346,Z2346⟩,⟨Z3351,(R Z6991 u64 64),Z3351,Z3351⟩⟩,⟨⟨(R u68 Z590 68),(R Z4536 u103 103),(R (R Z7727 u46 46) u47 47),(R u68 Z590 68)⟩,⟨(R u32 Z1623 32),Z5332,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6330,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3577,(R (R Z7135 u30 30) u116 116),Z3577,Z3577⟩⟩,⟨⟨Z745,(R (R Z4925 u15 15) u87 87),(R Z7822 u64 64),Z745⟩,⟨(R u53 Z1888 53),(R Z5489 u91 91),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6541 u30 30),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3780,(R Z7305 u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4148 u86 86) u103 103),(R Z7492 u31 31),(R u68 Z168 68)⟩,⟨(R u53 Z1032 53),(R Z5079 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z2210 u47 47),(R Z5752 u103 103),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z6847 u30 30) u64 64),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4328 u91 91) u103 103),(R Z7625 u116 116),(R u65 Z418 65)⟩,⟨Z1339,(R Z5223 u87 87),Z1339,Z1339⟩,⟨Z2434,Z6110,Z2434,Z2434⟩,⟨Z3390,(R Z7028 u47 47),Z3390,Z3390⟩⟩,⟨⟨(R u78 Z635 78),Z4624,(R (R Z7755 u30 30) u46 46),(R u78 Z635 78)⟩,⟨(R u42 Z1723 42),(R Z5372 u103 103),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2633,(R Z6386 u46 46),Z2633,Z2633⟩,⟨Z3633,(R (R Z7171 u47 47) u64 64),Z3633,Z3633⟩⟩,⟨⟨(R (R Z780 u14 14) u15 15),(R Z4950 u15 15),(R (R Z7840 u47 47) u116 116),(R (R Z780 u14 14) u15 15)⟩,⟨(R Z1946 u46 46),Z5531,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R u120 Z2893 120),(R Z6570 u31 31),(R u120 Z2893 120),(R u120 Z2893 120)⟩,⟨Z3823,(R (R Z7359 u30 30) u47 47),Z3823,Z3823⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34238 ok34238)
