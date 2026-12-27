import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s32049 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3375457) (lf 155653) (lf 155653)) (node (lf 7046766631) (lf 117660227125306) (lf 7046766631) (lf 7046766631)) (node (lf 14698504331) (lf 1144026463994839116) (lf 14698504331) (lf 14698504331)) (node (lf 8523735143) (lf 1153018271965249562) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476770955) (lf 12214255621) (lf 11476770955) (lf 11476770955)) (node (lf 1080961229026295952) (lf 9297978763947629002798) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 5973368853) (lf 1022425976460066828) (lf 5973368853) (lf 5973368853)) (node (lf 8121131061) (lf 1153049059096592422) (lf 8121131061) (lf 8121131061))) (node (node (lf 3691175955) (lf 1080962875541815348) (lf 3691175955) (lf 3691175955)) (node (lf 3825655849) (lf 963869284357554228) (lf 3825655849) (lf 3825655849)) (node (lf 69825364451415) (lf 1859774) (lf 69825364451415) (lf 69825364451415)) (node (lf 14093884496544902529118) (lf 12617236540) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6375612439) (lf 1080987064797626464) (lf 6375612439) (lf 6375612439)) (node (lf 13356277955) (lf 9298194941127789690934) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642341) (lf 9530228750) (lf 66528037642341) (lf 66528037642341)) (lf 3309875))) (node (node (node (lf 1597579) (lf 3309929) (lf 1597579) (lf 1597579)) (node (lf 15637881001) (lf 138552156323916) (lf 15637881001) (lf 15637881001)) (node (lf 14027415751) (lf 1035945570093285462) (lf 14027415751) (lf 14027415751)) (node (lf 62129454063665) (lf 6789194540624220913696) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 9961448974183116652550) (lf 14630469639) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12550856883) (lf 8855401021365870575662) (lf 12550856883) (lf 12550856883)) (node (lf 103367511405016791359471638) (lf 1022431474689376278) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8523800679) (lf 1044939578966605872) (lf 8523800679) (lf 8523800679))) (node (node (lf 5972893717) (lf 100064484589622) (lf 5972893717) (lf 5972893717)) (node (lf 1531963) (lf 8855473082258443518004) (lf 1531963) (lf 1531963)) (node (lf 123709622460577) (lf 140752723837016) (lf 123709622460577) (lf 123709622460577)) (node (lf 1157564759124345056) (lf 13154107460) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 15100813457) (lf 1144040757645852677) (lf 15100813457) (lf 15100813457)) (node (lf 8412634141899923931268) (lf 8855401027962940342330) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 8855486620552901755048) (lf 8560117993903508357140) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506491))) (node (node (node (lf 188423) (lf 3252619) (lf 188423) (lf 188423)) (node (lf 25841409253391) (lf 139652607492186) (lf 25841409253391) (lf 25841409253391)) (node (lf 12396716473473078722576) (lf 9298194960918998990938) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 9445818464107210014928) (lf 1153024869437767712) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 9731956877) (lf 16912449541) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447589) (lf 1026916380605972526) (lf 103916265447589) (lf 103916265447589)) (node (lf 6510288969) (lf 1022435873407041568) (lf 6510288969) (lf 6510288969)) (node (lf 13872496543863466164280) (lf 7969840217733447778360) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6107127827) (lf 1144016568860000314) (lf 6107127827) (lf 6107127827)) (node (lf 9224227823600260169882) (lf 7896125297933001785398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 107598678076773038304280644) (lf 140746884366348) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326217) (lf 17181769832) (lf 3326217) (lf 3326217))) (node (node (lf 10773348921001831055364) (lf 119858445107246) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4899528773) (lf 9371972912422530613306) (lf 4899528773) (lf 4899528773)) (node (lf 109412288176133264657432618) (lf 87970996813846) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3260743))) (node (node (node (lf 1253509) (lf 3539325) (lf 1253509) (lf 1253509)) (node (lf 105015105872015) (lf 16107110512) (lf 105015105872015) (lf 105015105872015)) (node (lf 132506252353681) (lf 9371981942711529554020) (lf 132506252353681) (lf 132506252353681)) (node (lf 2056437) (lf 855780697229885476) (lf 2056437) (lf 2056437))) (node (node (lf 12013707411) (lf 1026916381478387758) (lf 12013707411) (lf 12013707411)) (node (lf 11437512781245968695334) (lf 9297978767246163886132) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 12765696389844703002650) (lf 1022420481854636088) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1711436586065690684) (lf 1153040264211398712) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 12684845205) (lf 1035945571099918422) (lf 12684845205) (lf 12684845205)) (node (lf 105015844192430) (lf 8412697182392592056374) (lf 105015844192430) (lf 105015844192430)) (node (lf 108203214782563847118798886) (lf 87970459942926) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3408159)) (node (node (lf 88859811084653856798556166) (lf 131953475846196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15638012101) (lf 8412724216084984234060) (lf 15638012101) (lf 15638012101)) (node (lf 8389533805) (lf 1153035863883120662) (lf 8389533805) (lf 8389533805)) (lf 3359063)))) (node (node (node (node (lf 548883) (lf 3490145) (lf 548883) (lf 548883)) (node (lf 3825606697) (lf 126456320278586) (lf 3825606697) (lf 3825606697)) (node (lf 12249124497688531386436) (lf 8855419057754612645974) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 17114734831) (lf 12751945754) (lf 17114734831) (lf 17114734831))) (node (node (lf 13624270987) (lf 12482723845) (lf 13624270987) (lf 13624270987)) (node (lf 3959857203) (lf 837765196256067630) (lf 3959857203) (lf 3959857203)) (node (lf 1531287650886631444) (lf 1044959917515800588) (lf 1531287650886631444) (lf 1531287650886631444)) (node (lf 958565) (lf 101166881374256) (lf 958565) (lf 958565))) (node (node (lf 118209782145171) (lf 1144013270325116980) (lf 118209782145171) (lf 118209782145171)) (node (lf 8120639541) (lf 8486484157588052852788) (lf 8120639541) (lf 8120639541)) (node (lf 12913288357932669026390) (lf 1022425980218163268) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 1153061709118619886) (lf 13154893892) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 6375563279) (lf 1135030260326170720) (lf 6375563279) (lf 6375563279)) (node (lf 14161633475) (lf 1135007169977974838) (lf 14161633475) (lf 14161633475)) (node (lf 66527500738601) (lf 855766402504769556) (lf 66527500738601) (lf 66527500738601)) (lf 3473717))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3154468875) (lf 125358687682646) (lf 3154468875) (lf 3154468875)) (node (lf 130855844004038) (lf 9298239994716249522262) (lf 130855844004038) (lf 130855844004038)) (node (lf 13577312604388730732592) (lf 1153018272367902752) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 11745222795) (lf 15033491552) (lf 11745222795) (lf 11745222795)) (node (lf 12550824083) (lf 8265123225404600696878) (lf 12550824083) (lf 12550824083)) (node (lf 135804116066455) (lf 1044959918186889238) (lf 135804116066455) (lf 135804116066455)) (node (lf 7986667575) (lf 114361021104176) (lf 7986667575) (lf 7986667575))) (node (node (lf 10268893333) (lf 1135007169977434119) (lf 10268893333) (lf 10268893333)) (node (lf 11585104750433446281242) (lf 1135006070466347060) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 123709555343520) (lf 2097251) (lf 123709555343520) (lf 123709555343520)) (node (lf 3227907) (lf 140750776680518) (lf 3227907) (lf 3227907))) (node (node (lf 3422855203) (lf 1135039056419192944) (lf 3422855203) (lf 3422855203)) (node (lf 1630279) (lf 8265123232001670463546) (lf 1630279) (lf 1630279)) (node (lf 909421) (lf 9932881940) (lf 909421) (lf 909421)) (lf 3375425))) (node (node (node (lf 1237127) (lf 3449251) (lf 1237127) (lf 1237127)) (node (lf 11142328842871013425166) (lf 15033368672) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 16174948557) (lf 1135026961187274842) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464106941382832) (lf 114359947362336) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 11879456909) (lf 17046683653) (lf 11879456909) (lf 11879456909)) (node (lf 134702591025301) (lf 9371981913024715604014) (lf 134702591025301) (lf 134702591025301)) (node (lf 8120901657) (lf 1022408385884373028) (lf 8120901657) (lf 8120901657)) (node (lf 1024123) (lf 882809992917844024) (lf 1024123) (lf 1024123))) (node (node (lf 12550627475) (lf 1080976068271767557) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860085) (lf 8855355989767643299894) (lf 68723570860085) (lf 68723570860085)) (node (lf 134705812644037) (lf 6936651389728249266190) (lf 134705812644037) (lf 134705812644037)) (lf 3260685)) (node (node (lf 125906229436579) (lf 131953073193006) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416069) (lf 9372026955618059157562) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 91269531746326) (lf 1941675) (lf 1941675)) (lf 3457357))) (node (node (node (lf 1384593) (lf 3441023) (lf 1384593) (lf 1384593)) (node (lf 1450033) (lf 17046683768) (lf 1450033) (lf 1450033)) (node (lf 745555) (lf 9298240003512342544486) (lf 745555) (lf 745555)) (node (lf 2023651) (lf 1153022670682914852) (lf 2023651) (lf 2023651))) (node (node (lf 14161207443) (lf 95665565057031) (lf 14161207443) (lf 14161207443)) (node (lf 105015777091751) (lf 8264979113515059462196) (lf 105015777091751) (lf 105015777091751)) (node (lf 120410684874907) (lf 972878682836893752) (lf 120410684874907) (lf 120410684874907)) (node (lf 141304224653501) (lf 140749837156408) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12684894349) (lf 1008926172358901850) (lf 12684894349) (lf 12684894349)) (node (lf 4094107697) (lf 9298140897932261146678) (lf 4094107697) (lf 4094107697)) (node (lf 9076870068535266394310) (lf 792711606051405838) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195173)) (node (node (lf 100617059360931) (lf 102266795671606) (lf 100617059360931) (lf 100617059360931)) (node (lf 1663051) (lf 8486529206778466173004) (lf 1663051) (lf 1663051)) (node (lf 8389501005) (lf 17181098006) (lf 8389501005) (lf 8389501005)) (lf 3539287)))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 1204357) (lf 1204357)) (node (lf 11879653543) (lf 139650460008506) (lf 11879653543) (lf 11879653543)) (node (lf 114912724082829) (lf 8855446079352376918102) (lf 114912724082829) (lf 114912724082829)) (node (lf 1958119) (lf 17181130778) (lf 1958119) (lf 1958119))) (node (node (lf 1206973497100812292) (lf 13691297868) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 3691405331) (lf 8265060175009817395246) (lf 3691405331) (lf 3691405331)) (node (lf 1761367) (lf 1022399588717477908) (lf 1761367) (lf 1761367)) (node (lf 16980549813) (lf 855787295105056816) (lf 16980549813) (lf 16980549813))) (node (node (lf 963870385950048390) (lf 963870384741597238) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974313) (lf 9371927873127721943092) (lf 101717107974313) (lf 101717107974313)) (node (lf 53332689952801) (lf 1044959921408114758) (lf 53332689952801) (lf 53332689952801)) (node (lf 1148555360443678910) (lf 140751985426520) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1288081172622131214) (lf 1035953267547095140) (lf 1288081172622131214) (lf 1288081172622131214)) (node (lf 6778560579) (lf 8412634134196832010298) (lf 6778560579) (lf 6778560579)) (node (lf 108807751488355205487591464) (lf 6493992585651732906004) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3424567))) (node (node (node (lf 303109) (lf 3457393) (lf 303109) (lf 303109)) (node (lf 11745452195) (lf 138552827412566) (lf 11745452195) (lf 11745452195)) (node (lf 130855843971214) (lf 8412724223781565628506) (lf 130855843971214) (lf 130855843971214)) (node (lf 141303419347177) (lf 7969822190140798730272) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 2214731791) (lf 15436128358) (lf 2214731791) (lf 2214731791)) (node (lf 29140480991253) (lf 9298140893534214635566) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076770979996205891734) (lf 15234973722) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781975) (lf 11811930160) (lf 16577781975) (lf 16577781975))) (node (node (lf 10805780629) (lf 963872583764852794) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559979) (lf 7896044233139708969014) (lf 105016045559979) (lf 105016045559979)) (node (lf 843875) (lf 6051198665889813790732) (lf 843875) (lf 843875)) (node (lf 3514795) (lf 13959413840) (lf 3514795) (lf 3514795))) (node (node (lf 11476967587) (lf 138547391594616) (lf 11476967587) (lf 11476967587)) (node (lf 98531217821732469624815622) (lf 9298140900131284402234) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 892971) (lf 6789095455934860443670) (lf 892971) (lf 892971)) (lf 3506497))) (node (node (node (lf 335889) (lf 3187075) (lf 335889) (lf 335889)) (node (lf 105015240155303) (lf 131956697071716) (lf 105015240155303) (lf 105015240155303)) (node (lf 15101206673) (lf 8855464099248444571744) (lf 15101206673) (lf 15101206673)) (node (lf 958515) (lf 8560262115688654241824) (lf 958515) (lf 958515))) (node (node (lf 14027202705) (lf 810743599364210734) (lf 14027202705) (lf 14027202705)) (node (lf 9002857885867424759956) (lf 1135002771931463726) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123159866687688) (lf 1022424878693253158) (lf 123159866687688) (lf 123159866687688)) (node (lf 2072827) (lf 7969876246530466807864) (lf 2072827) (lf 2072827))) (node (node (lf 14698373275) (lf 1135019265209892940) (lf 14698373275) (lf 14698373275)) (node (lf 139100906021045) (lf 8043744286519220420662) (lf 139100906021045) (lf 139100906021045)) (node (lf 9003074085041039229092) (lf 1153003977508569102) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3195157)) (node (node (lf 8412526037914533249156) (lf 100067638165556) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7047094345) (lf 9298122895628379537484) (lf 7047094345) (lf 7047094345)) (node (lf 1859787) (lf 1153018271696814102) (lf 1859787) (lf 1859787)) (lf 3260753))) (node (node (node (lf 1646761) (lf 1089543) (lf 1646761) (lf 1646761)) (node (lf 7583703081) (lf 8043591159733843034158) (lf 7583703081) (lf 7583703081)) (node (lf 6107586627) (lf 9372081028500401651824) (lf 6107586627) (lf 6107586627)) (node (lf 1859795) (lf 6789194543922755797030) (lf 1859795) (lf 1859795))) (node (node (lf 1220629) (lf 837768495663366196) (lf 1220629) (lf 1220629)) (node (lf 105015642742935) (lf 9371783757939645825076) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126020317460381850) (lf 140749837197368) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606975676) (lf 140750240579644) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 103364831690900) (lf 1080983766396960858) (lf 103364831690900) (lf 103364831690900)) (node (lf 175925887434800) (lf 8855446061760190873654) (lf 175925887434800) (lf 175925887434800)) (node (lf 1908841) (lf 8560117990604973473806) (lf 1908841) (lf 1908841)) (lf 3211559)) (node (node (lf 6715398561535624495238) (lf 123157516910646) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1679563) (lf 8855473095452583051340) (lf 1679563) (lf 1679563)) (node (lf 16980484325) (lf 6789122479731647971354) (lf 16980484325) (lf 16980484325)) (lf 3391835)))) (node (node (node (node (lf 1204359) (lf 3539301) (lf 1204359) (lf 1204359)) (node (lf 12416524453) (lf 125358016593996) (lf 12416524453) (lf 12416524453)) (node (lf 8707800064226900869260) (lf 8855464093750886432854) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1958063) (lf 6789140497428692369440) (lf 1958063) (lf 1958063))) (node (node (lf 13758505101) (lf 14362386518) (lf 13758505101) (lf 13758505101)) (node (lf 12282405043) (lf 9371864819434403758126) (lf 12282405043) (lf 12282405043)) (node (lf 52232641470487) (lf 15234924564) (lf 52232641470487) (lf 52232641470487)) (node (lf 8523817079) (lf 1153024870511509552) (lf 8523817079) (lf 8523817079))) (node (node (lf 3825410071) (lf 1026920779524898870) (lf 3825410071) (lf 3825410071)) (node (lf 101717040857240) (lf 9371954894725486215220) (lf 101717040857240) (lf 101717040857240)) (node (lf 1585320401457250336) (lf 140752723771472) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 141304224686305) (lf 1153030369411907652) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 270353) (lf 1144039658604183652) (lf 270353) (lf 270353)) (node (lf 97926681079912863791333380) (lf 9371864826031473524794) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388489) (lf 6936768486617095995412) (lf 132506789388489) (lf 132506789388489)) (lf 3359035))) (node (node (node (lf 1351813) (lf 3391859) (lf 1351813) (lf 1351813)) (node (lf 12550758539) (lf 126458467762266) (lf 12550758539) (lf 12550758539)) (node (lf 62127843418129) (lf 8486529214475047567450) (lf 62127843418129) (lf 62127843418129)) (node (lf 132507057660081) (lf 1153022670414479392) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 5435957261) (lf 983045) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 9298167915131978907694) (lf 33538661720085) (lf 33538661720085)) (node (lf 6510288983) (lf 1022418281220735008) (lf 6510288983) (lf 6510288983)) (node (lf 66528440295481) (lf 1153049059767681072) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 14563942553) (lf 102263507845178) (lf 14563942553) (lf 14563942553)) (node (lf 9224227824150620029098) (lf 8486340043499488362550) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1859779) (lf 6789194529629104635916) (lf 1859779) (lf 1859779)) (node (lf 3211529) (lf 127557845188696) (lf 3211529) (lf 3211529))) (node (node (lf 1351717) (lf 100067235512366) (lf 1351717) (lf 1351717)) (node (lf 15503777987) (lf 1008908579166224442) (lf 15503777987) (lf 15503777987)) (node (lf 811083) (lf 6789122477532624715798) (lf 811083) (lf 811083)) (lf 3195205))) (node (node (node (lf 1253511) (lf 3416479) (lf 1253511) (lf 1253511)) (node (lf 131403519221903) (lf 131956831289446) (lf 131403519221903) (lf 131403519221903)) (node (lf 132506252353741) (lf 1080987063925211232) (lf 132506252353741) (lf 132506252353741)) (node (lf 811059) (lf 140748226543648) (lf 811059) (lf 811059))) (node (node (lf 3422724115) (lf 918829990421299246) (lf 3422724115) (lf 3422724115)) (node (lf 1499191) (lf 8264961099116549947444) (lf 1499191) (lf 1499191)) (node (lf 1008925627905540248) (lf 104465416609840) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2072701) (lf 7969930289725995352120) (lf 2072701) (lf 2072701))) (node (node (lf 10805797013) (lf 981902375571374166) (lf 10805797013) (lf 10805797013)) (node (lf 105015911309487) (lf 963870383869182006) (lf 105015911309487) (lf 105015911309487)) (node (lf 1892455) (lf 6493974567954688507918) (lf 1892455) (lf 1892455)) (lf 3162391)) (node (node (lf 30239724199971) (lf 119858847760436) (lf 30239724199971) (lf 30239724199971)) (node (lf 14564270279) (lf 8855419052257054507084) (lf 14564270279) (lf 14564270279)) (node (lf 1663147) (lf 855787293360226326) (lf 1663147) (lf 1663147)) (lf 3424597))) (node (node (node (lf 2885787659) (lf 11678048302) (lf 2885787659) (lf 2885787659)) (node (lf 132503030849681) (lf 8264961095818015064110) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698569923) (lf 1022401787203895308) (lf 14698569923) (lf 14698569923)) (node (lf 2007157) (lf 101166210285606) (lf 2007157) (lf 2007157))) (node (node (lf 12147957909) (lf 1008905281503756340) (lf 12147957909) (lf 12147957909)) (node (lf 9076653868811560468630) (lf 9298077846437966217268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338139) (lf 140752723607612) (lf 6510338139) (lf 6510338139)) (node (lf 14093884496544902529118) (lf 114361826410556) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2214813719) (lf 1135026961187028999) (lf 2214813719) (lf 2214813719)) (node (lf 1441184869865881632) (lf 8486529194683838267446) (lf 1441184869865881632) (lf 1441184869865881632)) (node (lf 66528037642343) (lf 846754801579950094) (lf 66528037642343) (lf 66528037642343)) (lf 3244337)) (node (node (lf 8486322024707295297670) (lf 12214796342) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1663171) (lf 1080976068808933452) (lf 1663171) (lf 1663171)) (node (lf 1957999) (lf 6789194537325686030362) (lf 1957999) (lf 1957999)) (lf 3539291))))) (node (node (node (node (node (lf 548869) (lf 3408225) (lf 548869) (lf 548869)) (node (lf 3288670245) (lf 119859250413626) (lf 3288670245) (lf 3288670245)) (node (lf 1679437) (lf 9372081008709192351820) (lf 1679437) (lf 1679437)) (node (lf 7449927727) (lf 855785094605373466) (lf 7449927727) (lf 7449927727))) (node (node (lf 13624254603) (lf 12214902838) (lf 13624254603) (lf 13624254603)) (node (lf 131953274978448) (lf 8043618181331607306286) (lf 131953274978448) (lf 131953274978448)) (node (lf 5570600981) (lf 1022431474018287628) (lf 5570600981) (lf 5570600981)) (node (lf 8389566565) (lf 6936804530807277813808) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838921751) (lf 98964972961844) (lf 5838921751) (lf 5838921751)) (node (lf 3825655833) (lf 9371909858729212428340) (lf 3825655833) (lf 3825655833)) (node (lf 6376087639) (lf 15235268702) (lf 6376087639) (lf 6376087639)) (node (lf 141304358953151) (lf 127555966140476) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 6375612431) (lf 1080987064931844192) (lf 6375612431) (lf 6375612431)) (node (lf 13624713411) (lf 9371981917422762115126) (lf 13624713411) (lf 13624713411)) (node (lf 62129454227529) (lf 17181032462) (lf 62129454227529) (lf 62129454227529)) (lf 3375413))) (node (node (node (lf 1335443) (lf 3359083) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 139651667968076) (lf 1400875) (lf 1400875)) (node (lf 14027415695) (lf 9298194958719975735382) (lf 14027415695) (lf 14027415695)) (node (lf 13577312605488510992464) (lf 855780696961450016) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 96216999387275) (lf 15033171973) (lf 96216999387275) (lf 96216999387275)) (node (lf 12282388643) (lf 963865985822670894) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748119) (lf 972859989528608790) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800663) (lf 140750240481328) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825475609) (lf 100063611633671) (lf 3825475609) (lf 3825475609)) (node (lf 33539064487963) (lf 1035926878395613236) (lf 33539064487963) (lf 33539064487963)) (node (lf 141302345441441) (lf 1859678) (lf 141302345441441) (lf 141302345441441)) (node (lf 141304291786976) (lf 127556503011396) (lf 141304291786976) (lf 141304291786976))) (node (node (lf 123156108083344) (lf 1144040758115811430) (lf 123156108083344) (lf 123156108083344)) (node (lf 1026930679425286276) (lf 963872582892437562) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1049465172316979368) (lf 1153022669609173012) (lf 1049465172316979368) (lf 1049465172316979368)) (lf 3522875))) (node (node (node (lf 319495) (lf 3375481) (lf 319495) (lf 319495)) (node (lf 11142328842871013457958) (lf 125359358771296) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 101553901350691461164236816) (lf 9371981937213971415130) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 9445818464107210014896) (lf 12751994912) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10805715087) (lf 16912523388) (lf 10805715087) (lf 10805715087)) (node (lf 103916265447573) (lf 9371972905825460846638) (lf 103916265447573) (lf 103916265447573)) (node (lf 8120967257) (lf 15235022880) (lf 8120967257) (lf 8120967257)) (node (lf 13872496543863466033208) (lf 103366441533496) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 3959644171) (lf 1144016568994218042) (lf 3959644171) (lf 3959644171)) (node (lf 1548349) (lf 8043699250522946633782) (lf 1548349) (lf 1548349)) (node (lf 107598678076773038304280612) (lf 855765302590472206) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3178765) (lf 140753058463838) (lf 3178765) (lf 3178765))) (node (node (lf 10773348927599102173188) (lf 123156980039726) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 5436416071) (lf 9298194943326812946490) (lf 5436416071) (lf 5436416071)) (node (lf 1958125) (lf 720658410059857942) (lf 1958125) (lf 1958125)) (lf 3293511))) (node (node (node (lf 1384581) (lf 3359103) (lf 1384581) (lf 1384581)) (node (lf 8781505959783715651750) (lf 138554572243056) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8855446076609772716176) (lf 9372026978707803340900) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007267) (lf 96768029491236) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 1035923580733145134) (lf 14161191059) (lf 14161191059)) (node (lf 11437512781245968695318) (lf 9371765743541136310324) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 12765696389844702937114) (lf 104465953480760) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 14020088513050675347516) (lf 12348801080) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684845197) (lf 117656670634070) (lf 12684845197) (lf 12684845197)) (node (lf 139650796044470) (lf 8486484158687564480566) (lf 139650796044470) (lf 139650796044470)) (node (lf 108202919607636519910162470) (lf 1153009475066789902) (lf 108202919607636519910162470) (lf 108202919607636519910162470)) (lf 3490079)) (node (node (lf 88859811120682653817520134) (lf 12080578612) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14564335817) (lf 8855446073854818779212) (lf 14564335817) (lf 14564335817)) (node (lf 7584194637) (lf 972859989193064470) (lf 7584194637) (lf 7584194637)) (lf 3408215)))) (node (node (node (node (lf 548899) (lf 3514795) (lf 548899) (lf 548899)) (node (lf 7046832169) (lf 131953878499386) (lf 7046832169) (lf 7046832169)) (node (lf 12249124496039062568972) (lf 981902374564741206) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 1974511) (lf 1153035864151556122) (lf 1974511) (lf 1974511))) (node (node (lf 11476885643) (lf 12483338298) (lf 11476885643) (lf 11476885643)) (node (lf 3557187603) (lf 9297996778346138517550) (lf 3557187603) (lf 3557187603)) (node (lf 12544308436063285182484) (lf 1022405085873045518) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 7852564533) (lf 828759094768107568) (lf 7852564533) (lf 7852564533))) (node (node (lf 819738705199775878) (lf 1144013269854748679) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 8120639529) (lf 8855419039062914973748) (lf 8120639529) (lf 8120639529)) (node (lf 1843297) (lf 15235317828) (lf 1843297) (lf 1843297)) (node (lf 9445881521099734106302) (lf 107764890976324) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 6375530511) (lf 1135030260460388448) (lf 6375530511) (lf 6375530511)) (node (lf 8338874188302428700867) (lf 1144014369366933558) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66528037642313) (lf 6493974571253223391252) (lf 66528037642313) (lf 66528037642313)) (lf 3522869))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 3959775267) (lf 126458199326806) (lf 3959775267) (lf 3959775267)) (node (lf 114362766901390) (lf 9372026971011221946454) (lf 114362766901390) (lf 114362766901390)) (node (lf 132507192074449) (lf 855785095008026656) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 783705509597364358) (lf 15301640197) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 1482805) (lf 8412697177994545545262) (lf 1482805) (lf 1482805)) (node (lf 1108004270019068102) (lf 1022413882771505178) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 17114783975) (lf 118759067680816) (lf 17114783975) (lf 17114783975))) (node (node (lf 10805780631) (lf 1144014369836744758) (lf 10805780631) (lf 10805780631)) (node (lf 11585104750433446215706) (lf 1144013269855305780) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 140752589619360) (lf 2097379) (lf 140752589619360) (lf 140752589619360)) (node (lf 3260675) (lf 118761215164496) (lf 3260675) (lf 3260675))) (node (node (lf 2886000675) (lf 1135039056553410672) (lf 2886000675) (lf 2886000675)) (node (lf 56630687883331) (lf 8412697184591615311930) (lf 56630687883331) (lf 56630687883331)) (node (lf 893027) (lf 17181081620) (lf 893027) (lf 893027)) (lf 3408193))) (node (node (node (lf 1368199) (lf 3473785) (lf 1368199) (lf 1368199)) (node (lf 97318524510375) (lf 138553498501216) (lf 97318524510375) (lf 97318524510375)) (node (lf 15101206729) (lf 1144034160576233562) (lf 15101206729) (lf 15101206729)) (node (lf 9445818463007429755056) (lf 1153035864554209312) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 14026940557) (lf 17046741118) (lf 14026940557) (lf 14026940557)) (node (lf 103915996881045) (lf 1080959576134516782) (lf 103915996881045) (lf 103915996881045)) (node (lf 103972048137830297584074776) (lf 1022425978070679588) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1040507) (lf 12752191544) (lf 1040507) (lf 1040507))) (node (node (lf 14698111123) (lf 1080976069815566412) (lf 14698111123) (lf 14698111123)) (node (lf 8389107765) (lf 918834387595395126) (lf 8389107765) (lf 8389107765)) (node (lf 134705812644005) (lf 7969669057857863204878) (lf 134705812644005) (lf 134705812644005)) (lf 3326221)) (node (node (lf 125906229469349) (lf 11677925422) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286981) (lf 1135009369001230394) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 855780696290361366) (lf 1958115) (lf 1958115)) (lf 3490125))) (node (node (node (lf 1646737) (lf 3473791) (lf 1646737) (lf 1646737)) (node (lf 3288719401) (lf 139654889193596) (lf 3288719401) (lf 3288719401)) (node (lf 680003) (lf 9372026979807314968678) (lf 680003) (lf 680003)) (node (lf 2023635) (lf 103365099356196) (lf 2023635) (lf 2023635))) (node (node (lf 12013756563) (lf 1135002772535476270) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091735) (lf 8486340042399976734772) (lf 105015777091735) (lf 105015777091735)) (node (lf 137453652033738) (lf 12348842040) (lf 137453652033738) (lf 137453652033738)) (node (lf 139104664527037) (lf 1153049060304551992) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12684796045) (lf 1026940570734198874) (lf 12684796045) (lf 12684796045)) (node (lf 4094107681) (lf 9371927874227233570870) (lf 4094107681) (lf 4094107681)) (node (lf 9076870068535266394278) (lf 1153018271159943182) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227941)) (node (node (lf 127005338427555) (lf 112162400469046) (lf 127005338427555) (lf 127005338427555)) (node (lf 6107537483) (lf 8855464088253328293964) (lf 6107537483) (lf 6107537483)) (node (lf 16175177957) (lf 140747555454998) (lf 16175177957) (lf 16175177957)) (lf 3211609)))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 117661435084876) (lf 12416524455) (lf 12416524455)) (node (lf 130306155323533) (lf 9298167937122211463254) (lf 130306155323533) (lf 130306155323533)) (node (lf 16040911023) (lf 140747823890458) (lf 16040911023) (lf 16040911023))) (node (node (lf 9887797105876965343236) (lf 13690830855) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3959840803) (lf 8412634127599762243630) (lf 3959840803) (lf 3959840803)) (node (lf 48934106587159) (lf 1022407285298987028) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443547829) (lf 7969840213335401267248) (lf 16443547829) (lf 16443547829))) (node (node (lf 1253401) (lf 963870381587218439) (lf 1253401) (lf 1253401)) (node (lf 101717107974297) (lf 8412724202890844700724) (lf 101717107974297) (lf 101717107974297)) (node (lf 53332287299617) (lf 1022435876628267088) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304359002353) (lf 1556574) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1288081172219478030) (lf 1035953267681312868) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 5167980613) (lf 8855355991966666555450) (lf 5167980613) (lf 5167980613)) (node (lf 132506789404901) (lf 738671709057744916) (lf 132506789404901) (lf 132506789404901)) (lf 3473719))) (node (node (node (lf 565253) (lf 3482023) (lf 565253) (lf 565253)) (node (lf 12550791339) (lf 139652339056726) (lf 12550791339) (lf 12550791339)) (node (lf 130855441318030) (lf 8855446081551400173658) (lf 130855441318030) (lf 130855441318030)) (node (lf 132507057856721) (lf 101165807632416) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435957263) (lf 16107044869) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 8412724199592309817390) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270018969750) (lf 1022407286104293408) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 16577781943) (lf 127555160834096) (lf 16577781943) (lf 16577781943))) (node (node (lf 12416393365) (lf 1008908577555300357) (lf 12416393365) (lf 12416393365)) (node (lf 105016045559963) (lf 8043618185729653817398) (lf 105016045559963) (lf 105016045559963)) (node (lf 811075) (lf 7231790286609372577804) (lf 811075) (lf 811075)) (node (lf 3547567) (lf 17181573200) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 139646903238776) (lf 11476983971) (lf 11476983971)) (node (lf 12027736550504451858438) (lf 8412724206189379584058) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 909411) (lf 84672461881366) (lf 909411) (lf 909411)) (lf 3522881))) (node (node (node (lf 598033) (lf 3219847) (lf 598033) (lf 598033)) (node (lf 97318524477583) (lf 15301804132) (lf 97318524477583) (lf 97318524477583)) (node (lf 16174948497) (lf 8855473106447699329120) (lf 16174948497) (lf 16174948497)) (node (lf 974947) (lf 1153040262600785952) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 819750798618968110) (lf 1204243) (lf 1204243)) (node (lf 9002839869819446395028) (lf 6863008549512073887796) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1008925627905540248) (lf 1022435873809694758) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 2089211) (lf 107764488110136) (lf 2089211) (lf 2089211))) (node (node (lf 120409073868947) (lf 1144026464464650316) (lf 120409073868947) (lf 120409073868947)) (node (lf 16980091067) (lf 8265105215404137693238) (lf 16980091067) (lf 16980091067)) (node (lf 8707908163813707907236) (lf 6493947546356924235790) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3277077)) (node (node (lf 1026919682161262724) (lf 102266661453876) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047159881) (lf 9371909871923351961676) (lf 7047159881) (lf 7047159881)) (node (lf 1859755) (lf 7969822184643240591382) (lf 1859755) (lf 1859755)) (lf 3342673))) (node (node (node (lf 7379454317793767374980) (lf 11677319173) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 7583703057) (lf 8264952088618760306734) (lf 7583703057) (lf 7583703057)) (node (lf 14698602707) (lf 1144052852273938552) (lf 14698602707) (lf 14698602707)) (node (lf 1859763) (lf 855780697364103206) (lf 1859763) (lf 1859763))) (node (node (lf 3556974613) (lf 918833288956182580) (lf 3556974613) (lf 3556974613)) (node (lf 9076653869361651925158) (lf 8043699249423435006004) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1126020317460381850) (lf 140752723574840) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606910140) (lf 107764756545596) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 103364831690892) (lf 119855693889626) (lf 103364831690892) (lf 103364831690892)) (node (lf 175925887434784) (lf 1008906380142968886) (lf 175925887434784) (lf 175925887434784)) (node (lf 62129454243941) (lf 1153022669206519822) (lf 62129454243941) (lf 62129454243941)) (lf 3309863)) (node (node (lf 8486285992611741450374) (lf 125356540198966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 13758980291) (lf 1035940072535146572) (lf 13758980291) (lf 13758980291)) (node (lf 15906676941) (lf 87971265249306) (lf 15906676941) (lf 15906676941)) (lf 3440987)))) (node (node (node (node (lf 1597575) (lf 3359079) (lf 1597575) (lf 1597575)) (node (lf 15637749925) (lf 126457528238156) (lf 15637749925) (lf 15637749925)) (node (lf 1062963875027697804) (lf 1026938370838528086) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1974385) (lf 855775199403229216) (lf 1974385) (lf 1974385))) (node (node (lf 918813498284261508) (lf 14362001415) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12550840499) (lf 8043744282121173909550) (lf 12550840499) (lf 12550840499)) (node (lf 52232641372183) (lf 1044959918052671508) (lf 52232641372183) (lf 52232641372183)) (node (lf 8121147495) (lf 972881984928546864) (lf 8121147495) (lf 8121147495))) (node (node (lf 5972893719) (lf 1026920777309929479) (lf 5972893719) (lf 5972893719)) (node (lf 833265998702641304) (lf 8855464075059188760628) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 12986944728738332016672) (lf 15235481688) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 1157564759124345056) (lf 114362363281476) (lf 1157564759124345056) (lf 1157564759124345056))) (node (node (lf 794657) (lf 1144039658738401380) (lf 794657) (lf 794657)) (node (lf 125907840311491) (lf 8043744288718243676218) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789388457) (lf 7231952420594004721684) (lf 132506789388457) (lf 132506789388457)) (lf 3391803))) (node (node (node (lf 1613957) (lf 3424627) (lf 1613957) (lf 1613957)) (node (lf 837765199679471754) (lf 131956025983066) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192721) (lf 8855464095949909688410) (lf 62128917192721) (lf 62128917192721)) (node (lf 141303419314385) (lf 855787294031314976) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3288604689) (lf 1089656) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025198314593337380) (lf 9371954891426951331886) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8120901719) (lf 1022424878290599968) (lf 8120901719) (lf 8120901719)) (node (lf 66528440164409) (lf 855787295641927736) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 14564139161) (lf 1135009369000722437) (lf 14564139161) (lf 14564139161)) (node (lf 9224227824150620029082) (lf 8855274924974350483510) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1859747) (lf 7231952416195958210572) (lf 1859747) (lf 1859747)) (node (lf 3227913) (lf 17181638744) (lf 3227913) (lf 3227913))) (node (node (lf 55528894275619) (lf 102266258800686) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023044291) (lf 9298167921729048674362) (lf 127008023044291) (lf 127008023044291)) (node (lf 811051) (lf 6936696430122569564182) (lf 811051) (lf 811051)) (lf 3260741))) (node (node (node (lf 1384583) (lf 3441021) (lf 1384583) (lf 1384583)) (node (lf 105015105904807) (lf 15436021862) (lf 105015105904807) (lf 105015105904807)) (node (lf 123709085556881) (lf 9298240000213807661152) (lf 123709085556881) (lf 123709085556881)) (node (lf 679987) (lf 1153049058693939232) (lf 679987) (lf 679987))) (node (node (lf 3422773267) (lf 963865986695086126) (lf 3422773267) (lf 3422773267)) (node (lf 31339772796967) (lf 8412535051706494795828) (lf 31339772796967) (lf 31339772796967)) (node (lf 123159866572952) (lf 15235153968) (lf 123159866572952) (lf 123159866572952)) (node (lf 1711436586065756268) (lf 936849883871707192) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10805797005) (lf 1008923973201428566) (lf 10805797005) (lf 10805797005)) (node (lf 140200551866551) (lf 9298122883533751631926) (lf 140200551866551) (lf 140200551866551)) (node (lf 61029942616135) (lf 6789122473134578204686) (lf 61029942616135) (lf 61029942616135)) (lf 3277079)) (node (node (lf 56628540137507) (lf 123157382692916) (lf 56628540137507) (lf 56628540137507)) (node (lf 15638012103) (lf 981896877006602316) (lf 15638012103) (lf 15638012103)) (node (lf 9224444023323630321834) (lf 846759199626461206) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3473749))) (node (node (node (lf 5033385995) (lf 12080021509) (lf 5033385995) (lf 5033385995)) (node (lf 97318457376912) (lf 8412535048407959912494) (lf 97318457376912) (lf 97318457376912)) (node (lf 14698569875) (lf 1022407284762116108) (lf 14698569875) (lf 14698569875)) (node (lf 8389599349) (lf 8560118003799113007142) (lf 8389599349) (lf 8389599349))) (node (node (lf 810731505810817156) (lf 1008905281637974068) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 9371864822732938641460) (lf 1515577) (lf 1515577)) (node (lf 69825498701911) (lf 140754334220348) (lf 69825498701911) (lf 69825498701911)) (node (lf 1720444884832141422) (lf 118759872987196) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 2214813711) (lf 1135026961925505114) (lf 2214813711) (lf 2214813711)) (node (lf 4765294659) (lf 1026920778652483638) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243913) (lf 12751847438) (lf 62129454243913) (lf 62129454243913)) (lf 3309873)) (node (node (lf 2751782949) (lf 138550679928886) (lf 2751782949) (lf 2751782949)) (node (lf 1794251) (lf 9298239989218691383372) (lf 1794251) (lf 1794251)) (node (lf 7584211047) (lf 6936768489915630878746) (lf 7584211047) (lf 7584211047)) (lf 3244383))))) (node (node (node (node (node (lf 286727) (lf 3440993) (lf 286727) (lf 286727)) (node (lf 3825541157) (lf 123157785346106) (lf 3825541157) (lf 3825541157)) (node (lf 44535388921925) (lf 8265123247394833252438) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735087) (lf 101165404979226) (lf 8523735087) (lf 8523735087))) (node (node (lf 10403045515) (lf 12214255623) (lf 10403045515) (lf 10403045515)) (node (lf 1466419) (lf 8264979110216524578862) (lf 1466419) (lf 1466419)) (node (lf 5973254165) (lf 15234859020) (lf 5973254165) (lf 5973254165)) (node (lf 1024117) (lf 855785096081768496) (lf 1024117) (lf 1024117))) (node (node (lf 84023517546404981246148614) (lf 1135006071070359604) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 8120639543) (lf 8265123228703135580212) (lf 8120639543) (lf 8120639543)) (node (lf 8523604059) (lf 17181728958) (lf 8523604059) (lf 8523604059)) (node (lf 141304358887615) (lf 17181409340) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 1812127759) (lf 123153356161029) (lf 1812127759) (lf 1812127759)) (node (lf 14161584323) (lf 1080963974181027894) (lf 14161584323) (lf 14161584323)) (node (lf 62129454227497) (lf 140747018584078) (lf 62129454227497) (lf 62129454227497)) (lf 3391797))) (node (node (node (lf 1597587) (lf 3391851) (lf 1597587) (lf 1597587)) (node (lf 3154468899) (lf 119861129461846) (lf 3154468899) (lf 3154468899)) (node (lf 14027382927) (lf 9371981935014948159574) (lf 14027382927) (lf 14027382927)) (node (lf 13577312605488510992432) (lf 96767761055776) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731956875) (lf 15033475168) (lf 9731956875) (lf 9731956875)) (node (lf 12282388627) (lf 9298122879135705120814) (lf 12282388627) (lf 12282388627)) (node (lf 119311441649815) (lf 1022435872735952918) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 107763951239216) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972959257) (lf 1135007169977434117) (lf 5972959257) (lf 5972959257)) (node (lf 32439015923739) (lf 9371981916323250487348) (lf 32439015923739) (lf 32439015923739)) (node (lf 141302345375905) (lf 2056286) (lf 141302345375905) (lf 141302345375905)) (node (lf 141304157569248) (lf 17181474884) (lf 141304157569248) (lf 141304157569248))) (node (node (lf 2617548835) (lf 1144040757645852679) (lf 2617548835) (lf 2617548835)) (node (lf 1026932878448541828) (lf 9298122885732774887482) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080992019110232232) (lf 103364025614356) (lf 1080992019110232232) (lf 1080992019110232232)) (lf 3309885))) (node (node (node (lf 581639) (lf 3408249) (lf 581639) (lf 581639)) (node (lf 91277957880799342247591950) (lf 126458870415456) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 14027432137) (lf 9298239996915272777818) (lf 14027432137) (lf 14027432137)) (node (lf 8892402629997261095088) (lf 104464342827040) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 11879456911) (lf 16912449543) (lf 11879456911) (lf 11879456911)) (node (lf 134702859493557) (lf 8855473078959908634670) (lf 134702859493557) (lf 134702859493557)) (node (lf 6510288921) (lf 124805307940896) (lf 6510288921) (lf 6510288921)) (node (lf 113643491687329514818043960) (lf 846777891324133432) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107127819) (lf 963882479369502796) (lf 6107127819) (lf 6107127819)) (node (lf 4094124085) (lf 8412634131997808754742) (lf 4094124085) (lf 4094124085)) (node (lf 107598678058756990325784612) (lf 6493929531958414721038) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3195149)) (node (node (lf 99517145063587) (lf 125356003328046) (lf 99517145063587) (lf 99517145063587)) (node (lf 5973286983) (lf 9371981919621785370682) (lf 5973286983) (lf 5973286983)) (node (lf 1941731) (lf 1153009475603660822) (lf 1941731) (lf 1941731)) (lf 3342663))) (node (node (node (lf 1646725) (lf 3383707) (lf 1646725) (lf 1646725)) (node (lf 8781442908838841073806) (lf 139654083887216) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728595) (lf 1144039658134372452) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 1153018272636338212) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 95665565057029) (lf 10403111059) (lf 10403111059)) (node (lf 11437512781245968597014) (lf 7527109350565335220276) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 12765696388194831515674) (lf 972878681226281016) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1711436585663037500) (lf 127555697705016) (lf 1711436585663037500) (lf 1711436585663037500))) (node (node (lf 10805747853) (lf 1144031961552699399) (lf 10805747853) (lf 10805747853)) (node (lf 139650796044462) (lf 8855419040162426601526) (lf 139650796044462) (lf 139650796044462)) (node (lf 108203214755541699262988326) (lf 6789194530728616263694) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3522847)) (node (node (lf 88859811120685952419553286) (lf 138550545711156) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 15638077641) (lf 1008918474770874444) (lf 15638077641) (lf 15638077641)) (node (lf 8389501029) (lf 1153040261929697302) (lf 8389501029) (lf 8389501029)) (lf 3424599)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539297) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7046897705) (lf 12483231802) (lf 7046897705) (lf 7046897705)) (node (lf 12249124497688531337228) (lf 9298140915524447191126) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 16175194287) (lf 1153040262198132762) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624369291) (lf 12482723847) (lf 13624369291) (lf 13624369291)) (node (lf 3959873587) (lf 7896125293534955274286) (lf 3959873587) (lf 3959873587)) (node (lf 1531287650483863572) (lf 1022431474152505358) (lf 1531287650483863572) (lf 1531287650483863572)) (node (lf 958517) (lf 8560118009296671146032) (lf 958517) (lf 958517))) (node (node (lf 963853893275631750) (lf 1144013270459334708) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 8120639513) (lf 981883682867068980) (lf 8120639513) (lf 8120639513)) (node (lf 53332690018385) (lf 1022435875957178438) (lf 53332690018385) (lf 53332690018385)) (node (lf 1153061709118619838) (lf 14497071192) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 1288081172622163990) (lf 1144037459580928096) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 1613893) (lf 7896125300132025040954) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 855771900062990356) (lf 66528037642281) (lf 66528037642281)) (lf 3359031))) (node (node (node (lf 106501) (lf 3408241) (lf 106501) (lf 106501)) (node (lf 3959775243) (lf 131955757547606) (lf 3959775243) (lf 3959775243)) (node (lf 1071971074081079438) (lf 1135024762164019286) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 141303419363537) (lf 7231952427191074488352) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1187857) (lf 15301910628) (lf 1187857) (lf 1187857)) (node (lf 31339638579221) (lf 8486484154289517969454) (lf 31339638579221) (lf 31339638579221)) (node (lf 972895731106496662) (lf 124807321698330) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 17114783959) (lf 972874282844225584) (lf 17114783959) (lf 17114783959))) (node (node (lf 12416393367) (lf 1144014369366392839) (lf 12416393367) (lf 12416393367)) (node (lf 94905178115550791936065562) (lf 9372080995515052818484) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 140752589553824) (lf 2097403) (lf 140752589553824) (lf 140752589553824)) (node (lf 3293443) (lf 972891875030270032) (lf 3293443) (lf 3293443))) (node (node (lf 3422871587) (lf 1144046255204073479) (lf 3422871587) (lf 3422871587)) (node (lf 12027664485213765386246) (lf 8855419042361449857082) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 1007725) (lf 140747421237268) (lf 1007725) (lf 1007725)) (lf 3440961))) (node (node (node (lf 1630343) (lf 3506553) (lf 1630343) (lf 1630343)) (node (lf 105015240155307) (lf 139653010145376) (lf 105015240155307) (lf 105015240155307)) (node (lf 16174948553) (lf 9372081016405773746266) (lf 16174948553) (lf 16174948553)) (node (lf 974965) (lf 118757993938976) (lf 974965) (lf 974965))) (node (node (lf 11879587985) (lf 17046683655) (lf 11879587985) (lf 11879587985)) (node (lf 6936804533563976614036) (lf 9298239972726016966702) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 123709622509769) (lf 1022435873675477028) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007707) (lf 104465953439800) (lf 1007707) (lf 1007707))) (node (node (lf 12550627467) (lf 112159112495180) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656064114740) (lf 9298077847537477845046) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 128108474179749) (lf 82472901722126) (lf 128108474179749) (lf 128108474179749)) (lf 3244303)) (node (node (lf 810740302977712260) (lf 138550143057966) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047028805) (lf 8043744298613848326220) (lf 7047028805) (lf 7047028805)) (node (lf 1958091) (lf 96767089967126) (lf 1958091) (lf 1958091)) (lf 3211601))) (node (node (node (lf 1384601) (lf 3506559) (lf 1384601) (lf 1384601)) (node (lf 3288719377) (lf 6715425586424339398702) (lf 3288719377) (lf 3288719377)) (node (lf 679955) (lf 1135033558257041510) (lf 679955) (lf 679955)) (node (lf 2023603) (lf 11006623780) (lf 2023603) (lf 2023603))) (node (node (lf 14161240211) (lf 1144009971790233646) (lf 14161240211) (lf 14161240211)) (node (lf 135802505339063) (lf 8855274923874838855732) (lf 135802505339063) (lf 135802505339063)) (node (lf 137453652033690) (lf 15235219512) (lf 137453652033690) (lf 137453652033690)) (node (lf 1153060609606975724) (lf 12752224316) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 846764701211852940) (lf 1026940570868416602) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 4094042145) (lf 8412724203990356328502) (lf 4094042145) (lf 4094042145)) (node (lf 9076843046387410583718) (lf 7231952417295469838350) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309861)) (node (node (lf 127005875298467) (lf 117659958689846) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107521091) (lf 1026932873280389196) (lf 6107521091) (lf 6107521091)) (node (lf 16980517101) (lf 1153049058022850582) (lf 16980517101) (lf 16980517101)) (lf 3342681)))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 1597573) (lf 1597573)) (node (lf 15637749927) (lf 119860458373196) (lf 15637749927) (lf 15637749927)) (node (lf 1062963875027697860) (lf 9371954913417183887446) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 2089199) (lf 1153049058291286042) (lf 2089199) (lf 2089199))) (node (node (lf 1207006482650996740) (lf 13691314252) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 3959840787) (lf 918829989548884014) (lf 3959840787) (lf 3959840787)) (node (lf 52232775721031) (lf 1022425976996937748) (lf 52232775721031) (lf 52232775721031)) (node (lf 138554908639412) (lf 103365904662576) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 1677910037) (lf 981884780365135879) (lf 1677910037) (lf 1677910037)) (node (lf 833265998702641304) (lf 8855446060660679245876) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 1585320401457315920) (lf 15235416144) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 141304359002337) (lf 2097342) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1318945) (lf 1080989263820882020) (lf 1318945) (lf 1318945)) (node (lf 6778593349) (lf 918836586618650682) (lf 6778593349) (lf 6778593349)) (node (lf 128108608659625) (lf 1153012774004375572) (lf 128108608659625) (lf 128108608659625)) (lf 3522871))) (node (node (node (lf 1155205) (lf 3506545) (lf 1155205) (lf 1155205)) (node (lf 11745452171) (lf 123159932829786) (lf 11745452171) (lf 11745452171)) (node (lf 1712209) (lf 9298167939321234718810) (lf 1712209) (lf 1712209)) (node (lf 141303419347153) (lf 828750298675085344) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 2214731789) (lf 16107217008) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 8855446057362144362542) (lf 33538930286613) (lf 33538930286613)) (node (lf 1108003719927611542) (lf 1022408385615937568) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577650871) (lf 17181311024) (lf 16577650871) (lf 16577650871))) (node (node (lf 14563877013) (lf 1026922978548154426) (lf 14563877013) (lf 14563877013)) (node (lf 105015911276699) (lf 8264979114614571089974) (lf 105015911276699) (lf 105015911276699)) (node (lf 1876195) (lf 6789122472035066576908) (lf 1876195) (lf 1876195)) (node (lf 3383707) (lf 140751447769168) (lf 3383707) (lf 3383707))) (node (node (lf 12013887651) (lf 139647037456504) (lf 12013887651) (lf 12013887651)) (node (lf 14430052551) (lf 8486511182484352008250) (lf 14430052551) (lf 14430052551)) (node (lf 909387) (lf 1153006177068728342) (lf 909387) (lf 909387)) (lf 3547567))) (node (node (node (lf 79791760605869320014184452) (lf 3375485) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 105015240155279) (lf 138553766936676) (lf 105015240155279) (lf 105015240155279)) (node (lf 123709085556937) (lf 1035951067651424352) (lf 123709085556937) (lf 123709085556937)) (node (lf 974931) (lf 10738188320) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 819750798753185838) (lf 1543675923) (lf 1543675923)) (node (lf 9002857884217955877012) (lf 7896026217641687826484) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687640) (lf 15235072038) (lf 123159866687640) (lf 123159866687640)) (node (lf 2056411) (lf 8560172056890246201400) (lf 2056411) (lf 2056411))) (node (node (lf 120409073868939) (lf 1144026464598868044) (lf 120409073868939) (lf 120409073868939)) (node (lf 16980091061) (lf 8412679167994082541622) (lf 16980091061) (lf 16980091061)) (node (lf 9003056068993060733092) (lf 84671925010446) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293461)) (node (node (lf 1026919682362613892) (lf 112162266251316) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 13490512069) (lf 8265123241897275113548) (lf 13490512069) (lf 13490512069)) (node (lf 2056395) (lf 828744801116946454) (lf 2056395) (lf 2056395)) (lf 3375445))) (node (node (node (lf 1006739467) (lf 11678031918) (lf 1006739467) (lf 1006739467)) (node (lf 11216124826914795094032) (lf 7896026214343152943150) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 1022395190134030348) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 8560081975002093977638) (lf 1728691) (lf 1728691))) (node (node (lf 10182836929063844724740) (lf 963869285229969460) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9076653869361651925142) (lf 8265060178308352278580) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 140749837393976) (lf 53332690034775) (lf 53332690034775)) (node (lf 1139548161054703804) (lf 1153029269363392572) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 103364428988556) (lf 119855828107354) (lf 103364428988556) (lf 103364428988556)) (node (lf 175925887369248) (lf 9298167919530025418806) (lf 175925887369248) (lf 175925887369248)) (node (lf 66527500755045) (lf 855787292823355406) (lf 66527500755045) (lf 66527500755045)) (lf 3162411)) (node (node (lf 8486322021408760414342) (lf 126456051843126) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14698520779) (lf 9298194953222417596492) (lf 14698520779) (lf 14698520779)) (node (lf 16980484301) (lf 1153009475872096282) (lf 16980484301) (lf 16980484301)) (lf 3473755)))) (node (node (node (node (lf 1204363) (lf 3424615) (lf 1204363) (lf 1204363)) (node (lf 12416589993) (lf 131955086458956) (lf 12416589993) (lf 12416589993)) (node (lf 1062962225558880396) (lf 9371972927815693402198) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913489) (lf 91270202834976) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1171471) (lf 14630469637) (lf 1171471) (lf 1171471)) (node (lf 12148170915) (lf 8265105211006091182126) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038939215151174) (lf 1022405086409916438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147479) (lf 12752126000) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214797333) (lf 1080963975053443126) (lf 2214797333) (lf 2214797333)) (node (lf 101717040758936) (lf 1026919679140855860) (lf 101717040758936) (lf 101717040758936)) (node (lf 1585320401054597152) (lf 1044959922616074328) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 141304291885296) (lf 118760409858116) (lf 141304291885296) (lf 141304291885296))) (node (node (lf 6509830161) (lf 1080990363332509798) (lf 6509830161) (lf 6509830161)) (node (lf 125907840344261) (lf 8265105217603160948794) (lf 125907840344261) (lf 125907840344261)) (node (lf 1080992019110461640) (lf 7969822183543728963604) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3440955))) (node (node (node (lf 1105927) (lf 3506547) (lf 1105927) (lf 1105927)) (node (lf 1433647) (lf 14630715482) (lf 1433647) (lf 1433647)) (node (lf 12396644407632368042000) (lf 9371972930014716657754) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 132506789224625) (lf 103364830920736) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5436088337) (lf 983047) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025198314593337364) (lf 8486529190285791756334) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 66526963769431) (lf 1022425977802244128) (lf 66526963769431) (lf 66526963769431)) (node (lf 66527500640313) (lf 7231970454783723536440) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7969822190145161576596) (lf 1135009369605242938) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 9224227824150619963546) (lf 837769594302578742) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876069) (lf 8560117989505461846028) (lf 1876069) (lf 1876069)) (node (lf 3260681) (lf 140751984640088) (lf 3260681) (lf 3260681))) (node (node (lf 55528894308389) (lf 112161863598126) (lf 55528894308389) (lf 55528894308389)) (node (lf 15503909063) (lf 9371954898024021098554) (lf 15503909063) (lf 15503909063)) (node (lf 1007659) (lf 855771900197208086) (lf 1007659) (lf 1007659)) (lf 3162439))) (node (node (node (lf 1646727) (lf 3473789) (lf 1646727) (lf 1646727)) (node (lf 96218744414351) (lf 138553901154406) (lf 96218744414351) (lf 96218744414351)) (node (lf 132505178579089) (lf 9372026976508780085344) (lf 132505178579089) (lf 132505178579089)) (node (lf 111830139851395718072385586) (lf 6789194542823244169252) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10134659219) (lf 981880385204600878) (lf 10134659219) (lf 10134659219)) (node (lf 31339772698647) (lf 8486322028001467220020) (lf 31339772698647) (lf 31339772698647)) (node (lf 1794139) (lf 124806381682736) (lf 1794139) (lf 1794139)) (node (lf 14020088513050675347516) (lf 118759604551736) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 12684894363) (lf 1008923973335646294) (lf 12684894363) (lf 12684894363)) (node (lf 140200551866543) (lf 9371909859828724056118) (lf 140200551866543) (lf 140200551866543)) (node (lf 57731273252903) (lf 6936696425724523053070) (lf 57731273252903) (lf 57731273252903)) (lf 3326231)) (node (node (lf 56628540203047) (lf 125356405981236) (lf 56628540203047) (lf 56628540203047)) (node (lf 14027399365) (lf 9298140910026889052236) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 104463671738390) (lf 1941613) (lf 1941613)) (lf 3490133))) (node (node (node (lf 9597722763) (lf 12080685108) (lf 9597722763) (lf 9597722763)) (node (lf 131953275027624) (lf 8486322024702932336686) (lf 131953275027624) (lf 131953275027624)) (node (lf 981902380672499858) (lf 1022408384273760268) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121131109) (lf 882796792738512934) (lf 8121131109) (lf 8121131109))) (node (node (lf 1237015) (lf 1026919680013271092) (lf 1237015) (lf 1237015)) (node (lf 3825655861) (lf 8043744285419708792884) (lf 3825655861) (lf 3825655861)) (node (lf 6510338135) (lf 118760007295064) (lf 6510338135) (lf 6510338135)) (node (lf 1720444884832141406) (lf 972880879913992252) (lf 1720444884832141406) (lf 1720444884832141406))) (node (node (lf 6375612443) (lf 1144034161180262490) (lf 6375612443) (lf 6375612443)) (node (lf 5033730115) (lf 9371972910223507357750) (lf 5033730115) (lf 5033730115)) (node (lf 66527500755017) (lf 1153035863346249742) (lf 66527500755017) (lf 66527500755017)) (lf 3195187)) (node (node (lf 3288670247) (lf 139650191573046) (lf 3288670247) (lf 3288670247)) (node (lf 1663115) (lf 9372026965513663807564) (lf 1663115) (lf 1663115)) (node (lf 8523751535) (lf 96767358402586) (lf 8523751535) (lf 8523751535)) (lf 3277151))))) (node (node (node (node (node (lf 286739) (lf 3473761) (lf 286739) (lf 286739)) (node (lf 7046766629) (lf 125356808634426) (lf 7046766629) (lf 7046766629)) (node (lf 44535388872717) (lf 8412697199984778100822) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175194343) (lf 828747000140202010) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 12214919222) (lf 11476787339) (lf 11476787339)) (node (lf 3691421747) (lf 8412553062806469427246) (lf 3691421747) (lf 3691421747)) (node (lf 1531287650886631492) (lf 124803965763596) (lf 1531287650886631492) (lf 1531287650886631492)) (node (lf 8389566517) (lf 7231952435987167510576) (lf 8389566517) (lf 8389566517))) (node (node (lf 118209782161559) (lf 1144013269854748677) (lf 118209782161559) (lf 118209782161559)) (node (lf 3825639449) (lf 8412697181293080428596) (lf 3825639449) (lf 3825639449)) (node (lf 8523604055) (lf 17181925566) (lf 8523604055) (lf 8523604055)) (node (lf 140204310388927) (lf 1153049060572987452) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 6375563287) (lf 123154228772960) (lf 6375563287) (lf 6375563287)) (node (lf 14161600707) (lf 9372026953419035902006) (lf 14161600707) (lf 14161600707)) (node (lf 66527500738633) (lf 1153049057485979662) (lf 66527500738633) (lf 66527500738633)) (lf 3424565))) (node (node (node (lf 1597603) (lf 3457387) (lf 1597603) (lf 1597603)) (node (lf 3959808043) (lf 123159664394326) (lf 3959808043) (lf 3959808043)) (node (lf 16040730767) (lf 1080981566367072342) (lf 16040730767) (lf 16040730767)) (node (lf 13577312605488510795824) (lf 792721501656055840) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 11745239183) (lf 15033171975) (lf 11745239183) (lf 11745239183)) (node (lf 12550824099) (lf 9371909855430677545006) (lf 12550824099) (lf 12550824099)) (node (lf 118211661586583) (lf 15234940950) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986798647) (lf 1153029268558086192) (lf 7986798647) (lf 7986798647))) (node (node (lf 5973155865) (lf 1135007170581987382) (lf 5973155865) (lf 5973155865)) (node (lf 11585104750433446281258) (lf 9372026952319524274228) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 140752589619408) (lf 15571116136) (lf 140752589619408) (lf 140752589619408)) (node (lf 3162371) (lf 1153040265150922822) (lf 3162371) (lf 3162371))) (node (node (lf 2885984291) (lf 1144040758250029158) (lf 2885984291) (lf 2885984291)) (node (lf 1026932878649892996) (lf 9371909862027747311674) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 1080992018976014504) (lf 1153024868632461332) (lf 1080992018976014504) (lf 1080992018976014504)) (lf 3350935))) (node (node (node (lf 1171591) (lf 3424633) (lf 1171591) (lf 1171591)) (node (lf 11142328842871013457934) (lf 131956428636256) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 15101206733) (lf 9372026973210245202010) (lf 15101206733) (lf 15101206733)) (node (lf 9445818464107209818288) (lf 140750240350240) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 14026940559) (lf 16912539772) (lf 14026940559) (lf 14026940559)) (node (lf 101716973625493) (lf 1035923579860729902) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120901705) (lf 1044959918857977888) (lf 8120901705) (lf 8120901705)) (node (lf 13872496542763149099064) (lf 1153024871048380472) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 6107389979) (lf 981896877879017548) (lf 6107389979) (lf 6107389979)) (node (lf 8389107771) (lf 8486421108292781178934) (lf 8389107771) (lf 8389107771)) (node (lf 107598678076771388835266596) (lf 6789077437138304417806) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3244301)) (node (node (lf 125905424130211) (lf 126455514972206) (lf 125905424130211) (lf 125905424130211)) (node (lf 7047028807) (lf 9298239979323086733370) (lf 7047028807) (lf 7047028807)) (node (lf 1941707) (lf 7305658333195195957270) (lf 1941707) (lf 1941707)) (lf 3440973))) (node (node (node (lf 1253521) (lf 3408255) (lf 1253521) (lf 1253521)) (node (lf 8781505959233624260750) (lf 16912449656) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 712787) (lf 1080990362460094566) (lf 712787) (lf 712787)) (node (lf 2007219) (lf 8560118002699601379364) (lf 2007219) (lf 2007219))) (node (node (lf 12013723795) (lf 95666438078510) (lf 12013723795) (lf 12013723795)) (node (lf 105015777091763) (lf 7896044232040197341236) (lf 105015777091763) (lf 105015777091763)) (node (lf 104576584825607806998102042) (lf 1022435875017654328) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 141304224719037) (lf 17181376568) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 12684894357) (lf 1144031962157006934) (lf 12684894357) (lf 12684894357)) (node (lf 139650796011694) (lf 981884782378696758) (lf 139650796011694) (lf 139650796011694)) (node (lf 108203214782563297027211302) (lf 855780695753490446) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178789)) (node (node (lf 127005875314855) (lf 139650057355316) (lf 127005875314855) (lf 127005875314855)) (node (lf 15638143177) (lf 9298167931624653324364) (lf 15638143177) (lf 15638143177)) (node (lf 7315693645) (lf 10067099670) (lf 7315693645) (lf 7315693645)) (lf 3490135)))) (node (node (node (node (lf 1138821) (lf 3375461) (lf 1138821) (lf 1138821)) (node (lf 11342766245) (lf 138550948364346) (lf 11342766245) (lf 11342766245)) (node (lf 114912724082885) (lf 9371927891819419615318) (lf 114912724082885) (lf 114912724082885)) (node (lf 17114718439) (lf 10335535130) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155085) (lf 12483354682) (lf 1155085) (lf 1155085)) (node (lf 3691405347) (lf 8043699246124900122670) (lf 3691405347) (lf 3691405347)) (node (lf 1531287650886516756) (lf 15234875406) (lf 1531287650886516756) (lf 1531287650886516756)) (node (lf 16980549861) (lf 1153022671488221232) (lf 16980549861) (lf 16980549861))) (node (node (lf 963870386017198214) (lf 918834388467810358) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 94300641405253634983526424) (lf 9298140896832749518900) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 53332690018337) (lf 15235334214) (lf 53332690018337) (lf 53332690018337)) (node (lf 1153061709118554302) (lf 118760007254104) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 1288081172622163982) (lf 1144037459715145824) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 5167947843) (lf 8265060181606887161914) (lf 5167947843) (lf 5167947843)) (node (lf 108807751456828358694338600) (lf 1153009475469443092) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3408183))) (node (node (node (lf 172037) (lf 3441009) (lf 172037) (lf 172037)) (node (lf 10994520702000933650442) (lf 14362280022) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130855844003982) (lf 9372081014206750490710) (lf 130855844003982) (lf 130855844003982)) (node (lf 132507191877809) (lf 7674674284960909033504) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1140973581) (lf 15301927012) (lf 1140973581) (lf 1140973581)) (node (lf 33538661834789) (lf 981880384332185646) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108004270019068054) (lf 1022431474957811738) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783927) (lf 1153040263674527792) (lf 17114783927) (lf 17114783927))) (node (node (lf 14563877015) (lf 1144014369970962486) (lf 14563877015) (lf 14563877015)) (node (lf 11585104749883086422042) (lf 7527109351664846848054) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 827491) (lf 140753059471464) (lf 827491) (lf 827491)) (node (lf 3416479) (lf 1153040265822011472) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 1144046255808168048) (lf 11208532131) (lf 11208532131)) (node (lf 12027736542807803314182) (lf 981886981401952314) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 893003) (lf 6493947550754970746902) (lf 893003) (lf 893003)) (lf 3473729))) (node (node (node (lf 204817) (lf 3539321) (lf 204817) (lf 204817)) (node (lf 97318524510351) (lf 126459138850916) (lf 97318524510351) (lf 97318524510351)) (node (lf 16175079633) (lf 8486529217773582450784) (lf 16175079633) (lf 16175079633)) (node (lf 958547) (lf 972865486751203360) (lf 958547) (lf 958547))) (node (node (lf 14027071633) (lf 17046757502) (lf 14027071633) (lf 14027071633)) (node (lf 9002857885867424759972) (lf 9372026949020989390894) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 123709622509721) (lf 15235055652) (lf 123709622509721) (lf 123709622509721)) (node (lf 1007675) (lf 140750240546872) (lf 1007675) (lf 1007675))) (node (node (lf 14698111115) (lf 1135019264605519877) (lf 14698111115) (lf 14698111115)) (node (lf 12685107381) (lf 9371864823832450269238) (lf 12685107381) (lf 12685107381)) (node (lf 9003074085041039229124) (lf 675618015739559950) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178773)) (node (node (lf 1026913085091496068) (lf 139649654702126) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5973352521) (lf 8486466156383682871372) (lf 5973352521) (lf 5973352521)) (node (lf 1958059) (lf 792716004097916950) (lf 1958059) (lf 1958059)) (lf 3244369))) (node (node (node (lf 1646745) (lf 3539327) (lf 1646745) (lf 1646745)) (node (lf 7583703087) (lf 6862999539014284247086) (lf 7583703087) (lf 7583703087)) (node (lf 6107619411) (lf 9372081023002843512934) (lf 6107619411) (lf 6107619411)) (node (lf 2056403) (lf 140748494979108) (lf 2056403) (lf 2056403))) (node (node (lf 7748434236364146507923) (lf 819754097153851444) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669463) (lf 9297996781644673400884) (lf 135802102669463) (lf 135802102669463)) (node (lf 137453651968154) (lf 12349038648) (lf 137453651968154) (lf 137453651968154)) (node (lf 9445872513900345131196) (lf 104466221875260) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 87971266199692) (lf 1035947767908483079) (lf 87971266199692) (lf 87971266199692)) (node (lf 3825606689) (lf 8486511180285328752694) (lf 3825606689) (lf 3825606689)) (node (lf 9076870067985174806694) (lf 828740403070435342) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162407)) (node (node (lf 127005875364007) (lf 119858981978166) (lf 127005875364007) (lf 127005875364007)) (node (lf 6107521035) (lf 9371972922318135263308) (lf 6107521035) (lf 6107521035)) (node (lf 16175177933) (lf 6493974574551758274586) (lf 16175177933) (lf 16175177933)) (lf 3359067)))) (node (node (node (node (lf 1138823) (lf 3506533) (lf 1138823) (lf 1138823)) (node (lf 11879653541) (lf 123158993305676) (lf 11879653541) (lf 11879653541)) (node (lf 936861435992506508) (lf 8486529212276024311894) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17114718383) (lf 6493992592248802672672) (lf 17114718383) (lf 17114718383))) (node (node (lf 13758472331) (lf 14362001413) (lf 13758472331) (lf 13758472331)) (node (lf 92484965266054652776169490) (lf 9298077843139431333934) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 48934106488855) (lf 1022431474555158548) (lf 48934106488855) (lf 48934106488855)) (node (lf 2023543) (lf 846773493277622320) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 1026920777309929477) (lf 2214797335) (lf 2214797335)) (node (lf 101717040857256) (lf 9298167918430513791028) (lf 101717040857256) (lf 101717040857256)) (node (lf 1585320401457315872) (lf 124808529166416) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 141304358904033) (lf 17181425758) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 270361) (lf 125353252028516) (lf 270361) (lf 270361)) (node (lf 6778626117) (lf 9298077849736501100602) (lf 6778626117) (lf 6778626117)) (node (lf 132506789404841) (lf 6789194534027151147028) (lf 132506789404841) (lf 132506789404841)) (lf 3277113))) (node (node (node (lf 1220741) (lf 3359091) (lf 1220741) (lf 1220741)) (node (lf 12550758563) (lf 125358956118106) (lf 12550758563) (lf 12550758563)) (node (lf 62128917192781) (lf 9371954915616207143002) (lf 62128917192781) (lf 62128917192781)) (node (lf 141303419347121) (lf 8560118000500578123808) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3288473613) (lf 16107233392) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 1008901982096457774) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777753) (lf 1022413883174158368) (lf 1777753) (lf 1777753)) (node (lf 66528440295513) (lf 140749300285488) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 12416458905) (lf 1080966174076698682) (lf 12416458905) (lf 12416458905)) (node (lf 105015911211163) (lf 8412553067204515938358) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892579) (lf 91268860657676) (lf 1892579) (lf 1892579)) (node (lf 3178761) (lf 14496284760) (lf 3178761) (lf 3178761))) (node (node (lf 8338730055520019054755) (lf 98967723868206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14430036163) (lf 8855446063959214129210) (lf 14430036163) (lf 14430036163)) (node (lf 909355) (lf 6493974572352735019030) (lf 909355) (lf 909355)) (lf 3359043))) (node (node (node (lf 1187975) (lf 3391869) (lf 1187975) (lf 1187975)) (node (lf 131404458762415) (lf 139653278580836) (lf 131404458762415) (lf 131404458762415)) (node (lf 132505178579145) (lf 9298194964217533874272) (lf 132505178579145) (lf 132505178579145)) (node (lf 974899) (lf 17181179936) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 837765197128482862) (lf 1812111379) (lf 1812111379)) (node (lf 9002857885867424645268) (lf 8043600170231632674868) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311374549144) (lf 1022420481317765168) (lf 119311374549144) (lf 119311374549144)) (node (lf 2056379) (lf 1153029269094957112) (lf 2056379) (lf 2056379))) (node (node (lf 981886983751221386) (lf 981902372551442439) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 138551150198964) (lf 8855401025763917086774) (lf 138551150198964) (lf 138551150198964)) (node (lf 9003074083391570215076) (lf 1153006176531857422) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3326229)) (node (node (lf 1368103) (lf 117659824472116) (lf 1368103) (lf 1368103)) (node (lf 14027399367) (lf 8486484170782192386124) (lf 14027399367) (lf 14027399367)) (node (lf 2056363) (lf 1153022669743390742) (lf 2056363) (lf 2056363)) (lf 3391829))) (node (node (node (lf 1812045835) (lf 11677319175) (lf 1812045835) (lf 1812045835)) (node (lf 132503030849705) (lf 8043600166933097791534) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 1022399588180606988) (lf 14430134419) (lf 14430134419)) (node (lf 9224480056518695862450) (lf 7969822193439333613606) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 12147925139) (lf 981883683739484212) (lf 12147925139) (lf 12147925139)) (node (lf 9076626847213796245654) (lf 8855355988668131672116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 15235252284) (lf 69825498701915) (lf 69825498701915)) (node (lf 2089087) (lf 7969930291925018607676) (lf 2089087) (lf 2089087))) (node (node (lf 103364831641740) (lf 1135026961791287386) (lf 103364831641740) (lf 103364831641740)) (node (lf 175925618933792) (lf 9371954895824997842998) (lf 175925618933792) (lf 175925618933792)) (node (lf 57731273498665) (lf 103363622961166) (lf 57731273498665) (lf 57731273498665)) (lf 3457327)) (node (node (lf 8486322024707362447494) (lf 131953610063926) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13758980235) (lf 9371981929517390020684) (lf 13758980235) (lf 13758980235)) (node (lf 1135039063399366860) (lf 91269800181786) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3490139)))) (node (node (node (node (lf 1335435) (lf 3457383) (lf 1335435) (lf 1335435)) (node (lf 15637815465) (lf 13691191372) (lf 15637815465) (lf 15637815465)) (node (lf 1062963875027648652) (lf 8855473100950141190230) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 62129856716849) (lf 1153012774809681952) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3154239499) (lf 14630821978) (lf 3154239499) (lf 3154239499)) (node (lf 12148170899) (lf 8412679163596036030510) (lf 12148170899) (lf 12148170899)) (node (lf 103367511432038939215151126) (lf 1022413882503069718) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147447) (lf 104465416568880) (lf 8121147447) (lf 8121147447))) (node (node (lf 3825410069) (lf 100063611633669) (lf 3825410069) (lf 3825410069)) (node (lf 101716906541208) (lf 9371972909123995729972) (lf 101716906541208) (lf 101716906541208)) (node (lf 141302345441489) (lf 140751984681048) (lf 141302345441489) (lf 141302345441489)) (node (lf 141304291885280) (lf 1153040265016705092) (lf 141304291885280) (lf 141304291885280))) (node (node (lf 15100813465) (lf 126452763656294) (lf 15100813465) (lf 15100813465)) (node (lf 918844288368394372) (lf 8412679170193105797178) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1080992019110461608) (lf 101165002326036) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3473723))) (node (node (node (lf 122887) (lf 3539315) (lf 122887) (lf 122887)) (node (lf 26941189349415) (lf 138553095848026) (lf 26941189349415) (lf 26941189349415)) (node (lf 12396716465226405969936) (lf 8855473103149164445786) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 141303419117745) (lf 846764697184600096) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 5436219409) (lf 1106040) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025196665124454420) (lf 8855464071760653877294) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882121) (lf 1022431475360464928) (lf 66526426882121) (lf 66526426882121)) (node (lf 13872496543863466164312) (lf 7674692312553558081592) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1269787) (lf 1135009369000722439) (lf 1269787) (lf 1269787)) (node (lf 9224218816401005428890) (lf 9297996782744185028662) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 57731139018789) (lf 17181016076) (lf 57731139018789) (lf 57731139018789)) (node (lf 3293449) (lf 2097246) (lf 3293449) (lf 3293449))) (node (node (lf 10773132748219717271556) (lf 117659421818926) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 8486466154191170060422) (lf 8486529196882861523002) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 614443) (lf 7969714098252183502870) (lf 614443) (lf 614443)) (lf 3227975))) (node (node (node (lf 1187973) (lf 3506557) (lf 1187973) (lf 1187973)) (node (lf 105015105904783) (lf 139653412798566) (lf 105015105904783) (lf 105015105904783)) (node (lf 132506252353737) (lf 9372081019704308629600) (lf 132506252353737) (lf 132506252353737)) (node (lf 2023669) (lf 6936768495413189017636) (lf 2023669) (lf 2023669))) (node (node (lf 10403094675) (lf 1008901982968873006) (lf 10403094675) (lf 10403094675)) (node (lf 30239992635415) (lf 8855256909476329340980) (lf 30239992635415) (lf 30239992635415)) (node (lf 12765696389844703002698) (lf 846777891659677752) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1711436586065756220) (lf 972878680890736696) (lf 1711436586065756220) (lf 1711436586065756220))) (node (node (lf 10403094669) (lf 1026938371710943318) (lf 10403094669) (lf 10403094669)) (node (lf 140200551833775) (lf 8265123229802647207990) (lf 140200551833775) (lf 140200551833775)) (node (lf 108203214782563847118798918) (lf 7969714093854136991758) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3359007)) (node (node (lf 88858040197222780681601030) (lf 126455917625396) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14564270277) (lf 9371927886321861476428) (lf 14564270277) (lf 14564270277)) (node (lf 7584194661) (lf 140750240268310) (lf 7584194661) (lf 7584194661)) (lf 3539285))) (node (node (node (lf 10403029131) (lf 12080021511) (lf 10403029131) (lf 10403029131)) (node (lf 131953275027600) (lf 819750797746552878) (lf 131953275027600) (lf 131953275027600)) (node (lf 5973368901) (lf 1022413881831981068) (lf 5973368901) (lf 5973368901)) (node (lf 991349) (lf 11140841510) (lf 991349) (lf 991349))) (node (node (lf 5838675991) (lf 1035926879268028468) (lf 5838675991) (lf 5838675991)) (node (lf 66524279136309) (lf 8265105214304626065460) (lf 66524279136309) (lf 66524279136309)) (node (lf 8523620447) (lf 1556579) (lf 8523620447) (lf 8523620447)) (node (lf 1720444884832075870) (lf 1153040264479834172) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 2214780943) (lf 1026943869269082208) (lf 2214780943) (lf 2214780943)) (node (lf 97322144410151951708749891) (lf 1035927977907241014) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 66527500754985) (lf 972855591146553358) (lf 66527500754985) (lf 66527500754985)) (lf 3277107)) (node (node (lf 3825541159) (lf 112162668904506) (lf 3825541159) (lf 3825541159)) (node (lf 14698504387) (lf 1135019264605880396) (lf 14698504387) (lf 14698504387)) (node (lf 7584210991) (lf 792718203121172506) (lf 7584210991) (lf 7584210991)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p32049 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa2415d4789902a20cc3c450a3850e0bf417050878b9e191a41dc84908ca20ea7c7cf8f0cb9025602a908701294286305844f0c81427e02f806304f54276304870aa137181c2b550999dd638de734853f1dad386601c803b1c3238dc29f8e2ca12f3e1c3d4509590662052849c6d30dae09541b250918c02157a39dc8410e760152847c44120e341c402a507380aa41cc0df508d9026212442d508b84a207ca3acc8510eb141e609b90789073216441c865c8ea3214c3a8508980aa0244843c7450e7142161df843288c31184039508385c621a43c8c8490f214206345907f909220ee41d865c8f0b21643c2507d8f9a1d164298744a0f704e483cc0cd00e541de1c6848692d725b44b58072a0eb01540e090738ed21ce2838c73b10821f3a3b5c8410ed541be06380729ea73d4c1b8506d827601ca08cc119024e127a835cf570d0a16bc36d50698656418c273506785f20bcc072812d0219419636a861507f61c4433584eaa0a31b5427784ed0b9a41427fbc6d30c2e3fda831c7a30f6a1fe2830c6d30d56183c385505f8d9e3d3a7c1c5190fdf3e0c3f7422b845606fa82ec0cd034540ae815870a8fcb21243f2505b8a0a1bfa431c7b50f45207e419881e8f33218c3cc86fb8d961bec32b8326a0b31b2c35186faa0af215443288630a0e1be282ac8030a2d414e7c38854a0a319ac3884fcf8d9e3f3a7cdc6cf028e3d5419485bf1f35413e23784f509bd4136367814709f2138a825c0d108c601c414150499fc6176a823c8591005411635086010df1410e2e8867109e141061fd85daa07f18642ed503d9e8a40ee10e831ea0730fc420a503787c201ca81ac5710c810aa636b8f4b067e3d3415382a91fd940ce2f687229ef71b5c37886f30cce3dea18ac31500a93d2e36b85d9046e08e47a5503188de127a817c6d706ba1c3a816c5ef0c8140ae3368338904f17f437c45c1904e1702814c6090e11409e30685daa04b1bc433284eaa0471ab43844feb8d921a8c37e44f38dae19d415382a91fd613ca810c6d702a213bc27685d90cea0d02397c72f10ad3f6e36683eb0bd23f6a80fc2330bb5407636b823306ba185c388866d0681406e36b823306ba185c19c866d0e21406643287eea02f066c28c5015877a3d22809c6090e1d404642b88590f55377680385da9013040c6ee47318e622022807c0e50221135625c849e89a3134403784d484ff087c13d427d84fe01a413e500d813a10ba259c5e9200912b6259866b0959402e30290098d961a9437d500787fa0fe401450058d961b6c801cfc51ffd40061de86b10ade10cc2148261018e02aa7ffc6cb0d42180437d45678a62159a7fec5370c220ef4358856e9ff717a4372c6850dc93fe6389870a9fef0d743854ff586be1c2a7f9c215041e1542411c5370a7607ca39ac735104617027f8c5c110aa219441147f78e621fda7f7c8590fe13fb62008feb87fe00a27c0c6f91f021fc27f4c08d071203b40144fe78ae615827f2c81d10d13f8e29c853b00511bfe36586fe8f9320cc3e44fe18bea1bca7efc62510ae21644164fdd9ea220aa7edc8670e5e1fc4431873510aa1b6c32784de9fb317f47ebc6cb0df53f562f985da9fa714d434785f10aa13f167e38862903b212440e431986321702380c7011f8a090a7e8c5c10fea20cc4134fcf851a0c9a7e6c227051a0cba7e5c12f02151be636586f89f931fbc7e3c86510a91dde41987769f8b1ddc419886a8e7b037407d431590521cf216bc2eb06290b36166866705ad3f0e176831c9f83038c07086769f7f0a6c19c4fbd82161ad40864fbb85320bd27a4c6b31e913ee6336867509553ede01b813300e53ed60d781ce84b7096c19b81b304753ece3088fb187e2176a7d7c3610c2e0d8a7d6c3f50bb53eae02683db00e53ea672d86211c953e9e29b86d30d5619da7d2c15902ba0b527d1c16502d20b523b4c8530ed13e760258f9c9f3f083c7cf4fa1826e068a7cfc04b035e07d27cec1f5002601ca3dec8510f79115622a80728dc71b243cc87a10e6a1cc442a87f709c2138c32785af0dc53e6e32d84e49f331b442f8868f0ddd3e5e1f280729f2b3e443718f9390aa1cd43cc8837064e16ec32e4f918b5616c432e83271f1f20ec424879c9ed71b547b54f8d80ce134a7c5c467097212727c4c61908653e1e43287989f0b1b2c14686a5065e3da437d4f8390ca20027c0c72f10cd3dfe3658605044e1bfc7b4832a9efb0bf41b94f7b8b920ce27bcc7ef08d20e5c39a87d5090d153e29a854e9eef1ad433b4f758daa0fd427847b38da217d41fa86f50cca13c2399c7330f653dce0a3832e9ee33d44400418d82060632370c6e10b620c9a7b7c39b00513db636a84731ed70fec2754f658daa11cc1fd84f28f371b2c7b2873510aa3d843cd872f10ce1bf437f864d0b521b727b0c3290ca23d827b4c8671ecf21643cd4f658d961e6443183290cae1bf27b1c289064d3d8619585b10db93d7e36587ef0fe21cd4397885510ce1b6c2d486f8904b15c4360431990b2209218bc31900da0c5a7aec67b0bd21b727adc4bd0d3a3d6634083090d853d5e366846909bd3d56366814706553d4e3d48f5190ca218a7a7c6a50df93d362788675067d3d2e278847908f600a27a4c5370c2607bc2b74f478d5e1c427a2c06700da0a0a2cfc227139516762ce80710b3d) (ReplayFast.packedGroup 6 0x447642f8731211544363e487da8efb1f9c3be50f78cf61a7487b84bb1eae0ea43f9910d0ad1446e10a81f0a2331a1486c51178976127288ac5f10d1e1bb2889c089085944463f08842a21f0f9c793510d8fb215c435f439d8be60e742a7510b9072219a884c2fb059d43a62f890e8a10b0e5c8425107810a02aa882c72f1089440e09d84daa20319f42ba86c0a1ff08842d250fd897241564299054a1f70d3c19f50f98cf6130c42988450d8543de23784bb1eae12743f287f2a1eb08cc19c47a38f461fc2879c575209f179c8275085a10a3d8a878cfef1ec540068008f42a1df3f2436e50ed841a07fc41e48539fde1cbc42950eb804202aa3acc1050eb21caa874c68f0a9d439e2e386eca1cb111c1f8842890270fac40950e38c2e408a870c6170e1d437e3f78516a1bb150486dc4870fba205a86cc5e90db5435e33d90cf8bd2433c7e486daa1ab130c28a50d390063fbc27050d18bea1bb2867c46f21870fac26f50918d5a4092845c19b0a2d168610f85a0a10b121c3e987f2a0f30394085506b8cfe130c35f5069895a12ac23b810aa0cf11cc275504f872e1502815c4bd0d7d409630a87088857173421550019dd21af479e4ff987020efa7fac06901113f1e2ba86be9f231c9c3954f7389761afa7b1c3eb1ead3d8630890009e9f01148674095805a02527a6c6cf20d11c06365870090cb1b247ca46e18d921b82044c0470111005e00b908490b342dc83348538d9241aa2d6c5ad1f2121463648f6090931b5481248478da640aa420c6d71e9920fe3678f72907b14c486148378da63f1a419c6d31fe920c63678f62905314c484848218096422a40dc21d20f108ae018822a90271b3482742d7825a0b5a408c6d31ff1202e3658f4e8acb14c42b245638a62158a195c6cf06551506297854081eb00bc07a455f8a62157a0e0c031038106fe01881be873300cc1cc4091805a0242049c02d012504160208104814300fc05041e1808607820f1c04303c5077e02181de838700c40e141e5808607921d7c045075d0ec602283b0875b01141d643b3808a0eca37ec6cb0df9158629885608faf21643eb47ff90b220423bac8650ee90dfe432837e8fc3219440d47d190ca1f823c6c8650f191d7e432875e801b20a400647bb90521eea3a4c8290e911f0641487d08f7f20a43e0472990821ca23dac8410f7d1e563da87948f171ed43c547658f6a1d923f3c80b0fcd1f7640587dc8f97202c3e5476390161d8a2e0c8330b811fb641988308fb32124423478790921e1a3e9c8490fb11f1642488128f4f1e9c3f647b98f4e1f4a3dbc7a70f891d063ff87408f4b1ffc41047818ffe1e923bdc7ff0ef51dce3ff87728edb1ffc3b6473f90a61cfa3bfc8530f7108be428822e8e4f2144393476f90a21dba32ec83f0cb91df641e865c8eeb20dc32e437f8f6e0dfa14bc77f052d1d063c082968e7f1df414b422f8eea08ba02ac74100a91ce639f80548e6f1ce402a472b8e6e0152006c72b00191cb6396800c8e531ca400647a38f461ed443786f89fcf17ec2988fe68fe314140a383290cb61b2c19585bf0cae16dc37c886710b21fc427343278d9e0c9a197c6cf065d0ca63678328865b1b3c19646db8d921b6a7aec6c91eb9138e36684e289cf1b3427344df8d9a137a270c6cd09c1139636684e48a8714bc2a145458a5e15122a3c52f0a8d3f2e0248fcaa13714dc84d50bb889242ea85ac5ef216942b62f790aca0271b4c80950298da640a2817c617205d408e36990229f7b01247de4ff38a6a3fca39ec0370e79403e024900e9fc31b447f04fbf8dae3efa7dac20f1f69096e045825a83e3012c0f841f3809607ca0fac04b03e907e602581f8877f01341df470d8da61c32385c6d30e151c3e369870e8e131b4c38447118da61c427a3c6d31e8d07de02581f6839f00e40e744ef8daa13ba276c6d509d90d0636b834089d71b5427544f18daa13c2378c6d10de106de29d81b6871714e41c5456f8a6e15ba086c049021904460248110821f012408740ab808e02aa04dc035013503ee01b80fa8217012408545518a6a15422aac5350aa915b629b856c8ad714dc2b545698a6e15a20e6c0390399075601c81d483a300e40e841d38072074a1d0c03b07410e7e01d839e874b00ec1d243a380760e8a1d3c03b074d0ce636b833886771b5c19d433d8dae0cf219fc6d7067d154e29a85528aaf14d42ab46f58da21bd2379c6d10de51bbe36886ee8ddb1b4437650438daa410a411c04b10451c9e393800ca19f02fc8674e5b86de396a867c3c3211d022605580870112176a866c05501ea1d4439c4e8183ba15e474050cb94c609bc4e650c98ba608e411b8677218f11d423b80289c833904763836f1d3143160bb817100fe026a861c6010ac1092e126824b05e54306023804b04c942fe27f8505186942f602684aca10b00841fe9084a177182c85cc3f1085d42de024804b05f137ce6f98dc1030a358285ac60b0892191a859cf51101d411e29886030d4e42ca3ccc2270f31215e8238856a16707742b047998c0a1b243cc50b18d06179436ec6c90db942be1a3888aa15b00d401d8459083d42ae305844f08611b7e36486de9ec7089c7b150a98c16113c323509d8c0e190a7e3c35b21391e6636e8fc70f31429e0cd8372a14b21843998370a0071b2480186dc902b)) (q (ReplayFast.packedGroup 6 0x1d76349855688631edc3ae442b885610c23bdc60f0e2115ee39c877b04e907060218031034a15ec0f0876f0ece1cac2c181c0a55f4abc2d252a5a1224a940cd850b09a24aac729524980e24922959c071255f01b4269521d80da4872954c13903454a969548f3f254a4aba958c6af20494a96848850b09a1461e09c918725494abe799850d1e7542e630a90b8a55b170c2e6841aa553424430d850b019e3e840d1806d027204ac95482831d694aa695492ab898612e451752a99dc23cf46f283691dfe05740c38e0ca54f01bc0d152a582721362951c57318414a867c3929f8f520dca83ac6211e8515ee018857b0ae641d294ec0cd050201b40d14fdf8bc23f7a94dc3c70e754a660388280a0233df480892978bc21a1c1a586dc844b0f4431082430492089411480b31f214a56359861303de15aa949c7ed0f5d104e34886f48823104420985daa5230fc420d525f8182497a947c0eb0ced1dae3b5874701214a363b787668df73d447c386faa5171eac3d48f671ea21bea944c6730cd20bda943c6cf250a17043cf886b0df54a16329865925073f5c7b483269fbf3f7c36d5281850e0bf415d5037807640da004c31500aa1d6c3db810500120eb293fc54d074d49f636b92390da2279436b86d124f70d14507525f80fa026a920c60b089217bc1f89237085210bc92f86450442490436886d70da61c7c9298fab026e14a2929c0a706c94906224860b0bde0fc4217924124a549e623984aea4ef121c93ac7d7108949ce3ec86c0a4e31f9c42651598a024562937c69d097a13d424e526d868e28c2935c5a91fad49a634f869d16b5499e3ba8842a4cb0a344325263a11a1502930c657064d497e305844907e210bc2f792412125496e17682e9213549061f885ef089214dc29a925b089217bc30592410c89497609982d49a1b3434669855d1a39496e11085a307c21052849c0c504aa424c044525985d6043a92bc06900ce0c7a929d2530bb54956175812d0639494e043825f07e202ac060841aa4a30d1c506524f8cfe1a345954fe5a18e12ba414c6a11ffe3f94414524d844e091a925c07d01554926037831c9ff30f547fc5241843a0fc492052478d423ffc88092458fb221a2921c1a5037d4906217923f84aa031413d523d8bca28a291dc19b06ed48e61a3834b13a548de01d8035083148d67b885189eef1b5c1508f76a4370a8490d52338256043a918c61103da15ba904c2a105e9135625c920909a948be11991c8a45b0d741198ff70cda0d02915c67b0dbd48a630a91fca35b119c8d6522785420d6c8fd91fca44b0a841ad833aa44712e428b52218bce473a3a4c0910e921d4a90fc289068a0ca290ec0670501486e1ac921984660d0290bc3eb0815485634c86fca42704fc19f521182061aa4902484786ba211a907c1ef05f148360eb8248a0fb41f4049520b81ca0432904c5170fa22002903c6550b6a137a902c2fd24070a1c171520190da217c37f86fd0b52193436d51ff828e47e28fec6af06b61c2a8fdc5cf068147e61a38850a3ef089c7aa51f5854219da8f9c6992381479e3fc87f710c621b48f347018c0a1c028f8c6110d620ef42b451ef87ce169a8f6c28720fd47ae2df832ea3d3051c8e951e78dfe1bf42db8657065d47962349158a3c70d2441851e18c0a1bfa8efc6850dbd20ce35786171065477634d907ea3b716c436e51d98a6a475e3498676865b051c19651d58bca29428e9c46909c1474630b835d0e21473e1cb8546a39b0d3c14d915f238d472e2f48a1ca3930d3c7df51c7869e468a8e2c29b21923efa7bec34b1ef9470e18286c2a3831b6c8dfcfc50df946f6864833ea3771ac433b51b9888e0fc48a7c611229d46de2f991b58d26153a8d9c5b909bd46c603e8028a35f1ac42b751ad820646ae25d849ea35312ec24351a78252042a8d2c5310d4e41fa8d1c29b067546862b8856aa33f0a340a3832f0b7e41328cec7d90d85466e3ba8854a33301c403684daa32f040c35484d588ce13528cac67b21b140c60819030a327040c3549030a3230a34194518f8dc60ca28c6c12f021d41263c5865c83ef084c0fb48478c2e08cc423415582aa054c19b9048a31705441b151898272136c8c3c06b034546162df84e6a30704dc18e51818e6221328bfc06708c545f614d82d09aff378c0bf8d7ea2f704ac085511788ce445a8bcc06709b545de34290d91f923d8a8bac5af0db545ce1a886f4a2e30544154516f82a23dd28b6c7d90f3945ae2338486a2d31a8c25c91678dfa3dc428b5165853619da8b1c6850972458636f885790ae145a8afc33f04660d9a8aec7d30fb241fc24482ad0d85456e1e8820d20e341c421f51598d3219ec7af515790ce1cbc36d51558bca1a0c36d5153a28a3d8a89ac469226945461fa84eaa29f0ef4214514d8d0a1a8c25c914ba276145a1c2c385073d4526355860f0e11451e1b18f10a28b1fdc43686fca2871a3483f51358d0a3d7e4298f5f09be219c89a514190863d4437e513f897a145a89ec7b50f9d44ee40188010e5e3d4489cc6db0b521be289bcf5109be44d62da86f8a2670e5c2f3868908ce121c3ed87d5212a1f442a0849d226315c41d48568a25f1fdc27051239fe6448c0f8512d8ae244ae25b86bea2533f1436e51278c2615a2892c7dd10bd448e0d78550a2431b7488fd0530651) (ReplayFast.packedGroup 6 0x204630488109f9b1b3c7e648378d5e20da060c0c124954b9610792e4a6ab0f549aa477b8d561dea7dac0391f694c7e98f8fcea82f1aac88d5415a51e02340ab5407868a09bca034d6f82fe06046b75413869609bc8529296a8230d6c984540fa2ae40229f2c29f27c950368949008a8171e843fb84e4a8130c1436048158d022052a03d2eb2721501643188610dbd500e7c38326873b16641ce5401a75a15a2941c5a90b624a0a9ffc6b30add4ff61f384daa0db087483653fb8742008404d53f9843e169a9fbc8390f1e0b821d1c39f27820e8a3adc3cf017e1caa2b6c3e309ad15362fa86f4820b0f842a640098d6215b2000c045092e002400180010eb6041208dc04102361cea8dac1cd236a073a9fac07100d609ec3068282a7e7171c21753f18c3210b293fc3e124fd4fbe10e921d06394fb62e785d908654fae12f85da9f2f087c7cb53e9811a4f9e04585daa7cb0a7401453e38c160fc42f785da82a7054c01453e18bd20fac20451658dae45929efc14d02923f8a9eec5ef07e242ec12cc25927b7031404453d984de18929ebc5ff048d4d762f8935ca7ab3efc34893d38b921bd29e8c8671ece46429e7c507279d105e20b841b0be64d527b8c2a121e9146e4138f710a354f3e405818d279b1d8c43650378bde087c31e903708294f2e09682eb02154f262158ff9275a0fc4308842ea78f0e7c9d6838308514f162f585509bf705f46fd458f8f4a163a947c0ed251d4f0e036806903454f062f98550879300cc1e48314a77f0f6403953bd8f7210f29ddc2ab062d1ede3db8054a7731cac3de83b28efb0a1c3be53b78c66169a218c10508620ec22a6c54d0b454ed609d831ca7670f841d153b182764ebe1f384d6a3af0a648eb53ad87020f541cf40938172101c04953ab80ee024a9d4c6ad27250eb61e183aca74f088403953a5a58604329d1c0dd02194e8630a870ea73f0f8c29084d8a537011494d401980220064039539d80ce01ac26d539b8c2215aa041c44709a1020604080830bb549be107926ea73304bc905507d879202cc203807520fa10fa9cbc423084e176a9cac3e30a3e118a9c9c6150e21492e30c924aa7230d14418538f8d3a119c33f86c310861f44250538d8cf61b729c5c6a505fa3d4c7eb50738bd6428212cc24f04b2176a0d2c1a5008641ca9c4c77303c54e1e0728fca9f1b01ac7c65385803e02aa3dfc22104321542001c7bf062a000c1d64f9781a23e5a654c49719514e0e0428fe2a21711a488543af8e9e1ef41d7538187c610a25f9c57317e54dfe060924aa6fb02d49bdc07701214a8e29a8537184e4a8c60d525d862e497418e5379a48a3ffa641c0b5017a320a9bbc5cb0ba210a20e8c2c703a14dd69858624992b325424b8c90984301bc038831e983f14d429b8c171842160460f52c78bbe4b1a89ec49522794dce1828ad883a314d429d81d0997714fc65d4d2f8cd219c42574d219a5e348435e8cf2a6e30f9c2d1536f8b7e139286ec5e7072e43729b6c5350a720e8a3d2c7a50e714dae7b38326a6d30b7464e536787ba0e8a9b2c76f0e55074610c81d0a6c71a2c29f82baa6c31fe44318328a6bf1c4c814535d8d1e1bd29adc14f029600a29acc5fd0d323f5a9abc50109ee2e725cdcb9b09f62ea289ec3cf0a1a0eb489e843ca6ab0e041d1535387b2135a9a8c3fb085d12a6961810a894f129c25486768e7b04a439e526f835e073219cc46f24dd0a9e15382370671446e2b7911b0ad14d3e2ab821b0a9d4b7633e92dca69b03240688418a697030c883462f8c7218bc2ed534987ea13ba279c67509e546764058305233a21a29a3c35b1e8d4d160818de6a5f30e5c97c5343844204dc18f534187e211248a7533f8986415299ec8430d85192e1b586c28c93192c2e18648a67717bc22c8640a673410c2ed53378256043299acfc909c94cce36d9331a20a1afa997c3bd23e24c9425a856f1f96085401181f08383081c0e0532d8206370a995c3a9086a10a2994c12d021d1f863f0885489e713c420084f2a64f11cc2555325877a1ac425553238b021afa7d9c5371f6547d636b91f4a6433d44822531f90c621bc7eb531d87f610a298dc7130ddd4c6610b827aa62f4b6c35f531589f2422a989cfd7262316dc193530f8f0e1f6483f82bd09021b0a986c6c126171f64417481586122052984c2a106714c1e2c08624864b16ec1928838a60b181c32053038c12408a980c6bd090d4bfe9228fd6a5fb0c241448839108a1b02824d281050e412297dd0950fe94be62a0840925ef1f2c40b52f584360752979c3e1074d4bc61438774a5df1c6486852878bfa4a1a976c38d08114bae84b8370a5d31b4c35792e7853219da972c1af03e14b1e2fe86990b024b1c7eb52e3888e40e2884c86b10d242543ec85430d8206e488452e1827e1e6a968d2d110d51ffe3ff882ca4e749cc43452df8b02150c96d86c0a5bb16042a052db8ffe211296cc13925af033c0d152d59ea23f5a969c29f01ee0b42968c7ed0c494b3e34383490db94b367ee86f8a5970544964c4731ee9471636b91c4a58f3f7431152c58d0a1b6a961c0e901ce19da960c23103d64afe3098262a57b008c00f80c3025602ac0f4810a883f107c2e38416a5770a9c11b833ea57302f43e7843ca56f17242ec841a8c570f9423186330c56176a95ac5eb0b45))) (q (q (ReplayFast.packedGroup 6 0x38d40c38db88bef1c542fb90cb06ba185c7a3835d0466472438a8dae8bef1c542fb835d0466185c8e48def27923d1c57053c986ba08cc8e4903d1d9537be1ae8e9c8bef37bc0a681490dae52dc199833506b60cdc2fb8715297117de38a87030e0a09f47448317279651046fd910724aa52c4291852502b6460c02d821304323f8c7d281b70d2600a47f285f72792107a2fbc5f707f2176aa5dca6314ce28fc18c8a54a963389c6db818b1ab14956a5981811a8b060c6a24dcd9d6206046e64ff58d5e4e4a6fcc1dd28e9359e6b3817f1b9537be38a8df906ba486c8e38daf862e2b847654d5386b61b5c18b829b067e17242e98d531bde389c0c481871ab23fd46db4d539aa605ec0bc817d1b9e3fd46b44d539bfe06040c18daf1aa63fd67fa92549bf701a4033831c9bf31c54a5b835b297a1c1413e86d729760a6c19f85c90ba617646fc8dfb298605c46f78e2701ee03e40c3810b1b6d37ee1b58dfa9bf31c54a5d870504fa37e4a5894c1298714940d08089085d53060b88def1c4e03dc0c393cb1b6d52c60ca817101ee03e49e5831d00d20224a59817d030236ba6fccdf91d1652c40c48e211aca068404454bf8af21892a5ec34f29772b8418b8b2984fa3a22570cae116520bf45c44ae1860a2b82a5cca67060a27eaa5bc27d1d3952d6223842ea9673a2c6b493cb02fe373a74bc4ed09de19d42ec833e9bf737ec74b54b19bf205f474554af8d263dba739c1dd1ce552b633584f0a4330d7490c54a58d120e5ca5294ab88d252aa9a2c50326894b7e2ef92dea9570fac27254a98d3e499ca2554a785c61e3442147ff8bbe160496e87ff0c490aa6154871ca94b4bec2a354a1a796042c07c82d0a91b170c2e6841487070e0c1d242a9a91a0aa41a9827d1ee25282a51c21d0639528652b8a6514d227f4344944b1096425496e838d072e288c927c5f525c50c6634485df0b0211a41cb83eb249e1502154c2a9027e0d4c0a88a5714ca29a4520846906321a442a68a23072e0fac96e924fa5f6139218cca6914ca295c2c0868913ce0c24a508f7117163acca188e8885530d4ca518353249e295c46788cb14ca279c53482a9148252841508f71067e273c11185c9171617fc36685810bbe14bc312882f105a1f1418c92dd07d60e349718a22a943295c2978a6913fa528434f828728e1528e14d869127a74f4c19f54a194ae2994534944b13f9527e2ff8624a91b52349ae871ca93b07241674f6f8be6153c7b785509ee30d647b852eda5da153aa3dd46928f60e7a9dec383073d457e8af833a80ab4ef402a549b8d3a12ec36154998ae206e42a84b8ba8fe29922c7c3d10b1d2b8e5718b2b05fa2e2aa4bc13501f5525602683bb0051524e233869d09761b0ca43d4871085524610981f2a91f01c426b503ba43a40eaa46c3530e39522e21a841e84c7186413151138b9e174c2ec9112a91304bc08652bf83de4afa907c6b3241d50f6a1e84eaa90f33bc6758774a5eb184c0f581b725ea15aa046c08d00fe106aa42cedd1b3f367c2428ed295c70c241828ae2a90711a42725275a4ea1afaa40c0d105050e261c4847ca8ff09bc4e74fcb9f9612d2a3ed34f0b4a153aa3dd46900e20f840e68550a8f34c242e78f46a8ef12ec76e54758d3617ec2bc856122221b02a39d30b281151c6422946f8d9a11a441c4ae186122b82a36d30b0d7d51ae18e82d289e73d2c27983409edf07247b754698aae4d3c0e64feb8a0e3faaa33c5050df9519611083db0b4d1e4e17082430eee1e4aa31c12d021951860f786b3252a0bcca2fc57105f61b02a2ec2331f7d516e13792d0a8b3492c087812905a1515e34194532616512aa2ac28d028e11bc7c79190a8a716049ab54518d4a3d447c38fd70b6e3f3a0aac3f50bde0552a27c23103d206daa26c5e50d06150aa25c58128113fb633a829f1fda13c2a24c6990cf61eac3d4872f1ea249ac36e53578bfe4d5aa23c3ff26b613b4277847b288b1004014544383da06da1ffc47907fe13aaa04c69f2811510601c8063006e018418e82cca87f49741675417804e0e1ca0b543d8ce2176a22dc1950a51115607c845b08a950ee968869906d250daa1cc60b085d50de2c09435a4e64d62a19c17f048d50c6610942f8442169a968c5fd0bbe4d642c092d0a85b47f42e79410a08f15d4823542b868e1b7442a8f870d4a3f3c2db9128a80721542db9402a85314140a386ff0dfa16dc2da86551e99509e3458581281950962399150a8470a8419f48498de6171c424530da61a1892a0ad24526b144a68948fd688c3117c230540fa59e414c8f1540d85fe1a7c36051bd8dae46f20aac6d702a93d8629b8f608bab1754a0a53d98bc2503a9c7c5e1281900061e2800080070114001519d8d3246728b4c4fb22d1432636b90c8a63f1a9498f516b8d0a45aa9abc5e127b12e6e25d938e8b7b4d5c5cd43258b7a0c92957c3e7255d4a162d99284a35b1aa48d650fd89ea43f23d1c5050f4542163449084a82f183ca0b54218bfa40228ebc53523ad507e27f880aa2031a6c880437f8a660dfaa0ec3df09ad041610d810488270d5420953d586a24f529cfc139273d506e09493a2a8331ab48e8524383f6490a96ec5df25b948c63599230a4b3085c0e7524b825a4962876c6a121d9472e2f091caa3ab17848ea483d8d4220f2410c2111041) (ReplayFast.packedGroup 6 0x4fc27754cd8d6607bc17b5465a52a51947a454c3811a186c38e94c3299717d420954c9871a295c9aa92dd1e92425452f884b2201531e2b88579252a297aa62c6570651530e046861b0e3a0d543e5ca2326ba295c1cb92dd102e1f74a6187cb1481530e33f8f6b1eda11948d48a32a983111ca5ec619085149d633f855105a615c407892749ee71a747b954bb80de52de03685a6a4eb49d424547cb8bbe11a433f83eb072e0c6496e813f102e1f2c3ee840b29671234047817581e205d2192c08d064a27f26f7cdef08350c960468305296e52ec1a182a913ce52cc824813f0f3a3f3c192846908ce29047b28a32855302341548a10a97752dc18b8305011a0aa450889e7068a3b0aa5bc08d0c361c743488355296d52e63ce84e50b7241fa7a2cf45294552de2a6935d144647dc52b54b5828e529ea3a94aaa7af1e741928fcea6eb177c2c09375284d4c3e0eb82fb05e54bae113826f25d60c9a6dcc5310d3651ba329c4690bfe089c36785e3295636e4329865928e9337e30786ab0ad5029630a93c8811b0aa4046871514ce1c541ab94a7014a1b3c144834519be4e4490f89cd261e4f5a66fc3090e2e1c543ce8f870f520dc48658cdf29530d7c7764cdf86120c5c66f8ddb0d3e27eaa53c71513c941261a2930706e209cca0382890cfe52a2192c345260e0dc413994b30d3e501c14486cf0cfe16ec192865d20921e3c422878b294d52cea038345051219fc983919106e21e7413994a98f0e1e443ec8815294f0af407981c0a8eb1b3c3f987f920fe218ca05c5bb065d4c3e1a28289061219fc34f930706e605e4171878f0f2a3d9c3c2884f1f9e0af4361848106494c1e34f834505120c2436787ad0f56376c7b385bb1f9d376e33f930e83831a7ca0481c12145231e08682f690130f7c1cf408d8e2a0aa40468a670e2e09f47a387170e2a298c38b827d0e2a283c46389fb0e2e1c54a3a8ddb284a2022463c27d28164c1c1ff88c6a93b065c95cc1990e764ae26dcc3eb1b714f261f894b4811b4f2404682a90e2a02945338f470e2e1c54a0589fb28eb298c9a4867f0c2e1b4c51f8ddb08d21ab4202871114aa14d42f9946d87e24faca5a540ba60e3d946ed5307947e051c98353c9811a0aa49e453e7a54246429e4c715014a4f249f394251e8e299c6edd2690cfe28c44fd94b90976040c1468ddaa7cf1c5453387170e2a298c9e488090149105e20f83d5082d202633f8715147e11a440493d79e8e27ea404ca3f0c2e1b4c16c840514aa14d434985f327621ab4381900f1462140c40453c98e2e1c549e48a671e8e0ffc53188c78cfe053c46388c3144227eca5c935b27ca47dc1188a55039206dc0eb81eb28ea29729e4c71514ce029409f87151e8e28fc983c9fb08d219fc367828d0d3e2884a5587f30ff241fc4319306a763175494785db046a055a983c5bb107d47de33f839728964b6c96e4f478c2e0d7c7a344058a5e1b3c14694a8811b0aa40468404a357026404b80aa9f9b11a40a383eb28163d52202c0a5080a3eb61fd84ee9edf075c2b544058e2e1c548658a3f028e37f2052c715141d0236154871514ce1c5438b808d014a27342028a629b9715c47b74405a2a21194a1290cb027e283c1138dcb080a0cac3cf879d1f0e1ddc3f287a927ae0dd4518818302fe115634e91aa880b17cc8a886750cca50941ff814f02960d0c20288c711861efc9ad8f6f03924ec47d282d508aa14a26e5c2272196372c195879f0fda4c1a6e5d0cb0cfe49b452a93070d3a12ec2c0946c814b1c5c38a90cb011a273438b87151b96298c1ff813f141e089c05282fb080a0cac3cf8f870eee1ea49eb837503063ac2202c693029e0d0c46388c326b64f94a4e40a5844e04fc05292eb0655029611386cf0bfe1a4c29a814f029619fc09f8343144202942f188c711860cbc7e6935b27ca196c32c865713f6072497482d508e603c451884bb0d86212c42287ed0b821f5c31384050919372e38b871514c617fc5108fad14a90296137879f1f0e1ddc3d493d706ee02740c194b31d3d023638a8717014a47dc51f90cb1b960dc49e485350d2617cc04653cb888e4a42046c6d329721abc9478157088e02329e4c61524a94c1e53189cd14aa17fc2ef93069b971eac7b38dcaa3ef1c5451f8715027e2884a5587f910c6372e50791f7139900960128156814b1c5c38a86d32196372c17d836b1d3a0d84381870505324f2451083f1296a495488380a50a6a1a4c9478156a7930d0c09f94bb0d260b440ac8e249b971c5451f871721961b4c6e58e9d06c21c0c38293c923ae14d434985f301da17549f38156a7931c1492ac44707e210a4a5a9355220e026420f4dcb8e2a288438b90cb027e52ec9e485350d261eac92a8e8506ee3a7c0c08dcb01ca04b47decfbd2725495636983610e060ddc9478157010a4954a5982eb030635929e4cfef295628828f6c36d1c853f462ff826f1f5b0e5c3ff4df18bde3eb26f7c3e909c9376ea5386c29b831a7c8f64dbf8d62426a6ddc06d00ce09ea6dccfd129550aa615487170e3229aa2fbc21d04f50aa62fb82a89abf36fc0c58d5e9abb35746dd818b1c7d36be1b68d489af303949e54d619ac237040c58e549a9335e46ed81831a9135e60c0817f1af1351e6a38e351b72062c6ad4d6f83ae428a6a3cd6f1baa060c6a34ae19be2)) (q (ReplayFast.packedGroup 6 0x4d5a005c08d0a1629bc43987410a661eec186830b06121a1423485e10db6216c3e9877f0806215480c885d0fda1ddc364945326ae09bc2ff80d90ae2162c2bc86bd0d72189c272848709120e3406b800b177e46dc57545338e8221cc29987bba9be26ea3a0c87314de100c046850b0e822b743dd8b2e9bfb0dbc7214b2f8d0a178436d8855203211a427284e10b6a0fb45978615268e2b9e4dc89f50d56474256ec30d06160c2434284690bc21b6c42d87d30efe100c42a901910ba1fb43bb86c928a64d5c13785ff0ae2162c2bc86bd0d72189c2438489071a0364272813f01ae47ec0058add236e2de206cc5ff08d216fc2dc83ed01b11d0604686850bc21b6c42d87d90b2a14cc3a047bb827e40748fd89b88e8318549a389ed283226e2299c23d04fa0234299826f011a1a142f086db10c21ccc1228eb08a6717fc34285e10db6215480c846909ca13842df8ae6844b035c07a400b8d5615c4307856b03ae17fc1cc803f0166089439c853300161d043ba477f805e00cc24643998c1e1aac906856a848b05f41bb40d986121a142f086db10b61f4c42e87ed0eee2154364945326ae09bc2c586bd0d72189c24384890eea0e6406c877f0f760a5c3e681ad087a02cc1224ae78d0a178436d826f10c21ccc42e877715cd2cbe2f086db10b61f6442e87ed103e15e434d855f1fbe188c35f8273227921de2bc869b0d8121ce537808d0d0a178436d885b0fb211a4182869f289650242ca86c30ae2162c2c68579099221cca68813f203a1a142f086db10b61f64182869f0d8612dc2ca944b05b211a436494c908b60c5c6758dc1136d21ce16c85e10db621843998855203221743bb86c909ca13842df83e90b6a16e41f683ef0eea0a3c1488b2f29a21854369887306ba08cc8e8877b0cd21ab47ea8c1690e709f44398e891bfa37ec0a680ab279121ce139887310ee3e42597c26f15cf0ddc0c1824688b72184399885d0fda09bc2ff862708b60dda2aad3ad0d26155222dc43508b529be04694c5165e524ca438ae713fe3d1c5374ae78d0a178436d88610e66215480c8ae6a90f04fca4391fb85420d6c8fd9346a90f04fc04686850bc21b6c80e9486a9b315e49ab548790c21ccc4dc948713a1524ea6282d9062e1a142f086db10b61f64a0485790ae20c142ca949313ae47c44ef4b2f8d0a178436d8855203252ac59789eb13fe535e1ad8ff4a98b5314a6b94d929ba537e7a389e8a9bb27fc34285e10db6215480c885d0fda3d8c4dd93570ae215e428194d0a9b304fc1a7829b244a486419f822313d61a142f086db10aa406442e87771ec626e413785ff0312091aa6bc6850bc21b6c42d87d905b20c14a2594090b2a15c42bc94c929a328248f88a00a99304fc34285e10db60d3c14d91c724320cfca2087030446531c14d8879138a26fc34991bca98f2184399885d0eee09bc2ff824702f60ddaa62c6850bc21b6c42a901929562cbc4ff834f13d6530e1ad9478965f216c3ec8685060a50242ca85710af2284c8f88a1a95cf2cbc5698ae71ec55306184941294df1a142f086db10c21ccc42a901910ba1fb47b18a6f15cf0d2c184817d06e529be53793570ae215e42818ae6a9370c241b854938d3e0c14364834b050e3dca573cae723e22baaa43c34b061209bc1b8547ba6aa10a2a34c7730e594dae09f8faca68706e4988c2a3289d4bde0a394ab20c6487a30ec235046200a2154c3970d1214bc1f585e3212a1f242e0904f0c3a1022046c2a9011a29a293ac3f52981483e0788488a353089c195439d8d260e7287fc69324e90b2e165816ea08305e41714fcd844e3f3281ed2f7242d3dce6758dda9e47499c2ca4ed388e619da3e5c13f06550c9680c8f871f3504f618980f9020e133c09e42a9811a0aa419287af8e3229921ddc17906e50c960468a6a8553530c1548325011a0eec3e589e706120a241a294c706e21ebc3d585b126d53876013839b28d137de81e87bf063e43fc95f812d046a08c490782a50051372633f8f728f5f0dc43d787ab0fda3d9c9888624902b18641fd9447046250f23e5c9e70612501c4e7478582f60dd22cac67f29350eee046861b0e3a0eec2fa840304de09cc13894c305520c9433f8b8b13ce531c18483450f961a3c9ae8595108a1f5c3c28ed3102a29040dc94250aae28cc1c68d3788ce46a22cac8c9119a0b6433f86c70d82131c264869b0e56025452f876f252a07bc2ca81e51cf234dc18f934302c604b470e8df702f23722769c3451fde3d9c7cd4db98cfe36e23e5c3090c361c742fa94c925c51e0e30c9040894f0e5c96e43bba9860aa4192808d0c361c74368867f28fe279c51194c706120a241a28783148211a43e586e70dd23b4c29a94d1292628cc35a8f230d36297c7a481ef077651ec15184a705ed3c8ea4386c09da7531c30d8a5729920e5c76994d71e451e0e4f3834505120c24a3f94c70cfe53640dc82bb0f061e2c7c3884f0d8e1b0425d94c51466536e09f8f64a9b3186c38e8a23298e279c18494d914ae17c434785510aae0f841c28f6aa9a3279c14488cb119e308492b87bf1f6e01cc0cf94d10372073415d801f0f061e2c04d8f87109e05bc360813f298953462a8855729a243faa6cc67f072e4b7484a8f6d109628cc34e86c0a9af51942ce54d5868a2052a69c1ef05e553469d68f48a99f) (q (ReplayFast.packedGroup 6 0xc1456f458d8a6616343fd87ba90f304fc2704873861216523ddd1df10b61f643dd830913c11eee2ca87ba8ff7477c42d87d923920d3c2e794790e2227dc35683050d731654516458d8d0a0d0c35c82a7116a22dc51d91c9238e517423485c90bb208e409f814904fa00a42c686db10aa406427085030f774ea4516458da3aa472c1cd84151d3a14948f6453384b60d6c4fb869f060a1a1436485330b1a216c42a88610f22406439986b906e628ec23489e1050e370417185b902f2139235cc34b13c1163634289e106961b7a299c35b13ee1a7c182835d0e0a1c0c3698685069e5104299885d10b6215440f87910fb24064a0485950d8615c425b834f05361a7c45b89c9147628b42c68237047243247f2869301fa2944172904703ae15ac52c458d88d222dc19f813f029a0524a5584e51fc628741f485db0be64952299c29b069e510434288b714761b6c2ee91d523961a4c2c690c90a6516364fb8a2d28b24d12299c5351f61064e34f819282031a142f486db10aa218480c87330201064e1438dda80170234005819288b709bc2ff845b06ed064e506819304b705447d641938326096c299858d0d723fd453f474193961ae67a389f88b1b14cc17d8a3d0bfe09bc2f092c510aa406442e877708d227e435782a105e647ec0eb813f09ca16fc121458b85364862299c53305fa272c4f18555869e406a299c23d04fa0b7e1378e9c84b71c0c382835d06b627e44e582fd147a17fc13785e10d0a11a436d8fdf10ba215443085710eee1fb480c87330c4e10d412d813f08b60b7c1ba445b82fa05ec26f85bf048d0b7e1a189e305360cfc11185d9201a091a12dc4e50b7e090c0eb81dd0ad6296a0c9c193204217841ae89cb117622fc137825b10c21ccc1b8834322e1096e34286dd048b0d0c0ec4193947a064c122835b13f109167fa89f883271a1412286850bc21b6c42d84690d921dec0c98287234a296a0c9c77b0326272c11991c913c5091616c85e10db62184399870506ba09f44e5826f06ee0dc40ca83431d12116c6e693871aa5064e16c823d04de09f47428a5b03ee39ca080d4ab048a3d8a04fd4ab02fa3d8a005c08d0bc2002c04f82fb060a064c080825b10ba4e341a18a03284a454433286750cd627a491c90af111e0b3c168944701f24e8c0d782f684b7207c5019151269219d4335867113d2096c3bd82f303ae0e64504425b87ea1b4c38287bb0fda514c9ab857105be15ac12d8fd5140d0b7e9ab85791411040618285e105be217408042df8326090416f446d835e07ca1ccc5fb0af21a6c2b04193860a17841cc92c510ba14cc3dd87ed0eee178413785ff26ae189c2b8857908da1abc9c987ed0bc209bc2ff8627086a4d5c2b887770e0a064c504446d886a17fc2368b388a670e64501446d8c1e064a1ccc30506121784962885d05be0e64236902081b317ec2bc869b0abe1afc6e483a9096e03644f68f47137d11b61ae835b11aa29b4469846b869e45c21ccc2df0fda0c1418482fb28a64d5c2bc846b0ef627d435782a105ea4d1c8fd85cd20ce4e641cc446b8fda4d5c2b8823d0e061c141ad89f50ad615a44f989d125ca155216fc30505bd0e6611e826f26ae09f435e8e9a85bf1fb40e182df0ef63fd45b142df86b627ba0e1c57926ae27040e0cf4713dd064e1cc809d26a103663569326813f002c046809f01b2280ca12819310b61f642ca8a008327454423d8665269250941fa85e1271a48e4857888f140216540a7884b0fda064c3dd945326ae372c503419382062e6c1d48615088e10a206cc0d9032504060e0938c81b31a7c2f0868501b2070c42d88610f0e1e443ec87330d86132416f834306e209cc0808241069e27620e1d38d06860b7a06cc2d9047a515c6fc80d9282615c40e1824182a24d220e1ca39146e276430786ab0ad617cc3499122813f002c046809f0326178434292c510ba216c3f687d90b2a21dc3dd93570ae253420c9c5e10d0a4b1442d88610fb21ccc43b81c106e209bc573835b0ef6064a0e0c343298627bc441888722e1027e005809f0d3e02342f08685258a216c3c887d90b2a21dca0486c30ae212dc5018a0114121ab4239860f0ad612bc0eb80fd05c9040614381c10575027e005809f0d3e02342f086850db6216c3ec859510ee512ca0486c30b16163426482410bc21b6c430873310b61e4442e87c90201064e8108a388203178416f834306e60dc416c82730c42064c206804102f20c5439c87530eda0604080846b062e0b0415582c3038603d46c9446b9d9a0ccc703440d85c60b94147804326ca078216fd01b10f221d48b889c084832854509822982a23d920ecc1511d2d064e019802d0819027e046823d04fa1a1406c858d0b1609bc34f85e10a161b6c42d88610fb21ccc2ca86c306e213241a1819304de1a142f086db10c21ccc1b8834306ee17fc42e87ed0c4e02f442d87910fa61ddc3e488552826027c29982231d3e0cdca638dfe8327224444a91711429027e05e85ff0bc21a14299809f0cb611b4235847f05c60b8402081d9286616fc114840b005a3e4204fc75f0d0a1b2404f8249048e16ec3ba828505be0cfc09f8192813f1a143bf86c9007e027c0bf83150e560b8c17287530cb20a3c148824101ea1c9c39a837d091914ce28487fb03020b8c172865b00861dfc39d40d9a8e6) (ReplayFast.packedGroup 6 0x4ce274fc15104662b9a744c0010e2e01a412d8a109ce73d74511406980021c5c520808d0ffa01a2721c10908ee03ba702d04f072e4c026f7c53123b935ee25d8dc918032abc24349c78bd610d431d89c727c12b8e3e986850d9214bc827839720fe1adc2434add90c21ccc42d87d906e23a243604887801a1d4a299c3470a6501a6000871700d22902121c60d06cd01a603482428ba719bc33893e28487000438b8a1080d3090c03443b58d6a4322121c469011a00042f784590e2e186c342850b04860ed456e86df10b621842e987d30e66486c44386850dbe11642f785d30dae2b8c11c92b7066205a404c8e091c8602ac0bd8d7a95c71a1436f88610e662b8c60089e71aef0c245344c0186e605f469193e295c732c49f148878efe486c15084031df20cfc2ec8239256e105404c838d0156121c2468d77079e03c4090803f0166110c0b887cf032a1cec1ba820906e5174e42a901910b61f4c2348685027e13941f4841b082a056c1c68529096e121a1dac243069e3dc436b80010e2e0ed457385ef0ba6173c22c92b70132022485d43b5a15a1b5c2f78459029205344678fe327c64f2c9718237013200a41c0911284870004234808d0bde116438b868504860c5c5718add0dbe3b0c42a9019076a381434286df10c21ccc42a9019062e2b8c7618ced0dae3b2c1b98331180218342ed83e9110d300618b8ae306ce3b2a1dac13f02c637ba121c08d00021c5c1a782431dda023434280010e2e090c36f885520320d3c67b829b08d217bc8af86d7027e0cdc272836707d2409a121d0ad08b247344fe8a69060a233c36b85ef0d0a04fc0a4814d1fc6090c30682330bb60fa4a4187f30fee1f6442f940922aa15c4a578a5684870d9c8e48ecb256e37ec2fb815b23da3a72034c0010e2e288c0008717148201a404680010e2e1a142f486db10aa406456e88610e66279c5348309048501a600087171446000438b8a41011a000438b8c0114221a142f486db10aa40641a794ab027e3d8c36b91c715ce486c95d88cf119617242e785d30bb208e42818a33089e3d8421784290d6a431c84980ab076a475c32280690b45300600087171ce62b8c04686850d922b7436f885b10aa21843c890190e660dcc74f8c0117be2d3c57d869f03260a1c2dc82e302f2520a74fc08d00021c5c57186850dbe2184399837310aa406418b8e9f013e2daa74fc08d0d0a1b7c42d80010e2e1b2474f8c4b162233ac0c94e9f811a1a1412386de9ce7000438b8e7314213a6e182940906e23a262b882690c8939ce00087171ce6288a742cfc922a939ce046834f0536000438b86850bd21b6c42a901922be04fca558a409bff0d1c364828d0d523e526a9cd531b9b174433b4dcb888e14a26c9c3470a95354e14e8fec973718442b44b398b7619641934b2fa89e06e40e491cf14ad2bae01a803702dd2b9e14d90fa95bf19942784add8696279a557c571138f0e342a7488782fa3d5a22dc3d1087901561e8820d00a9091e430873310aa4064121c09f06e5002e34285e10db621743bb885b0fa6215480c88610e6609bc2ff87ed26ae189c005888707a211a43bf8f570b7e091c12180b3040210f43e7873b138e116a005c3d108d21dfc8e984e50b7e091c12180b30402002c0c18377138f049c08fc11f0911221e021803f0491002e23484e50b7e10f412387cf007e1cea000c08d0db21c74046800b000229844438f47138e272253fc1851b01271e3fe8347138e21547c391a9027e3eb451d49c7868e477a443c3470d0a1b7c06c89f68ffb0d1c342854b8a961b7a000c08d001600043fe88b71e8e1a141a385e10dba218439988551f0e21744438aaf26d63d1c2cf832a910f1ddc3c247fd93f222dc34283470bc21b7442a8f87232204fc7d68a3c8a970f1442a45098d7e11fc96e40d9868e2352000c0d90d5e4e4c06c800b011a1c141af86af068e1a142f086dd10b61f6442a8f8710c21ccc42e87770f0a0f1400080030a1221d44e089bd284a511c4df81ed23423722284c6af00061a141a385e10dba21541e2885d0eee3e1c43087330f0a0d7c42d87d9212a1b4c25385090ffa15ac2b88dc910ea511c1518537138a26fc23990670cee17642a594428ffb0d7c0f68875288d14261a385e10dba21743bb88551f0e218439987851381000634283470bc21b7442a83c510ba1ddc7c388610e661e14285885b0f2222fc00089c6878b3e1c80c83471f35000e025804d0add00061a386850bc21b7442e88550ebe216c3ec87ed103e17ec2bc869b10ee157c7ef86231b921afc185830d04e60dbc21a83c50752000400187fd0a12064404e842a8f0b09bc2ff91a90f0a493206cc00b011a221c06c41c38bf652fa06cc8b7068e1a142f086dd10b61e4442a8f8710c21ccc45f885d0fda1dec06c81c316c503663bd83470d0a178436e885b0f221f6442a8f8710c21ccc45f885d103e414409f91a901b227d2443c08d00161c0c3828685068e178436e885d116e0c841b0823d11aa216c3ec881f13de0364441888713ea511c0f5856b0ae23724537cf6d13d92356430873310aa3e1c42d8791117f0c1434f828d232241041b948b78d0a0d1c2f088958dba223e19288548a671a7c932400b801629840058533141516361a5819310b61b7a299c00b011a14cc810858c8ff70c142ca47bb8612))))) (q (q (q (ReplayFast.packedGroup 6 0x29b694793e902ad0b7e18b82df14da2ca492a830913de4c1c8534b298612130c33f8b291666424c7d84b298612130c33f86cd08d233ac4f48adba5e23ec2536c9d3125f49544ec4405a7fa47c216fd04113b628d42348a05209227c2046c725011a101416f892f24aa28da497c725011a101416f84c30bea104c2c0925514da17d420989d885bf130c2fa8413125e277418485f5082620d42b8857905be4a545df8a7186a63dc216fc27d140e0b7c4e2492f898617d42098581125e29b61848834925f17d4209892f14da0d4c4e94a6d8bea104c7b889d2925f17d4209827d13a626dc16fc35b05bd101651a8a430e4a023420283210d5e17d420986d30b0223ec1a28309280e24bc37389c30c2e0d7c0a38d012762382241ac8351842233ca178f38925f3b0ca188f0291f717d420989da880b17d4209840514863d1c18485f50826270c2c0826f16523084a17903b1d65213e1a98a04880b2ba447d8b1311f20d4c7b89411244a0d6c2c086f514e6176411b82390292199413785ff04fa00a43ff838d1d420e2c1dc859c811b1c942fa8413062e023420284c324aa213c5b08ad70b020c2441a484f946e0c142c08835989e3b72202d04113e210142348a34880b19fc20290491625023639285f50cfe2db42618835011a1bd41a98a02811b17d420986670dce02349768a02811b02345b08a7715ae16042ef83090d8e4c2c7fa408d860a3ec4425884f0fda1ccc497808d155609bc91d408d811a2702497cb0714e2160475f48358e4a17d441a86f506a6470c4f4483589861c942fa84130cfe199c373883525da24bc87f90ae906b0c5c8e184c3106a0c2476e8d6f13e520d62618adb14da16042ef88349adf1604627cee527fa0f9ca5b4b6d8bea104c3c98ba918622c145af8353011a1bd4554866725d91e4e2fa84130cfe1b342348d6f15660d4c37a865f0cce4bb43c94ab38cfe2ba45d98b35284e0a1c297869f28e11e4e3c989f12812212c42187ed24ce4a8495b4793a08215c42c085790d6e2db45598b13189e0a1c13785ff0c1e15ac0eb93f70b761e4a6b7d04126020d4c37a865f0cce4bb46b7530195d22ecc59a90af0a5e4bc695b8842a5db0d7487a4d6fa08235bc363884b10861fb493392a1256e2db475f8a78a56f1a7c97852a18a5e16ac7fa8ab2a4cf29cc5898ebf8bbe3fd26b7c5710b0215e45b68b13189e1a7c7d8860f108615ac3c68d6e8c5300043148ebea4cb1b3c146869f24ce3ec275fcebf142e285492ac4c321b5493614c80f906260b4290cc60f0ad1472e34e92671b91436e27c931510063fbc8f44ef789864c5241acff51dee20d27fac26f293d18a600086291fe942161ef83a69feb291c8428a3a9fc70d1418492a1272118a600091cb1fea3d1c392908521b628dc2f8868f098627bc18286291fc60d0c3d690a69feb421426184370bc63fd44e051cb8002472c51a520d8e661e128e5c0011d7e48348e546538ca6270a906cf4713863afc33f8653828e194a8e5d1cb13e13fd67fa91a584de469286dc4c30cfe129c2c090db212a195442586bea3bb0c24a0351cf851a1a7c0a391cea0930d1482493d6a39f11a4a5351cb88d219fc146869f296946de0a394aa9d7f3afc8db89fea387130c33f913d8d3e0c1489e51b79d7e46dc5014ff5906a1cc47fa51b7a10a281475fc72506a6530c75f5077a0ee474a8d2c5ff0c4d45e601d80390aad3afe75f8a17142a45e418289eaa2f327ac261867f0d3e44f636190ff909a3bde39893149d7f43fc8428a3b0e4a0d4c87f913d210a18a418289ee8c5310dc39285f10d1e130c7f186291d7e37ec3df831d00de04ec77b513da10a28ec4f791f7146d42162619084a24719fc361869f13ed43fe87f872522270d4c9ae5103860a27c287fca4721f727c48fb8a42a1b719fc1cb90db094d3bde2318ef6a15f1b1c36185810d3e2cda849c84f0e66429a842c4f9262a1fbe3f78f629d7f3b0475f939507c645e283bd01910024c52828c0c3011141061849372a04f3f8c4029314a01b15c48f84ff5833614727f6c4f921853f465db8bb31e8e3f445424629886e178c3e38805105e14741b686270c5216d42b892ec9fc719fc3e987d90d8e1b0c2b8865520ee153a7eac4f9165d3ec634f91c29d132b4c5db4b2f88d24212569cb3523ee2eca497c309060a2b4a467cc212205023613785ff26e901a69c38d46800301a4000871714d101a603480010e2e02347448b2f1faa11642f783f5083610548569425068e1b5404b8fb10c1a3fb442d88550fb23e1c4678f75208619d4335847908f637c411880290092012c497896705ee0bec2ca48cf868e04fc0a586d50656233c1118fe31be13fb630686d52162233c52b8535073637c41188ff49f6350945198fed10aa3e1c9a48347027e3ec27f6c69d0976119c1c683470d0a4e3485888cf139e295c1cd85ad050a0a244f38fed05f643fc0e48ff5a6b600a423d8f749fdb16544228f67235204fc9a44fd5868e1a14739c0d90dbd2cbe0348b2f1f5911562338454965f0234744806900021c5c7ea814f029604fc1a38e7310ba215406c90951f0e288c1ff89fd0bd20d1c342921f0652232c46789e7050a2cbc0144fd5827e023474480010e2e0d1c73988551f0e3ec68d489ce9f37171c2784f9587ea106a7b0c5711b913be636a81510466) (ReplayFast.packedGroup 6 0x33cc7704c5782a2471a427c06b25311df616f877d07ea419c3c984d10cfe289c23384bb1a3e49944f84793a5621df61cd94cb0e49163613e8eb485bf1bdc1cd808d0efa16344278dc1194611a43669041062e19fc16f8cf11d5e437c3c98b1715722dd46fc869f050e4adc9fb8c571086075c30794090d5646823c9d1150f25437e1ae8ece9d5f2eec88a8ab29b83410418b86f7011a19fc3648cf11d5e178486f84690db6216c3ec859521222bfc6e08b52a2472ba46e08b34a1bf1b248208b5f160a412634f8287252e0d2c81acddb10b53abe3649041162a2dc41a5819310b648aa67ec5f524a9328e61a85f524cd0b7e37b839b011a316c88a82de95531bdc046867f1552178484886db10b61f649148d00955348a45db458d8efa1bdc1cd808d131616342688a050aaa09f4590923b1d5d262e1cd8a46916f30cc55491dd16091df63be86f7073602348f1884f8dee0e6c04692b08ffb2c5c62d91dd15711df6a6586f70736023433f858d09a21df423384bb0ffa316c68f926516ea20cc55c826f102309f475747fd89761bdc04687fd10663afa3fec27d1d5e2c843fe8c328efb304460288b71825163637b839b011a42421cdc8110c120e6c3be858d0bde1b4c427898913162eec0a88f4b208637c2408c8110c120e6c81184d1144e12ec891831720823b82408c6cf0c120e6c81184d10b1a17bc33f84131826119c25d869d22462dd4182828d02060b8c3c7883919fa33949258ca28fa315c484d477d902241242c6839b0bde499c3e8877d109f213c379477d88d21b34268867f162e2eec6098309106e12ec34e8503062e2dd4672877d20611f462c6839b0bde182433f84131776304c41b84bb0d3a140c5ba830520621f4442190350d892046824839b0bde182451a926f21be16341cd85ef0da620cc93486ed0cbe198c40890b5049a4f8a934d041062e1b3c268867f162e304c9348b75068a12ec6729454a4df16342f784131495499e61a8ba924ab0d4c37951e3a0823ce618b8ee69c1346a490f8a7299e7492c6f2458d8c120e6c2c6902309a21b4c79c8e0922460c5c8208cf31dc237c425d895b12ba2e740a88f4aa24720cc74d4f398b1a3ce4704ce090b1b1b241cd867f2092134489191e324aa0c5c8208cf11dc212ec57f858d16a549561cd90492246478c2f78609089242d4320821f140a155426889f1144e36ec18284bb063a3b8291dc4bb144d478e2f786090cfe47f45d48b9d0a06214c25d869d108a1afc81ac4492069448e1cd85ef0c123afc41990df889242be85a8641043e37dc04c827aa0930e6c848503b8612119c34e8595108a3be67b386cf068a0a2459ccb3910710e6e389839b149522a62c9864487371824454839b1d360fd42f78ef914090e6e454839b1e733ce474d50278612478c2ca8a9c9e730d1c1fa90670cfe3d1c82086df10b603643ec859516a53a865138add90e6276a454c39b0cfe22a478186de91530e6c781839b1d422b74304867f10c21ccc42d87d90bde22a44f84add8cfe3c0c36f860910b63ce433f8adc9e731f649a38d0095bb18249a385ef0c122ba4184844926822b7434d8bb49e070d2c4ed4ee588d214ca75fc3470cfe1b7c42a80d9078a2d7a750c3470cfe1b7c42a83c5146934065ce887315d10e6e1cd8d011c13382474dcdf7235642ea704c3f520ce19fc74f8f47140a289c4f884671bfd380e23c847b0c3b18742ed439b873634026fbc5ef08924a421cdcdf7073628d26fbc5551adf35bc51a4d938fb21f4c33f84890d860c3407a4d6f8cfe35ba1cdcd010cfe0e6c6b7cd93140922a62248e9a873722a4452839a9a031c4c5254b6da0c6474a1cdc6090da62db43498535069e17bc22483f127c6105420d823704720e6c04c8029029203dc9698fa102e12db62f7844907e2105420d93550132025c055842c820328d43048713149604049a3867f138e21541e28a04938f1b6c2f48a1682031c4c52584690cfe0404502853313e104061a78b6d13e2285c18286930bd6182433f85e90db6217442d87c90fb2271ca0485710c8a09a40804b6d8cfe2db450b85e91486215480c885b0fa621743e4846929560e5c09f94b3242d313e33f92771f61106622483f108312bb607e8aec97c30f741d34bbfa3e2315a5b6c6db22aa17a45f04b6181e204fc0b84b2997762cd436f91051f612c8613789c295db0bec7dd4ad38f1a1ea23dfd0df23a518a687d8a168aa32b4c5c7408d80021c9431485f50826023416f868f26ba0d4c523855114760c24261902685bf0b7c52384c30f7e28ec86d8a0a906b29442ba8a588aa3130c2a847bf86a6530a2a8cb0b21b62bb216fc5f50826073416f84c30bea104c3dd9123108a19fc4fb8a3b14a21a7c143852f28dd0b7e26187bb062e2c6c41a8edd0ae215d426891f1164107363dd867f18662c546288b710d9a11a4297869f050e2b6c95b84bb10863044a0491010d5a15c4629860f0ad6075c9fb408d8e4a17d4209808d0d1e4d741a1835305be07343df8550925f066c1ba47bf925e0c24a038f470986436c4e0455193a60c2426190271405073639285f508260234347935d06860d4c16f8e1d13b60c245b094070d5e14d43698a35138622a430b835f165245e43df8c211bee0c7c2a8812d24de073415182f896c31c94046884f26b92ca69d881471c05)) (q (ReplayFast.packedGroup 6 0xe6e1cd834f00160e6c68082df053605448af4d01a9962c5651a82df19f21a645258b15226933ce83f8fef23652ce630584490c891f4623483050d321b2c33f946f27ee21140eb87d1281116ee36585ba8737002c16f94cb0e3e0e6c24884bb09a2451a1cdd4cb1672002c33f839b18b7316c7b68b9c98b71a647b68b53182630ce146834716eb4a0ca154b71860a512436f837110aa09a47a890b528422eda5b7c00b0cfe2dd41a386df10aa3d447ff935916de4d045b8439b85be532c38f839b16730b7c59c8bbc9307119c4c14b3985be002c5bb867f2996317c56ec3471ce52ad633f8ee48b7b1a6468085bd2281260e4c1895d8d9e3d9c59c481192ba2ad434c881115b62c5c582898d8a0244d24aec71f09a219fc60a8b19177a119c25d869d06121b3c1448d1f1e4520462de881092b718147eb479ba086380c278477d90aa3d449ac42eb8d66426a005c2eb0016289c283800b0efa0bac4ae8a2685d71df4175800b09a20b7c60a8b1909760c243cd8c1519fa1ecc3918c370a063c3c9208ede8f370b7c3cd477da9960bae16f800b0efa256c1758a270a0e257634c86fd10d21f6456e42eb8e3e134460a8c5f163212ec184834b1e223b8477f92571f420bac1998e531bca05e4706495b8efa0b7c38f800b131a1a644ad85070976134479e495b92b62574609846b14e630124c6c2df0e3e13444c7898d182a12ec2358c15186e140c79e4ab595fe2b6c5ce479b8cfe30545de903b16311df60058cf90efa4d2409f8d050a0e289a3bec2df0e3e0e6e55a8cf30f361df41cd83648f3730cc62d81470a0a1e6a757c5fd0bc244a26fcd2d510a9369e111832a80173db40054d05949628143cdc3470f35092e3918cfc801733e40058699049634141a9935d146a276c184867f28ce21a43ec86c10ae2290c88091f11489341e34c867f286e44545d948fb95b623ea682c24b19f233ee5028adb13b533e616f8a4c95b71a643658ada8cbb1e7467c45bb8b76197483f886319f321a49894bbf9ffe36e44334adb86120a241a28adb1bb616ee2dd928495b70d14184879d0f5a21a490f837302fa485255dc79d243d092ea65800b85be092c0058adb156a33e433f8abb162e317c1848699286a15c42bc8bbe957719fc2f08abb22ae4d6255dcb1929822aea67cc71f06b23c5256dc54915b630d462f86990bfa1e8a005c00b05be2c52005c24b05be33cc55a824b1946002c5254cf385be2b6c61a8c5f0d3217f413b87a299470d3c7b8400b85be100c0058699226a28d2005cc3700162aea56dc347245621547a883c526b230da125c2df04962b6a608d405106115261a38345162d092e1f88c1105420b7c30e85ef04961c7c35a8ca30892182c85a85ef0c82087c13d806b00ae4d349b685488d2b3c0c52545498dae17bc2ed86410c8e432410f827b0d2a15249a64ca385421b5c1ac921b131642dc9ef4c1185be17bc38f8c110892182c8574c1185be2ad4125871f216a0d5c13b8cf919f64f8c1268ef084970b7c1258adb98ba30cc54e8c5a9317183480f424b87e2092a4c0c4851b4d20465d48bbb23ca2ef2125c2df04962ad41a7861d0e3e30444c083130622262c56d860b10212b6e7b882990d6a42dc7df85cf15b5260614c86b505ee0bd422482df0e3e182c4c04c1185be092c55a834f020e012416f824b156a3dc414c86b50c160b7c30e871f08922b6a58aca4d0a0a28d256dc6d70bde190432393fd043e09ec035934d26da176c86486650d264d542554ab597522eec5de8a9d8d3229ce282913484970b7c33f824b18ba316c34c83470dbe21547a88fff1fae314c30283bd1e922ad24c5c45708ba136c85e8072902317bc4088646930317bc3208647042a204691f90ba8f27084413d424b87e20c8416f824b06ca1c7c3bec60b1a0e3414382d3dd216918762f7803b006a10621d1c4af095a19bc338847708ea013430e439ba16a095485d4277868e292a125c2df0e3e18342f78449216a48dc320827704f2092c18990371f56011c9f8424b8c1a17bc14c86b5089242d4320841504960f849b68d2d0bb50b7e408839b0efa0e8c3c9898b0e0a1344820831705be19fc5398467097633a467289810f670d4c0a887b293032ba456d8b3490231df41d187930ffb134451386cf20820c5c33f846709761a742ca8ce5108a499441c828915b11c162689041062e1c9467a8cf11dc212ec57f8b532092304a1d1c77d13020b7c1fa839b0ffa419c1d18833222a17d4379834321a21994278813f0e0a134453984bb16422042382c4d10cfe1b3c382846709761a747048d1f0f3a1f6483f8dc90512160458943a387460b7c832835b140929ce5ce895b12ba3702382caff23ba2a721d1cf4705be0fd43be898107361ff48338a27064217d436990650e0a13ac27783ff287a199409f814f0dea058c1a1841d0836382411d83dd0f3a06c41d187d91ec11ff6392883320ce1ff45398151244d29ce5748bbb29822a123fec7fd068e17849c6885d10b6215443087770fb23e1c39990270f0a29ca4c0c77d07362c541848793182226044c1c8450b2926061cd82df1946260c4c08cf3176e37061a9917099e70e6c3c98c110d3a119c3be8b150cfe3be2651c6af0e4a40923c9d42505bd1df61cd94cb0e4a0b7c3be8793284a419412084d1173a2cd425d83050206) (ReplayFast.packedGroup 6 0x1f642438dc9071a0e5c2b88a430d26153c2f587251e751ff6554870c83b33db416f40d981b2076416f479988e613c232cc151067e176427842778d32256a06cca0501b22b6c13b86f70ffe276a314c039006e0b5213bca0501b209dc37b871f1de20d8c06c8277001619fc50b8a4b0f3217a486c900310aa29147a88f491fd60ef451340d981b2196452687fd140a002c1a289db0d224d7437a86290bda291a3fec00b0ffa2e3c59a830511f64d7474448fb8e2623ec9dd8ec68ffb24cc3fe89c313e2291c182828d25d51ff630487fc9267002c30b87fd148e4d7431448658dea171c83347fd8016285c38988fb20460aac3fe465981b2196452647ff8d222ea232cc00b1e8e285c32c8a05068a270c4ed869126ba1bd452185ed072e291c2ff8b210ffd19667a38a0505be19642688a2709763bfc389827d10ca291a32cc9c30d5e11cc9af827d148e477459089db19ae196247dc6090e262a42432cb211d25196634892e881b3219447d8659140a09dc06c8a4b044e19fc86c88551f0e3f3c4f840d98cfe2ae406c8a788cb3219447d867f0cb22ef462f8b7701b3036486c4659847a09dc16f86d50cfe271c4998bbb166a1b2486c869f060a2ca442d8861096e12ec26484c70f221f643998b9d28120dcc1b886ad08e6082c05d84af01fa0b8c206865b0cb20a142ba912323b22eca4e3ca4b0cfe436406c89f0910f1ab43884865938e23ec13b82df0cfe221c4328a4b21b2216c42a87d91f0e281475094db1c11221e4e382770e3e0d94778486584ee2bd450282ab0cfe292c45388a3144e270c86c846709761a7442d885510ca1f4c7c382950526121c8d48d93071e050c4434af58d5e2bd413b82df0daa11cc8eb8b5f162e28125afc72504fa452474c859d16423c1c628857518a52c5e35782df0daa11cc8eb8a4b0cfe436442e885b10aa218484a87d30fb23e1c3998b1706e6290c4e1904f220246a40be8571148a496c7624b17a12a19fc52189c31c0a089c32d832695eb09dc7788aa98e4a182438849c784ee3bb41af8a4c87370ef4358861122350b7e0808a350d3223ec123caf528cd064e6b38e228203293408082df06a623ec0808b1700160d0c33f839b062e41046758cef0326091c4e38a4a950b217c86c4247a082091a0c9c67f186a2c145af90d90326216a1cdc101162e0b7c1908a4b1552092e3049346839b181c5424101949a040412588fb05be0e6ca168f9920820c5c00590fb039a18242f68ad91dae0e5c5214ba98de240cc37a424b8202092c38f8c5f16320d2c782424b85be092c18b90410d2a3b0a5b8c4690d9a216c42a907f20320a1490994aa84970d6c34a8eec8203293416f829b25da2dc4881824b020202347738dfb27de3e8475a836d1cad040688182df05364bb400581011dce37ec7d08e5706da17dc75a424b84963c125b8c2df285a092e125808c962f0d3c16fc2df14092c567c08f6296273f5c57ac8671fde14147b14ae9a6b242cc2534ab38b2647c216fc2df146a11a445b4a919f3217b456c86ef1dea1a441cb8b12950b164ca00854e8ecf0a5414987270ece06fa45bc1470a0a479c27047999496270c2f487988a97141c60242df949a28142a582df07362acc8f187b30686002c41988b7150a2bd45f191dd15212ace2a5835505bd1ece2f686ed0aa3197c9af454b85be0e6c0058f990aa2197c348854b17522e3c9af8bb71fa22aca2a5c6910a961eca56cd2f3074e0f7432047b3a0820c5c1cd8f99001619fc3d98ec7068a2bd48e78ad88a970e6c408839b0a952a160a394ab20c6382247dc00b142d20462f686f28fa31fdc7b147b380162f545828c3106120d141cb8ec71dea194e61083a68aa30b7c1cd8f9900161bbc2f68653171e2edc7e885508ca70e6c37785ed0a96002c7cc8629148d152e005867f1066285c51a8653148d0e6e389808c85bf19fc1cd834305be30dc5de854b18bd0b7e1ab8a0505be3afc52542df8d5e0d0c33f82df10661ecc5dd8a850dbe21743f6902922922edca6c8bb48f670b7c4198343001635bc3e845499642291a1cdc39b177a1c7c62f83471e090e6e1cd87b3062e4104761854915d20d2c5dd47b38d2a1eca3e8cbe7186a3f3455c47b3a952276c502800b1386285c52585e9281d0e6e13b839a8b7b36ac79d84851e4909de13b8a0487373c1416fc72504970404005c81100161ecc47d400b90220b7c47d824b0b7a0e6c16f800b102227c41438a4d068617d437a935d0cbe28d45df8a430fa229121cdc39b13b523ee16f8a4d11f62b6c50248fb85be0e6c4088a4d11f62ba23e8c52f0fa116f640885bd06a616f4408800b0736410418b82df1d8e1c8c75d86d106ce338411993e28b7b2044005839b20820c5c16f867f19f21a6458a8b1715b60a1c5d485bd177e2ed43588b7119e2341c3e88bb696e30a1c34c86cb0e461f447b985b310d23f5a58bcae9160a0a3423485ba962b0e6c0058ad915b62cd2408c39b0d2a2c54408800b07360c5c82082df0e3e2dbc7638ecf06663dd42398a269023002c1cd831720820b7c38f8b6f0cfe204462d8b1696df124425d84d11dc12c5e16f800b073619fc58c8bbd16ee317c1a28e7290230b7c38f839b001619fc4088b17166a2ef45748bbb06962dc258bc39b1a022b6c5b78b17156a2c12680c00b05be2ddc62f8ab5186d))) (q (q (ReplayFast.packedGroup 6 0x2dd2161c67f0d3e0a3436788630586002c39284c320863ce442283470a6642442688d1f1072119c9528c288a670b0c0058f39068e2dba161c863058614ca56ec347223e1b7a161c3fb065e0004182867f051a0b0c7b68fad09d604fc232866b204a30bc2ca8ab5897621149328f67281514ce55a88630cfe2b7419780010cfe31348489149181a310423384bb0a624992161c3050cfe0a3416c83470a6633e47738f05108a0b0c18b4ab5956a0cbc00088630cfe1a7c1468fab2122452482488451a5251ba824c3050cfe1654a048c290af2308a7d5cab516df0cbc5358863860a0cbc34f828d05b2218c0059043108a33fc79c834316dd3ce61828c35a126410a5b7cf390de230d432f86911eda409418b8b6f14653ce67b3867f0d9e1c8c04683fb09d613bc232813f281620e267fd043108a3d9c7f7919e90c70c1433f832f0d3e0a34000886307f63dac4249067222a1edc232866b0686170c4ae87091306211460e944b1855260e33f898290c7218c197800105b20c1461a83551e7130d63788691062e3b1c1a289d890c711a41978001060a19fc34f828d05b2218c1a18b7592ba22fe3d5884506e63ec40ca8faa90c71bc43488f38865f218c5ba88bf1dea19fc34f8c35065d22fe45f8cff20bd3bfe3588efe9deb17b438c86f2865f0cbc45f935914752dd65ba832f0cfe1a7c45f8fd70bf216cc7ff905f051a1b3c1828a3f08d214042dd93f724da075c77a8a5c865f19fc45f869f1fae16dc1fd832e99ff13fc005432fa99e0cba45fc8690f220a3434f830505c2075c82487d910c619fc56d94090ae24d7445f865f0d22277485485752136277a45fd04910c621a43ec904300164d7433f88670d3e0a3419082d90de21c6445f8cff0a5e512ca378a3a99ff19fc37b8a3728de0d8c67f48bfa09221a43ec90430016218c37a85c70de21c649ae83050b2a19fc4338f6710de1ccc3c89067117e28a4a1d8a2ca1532784a2589dca0c71bdc5d442bb868a0aea824d04916eb0d1c5ba43a18ae236fa1c0c38107413f467b38fef1fa14126824869f0cfe30d2824d04910d21e44146869f060a3dce7b982e2a0933db451f5043898619fc7d8504183363b3c723903b9bf63e8281bc60b085940ce41291f0a06310d432250278bc6288280fd1f1188122a630388a896532114421872f1ea22ca26eec60b1bb93f468f584e69f9b1a443784fab896e14aa7ccc2b9091d3e16340940c9077075c7628a2c865f0a34367832f1f0a13ac3ce85b310753e3e33e93229f03067c1fd860b089e3db421493530a4d3dce0818a309edf113c2964f61897a1452791c7f11ed250a2788c30505c52dd634f867b16e936ae2f687192151218e1a19451051a1a7c182865d0f220b8c3d4837302f24644431886f03024852240c44f1f5a057429642c38cfe3ec42408ef9058636aa783c13f09d93c0e261800a9dff0ef425a4ef9860a3b9a77ac3bd235d3bc627684ef0cca439a5bac28d16e93bb6761813b0a553b962e385cd0c853b1635886130ad53b0e295856d0a593afe31286230eb61afa75dc4590a593a8604b83f7083512861d484a09d27129c2c08dc917a51e2633f878886471cbc55c83230dbd3a2617f92028fc7335c28190f10fc539ce94191289c1b11a42d54d678a6e359a3dbc7b70dd9335e34f84bb0a0640c25f3c28d0d9a051c5f394b919ad38261fd94ad204937e6073811098630c9c82986dc96bf181c5af4c058a0630c22d5cc050b5616cc6fc86da9a03173413247e99a02141c3f287e89c0717f49c74de58c1e1aac7b74dd38c0e12726c9d4950add35ee2f086da9adf14bc8cd915487170edc1c54d6788e646ea683c3f50a9a1ede33284ea875b1edc1d64d058a124d62680c507235907362f6868f039933ee961811099f33d9c39791db064d2d7e2f58b5e99e717f49ec4cef827e3dd2670c47318a23d9266bd36f065d316e2c0931725b9314e33f90f298a31ac41de9325270e12d261ac50518630a343678469028e2f9c27385bf0b723e3c41f4c11827e4482602c6c9107241fc433885b16512f9e146814728e92f8e2bc855e97ab1a644134bbf8d220d448e24bbd8d9a1be44348cf310cd2ede33f846723952e6e3598b9a8f13119c6bd42bf8f120afa5dac60717671acc24e4aaf8976119c33f87d30fb22abc24548378e2620da557caaf1b912c4e3028b12973b41fc3f984de8a13160429786990d9619fc4358869212a1f64284907e971f042401446ef8d220d543774b77a7b610b25afc5930c852d4e2f5854e965349ac36d4b2187fe51142754b179ea23e1c9894401829e1004278483d8aea20f257ad1f1225a4c9255ccfef0e5e45d4a41449d8d3a12ec23387e50fb212748988dc895530d246084a799f92474a4e3d1d50db51fa6434880a85bf031c88341d98d5a19da06cc5ed0e261bb2005c2df01b2002c1aa835319f5002e0ec800b09a21c7c91d8f3a85bf2934005c2df0016054406c834f138e29e42689041062e0b7c2768aa908f6289c08887e895531344a3b8b52952300ec01b948494f33d9416f49c780160b7c0a891fa8fd3040c25d8dd28f2b1e543f4400b81b20d0c33f81d90016281451389db08ce1a74144895d108a3a82499c3dd085123ee02f806103462baa005c1d909a20364005867f06aa285c5258a2721b2119c25d885b0fa6) (ReplayFast.packedGroup 6 0x1c2e34988570016246c3858ac316fb0004555c65f20491c2e48d885700161c2c555800110652aae48d857c921b17bc4c5470b921a246c349870b245e45e2385c91b10ae002c32f861700021c2a486c91b10ae002c8d086930cf2197c4868aab235e45e2555c35f0afb1a4c52b44c78d363afc2bd857d098e1afa486c35906ba2df46308531060a1a7c00082331d3e2b9c1a78c3d027e2ae4422940910ee15c4631860d267624345f7491ba3421a4c34c891b15563a7c5d5ca73146d2aae34c91a115271a4c3328a931ffe219c397911906462e44539915117550c8e3978f670d32468433c8aab06463832555d1a1068e468488c86930cca214409f8a191eea28da549c66514120d1c7918c391526219c7b3872f223247e46778be8952719947ff8f6b1871246e349866523422af448d8a930a0a2aaa549c693234219948a88a930cf212ca48dc699226a411455588670e5e44648a88a9290af215c8e2891aa39f17bc50c51c58cf24684261869b0d26295c30084ff0df2452c43488670fb21cbc361836b0dbd2a1e594904292371a4c63086990986245e27f916690af1a4c32f8857157a3d1c8e88b790202282242bc4c32342142c34986910cca197c48b891b0ffa215c27c8f6b1555215e1ad8a87068e066c42b91de966f066c26a4a7b8986066c82a491b9e8e245e33c91a10986470c34d8693238a216c42f88610fb21cc4399906b0d8615f42bf8a7b09860c141868555166e0d1c48b891b033614741ba91cb817e15ea53dd04314f5471634989c50d26468433c86df068e0d0c33392ed140d470e34d85e10af24cca3f0c5e107321f8436d51bb9b764172576c6790cbe1f943ec849f15da1b0a75fc3990af2077c3b78ebea367030c05551af800240928d6d1c71fde21e27c0cf811edd4686348869314a9467e5c881011689466e34c927317a945e65be810117811e9637b80008b231e942c851678336459a8bacf6325f641228a5c68509861a648a5515d86c24ea28abc6150851451e2fe9058a28b10a48a0c3d9077d44c627e9222a25b0f949d3512386121a04360511f897a3d62888c4fb221b1a8c413510984621e0a881c4f7226943ee143868d107143ce27b8b14a1bf09bc1ba508589ee40f637f8f9990a6219a77cc1b305ed3bde2fe905a9d831cbc37244e3a28a138a75ec5ed0bde2e5a6dcc6810f0e1f6494094991f09341e4ae8397207933ae2348486989f00048684b718002002a3ebcb710fae04041a98a1096e3266416c83171df11f5e3eb899905b20c5c1828ec713ce0d2c535499980021c7a486cb7122311f5e16c8317060a04043eb8af1121224346e08b1119d6470c00547d79a0e0b6418b8c4f0016410c4268731108a212c84a830502024d743eb84c3080619fc4cc83971b723af48428ec093332f044cc899b1b823bdc61e4db9872e3e648244d0785b20c5c1828ceb80023b9a627c2d9062e313c675800b21be288a675c2870cfe0c14080869f0a16130c821884519d62e644a989551b822f7ca378db90a5e33946788bf721e62fba675d043108a0a1c33f83050d3e33aca378d07148143ce2688ab30e45313e0808af115f624244868dc10bea33f486f8b110e46002c23484c3189e0e341f890e78892105286fc0011fc142de28190cea15f1124305902ca07f08cc81f4a858fee2a12854d44d211a4552783c5ef1e0d3f3e1a38fcea1270fac2e04fcf9ece1cbc8ed8fcea0bf0d4c32c498b8dae262a70ec5f31c391e0e36a87829be31b546f8504f889e50e2454c5eb1151359e36a8d66a0931a2491044198bde10624aec689209d1ede38a87b690830d4c0a8833f0cce257442050418cfa44227e6c68122b9069601881a49f7315c42ba856918d51ede7dc86ed0f6e197c2e687089f73170c2e3870909d719ac2754fab8b86408a7b9c6ab24313ce622c841b083e4ab41f993b326753c1e22c86469bc711242144d2984360b3268fc4fd0206378a67fc7091f5e1c3267cc4470a5930a61aa8fcc980b1c5488a4c01a21a102a3c4c7d30fb21e2246ac8d522a92dd62f8917890cb1a441aa886496df4d542b44ab58aea314c96d906a91ab15d446a49838e4e3afa4aec5c70de92356882906a90c7444483544a98da61ab433b84b51f7204bc25445338e2e4c0a161cc0120d50406161828d0d3e2574080800b20863ce41a3830510861e347b942c3860a0a3434f81010016410c421878d05c603f479c83430a660b0c356847322a212d425783d909b601840338139026a4312161c10100163ce41a38cff16e9040655a8101051a1a7c1828983058614cc19780012606257433f88d52456218c6064ab5865e000416185330c122dbc60287090cd64c0c4ae83050cfe0a34276813f24da16542338ab4980b0d1c5bac95d147d2dbe1618533065e0004981895d0cfe1a7c1a38c051461257616185330f671c4c3d94533860a0c8416c85330016257438f8363208125764ae82c30bda0a3434f85330016410c4218f39068a0d0c33f832f0d9e4d742098b1f0a5e1dd42338f6d16052576299800b19fe2572299cb6f0a660cbc000867f10c52dbe299810112bb0cbc5204533865e0d1c53580010a65218e34f828d10c63d9c4ae919108ca3c1a45fc227064d218e18288be8a670d0c1a286f10d22279a080c32f19fe1374080800108d20c1433f869f051a)) (q (ReplayFast.packedGroup 6 0x16c42df865b0a82139c019839112f208b2576c2490d321a4474287e50dee0c844e683650fe23d241d49117103b3db451847f18dee0c844e6836515da092433286911772002c3808e850fb219e434c83230aea1afc25b881d0c02157c1d48dc90f8a314c37e88671ece197c5e884ab0fe108b6195822d06511fc63f88c0c97a30ea43488ecd24ea2f42116c5b1045a1d9c2a14ecd8cca197c2554aed84921a4433287010d321bf44338f670fe240c24e6c69104921c0474287c50d320c8c3498f4f139a413c5768f7f184650947778bf5058a0e5c4ae8ecd1e161af41d383df1e1d413e12486990d223dfc3d18c409eff1f6440e82490646199c32f883d261e44024e6c2490d323d3c74287d9209e2bb412486650d221a643808e850fb21e8c4e6813f09da2bd460649cd9efe2732827c2490d3219e433394609e9f09243808e850fb2180412486990d2219e433386651e463d3ca3090319ed631027a7c6051ed62ac2742c8692429319e1fd904e8e030d1c33c8691064609246338bb900161a4c32f921510d621a484a87d91d0a15c42ba870114ba0da430385950ad20ef45184e8592ba26145104701865e27ec34c85710aea297484d929503ae2734113870098cf50ec5314aed849212ec2338aec98ab46fc8584c0784921a64191867917cb17948e04bb984921a64261916696e71a645ea92451f1d2cf690a82489597405459e4ab78c0a13fc37f498587e2182c22c85ef08524d5497142498646319c124856790ce1cbc8aa42498ace09242828984938f3bfc1de914f24620424803498598ce09242b3905b0b6a1a9e7ab87f72401159e6308a3c84930924534448d8dfe1bf42db92608493476c5248249147a12346338347064642c442a8f870ace3d9409f91a923221d022bbc3e90b8e17941cb8bab081215c48184567891a319c1a383232162066c42f8731226228ba246ca0d049228f40a889c68493319c8ed832304923a140a391d309f22922124d14b23b6319c56586930cc619849d48249177213e48bb8b9527c6446c12f90ba8493319c56583230d260d741ad8c0708d2452c63391db1596182419185e50c361a4c33c86650cbe13e44c28ab716e6446c997915517ca315442e885b072e2a4c30186a703ba42543e48777103e1f4c2a093e1091a121c0c48567049215dc0908f4e980f446c8aa88552032301a8a5d1db18ce452c52451db9596197c8ecc7172049475e03592a6a3ab11241f891c58bde105288dc44907e2182c85d842923564d5420c5103871a3f2e2338fcaa01b11a41cb848c9f9712e4243459187d611a42f383970d9614bc8ba8f63165e1fd43f990950f9217043e9895d08161024300848d040e0f4405c81210b213bde331866127c53166332865f1f9612aa565cc61159628f2613c59d1e852fe62fe88551ea21bfa5c2c61107f61a4c332865f19c20ef48a79325202a48c41f18ac29597446c5fc8c671dee31644c6910309ee309c35286a110a62e1452c8867202a47845654ef7a2361414633911b0bfa40f25fcc69117f2299a633c69114cd2fe688d832322aa217442a90951ea23bdc8e2905b0c0217f45fc8c67201a25728e2cef7223646e48e286010bfa319a8e2d11b064645548d0c8551ea2416a77bd11b131a0c8c8aa88551ea23bdc613498d8d4626328cfd0150c221a4c332865f264a0ef42669231158545e62fe86fea2e31a4489a514b833643f451751358cbe2a7c812511b8d222a7c5558a68980f3d8c50f4a7994f24b125d5c95d211a1b72539c6a514e52d5637b91ae86471a4c1918a52953f000439249c78cca13b2385c3472352414c9c6464b8c1a37c22becfcf068e1eac8534323a34215f4191800b0e164b142d491df09fe1a64261867922961be443487d90c951c2e2be8323001621547a884ff24290c8e4e388551ea2216c3ec83230afa1a648d0870b0d26256c57a8feb153d2bd633c866515e92b0e2b785692236079c2d349c78cca3dac2be869923421c2c3498679146e446489a85010db6271c91e934114310c8e2be869923421c2c349865f0c26000c1918857069e51048b88baa90af0d647b882c510ad0c8e385857d0d3246843498ac316aa281c1a3938d0b523f5c3498a070afa0c8c4334b55a52a15c434c866510b61f646e48a73202a3dac6034ac3a34215f4385869315862d548bc88691fd545e632f86130a0e1272561c57d0d32468438586930cf219948dc932523e2467c25b8571266244622bec70b0afa2b0c00591618002452287bc3db0436169a82ac6790cbe43dc24e85af10b61b6a7e4c85f23fd3e6e1a386de9d7f17849624cef83360d1c8b04ac395861a4c51b8c618cca3daa5cfd1f10c76453a561c4c32342066c5614b55973e04045aa4c398c224cba549d4ab1f92446242bc6670cbe534a385c70b2342215c34c8a928e17468442b86990e16256c433872f22321a4c61c8baa90af215c2be4c398cca30e261ec3690c49123e0178033091d30e68b78a1890af1bdc8d08aab0002002c42b819b0dee000400584c3158713e482a48578dee2aac000800b0986468434887250c121c2c349866510ae089c1a391df10b6215442f88610fb23e1c3988733064e0cac32b813f20d615c40cd851d06ea10d413486451f3628da42bc69310ae281c32cc6670cca0d3c32c491ba20a446242bc693146d) (q (ReplayFast.packedGroup 6 0x197c3488323049206b42c08c710ae215d4637909b0c0e000405186410c92171c21780c504a61e4a051c323035a1a441248581089e31c200cc1ad04920c8c348865f0ee6251c60180190146251c0d6801917a609243b98b9902022d3c19186911806179494a8571068e3724882938c81472e640808b4f0bca0d1c1b284a1271900660d6894700322f7c1248773173204045a783230d22300c2f2895312aa26641a3938d10ba216c84a87d912f2028c54c94db0e15028e19185e5049219e4333865f252a15c42a0944d03724c4405194cd05f60b1416489810d8d028e94a85971e920f6c0f78607020e04240398d9304f2028c11a826492f30c8c0d68691128e300c2f282490ee62e641a3938d10ba1fb40808b4f17fa16049ab9015153100664a381ad0ee62e643488c03064645540a3885520320062250cbd308ce1a7425d885d10b642543f287d91d2637242ca8bfd0ae20bec303856909423eea4a3c249128e25de0058957835a2df24a3c24912ae0c8c2f2865f0c1e000c3b986650986455442d885f0fb21cc44bc84f909fa066c821851d086a25dc4a38bcd138e2d0a4bbc4fd12ee3d1c7b683fb171a2a34278813f0e1525e64ab824909860c8c88e915492ef25dc0808ce1168125de6708b8c92af1dcc0d682490d22199432f8b97235e002c78190db1ed62f723b9c1ad0d22197c3b98c03235e1a441248773035a300c32c8f0300162f7433c877b127f0d6c89e8b4c8ee706b43b98a22803306b44a989550492199432f91d309f2140c0058bd3003224fc61c47738ee6183c19181ad0492197c4ab496f8cca197c61c4957a2aa217c398883d1277002c46ecf03262920f600087088ee70c8c124877b06ba0d6c32c8a8f16860c14a2b8bd922aa216c3ec90430b2a002c2998bcc8e033c0c84541ad98c206b22b3cf6d1661151634c883c83cb07947ff41ad835a14142a281ad04921a6419186910cf2199432f8567217e25dc4bd8507181a24fc3b98c408acf159c30285f9049206b427f800b0a0e151432f88dd00061c0480a8a2491bb159c3008a388e032a6c46e893e8acf092419186990ace3f5a2a2c2490e021a642a2895712b6219c39788690fb20c8ca2d81ad0a0e1414349869115ea3034604911922362f32380c54512ae06b42828249064624ec3804545849206b427f800b0a0e141419186910cf215145b48c0d003225e46204957835a141c2828249064619e4332865f14ee2a6c61c8979155915160d685050a0e092427f800b0cf21a642a289ab0c0217f42da83230bca260c1cb911910ba2ca484a87c92092257420584090062161c2c480b912de00644ab89cd16a125be4b78b63139b423c2648fb093573f5c433872f103b446450a4545849206b427f800b0a0a0c8c33c8545103a28ea4c1cbcd00322f5a492c4bb124925e62ba8828927f19948cf844f138d24ee34c856712b51c060d682490d320c8c34886790cca197c620850712b615d43808c0c92530d1c8944925872e4464892916a907b50547c74829a6f2502240ec77d287642c23f8d08d2231128607e84a08e031c0441447738aea20a47ff8701875221a425587d92255006630c86930cca197c0019325077a47c480a84cd099e15bc62c8215002200642d38461014e10aa2acc60b0851151634989848a131fb461e42058b120814a2644c7a03244da0f2d0b318a506b638081ad167a219c7f78691180e09245dc800b03ca3d8c2a28a2083cb06b42348c0703ca092434c83230d2219e4263893f12762f1c5ea85df0bfa16045b98509233621ac4348867099242543f687d91fde4b742a191d309be0e4410281a900f6036c4c144c7967a06b4603869110ce3fbc8e9813f0dee1c741a791cd1ee20cae865858c835b301c0f2824906461a4433c865f0fe20cac0d68b3d10d21dcc3ec88570c2612742ac84c728962da2263c86b212a129c43487d928962d6ca128b4c86572f1c5d88bd50b022dcc284919b10d621a425d865b212a1f4c5d28e05284a2e5a0d6c6930fe2167460381e504921bdc19186910e3a06b45e385811e8506b63f88c0704920c8c3488679167a21a43b987d9035a2074a258c68835b08f459e88690fb221ac3f6881f180e092419186910cf20cac4fb8929124a2e042ef85fd0b022dcc284919b107a43b431284c9035a09cc263432b980e1a441ac832b14b91fc63f88b3c903b15d4a0447f190d2301c12483230d22197c51f87f10aea29746e9881c8fe321a43ec886b212a25746e48a21284a28c23b9c69106460924603877303ca516c2ac477390d21f644359095159a2ac42c084a71b922a5ca128aa48e031a4460381e5141d15665e389a9135611ac622454588b217bc34986630cc24f8c9e583f125c608cc8d59355206d0cae8228f7f10d108b634c8be483cb092434c83230e0231543808249065e0c8437b83230d261a4432f8e850f8a1f640f283631e462da41168b5b097637245b9857513ee374c5c0422da84a2d3478b839712ba314c38e8f0b0ae22e043038b6e83cb2bb412486990d221c0474286f7064227341b287f11e921f1419192950ae21a4c9aa81ef0ab208f43ec832f055619e490a86c10d7e219c1858fef1ece08b419585451cfa0794396d28d24850cae2ac86cb0a5e00cc1c8847f20fe0a541498f2312f2050c396877303ca39fa116c32b0652) (ReplayFast.packedGroup 6 0x15c48f88f7309a24d5478e42978c1240b2127c00d06be142c34986910cbe093c0fd8a20849f1a440f18249064619e433284a10ae215d47b5901f1819078e27c81e283f707ec81241e3801a06b412483230d261a44155867903c6093c8aa820510b5093e1ad84c3165e093c14b90db17490a5e14b82db953e424214bc35f2235093e86d8b9683f7446c39241e383f6092419182ab0cf2078c102c4c308d21f4c243839509121f6459785e522aa4cfc4298855023a200c416901921aa474c26f80bd01ae16d407a87530f8210fc2c0862506de1b1a0f1c2490986003434893a920ee04fc0f141fb801a0c8c34887f310b6474c8aa813f2752078e0a391c7174905160a3832d0cb6138208fd149184d02a613785ff2619028e34e902a801b1a440d68a6b0646455412780a3035a092442d885f0fb21cc46e4800d01521a7c08f8c2b18d6078c62e8f03211613e45c28c46823f0924054869f0caa00340fd83230bca028c33c885d212a15041ca944d0062216c3ec8dc910aa40643e9824f035a1a4c348865f028a16d42fc85ff023e0b6c38d800b1e061b1c14b8205087a13242228c0f07921392264cc4309f23d5a222c3bd23e215bc10a85a7088a0f9c7978f2708764ee221ec6910e363db42688f3a85b719948a885ff0b6a0b6c27283c90b6a139409f85ff035a051c8dc8b831592486c5e243c9835a30945ae8aa7028e215c5d342db835a0b6c6074145849202a434f8655001a028c42d87d91b921f4c42e87ed212a093c0d68323055619e408f8145134a25944968297233e3c0a0a2c5e50c4a188c05f944d040615041ca803101b61cec3e7843d0986051208fc4c9023e1b1a16dc1ad284a310c8cf8b6a852f06b434986910cbe01144d28965125a0ef48f88611202a467c9188ac30e36443a0a2c5e50c4a188c05f944d040615041ca803107921ce43a9876d037e122400380f4815300340fd83230bca028c33c885d212a15041ca944d0062092442d87d91b921fb406d81ad0d7e1b048358f03099208140a280a91fbe188c05f843d052e1f3c4b2873a852f10f43e791b9134a1cea054c85b0fb2028c1248679281202a20a2c24910b61f64051800d1b92093c0d68c2b15ea31aa054c24f10ba425419185e5014619e42a0800d0492216c3ec86c10d7e1b2423f8d6f028a0bec2428f03096e07eca2681b91b9206b40f180a916ba46e45c140a98bfe093c0d686910cce02a46128aa7299a07bca0d871d1b2902a62ff85f9035a199432f919f07e2111c4d389a3159210a421784af26220edc0548b8e83c706b46158c6b233e2e1a0a2c323014651340d48249040a0aac16d872d03c500360fd83230bca028c33c885d212a15041c8944d0062092442d87d91b92215480c881f0d92093c0d682ab0d3610b488086bf001611fc6b781a90abe16d42fc85fb135a30aca1283f1088e311c21484e5075205140a381410aca003416d82968abf19e4191824910b61f64051885d212a179434d85410d7e132425b83951b921fb440f824f035a199432f855f0752158431185688ac3092434d80a310ba207c2af83a90ac2216c3ec86790d7e12dc191909522020814a2681ad0556199432f81a5017e3f7c2b4c4ab185507ee19185e5014619e442e90950a820e54a26885b0fb21fb440f80db049e06b412482ab17fa00645fb869b0bf63f9c35f86250c4607ec26480bf034910b634d88d4849f318421686c9049e028c0d6824906460aac33c86650cbe455442e885b10aa425440f87d920322574a268dc900322f7c5e98bf708d21a6c8808def0d7e08140d484b709560ea42af85650b6a180c16d81df09ca1dc40a381410e7d12864ae90951096130c835865521b910b60d6869114d50b1632d8486849f3bdc2ec85cf035a1a441278999089217bc34986630cc24754323935516ed093e22485d90b9e17bc0d686930d2210549aa842d049e266485a42358bde11641fa841481b71fc44ae40a3864608d433c8249035a028c16284a100320aac2c485870ae211a488c892510b61f4c3bf80db23e22592250c5890aea161c1558bf7134a268406dc39708d2179488c8a9310ba216c84a87c90fa62b8c9f09217201a121c06d80b902424332162c323049215d40d682c518c2310a162cc61046a00640518571035a092419191f1124a303a11ac2350c1609242b882c5046a028c191915510be1cc425085ef267619040058f03086a1472250c1ad0d22266211ac249064616040d6857518d618442b891f11856028c11a8c470a064152164d155220a410a162c2c50492066c00542c5858a0c8c12485810ae206b434986910cbe0b2454f86111f7215ac25093551f6a15a494a8b871bf60c1471b456984fa2e2c2b444a1864609240518581035a0b248aa885b0fb21a4454f82c50ae21a4c32f8fb90ad64d542508fb50ad20dbc2ca91f1185515a6753853f1cc91286108828285930b142b881ad0c0e000499d42c5864609242ba81ad0b0231ac2b88001215d08d612483230aea06b452f86651eea04fc0d682490646160432f8571046a15a43038613159e028c2f2866522de1c2c5e4423584920c8c2c081ad046a299213cc69d222d08d634993550bde0fd487340a38d22028c38f8249035a1a440518f0300160c8c2c08c710aea31bc30385710cbe47c48578c2f18061a7427e91328147)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9f2558c68b0d0e2952556c5c50cc61bd2553c5750ae62982550c5370a7608440fa4a97952e32e254dc0370a7614e404280df00512a660a384f9231d2a5e9b48cb4952732f465a855d198d2a3e684853f19952a36666848519252a2e13283669507171433186ec92f308844bc4a8186960d1c5784a7d87ce132253bc52125b1129629b8539094a0efa53accc90a7e33424e6c3dd26d926b685290b086f3066c1bc48218cd219cc29b853b05ea208494449ab997632ca4d3c0010e45268e29a853b24b12686667853f1a1502562f2811d016a2eac04a498381ca4e0a4c0c611077a4ffa4bdc2b5056e39aa4bcc3e5099125de5958b1f0aea2c924b7c5c90b9e190a4b2c0cd0bed255e1f1846109b5254e1f1906e928f002c524493f84de3a8a496ce571e66144479f49158b864fca1f0c3e1278d244e34c84f70cfe3c0c263933c91ab3c0c3614887868e1b92431c46f22b1215e43188571405218e282850314222804000909090af3dac7b6866b1402141c8d78a108f13197c3328788909b360c6f4817f1cad212e33d91c28aef0fec2bb44d380ba016426947f18d363f1a3ccc3d9270114263cc867b0bc217f434c9359286a142443547998bc21df49c641e384de078c8d247938d4a428a3c4c049009a12d23b9c447083d1dc612d8a0a8acb15947b5473f87da139a396c495092e37aa06ec0dd234d1c6e02693be8d2711cc62846918336393a330c12d2415196e7798da5090a3bea32cc6b3040917fe0cd8f7c8b77111c29345778c2a10ca2b7c7870cb90f5e1eb83be89e31b546e684f08ad3003436a84730d5a354c3cc456788ce1a8c2dd45658cd61c222b0c1ed27fd157e234914289ab14bc2f28ff12161132629b85350b45127688c908d209111162f086dc887b17b4377442d8436073a1d7cd751c7605fc6ec4395842649721c8c00d05aa0b4410c918286733fdc13e432388de14043518f5e80ff01fc01442db8daa3b4a164c61b0e450b1632d86550c9e0d1c9418e7328061b72127c00d007200dc1694249801a018c01c803700c251aa102cfb50ade43dc2b541e3a5260dd20d6d053117d00662f58788801b0b1415586790646092400c81ad001a078c38b800b09ea12ec233869d262a066c40287bf09aa1f4c3f287d9028203fc243848906721afc1c8839501ea15d41d741e3955600320d6cc610d2228fc32f800d03c6092400c81ad06464584307800b22aa216c27e849c83c7092400c84bb06461a44127800b03c631048aa81fb89fa44720f1c24f0492002c1918691085a28fa00cc24906460b6c00581fb05920c8c12482db001607ec8aa885f0e623c0c00c93150409006600681e300320b6c32f8691047a196422242058646092416d800b03f610b41028019047a078c21e444586c21ff221ec96f16c507ee0fd8321040a006411e81e322ba00321e4c3f11bc507ee0f183c90d222cfc0fd865916d107ee348800d03c6081412482db00163c0c1e4865f167e4ea400c823d06461a4c33c84f9165e07ec49f43c98646092400c82db0016111421e83c8891f18241b08886888b1a7c2ba8863208d10f612482db1e06002c1028019047a078c00683230d261a4432f896f03f619645fa8fd518810f261028019047a078c348896f178502a618280a885b708140068533035a1a4416d4205840a0c8c1e4865f001a0b1412482c923b2002a1e4c1e313d90b1600681ad22e108163488a308153177c2c080a88033003400c865f2052006416281e3001a092432f820515422d5c7fb810117410816848800c803306b40008323087a179416281e3049219e40058f0322aa217442d885f10c242543e987310e660f242478019040a04044898347033614741b9837506160c348e5420580321344191843d0492455442d87d91e06078c00682490cf23ec453a8b3106ba3c3200cc323087a0924005915510b61f640f1800d0d22197c10284450c2e4744392904303c6159c19182490016455442a8f8710b61f4c2168f030cf2198c1a384c900320e5c243865b29b62b7200cc019168d13269648df1027e369a222c3230492002c216844519c229f2222c32304920b240054205887a0b140f18249088a13241028a7702022a0a102c3230492002c8aa885b055619e410244c986460924005915510b60aac33c84c9040b13e410244c9801a185c33c824900163c0c191915510b61f4c24785e510ba42541e488610e66217c39887d90f9210b48218b65166624545b1819b068e14741b9837506160c3413480bf173e15dc8384445801a155419182490016455442f8731085a3c0c84586650cbe13e461c8aac887b0b140f1800d04921a4433c843d15022a9456681010a662a2c0058f031f6221343988659262a2ac221ec1e3035a09243488a9f0002111421e84c90d2227ea264c00d04923c0c005861706461a4433c86630cbe1a7c0808fb1109a066c3988711262a14745d8843519c24d44504825f156a37c45cb443d887a2d6a222c555001910f60808ba4858b0034348861b035a44d2127c9570019078e006824912ee078c006865f2725078e006835f06b6078c332824f1ed60b121e4c3950b0e1502162c3230492455442d87d3085a1794261850b001a1a4c34886790cbe07ec1e48a09155a2f5c1a38227072e0b1461843c98492130c285800d06461a4c4a3839701b6) (ReplayFast.packedGroup 6 0x50dc43487d90d821b0c88085711e064a54856899c863b0fd420e40bb918602ec077801500c2017c0318065063a265c34c8483092e091c4b5431d917602ec00a831d10422ba448e4821a3ee22d218ec39700c6018405d831d0076019444183051dae1c6426d8f031da102ee05d806300c2017c03280af01de0184031831f006e00e401d8e6d1b523c847718397056e23f23acc0410eb11f0e14d82488f13486c150901503de1acc42c477b8a5e42023b9c5e91d811c3e2f086e4828b41342df81448d7b06240c28dc28d2302dca2046738c52240c17e89208c530c1418488ee8a73055c57544e589fa4cb225ad36109c1125e1198840802b005446543d58612521200ac01507aa125c0308011001e019445d81571e8e042c00084db00163c0c25a84e500c2017c48884fd03461a42272c1011a3e24c225ac6ad24f1125e30b8011001e15940ab43d587aa018403290e309ae00dc01d85bc87ab22ec00a83d5092e220c080888a892f1c5c03080650e26017c03180af0c3a230c24b91951121125e0058f0310be1cc428b819515d50f5600a83d5126e04047a3891c87ab2dc400a83d4886303bc45643d580c2019428584db1e8e0f542c084310907120c080893501de24f2241c91901de249a218c50b0db21c921eac4c30a161c94285806100be018c03280ef0b4e068c0cd8e5085b71a6c2bc906a84c70a64127401580c6018416d83d5063a0d7401b803b00ca48bc25a8353002a249c48289b108621a3414382631fee1ab426b948484c71a7c03080370076019400084db128e3c0c8218ce91b3a3b44672884309061dd200ac2db096a005491684970e2e23ea00ac34306ba0f5430b81510e1e04fc03180610c2e0d74119805f002a019444f846923be215480c84e507d247443bd86ad1f3a0efc13184290c7e0a0a25ad01b05b5126e2f288ac892f1b6454f4431924e241417f89b087ab1abc1508f7106ba01840088063069e0c7c17a941902190b6e030806313660b6c7b88a71069e2664484831f07030c2477342db925626cc3eb89b312560924080829b1281099e34490dc84a7232c27d88a481631ad4006829905b502be05883fb20ce02bc039826704a50c6601a803b0ee5099e283889884a73d1c46540ef8d1e2dd205dc355016f003414c8628816302bc0398f47119602bc0398505113d02be7a38049008e01347a480af08563e241fd83f10b8e02c44be895506b2250c28184f9028e259c4c786b5096a1e24227838528fa26bc4da8319133502c602580470bb2173413340af809a3d2402380490c323e241fd83f127da43042e38269015e1ad425a83850f120134023842b0a0a13fc4b4844f28fa25c44ba92d112d902be283850512b102b61ea838080ff066c8b140538bce4be2003c007194d014634c868516521b02003c00700a201f40b28cc280a3001c03e805102b6330a028c6710ce603bc0038051030a32c2028c051191d013e68d804f1931014601a853b0a722b0a027c4850c79001e64280b719b602ec03f8d2f104602c403e80ad0c7a0e3429a85370b42126c00382d915423e8464e8cc1198e2a4c65e84971305001e24d80b1190a02bc03e80ad000e094c7d08c8a800f126c05d85a100fe34bc41180b100fa013c0298051015a18f435e8fa1198232d45498cbd06f6125c1d884310f86001c9c446bd893602c403e80ad1f42327224dc0bb0b4201fc6978823016201f44108aa11322126c35e8cb88937208455085a10cc634bc41185c51346126c53a8d2115ba059c37a4a758a6a14dc5bd8b7f16b229d457146bd8a6e33046638a930d7a2dfa4c8c82115422a5c82e8821154216840988d2f1346208c24d89910c7a32942428c909323264431e8535151a12147818c9b192a14fc60d499199ce0b74669449b8c7a14d429b8a8d093634344c88d1c893718f42428f03192a2d6203fc49b190a02e403e8cbf027202c403f49918a7e2de224dc0ad01624aa464280b7015e01f46458cb7084a01f42d082531526331c65e8c9d0c7a0e3433486710a6a14dc66284b50936260e60b89a3135502c6642807d0162260c2908cc2930702e403e8cbf0a463462058c6690ce212bc64280b10176264468d8983194d264631e838d0ba2171420e4983816e02bc03e863d0a6a14dc5648c8b196e32f42d08253092e2a4c5e78397182d02ee64280b91a2902c664280af017218f44118ca1191a344c68b8187195e2a6c2428c9680ff02b40d1407d816a01f403f8c770302321a03fc0b500fa02ec64185a1191202c463a825318fa1094640855d1322011c4c1807e932318f429a85370072264429f8c7a80ff02d403e8c7900fa02d40be8c8680fb02c4647807d00fe329c0c08d2294eb18f41c68a8f0aba29d203ec0bb00fa2bc4056817d195a09540554af1817602b457845a187ca1682578c0ab04aa340a05dc0bb15e22bd40c08cdc95eb327c03f8cab02fa3372578c0bb016a31fa567cacf1a1d2bb63d2871c95c734746548d1095bb149431f8724939b4a8c60f85790aea306231ecd0b0c7a172c2e8853528f518f64e68d0a8b4314d429b863d0b412b3e68d8497194d2b36095920a80ff0124072807e9593149469544a587b21292258c6690ce2012402684b09587011c8d84a9b808e2a6a411c5370a720f5a03fc53b0a7200d403f42538422094c4114ab584aa)) (q (ReplayFast.packedGroup 6 0x19400a805f00c6004414080db00a2018418f807514c20c2454f8e8e80eb01941a58015252e218439980752936239a03ac065252e21547c3939128260194184867329ae24e2032c051121201d404a806520490256028800080eb005402f80111202234413780630502018447c81a30336389c27c84fd11ee3db447a40658022240400a88d100a22424009806300ca1aac35781f311fe240c2d28e8111dd004643e83d500c6018418f825311760d2c343830900221794858885d10b642543c387d900ea15c436085410d8e195c24282bc80eb00441848039007601d438b909880eb0c24008834b2162216c3ec87870d0e0054030805f006e00d40078039007602ac0d18e1900ea399c69e8ed51b4235c436381bd007e0f2c04a4075861200dc01a802b007616242c380bb1b3634ec6b6811d016a00fc03a908881770c249b186571e063d62008c03900760c7405d830906960e844bf801511c2018402f8011001e02ac0d1819b1c560dcc3d58d471ece042c9c8835b12690e8618487171dcd0c76184831d0e2e14cc01b8da300763b5c030806509ae1214770431d863a0c2430d801500c2017c01a800f007602ac0d1819b1c5a38e469a8d5b0c7641f4717425381b6230a077c051002a23b42b8857519be238a06dc0db01de0184031869111760c7c43e830904a63b1a077c0db07aa03bc36c801500c2017c03180650e261a442d38281063e22ec218887510fa22d4184826f0b023a3206dc35501b50c76005898686330054137887484c70054009806320c2337c0f882e904c5036e06d801300c6005430781f30c520c6484883d486330f54357806300c20c7c00883190dda199c463431987aa1abc086c5c30e11036e307862906a60d0c18c806100ca136c06d85391eda0f540318061063e004c00a81f3063a1c4c357831901de004408682f7050a19d4276813f06521e743ec84a111c2237c1d088e689430c6407788bb00160e8447e91dd13290e8633e83a10942197229cc05f06a60c640308011001e068c29c460f86a60f5418c801500c2017c008800f0c1e1df438980ab034614e418c805f00ca0c741fd8463085d1df68a483d48cbb028c4a2462980c6018418f831900ca136c3398a908aa70054113887487ab014446543a18b0215d44ce431980a2000400a8875185221f400a909f00c60184614831f11760c2418c88b504de3a3a18cc0510f66232a05bc60b089e4c72028c051016e22d2028c8bb00a203bc2a9945b1159014602888c284a700dc01c8e690572368a05bc0b700a2154c46186910bda0054218887d117619f434c909f0612256c43487d91eb2440436088b10ae2181c32187191e0502de02880b71185036e0318061063e00dc01d893907aa23c205bc8bb0aa60d5443e83430d32256c4338f6710620d4c44540af872e3c7a028c5530c520e84028834f016d0146028887d015e036c43340af80a202bc37b865d1132443418c82528cbb02bc32e9425113d197628291e087430e84314c0510aa6220c13780af00a217842fe80350076402c43587ed2916189a2a9c01510e902be32e86290d0a01442f085fd129a1a649ac912910ce0d0c2a980ae8cbb014488c88551ea24d648bc8fd90d46258c2828f6d12e518a60288629121e24843be91188c531a1467980508aa7014406dc72f252d02be05b88f280a322d40288685002a036c46989210d32256c43488670fb21cbc8aa80ae81b7036c1d0c0150742239c49c8605044e0d1c37d885523bd0e8600a8553016e0d0c1d088748aa7154c1d0834b068e23c22a9c01511ae2b6c46843a18d32256c433831b8e5e477a06dc2a1063602dc127834305f6477c42a8f5111761a644ad80da863700d401d831b0742217442a90951ea2256c7ff8699133e1a8c4b1841923e22acc4a6857112ba265a1d0d1df069621f218dc01511ce2344184834b01b71a643428015006a00ec20c88d90bd2446442d87d90d8216542b888db23e2400c4714051916a18a4031801500260b640f886a50d0a00e401d831b11ce19741828a87128e08d446c85e900a24014594857111c616542a98dbf12be005449280db0742236a32ec0150bde17ac46c88e1124a036c46d85710aea36fc471431b8d0a142418d82d910fa1f0c445431ba0161a9416c806100c60aac18d88bb10d21f64342803700760bfc6cf86c28c5329cc44f461d850e1dea218c431118514263528c32849317f4312422d84660d6495f40bb8bd6154a057c0390076246448e85eb0aa61d742b886290d81005605d88bb0cf6005405785090ae215e4458929519e6220a057c015017622ec33d869900c2017c01c803b00c6019445a8249045a22b42a9875d0ae2164c43e88b1061220a43608883108602bc990422d802a02ec45d867b00c2017c03180650c3a02bc116461d817617942978015117619ec34c86cb11060404182888b0f8621f41a58287206a1b72124c8b5017622ec2f585ef115a224449280db113215c42ba91f1116102ee45d80bb1186092443e80ef115a1974448861d116919761848681002a125e34c94368493230c07780bb002a1a441a1835111162244456832f0492220c17d826289070d3c348431d8bea00d401d831c8493003400a832f0cfa1a642418249050a341432e891d0fb24bbc46a448380c6018402f8065015e19f400a86990dfa) (ReplayFast.packedGroup 6 0x235633f88d491b719f43e287d90a861b040dc82fb059d236678187be8acf1a34144856691af01bc8bf48d39f6a234c7cf477b85121dea469c59316a523467eb8f69243d0d26344868d1639094e1a482528d2711cc7b2800f0d25232e05e86c30d7e042c8ad45b38b6a16cc5ce48c3839a13dc89747d1839a13dc3e848b189ee073437e86ff0fee481a41fc299059d1e8610b82ce8b6f1a940e687f709ee1b2c23484df0b6a16e42c8c6f921f6219a0e6c4f710da48548bc8a61039a13dc436921510be234a0e6c4f710da45e490a90450f42142c37b86ff101618144658ba9001a07344588b231186487a0e6c6ff0c0a16dc37e86a30d2e193440586d1107e23440e682331ee2247c2c841cd8c0a2a8c4729341039920fe37f85b70dfa195c41f48cb90da13dc37e86a310161bfc90a90450f420d0c24683531195234e37e86a3208a1bf437f880b0c9a16a430286db11a5230e27b9215028e230a469c8c718d9232e50488cb0c0a2a220e6c5b70c0a0732468ca8911972b2c5d145918bda2d644918fb315662d2c2c88b7a839b07344748a950b222b02463cc2d15a240545c448c389ee411440588b194122b1c7b88b7e8183493c9aa80c08b2f0fac99a90d881e303c417d82d088db0d1c46142c389860b0a175c20f08d90206040809a83cf079c2cb82ea90630dd484b88308c571acc308800313020ef48f881ed042a003c337883d07fa453c21983e5018e021c044862b0be64eda007d1f1130208540f683bd0d66184400188b109563bfc084812f0f66003c21948c38bc21b9442e885510c21ddc7c3920c91571b34849487b8d0a22ec8928d7a8dc30d1c7eb88671ece1cbc36f86510dc10afe016803307d6178c60088ba806300c4017887b115622243458289057e00c4019868b0a8d22ee234877e801f003c4a948b5801e255a2b4c00f0ad11c6e007871a9163003c4e348ad801e3702452c00f1bb9227e0078d929133003c5904891801e2efa3cdc00f0f350ed600783b48747003c1d1446b801e11aa445c00f295d205600788149107003ca234155801e0552230c00f08c121f600793e490eb003c8364871801e3e5a42cc00f237921060078fe4907b003c8634829801e4322410c00f2189206e0078fe88fc3003c40d47c3801e3d2a3d9c00f200d00a6007802880e7003c03942438c12090a18ccf850632210a0ecc6d303b11e767c693948f2b19c4335866f0cca33ea3c4c79505c91df6285891289e700c4279408d8dee02322afc6cd0abd019609b80648d9304c482e44d58d9213523b3c6f7107902ee34f8f108117022c05d475d8dae40fa39fc67f1a6d1c2e344900c8e0b179c68346c78a06464a348c67b0fc119ce3428ab88cbb179ca5244978cfa125a314c4fb2299098e0068fa4822b0454131460f86b21e22238c4710e7d0e2e23a838a8bab17ac8e742a5854a390a2d3c00d2499161e006917c8aa700348b24541801a4ba2167c00d059d0b5600682d485a300341684539801a4102279c2890ecd128600694a084071864a3641a58406069224dc5ef1e71120e3428e0c886308c497a43f78c164f721eac6b118710eb60068fa285770a2415d43a18cfa316a18ec68715510c6634092b685531b3415442e18cfa4b7a16bcdfd1d390b4e33e943a853f1a64a1a42818cfa512a136c5d10ba909ae00783e7043e41ea131c0d501e9094e3978f6705124b3c2d8832681d30be417980e928c5093e007815109e50786433872f1d7d054e6f481851b0504762f884128217049409186c28183111c872842b01824ab2077cf6325f6257206dcebf1f8a444205dc00f046e054a05ad0af216a087c224860b07e210a438283db0991025685790b5043e11242f783f11bee1054064838d0c7a262c13d4075801a0b4a032d2570345018e0618fa080c3165c84e405f801e44b2028c04328d2078201dc135283900e6210862e806f011426284b9075900d627f819b246a45e2015c7d90f221a7c17f8f8505c215c46f24015801a0a7c16a40138d0a43bca41401180420fdc75093670839003e00a802b001e238401a88e6801f00ac00a88e704a61a0c00a802b001e234c031801303e2014446b80ef1f9e2114a04400f84a6014400a802b11ae0d1c1ea800f0532093c47382fb0cf600d447090b110b6215443087d91f0e1ccc880837311c600442a983270cae1b042b882630e2e066c46f401184a6014400a802b11ae0d1c0078299049e0bec473803511c200444d6403584a6014400a802b11ae0d1c007803900761d742ee85eb0022154c02f938c805700ac028888a805722ec01a8871005500d6129800f007200ec2ee875d093500ae129867b068e089c00782ab006e00d40158039271a1c2c42d885510c2017c3ec8f870e6609b41358327050a195c1498295049e0bec1b986c10d860f4c09283150e721cdc3a9876d0e8a03d40df937d1a61017e007885510c23e1c399832706e20a1417d824e80a3120c0074011863222d2007c3d500220c640074011802222d2007c01101b601444d4801511d6017c03182810c2a01940308037006a003c01c803b015601d49e4831f1362254418485e31d1639746cb8e871a72359415c84070306078a03ac0db002a003c02f80ab0022018c140806500c200dc01c89890346066c6c58e231ab2389c70b818b056e36dc16b8e2080a3))) (q (q (ReplayFast.packedGroup 6 0xdcc08b8125093d120e0bd86bc81fb03f46f9817902fe355217fc2ff090630542818c368b733da48bc432d89f2051c5b6832c815b02b449983a68b571a247bc94aa8ad3114422580728a97152c27b84fb15f9152e582850115fd14fe58c8b1109ea2c0a261c6890d1a2c7a241c5050a9511ae29f800886a3380470586211c290bfe27f84fd09f2303a0f1c25f0846176a060c00d05360d449e9400988d628dc0f18a570a0a002452a82ff1486120c060886688ff16bc32784de8013078c52b846b146e0024503847f14e627ca241c009140e078c52b880b11ce27ca235c00904b6281a18dc60b26a10bfe0f18a5705fe28dc3e88a1908d213dc0e687f709be16d48428a550b721b2ca6589dd1162294c434869909863f3217fc009140e078c52b82ff14324b2c47d42ff8012281c45782ff115a295217fc009140e078c52b911910aa3d44474941f13e500260f18a570012290c17f8a51055e219c7f784ff11f228a47b691e9146d0bfe52981e314ae002452184ff11fa219c17f8a55068e0c6a17fc5ed08d60d1417f446b83c6295c0048a4309fe23f4437873303360dcc18482ff88262772179c6992245002600489dd03c6295c56d8a5280130bcc0048a550bda1c64377400985e60c8400481e306ca0d8c52982990c1a003452b88af068e3c8c51b86d505fe28642ea942507ea28a43cd850725c10bfe33d81e314ae17a47ae900310aa293c7a88d671fd628a2179ca5108d621a41798a2914a61f640f18a57065e27cc528832100120d9447a8dc885e7294423588670e5e294c1798a550cf635ea179c2f314a211ac43382ff01833fbc7b180c1143111ae0f18a570bfa4164514846b0a0a0bca235c1e322f2295a17fc1e311da295a157c4ff22f100261578a55115e0bfc5038009054211ac51b847f83c6295c2828f9911d511ae0a887c306810bfe1578a550012078c52b868514a61a6437082c50c0218142d58b29149e27141429460855f078c52b82af06860d4c1aa8a0713ba3c8c51b82ff14521a8c28386fd10ce3d9c9b5921e85ff078c52b82af06860d4c5038f2305e73db451b42af8012078c52b88af05fe2864a65854d13ba197c333867914a60abc5218f0305e628dc4568adb140d0bce34c84f708d2131c3be87d505f612241798fb512f50abe0f18a5705fe28645298699299627747f080090e3211ac5288a3715b6281c53882a7138a09f40e9946704de21a466c8e911cc20abc2af42ff83c6295c529869905fe28dc0f1824714ad0bfe17f8009109211ae45788ad140e2ab452981e314ae1c645288adb26b227744348299082602c43ec85c3145216546e482fb0af20b3c32c8a4e85ff294c5218f0305fe28dc7b684d11e190bfe33f81e314ae1a6400486cb09ee43cc23486010c0a16cc2638a4f138a0a144219460849f403c6ef4009801229540f18a5713e611ac4ee8ab10a12281c14386a5049e120c51b400993e6078c52b82ff001229444f9846b13ba0bf40f18a57115e22b451b85b7062e290c38c8ece88d7078c52b86a511de315c8e3922f146e04fc4e2946710ce2c4c3398a192996295217fca07065e294a004ca530012186c4f981e314ae0cbc503867f060a1a947ec88670e5e295438e92971c063b3c4ee83431e8a0a6c87a893f138900260f18a5713e61a947ec88690fb20cbc503867f281215c47d8830505fe293c3c888670d9622bc2ca8a290d6222444ee83170f260a1c67181d71072002423f93551d910bfe0f18a571fb221a43ec867f10ed078e3c481e30f4a290a051c4f5014618847b041e388d6294c0f18a07115e22b417f8a3688d729542358a37033613e499f8a5288d7078c50388af0f3a0d6c4f9856908d627723cec1e3140e093e457824e8ad329540cd834b1efa0c6c3d541e394a6142c0cd81e3146e13e447841e383c628a427e879c83c7066c52988af11e62714113880703c6295433d86df063a21544ee8f870f9615a20f1c8f3138a1e24389942514a2078c50c4807868a0d1c4ee886514a91e760cd8a530a161e24514869d097a44fc4038805100620343bb87d91ece1cbc399911f13ba003447f8a550e26294448083430a9a286421b8f370f3a3cc2480c78506e627141828f4713e523fe33d8f9a91e3051c46c4887911e221a477c8ef140d1e263c48a0711e2294c8a48a4f0d5e3d1c81489c514a2167413e857904de3ae23c4c789245227ca3c4ca53060a1e2452192a514a24c0c8098a29020613f447f4789a05e271437b9025212219ac3c48f6b146d23fe6f5924b1dd123f690a8a5291f728a447cc19b11f218a452a48f991f623e41aa89dc91f7142c37b88f90ffe277247cc6a309f61bf443487d9223e294a47bc289068a0c9a47ac5710af24a5452747899452295c52986a90002452452781dd0206335c182878891e71ab48e88a071e8e23c64f988ef8202294a0f1c5e3086e078a17fc469033613e44778a1905fe28a434e84bd227e2014a6587d91eb2277217fc8ef143213e447884e1028e4ea4503835b299627cc18b89dd05fe3b8a478c50b2032200446e48ef89f2430c0cd9019100244fc28c8a29086e1ab49af8a5091db14142838a371eda28a2475c8e70a0a28dc7f58229145123a627f88e7a3c241144e2860f149d23969e8942091c70a1c366846f11c3040c41c878f2409237e7ac916d243d) (ReplayFast.packedGroup 6 0x24f62f687190dd901d614c807492734ab420f8ff921c90e0e2b89072815b0e0c05649378d024bf220cc4191ff20f22015c28700550be6a4882f8926b42c4004492b8cf64cc49154919846609ea489c5c70b9a19022cdc8d725ad0b1e163831e8b33166c2cc8072870b0f741c2490987ba4ef2482c0cf1f41240e14c82d091e344545f046458b92173c32248ef841a4a6a476ceb11d56143c71248e9801a4b9a473c67b23e522be2e482648ef71b3c3bd46f38e461bca325c4b9146108c6118864a913f3bec71e850f1e01117622e889f0a1e1444795445d9c9a39542868e4888af117422b8072810318b4040489f9e62144c79b40cb85fe3cfa040c63501960202427ce571e76143c79f48158c5a2052392c5c70b9a191a2d9c4f708d216ca19cc725067120e66f38a7f1c1d205631a85da8823032c208480787ce0f8c32447cb87be201a1e0c63d079a0f04688425384a61eac7be46a78a0a1a9a3dec047009a10aa0f6c1ed005112d614484b48a2f066c27f85168d4f214c35388670b6a416a28bc5170e624802372c4f915321944677447f8dca11fc36f479b8bde2ce2378c4c7100111ae2f2800884af3eac376424d849a095c2ed417f9ac211ac6f3817f1b0116e63d994bc87631ef41d844b5828e12d204bc3f122ad004604b801081d319d407443d59a9235720fbc00f07a905be0fb816e8b4b179441c45738d5a1d9a1fcc6af12050f2630583c887170fe41c5414589f205122b6c6d50f35152e36a881489b31ac444f446b8302060c6a6442f9cae3cfc0c08de8865316e419443fd87be4f1a15bcdad056e3ba21e3c5d10b9610ba15bc2b71cdd0d4679a90751d6d0cd62ec81b70f650a76508810113f90106489804083fb3f647ee824882fb508c1b3417b84de26fa0b7d2e503f20a741674157866a0d8a086d2cd0c4d03262ef8008802f186c4959149002e04d49d08615124216942b684d707b21e641fe80ab04aa23a2041c0831bea37140c38e58810722bc0bc817d1bd501065f98bec805f1bc4379865f021900b62358eb280431f2c72b401792562414427892b0082008401780c9109e24ac8a4861b0c2a00b429683e324be005c04d402d89b200b2017c1570106008492f892b0042213c473802f1256213c0bd41579256008442791490c3614b495992af06a2152c47a816302ad00be0b18daf005d00b68a4802d2741055e9da848281a71a148904021909e24ac010804199f21342017cdc51cb2062c6b14021804224ac8a4861b274200b448f9480805b2ad41ec4021909e23b430d88f109b2213c4959149204a4e843358f6b08a200bc21285a51d863bb4089817702de0214883833304c200840ab880901a600b402083c7222a07ce2b98008808301040fe8357055607cc1e3ceeb1cb63ae20f9c3c71d6a09cc39b875101ea23ba0f1c1e3011100be49590250cd63dac35793a1109e452448f817702de0ccc010802f06c245040f993ed121113661f184d8920b4ac48c648f19256213c29684d091db4e640b7484f9256452430d939f0b4a23b4427891921c123b630d892b229216949cf88e8896b11a425a48e791ce52c2009c3eb0025239e4738d451b9d0f1e1e683c71e3122be6da81811c25201e1f1841e88d7398c2358ea4856b0ad448241f383ea20cc0f9454b926a152c4788621100d08ee118823a900f22bc72541b3836607c215ac2b51b2e0acc6c847cb86da3c121b5c36b1dcd054e0a98e1089071f2c4764351926a0d440bc8807090618846f644d991ae1362474cf331d6a18847a0417b91d205ec6ab817f1b6905ee0bd81791aa123be6c7836f1b45120e4778e0081fb120c07e49359f5238a2495c61b125624ce3d2872484db4d44136842e9263186c392492b8e2a134211dc36104760a8c77c49278b8a174420a492390fa0b4215ac90505720ad472e491f80e2247a490c06b00ce135a2d2c3e70b4a247e03684d692332464427491da91e4ed207ec0fd1b65213e427921d09ad00861ff802085af0b5c765491984a2095466f83d8922716042bc8be8922306c40e9490fa47249ea484c61704c9241672f8e83056e3662481c35b241124064f1830513a123f613789b6893f09bc24f48f98bc2409a017c01f11f100b60178033005a34ca47dc3bf22ad00963d984288043008401243d988560f6402248f98046055a47acf4726fd011630a842f08560fe41df404180820112479cdd502fa36c2022c0450086371a478ce291ad605fc6e848ef9c5205e46e848ed9c523a641b58e8e91d73ebc9f5836091d337d46b181851b89239e0bf81811ad122be6be817f1bc1082e1058d429123067c0d0807290cb09bc4e04839a1621a0c931483184de272a406c26f13791f2e13487ca900f382c72581791bc11f2e720836d06d238e23e1d1051af514fe025853e8ae716042b98a5a8a9737b40bf8d868a7f21f401481af05a9082e0bf8d8883ff152c29f41fd83fe1f0c10581fd1cf51f0e0ff8e7104023a320ffc1ff041a082473a44118822026a3cec71b07ce449a108c21103e10ed615083b48efb11a43be478988d2230a241cdf3090605e40be8d4e8ddf3ccc69f84071e4916ce2d98bbc8d7b051c80c8f87230a3d5202fc137019e017a270c46f0a061382344cf470e4519ce96193368cb300348b9464f88d20b0e33f82c2893f0d1441841198232)) (q (ReplayFast.packedGroup 6 0x7b6088911300a229c4148404d973601340f64291943e0024a2d89bc851f284c35180511fb221a43ec87fb143d05f60be833c80a30444509805106a617b435188110dea196438c86650cce19e44a3905f09f612e437e88690fb20a3c5798f5b17b50a3e35184fb0dfa21a43e9846f22d21e24244819516c10146351894b115a2f6428086fd10d21f64530805110e62bda028d11317d614bc351894b115a2f6428083530dfa21a4365846f14c219f483f828510ce3fbc3c889490dee19649ea80c10bba04fc0a681490a7211c427385710aea16241f78bf103da2d241b3830502060a3c148823d00a20b92088c111108219c450e85ed082524261aa800d20c5210608888410ce204744a08a1e8fff0d543ff484194261a8c7ec88690fb2372450f467193aa19dc50941119426141c35186f7172a485443487d90ce22b94006835502222ea2338cb950ce23d62088cb95001a047449e8671172215145c940e78222039c42048eba48a41aa35ec46f0a061af216ec2dd13ed0e861c683a091d323a45538ac50b022b1a474cac112ae2afa471c685172a433c5d148d987ce244c3cc48a59dd238e40c08dd68cc7198c04142f9900e0be21e5c3cb0a0a141c60448879e2e391c0c08dde90cb2da4624810117612136006943e9083037499482d0904736ec92c94a3059d20562f585990c8120361a589d88b47168c32047af8a0a239a074c47703d603a23cecbad14c204045b24783869e161a3aec91b0ff5138e28288b7028e0fac32a84e28ac318448a79325077a158423b87b28b2f0d3c2cb47598d3e3a22395c5051ec61fdc43691788dcb17f4282903c8b2f003414d853710b211942cb46c990ca28ea33bc3450acd19ce4068a1c865f0cbc4ff4671972a12ec5c646699ea64d62331d1071099193616f884c800f001c8284647800e4422118c007046118f600388148c5f001c4744081800e0202126c0070499104600384108bb7001c9d241e3800e078a2e8c00711d5172e00386728073001c01c45c5800e1d722dcc0071219076600381d88163001c0584259800e09622d0c00714d912a600384a88aff001c452455d800e4fa2101c0070405154e00387828a83001c6f8453b800e4f8a1fbc00707ed14de00385528a6b001c947451f800e4e5a269c0070c5d132600391f48963001c2a044af800e3dda044c007011112960038fc0892b001c2ed4485800e19da221ca1d284227aa207c1091081101e1a38886879b17242e786408797311c2818c2a878f0feca5e43c18d360c2c2bf86c08097141402543b185b2040c8078dc287570eac393437b8bf62f8a0c1c37b1abe060c0c08d4a86f735fc72742dd860a2982021c0430d222692108c581215108064a8895280c3084403041f5868a25320e8c3451289045e1a386e481d31ef42dc40938e2a1eba019c06f006501f627e919680b719ac074404f881e2422025cfdb104e19341f58655150a137a01bc3c3006d010635488e2807b142c46c403380e21e72003c033007a001c09c85cb0ba21e6426d403d8066001c01e8d27009e059c36481f503a225ca01ecd1b000e18f429a85370b3a186c027816702b205946588c8500ee010468a84070172024c3a587b9007901062d0897912e500f631e83cb087d00ce020850b000e18f468d83cb0066001c2e28663009e059c37a8974806700cc30d8d150096321420380b908861f343a2803c809718f468d8971000d010600385231a5500f62428093193201dc0ac8cb080672b24003c63d071a14d429b853b00fa016c025804d0992001c5498cc71326073c4d5400780fa01041e380070922134a003c4c9009a0f040248007009600f431e8033194e33546878d27022e08041bd855d07621caa0fac63d071a26844b6407d998601f424a804109a24e748cc8491128e07d403983e312d507d631e8a7d1a4e0f3401985370a76044c09a813b025e32646768ca701aa08343ac82d905ba07d466a44958082251c6618d1b0a1e348a1e3c4b10992013402580490a6e349c66a8d0f159e191a020c663094a2a0c49e80410a3e19a433885c5009e125441184af08261cf2020c4a50c7a0e3449385370a6a198c49e859d1a2a349c0208407190a497c1e344a592f6129428f8d2a808314dc29a804117d62a9c5f844a592f6330c6919377094a0604653497b92ea113c29444959a4614dc29a859d1a4e346c33486710956343c24a89cc92eb2bb469546898d1209f24b9ccf719da0da466d497182ca121464c496d8a6a0022487d239121e27924b5cd231a2a1444661421b84360b3a4b0c5ed2635191e2ae89608993017402d84c8853b0a7453442f98c12191a17ac2f905e91bb656f86ec8c8f192495a864692d317bc7ca49678d6a0bda361c69925fe1b0a030c06103e124562e4908683f3182c48a864680c301840fc483190622982420c4ad009a21024b1c65f0cca12ba0e3ce1d0052071c9e0495f93a6278c08089d08c5714dc31549598d4a420c80449578af2160455e495591fa27824a9cad5060a2c024a8c2fd06122d6246fc13f11bd253634c830905122c5c94f494585fa4f9a4a1c7d905b51b1625d827924e21b1249fc93f15ae0c145864597827e165a1dcc67b0d0e2c02012c569004907b63598b9b27360ee40f6493f861224fa4a0c581001124fe58682fd16cd0cbe50f832f13d5) (q (ReplayFast.packedGroup 6 0x3b822e0cb3f020616645dd91d90b4719ac7b54599892212f40cd8e53231a371206cc33d141a164c4198cff0cbe45242489115185203642ce83171406282c00b85032001159636c85970c2e15922cbc597175e164c5e585030922100c47145978b2620cc2cb85990fc62cfa2ccc5970b2619ec85b45978b2620cc599875d1761164e8718a008aff12f428b457da1fe3d6a221c5ed1b561c64850821f222a110c001937085d30ba441f456f8c3609bc474456d95b62eb22b4c44d00e50e2e1c580288993066c37141538542132417b81af02a50bbe14c800d2836176c17782d0818b03147188e2f0a1a38d22b0cb6b0fae312a15dc1b90575157634c9215248a23522abc6b50c5d152e25c8c0a83c746240328edc818f031c0f14535a1462b4c7be45118cf61442298c7132121149648a805f12dd0aee14483450ade0aea171c3bd00060b8c2564511860a15f2001c3bd000513b62e785c9018e022223dd489273211ec276450f84de3ad2252c3532449006e00d88728777006c1dd44a3803615fa230c01b0b2d115e00d881480bf006c02f41c78036071a214c01b0b31106e00d8456866b006c19a44198036248a202c01b11210fce00d85688117006c045426b803609aa1f0c01b11690ed600d88ac873f006c44c437b803615b2198c01b07690b5e00d888a84bb006c2a5423f8036220a10bc01b08c107de00d887483bf006c43841c3803621620d5c01b1079055600d882882a7006c40d412780361f82086c01b1f6d00a600d802880e7006c03940618bde1824369824b00c247440868dfb011242ea086c06123a2043409390bb26fe1062093c06123a21824388853704961b4ca0b853b00360a6c0068239046e0cc401484a505a1043600d80610536003436988290a75031628785111db5018603087032392018438b86ad128e134422487030bde176420d845d02b6471a030c34f216a4c0c00d829b25da18248fe85ef018a4aec19f80611b76208c2ec94a30b260b3c10b827b08ae4d340828640818b006c809829b001a17bc30486d3066e055424a83f3018a1aac7d3853508f9031636986090bde0cdc24a83f30aba0a6c97691fd003617bc6dd94a305a20b3c06f8217005209ec22b81c900d6168a02ec67b0bc21b6c42d87d910ba1fb440f85310bf615e4348884b0d36070c43b805d041a188c09383e90eb617043b7823f0356077a02ec5fb0af20dec995862280af182424a40498bfa0432023c6f10a29006e02b801b0f7a011c0248153008e012429280fc80b33cf43968f2880af006c02c87bd25ae031200dc047009205fc3de805900ae006c02e815914ee068c2928447073e16f20f5d1a10db506ce5ea869911d5060609f88c282f3532c4f140c5808e012407e40258e2a4522007cae111e606040bc8e0680071ac43088ffd23e2003c001821507ce06cc267802500e6476485580a7018603149da836705ad06ce0d98eff025e10120d9d1f127fa128c23b866f1ffa1ac43088003001e019c09c81b3085210ac2e387b303d602220d9d1f1036618ec21741b38cde19948f88ffd0c2252ec46b83f10be610cc24a825d0365009600791f107ce3ff410a86b10c22000c87284cf23de15a4039842908560f842e380a703ee4b943328556801f47c47fe82150d6218440019231001e18ac23b84cf00490b8e8f88ffd042a0b8c08385690ac1239613e8b8b1d6923865ff8c2d102631222c9c59319bd234618282fd13c5224e1aa89e290fb111c49c4873801a21f424248418ee213d45d64811a5664ed23fdc7a506791e3e727859b1e59150630485408ec31cc489846e389fe39620a2c14709f21b8c0a287f71f911d660cd8fe2841b08241068624806b10dc01a473990623ad22bfc6d10bda15fa0d6c1ad0db918ae80a862a802717a400940e581ca45ea372c36d1d691aa61b48eb48ab30f3c09387388a27244c2ac45118a263b7a287c5110a1e3b622a8c55112c106ce3088ffd092a3fcc0d942b99ec61fcc3e9917505721c2a343c503142519e635488e08ce30d040ae93088887113c29343bb87ce01cc1108d2886df040c3ac433d8c2a1592197d091002e14aa085c10b061a0dca172c5070b2a491490a42e3809242f2147d37f206d093e1a3870e83db4d74004418d84de26f40f68a230c2e06341979022831b0a3c4f5826f137a07b45118a1302060b9450a833d031a27fc1ae824f24590636281846f0d52040c14681471fa21d843c7818d06de0b8a19ec1ed065f288c30d828105cb0b944ff828f13d6040450f42e584de26f40f68a2302a24072147c26f137a07b47a38a228503023450f41ed8bfa07b4509828113fe0b944ea83451e462854239832f13d60cf409f88d10d420a3a19ec3451e463d9450a432f85120d142fe82fd28a223944ac87a907750b960f68a1305ca02c450a8469050227fc2fe889304e2416c79181470a0a219c1b4834723ce139c7e88a2108e20fbc32b811d09e600241708a1e85cb0a041974291828e11a42828fd0851f003c50d428184de26f430d828f14e227ac22188690fb2287c889828100110a3e13789bd0c36288447c828f13aa1a1c1a5929710aa3d44221860f2006286a147ce9f0dca28520f6c49100a223e451086a30bfa26343428a151252096c4ff411186122402028c28f14260144088911303da2d2c5a284bb0a89) (ReplayFast.packedGroup 6 0xc4c039426b8686211a133c447012e02941f888f5082d09863ea87d31ea2216c89c4259988e0014631424d9aaa062c6d9422f8b8622ba113ceb11e020da47714207840e1a1c5ef42258ee20f2a10ad10705be01ac47d420b859a0b5414c93b480af1b4c02b42078a0e284a011c6cb0d4a164200ec01d00461ad420741f183e214142838a2483e329042818a3283df12f42be41df8cf621a443387d90e5e465446541d38e2e0a5a0e3c7171e0d06f61ab890f1e0906ee126827c835b4ac41b041a7a5e62f8432440898c16022200dc6d5003505ee0bd8a2c811f1a7404741758cfa1fc2090c7171edd04262eb84ec806701ac01940f38cfe0d22077d1f11ffa08541de8003095a0bc4308843304c207c4358906900ce4e12048c2d7038d023e33f86c480f71b342d9407984d6077c29340778bd60964454405d884e031a029c5212289010e1058d8c802742c442a8f872352216c3ec885d212a1a0c2f281ad044e180c2ba83c109aa1694a26807b06fa13ca008cc65222a31ca002c53d000a00448ea93550791004600889a711c900460098011000a17d41a98cfd00021bca008c0111421004e0088a110c32279c532801305b2183c5348a6b0d9a21ec021805d14bd004e53484690a5e1b342c0831913f90046234853d000a1b340098a6500a62e2c4f38a6b0bea004403b8b8b05120d1436885f5149a0fc430c849504460cb203bc9e705120c8429e852f189e29a414e865f0cce16045db893714661a6c52f861303de519421894cd02121362029c9e714ca35dc1a2832108d214f429786cd14d20a742c091dd126e014c4e7869b149a297c00092951e923ad41ed93f880a70c943d4837880270c84540853d0986179444a400b87da0fbc39340059446001450892f700f10016511800500f22324466801314d601dc02982b906a629a42c08a651dea13e400540778a5e52ac32e85ab0fe61f4c03b870a80a701e400288c9119a004c53583530a7a04fc95d81d31cd60e5c23485e707d61a2c297805308161f1c3e9870b090e01de158855f0d6e29a2029c13f119223340098a6b06a60e5c2f383eb011e014c20487c70fa605d4385405380ee06f40dd813f072e11a42f383eb0d1614bc36683d1017202443a387b50e760c1c07981210faa1f7c80c878b1ec60af4142828b067e1ca4111837f0a061cd42ad83b280270e5c2f383eb0d160d2c36e801310ba216c84a87c90fa6412420593e1024206f403b83d101724222002ca2301de140c3668079034e11a438282670d160fac02980b912ba203c80c94ab102e1f74385812100ee1f1441788190e6612dc21a82bf040e3c0c294937b0e861d148db80050cae0ac41124005832a0f3c2ef868b0a5e1dd435d8ff506ee187c13887350e6e00141174225855a0b82103c4690e0a099c34583eb00a602e421b83cf12ba203c80c94ab102e1f74090807709961fac3a2809083ff000c99241a7944601e44ae8705101e4064a55846901de099c1f5868b00a614341e780b926f61d2c3dc844080f314f457d83eb098601e4382895d00a602e4407881720321f74a55870b024201dc3a4822480f32bec0ff84dd0a1611a429e84c30bce0e5c1f580790fb61fd43858487024252ac1e982250eae1e9c0d384090f8e1f1410384a70a06132a103cafb03fe01e442e8571164e182c22784ae834f2bec0ff80790fea52ac3ed870b0a7a130c09082250ea61f043a8839708d2121c1e9850b120e242c0d387370b0a11020d3c43515f607fc03c885d0ae210e4593860b095d01e62f3839707d642543e490490812485c10380b907a20aa403c876b034d0aa61cb85e70f92485c1f584090172142c29e84c3120e242c1548441211e1f343a281210faa40649bd9482824311a41cb870b0242121a26ec5e7072e0fac483890b0a5e3d8c0778b2f22ea1fd43f987f70ae2081c1e987c90fa6217c20492170e1610d405c81210e6e1da40d388ab055217e459384af895e455459644af812617b432041a7834e06fa0ffc4af15f611a429e84dd165e099c0ff857123e225da257cf0313c5118e25786b508ca21e40e144018fee0732034c0690189043e1f885c4814f029c2c980d91262029c20085990336043c7a38b3f0b2603642b283051dc640ec72a410f814e166420084fd174a13e47b68bb0814f166406c87130b8217cc3118437014e13f45d140a78b82166406c87130be6188c00b8f470b26100c78185fb09fa235c087859b16620c140cd81831c62029c92484628bf717042cc80d90e2617cc31180170bf5188e4208ba0811b1c4c04645fb8b263c0c79545f38b8203643898f470b3210042f9856516762e8434f8103166d17ce20185930b32036438985c1086e005c2f98f0303361e3a2f9cba3033612e43c745c181b21c4c2008f6d0b8202342b245c181b216647b685c10be610dc3f790168be713e42e0c713011a2eba2b2ca610e262f2a200c5930802002c2c98a49080328348ca885f0e623d1c2008565232a216c3ec84f920862cca2b2c5930e0110067b685651401006e2398401003515962cc85930d0a436442d885f0fca1cc403e8f470aca44c22ccc9470b271bdc00080d88acb066c59a40d9941a15942c98491106603642cb8b3f020617045e380170be616642958bba8b8320cc2e085f38ff62cfc182849117764f0c8c384bd2306))))) (q (q (q (ReplayFast.packedGroup 6 0x491c52c803913c20a1c060857122460c644218f510f1a202c05d87930932075c7fe8a2c81830c149238a59018221a44058771147614048f88a2c81830a1c182924714b219f434c86cb0f221f6430e80bb0f263ec4249883a8073282c7b889f726ba0024182924714b2184c119823d0cfa22cc34c865901824f5414d80390b8e177409f8a2d044a070408193cf233a21a429c8125033212fc3c885890819024e38c810b01250446004803185a600c2085c1a526ba00240c6811105a6042c018418d834a4d74004800d0a9a4d64968886b031a425425341a586aa0d0c3d283530352069418b8363037e274c4f483090d321b2ca10828710d2338c6ed41bf86a606a40d2810115b627420d4c7190126282a0d2c353068600c40d2935910d6219c43787771ece1ccc0d489d30f0a26da0d4d35910d21f6434c83090d02448c334857104de3f4c15d89ba834b1ba41a1869926b221a43c387d9034a0c24340912310ee15c47e992950372535450441a593a63c8c12e89d880630024064867d0b0200c49ac92d1258e151424b886b10ce09cc1388309212a3d9c4e9887f0a8615643b6822b037e06a4193410ba6b221bc39988690fb221ac40f90950d3219f42ef858125a24b1c2a2810b2246150c1348273079e069447e822d0732277a088c111092d00e63588537040a00e20e0c80b01de08920dbc67d0d022c6a0d7c36727a906ae359856b040a0ba20c9c38d249d00ae0048a3d06120d1451a819b0eb207d41b989c114821eb43ec9101147200ac0e040578e4a24542f68056831324cc38e40418082284a0b6d3990a5503ae33a82a301d60e7a0a9ca69060a27f209ac3050d85039607293870a5501ce1f280cf00e504b60bd8eb481271e94080812d0e3a27dc00680930d3204d41a1935d0a9a1bd40f68a1d0b8607941238a5914761acc10280b1107e054c51641358f4a04044fb871d012604b47918135082604741aa94cb0b8630ec5ec81e5187e1acc10282e3107e30240a9c2fb05c904d63d2871d025a104c3d2810113ee04b4058871d01261a642e185f50be2287451680090a0e079437e8a59176621a2096c7a50e3a024c56d89e082270d1c33d86cf0b5a3e4c9c6410d814e26ea084cfad0a524d2c9a840f5828e0d1c28186bd10aa4e342d885af1e9903b65a883051815037e1a7815901bd038e0c381891a99037e14d8390815319f434f80a881ab3ec493886c6818f2984505810113ed01ee781867f0d3213dc03d84690efa0a1426382fb05a21f54907408b801200145204081a6a20f5c2bb400385c63ff41de8003073610ac25692bd0a5101c616782211099013e021804f125a251a027c52d0087008402180210536013c22f84050552034419f896f0a4a086a027c0cf25ae3e8415c4021889e00543ff871e802b0054357829b00421c0c8d1804f02b20e42027c01500421c0c31f8717026a251c47691ed113d00860108043826a14ac0944021802a1abc14d839102b203e419f92bb25ae010c19d85c90a4a25bc038821b0809005636b800d0536121400a847920523a5c045863509d2015a00ac0610dae003414d8485070a005402785c90bd618d431c8633067e5044076847d004e00b40688021090500b60e7884c80430a6c10c80d1004200b2027c015001a1b5c0278081025a176a040c04f001a258436b8609089e24143fe80c702fd013e36b800d0536121400a858701c611f41c4838700ae4bb408493ec802b04d414d800d002a01840ec86ad02aa070ca088039009e161c06e808100ae108425640818536003400a81d900c21ab40e18155282200e4976804f0b0e056414b86350905013e6fd82192492460c086882080730a6c00682cf072a044a00ac45300720a6c00a80f50102013c167884d29460884772404f802a03d404081350536037c19f803920f203547df836704860a6c006804f11a60994154856881eb0a6c06f833f00721b5c2ab81330ad2071407a41338dae155c14d833f1f7e0ba4089c1b701eb05340d540818dae037c269829b067e3efc01c813504860d9c83c849501aa08bc10780811099005636b80df05360cfc01c844f0c7a1c7c2268073041e005419a81c50945037e006833104660d9c06f407180e20f941ee91b51f860b3a06fc239046e468c0a48029007200341989079026a0edc25640d182b20344131401581be0054068c21905a1010e14d80d10552246201cc29b001a00e40aa86b1047208dc19882330086019c03680f523460ae492e85f712de04140a4838a81eb00e4119800d06620d9a01cc04300ce01bc14d800d0dae3efc19f803901ea044c1b3828b0d6a0ba40a982eb09a62d7c7da4129909e251a089c29b00de019c07a82ad00720d9c7df40f585360cfc7df8d790252161a01cc29b008601b409a86d71ee2213404080f90c1a0b4409680d504ca00e425640d5884a12b2040cf711f7e09440d78f9f16be073a021c29b057204cc16a812d026e019c037828b0c6a18ec31f862d02260aac36b83210892113c8f8871f1f3e1b64040816d057a08cc19b8109032603d402183af01aa0db46de40f580860ebc07a87550f020d3215ec6d71f7e147c54542b981f2161a09ac29b026a0b4409d82d504320f82158c53309b50ab61458966826b04d41f1844f09b5083e109820f059d0aa610e87a0852f034498c428b8622) (ReplayFast.packedGroup 6 0x3067b683b501820094064ca2f14d219dc50640c180623db400287ff13ae279c0cd916881770d1c7b3872f117e194436f40a98c360622015c437033600aa02bc2a108c501067818cea806300144a34025800a00944a3402f800a475a015c4f91f06430a012c2ab000a066c0128065119e39340028f02804b066c18482ab000a3c0c00281e31c65008e0118a03004a00144a38a3d061213fc2ae4025804a2904357835b106e0a841a984a514e25044153814d02921b2413e891100563084a17802f009a0bd2017c661020e3ef2015c3f90e7a0ad2012c56106a6406c2a889c11476002451e80a913dd008e015800580460014958802500ae008c01785c324aa031a017c023000a30a402b8025204630140178eb50f6e00c418b82dd19ea024c0bd846f14c2255418b81b713ee0b741438cf10cf100be017844f008100be0178057800a008c555893c805f00bc020c025000a008c13e88330063031c002835d022100be0028023005e2aac868402f800a008c02b8eb5006200bc0128005180a008c61480bb12aa2c6c419839705ba010205dca61061200241cb80419dce3c94610925727f500c6011800500ae3ad401786ef004a29846028c29006220cc4aa83090ca63b9a018ca61062e1eec773402f804a008c6148005180a29840db87b717d62f6457b86730a5e20cc871804113ed00960188005004600bc295852702ce009486888f10b7900960118005005e009405d861b180a1edc368865f0dd61c2438685cd0c2e06ec0498eb502f615bc281811e817700140188c05004630a412b86ad12c6199439e84ab26aa16f2018c0050c363014011801721c609f40128eb50b3a15bc7a040118d5e1e72002c011004600142828f3e800b030400880050191004600880bb004630a4018835319fa3bd451e80eb160e2c444ea8ae9161503ae0048a410612125c51d40318022280c0088a3d0022008c61480bb001229040188ef5068603cc2f6810b0d322b6c0758123108a210c7b38f51091a110c0f8412382ea1afc5848571260903ae0088023185202ec520803115b612ec2218afc806329040048a3d006203aa088c02306a63dea085c44f002228ec21a80110176002452092c7147903ae12c8b0b0ada298203cc52d0a4e1c94489813900f1004600880231de2057442440118022042c05d80eb004630a411f852b022201b403384cf025e04ec0ea82b70a0e198c4529311040104460118f6d1d85042e0118ef102c22122075c0231852278c0118c2901760ed40888f81004630a44f040119f5a00440118c29076a032409f8a11072e008c4f3829d14d2487c3cf909512ba4b74629857114ca297c2f6860703ce4a5432086431b76085a064c0bb001100460118c29076a02ec36c80c917822c7c5f785f5284a0fd40088c1d0dda1a7425d88de8193008c61480bb01922bec7f085f5284a0fd44f18b030dda1a7425d8163093610741d08b2681930ed40118a23142217d4a1283f514d228cc376869d08ce04fc3bd8aba8183008c61440bd95b20e9c9fa81a68177008c88a409384fa1b2475a403984fa143a011c0010126008c01c83531419024e01186e706861c6401c8a610bfa02f4049931f13f203047ec88671ece23dc4494093817a1c6401c80931062008c37480ba817b00e401183431e4628f2049c7190072298401180930dce0d0c2fe80bd01924c7c4fc80eb0d421a8c52d82e3145d03ae7ec88671ece047447b89e28193100c45e88b90bfa142c2d880eb0f5220ac1ba83710c4a189c091820d07a24ae205ec7190072298401180930a7a1ba437383430192088c2cf80bd01d73d44a288fd922f227e40608505147902f650f85e3117a22e42fe87a910560dd41b886250c4e048c10680bd0b1e154c35087a31479032638c803914c2008c0498a1f0bc60d0c2fe928b0df64a1c1ba882b07d606543128627147a15c421a83ff0a522024874409381261c6401c8a6100461ba41a185fd147a03244fc931f0446154c2cf40c98072024c51e80eb0e322984064802306861b9c0608fd903fa21ac433886f0ae207cc3bb8f670e664a543c289ca81d7024c01186e90e3200e4418825d1479030635086a314b628bc6b380eb1ec902ee11185528127008c1a18f22804700e438c8a6126ba03242fe850b0176100ca65854d13c603cc33288b9117a002429780c1068a28348b78a3d20b61414234886b10de008c84a87ed0e6627e404986250c4e160c2c2949d06ee0acc0c9854681831c649ae80090a5e02ec01c854d0cca2984a6580f313c61b2c060810b141a024c8b789f9147a508435282872215042e2b38f23145e509451e40c1817600e438c8a612996278c9ae80c90bfa4e2c4fc80c103fa1894351882b145e3d44a12905b14790306530857103e64a5413e8e94817702ec38c803914c2287c3958f6d147902ee01c871914c201449ae80c1074a0ffc05d40c180721c64530805126ba1e942fe8009145e0e5c82c85070e563c2c4358a3d212a0ed411f904906c64d0c1b240bb8e5628f2049c8311ee2283201cc10b0e3206949ae86990f4a00240498a0b007227244ad88690176278432c93d50536170c2ee88db0ae220d40d581ae81771a6408587190f4a069404980391392256c43487d926ba0c248918571106a47c435c403994164d74004852f0d321b2c7b889f7060a)) (q (ReplayFast.packedGroup 6 0x11e01889f700e2011a04bc8670e5e025a038c01513fa00c44fb807113da3db44f7808f13ea1a8404b88551ea214144134097800a27ec0188ebf13ed01c600289fb006227dc0f0801513fa00c48a389f68063001400a89fd011a27c44fd8031012e01c42d4860113ea113c36d88551ea2023c7f589ec811f07fc7fe83bd01d101c6002801513fa01c44f686a3012e00c44fd832313de023c4f583f50b721b844f4408f80e227b400a808f13f9025e002868513f5023e00289fb0d46415c88c4071800a00544fe89fb1eda27bc4fc867b0d3201c44f590d910aa3d4428286f880e3001400a89fd13f21a644fd80310bde1b8408789e88063001400a89fd011a27c44fd844f006227b400189f913ea19ec80285e91d3627aa018c005002a27f44dc8605006227bc4fd886313f100c6002801513fa27ec7b689ed0d461b8412d89e8802b001400a89e913f60d1c04689f10f4a025c01889ef1c1203940ae842e8063001400a89e913f60d1c4fc888f11fd0056002808d13e21e944fd8031002a023c04b834b13a2037c0274015800a00c4304808d13e21e944fd808f2576025c1a589d1009e0a6c5738015033e06841e68457085a01c204bc08d13e21e94782408f811a27c43d2834f13a227e418b83808063023c04689f10f4a27dc04b922d0061023e04689f10f4a438c0474097800a04fc04689f104b627bc3d289fb13da13843fb885f008e09ac387408f811a27c43d285330061023604680511eda27bc00289fb09f2214c401850b11ba27e200dc00d00360edc254408d811e27bc0468a6e811f00144fe89fb09ee023c42a8853258a219c2d4905a811f3d44458408d800a02344fe84fb0d46220444289fb0d0a12e4314913b0a2a1bf40ef89f8811b00144fe80db13f501464f6808d00a227da046c08f13de02344fc408f93da13d404b808f13d5025e00289fb21ae27e2047c9ed13f200144fd84bd03de045c4e8806113d1023600289ed097a27ec04689eb03f64652046c00513da12f434e86d30a1627ec2a0844907ee025c27e864509a20ea42b88ead12560da4047405189fa005c25c8f36808f186c0188035800a02a2018c9f7007226e2017c005037900ae00284ff0a0e304a012c0050e420caa011c27d0e7100160028023006a00bc8488531011a2982002c02b004a011c30d8023006a00bc00286d100a217d40188a3d09f2066c9d483f11caa06ec0328eb11dc609bc468874080a300144a3802b004a00bc51e8023006a4244234861b00a100ae023802f000a27644ed8469015e00ac4ea40af808e00144ed802f13b2008c01a817927520fc408380ef100a250c4ef40478c36011ca6580c1000a251c2348051805600d40178280808f00d48488023806a008c0028a27008e28b40578a2e808f008c01a8713087a275c0128a2e806b008c0028035144e00bc51280eb145e009407989d6806b00144a3803501d601440e687f709ee001423487d11162137c43385bf1ece23dc08589e313aa17d4023410b800a532c1aa807b143d014601a80eb000a0144506802513a603ce1aa807a80a303ac01a84f706a611a43e880510d6a29c41508045039a1a3c3fb873109be0fa40838a1f01e647546fb844926aa0a3a083c00511b9014607580350fa2042c1a981070a9a199c028410b86a60014a65807b0fa2287a01ac0eb005e001451a8a3d0d3200d2083c9eb0b6e2752075c0eb0216279a075c02f1482001452684f908d2532c51190c32032200446e8a68808f19fc78184690d3213dc26380470faa10d4088804081931a6c46a40bd84fa04b2057c02f011a4a92028c789027e457a022c1810385008e0188045004613d424880050972134479b4023805e014401194cb13b2532c075402380a200bc01180af017a03060178a3d000a1c8c017808c817b00bc00287130ffe2c42057c051092200bc00280c9020e04742f6843d017a2c1c57980c109a202ba08ec491005e024c4198c2913c62c2c18b893f097a005c770410780a2041a011c2ab004503260178a4080a3014488a802f011a0094017811d162101460178a3c808b00c401780c9023e048c022805122262eba028c68f13c60144868846f0d4613ec37b80050e461a3426387d522064752028c49100a2100440940458246047c24880448247047c064868f0be200c435184fb005e009490a88690fa61f6432789d8823f0474064c0c9000a2422064c0310192278c25e86a3122d032601886a309f6124425c84670d1a032402885f5020e011c26384350faa3f2c088c38d2071041e15580eb805e008a064c2ab0d4613ec01791530045030601780051e06152a022c9e3068a159c51740359e06245a017c0c1076a3db401a83fb000a0cf47b5894709a20ffc2778713255600bc4eb895f13c213f47a3868911fa3ab2017c66b0cea00144a392ab09a2532c08e8355005e117482588ed113e0db4726402f86aa532c30a8005005e098c0ac83910b3608147a38215008900d601a802514c20324389833c819300947b683b5019100d6012800501d6041c01a9065128e0d7c7d6819b13f204fc0e8403587f63db407581070c3200d4085c02514d100d61448345021613fc194813f06f617d401a805082170d140028567144d03ce002827d106203ca083c0eb004a00144a3819b093e272a079c7231d6903ae1da80251419) (q (ReplayFast.packedGroup 6 0x16417d80ed22ee13e44a340ed8bd2290451e867b0d32239c2598b2905fe40cc51c40cb8f0605640234059928e016400c80a50686032c51e919510b61f64a6190430029032e27c917680b300a40528a15142e03b450f40298032040c0528029002e01842aa80fb0182073c0118093002a3ad434f83050a9213e487c404580860162014c94700321b5c08180a50356032c027855708ca1ad414d800d068600a451e804514d100a60d5801902060a6c00680a50dae0d0c065804f0d6a155c1988133038611d423b81b9029a00a40e4800904223cfc27c853b1475013e1a191cd01be013c72b80471e8a1b92081c0a50696278c0de89d901db13e453d40a5848a0062025cbf91d7d011e1b58e568033011c1a38a110032282c2f08685009628140528f6d14021a8c42b91c0814b0d1c00c8a0b0d0a011c50885fd0bc207ac0f1404b868e0064505804714223afc42a8f51055d00660238347142200645008f6d141a2a740f14019868e011c508898d1406012c50286a30d0a48e40068a0d003227fc11a8857071a098439f4019a232249442d80190011012e0238347142215fc9284047868e011c502819b009627fc0539119014a217c3b08a008097012c2f78347008e28140cd9239001a0d0c34280ed140243f48988a03100a200c1fa87d30fca1cbc7e5807d0db60e3400a846b238a4d3c2d3841a81db0d1c025816f014b0d1c0238a050336012c91c80a503c613e499f9250814b02c4247404b81da0d1c5054047811a03b41a38a0b0c12011c4ff804b038e48fc0524047868e03b450580a7008d03b61a3861b031628143d280ed13fe029c01c810c81db0d1c0c58a052472040c21a83430f4a099c5aa832f212219b4076418b8c361bdc1a38ebf10be1cc40cd9131140207048484103868e48e41a1818b0c2e064c502808d0f4a15cc1af8a0101ce00540818de883273afc42f8731068e066c80b913109f228047b681e2831717841a389bb234a20b439792c482cb05940b4890281c720e4071824c816702cc0c74047811a011c1b04185811a1e940d6416fa7521b4c05389ff089214ec12f90b881e312ec2ca846701e2122a087c61b021d0426227860b0636042449080aa82c3005c8e841319fde1cbc23f40fb818248a203ccb55002f1ab435781310f4a05841ae80170a56463429680538c9a020a00bc0170262113c09881a1002e05841ae87070f4a1aac356852700f20144875805280b3245413f83cc80a31e9422783d90a4d005e0b0835d002e4d2c35786ad246604c43d2805104b6037c18b8de900b23ba40c58d7280b303ec49f401784b6058435786ad24660d7409887a500a2064c00b816f0126140c7098059030a36142128526832727dc081816f9bd6140c0494161811a04c64a3813102c212e4028416180a213f479e87031e1d04c635684d0821f0304011410b869e013a028c05102161ab4513410b8f4a40bc33686970d5a1aac35787a501e627b451589bf017a0774227852d032a14d44eb834f01db0e440088526811b1e949d040518d5a03cc04686ad00a20ee435782010cbe03b485387ad0f561cbc36e89350bba28bc6dc89d681db0d2c4eb408d8d5e0232028c6af0d561ab44f68555069e05bc0cd850b00a2064c0b081a9060a077408593c3230e460c0e88e7680a315540288a1300c202f606080bc80a30d3c0288ffb1e0a218438187331dde408485384f901d901462aa834f02de066c2858051060a04c4087810b2786460c73c41318aaa26fa087c1dd1455042e0858e1a80a30144517410b8e06387a028c34301ce13f40cd80510206042c3818dea8217471c06f8dbc811f17bc0878e9a8007023c00140ff896e1b0a070c0c1212102e6006872f216224d47ae85d5278a285431d92908077003403a945f2789004600881a11f1900b643e8619040e0ff4377401182ca059c0ac92a90172148c704801701c200ec290841f0262247c26b935307ce00b43778a13204a144c00880fb8a063cfa016c00d25762b9c14d942d0b92153c01640b980764aa429185210262059c0ac84d726a60f9ca0d841f1e0a1bbc5098a2301f6042c2838f351a82384c6f58f431e5202e49d581a505ca03fc477874681f70d1c4c689ff1d2e2852070c16702b204c40f680fb01c2135c06d833f0b9e17643cc41eda552148c78241e7835e16320f2c2e30c55078e1a38a0283c3141c0bd41df837628020ecca05068e02a2002c0050b2d075600288e083a7001443241d1800a192a0e7c0050671073600288f8838b001446341c1800a2a7a0dfc005133106f600286948377001493641b7800a42fa0d7c005219506ae002871e8353001455241a7800a299a0d2c00517fd064e0028c2c831b00145e54189800a2e920c0c00515dd05e60028c4882eb001462f4163800a31b20b0c005184504ee0028a6a825f0014462412d800a2302092c0051899048e0028356823f0014587411d800a279208bc00517f504460028af8821700144a74107800a2882079c005146103ae0028a0e81d3001452e40e5800a298a06dc005121d03060028188815f492ca0d8902815300145254097800a28fa038c7a52121012e22c8609038e087c0e940478d5e4762018c7a522910056002808d13e227ec00a89fd006227dc023844713d601c47b6804b13dd01c604b801513fa00c44fb914713d9) (ReplayFast.packedGroup 6 0x66c28b82af156e13fc002837306ea131426086fd017e082432a82750efe1de4010857a80271a4c5224005833613fc28c400380320014005801314821a1400e88551ea23ffc7f58a39144a0b8c0018015089e380c51d401d80261a1400e8a0300323fec2228a15011e28ea00ec0050026290400586850a12005400e88551ea23ffc7f58a3905c6289200ec005002629043428509002a0b1444e88a1001600647fd8935049e1b7450a8a3b0b6217742d484590df628f475088430d322b6c0898fd713b20a54149886910ce00343f28f6710a204fc0a1801d03e2289413c8455176a2abc08a8a3907561d3a00ec39d001a00c401b85a7003a05c40b980f7013210a416b401d8342148c2028429003a024201bc39d0d3200dc0b38405039600ea01bc13d006e0b2c05c4037813205ac21482a505ad00c67828ebb08b206840cf8169255a115a009c00500161a9c0008685003229a48ef8f0510b621543ec83c514220d3c4f3808b0fae0c2400a859514660b8c52f88770d3629941c19122801700140058a4d0d4e28d2005c0050336006400588a1113a290427f804b2402145c8ef84c509821cc442a88610a323d443998ab706e60dd410491ca8017006427c813110ce066c8ef933f10aa40647ab85b520b629a2002c019002600140058031128e066c27c8145267e2832018c24b002a251c30d80130032066c27c804d02621ccc40190a7125e4c5428c8303060202fc27c8131100614641e7804d0eca1a148ef917710b610fc3e987cf11761cec010c11b007e0642005c00b002603ec00a8021148e066c27c933f14c1008600980190bc21c3c42e885b10aa21843f6879120321ccc01088a3114e00c40cc8197013e00dc4e185491fea469402a8370806f50642aa804f144d00c600c90df2022270c2aa89da8043178400c892f0bfe004c27c819b21fa29e409f80e102f6162c4eb400b8026006401085e10e1e101c4308a050e66066c87e90df140226ec9d4800b06be0052010c01914160514523400b802600642f0870f080e217442a885f10c228144468889103e40643988733033613e487e90a7125e008453c846909be4c5428c8a0106060c0430f862102820fa41f6875b275203bc01b800b1412076c2b14005800a00c2022cde91e7e061c708403180f21e940098019212200c4958818508d2031c1978f05008e05a443e8044800b02343d280130da618242998469204a4ac4227852d016a1a5c00b801506c206840cf804508ae0014004868317cd013e90889da809b1fe4430847e808f17a420380d8808b27fc50980f5143d00860ce843b0a31004e009801b9eda00840cd825b0032006c0238a008037006c7a3825b008a048c010850b00324aac2688efd09fa275c18e89be808b006c25884650042066c12d80191e8e011427e8a01112e226c4df868523be11b442d885510be218451687d31f0e1cc43998e9b145e4aac2448487235222fc28e837306ea284c06b838f0726050c14980bf061a0c2c7c840458042066c12d8019008a458c500404580421a149558cee8037096c0108019002a01340cd801b008a13f41d884e51c7e391472c8df90f2a048c381800d09e1006e23986ad003611cc8a880150042066c026825b0032048c71d8361009e029c4ff404f80320a3412989d51eca17a409f80d2809b3db40ca801504b6008400c8045008f13f48b140459402144451740218ff6251a009c021002603040234013947a011451a802111420064026800d096211940278a031e8e270402c84fd144a079451c91df0176004c34d885b108a00243e985eb0585016651e8f030cf633bc51a404f84960082026ca3d008a28d40cd801913b20c241b980190f561cbc91540479066024a022c02100531e949584021802a00844ec8a3d005228d43d28079005d00a617e80191869008600a80211406040451e402180320d3c7828a3d0f4a28d400c83050182429c03087ab0ee6285200cc019005201e4052804700320d0c014880d147a19ec02280c1004201348e680df002a29043f48a250a5212dc09a8601000628e2026c0a5008e20341a18019008a03040108a41147a19ec14d800d1ee2270413b886910ce1f4c3ec872f009a2b9c2ec8331144a44640788a15071a4712026c0a50032011c5208a3d06863dc44e0827710d21f6434c867b009e0134360404f814a00640238a41147a20341a18f71138209dc433872f008a030417d87832232057c6fb8a14809b02940238a3d0032290440683431ee227042b88149029a09dc433872f009a28e4923800905ae2072022c0a5008e28f400c8a410d3219ec406829b00520d0c02780430216032c0d08f71008a2704573827702b20344434858704f61f6417d88250c91013e0528019008e290451e867b068628ec0498f7119e60052023c01906961a9c02389e714d219ec027866b00f6016451981ff0d6a297c0a980cb14ca1f0c43b40cb8216025606f91cc80f71a9c02381be809f1a9c02381bf0d4e0d2c02389e7003214dc534867b053600341a18059146611840aa8a230ba623947b8804e80b31a9c0238a690cf600641a1805911ca3dc400a84bb01a9016604a90b71445011e0148079003100a61a1834b014a00a402c804713aa285450b8a1f00f6288a023c0590356006408180ed01962b9c0238ee7046646ec35440ed814a)))) (q (q (ReplayFast.packedGroup 6 0x3fbc0208fed071a02d44ff4051928e01440c681811e064c5418481ef100a06243ec81e501922822028c94709f201340cd835b05424ea400d805113c61a3423493150f7e2014401813f0fa63fbc1a0848703aa17242ec838d00d61052028c35b27520a8427c819b08d200f498a813f100a200c1a087d30fb23fbc2e480411fda0e3406881111eb6284a026c031006e4a92022c6af012e00e68128037835600d4018402980f200dc05187a5011a4524014836104aa014201bc0c1033e00dc3d280590a4d00de3d280a314ee4ebc02a4031810a00c42d1876680633eb48328031007205640a8814f047e057401b81b1036a013416a8064806f00e40188151029e014c01b8063017900de01c815b006205440a78053017e05740ac83ff006e02143698419008a036c1ff807f074a196a029c23f010a1b4c482804d008a024419e404d8bb213ac11d404587f6125201cc031128e00dc369884f08ba024402e817e80633db44a38037159a482c80780671e8e00a4178910708ba026466f8030806f0fec83384d080531abc04d401f88ba213c02e84230b920244011845d109e0b2405c4005809a04dc00f8005120a112c22383f3024e00dc18880291d6a00e40178359021e0734049947f0f5e032a01bc04d026e24141f98005062e011401b866d204a055a026c005085d007e02c8905000a020c02c807700e2007c482828b000a01341b19091102204a200fc31700b20014482805306b200ba002c03501160244038805900ee06ac369800505164d1c482805d0246036c1ea4005806a01640d587030da602440458317000a460c9da800d00b2017407e8183009a168493c801e809b0ccc0214005862e00d4002834f00850016109806d006a01640d587030da601c4048807b011601341b0805d000a031c1d1404d806a01640d580910da6013421185d080630ffc018404d806a022c02c81ab0e060c5c006809110221b4c48280fd0b4201344a340d382ea13e409240d180d640e2067c8d10029008e30d80228077186c94e40258c360092019c03b0065008630d80208027004c01940cda17600ca028c0510065013e02780328197186c0f340938c36024a021c0430065031e158803281130224019406180c200ca061ce9b006503060908032817f25a401940bd863600ca05dc231006502e631e8032816f1e6c01940b5a3aa00ca057c0b7006502b68578032814f3e0401940a59d7a00ca051c5330065027e6338032813740a401940998c7600ca04ac6370065024631a8032811f18c4019408b8c5a00ca042c609006502062f7803280ff17ac019407b8c7e00ca03bc453006501c6226803280d711240194059889e00ca02ac6490065013e0848fad010a319a01cc25b005d008e011805504f9008e02a803900f2008c019804f1386016475484371379016603c8023009e166c0cd8e248047015412080c100f200cc13e809303ce008c010867b0a9235ec42d885f0fb21cc4051909101790156060902e809f000c0d7404d830649e49554039818200e4019404b8032051201cc23d0071010633f8040808f01e40c2403f815e039a01bc15d01a1002627e80088067000c07240318c2a0202016d37f02e5007e9558946803b1a643518a2e8023149c8c485230022086409c831f058200740d083bb003e3c1420284cd0e36460c290802d0062056c69682ef008900c640383df0f961bbc018803306a2006408b4033878e081a016c2190342144c141401fa312004410c840507be04e40d0831f058200741dd91830a4614847a391490d5e259417c87090b8652348da801f013600c2008d1890a46148400884cd005a049c0d08405051608843248037011a00bc11482a10ce208cc019403780e200bc11483590067079c4728093153a008a016d1890a460c5c78a8071012a0d8a008c04700220b9c09c802d06b200cc48f831e806746240d08523075a00da016d18903420044173803f05da148c2908365005e4c441d6828b047e00cc016403fa312148ca6b8f47005e0eb40d08036802346242918521002203340fb821d05064fd446c4011a312023402385230a42004411083110c923ad401782a10ce208cc01f8f16802346240468047002204e418f820b0a461484025806b07ce05a401b9311252a08fc016c02d1e7d012e2029188808f04e448e403f83c2239201dd05d0c9100de145831104f60f8c1ef87cb100e00c2009c0cf002500c675a86ef0ce500860608eb4803b0864163401b83a2251a009c0cd018607e2004c01900fd00162ec8d00800700648ef80030036217c43087310e660014004850b033644c451981ab0336000c00d801904523c1409183730162054a004c0031eda0014001801b149a000c00d80051466119c00c80011e0a1a141fd8f6b04b608fc24084ef0cea19ac508812311ca05746ff852d0a560054225845108f607a414582f6800b21547a8868500061b547ff8feb000a004c7b68a2b07f618440108a2d003a113c6338077001226140568a13072e3c6a010c8551ea23fac0018f6d00321784757865707f6096c2778c111401007642a8f511fd6000c7ff800500263db45158611086a4d441fd801b0daa28b403b8009130a02b45098397093a06e412d823f09de3c241b1931124a6441a009c013144d0016430873310be1cc442a875f1ea2216c3e986850032) (ReplayFast.packedGroup 5 0x107c3778036801300242fe80230006009400a801f034e0c14017811d1d3e025c33f80ff005500be182942110d21f643c8836f0f261a047c280f303ae21dc2b88ec501d100ae00181a7006a00240128015284221b439886a5007224ea00fc003003d00960018023004a328c00f40258006008c004811d006a069c06583090d02183c14f857901d1008e00180230002009401d803c804b002437b82c9005e0aac01182d9016200ac0128041033602a2020c5fd0dfe21bc39988690fca0dd41b9827304e204bc09680a901e61a8c25c84671f16046428d83c3062a18843cb81b3061d009600485fd0dee0b240178023016200ac37f88690fb21f94012803d03b206ec3518f8b07523d2407482db034d008e004803d0bfa000c097812d012e1cac7918505028e11a482d91e70f12139c238886b10ce21b42d783ef0fda0a443b1865705260a54394874d0f9e008c139826f06da02840c740238092092422d8199016500260048005004600f600180ea8013001400482d9000600ee00a8101034d00e62fe8505162a16ec01bc003020d007e01a80ca803301947744017a69646cc043817c801f036c0b0800f01b6008c01491bb001e036c011802900ca06f40188019012e13e4113400f81b6005c9128317019e003c06e8170802f036c00f801700460214388401f81b60d6c067831706ba0cdc0a4814d004600a40de808524fa007c0bb937f082201a200fc0dd292e007c6a3402785b20022008c1b701a50016001813a800300147b5866b0cea19941ff8fad029e052c1fd906704b6000436a8035004e221c0ac815d1e0a036c1c8853f00b500167b5866b16aa19d433283fb20ce08fc12d80011f5a1b5401a836506c607a401382f71dda001400840278b9605b2000cf6d014e027c7d6800100ce441c11f8647012a023c0378027015e00c41df929523164b02000c0a71f5a027c0578059027e0fec12d823f20ce013c9a980bb0a524eb40ac819502ba0274000803703be196a01bc01d0a0e063c9e686fc801300243d2804710660052004c02100121abc01c800a801300840048037001500260048317019e3b9a004c9470042002401080191e0a01348488b5100960d3c5984021928e066c00a8045007a008c01a90911066134400d8e530076008413790db137500f69588947008a13e40cd8041028e014401e8345096900f601e89e280a3011402081470642251c27c86af009a066c30a86d3001a014400d93a906be3954707934b04da02442d04051896211940a384f921a64c52020c947008a13e402884b108ca01041ad93a900364c548d68802808311944a3818d1e064c5440288030fa6)) (q (ReplayFast.packedGroup 4 0x53340828014802f00249e1806b14ee01cc02f80f90f063c5400f807524fe16f2006cf6d000a251c00e801b122d001e00b8007006e003404b4017800e00dc0bc80050a0a005c8788866800f069c04b8007023a0024002869928ce21bc39988690fb20c241798f590ae212dc011802106ed008e0ca8dca804309a405b400d800a1a6412340078006025c0018005001a1414012829b069e005c4338fef23a6008409f8023238e486c01f80e3000e00b200bc0051016005a010d1d300ae04fc01040258012001423488b70a0a063434c9153006e029478980c31a4a080a00bc005208a1bf48f0921502c61a8c0e24007800e005a002c0070009004600380108047001c8e64021800e457a00fc00706c5003e0038364801706ac003c027001600240148021001600240188097004613e401580090052009400387b1001e0d3c03080371ec61fcc3f2801f00fa28ba007c023019e003c8534007804613e43fb87e71ec601f401b8007145d00ae011800b001200a401881d300760634012d043230224ea011c0090052251a00fc00d27521ab4004802929ae0d740218537053611dc0e184a101be05340bf845d273a02aa003d3a906ba535c0048029010a1b4c066808100d601840448007062e033c9ce80c48017002401480310015003e1a1800e802b) (q (ReplayFast.packedGroup 2 0x160058003000a251c007800d002200240028947023e05e426483090031003e27b8f3e8013002400284c9128d0026004800d000a003c00880ad006e004c07c813702721e0c800817909c60632009c00925ae00ca007c0171e2a004c095800e8027002400981a2801f03e409b8783003e003c14c816500ea) (ReplayFast.packedGroup 0 0xc0028001000d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32049 : (runProg 6 (evenMask 217) (s32049,get4 s32049 0) p32049).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z378 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z505 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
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
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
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
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3903 := (m.poolC true [21] [1, 2] 1 0 (by decide))
  have Z4121 := (m.poolC true [21, 22] [1] 0 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4123 := (m.poolC true [21, 22] [2] 0 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4131 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4133 := (m.poolC true [21, 28] [1] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4135 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4155 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4159 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4161 := (m.poolC true [21, 47] [1] 0 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4165 := (m.poolC true [21, 49] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4173 := (m.poolC true [21, 55] [1] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4176 := (m.poolC true [21, 55] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4179 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [2] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [2] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4393 := (m.poolC true [28, 47] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [2] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [21, 22, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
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
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6531 := (m.poolC false [27, 63] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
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
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h31 h32 h42 h46 h64 h78 h86 h96 h103 h106 h110 h111 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s32049 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3758,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u4 Z980 4),(R (R Z5106 u22 22) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1917 117),(R Z5706 u124 124),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2817 53),(R Z7342 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4129 u22 22) u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R Z1233 u96 96),Z5220,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u42 Z2140 42),Z6002,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R u57 Z2950 57),(R Z7632 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u15 Z505 15),Z4298,(R u15 Z505 15),(R u15 Z505 15)⟩,⟨(R u32 Z1399 32),(R Z5387 u124 124),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2413,(R (R (R Z6586 u31 31) u46 46) u110 110),Z2413,Z2413⟩,⟨(R Z3237 u31 31),(R (R (R Z7763 u46 46) u110 110) u111 111),(R Z3237 u31 31),(R Z3237 u31 31)⟩⟩,⟨⟨(R u15 Z712 15),Z4658,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u65 Z1689 65),Z5501,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2677,(R (R (R Z7031 u46 46) u110 110) u111 111),Z2677,Z2677⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3799,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1016 68),(R (R Z5136 u22 22) u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2004 103),(R Z5808 u124 124),(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨Z2878,Z7423,Z2878,Z2878⟩⟩,⟨⟨(R Z304 u39 39),(R (R Z4159 u22 22) u86 86),(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1274 121),Z5281,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2213,Z6210,Z2213,Z2213⟩,⟨(R u57 Z3010 57),(R Z7658 u31 31),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4358 u124 124),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1447,Z5408,Z1447,Z1447⟩,⟨Z2498,(R Z6686 u64 64),Z2498,Z2498⟩,⟨(R Z3314 u96 96),(R (R (R Z7812 u46 46) u110 110) u111 111),(R Z3314 u96 96),(R Z3314 u96 96)⟩⟩,⟨⟨(R u78 Z799 78),Z4705,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1761,Z5555,Z1761,Z1761⟩,⟨Z2715,Z7126,Z2715,Z2715⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3854,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1141,(R (R Z5171 u22 22) u86 86),Z1141,Z1141⟩,⟨(R Z2055 u39 39),Z5830,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2906,(R Z7452 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4181 u22 22) u86 86),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1325,(R Z5300 u124 124),Z1325,Z1325⟩,⟨(R u42 Z2253 42),Z6330,(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R Z3074 u64 64),Z7692,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u15 Z612 15),Z4418,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1499,Z5445,Z1499,Z1499⟩,⟨Z2581,(R (R Z6882 u64 64) u111 111),Z2581,Z2581⟩,⟨Z3359,(R (R (R Z7851 u46 46) u64 64) u110 110),Z3359,Z3359⟩⟩,⟨⟨(R Z887 u22 22),(R (R Z5065 u22 22) u86 86),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u4 Z1822 4),Z5576,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2736 53),(R (R Z7198 u46 46) u110 110),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3879,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1172,(R (R (R Z5187 u22 22) u86 86) u124 124),Z1172,Z1172⟩,⟨Z2076,Z5856,Z2076,Z2076⟩,⟨(R u121 Z2931 121),(R Z7503 u31 31),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4230,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1363 u31 31),Z5325,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2318 u46 46),Z6494,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R (R Z3182 u46 46) u64 64),(R Z7726 u64 64),(R (R Z3182 u46 46) u64 64),(R (R Z3182 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z684 78),Z4604,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5482,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2635,(R (R Z6942 u46 46) u110 110),Z2635,Z2635⟩,Z3462⟩,⟨⟨Z940,(R (R Z5084 u22 22) u86 86),Z940,Z940⟩,⟨(R u68 Z1860 68),Z5687,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2755 53),(R Z7282 u64 64),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3762,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z987 4),(R (R Z5110 u22 22) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1945 u46 46),Z5792,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2834 117),(R (R (R Z7366 u31 31) u46 46) u110 110),(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u65 Z214 65),(R (R Z4133 u22 22) u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u57 Z1242 57),(R Z5232 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R u42 Z2159 42) u46 46),Z6022,(R (R u42 Z2159 42) u46 46),(R (R u42 Z2159 42) u46 46)⟩,⟨(R u57 (R u42 Z2954 42) 57),(R (R Z7639 u46 46) u110 110),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨Z535,Z4310,Z535,Z535⟩,⟨(R u32 Z1407 32),Z5392,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R Z2422 u39 39),Z6602,(R Z2422 u39 39),(R Z2422 u39 39)⟩,⟨(R Z3258 u111 111),(R (R (R Z7772 u31 31) u46 46) u110 110),(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R u15 Z720 15),Z4666,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u65 Z1703 65),(R Z5506 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2681,(R Z7044 u31 31),Z2681,Z2681⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u53 Z1039 53),(R (R Z5159 u22 22) u86 86),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R (R u103 Z2024 103) u111 111),Z5812,(R (R u103 Z2024 103) u111 111),(R (R u103 Z2024 103) u111 111)⟩,⟨(R Z2885 u64 64),(R Z7433 u64 64),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4164 u22 22) u86 86),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u121 Z1280 121),Z5285,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2235,Z6226,Z2235,Z2235⟩,⟨(R u57 Z3015 57),(R (R Z7674 u46 46) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4363,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1470 u31 31),(R Z5415 u124 124),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R Z2502 u110 110) u111 111),(R (R (R Z6697 u46 46) u64 64) u110 110),(R (R Z2502 u110 110) u111 111),(R (R Z2502 u110 110) u111 111)⟩,⟨Z3321,(R (R Z7831 u64 64) u111 111),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z819 1),Z4714,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1765,Z5559,Z1765,Z1765⟩,⟨(R u53 Z2721 53),(R (R (R Z7167 u46 46) u110 110) u111 111),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3614⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3861,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z1154 u31 31),(R (R (R Z5175 u22 22) u86 86) u124 124),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R u103 Z2059 103),(R Z5835 u124 124),(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2910,(R (R Z7475 u46 46) u110 110),Z2910,Z2910⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4185 u22 22) u86 86),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1330,Z5306,Z1330,Z1330⟩,⟨(R u42 Z2258 42),Z6350,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7697 u31 31),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4497,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1507,Z5450,Z1507,Z1507⟩,⟨Z2600,Z6907,Z2600,Z2600⟩,Z3376⟩,⟨⟨Z899,(R (R Z5069 u22 22) u86 86),Z899,Z899⟩,⟨(R u4 Z1831 4),Z5583,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R (R Z7223 u46 46) u110 110),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3675⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3883,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1182,(R (R (R Z5191 u22 22) u86 86) u124 124),Z1182,Z1182⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5864,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u121 Z2936 121),(R Z7521 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4243 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1372,Z5333,Z1372,Z1372⟩,⟨Z2339,Z6515,Z2339,Z2339⟩,⟨Z3199,(R (R Z7731 u64 64) u111 111),Z3199,Z3199⟩⟩,⟨⟨(R u78 Z692 78),Z4624,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u32 Z1617 32),Z5486,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2660,(R Z6979 u111 111),Z2660,Z2660⟩,Z3489⟩,⟨⟨Z954,(R (R Z5088 u22 22) u86 86),Z954,Z954⟩,⟨Z1871,Z5693,Z1871,Z1871⟩,⟨(R u53 Z2761 53),(R (R (R Z7289 u46 46) u64 64) u110 110),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u68 Z1002 68),(R (R Z5114 u22 22) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1954,Z5798,Z1954,Z1954⟩,⟨(R u117 (R u103 Z2844 103) 117),(R (R (R Z7394 u46 46) u64 64) u110 110),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R (R Z249 u14 14) u22 22),(R (R Z4142 u22 22) u86 86),(R (R Z249 u14 14) u22 22),(R (R Z249 u14 14) u22 22)⟩,⟨(R u57 Z1251 57),Z5251,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2189,Z6102,Z2189,Z2189⟩,⟨(R u121 Z2979 121),(R Z7643 u31 31),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4334,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1422,Z5396,Z1422,Z1422⟩,⟨Z2463,Z6646,Z2463,Z2463⟩,⟨(R Z3263 u111 111),(R (R Z7790 u31 31) u64 64),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨(R (R u15 Z730 15) u31 31),Z4674,(R (R u15 Z730 15) u31 31),(R (R u15 Z730 15) u31 31)⟩,⟨(R u42 Z1720 42),Z5526,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2691,Z7083,Z2691,Z2691⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3829,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u117 Z1062 117),(R (R Z5163 u22 22) u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R u103 Z2028 103) u111 111),Z5817,(R (R u103 Z2028 103) u111 111),(R (R u103 Z2028 103) u111 111)⟩,⟨Z2896,Z7439,Z2896,Z2896⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4170 u22 22) u86 86),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1296,Z5290,Z1296,Z1296⟩,⟨Z2239,(R (R Z6278 u46 46) u110 110),Z2239,Z2239⟩,⟨(R u121 Z3039 121),(R (R (R Z7682 u46 46) u110 110) u111 111),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4386,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1475,Z5422,Z1475,Z1475⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6734,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3337,(R (R (R Z7837 u46 46) u110 110) u111 111),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z843 65),(R Z4722 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1789,Z5564,Z1789,Z1789⟩,⟨(R u53 Z2725 53),Z7177,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3618⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3866,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1160,(R (R Z5179 u22 22) u86 86),Z1160,Z1160⟩,⟨(R u103 Z2065 103),Z5839,(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨(R u57 Z2918 57),Z7481,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z379 68),Z4190,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1337,(R Z5310 u124 124),Z1337,Z1337⟩,⟨(R (R Z2289 u106 106) u124 124),Z6418,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7707,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u78 Z635 78),Z4506,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1533,Z5473,Z1533,Z1533⟩,⟨Z2608,(R Z6916 u64 64),Z2608,Z2608⟩,Z3413⟩,⟨⟨Z914,(R (R Z5073 u22 22) u86 86),Z914,Z914⟩,⟨(R u4 Z1837 4),Z5678,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2747 117),(R Z7237 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z3903 u22 22) u86 86),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1200 32),Z5200,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u57 Z2100 57),Z5871,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z2942 121),Z7567,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z440,Z4258,Z440,Z440⟩,⟨Z1384,Z5339,Z1384,Z1384⟩,⟨(R Z2346 u110 110),(R Z6529 u64 64),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3207 u110 110),(R (R Z7740 u31 31) u64 64),(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4636,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z5490,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,⟨Z2666,Z6990,Z2666,Z2666⟩,Z3500⟩,⟨⟨Z964,(R (R Z5095 u22 22) u86 86),Z964,Z964⟩,⟨(R u117 (R u103 Z1900 103) 117),Z5698,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2784 117),Z7296,(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3783,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1010 68),(R (R Z5132 u22 22) u86 86),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1973,Z5803,Z1973,Z1973⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7400,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u78 Z269 78),(R (R Z4154 u22 22) u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u121 Z1265 121),Z5257,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2202,(R (R Z6154 u46 46) u110 110),Z2202,Z2202⟩,⟨(R u57 Z3000 57),(R Z7651 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4346,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R (R Z1443 u96 96) u124 124),Z5402,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z6670 u64 64),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3304,(R Z7802 u64 64),Z3304,Z3304⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4690,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1735,Z5531,Z1735,Z1735⟩,⟨Z2704,Z7108,Z2704,Z2704⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3835,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1069 117),(R (R Z5167 u22 22) u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2046,Z5823,Z2046,Z2046⟩,⟨Z2901,(R Z7443 u64 64),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4177 u22 22) u86 86) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,Z5296,Z1305,Z1305⟩,⟨(R u42 Z2243 42),Z6306,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨Z3061,(R Z7687 u64 64),Z3061,Z3061⟩⟩,⟨⟨(R u68 Z590 68),(R Z4410 u124 124),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1495,Z5426,Z1495,Z1495⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6818,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3352,(R (R Z7844 u46 46) u110 110),Z3352,Z3352⟩⟩,⟨⟨Z864,(R (R Z5058 u22 22) u86 86),Z864,Z864⟩,⟨(R u103 Z1803 103),(R Z5569 u124 124),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u53 Z2731 53),Z7191,(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3633⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3875,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1165,(R (R Z5183 u22 22) u86 86),Z1165,Z1165⟩,⟨Z2070,(R Z5847 u124 124),Z2070,Z2070⟩,⟨(R u57 Z2927 57),(R (R Z7487 u64 64) u111 111),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u1 Z395 1),Z4206,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1341,Z5320,Z1341,Z1341⟩,⟨(R Z2293 u124 124),(R Z6457 u31 31),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨Z3158,Z7718,Z3158,Z3158⟩⟩,⟨⟨(R u78 Z679 78),Z4592,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1590,(R Z5478 u124 124),Z1590,Z1590⟩,⟨Z2613,Z6934,Z2613,Z2613⟩,Z3422⟩,⟨⟨Z928,(R (R Z5080 u22 22) u86 86),Z928,Z928⟩,⟨(R u68 Z1853 68),Z5683,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2751 117),(R Z7248 u31 31),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3710⟩⟩,⟨⟨⟨(R u1 Z181 1),(R (R Z4124 u22 22) u86 86),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1218,Z5215,Z1218,Z1218⟩,⟨(R u121 Z2126 121),Z5966,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2946,(R (R Z7584 u46 46) u110 110),Z2946,Z2946⟩⟩,⟨⟨(R u78 Z478 78),Z4286,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1393,Z5361,Z1393,Z1393⟩,⟨(R u15 Z2405 15),(R Z6566 u64 64),(R u15 Z2405 15),(R u15 Z2405 15)⟩,⟨(R Z3232 u64 64),(R (R Z7755 u46 46) u110 110),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u15 Z706 15),Z4643,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R u32 Z1632 32) u64 64),Z5494,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,⟨Z2671,(R Z6998 u111 111),Z2671,Z2671⟩,Z3547⟩,⟨⟨Z969,(R (R (R Z5099 u22 22) u86 86) u124 124),Z969,Z969⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5702 u124 124),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨Z2806,Z7332,Z2806,Z2806⟩,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3759,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u4 Z982 4),(R (R Z5107 u22 22) u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1924,Z5707,Z1924,Z1924⟩,⟨(R u53 Z2819 53),(R Z7344 u31 31),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4130 u22 22) u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R (R Z1234 u86 86) u96 96),Z5227,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨(R u42 Z2145 42),Z6006,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2951 57),Z7633,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4302 u124 124),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R u32 Z1400 32),Z5389,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u15 Z2414 15),(R (R Z6590 u31 31) u111 111),(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3244,(R (R Z7764 u46 46) u110 110),Z3244,Z3244⟩⟩,⟨⟨(R u15 Z714 15),Z4660,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R u65 Z1692 65),Z5502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2678,(R (R (R Z7033 u46 46) u64 64) u110 110),Z2678,Z2678⟩,Z3563⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3801,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R (R Z5137 u22 22) u86 86),Z1023,Z1023⟩,⟨(R u103 Z2007 103),Z5809,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R Z2880 u64 64),(R Z7425 u31 31),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z310,(R (R Z4161 u22 22) u86 86),Z310,Z310⟩,⟨(R u121 Z1276 121),(R Z5282 u124 124),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2219,Z6213,Z2219,Z2219⟩,⟨(R u57 Z3011 57),(R (R Z7659 u31 31) u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4359 u124 124),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1453,(R Z5409 u124 124),Z1453,Z1453⟩,⟨Z2499,(R (R (R Z6690 u46 46) u110 110) u111 111),Z2499,Z2499⟩,⟨(R (R Z3315 u96 96) u124 124),(R (R Z7813 u46 46) u110 110),(R (R Z3315 u96 96) u124 124),(R (R Z3315 u96 96) u124 124)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z4706,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R Z1762 u106 106),(R Z5556 u124 124),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2716 u124 124),(R Z7127 u64 64),(R Z2716 u124 124),(R Z2716 u124 124)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3858,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1151 u31 31),(R (R Z5172 u22 22) u86 86),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2056,Z5831,Z2056,Z2056⟩,⟨Z2907,(R (R (R Z7457 u31 31) u46 46) u110 110),Z2907,Z2907⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4182 u22 22) u86 86),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1326,Z5302,Z1326,Z1326⟩,⟨(R u42 Z2254 42),(R (R Z6334 u46 46) u110 110),(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R Z3075 u64 64),(R (R Z7693 u46 46) u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u15 Z613 15),Z4420,(R u15 Z613 15),(R u15 Z613 15)⟩,⟨Z1500,Z5446,Z1500,Z1500⟩,⟨Z2582,(R Z6892 u31 31),Z2582,Z2582⟩,⟨Z3372,(R (R Z7852 u64 64) u111 111),Z3372,Z3372⟩⟩,⟨⟨(R Z890 u22 22),(R (R Z5066 u22 22) u86 86),(R Z890 u22 22),(R Z890 u22 22)⟩,⟨(R u4 Z1825 4),Z5579,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u117 Z2737 117),(R Z7199 u111 111),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3880,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1177,(R (R Z5188 u22 22) u86 86),Z1177,Z1177⟩,⟨Z2082,Z5859,Z2082,Z2082⟩,⟨(R u121 Z2932 121),(R (R Z7508 u46 46) u110 110),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z422 65),Z4234,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1364 u31 31),Z5326,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R Z2319 u46 46),(R Z6497 u31 31),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R Z3183 u46 46),(R (R (R Z7727 u46 46) u110 110) u111 111),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4610 u124 124),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5483,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2636,(R Z6945 u64 64),Z2636,Z2636⟩,Z3465⟩,⟨⟨Z941,(R (R (R Z5085 u22 22) u86 86) u124 124),Z941,Z941⟩,⟨(R u68 Z1862 68),Z5689,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u53 Z2756 53),(R Z7284 u111 111),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3763,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z989 4),(R (R Z5111 u22 22) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1949 u46 46),(R Z5793 u124 124),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7387 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u65 Z218 65),(R (R Z4134 u22 22) u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u57 Z1245 57),Z5233,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u42 Z2160 42),Z6042,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u57 Z2955 57),(R Z7640 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R Z540 u79 79),Z4311,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u32 Z1412 32),Z5393,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2454,(R (R Z6614 u46 46) u110 110),Z2454,Z2454⟩,⟨Z3259,(R (R Z7773 u31 31) u111 111),Z3259,Z3259⟩⟩,⟨⟨(R u15 Z723 15),Z4668,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1706,(R Z5507 u124 124),Z1706,Z1706⟩,⟨Z2683,Z7070,Z2683,Z2683⟩,Z3570⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨(R u53 Z1041 53),(R (R Z5160 u22 22) u86 86),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R (R u103 Z2025 103) u111 111),Z5813,(R (R u103 Z2025 103) u111 111),(R (R u103 Z2025 103) u111 111)⟩,⟨Z2891,(R Z7435 u31 31),Z2891,Z2891⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4165 u22 22) u86 86),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1288,Z5286,Z1288,Z1288⟩,⟨(R Z2236 u111 111),Z6246,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3036 121),(R (R Z7678 u46 46) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4366,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1471 u31 31),(R Z5416 u124 124),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2503 u110 110) u111 111),(R (R (R Z6698 u46 46) u64 64) u110 110),(R (R Z2503 u110 110) u111 111),(R (R Z2503 u110 110) u111 111)⟩,⟨Z3323,(R (R Z7833 u46 46) u110 110),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z823 1),Z4716,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1779,Z5560,Z1779,Z1779⟩,⟨(R u53 Z2722 53),(R (R (R Z7169 u46 46) u64 64) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3862,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1156,(R (R Z5176 u22 22) u86 86),Z1156,Z1156⟩,⟨(R u103 Z2061 103),(R Z5836 u124 124),(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2911,(R Z7478 u64 64),Z2911,Z2911⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4186 u22 22) u86 86),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1331,(R Z5307 u124 124),Z1331,Z1331⟩,⟨Z2267,Z6374,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R (R Z7701 u31 31) u46 46) u110 110),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4500,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1513 32),(R Z5451 u124 124),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2601,Z6912,Z2601,Z2601⟩,Z3380⟩,⟨⟨Z905,(R (R (R Z5070 u22 22) u86 86) u124 124),Z905,Z905⟩,⟨(R u4 Z1833 4),(R Z5584 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),(R Z7229 u31 31),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3884,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u32 Z1187 32),(R (R Z5192 u22 22) u86 86),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5865,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u121 Z2937 121),(R (R Z7527 u46 46) u110 110),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z430 65),Z4246,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1373,Z5335,Z1373,Z1373⟩,⟨(R (R Z2342 u110 110) u111 111),(R (R Z6517 u46 46) u110 110),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3202,(R Z7732 u64 64),Z3202,Z3202⟩⟩,⟨⟨(R u78 Z695 78),Z4626,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u32 Z1618 32),Z5487,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2661,(R Z6981 u64 64),Z2661,Z2661⟩,Z3491⟩,⟨⟨Z956,(R (R Z5090 u22 22) u86 86),Z956,Z956⟩,⟨(R u53 Z1879 53),Z5694,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2780 117),(R (R Z7291 u64 64) u111 111),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3726⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R (R Z5129 u22 22) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1966,Z5800,Z1966,Z1966⟩,⟨(R u117 Z2845 117),(R (R Z7396 u64 64) u111 111),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z250 u14 14),(R (R Z4143 u22 22) u86 86),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u57 Z1253 57),Z5252,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2193,Z6114,Z2193,Z2193⟩,⟨(R u121 Z2981 121),Z7647,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z546,Z4335,Z546,Z546⟩,⟨Z1423,Z5397,Z1423,Z1423⟩,⟨Z2472,Z6654,Z2472,Z2472⟩,⟨Z3292,(R (R (R (R Z7791 u31 31) u46 46) u110 110) u111 111),Z3292,Z3292⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z4676,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u42 Z1723 42),Z5528,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2693,(R Z7092 u111 111),Z2693,Z2693⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3830,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u117 Z1064 117),(R (R Z5164 u22 22) u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R u103 Z2029 103) u111 111),Z5819,(R (R u103 Z2029 103) u111 111),(R (R u103 Z2029 103) u111 111)⟩,⟨Z2897,(R (R Z7440 u46 46) u110 110),Z2897,Z2897⟩⟩,⟨⟨(R u4 Z341 4),(R (R Z4173 u22 22) u86 86),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,Z5292,Z1299,Z1299⟩,⟨(R Z2240 u111 111),Z6294,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 Z3040 121),(R (R Z7683 u46 46) u110 110),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u68 Z586 68),Z4393,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1476,Z5423,Z1476,Z1476⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6740,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3339,(R (R (R Z7839 u46 46) u64 64) u110 110),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z849 65),(R Z4726 u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1790 u39 39),Z5566,(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u53 Z2726 53),(R (R Z7184 u46 46) u110 110),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3619⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3868,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1161,(R (R (R Z5180 u22 22) u86 86) u124 124),Z1161,Z1161⟩,⟨(R u103 Z2066 103),Z5843,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨(R u57 Z2920 57),(R Z7482 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨Z387,Z4194,Z387,Z387⟩,⟨Z1338,Z5313,Z1338,Z1338⟩,⟨(R Z2290 u106 106),Z6430,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u121 (R u117 Z3142 117) 121),(R (R Z7708 u46 46) u110 110),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z644,Z4510,Z644,Z644⟩,⟨(R u78 Z1536 78),Z5474,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2609,Z6920,Z2609,Z2609⟩,Z3417⟩,⟨⟨(R Z915 u86 86),(R (R Z5074 u22 22) u86 86),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1838 4),Z5679,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2748 117),Z7243,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4121 u22 22) u86 86),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u32 Z1202 32),Z5201,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2121 121),(R Z5872 u124 124),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2943 121),(R Z7569 u31 31),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u42 Z456 42),Z4266,(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1389,Z5355,Z1389,Z1389⟩,⟨(R Z2347 u111 111),(R Z6530 u64 64),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨(R Z3208 u110 110),(R (R Z7744 u46 46) u110 110),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z4638 u124 124),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),(R Z5491 u124 124),(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,⟨Z2667,(R Z6991 u64 64),Z2667,Z2667⟩,Z3505⟩,⟨⟨Z966,(R (R Z5096 u22 22) u86 86),Z966,Z966⟩,⟨(R u117 Z1903 117),(R Z5699 u124 124),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2785 117),(R (R Z7303 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3784,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1012 68),(R (R Z5133 u22 22) u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1974 u110 110),(R Z5804 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z2859,(R Z7414 u31 31),Z2859,Z2859⟩⟩,⟨⟨(R Z277 u86 86),(R (R Z4155 u22 22) u86 86),(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u121 Z1268 121),Z5277,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2207,Z6162,Z2207,Z2207⟩,⟨(R u57 Z3001 57),(R Z7655 u31 31),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4347,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1444 u124 124),Z5404,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨(R Z2479 u64 64),(R (R Z6674 u46 46) u110 110),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨(R Z3311 u124 124),(R (R Z7804 u46 46) u110 110),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4692,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1744,Z5551,Z1744,Z1744⟩,⟨Z2705,Z7120,Z2705,Z2705⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3837,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1070 u86 86),(R (R Z5168 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2050,Z5824,Z2050,Z2050⟩,⟨Z2902,(R Z7444 u31 31),Z2902,Z2902⟩⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4178 u22 22) u86 86) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1310,Z5297,Z1310,Z1310⟩,⟨(R u42 Z2245 42),Z6318,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨Z3062,(R Z7688 u31 31),Z3062,Z3062⟩⟩,⟨⟨(R u68 Z592 68),Z4413,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1496,Z5427,Z1496,Z1496⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6831,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3353,(R (R (R Z7845 u46 46) u64 64) u110 110),Z3353,Z3353⟩⟩,⟨⟨Z873,(R (R Z5059 u22 22) u86 86),Z873,Z873⟩,⟨Z1805,Z5570,Z1805,Z1805⟩,⟨(R u53 Z2732 53),Z7192,(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3876,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1166,(R (R (R Z5184 u22 22) u86 86) u124 124),Z1166,Z1166⟩,⟨Z2071,Z5848,Z2071,Z2071⟩,⟨(R u57 Z2928 57),(R Z7488 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4218,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1343,Z5321,Z1343,Z1343⟩,⟨(R (R Z2294 u106 106) u124 124),(R (R Z6478 u46 46) u110 110),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R (R Z3179 u46 46) u64 64),(R Z7720 u111 111),(R (R Z3179 u46 46) u64 64),(R (R Z3179 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z680 78),Z4594,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1592,Z5479,Z1592,Z1592⟩,⟨Z2619,Z6935,Z2619,Z2619⟩,Z3427⟩,⟨⟨Z932,(R (R Z5081 u22 22) u86 86),Z932,Z932⟩,⟨(R u68 Z1854 68),(R Z5684 u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2752 117),(R Z7254 u111 111),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3712⟩⟩,⟨⟨⟨(R u1 Z193 1),(R (R Z4125 u22 22) u86 86),(R u1 Z193 1),(R u1 Z193 1)⟩,⟨(R (R Z1229 u86 86) u96 96),Z5216,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 Z2128 121),Z5974,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),Z7586,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z490 u106 106),Z4288,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1394,Z5362,Z1394,Z1394⟩,⟨Z2407,(R Z6568 u64 64),Z2407,Z2407⟩,⟨(R (R Z3233 u31 31) u64 64),(R (R Z7759 u46 46) u110 110),(R (R Z3233 u31 31) u64 64),(R (R Z3233 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z707 15),Z4644,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u1 Z1663 1),(R Z5496 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2672,(R (R (R Z7005 u31 31) u46 46) u110 110),Z2672,Z2672⟩,Z3550⟩,⟨⟨(R u4 Z973 4),(R (R Z5100 u22 22) u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z5703,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2807 53),Z7333,(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3760,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u4 Z984 4),(R (R Z5108 u22 22) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1925,Z5789,Z1925,Z1925⟩,⟨(R u53 Z2821 53),(R (R Z7349 u46 46) u110 110),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4131 u22 22) u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1235,Z5228,Z1235,Z1235⟩,⟨(R u42 Z2151 42),(R (R Z6014 u46 46) u110 110),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u57 (R u42 Z2952 42) 57),(R Z7634 u31 31),(R u57 (R u42 Z2952 42) 57),(R u57 (R u42 Z2952 42) 57)⟩⟩,⟨⟨Z517,Z4306,Z517,Z517⟩,⟨(R u32 Z1401 32),Z5390,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u15 Z2417 15),(R (R Z6598 u31 31) u64 64),(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3246,(R (R (R Z7765 u46 46) u64 64) u110 110),Z3246,Z3246⟩⟩,⟨⟨(R u15 Z716 15),(R Z4661 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R u65 Z1694 65),(R Z5503 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2679,(R (R Z7035 u64 64) u111 111),Z2679,Z2679⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u53 Z1036 53),(R (R Z5157 u22 22) u86 86),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u103 Z2010 103),Z5810,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R Z2881 u64 64),(R (R Z7430 u46 46) u110 110),(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u103 Z311 103),(R (R Z4162 u22 22) u86 86),(R u103 Z311 103),(R u103 Z311 103)⟩,⟨(R u121 Z1277 121),Z5283,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2224,Z6214,Z2224,Z2224⟩,⟨(R u57 Z3012 57),(R (R Z7663 u46 46) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4361,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1464,Z5411,Z1464,Z1464⟩,⟨Z2500,(R (R (R Z6692 u46 46) u110 110) u111 111),Z2500,Z2500⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R (R Z7814 u46 46) u64 64) u110 110),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩,⟨⟨(R u1 Z814 1),Z4707,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u106 106),Z5557,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2717 u124 124),(R (R Z7133 u46 46) u110 110),(R Z2717 u124 124),(R Z2717 u124 124)⟩,Z3603⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3859,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1152,(R (R Z5173 u22 22) u86 86),Z1152,Z1152⟩,⟨(R u103 Z2057 103),Z5833,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2908,(R (R Z7458 u31 31) u111 111),Z2908,Z2908⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4183 u22 22) u86 86),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1327,Z5303,Z1327,Z1327⟩,⟨(R u42 Z2255 42),(R Z6338 u111 111),(R u42 Z2255 42),(R u42 Z2255 42)⟩,⟨Z3076,(R Z7694 u111 111),Z3076,Z3076⟩⟩,⟨⟨(R u15 Z614 15),Z4478,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R u32 Z1501 32),Z5448,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2584,Z6905,Z2584,Z2584⟩,Z3373⟩,⟨⟨Z892,(R (R Z5067 u22 22) u86 86),Z892,Z892⟩,⟨(R u4 Z1827 4),Z5580,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2738 117),(R Z7201 u64 64),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3881,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1178,(R (R Z5189 u22 22) u86 86),Z1178,Z1178⟩,⟨Z2083,(R Z5861 u124 124),Z2083,Z2083⟩,⟨(R u121 Z2933 121),(R Z7511 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4241 u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1366 u31 31),Z5328,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R Z2320 u46 46),Z6513,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R (R Z3184 u46 46) u64 64),(R (R Z7728 u46 46) u110 110),(R (R Z3184 u46 46) u64 64),(R (R Z3184 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z689 78),Z4619,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5484,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2637,Z6971,Z2637,Z2637⟩,Z3467⟩,⟨⟨Z942,(R (R Z5086 u22 22) u86 86),Z942,Z942⟩,⟨(R u68 Z1863 68),(R Z5690 u124 124),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2758 53),(R Z7286 u64 64),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3764,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u4 Z990 4),(R (R (R Z5112 u22 22) u86 86) u124 124),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1950 u46 46),Z5794,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u117 Z2836 117),(R Z7391 u64 64),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u65 Z219 65),(R (R Z4135 u22 22) u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u57 Z1248 57),Z5249,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u42 Z2161 42) u46 46),Z6078,(R (R u42 Z2161 42) u46 46),(R (R u42 Z2161 42) u46 46)⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7641,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4312,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u32 Z1413 32),(R Z5394 u124 124),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2459,Z6634,Z2459,Z2459⟩,⟨(R Z3260 u111 111),(R (R (R Z7787 u31 31) u46 46) u110 110),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨(R (R u15 Z728 15) u31 31),Z4670,(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨Z1712,Z5523,Z1712,Z1712⟩,⟨Z2684,(R Z7073 u31 31),Z2684,Z2684⟩,Z3572⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3827,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u53 Z1043 53),(R (R Z5161 u22 22) u86 86),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u103 Z2026 103),(R Z5814 u124 124),(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨Z2893,Z7436,Z2893,Z2893⟩⟩,⟨⟨Z334,(R (R Z4166 u22 22) u86 86),Z334,Z334⟩,⟨Z1291,Z5287,Z1291,Z1291⟩,⟨(R Z2237 u111 111),(R Z6258 u31 31),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 Z3037 121),(R Z7679 u111 111),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z580 68),Z4367,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1472,Z5417,Z1472,Z1472⟩,⟨(R (R Z2504 u110 110) u111 111),(R (R (R Z6700 u46 46) u64 64) u110 110),(R (R Z2504 u110 110) u111 111),(R (R Z2504 u110 110) u111 111)⟩,⟨Z3325,(R Z7834 u111 111),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z825 1),Z4719,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1787 u39 39),Z5562,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R u53 Z2723 53),(R (R Z7171 u64 64) u111 111),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3616⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3863,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1157,(R (R Z5177 u22 22) u86 86),Z1157,Z1157⟩,⟨(R u103 Z2062 103),Z5837,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R u57 Z2914 57),(R (R Z7479 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4187 u22 22) u86 86),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1335,Z5308,Z1335,Z1335⟩,⟨Z2273,Z6382,Z2273,Z2273⟩,⟨(R u57 (R u53 Z3122 53) 57),(R (R Z7702 u31 31) u111 111),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u78 Z633 78),(R Z4502 u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1525 u14 14) u22 22),Z5452,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2602,(R (R Z6913 u46 46) u110 110),Z2602,Z2602⟩,Z3385⟩,⟨⟨(R Z911 u86 86),(R (R Z5071 u22 22) u86 86),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1834 4),Z5672,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2744 117),(R (R Z7234 u46 46) u110 110),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3885,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 Z1190 32),Z5193,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨(R u57 (R u42 Z2093 42) 57),(R Z5866 u124 124),(R u57 (R u42 Z2093 42) 57),(R u57 (R u42 Z2093 42) 57)⟩,⟨(R u121 Z2938 121),(R (R (R Z7561 u46 46) u110 110) u111 111),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4250,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1374,Z5336,Z1374,Z1374⟩,⟨(R (R Z2344 u110 110) u111 111),(R (R Z6518 u46 46) u110 110),(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨(R Z3205 u110 110),(R (R (R Z7737 u31 31) u46 46) u110 110),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨(R u78 Z699 78),Z4628,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u32 Z1620 32),Z5488,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2663,Z6984,Z2663,Z2663⟩,Z3495⟩,⟨⟨Z958,(R (R Z5093 u22 22) u86 86),Z958,Z958⟩,⟨(R u53 Z1888 53),(R Z5695 u124 124),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2781 117),(R Z7292 u64 64),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3732⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u68 Z1006 68),(R (R Z5130 u22 22) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R Z1971 u110 110),Z5801,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R Z7397 u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R (R Z254 u14 14) u22 22),(R (R Z4144 u22 22) u86 86),(R (R Z254 u14 14) u22 22),(R (R Z254 u14 14) u22 22)⟩,⟨(R u57 Z1254 57),(R Z5255 u124 124),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2194,Z6142,Z2194,Z2194⟩,⟨(R (R Z2998 u106 106) u124 124),(R (R Z7648 u46 46) u110 110),(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨(R u4 Z548 4),Z4339,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R Z1441 u96 96),Z5399,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z6658 u46 46) u110 110),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3293,(R (R (R (R Z7793 u31 31) u46 46) u64 64) u110 110),Z3293,Z3293⟩⟩,⟨⟨Z758,Z4678,Z758,Z758⟩,⟨(R u42 Z1726 42),(R Z5529 u124 124),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2696,(R Z7106 u64 64),Z2696,Z2696⟩,Z3579⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3831,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5165 u22 22) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2030,Z5821,Z2030,Z2030⟩,⟨Z2899,(R Z7441 u111 111),Z2899,Z2899⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4174 u22 22) u86 86),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,Z5294,Z1300,Z1300⟩,⟨(R Z2241 u111 111),Z6298,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3041 121),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4398,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1485,Z5424,Z1485,Z1485⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6782,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3341,(R (R Z7841 u64 64) u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z854 65),(R Z4728 u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u103 Z1796 103),Z5567,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u53 Z2728 53),(R Z7187 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3873,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1163,(R (R Z5181 u22 22) u86 86),Z1163,Z1163⟩,⟨Z2067,(R Z5844 u124 124),Z2067,Z2067⟩,⟨(R u57 Z2921 57),(R (R (R Z7483 u46 46) u110 110) u111 111),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u1 Z389 1),Z4196,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1339,Z5318,Z1339,Z1339⟩,⟨(R (R Z2291 u106 106) u124 124),(R (R Z6434 u46 46) u110 110),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7710,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z645,Z4512,Z645,Z645⟩,⟨(R u78 Z1545 78),Z5475,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2610,(R (R Z6928 u46 46) u110 110),Z2610,Z2610⟩,Z3418⟩,⟨⟨(R Z916 u86 86),(R (R Z5076 u22 22) u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u68 Z1848 68),Z5680,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2749 117),(R Z7245 u111 111),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3707⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4122 u22 22) u86 86),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1205 u22 22),Z5213,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 Z2123 121),Z5954,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),Z7576,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z461 u14 14),Z4278,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1390,Z5356,Z1390,Z1390⟩,⟨Z2402,(R Z6531 u64 64),Z2402,Z2402⟩,⟨(R Z3209 u110 110),(R Z7747 u64 64),(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4640 u124 124),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),Z5492,(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,⟨Z2668,(R Z6992 u31 31),Z2668,Z2668⟩,Z3517⟩,⟨⟨Z967,(R (R Z5097 u22 22) u86 86),Z967,Z967⟩,⟨(R u117 Z1905 117),Z5700,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2787 117),(R Z7306 u64 64),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3787,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1013 68),(R (R Z5134 u22 22) u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1975 u110 110),Z5806,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2865,(R (R Z7419 u46 46) u110 110),Z2865,Z2865⟩⟩,⟨⟨Z281,(R (R Z4157 u22 22) u86 86),Z281,Z281⟩,⟨(R u121 Z1270 121),Z5278,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2210,Z6174,Z2210,Z2210⟩,⟨(R u57 Z3002 57),(R (R (R Z7656 u31 31) u46 46) u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4354,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z5405 u124 124),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6682,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨(R (R Z3312 u96 96) u124 124),(R (R Z7808 u46 46) u110 110),(R (R Z3312 u96 96) u124 124),(R (R Z3312 u96 96) u124 124)⟩⟩,⟨⟨(R u32 Z778 32),Z4694,(R u32 Z778 32),(R u32 Z778 32)⟩,⟨Z1750,Z5552,Z1750,Z1750⟩,⟨(R Z2713 u124 124),Z7123,(R Z2713 u124 124),(R Z2713 u124 124)⟩,Z3593⟩⟩,⟨⟨⟨Z88,Z3840,Z88,Z88⟩,⟨Z1129,(R (R (R Z5169 u22 22) u86 86) u124 124),Z1129,Z1129⟩,⟨(R Z2052 u39 39),Z5827,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨Z2904,(R (R Z7449 u46 46) u110 110),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4179 u22 22) u86 86) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1311,Z5298,Z1311,Z1311⟩,⟨Z2248,Z6322,Z2248,Z2248⟩,⟨Z3072,Z7689,Z3072,Z3072⟩⟩,⟨⟨Z595,Z4414,Z595,Z595⟩,⟨Z1497,(R Z5428 u124 124),Z1497,Z1497⟩,⟨Z2560,Z6837,Z2560,Z2560⟩,⟨Z3355,(R (R Z7847 u64 64) u111 111),Z3355,Z3355⟩⟩,⟨⟨Z879,(R (R Z5061 u22 22) u86 86),Z879,Z879⟩,⟨(R u103 Z1808 103),Z5571,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u53 Z2734 53),(R Z7193 u31 31),(R u53 Z2734 53),(R u53 Z2734 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3877,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1167,(R (R Z5185 u22 22) u86 86),Z1167,Z1167⟩,⟨Z2072,Z5849,Z2072,Z2072⟩,⟨(R u57 Z2929 57),Z7501,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z415 65),Z4222,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1349,Z5322,Z1349,Z1349⟩,⟨Z2295,(R Z6482 u111 111),Z2295,Z2295⟩,⟨(R Z3180 u64 64),(R (R Z7723 u46 46) u110 110),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u78 Z681 78),Z4596,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z1594,Z5480,Z1594,Z1594⟩,⟨Z2623,Z6936,Z2623,Z2623⟩,Z3430⟩,⟨⟨Z935,(R (R Z5082 u22 22) u86 86),Z935,Z935⟩,⟨(R u68 Z1857 68),Z5685,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2753,(R (R Z7262 u31 31) u111 111),Z2753,Z2753⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4126 u22 22) u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R (R Z1230 u86 86) u96 96),Z5217,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨(R Z2131 u106 106),Z5978,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2948 57),(R Z7609 u111 111),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z493,Z4290,Z493,Z493⟩,⟨(R u32 Z1395 32),Z5382,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u15 Z2408 15),(R Z6581 u31 31),(R u15 Z2408 15),(R u15 Z2408 15)⟩,⟨(R (R Z3234 u31 31) u64 64),(R Z7760 u111 111),(R (R Z3234 u31 31) u64 64),(R (R Z3234 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z709 15),Z4648,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨(R u1 Z1666 1),Z5498,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2674,(R Z7026 u64 64),Z2674,Z2674⟩,Z3555⟩,⟨⟨(R u4 Z976 4),(R (R Z5101 u22 22) u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5704,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2808 53),(R (R Z7339 u46 46) u110 110),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3761,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z986 4),(R (R Z5109 u22 22) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1937,Z5790,Z1937,Z1937⟩,⟨(R u117 Z2833 117),(R Z7350 u111 111),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u65 Z213 65),(R (R Z4132 u22 22) u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u57 Z1239 57),Z5229,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R u42 Z2157 42) u46 46),(R Z6018 u111 111),(R (R u42 Z2157 42) u46 46),(R (R u42 Z2157 42) u46 46)⟩,⟨(R u57 Z2953 57),Z7635,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z529,Z4309,Z529,Z529⟩,⟨(R u32 Z1406 32),Z5391,(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨(R u15 Z2420 15),(R (R Z6600 u31 31) u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3255,(R Z7768 u64 64),Z3255,Z3255⟩⟩,⟨⟨(R u15 Z718 15),(R Z4662 u124 124),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u65 Z1700 65),Z5505,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2680,(R Z7036 u64 64),Z2680,Z2680⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3806,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u53 Z1038 53),(R (R Z5158 u22 22) u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2013 103),(R Z5811 u124 124),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R Z2883 u64 64),(R Z7431 u111 111),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4163 u22 22) u86 86),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u121 Z1279 121),Z5284,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2230,(R (R Z6218 u46 46) u110 110),Z2230,Z2230⟩,⟨(R u57 Z3014 57),(R Z7666 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4362,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1469 u31 31),Z5414,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2501 u110 110) u111 111),(R (R Z6694 u46 46) u110 110),(R (R Z2501 u110 110) u111 111),(R (R Z2501 u110 110) u111 111)⟩,⟨Z3317,(R Z7826 u64 64),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z817 1),Z4708,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u106 106),Z5558,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R Z2718 u124 124),(R Z7136 u64 64),(R Z2718 u124 124),(R Z2718 u124 124)⟩,Z3613⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3860,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z1153 u31 31),(R (R Z5174 u22 22) u86 86),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R u103 Z2058 103),Z5834,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2909,(R (R Z7460 u31 31) u64 64),Z2909,Z2909⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4184 u22 22) u86 86),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1328,(R Z5304 u124 124),Z1328,Z1328⟩,⟨(R u42 Z2256 42),Z6342,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R Z3078 u64 64),(R Z7696 u64 64),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),Z4482,(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1504 32),Z5449,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2585,Z6906,Z2585,Z2585⟩,Z3375⟩,⟨⟨Z894,(R (R Z5068 u22 22) u86 86),Z894,Z894⟩,⟨(R u4 Z1828 4),Z5582,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2740 117),Z7220,(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3674⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3882,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1181,(R (R (R Z5190 u22 22) u86 86) u124 124),Z1181,Z1181⟩,⟨(R u57 (R u42 Z2086 42) 57),(R Z5863 u124 124),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u121 Z2934 121),Z7520,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4242 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1368,Z5331,Z1368,Z1368⟩,⟨Z2321,Z6514,Z2321,Z2321⟩,⟨Z3197,(R (R (R Z7729 u46 46) u64 64) u110 110),Z3197,Z3197⟩⟩,⟨⟨(R u78 Z690 78),Z4620,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5485 u124 124),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2639,(R Z6973 u31 31),Z2639,Z2639⟩,Z3488⟩,⟨⟨Z952,(R (R Z5087 u22 22) u86 86),Z952,Z952⟩,⟨(R u68 Z1864 68),Z5691,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2759 53),(R (R (R Z7287 u46 46) u110 110) u111 111),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3775,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u68 Z999 68),(R (R Z5113 u22 22) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1951,Z5795,Z1951,Z1951⟩,⟨(R u117 Z2843 117),(R (R (R Z7392 u46 46) u110 110) u111 111),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z228,(R (R Z4136 u22 22) u86 86),Z228,Z228⟩,⟨(R u57 Z1250 57),Z5250,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u42 Z2162 42) u46 46),(R (R Z6086 u46 46) u110 110),(R (R u42 Z2162 42) u46 46),(R (R u42 Z2162 42) u46 46)⟩,⟨(R u121 Z2977 121),(R Z7642 u64 64),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z544 u79 79),Z4322,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1418,Z5395,Z1418,Z1418⟩,⟨Z2461,(R (R Z6638 u46 46) u110 110),Z2461,Z2461⟩,⟨(R Z3261 u111 111),(R (R Z7788 u31 31) u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),Z4672,(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u42 Z1717 42),Z5525,(R u42 Z1717 42),(R u42 Z1717 42)⟩,⟨Z2690,(R Z7081 u64 64),Z2690,Z2690⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3828,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1044 u22 22),(R (R (R Z5162 u22 22) u86 86) u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R (R u103 Z2027 103) u111 111),Z5816,(R (R u103 Z2027 103) u111 111),(R (R u103 Z2027 103) u111 111)⟩,⟨Z2895,Z7438,Z2895,Z2895⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4168 u22 22) u86 86),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1293,(R Z5289 u124 124),Z1293,Z1293⟩,⟨(R Z2238 u111 111),Z6270,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3038 121),(R Z7681 u64 64),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4368,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1473 u31 31),Z5419,(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6710 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3331,(R Z7836 u64 64),Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),Z4720,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1788 u39 39),(R Z5563 u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R u53 Z2724 53),Z7176,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3617⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3864,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1158,(R (R Z5178 u22 22) u86 86),Z1158,Z1158⟩,⟨(R u103 Z2064 103),Z5838,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨(R u57 Z2917 57),(R Z7480 u111 111),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4188 u22 22) u86 86),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1336,Z5309,Z1336,Z1336⟩,⟨Z2275,(R (R Z6386 u46 46) u110 110),Z2275,Z2275⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R Z7704 u31 31) u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u78 Z634 78),Z4505,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R u78 Z1532 78),Z5453,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2607,(R Z6914 u111 111),Z2607,Z2607⟩,Z3412⟩,⟨⟨(R Z913 u86 86),(R (R Z5072 u22 22) u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1836 4),Z5675,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2745 117),(R Z7235 u111 111),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3886,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1191 32),Z5194,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2095 57),Z5868,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2940 121),(R (R Z7565 u64 64) u111 111),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z436,Z4254,Z436,Z436⟩,⟨Z1377,Z5338,Z1377,Z1377⟩,⟨(R (R Z2345 u110 110) u111 111),(R (R Z6519 u46 46) u110 110),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3206,(R (R Z7738 u31 31) u111 111),Z3206,Z3206⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4631,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u32 Z1623 32),Z5489,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2665,(R Z6989 u111 111),Z2665,Z2665⟩,Z3498⟩,⟨⟨Z961,(R (R Z5094 u22 22) u86 86),Z961,Z961⟩,⟨(R u53 Z1891 53),Z5697,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2782 117),Z7295,(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3782,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u68 Z1008 68),(R (R Z5131 u22 22) u86 86),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1972 u110 110),Z5802,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u117 Z2847 117),Z7399,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u78 Z263 78),(R (R Z4153 u22 22) u86 86),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1256,Z5256,Z1256,Z1256⟩,⟨Z2198,Z6146,Z2198,Z2198⟩,⟨Z2999,(R Z7649 u111 111),Z2999,Z2999⟩⟩,⟨⟨(R u4 Z551 4),Z4345,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R (R Z1442 u96 96) u124 124),Z5401,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6662 u111 111),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3298,(R (R (R Z7795 u31 31) u64 64) u111 111),Z3298,Z3298⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4682 u124 124),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u42 Z1729 42),Z5530,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2699,Z7107,Z2699,Z2699⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3833,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1067 117),(R (R Z5166 u22 22) u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2044,Z5822,Z2044,Z2044⟩,⟨Z2900,Z7442,Z2900,Z2900⟩⟩,⟨⟨(R u4 Z346 4),(R (R Z4176 u22 22) u86 86),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,(R Z5295 u124 124),Z1302,Z1302⟩,⟨Z2242,Z6302,Z2242,Z2242⟩,⟨Z3060,(R (R Z7686 u64 64) u111 111),Z3060,Z3060⟩⟩,⟨⟨(R u68 Z589 68),Z4406,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1487,Z5425,Z1487,Z1487⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6814 u46 46) u110 110),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3351,(R (R (R Z7843 u46 46) u110 110) u111 111),Z3351,Z3351⟩⟩,⟨⟨Z859,(R (R Z5057 u22 22) u86 86),Z859,Z859⟩,⟨(R u103 Z1802 103),Z5568,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u53 Z2729 53),Z7190,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3621⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3874,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1164,(R (R Z5182 u22 22) u86 86),Z1164,Z1164⟩,⟨Z2068,Z5845,Z2068,Z2068⟩,⟨(R u57 Z2922 57),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z392 1),Z4198,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1340,Z5319,Z1340,Z1340⟩,⟨(R (R Z2292 u106 106) u124 124),Z6454,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7711 u64 64),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R Z651 u79 79),Z4591,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1548 u86 86) u96 96),Z5477,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2611,(R Z6931 u64 64),Z2611,Z2611⟩,Z3420⟩,⟨⟨Z917,(R (R Z5079 u22 22) u86 86),Z917,Z917⟩,⟨(R u68 Z1851 68),Z5682,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2750 117),(R Z7247 u64 64),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3708⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4123 u22 22) u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1215,Z5214,Z1215,Z1215⟩,⟨(R u121 Z2125 121),Z5962,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2945 121),Z7583,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4282,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1391,Z5359,Z1391,Z1391⟩,⟨Z2404,(R (R Z6554 u46 46) u110 110),Z2404,Z2404⟩,⟨Z3211,Z7754,Z3211,Z3211⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4642,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z5493,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,⟨Z2670,(R (R Z6997 u46 46) u110 110),Z2670,Z2670⟩,Z3540⟩,⟨⟨Z968,(R (R Z5098 u22 22) u86 86),Z968,Z968⟩,⟨(R u117 Z1907 117),Z5701,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2805 u86 86),(R (R Z7328 u46 46) u110 110),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3789,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1015 68),(R (R (R Z5135 u22 22) u86 86) u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1976 u110 110),Z5807,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2869,(R Z7422 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u15 Z295 15),(R (R Z4158 u22 22) u86 86),(R u15 Z295 15),(R u15 Z295 15)⟩,⟨(R u121 Z1271 121),Z5279,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2212,Z6186,Z2212,Z2212⟩,⟨(R u57 Z3003 57),(R (R Z7657 u31 31) u111 111),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4357 u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1446 u96 96) u124 124),Z5407,(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2497,(R Z6685 u64 64),Z2497,Z2497⟩,⟨(R (R Z3313 u96 96) u124 124),(R Z7811 u64 64),(R (R Z3313 u96 96) u124 124),(R (R Z3313 u96 96) u124 124)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4698 u124 124),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R Z1760 u106 106),Z5553,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2714 u124 124),(R (R Z7124 u46 46) u110 110),(R Z2714 u124 124),(R Z2714 u124 124)⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3841,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1130,(R (R Z5170 u22 22) u86 86),Z1130,Z1130⟩,⟨(R Z2053 u39 39),Z5828,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2905,(R Z7450 u111 111),Z2905,Z2905⟩⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4180 u22 22) u86 86) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1313,Z5299,Z1313,Z1313⟩,⟨Z2250,Z6326,Z2250,Z2250⟩,⟨(R Z3073 u64 64),Z7691,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z599,Z4415,Z599,Z599⟩,⟨Z1498,Z5429,Z1498,Z1498⟩,⟨Z2576,(R (R (R Z6880 u46 46) u64 64) u110 110),Z2576,Z2576⟩,⟨Z3357,(R (R (R (R Z7850 u46 46) u64 64) u110 110) u111 111),Z3357,Z3357⟩⟩,⟨⟨(R Z885 u22 22),(R (R Z5064 u22 22) u86 86),(R Z885 u22 22),(R Z885 u22 22)⟩,⟨Z1815,Z5572,Z1815,Z1815⟩,⟨(R u53 Z2735 53),Z7197,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3878,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1169,(R (R Z5186 u22 22) u86 86),Z1169,Z1169⟩,⟨Z2073,Z5852,Z2073,Z2073⟩,⟨(R u121 Z2930 121),Z7502,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4226,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1355,Z5323,Z1355,Z1355⟩,⟨(R Z2316 u46 46),Z6493,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R (R Z3181 u46 46) u64 64),(R Z7724 u111 111),(R (R Z3181 u46 46) u64 64),(R (R Z3181 u46 46) u64 64)⟩⟩,⟨⟨(R u78 Z683 78),Z4598,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1597,Z5481,Z1597,Z1597⟩,⟨Z2634,Z6941,Z2634,Z2634⟩,Z3460⟩,⟨⟨Z938,(R (R Z5083 u22 22) u86 86),Z938,Z938⟩,⟨(R u68 Z1859 68),Z5686,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2754 53),(R (R Z7264 u31 31) u64 64),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4127 u22 22) u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R (R Z1232 u86 86) u96 96),(R Z5219 u124 124),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨(R u42 Z2138 42),Z5982,(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 (R u42 Z2949 42) 57),(R (R (R Z7627 u46 46) u110 110) u111 111),(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u15 Z500 15),Z4294,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1398,Z5383,Z1398,Z1398⟩,⟨(R u15 Z2411 15),(R (R (R Z6585 u31 31) u46 46) u110 110),(R u15 Z2411 15),(R u15 Z2411 15)⟩,⟨(R (R Z3235 u31 31) u64 64),(R Z7762 u64 64),(R (R Z3235 u31 31) u64 64),(R (R Z3235 u31 31) u64 64)⟩⟩,⟨⟨(R u15 Z710 15),Z4650,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1680,(R Z5500 u124 124),Z1680,Z1680⟩,⟨Z2675,(R Z7028 u111 111),Z2675,Z2675⟩,Z3559⟩,⟨⟨(R u4 Z978 4),(R (R Z5103 u22 22) u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u117 Z1914 117),(R Z5705 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2810 53),(R Z7340 u111 111),(R u53 Z2810 53),(R u53 Z2810 53)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32049 ok32049)
