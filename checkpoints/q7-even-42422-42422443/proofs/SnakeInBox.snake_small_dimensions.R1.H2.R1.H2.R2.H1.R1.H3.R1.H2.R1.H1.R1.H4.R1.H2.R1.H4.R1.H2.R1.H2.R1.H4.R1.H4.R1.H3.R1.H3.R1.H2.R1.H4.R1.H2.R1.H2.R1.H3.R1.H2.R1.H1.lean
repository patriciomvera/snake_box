import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1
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
private def s36092 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3359011) (lf 972865486348320800) (lf 90117)) (node (lf 15503515811) (lf 1080990363466727526) (lf 15503515811) (lf 15503515811)) (node (lf 8412634141899923931268) (lf 1144052857508446284) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9003074083391570215076) (lf 1153012773467504652) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 7379454317793767374980) (lf 3359063) (lf 7969930279830390702118) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 8855419034664868462636) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436448781) (lf 1080990362460094566) (lf 5436448781) (lf 5436448781)) (node (lf 1859755) (lf 8560009904213916385294) (lf 1859755) (lf 1859755))) (node (node (lf 12013723795) (lf 3441023) (lf 17181687868) (lf 12013723795)) (node (lf 12550824099) (lf 8855473078959908634670) (lf 12550824099) (lf 12550824099)) (node (lf 14430134467) (lf 1022405086678351898) (lf 14430134467) (lf 14430134467)) (node (lf 9445818464106941382832) (lf 1153018271562596372) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 2214813711) (lf 1035940073407561804) (lf 2214813711) (lf 2214813711)) (node (lf 33539064487979) (lf 8486466146488078221370) (lf 33539064487979) (lf 33539064487979)) (node (lf 1126021967331803290) (lf 118753900298300) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 1153060609606975724) (lf 8560262110191096102934) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1597575) (lf 3359023) (lf 7969930276531855818784) (lf 1597575)) (node (lf 12416524455) (lf 1144046255673950320) (lf 12416524455) (lf 12416524455)) (node (lf 15503777987) (lf 138552827379798) (lf 15503777987) (lf 15503777987)) (node (lf 66527500755045) (lf 140746884087820) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 9887797105876965343236) (lf 3408225) (lf 140749300006960) (lf 9887797105876965343236)) (node (lf 96218744414351) (lf 1135033561478119468) (lf 96218744414351) (lf 96218744414351)) (node (lf 14966988999) (lf 76972458213388) (lf 14966988999) (lf 14966988999)) (node (lf 15906676941) (lf 972855590743670798) (lf 15906676941) (lf 15906676941))) (node (node (lf 14429659287) (lf 138550008913964) (lf 999917877686108228) (lf 14429659287)) (node (lf 101716973740181) (lf 7896125296833490157620) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106488855) (lf 855771896774901792) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056439) (lf 1153029266679037972) (lf 2056439) (lf 2056439))) (node (node (lf 1297089471455625232) (lf 117656670634070) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 173726931255340) (lf 8486529196882861523002) (lf 173726931255340) (lf 173726931255340)) (node (lf 17114587351) (lf 124809469526084) (lf 17114587351) (lf 17114587351)) (node (lf 9445881521099197104318) (lf 1153018271965249562) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 122887) (lf 3309881) (lf 999895885305741348) (lf 122887)) (node (lf 11745452195) (lf 8412499018511429255212) (lf 11745452195) (lf 11745452195)) (node (lf 14027399367) (lf 9371981937213971415130) (lf 14027399367) (lf 14027399367)) (node (lf 132506789404901) (lf 5682272792713718054926) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1187857) (lf 3309929) (lf 140752387964976) (lf 1187857)) (node (lf 91882494582086001678942224) (lf 8043618181331607306286) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 1712209) (lf 124804099702798) (lf 1712209) (lf 1712209)) (node (lf 16175194287) (lf 999917874062229518) (lf 16175194287) (lf 16175194287))) (node (node (lf 12416393367) (lf 918833289090400308) (lf 1153049062452035672) (lf 12416393367)) (node (lf 16577405079) (lf 1135026964945125428) (lf 16577405079) (lf 16577405079)) (node (lf 8191327264458147414166) (lf 1022424878559035428) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 958517) (lf 6789122477532624715798) (lf 958517) (lf 958517))) (node (node (lf 12013887651) (lf 1026943867054456837) (lf 12013887651) (lf 12013887651)) (node (lf 12819308705) (lf 8412679180088710447180) (lf 12819308705) (lf 12819308705)) (node (lf 141302345441441) (lf 140752723837016) (lf 141302345441441) (lf 141302345441441)) (node (lf 3514795) (lf 6493992592248802672672) (lf 3514795) (lf 3514795)))) (node (node (node (lf 598057) (lf 3195205) (lf 1153029267752779812) (lf 598057)) (node (lf 97318390292621) (lf 9371783753541599313964) (lf 97318390292621) (lf 97318390292621)) (node (lf 1679563) (lf 1080987063925211232) (lf 1679563) (lf 1679563)) (node (lf 909387) (lf 6789095451536813932558) (lf 909387) (lf 909387))) (node (node (lf 11879456909) (lf 3473779) (lf 1044957171689521208) (lf 11879456909)) (node (lf 16174686353) (lf 8265123225404600696878) (lf 16174686353) (lf 16174686353)) (node (lf 16174948497) (lf 855765299705135124) (lf 16174948497) (lf 16174948497)) (node (lf 141303419363537) (lf 7674566191972782178324) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14698111123) (lf 963872580610506757) (lf 14698111123) (lf 14698111123)) (node (lf 66524279119897) (lf 1080962874669400116) (lf 66524279119897) (lf 66524279119897)) (node (lf 66526963769369) (lf 124809469362224) (lf 66526963769369) (lf 66526963769369)) (node (lf 2023655) (lf 999900282412793878) (lf 2023655) (lf 2023655))) (node (node (lf 125906229469349) (lf 1144037459715145824) (lf 125906229469349) (lf 125906229469349)) (node (lf 13356277955) (lf 1135030265090670668) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 1153003977374351372) (lf 1876069) (lf 1876069)) (node (lf 3178773) (lf 7231916398394055458848) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 286727) (lf 3260709) (lf 7674701306558673305632) (lf 286727)) (node (lf 2751782949) (lf 138553900974085) (lf 2751782949) (lf 2751782949)) (node (lf 1630279) (lf 1135026967226826838) (lf 1630279) (lf 1630279)) (node (lf 108203214782563847118798918) (lf 7674638245168773726220) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1812062219) (lf 3490135) (lf 140752387883046) (lf 1812062219)) (node (lf 91277957943850287122137102) (lf 8412724198492798189612) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323589) (lf 1144040757646000230) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023323630321834) (lf 1153011674090078222) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 7748434236364146507923) (lf 126452897726469) (lf 8560226103384309628990) (lf 7748434236364146507923)) (node (lf 31339638579237) (lf 1135039059170557998) (lf 31339638579237) (lf 31339638579237)) (node (lf 981902380672499858) (lf 1022431474957811738) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 974947) (lf 1153022669609173012) (lf 974947) (lf 974947))) (node (node (lf 4228128783) (lf 1080976069815566412) (lf 4228128783) (lf 4228128783)) (node (lf 94905178124558541550665754) (lf 8412697184591615311930) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 6510305357) (lf 17180680252) (lf 6510305357) (lf 6510305357)) (node (lf 139105000128748) (lf 1153049058022850582) (lf 139105000128748) (lf 139105000128748)))) (node (node (node (lf 1335443) (lf 3244337) (lf 999917875270189088) (lf 1335443)) (node (lf 15637749925) (lf 16912416775) (lf 15637749925) (lf 15637749925)) (node (lf 1646665) (lf 8855446081551400173658) (lf 1646665) (lf 1646665)) (node (lf 62129454243881) (lf 999906878811570188) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 11610988683) (lf 3375461) (lf 7305793455477668479024) (lf 11610988683)) (node (lf 7010555477762724118670) (lf 9372026947921477763116) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 16040730767) (lf 124809469067276) (lf 16040730767) (lf 16040730767)) (node (lf 15906480301) (lf 7969849201842958352398) (lf 15906480301) (lf 15906480301))) (node (node (lf 1677910037) (lf 810743599364210734) (lf 7969930297422576746566) (lf 1677910037)) (node (lf 134702591025301) (lf 8855355988668131672116) (lf 134702591025301) (lf 134702591025301)) (node (lf 119311441748119) (lf 1022431475360464928) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056403) (lf 140752387735572) (lf 2056403) (lf 2056403))) (node (node (lf 15100813457) (lf 1144031962157006934) (lf 15100813457) (lf 15100813457)) (node (lf 8523341883) (lf 8855473085556978401338) (lf 8523341883) (lf 8523341883)) (node (lf 6510288929) (lf 124809469542470) (lf 6510288929) (lf 6510288929)) (node (lf 17249067249) (lf 972862187813437466) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1171591) (lf 3440955) (lf 7674674287159932289060) (lf 1171591)) (node (lf 12550758539) (lf 7527082324569524437036) (lf 12550758539) (lf 12550758539)) (node (lf 14564270277) (lf 138553095815258) (lf 14564270277) (lf 14564270277)) (node (lf 132506789388489) (lf 6789077437138304417806) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5435957263) (lf 3457387) (lf 972878680487854136) (lf 5435957263)) (node (lf 132503030849709) (lf 8855274920576303972398) (lf 132503030849709) (lf 132503030849709)) (node (lf 12396644407632368042000) (lf 1022435872199081998) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2089199) (lf 140752387686414) (lf 2089199) (lf 2089199))) (node (node (lf 14563877013) (lf 1026919680013271092) (lf 14563877013) (lf 14563877013)) (node (lf 12819161239) (lf 1008905280631341108) (lf 12819161239) (lf 12819161239)) (node (lf 9076798001593970114710) (lf 91266109374502) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 138554908639412) (lf 7674566193072293806102) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 55528357437477) (lf 1035951066443415557) (lf 55528357437477) (lf 55528357437477)) (node (lf 17248542881) (lf 1135024767532449868) (lf 17248542881) (lf 17248542881)) (node (lf 1153045214564909216) (lf 140753059471464) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3227913) (lf 7969732118148251156512) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384583) (lf 3162439) (lf 140752387866660) (lf 1384583)) (node (lf 130304007577741) (lf 8412634126500250615852) (lf 130304007577741) (lf 130304007577741)) (node (lf 1663171) (lf 1144037459111116896) (lf 1663171) (lf 1663171)) (node (lf 614443) (lf 7969687072256372719630) (lf 614443) (lf 614443))) (node (node (lf 14027202705) (lf 3375481) (lf 122058541875260) (lf 14027202705)) (node (lf 3557187619) (lf 1135026964542472238) (lf 3557187619) (lf 3557187619)) (node (lf 123709085556881) (lf 1022435872601735188) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507057856689) (lf 1153009475469443092) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 981886983751221386) (lf 138550947823621) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1405189058262794264) (lf 1144013269855305780) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 123159866687688) (lf 124806918275128) (lf 123159866687688) (lf 123159866687688)) (node (lf 13872496543863466164312) (lf 122055857504278) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 8412526037914533249156) (lf 1080989263820882020) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14161600707) (lf 1026932873280389196) (lf 14161600707) (lf 14161600707)) (node (lf 107598678058756990325784612) (lf 7231844329804901122060) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3293461) (lf 8560081971703559094304) (lf 3293461) (lf 3293461))))) (node (node (node (node (lf 548883) (lf 3211559) (lf 1153025968949411872) (lf 548883)) (node (lf 3288670245) (lf 1144040757645852677) (lf 3288670245) (lf 3288670245)) (node (lf 98531217821732469624815622) (lf 1135030265761759318) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 128108608413863) (lf 1153018271025725452) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 13624254603) (lf 3391835) (lf 7969822198936891752496) (lf 13624254603)) (node (lf 97318524510351) (lf 9371954890327439704108) (lf 97318524510351) (lf 97318524510351)) (node (lf 1062963875027697860) (lf 1144052859924365424) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 7584194605) (lf 7010555459613533536270) (lf 7584194605) (lf 7584194605))) (node (node (lf 10268876947) (lf 837764097616855084) (lf 1153040264614051902) (lf 10268876947)) (node (lf 29140480991253) (lf 1144052855495180334) (lf 29140480991253) (lf 29140480991253)) (node (lf 5570600981) (lf 140754333941786) (lf 5570600981) (lf 5570600981)) (node (lf 811059) (lf 972858889278554132) (lf 811059) (lf 811059))) (node (node (lf 4228046863) (lf 138552156414028) (lf 4228046863) (lf 4228046863)) (node (lf 105015911211163) (lf 1135026965347778618) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025195735) (lf 972881979761164350) (lf 123710025195735) (lf 123710025195735)) (node (lf 1720444884832141374) (lf 7010483408616565243930) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 106501) (lf 3375413) (lf 140752387833888) (lf 106501)) (node (lf 1400875) (lf 139646433427463) (lf 1400875) (lf 1400875)) (node (lf 7047028807) (lf 8486529214475047567450) (lf 7047028807) (lf 7047028807)) (node (lf 62129454227497) (lf 999913475881435148) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 13758734477) (lf 3506533) (lf 8560181059691454447664) (lf 13758734477)) (node (lf 8781505959783715618958) (lf 6862999539014284247086) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14966907023) (lf 1022398488803180558) (lf 14966907023) (lf 14966907023)) (node (lf 8523751535) (lf 999906878945787918) (lf 8523751535) (lf 8523751535))) (node (node (lf 2214797333) (lf 1080959577141149742) (lf 999917878491414608) (lf 2214797333)) (node (lf 1098979476296319124) (lf 8265105214304626065460) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 119311441649815) (lf 138003608764448) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 6789095455934860443670) (lf 1728691) (lf 1728691))) (node (node (lf 2617548835) (lf 1035947767908483077) (lf 2617548835) (lf 2617548835)) (node (lf 17114325179) (lf 1080966173204283450) (lf 17114325179) (lf 17114325179)) (node (lf 123710025179345) (lf 124809469624400) (lf 123710025179345) (lf 123710025179345)) (node (lf 17249050849) (lf 999903581216161818) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 204807) (lf 3178813) (lf 936838887815741476) (lf 204807)) (node (lf 33538393350181) (lf 8486313016404165951532) (lf 33538393350181) (lf 33538393350181)) (node (lf 15638143177) (lf 8855464099248444571744) (lf 15638143177) (lf 15638143177)) (node (lf 8855486620552901755048) (lf 7305586271203111387150) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3288604689) (lf 3375473) (lf 7674728341350577111096) (lf 3288604689)) (node (lf 16174686383) (lf 7896125293534955274286) (lf 16174686383) (lf 16174686383)) (node (lf 14027432137) (lf 140754333843470) (lf 14027432137) (lf 14027432137)) (node (lf 62129454063665) (lf 999881590580625428) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7969822190145161576596) (lf 98964099989511) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 855785096216887446) (lf 8855464075059188760628) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 5973401625) (lf 1022435873809694758) (lf 5973401625) (lf 5973401625)) (node (lf 8121147479) (lf 7010501420816051503126) (lf 8121147479) (lf 8121147479))) (node (node (lf 88255274414891845003001860) (lf 1080987064797626464) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 17248428193) (lf 8486484170782192386124) (lf 17248428193) (lf 17248428193)) (node (lf 827491) (lf 1152999579327774732) (lf 827491) (lf 827491)) (node (lf 3178765) (lf 747685503100567584) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1384581) (lf 3293511) (lf 1153018272770555942) (lf 1384581)) (node (lf 8707655931444491223180) (lf 9371864818334892130348) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504331) (lf 1135033565236215908) (lf 14698504331) (lf 14698504331)) (node (lf 2056429) (lf 6493974567954688507918) (lf 2056429) (lf 2056429))) (node (node (lf 1812111379) (lf 3473785) (lf 122058944577596) (lf 1812111379)) (node (lf 11289668610479358230546) (lf 1008901982096457774) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 8855446076609772716176) (lf 1022405086409916438) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 141303419314385) (lf 7231862348601457147924) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10805747853) (lf 1144016568860000314) (lf 10805747853) (lf 10805747853)) (node (lf 12416622745) (lf 8265060181606887161914) (lf 12416622745) (lf 12416622745)) (node (lf 1008925627905540248) (lf 140752723574840) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496542763149099064) (lf 999903580947726358) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 10846892702916925472774) (lf 138553766739973) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 6778560579) (lf 1035940072535146572) (lf 6778560579) (lf 6778560579)) (node (lf 134705812644005) (lf 1153009474932572172) (lf 134705812644005) (lf 134705812644005)) (node (lf 3277079) (lf 7305739403486046912544) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3375405) (lf 8560172043696106668064) (lf 1335429)) (node (lf 7046832169) (lf 138554572144645) (lf 7046832169) (lf 7046832169)) (node (lf 14430052551) (lf 1135032464785047638) (lf 14430052551) (lf 14430052551)) (node (lf 8781695141208057757862) (lf 7969822179145682452492) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11476885643) (lf 3539291) (lf 855780690384879664) (lf 11476885643)) (node (lf 105015240155279) (lf 1135032461966475308) (lf 105015240155279) (lf 105015240155279)) (node (lf 1062962225558880396) (lf 1022398488668962828) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16980517101) (lf 7969822180245194080270) (lf 16980517101) (lf 16980517101))) (node (node (lf 1237015) (lf 1026915282100977708) (lf 8560181070686570725444) (lf 1237015)) (node (lf 33538661720085) (lf 8855274923874838855732) (lf 33538661720085) (lf 33538661720085)) (node (lf 565269) (lf 1130500274231050272) (lf 565269) (lf 565269)) (node (lf 2056437) (lf 999903580813508628) (lf 2056437) (lf 2056437))) (node (node (lf 1288063580033433614) (lf 1144026464598868044) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 1126002723126591642) (lf 8855446063959214129210) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 140202833862871) (lf 140750239850558) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304358887647) (lf 999887088541499418) (lf 141304358887647) (lf 141304358887647)))) (node (node (node (lf 1155205) (lf 3178809) (lf 6789194542823244169252) (lf 1155205)) (node (lf 11745468587) (lf 139654889193479) (lf 11745468587) (lf 11745468587)) (node (lf 5973352521) (lf 9371972930014716657754) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642281) (lf 140752387670028) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3154239499) (lf 3424615) (lf 8560226095687728234544) (lf 3154239499)) (node (lf 62125695688745) (lf 1135006073821233198) (lf 62125695688745) (lf 62125695688745)) (node (lf 1071971074081079438) (lf 1022408384407977998) (lf 1071971074081079438) (lf 1071971074081079438)) (node (lf 8523735087) (lf 1153030365788028942) (lf 8523735087) (lf 8523735087))) (node (node (lf 5972959257) (lf 138550143148078) (lf 140752388227152) (lf 5972959257)) (node (lf 12416606359) (lf 8412697181293080428596) (lf 12416606359) (lf 12416606359)) (node (lf 122609976533143) (lf 1022408385884373028) (lf 122609976533143) (lf 122609976533143)) (node (lf 991349) (lf 7969687076654419230742) (lf 991349) (lf 991349))) (node (node (lf 11208532131) (lf 138553095921754) (lf 11208532131) (lf 11208532131)) (node (lf 12819325103) (lf 1144016568390189114) (lf 12819325103) (lf 12819325103)) (node (lf 123710025113761) (lf 122060287008856) (lf 123710025113761) (lf 123710025113761)) (node (lf 3195139) (lf 8560262112390119358490) (lf 3195139) (lf 3195139)))) (node (node (node (lf 335889) (lf 3309885) (lf 999903581887250468) (lf 335889)) (node (lf 90673421238059478307651620) (lf 7527109346167288709164) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 6107537483) (lf 8855473106447699329120) (lf 6107537483) (lf 6107537483)) (node (lf 909421) (lf 8559964868217642598414) (lf 909421) (lf 909421))) (node (node (lf 10805715087) (lf 3482023) (lf 8560226100085774745656) (lf 10805715087)) (node (lf 11879686289) (lf 1135019267960963118) (lf 11879686289) (lf 11879686289)) (node (lf 15101206729) (lf 1022408384810631188) (lf 15101206729) (lf 15101206729)) (node (lf 13577312605488242360368) (lf 6789122476433113088020) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 6107389979) (lf 138550545121287) (lf 6107389979) (lf 6107389979)) (node (lf 1107989974287171734) (lf 8855473082258443518004) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8120967257) (lf 855780692867924016) (lf 8120967257) (lf 8120967257)) (node (lf 17114783975) (lf 1153012774138593302) (lf 17114783975) (lf 17114783975))) (node (node (lf 125905692565667) (lf 138553498271749) (lf 125905692565667) (lf 125905692565667)) (node (lf 140750240481440) (lf 9371927886321861476428) (lf 140750240481440) (lf 140750240481440)) (node (lf 1876195) (lf 666609714691473420) (lf 1876195) (lf 1876195)) (node (lf 3293453) (lf 1153012774809681952) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1646737) (lf 3342673) (lf 140748628918310) (lf 1646737)) (node (lf 1433647) (lf 9371909854331165917228) (lf 1433647) (lf 1433647)) (node (lf 44535388921869) (lf 9372026978707803340900) (lf 44535388921869) (lf 44535388921869)) (node (lf 2056431) (lf 7231844330904412749838) (lf 2056431) (lf 2056431))) (node (node (lf 10403094675) (lf 3416479) (lf 140751447654460) (lf 10403094675)) (node (lf 12148170899) (lf 8855464071760653877294) (lf 12148170899) (lf 12148170899)) (node (lf 6107619411) (lf 1022424877619511318) (lf 6107619411) (lf 6107619411)) (node (lf 9445818464107210014928) (lf 1153012774004375572) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10738679948) (lf 1008918475777507404) (lf 10738679948) (lf 10738679948)) (node (lf 12416622745) (lf 918836586618650682) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066907) (lf 124807723647036) (lf 122610245066907) (lf 122610245066907)) (node (lf 2072827) (lf 1153030366324899862) (lf 2072827) (lf 2072827))) (node (node (lf 11342766243) (lf 1144039658604183652) (lf 11342766243) (lf 11342766243)) (node (lf 125907571876035) (lf 1135039061183823948) (lf 125907571876035) (lf 125907571876035)) (node (lf 9003074085041039229124) (lf 7305649320498383061004) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3178785) (lf 8560118000500578123808) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155653) (lf 3178789) (lf 122056528592928) (lf 155653)) (node (lf 15503581351) (lf 126451891093509) (lf 15503581351) (lf 15503581351)) (node (lf 1026930679425286276) (lf 8265123247394833252438) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1892455) (lf 792710504258076684) (lf 1892455) (lf 1892455))) (node (node (lf 1138699) (lf 3408215) (lf 8560226090190170095654) (lf 1138699)) (node (lf 34637770711055) (lf 981879284820557868) (lf 34637770711055) (lf 34637770711055)) (node (lf 5167947789) (lf 1135039062928654438) (lf 5167947789) (lf 5167947789)) (node (lf 2056395) (lf 1153009475066789902) (lf 2056395) (lf 2056395))) (node (node (lf 14161207443) (lf 3473791) (lf 140753058463804) (lf 14161207443)) (node (lf 12550824083) (lf 1135033561612337198) (lf 12550824083) (lf 12550824083)) (node (lf 14430134419) (lf 1022413882771505178) (lf 14430134419) (lf 14430134419)) (node (lf 9445818463007429755056) (lf 7010591491709087449108) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 4228128795) (lf 1035940071326973959) (lf 4228128795) (lf 4228128795)) (node (lf 33539064487963) (lf 1135024766324490298) (lf 33539064487963) (lf 33539064487963)) (node (lf 1126020317460381850) (lf 14898978876) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 1153060609606975724) (lf 1153040261929697302) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 1204363) (lf 3440943) (lf 999913477223612448) (lf 1204363)) (node (lf 15637749927) (lf 1144046255808168048) (lf 15637749927) (lf 15637749927)) (node (lf 127008023044291) (lf 1144031961552978006) (lf 127008023044291) (lf 127008023044291)) (node (lf 57731273498697) (lf 1153025967607234572) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 81000834017446539126980612) (lf 3440993) (lf 7674701315354766327856) (lf 81000834017446539126980612)) (node (lf 105015105904783) (lf 9371981911925203976236) (lf 105015105904783) (lf 105015105904783)) (node (lf 14027382927) (lf 1022421578413490188) (lf 14027382927) (lf 14027382927)) (node (lf 15906676909) (lf 122055320633358) (lf 15906676909) (lf 15906676909))) (node (node (lf 14429642899) (lf 138550008184839) (lf 8560262135479863541828) (lf 14429642899)) (node (lf 99517816152213) (lf 8043699249423435006004) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788998) (lf 1022421579755667488) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 2023651) (lf 999917874464882708) (lf 2023651) (lf 2023651))) (node (node (lf 1319065) (lf 117656804851798) (lf 1319065) (lf 1319065)) (node (lf 1564735) (lf 8855464078357723643962) (lf 1564735) (lf 1564735)) (node (lf 1144037465621479638) (lf 1044959921273897028) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 9408965512754617893054) (lf 1153022670011826202) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 188423) (lf 3326265) (lf 8560081973902582349860) (lf 188423)) (node (lf 12550791339) (lf 8855220876281263800364) (lf 12550791339) (lf 12550791339)) (node (lf 14564270279) (lf 1080983765390327898) (lf 14564270279) (lf 14564270279)) (node (lf 128108608659657) (lf 5903633721598635327502) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1140973581) (lf 3342697) (lf 1153049059767681072) (lf 1140973581)) (node (lf 11216124826914795094032) (lf 8264979110216524578862) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62128917192781) (lf 1022424877082640398) (lf 62128917192781) (lf 62128917192781)) (node (lf 17114718439) (lf 8560262105793049591822) (lf 17114718439) (lf 17114718439))) (node (node (lf 14563877015) (lf 963869282075574277) (lf 140753059430504) (lf 14563877015)) (node (lf 12819259559) (lf 9371927873127721943092) (lf 12819259559) (lf 12819259559)) (node (lf 9076798002144061571222) (lf 1022431475628900388) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980549861) (lf 720658407778156566) (lf 16980549861) (lf 16980549861))) (node (node (lf 8338730055520019054755) (lf 1026943869269082208) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17248542905) (lf 8486466156383682871372) (lf 17248542905) (lf 17248542905)) (node (lf 141302345375905) (lf 140754334449752) (lf 141302345375905) (lf 141302345375905)) (node (lf 3383707) (lf 6789140497428692369440) (lf 3383707) (lf 3383707)))) (node (node (node (lf 79791760605869320014184452) (lf 3227973) (lf 1153030367264423972) (lf 79791760605869320014184452)) (node (lf 95119232770189) (lf 7896125292435443646508) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980291) (lf 1135039062526001248) (lf 13758980291) (lf 13758980291)) (node (lf 909355) (lf 7010456380421731205134) (lf 909355) (lf 909355))) (node (node (lf 14026940557) (lf 3506547) (lf 140752388030520) (lf 14026940557)) (node (lf 8855234388183685070992) (lf 8412697177994545545262) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123709085556937) (lf 1022424877485293588) (lf 123709085556937) (lf 123709085556937)) (node (lf 141303419363505) (lf 7969714097152671875092) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 12550627467) (lf 1026922978548154426) (lf 12550627467) (lf 12550627467)) (node (lf 1405154423310975000) (lf 1135039059573211188) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 103972048137830297584074776) (lf 1044959919931719728) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 2023639) (lf 1153022669743390742) (lf 2023639) (lf 2023639))) (node (node (lf 125906229502117) (lf 1035953265466703877) (lf 125906229502117) (lf 125906229502117)) (node (lf 13624713411) (lf 9371954907919625748556) (lf 13624713411) (lf 13624713411)) (node (lf 57731139018789) (lf 1153006176397639692) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195157) (lf 7674638256163890004000) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 155659) (lf 3309861) (lf 7969849211738563002400) (lf 155659)) (node (lf 3288670247) (lf 138553901228134) (lf 3288670247) (lf 3288670247)) (node (lf 56630687899719) (lf 8412724221582542372950) (lf 56630687899719) (lf 56630687899719)) (node (lf 108203214782563847118798886) (lf 7969786150348663422988) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9597722763) (lf 3178841) (lf 1153049059096592422) (lf 9597722763)) (node (lf 91277957943849737030778894) (lf 8855446056262632734764) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912724033677) (lf 1144052859253276774) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 7305658328797149446158) (lf 1941613) (lf 1941613))) (node (node (lf 1220629) (lf 783720902088310828) (lf 1153035866567475262) (lf 1220629)) (node (lf 31339638579221) (lf 9372026949020989390894) (lf 31339638579221) (lf 31339638579221)) (node (lf 729171) (lf 124809469181978) (lf 729171) (lf 729171)) (node (lf 974931) (lf 855765297222090772) (lf 974931) (lf 974931))) (node (node (lf 1812127759) (lf 112159112495180) (lf 1812127759) (lf 1812127759)) (node (lf 94905178124558541550600218) (lf 8486484160886587736122) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 745549) (lf 17181925436) (lf 745549) (lf 745549)) (node (lf 2089087) (lf 6493974574551758274586) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1597587) (lf 3260721) (lf 8560262115688654241824) (lf 1597587)) (node (lf 12416589993) (lf 16912539768) (lf 12416589993) (lf 12416589993)) (node (lf 4899528773) (lf 1008926171352268890) (lf 4899528773) (lf 4899528773)) (node (lf 66527500755017) (lf 8560172032700990390284) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 13758472331) (lf 3391845) (lf 7674728336952530599984) (lf 13758472331)) (node (lf 8781505959783715651750) (lf 138550008807468) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14966939847) (lf 1044959917515800588) (lf 14966939847) (lf 14966939847)) (node (lf 9298240007367613317292) (lf 999903580410855438) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 2214797335) (lf 1008901983103090734) (lf 8560226107782356140102) (lf 2214797335)) (node (lf 134702322458773) (lf 918833288083767348) (lf 134702322458773) (lf 134702322458773)) (node (lf 122610110881991) (lf 972865487086747680) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056371) (lf 1153049057888632852) (lf 2056371) (lf 2056371))) (node (node (lf 1843361) (lf 1008926172358901850) (lf 1843361) (lf 1843361)) (node (lf 8523341871) (lf 1035930176930496570) (lf 8523341871) (lf 8523341871)) (node (lf 6510223393) (lf 1044959921408114758) (lf 6510223393) (lf 6510223393)) (node (lf 17249067233) (lf 140747823611930) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 1237127) (lf 3473723) (lf 1153022670682914852) (lf 1237127)) (node (lf 6862972516324592599178) (lf 8043591158634331406380) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 15638012101) (lf 1144034160576233562) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388457) (lf 675618013457858574) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 2214731789) (lf 3506539) (lf 1044936275599523896) (lf 2214731789)) (node (lf 11879702697) (lf 837765196256067630) (lf 11879702697) (lf 11879702697)) (node (lf 12396716465226405969936) (lf 124809469083662) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 17114718383) (lf 1153049057485979662) (lf 17114718383) (lf 17114718383))) (node (node (lf 12416458905) (lf 1035926877187244039) (lf 12416458905) (lf 12416458905)) (node (lf 16577454247) (lf 1135030263480057908) (lf 16577454247) (lf 16577454247)) (node (lf 1777753) (lf 855775195309785126) (lf 1777753) (lf 1777753)) (node (lf 2023543) (lf 7969714098252183502870) (lf 2023543) (lf 2023543))) (node (node (lf 55528894341157) (lf 1035951068523839584) (lf 55528894341157) (lf 55528894341157)) (node (lf 12416589985) (lf 9371909871923351961676) (lf 12416589985) (lf 12416589985)) (node (lf 1153045214564843680) (lf 5903597691702104670220) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3260681) (lf 999889287967440928) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1646727) (lf 3211591) (lf 1153049058962374692) (lf 1646727)) (node (lf 130303739076749) (lf 8855355984270085161004) (lf 130303739076749) (lf 130303739076749)) (node (lf 1794251) (lf 1144052858850623584) (lf 1794251) (lf 1794251)) (node (lf 109412288176133264657432618) (lf 999883789201260558) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7674638256168252850316) (lf 3408249) (lf 1044939574134423612) (lf 7674638256168252850316)) (node (lf 3557187603) (lf 9371927869829187059758) (lf 3557187603) (lf 3557187603)) (node (lf 132505178579089) (lf 124809469132820) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419347153) (lf 6493992585651732906004) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 10805797013) (lf 138550948438074) (lf 10805797013) (lf 10805797013)) (node (lf 11511308765289616048152) (lf 1144052855897833524) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1008925627905540248) (lf 855785090914435128) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 13872496543863466164280) (lf 140747555176470) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 8412526040113556504708) (lf 1080989263955099748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14161633475) (lf 1135032464113958988) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 7674566187574735667212) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162391) (lf 1153018272367902752) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 7674728328156437577760) (lf 77978150488493595035746308)) (node (lf 3825541157) (lf 1144040758250029158) (lf 3825541157) (lf 3825541157)) (node (lf 12027736550504384708614) (lf 9371954913417183887446) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131407143297191) (lf 828739301277106188) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 10403045515) (lf 3440987) (lf 999900284157624368) (lf 10403045515)) (node (lf 105015240155303) (lf 8486529189186280128556) (lf 105015240155303) (lf 105015240155303)) (node (lf 936861435992506508) (lf 139654889193592) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315693645) (lf 7674638246268285353998) (lf 7315693645) (lf 7315693645))) (node (node (lf 12147925139) (lf 918828890909671468) (lf 1044957172092174398) (lf 12147925139)) (node (lf 33538930286629) (lf 7527109350565335220276) (lf 33538930286629) (lf 33538930286629)) (node (lf 729157) (lf 1022407286104293408) (lf 729157) (lf 729157)) (node (lf 679987) (lf 122055723286548) (lf 679987) (lf 679987))) (node (node (lf 1288063580436119574) (lf 1144026463994478597) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 1126004372998078634) (lf 9371927876426256826426) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15101321435) (lf 124809469476926) (lf 15101321435) (lf 15101321435)) (node (lf 1720444884832075838) (lf 7231844337501482516506) (lf 1720444884832075838) (lf 1720444884832075838)))) (node (node (node (lf 172037) (lf 3424565) (lf 1153049058693939232) (lf 172037)) (node (lf 3154485291) (lf 139647037456504) (lf 3154485291) (lf 3154485291)) (node (lf 5436416069) (lf 8855464095949909688410) (lf 5436416069) (lf 5436416069)) (node (lf 66527500738633) (lf 1153035863212032012) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 7527046280383705464964) (lf 3539301) (lf 1153030368069730352) (lf 7527046280383705464964)) (node (lf 8781505959233624260750) (lf 8264952088618760306734) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040845455) (lf 1022399588314824718) (lf 16040845455) (lf 16040845455)) (node (lf 7584210991) (lf 8560172033800502018062) (lf 7584210991) (lf 7584210991))) (node (node (lf 3825410069) (lf 95666438078510) (lf 8560262142076933308496) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 963869284357554228) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415255) (lf 1044959918857977888) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056518695862450) (lf 7010456384819777716246) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 3422855203) (lf 1080983766396960858) (lf 3422855203) (lf 3422855203)) (node (lf 1564847) (lf 1135039059975864378) (lf 1564847) (lf 1564847)) (node (lf 141302345490649) (lf 1044959922079203408) (lf 141302345490649) (lf 141302345490649)) (node (lf 17248952545) (lf 1153025968546758682) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 204805) (lf 3195197) (lf 972867685371576356) (lf 204805)) (node (lf 26941055082509) (lf 810742498980167724) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560262142083443769540) (lf 1026943868396666976) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1049465172316979368) (lf 7674521152677973508110) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 5436088337) (lf 3408241) (lf 7969876246530466807864) (lf 5436088337)) (node (lf 132503030849681) (lf 8043699246124900122670) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101206733) (lf 1022399588717477908) (lf 15101206733) (lf 15101206733)) (node (lf 13577312605488510992464) (lf 1153003977911222292) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1269787) (lf 98965107179572) (lf 1269787) (lf 1269787)) (node (lf 1107989974287270054) (lf 1026919679140855860) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 66526963769431) (lf 1044959919260631078) (lf 66526963769431) (lf 66526963769431)) (node (lf 8523800679) (lf 7969732112650693017622) (lf 8523800679) (lf 8523800679))) (node (node (lf 88255274414894044227608580) (lf 1080987063388209159) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 104465954111648) (lf 8855419052257054507084) (lf 104465954111648) (lf 104465954111648)) (node (lf 843875) (lf 6051198665889813790732) (lf 843875) (lf 843875)) (node (lf 3195149) (lf 7674593220167616217120) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1646725) (lf 3342663) (lf 7969822193439333613606) (lf 1646725)) (node (lf 1062946280693907596) (lf 8412679162496524402732) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1679437) (lf 9371981942711529554020) (lf 1679437) (lf 1679437)) (node (lf 1941707) (lf 6789122473134578204686) (lf 1941707) (lf 1941707))) (node (node (lf 1812127763) (lf 3506553) (lf 140750642249788) (lf 1812127763)) (node (lf 1482931) (lf 1135030263077404718) (lf 1482931) (lf 1482931)) (node (lf 1728595) (lf 1022408384944848918) (lf 1728595) (lf 1728595)) (node (lf 141303419314353) (lf 7674584206371291693076) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 87971266199692) (lf 963882479503720524) (lf 87971266199692) (lf 87971266199692)) (node (lf 1515689) (lf 8412634134196832010298) (lf 1515689) (lf 1515689)) (node (lf 123159866572952) (lf 140754334187576) (lf 123159866572952) (lf 123159866572952)) (node (lf 1040507) (lf 1153025968278323222) (lf 1040507) (lf 1040507))) (node (node (lf 88859811084653856798556166) (lf 138553767010404) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 6778593349) (lf 1135033563625603148) (lf 6778593349) (lf 6778593349)) (node (lf 128108474179749) (lf 6493992581253686394892) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293463) (lf 7674674284960909033504) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1138823) (lf 3440941) (lf 1153029267484344352) (lf 1138823)) (node (lf 7046897705) (lf 138554572316784) (lf 7046897705) (lf 7046897705)) (node (lf 15503794375) (lf 1135033564296691798) (lf 15503794375) (lf 15503794375)) (node (lf 9076870067985174806694) (lf 1153022669072302092) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 13624369291) (lf 3342685) (lf 882802288551755824) (lf 13624369291)) (node (lf 131404458762415) (lf 9371972904725949218860) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062963875027648652) (lf 1022401787203895308) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 16175177933) (lf 999900281875922958) (lf 16175177933) (lf 16175177933))) (node (node (lf 5838675991) (lf 1080958477495304236) (lf 999913479639531588) (lf 5838675991)) (node (lf 93091568025198314593337380) (lf 837768494790950964) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 12544308436063285182484) (lf 1022418281220735008) (lf 12544308436063285182484) (lf 12544308436063285182484)) (node (lf 2007267) (lf 1153025968144105492) (lf 2007267) (lf 2007267))) (node (node (lf 1318945) (lf 1026938371845161046) (lf 1318945) (lf 1318945)) (node (lf 9224227823600260169882) (lf 1008908579166224442) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114603743) (lf 1022425980218163268) (lf 17114603743) (lf 17114603743)) (node (lf 141304358756543) (lf 1153009475872096282) (lf 141304358756543) (lf 141304358756543)))) (node (node (node (lf 1220741) (lf 3211577) (lf 792723698397610020) (lf 1220741)) (node (lf 11611234467) (lf 139654889267326) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 8855473103149164445786) (lf 7047094345) (lf 7047094345)) (node (lf 108807456308923179341512744) (lf 1153049057351761932) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9961448974183116652550) (lf 3457383) (lf 1153035865627951152) (lf 9961448974183116652550)) (node (lf 62125695688721) (lf 9371756733043346669614) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071978771065159822) (lf 1022413881966198798) (lf 1071978771065159822) (lf 1071978771065159822)) (node (lf 16175194343) (lf 7969930266636251168782) (lf 16175194343) (lf 16175194343))) (node (node (lf 5973155865) (lf 1144009971790233646) (lf 1153049061915164752) (lf 5973155865)) (node (lf 12819308711) (lf 8486484157588052852788) (lf 12819308711) (lf 12819308711)) (node (lf 135804653068439) (lf 1022418281489170468) (lf 135804653068439) (lf 135804653068439)) (node (lf 8121131061) (lf 999883789738131478) (lf 8121131061) (lf 8121131061))) (node (node (lf 11476967587) (lf 138553095569415) (lf 11476967587) (lf 11476967587)) (node (lf 17114325179) (lf 1144052856300486714) (lf 17114325179) (lf 17114325179)) (node (lf 141302345490593) (lf 124809469689944) (lf 141302345490593) (lf 141302345490593)) (node (lf 3227907) (lf 1153040262198132762) (lf 3227907) (lf 3227907)))) (node (node (node (lf 598033) (lf 3350935) (lf 8560145024297365651492) (lf 598033)) (node (lf 90673421184014633310388236) (lf 8412553061706957799468) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 5167996939) (lf 1035951067651424352) (lf 5167996939) (lf 5167996939)) (node (lf 893003) (lf 1153003977508569102) (lf 893003) (lf 893003))) (node (node (lf 11879456911) (lf 3359091) (lf 999917876880801848) (lf 11879456911)) (node (lf 16174686381) (lf 9371864819434403758126) (lf 16174686381) (lf 16174686381)) (node (lf 16174948553) (lf 1022418280415428628) (lf 16174948553) (lf 16174948553)) (node (lf 13577312604388730732592) (lf 720657308266528788) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 50031738707987) (lf 1144013270325116980) (lf 50031738707987) (lf 50031738707987)) (node (lf 1107989973884518550) (lf 1035926878395613236) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8120901705) (lf 1022424879364341808) (lf 8120901705) (lf 8120901705)) (node (lf 17114783959) (lf 7010555464011580047382) (lf 17114783959) (lf 17114783959))) (node (node (lf 125906229436579) (lf 138553498574944) (lf 125906229436579) (lf 125906229436579)) (node (lf 1153025970560958624) (lf 8412724216084984234060) (lf 1153025970560958624) (lf 1153025970560958624)) (node (lf 1892579) (lf 1153002877862707212) (lf 1892579) (lf 1892579)) (node (lf 3326221) (lf 6789194540624220913696) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1384601) (lf 3375445) (lf 1153025969352065062) (lf 1384601)) (node (lf 26941189349391) (lf 8265123224305089069100) (lf 26941189349391) (lf 26941189349391)) (node (lf 42336231399437) (lf 138553766903908) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958091) (lf 7674566188674247294990) (lf 1958091) (lf 1958091))) (node (node (lf 12013707411) (lf 3359103) (lf 122060286918716) (lf 12013707411)) (node (lf 1532083) (lf 1026916380605972526) (lf 1532083) (lf 1532083)) (node (lf 5839151171) (lf 124809469149206) (lf 5839151171) (lf 5839151171)) (node (lf 9445818464107210014896) (lf 6789194534027151147028) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10335977612) (lf 1026932874152804428) (lf 10335977612) (lf 10335977612)) (node (lf 1531963) (lf 1135019268766269498) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 108858295500860) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089211) (lf 7969930271034297679894) (lf 2089211) (lf 2089211))) (node (node (lf 15503532199) (lf 1144039658738401380) (lf 15503532199) (lf 15503532199)) (node (lf 125907840311491) (lf 9372026965513663807564) (lf 125907840311491) (lf 125907840311491)) (node (lf 9003074085041039229092) (lf 7969732107153134878732) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3211553) (lf 1153022670414479392) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 548869) (lf 3195173) (lf 1044923081459990560) (lf 548869)) (node (lf 8486285992611741450374) (lf 126452763656294) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878448541828) (lf 8412697199984778100822) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 65427989127207) (lf 7010555458514021908492) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1006739467) (lf 3424599) (lf 8560262118987189125158) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 1135026964408254508) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 9372026979807314968678) (lf 114912724082829) (lf 114912724082829)) (node (lf 2056363) (lf 7010501416418004992014) (lf 2056363) (lf 2056363))) (node (node (lf 12013756563) (lf 3506559) (lf 999906882167013438) (lf 12013756563)) (node (lf 1482805) (lf 9371981913024715604014) (lf 1482805) (lf 1482805)) (node (lf 14698569923) (lf 84669039607834) (lf 14698569923) (lf 14698569923)) (node (lf 974965) (lf 7674674278363839266836) (lf 974965) (lf 974965))) (node (node (lf 2214780943) (lf 1035940073541779532) (lf 2214780943) (lf 2214780943)) (node (lf 34638576115739) (lf 9371909862027747311674) (lf 34638576115739) (lf 34638576115739)) (node (lf 9224371956382669815962) (lf 127550328954940) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 140754468946164) (lf 1044957169407819798) (lf 140754468946164) (lf 140754468946164)))) (node (node (node (lf 1335435) (lf 3457327) (lf 8560226086891635212320) (lf 1335435)) (node (lf 11879653541) (lf 16912416773) (lf 11879653541) (lf 11879653541)) (node (lf 15503909063) (lf 1144052858179534934) (lf 15503909063) (lf 15503909063)) (node (lf 66528037642343) (lf 7305793435686459179020) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 9887797121270128132100) (lf 3490145) (lf 999903582692556848) (lf 9887797121270128132100)) (node (lf 105015105872015) (lf 1080958476622889004) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040845521) (lf 1022424876948422668) (lf 16040845521) (lf 16040845521)) (node (lf 16980484301) (lf 140747018305550) (lf 16980484301) (lf 16980484301))) (node (node (lf 963853893275631750) (lf 138550008930348) (lf 140752388128836) (lf 963853893275631750)) (node (lf 101716973625493) (lf 8265060178308352278580) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713788950) (lf 1022424878290599968) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2023635) (lf 8560262109091584475156) (lf 2023635) (lf 2023635))) (node (node (lf 15100813465) (lf 138552827486294) (lf 15100813465) (lf 15100813465)) (node (lf 4228341807) (lf 1026922977675739194) (lf 4228341807) (lf 4228341807)) (node (lf 1843297) (lf 140752723673156) (lf 1843297) (lf 1843297)) (node (lf 141304359002337) (lf 855768595756974106) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 319495) (lf 3359035) (lf 1153018272636338212) (lf 319495)) (node (lf 11745452171) (lf 1135002775152082988) (lf 11745452171) (lf 11745452171)) (node (lf 15638012103) (lf 1135039062123348058) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404873) (lf 6124994650483552600078) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 2214731791) (lf 3359083) (lf 855785088431390776) (lf 2214731791)) (node (lf 11216124826914660876304) (lf 8412553062806469427246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 62127843418129) (lf 1022425976594284558) (lf 62127843418129) (lf 62127843418129)) (node (lf 1958119) (lf 1153040261392826382) (lf 1958119) (lf 1958119))) (node (node (lf 10805780629) (lf 981883683873701940) (lf 10805780629) (lf 10805780629)) (node (lf 12819259543) (lf 8412724202890844700724) (lf 12819259543) (lf 12819259543)) (node (lf 9076770979996205891734) (lf 1022435873675477028) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549813) (lf 7010483406417541988374) (lf 16980549813) (lf 16980549813))) (node (node (lf 1351717) (lf 1026943867054456839) (lf 1351717) (lf 1351717)) (node (lf 12819243169) (lf 8855401037858544992332) (lf 12819243169) (lf 12819243169)) (node (lf 1153045214564909264) (lf 127558584352872) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178761) (lf 738678303845810208) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1187975) (lf 3293509) (lf 999917875538624548) (lf 1187975)) (node (lf 97318390243469) (lf 8043699245025388494892) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698520779) (lf 9372026976508780085344) (lf 14698520779) (lf 14698520779)) (node (lf 811083) (lf 7231817309306648477710) (lf 811083) (lf 811083))) (node (node (lf 11879587985) (lf 3539315) (lf 882809985133166652) (lf 11879587985)) (node (lf 1466419) (lf 8855419035764380090414) (lf 1466419) (lf 1466419)) (node (lf 132505178579145) (lf 1022425976996937748) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507191877809) (lf 999887088138846228) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14698111115) (lf 1080966174076698682) (lf 14698111115) (lf 14698111115)) (node (lf 1405189058262892584) (lf 9372026952319524274228) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 123709622509769) (lf 140754334122032) (lf 123709622509769) (lf 123709622509769)) (node (lf 66528440295481) (lf 855766396733718550) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 6641602578041397330052) (lf 1035953267547095140) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14161584323) (lf 8486529206778466173004) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 6493974566855176880140) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227925) (lf 7969786161343779700768) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 286731) (lf 3326245) (lf 999903581618815008) (lf 286731)) (node (lf 3825541159) (lf 138553900974087) (lf 3825541159) (lf 3825541159)) (node (lf 12027664485213765386246) (lf 8855446079352376918102) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 108203214782563297027211302) (lf 999895883695128588) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403029131) (lf 3277145) (lf 828759092486406192) (lf 10403029131)) (node (lf 97318524510375) (lf 1008900882584829996) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323533) (lf 138554572210288) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194661) (lf 7969741115451901263886) (lf 7584194661) (lf 7584194661))) (node (node (lf 3556974613) (lf 810742499852582956) (lf 999917877283455038) (lf 3556974613)) (node (lf 33538661834789) (lf 138550143025198) (lf 33538661834789) (lf 33538661834789)) (node (lf 5973368901) (lf 138003608715290) (lf 5973368901) (lf 5973368901)) (node (lf 974899) (lf 882786895388966932) (lf 974899) (lf 974899))) (node (node (lf 4228079639) (lf 112159246712908) (lf 4228079639) (lf 4228079639)) (node (lf 94905178115550791936065562) (lf 8855419042361449857082) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 794701) (lf 1022424880303865918) (lf 794701) (lf 794701)) (node (lf 1720444884832141422) (lf 6789122479731647971354) (lf 1720444884832141422) (lf 1720444884832141422)))) (node (node (node (lf 1597603) (lf 3309873) (lf 1153040262600785952) (lf 1597603)) (node (lf 15637815465) (lf 139646433427461) (lf 15637815465) (lf 15637815465)) (node (lf 5436416071) (lf 1135030266030194778) (lf 5436416071) (lf 5436416071)) (node (lf 66528037642341) (lf 1153029266142167052) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 11611021453) (lf 3424613) (lf 8560172052492199690288) (lf 11611021453)) (node (lf 8781442908838841073806) (lf 1144008871808794668) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 14966939791) (lf 140752723214348) (lf 14966939791) (lf 14966939791)) (node (lf 1957999) (lf 1153025967741452302) (lf 1957999) (lf 1957999))) (node (node (lf 3825410071) (lf 1026916381478387758) (lf 1153040265150922822) (lf 3825410071)) (node (lf 828761849185206420) (lf 1135019268363616308) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 135804653084887) (lf 1022435873407041568) (lf 135804653084887) (lf 135804653084887)) (node (lf 1859795) (lf 5903651740395191353366) (lf 1859795) (lf 1859795))) (node (node (lf 15100813457) (lf 1026940570734198874) (lf 15100813457) (lf 15100813457)) (node (lf 1564859) (lf 1135033562417643578) (lf 1564859) (lf 1564859)) (node (lf 53332287299617) (lf 140754334302278) (lf 53332287299617) (lf 53332287299617)) (node (lf 141304224686305) (lf 7674701303260138422298) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1368199) (lf 3506491) (lf 855774093315112996) (lf 1368199)) (node (lf 1417261) (lf 8264952087519248678956) (lf 1417261) (lf 1417261)) (node (lf 14564335817) (lf 1144052858447970394) (lf 14564335817) (lf 14564335817)) (node (lf 1080992019110461640) (lf 7010438366023221690382) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 3288473613) (lf 3539307) (lf 140749836877880) (lf 3288473613)) (node (lf 132503030849705) (lf 1135009372356165678) (lf 132503030849705) (lf 132503030849705)) (node (lf 12396716473473078722576) (lf 1044959917650018318) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1958063) (lf 5903633724897170210836) (lf 1958063) (lf 1958063))) (node (node (lf 14563942553) (lf 1080962875541815348) (lf 14563942553) (lf 14563942553)) (node (lf 16577454231) (lf 9371954894725486215220) (lf 16577454231) (lf 16577454231)) (node (lf 6510288983) (lf 1022424878693253158) (lf 6510288983) (lf 6510288983)) (node (lf 8523817079) (lf 999887088273063958) (lf 8523817079) (lf 8523817079))) (node (node (lf 88253503491431971867082756) (lf 1035951068658057312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17248493745) (lf 8265123241897275113548) (lf 17248493745) (lf 17248493745)) (node (lf 9445746397715736690848) (lf 6493893502061884063756) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3293449) (lf 1153011675298037792) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1187973) (lf 3227975) (lf 6789194543922755797030) (lf 1187973)) (node (lf 792728653582860428) (lf 918828890037256236) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1663115) (lf 8855473108646722584676) (lf 1663115) (lf 1663115)) (node (lf 1958125) (lf 1153006176531857422) (lf 1958125) (lf 1958125))) (node (node (lf 1204243) (lf 3424633) (lf 140750239547452) (lf 1204243)) (node (lf 3959840803) (lf 8412724199592309817390) (lf 3959840803) (lf 3959840803)) (node (lf 132506252353737) (lf 1044959918052671508) (lf 132506252353737) (lf 132506252353737)) (node (lf 141303419347121) (lf 738671706776043540) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 10805797005) (lf 138550947823623) (lf 10805797005) (lf 10805797005)) (node (lf 1515701) (lf 7896125300132025040954) (lf 1515701) (lf 1515701)) (node (lf 123159866687640) (lf 1022424879901212728) (lf 123159866687640) (lf 123159866687640)) (node (lf 13872496543863466033208) (lf 7674701301061115166742) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 8412526040113757855876) (lf 125353252028516) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 8338874188302428700867) (lf 9371972922318135263308) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132901) (lf 999887087601975308) (lf 130307766132901) (lf 130307766132901)) (node (lf 3211543) (lf 828750296393383968) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3309863) (lf 7969876233336327274528) (lf 1138821)) (node (lf 7046766629) (lf 131950321795184) (lf 7046766629) (lf 7046766629)) (node (lf 118210990497987) (lf 8486529212276024311894) (lf 118210990497987) (lf 118210990497987)) (node (lf 9076870068535266394310) (lf 7231952416195958210572) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 11476787339) (lf 3473755) (lf 8560118009296671146032) (lf 11476787339)) (node (lf 97318524477583) (lf 8855464070661142249516) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707800064226900869260) (lf 16845135932) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693613) (lf 7969786151448175050766) (lf 7315693613) (lf 7315693613))) (node (node (lf 12147957909) (lf 963864884028997637) (lf 140752388079678) (lf 12147957909)) (node (lf 33538930286613) (lf 8264979113515059462196) (lf 33538930286613) (lf 33538930286613)) (node (lf 729109) (lf 1022408385615937568) (lf 729109) (lf 729109)) (node (lf 111830139851395718072385586) (lf 1044916484390223892) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1288063580436119566) (lf 1144026464464650316) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 1126004372998078618) (lf 8412724206189379584058) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140202833862875) (lf 138003609010238) (lf 140202833862875) (lf 140202833862875)) (node (lf 14093884496544902529086) (lf 7674566195271317061658) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 303109) (lf 3473717) (lf 7969741127546529169444) (lf 303109)) (node (lf 3959791659) (lf 139654889193477) (lf 3959791659) (lf 3959791659)) (node (lf 5973286981) (lf 1026940569861783642) (lf 5973286981) (lf 5973286981)) (node (lf 66527500738601) (lf 999917873928011788) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1171471) (lf 3359079) (lf 7969930285327948841008) (lf 1171471)) (node (lf 1450033) (lf 8412526041208705155118) (lf 1450033) (lf 1450033)) (node (lf 1071978771065159878) (lf 1022405085873045518) (lf 1071978771065159878) (lf 1071978771065159878)) (node (lf 8523735143) (lf 1153029266276384782) (lf 8523735143) (lf 8523735143))) (node (node (lf 5972893717) (lf 95665565057031) (lf 1153040265822011472) (lf 5972893717)) (node (lf 1098977826827436180) (lf 1135024765921837108) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122609976631447) (lf 140752723378208) (lf 122609976631447) (lf 122609976631447)) (node (lf 2007157) (lf 7231817313704694988822) (lf 2007157) (lf 2007157))) (node (node (lf 3422871587) (lf 119855828107354) (lf 3422871587) (lf 3422871587)) (node (lf 2089151) (lf 9372026955618059157562) (lf 2089151) (lf 2089151)) (node (lf 123710025179297) (lf 140752723771472) (lf 123710025179297) (lf 123710025179297)) (node (lf 1157564759124345056) (lf 1153035864151556122) (lf 1157564759124345056) (lf 1157564759124345056)))) (node (node (node (lf 335877) (lf 3244349) (lf 140748494700580) (lf 335877)) (node (lf 33538393350157) (lf 1135006073687015468) (lf 33538393350157) (lf 33538393350157)) (node (lf 1663051) (lf 1135032465456136288) (lf 1663051) (lf 1663051)) (node (lf 1080992019110232232) (lf 7969669057857863204878) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 5436219409) (lf 3441009) (lf 7969885253729721565240) (lf 5436219409)) (node (lf 11879686313) (lf 8486421103894734667822) (lf 11879686313) (lf 11879686313)) (node (lf 16174948557) (lf 1022405086275698708) (lf 16174948557) (lf 16174948557)) (node (lf 13577312605488510992432) (lf 6051252713483388846100) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 3959644179) (lf 138550545121285) (lf 3959644179) (lf 3959644179)) (node (lf 1107989974287270038) (lf 1135032462503346228) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 66526426882073) (lf 140754334040102) (lf 66526426882073) (lf 66526426882073)) (node (lf 8523800663) (lf 1153011674626949142) (lf 8523800663) (lf 8523800663))) (node (node (lf 99517145063587) (lf 123154228772960) (lf 99517145063587) (lf 99517145063587)) (node (lf 140750240546992) (lf 981896877006602316) (lf 140750240546992) (lf 140750240546992)) (node (lf 811075) (lf 6493920523659648335884) (lf 811075) (lf 811075)) (node (lf 3244301) (lf 7969741125347505913888) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1253521) (lf 3244369) (lf 8560118003799113007142) (lf 1253521)) (node (lf 1062944631225090188) (lf 963864886311043116) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 44535388921925) (lf 1080989262948466788) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941675) (lf 720654009731645454) (lf 1941675) (lf 1941675))) (node (node (lf 3422773267) (lf 3187075) (lf 140750776483900) (lf 3422773267)) (node (lf 12550840499) (lf 9371954891426951331886) (lf 12550840499) (lf 12550840499)) (node (lf 712787) (lf 1022418280549646358) (lf 712787) (lf 712787)) (node (lf 132506789224625) (lf 8560027921910960783380) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 87971266199692) (lf 981896878013235276) (lf 87971266199692) (lf 87971266199692)) (node (lf 1515673) (lf 8486421110491804434490) (lf 1515673) (lf 1515673)) (node (lf 1794139) (lf 104460248924220) (lf 1794139) (lf 1794139)) (node (lf 1007707) (lf 999906879482658838) (lf 1007707) (lf 1007707))) (node (node (lf 10847144904496058220550) (lf 138553766739975) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 6778626117) (lf 9371981929517390020684) (lf 6778626117) (lf 6778626117)) (node (lf 134706081079461) (lf 738667308729532428) (lf 134706081079461) (lf 134706081079461)) (node (lf 3326231) (lf 7969822190140798730272) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 1204359) (lf 3457325) (lf 7674737335355692335136) (lf 1204359)) (node (lf 11342766245) (lf 138554572144647) (lf 11342766245) (lf 11342766245)) (node (lf 127008023060679) (lf 1080981566367072342) (lf 127008023060679) (lf 127008023060679)) (node (lf 1908841) (lf 855760899175579660) (lf 1908841) (lf 1908841))) (node (node (lf 1155085) (lf 3318163) (lf 972874282441343024) (lf 1155085)) (node (lf 131403519221903) (lf 8855473077860397006892) (lf 131403519221903) (lf 131403519221903)) (node (lf 14966989003) (lf 1022405085738827788) (lf 14966989003) (lf 14966989003)) (node (lf 16175177901) (lf 1153022669206519822) (lf 16175177901) (lf 16175177901))) (node (node (lf 5838659603) (lf 94566926450732) (lf 8560226106682844512324) (lf 5838659603)) (node (lf 93091568025196665124454420) (lf 1135009372758818868) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1761367) (lf 87967574491168) (lf 1761367) (lf 1761367)) (node (lf 2007251) (lf 7674728321559367811092) (lf 2007251) (lf 2007251))) (node (node (lf 6509830169) (lf 1080981567373705302) (lf 6509830169) (lf 6509830169)) (node (lf 33539064504365) (lf 1135030263882711098) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967070935) (lf 1022431477776384068) (lf 14967070935) (lf 14967070935)) (node (lf 9445881521099734106334) (lf 1153011674895384602) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1351813) (lf 3227961) (lf 7010555471708161441828) (lf 1351813)) (node (lf 12550774955) (lf 6641611587432091074604) (lf 12550774955) (lf 12550774955)) (node (lf 7047159881) (lf 1035947769116541018) (lf 7047159881) (lf 7047159881)) (node (lf 108807751456828358694338600) (lf 999880490666328078) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11745239183) (lf 3178857) (lf 999917876343930928) (lf 11745239183)) (node (lf 62125695672337) (lf 7527109347266800336942) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071978771065127054) (lf 1022418280012775438) (lf 1071978771065127054) (lf 1071978771065127054)) (node (lf 17114734831) (lf 8560226076996030562318) (lf 17114734831) (lf 17114734831))) (node (node (lf 10268893333) (lf 837768495663366196) (lf 1044957173837004888) (lf 10268893333)) (node (lf 12819308695) (lf 8855419039062914973748) (lf 12819308695) (lf 12819308695)) (node (lf 135804116066455) (lf 90166597746724) (lf 135804116066455) (lf 135804116066455)) (node (lf 958565) (lf 1153006177068728342) (lf 958565) (lf 958565))) (node (node (lf 12013838499) (lf 138553095938138) (lf 12013838499) (lf 12013838499)) (node (lf 17114325167) (lf 8043744298613848326220) (lf 17114325167) (lf 17114325167)) (node (lf 141302345441489) (lf 1044959922616074328) (lf 141302345441489) (lf 141302345441489)) (node (lf 3293443) (lf 140752387784730) (lf 3293443) (lf 3293443)))) (node (node (node (lf 335897) (lf 3547567) (lf 1153025969217847332) (lf 335897)) (node (lf 90673421238057828838834188) (lf 8855274919476792344620) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 6107521091) (lf 1135033564967780448) (lf 6107521091) (lf 6107521091)) (node (lf 892971) (lf 5903651735997144842254) (lf 892971) (lf 892971))) (node (node (lf 14026940559) (lf 3391859) (lf 8560262128882793775160) (lf 14026940559)) (node (lf 132503030833297) (lf 963865985822670894) (lf 132503030833297) (lf 132503030833297)) (node (lf 16175079633) (lf 81370504724500) (lf 16175079633) (lf 16175079633)) (node (lf 132507192074449) (lf 7010483405318030360596) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 50031738707979) (lf 1144013269854748679) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515577) (lf 1135033562014990388) (lf 1515577) (lf 1515577)) (node (lf 8120901657) (lf 1022431476434206768) (lf 8120901657) (lf 8120901657)) (node (lf 2089207) (lf 1153018271696814102) (lf 2089207) (lf 2089207))) (node (node (lf 99517413531813) (lf 138553498271751) (lf 99517413531813) (lf 99517413531813)) (node (lf 140749837828256) (lf 8855446073854818779212) (lf 140749837828256) (lf 140749837828256)) (node (lf 1859779) (lf 6051207673089068548108) (lf 1859779) (lf 1859779)) (node (lf 3162383) (lf 792721499374354464) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1646745) (lf 3424597) (lf 7969876236634862157862) (lf 1646745)) (node (lf 34637904994343) (lf 8412697176895033917484) (lf 34637904994343) (lf 34637904994343)) (node (lf 5436448837) (lf 1144039658134372452) (lf 5436448837) (lf 5436448837)) (node (lf 1958059) (lf 7969714093854136991758) (lf 1958059) (lf 1958059))) (node (node (lf 14161191059) (lf 3383707) (lf 1044953867785797692) (lf 14161191059)) (node (lf 1466531) (lf 1135032462100693038) (lf 1466531) (lf 1466531)) (node (lf 6107586627) (lf 1044959918186889238) (lf 6107586627) (lf 6107586627)) (node (lf 8892402629997261095088) (lf 792714902304587796) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10738630796) (lf 1026932874287022156) (lf 10738630796) (lf 10738630796)) (node (lf 34638710399027) (lf 9371864826031473524794) (lf 34638710399027) (lf 34638710399027)) (node (lf 1126021967331868874) (lf 114355853721660) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 2056411) (lf 1153035863883120662) (lf 2056411) (lf 2056411))) (node (node (lf 11745419427) (lf 1080990361923141637) (lf 11745419427) (lf 11745419427)) (node (lf 125907840344261) (lf 138552156291148) (lf 125907840344261) (lf 125907840344261)) (node (lf 8707908163813707907236) (lf 999889286625263628) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3244321) (lf 855771894291857440) (lf 3244321) (lf 3244321)))))) (node (node (node (node (node (lf 155655) (lf 3227941) (lf 140748226265120) (lf 155655)) (node (lf 1384489) (lf 126452897874022) (lf 1384489) (lf 1384489)) (node (lf 1026932878649892996) (lf 981902374564741206) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 57731273252903) (lf 7231916387398939181068) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812045835) (lf 3473751) (lf 1153040263003439142) (lf 1812045835)) (node (lf 91277957943850287122169870) (lf 9371927868729675431980) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 138553901121638) (lf 112713566560397) (lf 112713566560397)) (node (lf 1663147) (lf 7969732108252646506510) (lf 1663147) (lf 1663147))) (node (node (lf 14161240211) (lf 3539327) (lf 7969930293024530235454) (lf 14161240211)) (node (lf 33538930286643) (lf 1080959576134516782) (lf 33538930286643) (lf 33538930286643)) (node (lf 14698569875) (lf 1022424877887946778) (lf 14698569875) (lf 14698569875)) (node (lf 958515) (lf 8560117993903508357140) (lf 958515) (lf 958515))) (node (node (lf 4228128791) (lf 1080976069681348684) (lf 4228128791) (lf 4228128791)) (node (lf 94905178124558541550665770) (lf 8265123232001670463546) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794715) (lf 127558583386172) (lf 794715) (lf 794715)) (node (lf 140754468946156) (lf 140752387751958) (lf 140754468946156) (lf 140754468946156)))) (node (node (node (lf 1597579) (lf 3178801) (lf 1153035864554209312) (lf 1597579)) (node (lf 12416524453) (lf 16912523384) (lf 12416524453) (lf 12416524453)) (node (lf 8486466154191170060422) (lf 8412724223781565628506) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 62129454243913) (lf 7969876222341210996748) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 9887797121270329483268) (lf 3514795) (lf 1153025970023153712) (lf 9887797121270329483268)) (node (lf 131404458745999) (lf 1135039059036340268) (lf 131404458745999) (lf 131404458745999)) (node (lf 14966988943) (lf 1022431474018287628) (lf 14966988943) (lf 14966988943)) (node (lf 16980484269) (lf 7674701296663068655630) (lf 16980484269) (lf 16980484269))) (node (node (lf 1253401) (lf 1144008872278605868) (lf 1153049061109858372) (lf 1253401)) (node (lf 134702591025317) (lf 8412634130898297126964) (lf 134702591025317) (lf 134702591025317)) (node (lf 122610110882003) (lf 1022425977802244128) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023603) (lf 1153040261795479572) (lf 2023603) (lf 2023603))) (node (node (lf 1319057) (lf 138552827502678) (lf 1319057) (lf 1319057)) (node (lf 69823216705583) (lf 1135032462905999418) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510288977) (lf 1022435875957178438) (lf 6510288977) (lf 6510288977)) (node (lf 17249067261) (lf 936833390257602586) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 581639) (lf 3391803) (lf 7010591500505180471332) (lf 581639)) (node (lf 12550758563) (lf 6862999537914772619308) (lf 12550758563) (lf 12550758563)) (node (lf 14027399365) (lf 9372026973210245202010) (lf 14027399365) (lf 14027399365)) (node (lf 132506789404841) (lf 6493929531958414721038) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 3288473615) (lf 3391851) (lf 936849882932019256) (lf 3288473615)) (node (lf 11879702701) (lf 8486340039101441851438) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192777) (lf 1022431474152505358) (lf 62128917192777) (lf 62128917192777)) (node (lf 16040911023) (lf 1044957168870948878) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416393365) (lf 1008905279020367879) (lf 12416393365) (lf 12416393365)) (node (lf 12013854871) (lf 8855446060660679245876) (lf 12013854871) (lf 12013854871)) (node (lf 9076798002144061472918) (lf 1044959919126413348) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16443547829) (lf 7231844335302459260950) (lf 16443547829) (lf 16443547829))) (node (node (lf 55528357404707) (lf 1026943869403299936) (lf 55528357404707) (lf 55528357404707)) (node (lf 17248542897) (lf 963882478497087564) (lf 17248542897) (lf 17248542897)) (node (lf 1013431976446263456) (lf 17181925598) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211529) (lf 7010501426313609642016) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1253511) (lf 3342661) (lf 1153040262869221412) (lf 1253511)) (node (lf 130304007577765) (lf 8265060173910305767468) (lf 130304007577765) (lf 130304007577765)) (node (lf 13758980235) (lf 138553498468448) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 7674539167076483022862) (lf 811051) (lf 811051))) (node (node (lf 14027071633) (lf 3252619) (lf 972881979022753852) (lf 14027071633)) (node (lf 3959857203) (lf 981880384332185646) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353741) (lf 1022431474555158548) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507057856721) (lf 8560009907512451268628) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14698373275) (lf 102263507845178) (lf 14698373275) (lf 14698373275)) (node (lf 11511308765289616048152) (lf 138550545678388) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 123709622509721) (lf 101161714024504) (lf 123709622509721) (lf 123709622509721)) (node (lf 66527500640313) (lf 972859988790181910) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 8412490009117514285188) (lf 1035953267681312868) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624729795) (lf 8855464088253328293964) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076773038304280612) (lf 720652910220017676) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3277077) (lf 999895885037305888) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 286739) (lf 3162407) (lf 8560145022098342395936) (lf 286739)) (node (lf 7046766631) (lf 138553901244518) (lf 7046766631) (lf 7046766631)) (node (lf 12027736542807803314182) (lf 1008923972329013334) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407277777063) (lf 8560081960708442816524) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11476770955) (lf 3342681) (lf 7010591507102250238000) (lf 11476770955)) (node (lf 105015240155307) (lf 1135030262943186988) (lf 105015240155307) (lf 105015240155307)) (node (lf 130305886822541) (lf 1144046255204139120) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194637) (lf 1153012773601722382) (lf 7584194637) (lf 7584194637))) (node (node (lf 10182836929063844724740) (lf 810742499986800684) (lf 8560262132181328658494) (lf 10182836929063844724740)) (node (lf 33538661834773) (lf 1144009971320422446) (lf 33538661834773) (lf 33538661834773)) (node (lf 680005) (lf 1044959918455324698) (lf 680005) (lf 680005)) (node (lf 811091) (lf 936830091722719252) (lf 811091) (lf 811091))) (node (node (lf 4228079631) (lf 138552156397644) (lf 4228079631) (lf 4228079631)) (node (lf 94905178124557991190806554) (lf 981886981401952314) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 191321466421324) (lf 1022431477373730878) (lf 191321466421324) (lf 191321466421324)) (node (lf 14093884496544902529086) (lf 720660606801412122) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 7158066364012550996100) (lf 3162419) (lf 1044957170078908448) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 139646903238776) (lf 15637881001) (lf 15637881001)) (node (lf 5973286983) (lf 9371954915616207143002) (lf 5973286983) (lf 5973286983)) (node (lf 62129454227529) (lf 7969885229540465754124) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 13758505101) (lf 3457381) (lf 1153029268558086192) (lf 13758505101)) (node (lf 8781505959783715651726) (lf 1144052855360962604) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040845511) (lf 140754333827084) (lf 16040845511) (lf 16040845511)) (node (lf 7584211047) (lf 7305793436785970806798) (lf 7584211047) (lf 7584211047))) (node (node (lf 5972893719) (lf 1080959577006932014) (lf 140752388145222) (lf 5972893719)) (node (lf 1098979476296319140) (lf 9371864822732938641460) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122610110881943) (lf 124809469231136) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859763) (lf 6493947550754970746902) (lf 1859763) (lf 1859763))) (node (node (lf 1335331) (lf 1026940570868416602) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 9371981919621785370682) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401054597152) (lf 1022435876628267088) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 17249050865) (lf 7969849208440028119066) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1630343) (lf 3522875) (lf 882795691481989156) (lf 1630343)) (node (lf 33538124898341) (lf 8412526040109193527340) (lf 33538124898341) (lf 33538124898341)) (node (lf 15638077641) (lf 8486529217773582450784) (lf 15638077641) (lf 15638077641)) (node (lf 1080992019110461608) (lf 7231799294908138962958) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 5435957261) (lf 3285391) (lf 1153025970560024632) (lf 5435957261)) (node (lf 11879702673) (lf 9371783754641110941742) (lf 11879702673) (lf 11879702673)) (node (lf 101553901350691461164236816) (lf 140752723230734) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1974385) (lf 6789077440436839301140) (lf 1974385) (lf 1974385))) (node (node (lf 14564139161) (lf 98964972961844) (lf 14564139161) (lf 14564139161)) (node (lf 16577257623) (lf 8486529193584326639668) (lf 16577257623) (lf 16577257623)) (node (lf 8120901719) (lf 1022431475763118118) (lf 8120901719) (lf 8120901719)) (node (lf 8121147495) (lf 1153009475603660822) (lf 8121147495) (lf 8121147495))) (node (node (lf 88255274378863047984037892) (lf 1080987063388209157) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 17248493729) (lf 8412697194487219961932) (lf 17248493729) (lf 17248493729)) (node (lf 1153045214162190496) (lf 7674485122781442850828) (lf 1153045214162190496) (lf 1153045214162190496)) (node (lf 3326217) (lf 6494001599448057430048) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1253509) (lf 3260743) (lf 8560081975002093977638) (lf 1253509)) (node (lf 1062946280693907620) (lf 1135019267826745388) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698504387) (lf 1035953266674679908) (lf 14698504387) (lf 14698504387)) (node (lf 1941731) (lf 6125039686479826386958) (lf 1941731) (lf 1941731))) (node (node (lf 1543675923) (lf 3449251) (lf 972885277557686332) (lf 1543675923)) (node (lf 3959840787) (lf 8855446057362144362542) (lf 3959840787) (lf 3959840787)) (node (lf 132506252353681) (lf 140754333892628) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507057660081) (lf 7010501419716539875348) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10403094669) (lf 138550948454458) (lf 10403094669) (lf 10403094669)) (node (lf 12416622761) (lf 8043699252721969889338) (lf 12416622761) (lf 12416622761)) (node (lf 119311374549144) (lf 1044959920468590648) (lf 119311374549144) (lf 119311374549144)) (node (lf 113643491687329514818043960) (lf 7969849206241004863510) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1368103) (lf 125352379449351) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 8855473095452583051340) (lf 1613893) (lf 1613893)) (node (lf 134705812644037) (lf 8560009903114404757516) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227927) (lf 7010591498306157215776) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3326247) (lf 999906880153747488) (lf 1204357)) (node (lf 3825606697) (lf 131950456012912) (lf 3825606697) (lf 3825606697)) (node (lf 127007083520195) (lf 8855464093750886432854) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394278) (lf 7674674273965792755724) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 13624270987) (lf 3490139) (lf 1153022671488221232) (lf 13624270987)) (node (lf 131403519221927) (lf 1026915281094344748) (lf 131403519221927) (lf 131403519221927)) (node (lf 1062963875027697804) (lf 1022395190134030348) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175177957) (lf 1153018271159943182) (lf 16175177957) (lf 16175177957))) (node (node (lf 810731505810817156) (lf 1026915281966759980) (lf 7674737355146901635140) (lf 810731505810817156)) (node (lf 31339638464533) (lf 8486340042399976734772) (lf 31339638464533) (lf 31339638464533)) (node (lf 5973254165) (lf 1022413883174158368) (lf 5973254165) (lf 5973254165)) (node (lf 2023669) (lf 140747420958740) (lf 2023669) (lf 2023669))) (node (node (lf 1288063580436086798) (lf 1144026463994478599) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 1126004372998013082) (lf 8486511182484352008250) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15101321431) (lf 1044959920871243838) (lf 15101321431) (lf 15101321431)) (node (lf 141304358953183) (lf 7969714100451206758426) (lf 141304358953183) (lf 141304358953183)))) (node (node (node (lf 565253) (lf 3522869) (lf 1153012775078117412) (lf 565253)) (node (lf 3959808043) (lf 139654889250942) (lf 3959808043) (lf 3959808043)) (node (lf 7047028805) (lf 1135032465053483098) (lf 7047028805) (lf 7047028805)) (node (lf 66528037642313) (lf 1153040261258608652) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 3154255887) (lf 3408231) (lf 999913478297354288) (lf 3154255887)) (node (lf 62125695688749) (lf 810743598491795502) (lf 62125695688749) (lf 62125695688749)) (node (lf 999913480043151502) (lf 1022407284896333838) (lf 999913480043151502) (lf 999913480043151502)) (node (lf 7449927727) (lf 8560181040999756775438) (lf 7449927727) (lf 7449927727))) (node (node (lf 3825475609) (lf 138550143131694) (lf 1044957173300133968) (lf 3825475609)) (node (lf 1098979476296204436) (lf 8265123228703135580212) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 118211661586583) (lf 140754333990944) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121131109) (lf 7674539171474529533974) (lf 8121131109) (lf 8121131109))) (node (node (lf 87650737709102135901454371) (lf 138553095569413) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 17114325167) (lf 138550948331578) (lf 17114325167) (lf 17114325167)) (node (lf 141302345490641) (lf 140754334384208) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162371) (lf 999917874867535898) (lf 3162371) (lf 3162371)))) (node (node (node (lf 204817) (lf 3277117) (lf 7969849213937586257956) (lf 204817)) (node (lf 33538124849165) (lf 9371756731943835041836) (lf 33538124849165) (lf 33538124849165)) (node (lf 5167996995) (lf 9371972933313251541088) (lf 5167996995) (lf 5167996995)) (node (lf 1080992018976014504) (lf 999881590177972238) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 9731956877) (lf 3457393) (lf 999913478834225208) (lf 9731956877)) (node (lf 132503030833321) (lf 8855355985369596788782) (lf 132503030833321) (lf 132503030833321)) (node (lf 14027432081) (lf 1022407285298987028) (lf 14027432081) (lf 14027432081)) (node (lf 13577312605488510795824) (lf 6493974571253223391252) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3959644171) (lf 138550545784884) (lf 3959644171) (lf 3959644171)) (node (lf 1107986675349635222) (lf 9371972909123995729972) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 6510288969) (lf 96763667513392) (lf 6510288969) (lf 6510288969)) (node (lf 7986798679) (lf 7969741119849947774998) (lf 7986798679) (lf 7986798679))) (node (node (lf 99517413499043) (lf 123154362990688) (lf 99517413499043) (lf 99517413499043)) (node (lf 140750240546976) (lf 1135026966555738188) (lf 140750240546976) (lf 140750240546976)) (node (lf 811043) (lf 6789068428839538032652) (lf 811043) (lf 811043)) (node (lf 3260685) (lf 8560036935707285307424) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1384593) (lf 3260753) (lf 1153022670817132582) (lf 1384593)) (node (lf 1062946280693858444) (lf 1135024765384966188) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 5436448843) (lf 1135039062794436708) (lf 5436448843) (lf 5436448843)) (node (lf 1958115) (lf 7010483402019495477262) (lf 1958115) (lf 1958115))) (node (node (lf 10134659219) (lf 3219847) (lf 972891874627551292) (lf 10134659219)) (node (lf 12148170915) (lf 8486529190285791756334) (lf 12148170915) (lf 12148170915)) (node (lf 745555) (lf 82470016352278) (lf 745555) (lf 745555)) (node (lf 141303419117745) (lf 1153011674492731412) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10738679956) (lf 1008918475643289676) (lf 10738679956) (lf 10738679956)) (node (lf 12416622761) (lf 8855355991966666555450) (lf 12416622761) (lf 12416622761)) (node (lf 12765696388194831515674) (lf 107758783856700) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1007675) (lf 1153029266813255702) (lf 1007675) (lf 1007675))) (node (node (lf 10847144907794660253702) (lf 138553767026788) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 97926681079912863791333380) (lf 1080976068808933452) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 134705543946405) (lf 7010501415318493364236) (lf 134705543946405) (lf 134705543946405)) (node (lf 3490079) (lf 999900283083882528) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3522861) (lf 1153030366995988512) (lf 1335431)) (node (lf 11879653543) (lf 138554572333168) (lf 11879653543) (lf 11879653543)) (node (lf 14430036163) (lf 1135039061854912598) (lf 14430036163) (lf 14430036163)) (node (lf 62129454243941) (lf 972854491232043020) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 9887652990688889487364) (lf 3375457) (lf 1044931877553012784) (lf 9887652990688889487364)) (node (lf 105015105904807) (lf 1035922480349102124) (lf 105015105904807) (lf 105015105904807)) (node (lf 14027415695) (lf 1022413881831981068) (lf 14027415695) (lf 14027415695)) (node (lf 16980484325) (lf 855761998687207438) (lf 16980484325) (lf 16980484325))) (node (node (lf 10256777027746147745798) (lf 138550008184837) (lf 1153035866970128452) (lf 10256777027746147745798)) (node (lf 101716973740197) (lf 9371783757939645825076) (lf 101716973740197) (lf 101716973740197)) (node (lf 48934106587207) (lf 124805307662368) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007219) (lf 8560172037099036901396) (lf 2007219) (lf 2007219))) (node (node (lf 6509830161) (lf 117655797940229) (lf 6509830161) (lf 6509830161)) (node (lf 173726931304492) (lf 9371954898024021098554) (lf 173726931304492) (lf 173726931304492)) (node (lf 17114587355) (lf 1022435875822960708) (lf 17114587355) (lf 17114587355)) (node (lf 9445881521099734106302) (lf 1153012774407028762) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1613957) (lf 3277113) (lf 7969786163542802956324) (lf 1613957)) (node (lf 11611234443) (lf 6862972516317008347180) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 1135033564565127258) (lf 13490512069) (lf 13490512069)) (node (lf 108807751488355205487591464) (lf 1153002877996924942) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 783705509597364358) (lf 3260777) (lf 1153040263674527792) (lf 783705509597364358)) (node (lf 11215841098488869093392) (lf 7896044228741662457902) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1071978770662473870) (lf 78071969841166) (lf 1071978770662473870) (lf 1071978770662473870)) (node (lf 1974511) (lf 1153035863346249742) (lf 1974511) (lf 1974511))) (node (node (lf 10805780631) (lf 918833288956182580) (lf 140752388292696) (lf 10805780631)) (node (lf 12416508055) (lf 981883682867068980) (lf 12416508055) (lf 12416508055)) (node (lf 9076798002144061571270) (lf 124805576097828) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7852564533) (lf 6493974572352735019030) (lf 7852564533) (lf 7852564533))) (node (node (lf 11476983971) (lf 1144034161180262490) (lf 11476983971) (lf 11476983971)) (node (lf 12819308721) (lf 8265105227498765598796) (lf 12819308721) (lf 12819308721)) (node (lf 123709622460577) (lf 140751984681048) (lf 123709622460577) (lf 123709622460577)) (node (lf 3416479) (lf 1153049058291286042) (lf 3416479) (lf 3416479)))) (node (node (node (lf 598041) (lf 3178821) (lf 8560172045895129923620) (lf 598041)) (node (lf 97318390292645) (lf 1135009372221947948) (lf 97318390292645) (lf 97318390292645)) (node (lf 6107521035) (lf 9371981940512506298464) (lf 6107521035) (lf 6107521035)) (node (lf 909411) (lf 6493947546356924235790) (lf 909411) (lf 909411))) (node (node (lf 10805715085) (lf 3424627) (lf 1153040264211398712) (lf 10805715085)) (node (lf 16174686377) (lf 1135024765519183918) (lf 16174686377) (lf 16174686377)) (node (lf 15101206673) (lf 124804502355988) (lf 15101206673) (lf 15101206673)) (node (lf 132507192074417) (lf 7231844334202947633172) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 12550627475) (lf 918836587625283642) (lf 12550627475) (lf 12550627475)) (node (lf 66524279119913) (lf 9371981916323250487348) (lf 66524279119913) (lf 66524279119913)) (node (lf 66526963769417) (lf 1022435874480783408) (lf 66526963769417) (lf 66526963769417)) (node (lf 16577781975) (lf 7969822184643240591382) (lf 16577781975) (lf 16577781975))) (node (node (lf 125905692598437) (lf 138553498591328) (lf 125905692598437) (lf 125905692598437)) (node (lf 4765294659) (lf 1008918474770874444) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 7674521151578461880332) (lf 1859747) (lf 1859747)) (node (lf 3244303) (lf 7010555469509138186272) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1646761) (lf 3490133) (lf 7969885243834116915238) (lf 1646761)) (node (lf 26941189316623) (lf 8486484153190006341676) (lf 26941189316623) (lf 26941189316623)) (node (lf 44535388872717) (lf 1144052859119059044) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859787) (lf 999887087736193038) (lf 1859787) (lf 1859787))) (node (node (lf 10403111059) (lf 3408255) (lf 140751984590908) (lf 10403111059)) (node (lf 1466515) (lf 9371972905825460846638) (lf 1466515) (lf 1466515)) (node (lf 14698602707) (lf 140754333909014) (lf 14698602707) (lf 14698602707)) (node (lf 9445818464107209818288) (lf 7231916391796985692180) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 2214813719) (lf 1035940071326973957) (lf 2214813719) (lf 2214813719)) (node (lf 34638710399003) (lf 8265105217603160948794) (lf 34638710399003) (lf 34638710399003)) (node (lf 1126021967331868826) (lf 124808529051708) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 2056379) (lf 999917874599100438) (lf 2056379) (lf 2056379))) (node (node (lf 127005338427555) (lf 1080990363332509798) (lf 127005338427555) (lf 127005338427555)) (node (lf 918844288368394372) (lf 1144026463994839116) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9003056068993060733092) (lf 1153011673955860492) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3277089) (lf 936836688792485920) (lf 3277089) (lf 3277089)))))))
set_option maxRecDepth 524288 in
private def p36092 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a242838505047e480611d802e86070c0c18091de9193213c42e88988f271dec3ac86c30f3d151e3c98b1b0a8e2da490f86750ce219b41d8839387261e7a442c8ef11091e4e5b386a516561e4c59f88c90b2616345a448c98f262cfc5b386a516561a7c5a9921f0ce619c44a783f50afa141420291248f272d9c3528b2b0f264804599859711914806345877716ce1a645b0869f16a617443538a53046a1a94595845924562da43c9859b119316245a4479396ce1a9459584590d4e294c11a869f16a6174434c8b610eee487c34586710cda1e4c30f8b5b11922ccc9158b690eb21e72464cb670d322d8434f8b530f26187c5ad861d0cde19b43af92228f272d9c3528b2b08b21a9c52982350d3e2d4c2e8869916c21ddc90f868b0ce219b49148b3324022da4358866b119223644818792a4532d9c3528b2b08b21a9c52982350d3e2d4c2e8869916c21ddc345922b24522da2915c6b10eaa2312914cb670d321a7c90f86710cda1e743ac864d2285489e0748080a44b217442751dd858e0aba45dc8d911751e4e2a38b1b0ee61e343c991cb074e2d6c8ee8ab6a447109430a52218eaa1e3290fcb670d4a2cac2c6921ea4331b5415a82aaa42f059c8fe51dd8eaa47cc59951cb8ea61ad43c64c6d8cfe1cb42c148c788d61a223dfc77f04860bec8ee45478a8e2adc121877f18da151c8e547838d321ebc3c14547a432151c5b3922107561ae43b99217118e1efc47f8792a4431dfc5b387870b0e487e3d88b48a43348645b3521d88c2124290dc44b010148661d69166a42f1a2c35286a70d3e2cac5298b5308b208cc2e8866aa3c31dfc8a3839922920c0418191e0a2d31dfc3c287870e3e45a23e5c7cb00c5451e3bf8687048e09248a352158ffa20f6473883c90832274420521389f21492908c6110ca5483e34d86f887271c9c1c9520d8d621e32905c6c10dfd4826464866aa40f1a74902c46b23d5480e3c2871d0af948063ad879ca3ff145488651fd8efe090c1d78396a3f71ec45b351f989a6171a8fbc6a9016209ca8fac7730f2547ce2129144a2cf1dfc8b351f18d7a1e82452c3ad0efe0bec1ca47c18f8222928f7c54d0a4947b61ae856d856a0f4a2b4c56900fa15b22a3c167167d15062a387250a8147ae35f8688a3d311b4234802e8f1f1dcc3a986b50f1d18362e9860ca3cf176c36284250ebe186a8e8c46123a147962ed85df040923168a7878c8f871f0c462866a912f1f0444b51e391f222428f0c47108de00ba8efc46708c600ba8eec3af0725476e30f860aa3b322e448051d78bba177c01751d58d4a1e1a8e9d14b11a1208634891c70daa208447e88d0a3a31aa48c751cf8d6247363b9878ea3970ebc55b51bf85f646fa45cc8ef1171472611b8284a38f08cc15b8284a38b24043c651c38cfa19e41c9514da29a19aa443c8bb11b2221a8e0c795236a0a128dfc67d0cf20eb41c951bd85b609ba8ddc0b104e946e627a85228f1b1dcc3c6482591b220928dbc773046e0e9c1458795236b209446c8902a36703dc08b51b186d246be031883f0f97233c3e551ad85fe1ccc08183548c1f0134307829704090cde01e821d037207a2196c32d0e3e0cda07dc0fd01f61cca02ac05900aa021c04f51ab85ea0e4a8d4c7630249469e1798354a28b1d848a251a58a4e14b439951a3a3463f6c10d8fe8a347085c10c8ff8a343041c2bc8508a33f00ec0a380808c27176c3098688a33b06e40f381e50e8e0cc28cdc1b903cd46660268239047608128cbc21f043a09ba14fc29f072246560df824aa32712ac8c8842709420f842485191887e1104248518f8efe08f4344518d8d8a1184344518b809a08840405189842e0d8a000c00d0002084c0e651878af61a228c2c4650d11460e02784450101460681986d1204d45fe1e183bf1fd545f61e183cd1fbd45ee22786f10ca945e61e083cb079e429a402c8f7100921a647a886889c7138c04051778d960edc3cf51758ef21a7c3a18782a2e7113c040517191be23bc4244fa58efa164c7d2516f89ea1534291516d8d9a12fa422c8fd108945ae353827291f7174439f869511f545a633a83928bf317642fc5167872a0e5c38f86750f1145963b18732a2c71df42328582a2c31de435284650f121c742c1450f8a1e32028afc159071d45768a5889ea2b7068c0ee8080a2a31df427f859d1f4b11ac2be4c858efa13fc2ce846b0b0931b617d8392987723fc423c8f9108d143e39c850f1752320c3bc85a5075a0bec1ca915102ce30ea47dc1cb0bd5143e642874d0ee60ea43c888ff0f7e211c64187790a1e23ec0a9838b071208d41738a9d16b21a9c3a2878891f732143a6877307521e4447f87bf108e320c47d8fa5071608dc1d98b0091f71de40ac8c3b11f6456a287cc850e9a1dcc1d4879111fe1efc46e8c830ef2143c0a9838302b230ec47d87890ce61a7c2c18c6d09e6174438a48fb8ef21c7423585828a1f32143a6877307521e4447f87bf11ba211c47d87c311d222a464187790a1e456e3c486a50b1a2fba287c7450e862d6463682e70ba2156438a838f0eda143c32e83130bd545660cd85aea2af0bec8aac77f0725454e2258654a2a3161c62c514f8cd623fc8a6c8f9118d452e47e88faa293160c3988398a28f160c2828507005d45162ed86c70406186a327c75d0f451936326807f0c9d) (ReplayFast.packedGroup 6 0x47048a152af84864552956c21b041a2382955c11f0fd61ef2954c6a50f014a9e11a88c8a54b134c23084b4859f0b3c1658080a5470b9c1c752a188d615f294ec52b0ae14a6e364859b0f394a3e74181871cb54a163ad85a1236d49a611281eca4bf08b4328525185b20b5404052418e7215643b452238f8e20b4162521f8b2213fc2be520987ea1792901c5530ed1476e11b838e896f19ec25b51c7a10e181c89651c1a1c61d9c89f51bb87c2109a8dbc6c90f3946863108768a33b153c3b451938ee649028bfc047253545f6018925ea2bf1df490f48c98eee23228a4c7732381025e024809691fb176494248878ba6221a47ccf472445208615b882091ef00f48ce48f58efa480a1c9c77b072523be35c91b691db013c8c948e78efe4522472c77722bd238e3b9929c91c3174c94747958ee61e5246dc5d324a1236634e92688527013414948d78d66471a467c6a92375233629391a0917f0f3c8be48b5878245fa1c5c777071517962e885e4821f00cc08746098ba618220e7c035039d074601a81d0839b00d40e643f7806e0fda051c0310145029601880a4813f00c404f40a180620282053c031014d047e021811e8177010405d41f3808a07ca0fac04503e907c602281f083a700d40e941f7808a07da207c047081d10460238410881b011c2064413808e104a3c8c7730f21182e2e9860a915723e445547cf91fa1f3a0dbc8fd036d229e47e88b4910323f44404809919e20223ebc8cf0fad21de46788be9057233c415486f919e21da436c8cf10dd1eee47387ba90c7239c431481391ce204a3f7c8e70fdd1f9647387e490bb239c436483790ba20da40fc85d103d2226453888890ff229c43f47f7914e1fda465c8d92411230e46c88d6915b23bc476483391de20ca43ec8ef10f9226e47788ac90b7216c44d486790b6219a460c85b1185223e42d888e90f3216c43c487390b621ca44ec89d1181216644e8858905b22744164815913a2052405c89d10151ee647b87b890c323dc430485391ee214a178c8f505e11ede47a87b6901f23d4407471591ca1c52417c8e30e29200647087148f9f236c38a466b919a19aa3e6c8cb0cd50bc641782f0836f20040db40638f9e018a3e3c7cd00c51f163e380628f7b1f1403140138f7a004a3ddc7bb00251ee63dc8012909f213c42e89072399224635785d323b50e261d4815907121c4c3b9838b0cd21c3433191cd11fe23e44488576870f1ddc1c3438f8eee0e3a1c4c77707110e363bb838c8aef1dd42bb45e78ba2179a2f4c5d10bd117ae2e885eaa4f7177493d525d8ef6497292cc5db24b149e626a9278a4ef1a6c93b522b847248aa8f8c77b23e11e0e3bc8782a353012c8d4460f843e183a8d9c03b236547563bc91d4a3571dfc8d5519b843a466a14fc099053d45ee117917aa2ef1dec8bb4205809a0812213c04f084d1e7e3bd879e8f431dec3d0479d8ef61e723d1c77b0f45193e3bd864e83cf00f40f345818efa16022bfc77d0afd0e6e3bf839a8b0b1df42c2457d8efa15f22c1c77d0b051e163bc87848387177c0e143ed8bba0fb230dc5db0c3504960258124817f012405f40b3807202ca08bc03b022d17ee2ec85fa8bff17642ff46198bb6186230bc5db0c2d18562ed861483cb00f40f241ed807a07b20f4c03d03d107ae01e81ea880300fc20043ff807e0ffa202c03f0809100e01f8402880f00fc20343958efe0e521cbc77f072d0e663bf83988bfb17642fe46018bb218023c4c7790f111e1e3bc87868f031de43c04f93807a3e4a636c77d18d9479602691e4a53f09541288dfea53b0eac3ca47b78f6e004a94dc42d249d025e05f8095012e1a227cfcf9f1fb2060474752999d9606047df5297884e17741f48732a52b1a0412482470e664a4e2808503005d4a460be8177011a02ca947c6b50c154a363ba877717214a2e34a81cb04b14a263ba877318994a1e02785408f2b1adc3a98794a50b177c34081e904e14a0e2e885d318e14a063a98755183549fe756827f20f549f635c86b5160549ee221844907d949e635f846109753e4e034801f03d13d1e025804d06b539e673c8f4703163e4a93bc6bf09aa1bfa93ad14b115149ce09991b0a4e320d440ec8d9103949be82a8f17062e4332936c6bf09ba1bfa872d0eb0bc64392935c03b007205f2934c2db04ed499e18d88af915e236441a5265915a23bc40d52638872492a8b8d1710e2917362cb85cca4c308246a9524ba496018a92fc0632496029a92ec6bd0f3d496e35f84dd0df1496635d8616a4af1b0416886faa4ab0bec1a9525391b222ba928c6b50c111f2647387c900c5493e2669237a46e018a91cc06324720732926c14101010a4e14982048fd723d43f548dd91f2237438a47e391ee1f8a925c7d30f8d49263fe81a0a48f0c5c52b5245a48a161c2c58be0a48b30b42c68bd689df13bc04052438e7e237e47788df0e291f7647a87dca4831d4c35a84b908121e548ec8608910f1d5c29188870c1148fe2c58c008fa723dc3e9523d829a0394040523b8092013c25c49af81ce02024d6c9af135a020291cc8050f8d48de3e488e710e948d616e8080900f239c403523381ba0202918c1ef06ad48be0a78080a45b0b8416f8080a4570b2436082aea45304b409d852491930e2c4648576a4470d6c1a980ff0282049290fcc6d0b06)) (q (ReplayFast.packedGroup 6 0xcfc8d6812487d301f421383e9069e4f62a40d1a927b151fe09e91b2a8fb06e40f253b189f24ec28aac2fb0ec20d52180c301048e4552a3dc601045217e2a3cc6a107f61802a3bc6a904e950be39b942ea8eb0f5c37b83d2a8e7036496154718dde1b94344546f89f215da996d32d12011c0e01481e88e031c0c3368700a8db1a6c27386f8a8d7064473a5469827e04921cdc7310af2451c1cd54678c121da4204854b0a7d5136a2686d2a8cb102426084b4a8c710943af853ea4931f2492454618c5a1da2a2fc3130bcd46362ed918ca8bb0fbc2f2545b920222b43b45459a85a179aa2bc59125f95156a168768a8a71da44538608a8a347343318386a89f1daca26c8ad11a9512e32086bb0df151269d191cc86170c2c3e75447845207b2a22c44b080d510e1798732a88308d41c3543f8c3a50f615a86d4a8771d84399541f8d621d34316941f239950e6269921ca58b240c4809253115a179c3b581c525891c9e393832ea84f509c48154378b2214faa1ac1e30d4609baa19c5e711a722ac46953b3a7662402a18c62d0bce50b43b5542f8c5a1792a16c8ab11d550ae17c8113066150a630f85e4a84f230c36a54258232469aa11d1d30f19508627f9162a66f1a8c99b541fa3a61b4aa0ec50f18b1506e54785871509506614181f0a82f463421354158206040439953fb88c21b349fd54138faa21742065411848207fca07c6c705555036a0487bca7bb050c9ee449b893619cc249540b821e0d8c42087e8a813203c0f8940784f202faa02c6750d0e125a36ec44f09e21b9c36e86888feb0c9408b44bd90e61fd225bc4b709790b063e3882d0581500e2d6913ea80303a427853ffa38e45029fec66d0cf6125a53ac5590a9a29d29fdc6a926a94fe621887c8a7ef1d8436382030c2d4fd6339868704dd4fce35393f18e8a1e221acc485091a1a221a8c3590e4e0d429f7c13501de148408f53ed88c2125a9dcc0d727714fae2f98402a7d3041439953e7845200a407d832b27cb17c40f453e38be6195a9f0c05f00b601840e6880b0fd21f649efc10f0016027a9eec53102494f6e1a083390e654f661a38732a7af202c3ec53d58faa027a76ec5151db94f4e0e893d183ea203c40153cf836207d29e6c6a30d12098c2fd53cb810a02ea9e4c72f0e460d5a9e3c7090e224f168e68c3b070d4f0e11281e8a783089c0f353bf836207440fa85e10c06194a90dc03f24354ef63e580630fe221cc08f80110819493e21c85ad01a6493a9ddc5f3080d4ee604580b2a76f118497a53b5841607d29d9c8ad0ed5222644488f2a7631d442a98522a75f1db49d6c7cf11d14eae06380c51fc54ea606980c91ce13bc60198037006a3bc26d3c4391b6535466d38d510c0e36f29d3c7530f1e476446d53a5846e0a1a8ddc43f23754e8e4568900a74306c40e6539f84ca079a9cecced0632351a9cdc743080612428b2c77f05f645929ccc4f50f9d4e5e36282010c354e5608787e30fd94e4e35c91cc9cef062c73b539185f60d5298cc2fb26314e3e3499346a71b2d1c62881cb15154e2e3a68790a7134a548aa538784060d6a9c2c0ff02494dd644c8897244a24149ba53838d4e1e028a4c6b922914e0617d83ad22a94dfe362875f084a18529bec41f09714dee0e5873f0bcd4de647f884711c94dde1d58790a6eb0ea48fa87910cc61c341c7537387564dc635c91f4a6df0eb4990c36d07ad0e4e3d383b126420e4c3c0536d87422164009536b8eba45da9b4c3a51f5d4d9e3a788dea6cb1d143c0536385fa08129b0c3a5046e23929afc23904e54d7611c82aea6b71d1c3995359856a4d5e0cd83d2a6ab08e434453538eba4d461da9324a69f05641c6534d8eba4c929a5c1cb0635470e1dd82fb0eba470a9a4c6210bcd4d1e1fa85ea8f431b243d05345a3d21a228e0c74723814d0e269846125f31b1497c53418e8e17e299fc08b005d4cf62a9876c96031ae458043af875e4cba99dc54f0a494ce617a8398a66f078c2fd533585ea0e52999c249072d4cc630e8616a65f090c8d5532d915a1db2995c0b10d5208e41638272a65305fc0c18f6ea64f01fc03d8572a64b1b243cf51ef89ea47ba265c43b09954c8e3438272872719b433a8392a6431c5c38f91c3a3861e7a98fc6c90f454c7603a84f0a6370bd4198531987620e5298bcf7f030a3b0296bc4f525ad4c563f187c4a627078c3518600a62301d42b9530f88ca4bd2986c16722c54c2e11a82e707194c263538788a60f08f48aa523785ea1cca265d23709954c163528788a60702c424c5301847a46aa97fc1d704dd4bf6232857ca5f7134c2e552f9884a12d297bc3e507fd4abe1d792aea5eb1aa40588496a5e730ec3c852f18c3a102430a52ef82ce0e62976c61d0a961da2975c6c70c294ba60de81e4a3c3059c8f052e782fe1492972c4510c294b8e361875925c3186c30a92df8446195a96ec71111c94b6e0bf8f72a5b303fc8d452d78a9e148a96ac7370bc94b4e04b84b8a5a31da4453c8a711d14b3e816901f0a423d3a966c1ab0b9d4b2e35083fd0bf14b263b983a905ce4734963c8dd11fd4b161ae832ea587024c05f52c1829e15ca95fc22f0ca14af639b86210ed54aee11e8398a57320b43e352b78752213c1c452b5a06640b43b38ffaa5671f1c41682c2a5631884904c693241147060f1832ea287) (q (ReplayFast.packedGroup 6 0x792ad9c44f0dea56c61168656aa9f0ffcaa78402ab5f10e406a87bcab5b11342b753bd8a4203cc08f47f18d9a4b0a002c76706d1000e0238521277a001400187f1023d56ae021812f0f914d060f2934103cd56a603f80790d8e1aec17155a78362073aad2c6e92b47099c17155a18d9a12e29ddc44b2775567e2f981e8ab3b04ec3e4559ba33651f43a392caab331a7437e559781b64b0aacac67d0d0e12faac9c66d0cfa09baac8c03f01c6122c04080210801555e0719556ab1f122ca975173845a45caac6c09b01321a22ac5c0e9045a1bd4171558985ee00baac3c6bf08c21a6c34449af827e26ba95dc75b24b948de3bf9236a31f4aec8c7816302be475aac2c69b08c249e4ac1c29d2b03036c04b557f85e60cba158c22704d90aa6158867d055155f63598286aaf71e143c387450a8d55e634f9484aaef46ac3a286750f1155d648391f4aae70bec1d69306aadb04fcab681250a0e15f2ab8c1d90385124e24984970d4228c2a14c68d285155be906915d0b5d55b609f956ba9ce4e142c155698fee2412ab3c72506a955961b691a6aac71c7c1aa51ffa3fe3c62ab0d1a929ce1ccaaafc539024955763d4925caab722342b1555981a64922aabc48b016555560488426a7d3041c9f45553890255460429550aa7f0a0ca9f555181860282aa7c6a10bf5098e1318688aa9b06c40f8554b806e10cc3e5554988860202aa3c7db2a8b21e4264554390e6018aaa0c473014154fe30381f6aa7b110c0a6852b0b6a15aa373c47307fd09de373865684db09b433a8276897b047c25e8410aa771d843295539829a540aa1dc029040a0bfca1d55378896100aa9ac14f2a6711442b75531803a005c22389aea6b70bcc9ad552f87c210fc1ff552d889215aaa95c0cf08fe0282a94c4810141549e3ad85a1263d54961178080aa4750540925521868a0d34399551f81ee0492a8ec22923054fe602393f8aa37005c00e8080864f005400d8080863f0c9c18f8732aa3310b426453df8fa64f7aa8bc483014154561f18400aa270c7c0f45511845e194aa87c11706420ca439940918d8a185a047c08f01221a22a86c52f2a09542e22681430a5e15aa9f5c44b27d551f610e947caa1301dc03f80b3004e0ffaa83c3df0c0e103a051c08508fe028aa82c1432709540e01c80df0101540624f84a90d1153fe25b8461096a4ff4a61c6cd298553f61f28404a47f48fc626429d85220a7434453d781c6121404880b2814b02949eb93a0a9f703c418b810ea9f300b42108204a7c7112c9f154f78be20cdaa7ac1430a5e0492a79c7c729e321041b154ef808a10c430387c729db20540fa54eb80f601fca74c4030056045aa73c53502060492a72c46b0b0521b61028025017d103610481b103a1001643687cb000a10328b9c0e922e5538e01b84350f9533963a2874303d1336666c860719c953862908cfca9b7465c14983549ad3024c8eb4d3b8d02536a66dc04b009a4f2266bccd71a7635a418c8cdaa9bf031466354dda2961e42a6dc275278609caa6cc6d11a51535e35394d58e361e22a69c3150266043aa68c21b06c5533e226857297e3187c5f854cd8bb2176c5a78b530c4a2d42a65c805296b20ec1b15261a96a368c2198db29a7334e49308d46a9930c649d054c78de61932a62c0d72987022c05f54c1807a00e413a54b78d021cbc2ec85df0e3609cc1379487296d52fe3e58767107e0daaa5ec0cb2977021c04f53c38bb2177c9e154b9829215caa5bc33103d152a606387ca99bf52a45ad4cd7a96e337c1898cd6a96f0c5418b8d3e9a7308541078d38a96b10ec21b8d9ca47306c491c54b38196034c65354b18f921f143ea93df8fc64f7aa57c6770cfe12d2a56c32529490b0636882c0a91f110ca4754ab84fe3332a0fc68d283d52a630f8b60a94f2d443108b58a94b17642ef8da8a947528c627862d18b1528e310862518a152864228830a93f178c692549d81a2488aa4dc7230e5a151425085429ae337246e087671ae152662288652a91b525ca468d2ca92f16ac2d48daea92b17642ef822903d1524e2ec85dd080523f6036807701c603a447e5491913a1f1aa47c5db0bba14ac21342c184fe0b02a46c5a71a51521e01d948693a3111c20149cb888e038c24584f092ef17642ed807300e200e4328867f0bb2176c01f89cb1386274424c861f12ee32ac2418da2a5734ae415f548b866e0aaa6d4c22703d133ee6d48dbb0a4233eaa44c21f0409521e07c808d23ad52163a18788a90705940b0802ea7b31ac43a691cca66f1d1c99b4ccf888a333a1f4c04307d2396a908c7c7108246224f7c66d0cea0aba4a8c6a30bf10fa60228e8f008e3ae41f4833f1d3a25443a389351d8a4844222843f1d9627bc75a52118e8e011474780471d7228c475a8ccf1d9627be4f78e890a2e0cac71f4951808e3ae44a889351d892546a3f8e3f008e3ae428b8eb5087e51fc71f83e9008e3ae41f08a310bde25447654ccf844648424f7c7670bc627ba518c3e1080525461f480451d1e0cfc74e876712a2145c18b8eb51d1217dc20143e9808e3ae41f48935828614c429ec4430add0fa60228e8f008e3ae46688ccf07d214dc29e93d887d33b140228e8f008e3ae41f486111d960d2419f82031d5a1e4c74e8767126a0eac51843e9808a3a3c0238eb919a2333c1f48349069e) (ReplayFast.packedGroup 6 0x12e2467c4d50607118424a42f585ea08f48c788cf03ae0c0ab5dc447080d5ae60f79678a16b16ac85a4a9d952a188454e56b7abde5962b5ad63b09315ace30e862527ee313a1b8c2f3022a0dc419856b18d861852b57c7512d5b4eb48ce53558d4e535c9aa56ab8892101a598d19d16615aa601f803d0c015a9e06c809696df2dbc2c6858b170d2dbe5b8858716dd40163b39004ad4b13d499d56a388ca125ab50c16704864ce2b4fc7690a261792b4ec1230a060422b4dc76106a54d9e2e99366a52b1d8c94a4c4195d6080c62056998d8a1852b4bd4790e655a5608a951ead2713d4b24569188d61602b47c4c10b8d5a363db87d0ad1707149a3543f83fe50fab44c5e307ed5a1e0928354ad0b10ec3e456838c3a0fbc2fc4289808a0104144450d8ed21434a175681809a013c30d561f8d5e587ab3fc625233959f60dc8356acf706e410256798d5e18943a7860aacef130497a567581e2043ab39c87510c60fdab38c6250e9e1daab37c6a10bf92b1e55f937f158d59262e99648acdb205400955e385fa578ab35c46b0b261602b34c245048200bab0ac73d0d1e585490456678d2a1792b32c0b1280a47dab31c8f70659598627f8732acbf0bfc017519d8e724672b2ec8d50da9581e39c9606ac871ce4b2148c78d9a231ab2dc3f5285d59661018352acaf1d841018356abdf4fdcaf79144acab1a949f8519d8ea2467270bce1708fa3852b29c07d00f6195ab28c691039618b4a1885e70e1a499a469c8d30da5593e04e810b02f5593633288deac97153c60f56498eae237a998c82511860a1436a81ef2661591e49a84b6ac8b1894638547781625884a3b56438ba61d3caf8480b9016004a274c2f709d1229e1ae88a6ac8303e408b563f8eee224c44c88df244a199c1c75621834a0454b1054778d5219f49fe947729820774271563d8b364c7a274c23b09d158ee339868704e95876230961c8927126c21f8492abe757cc0b45639807a00e4136563782d203e40be56358d960ef43275633815e02ac05f563188aa232a23cc4790dad58be1f2962ea6771d4499d562f88960ffab16c68f0d1a2faab15c4d327d958a60158168ac4f4fa40b4562584da05bc19651858d364612b11c0e101653fde0eb82749ed33da40c28ea29ec33d847fb55c183ba0cb27b0d5c11ec15886058817cac3f189436a561d89a612eab0dcc8d2c3331dc3108c82891f18b46434487890e123c34454318d1a50c2b0bc68d0c5a50bcb0ac8d30da9584e33696118cf61242b07c6a52871583635986d4ac1705f4070929087c70f8c1ff5609aa8a018ab03c7510a9e1db2b02c149022d580e0278423005d58061108204a5cb15bc29e92e4abff234c9bd55fd8d9a0aaa969c67d0d021a1c96955fb82860492a07c203281d4e1e3b0938698e71894639450987d61422afcc8890ed157de32a85faa8f751ec03f844b03ca17ea453c74f0d5e189430588a70ed557d624d8497007e477aaf9c0270a1157c63ba84f711b9454e2fd91530c0151ee300947b03c957be11784450cad57b616d869d0dfd57ae82e82571c451c9e38b8726a5ff08ec97f55e9a4a6230c2f382510da9579e0a08124abcb080c3b093f706a618741ae876aa87f1b1c155943f0c2d578e12081fd038515feaee94830afe160428395e188e200baaefc20103855776282846f0af9576e23280b12bb31aa424c44e983ae070a271c4e909c5575eaec87310af90ae6ae893d905720aec48195d7104a0114020828aabb316042be871d0a0a0cbc0eb9482abaf4f644819253285e240445695d10c5a1d34aea87690276538c41f9188abab18b4ae9d3b327b15746358868d27b218b4a1352198d8e4fdc101861d2431573e360823905921a74155833704dd573611e9156aa7f08e434e8688919305648fa87910cc6198438588c8a76f134c9db545789fe515a2cac59511eb1e1c33988f4a89f513c36a44ef89da13baa20c2e7073a51029dfc209277d4e263bf9388a327174c8c9514f8ee6453a001c42f0005029610480a4a9df083ca77550f828e543aa5bc66f296d502e099940aa7371a949cd53cd8bb24f32927c139249d4a563bf9294a52f013c94b400582760012a1dc20f2a7d4f1e8f2943a8cbf197c9e355cb8f624752410c6b3104123de10e88f6a77b04bc9de55a5845a5692acdc03d2b3556462239590935f012c4d7557f86da55fa158c22b056153ee09994faaa0f10dca83535b8bb24d6a051c0c90145532610494c892ef19bc4bb55c9845e195295ec74f257906de2eb81b6ab8f11242b754858d425212acfc2292b3d4f9611493e4aa27089ca8955c5827a547aa85c5b12a154f8e11493e2a74308249d048fd8cde23f2a17c68d285d34ee3378d3a8feb051c3fa544b8d2e512a9cbc761272d4f2e06193caa73f08949cf53ab81924eaa9d4c0d527514ab63a992ac91c31d4c47048db8ea6236a149c21f052523361f288cca987035ca6143e980820fa2518c43f1461570e2249492a6271d1c989519b807a466a8a7c5d3229e1e3aae0c1851d3556261dd9156a8f30be4ac44303a3be0c0c0af8398a40302c42ec846522be1264344816102ca0fec90041e38e8e078c4679479047e08ec01782f92b7f044c19a51c185e60db48e055bd8ec2186aaddc4510ae548be115922eab731b1c30c55b78802009c05955b5844a)))) (q (q (ReplayFast.packedGroup 6 0x1f7c617811d0ff231946018af50b162f8cb2a84610d4a2d34abc82e718ae4d84316868d1096494c9bd942f15220fbc9814c0389ee1f7c08e87770e7247cc2c58c5f17c65954b82932b169a2a44173839d26ce5bf24eec2f306da0d4a4ecc1ef040659e462f47f98d321ebc3c347df823a19963ae83b50f4e4c921cac1590eee4d84b1f88492c9a15da175c8ff108e5102174c6c10efa1a6cb34411d8e72300c635874d023a2d2c17483a3075a0ecc5ce8af305ce1ae411b93cb0fbe240447f8885108e0e3c0a98c850ad2304427a854f26764b240bf8dbf079234aa174c2e9180631ac1d483ab173a1efc57942e9980631ac3a6811d16964f2c48088ad2e2e24143fb88ff23c61fe45ce82fb0ee627744ec87392e0e30b43df839509ee2bcc0a985770cca117422f88df05d20bac3dd87b90ffa1fb462a851d0a9e15a42d1910c98ab047c62a80b703311fe63fc811d16960b9c6018c6b0e9a1dcc39c8569182213d42a7865f1b220e7446f8a8f120247343c786b92e0631723fcc11d16960b9c6018c6b0e9a1ce48a887df8ee630b427b815926ea1e442bb964d12010ebe310919c823b300c635874d023a2e741d69707075e46ac99a8af30462054c9bb86b90756240c48288250fee4d6208ec305180631ac3a689dd13b21ce43ef83a307662bcc35c91cd120221f444288ad0ff2304427a854f2c0e467499d85232452086c218811d06c6502c41c883f0a3621a43e580b72a0e23ba3fcc7df07460ecc5799151180631ac3a686b9239a24143fb88ff108e478c48088ad06da0bcc18289dd13b230b427b815926c215dc17782ed08ba117c00987b70f7221043fc87ed26b65094608960729a24672a12c51d0ec6315405b9722a6b71ce42ae876d026e04b40c94c55823e06840c947df980631ac3a683a90fbe315457986b9239a24048a8935a98ab0db41798c0318d61d3439c93cb1206240445d88ad2bca317462a935ba84a304262ac77d05e613fc3b1935b06a65c5462a53cb8f2231aa3efcc0318d60ea4182874d13ba276461684f702b21e449ba890311fe24142bb881d104a211c3fb86690cb6198422e845f0712239417782ed0f761f7c42a83a127962bcc9acd3590ec615a460885a30a9e44329acc36d05e655941a9811903de064c9ac8284a7970db413c96870336064c0ca811901764f2cab280c70e4e071412d57258cfa09cab91c8ef24620662b90c6970bf15c7e0fe8352ae3b1cc4b2f846f0b09509627a942506da0bcc38b87250ec21c9c198969506a206e410e820508d6160c0b5968787ae5a1c1e9571bac065c661fd83ecae2f1ce42ae83610ed95786aee95e10af95c560f79710ae2705942388584ae23188447052eda6fe4bb4a31570fa8ea125ab86c69d04e55c2e33e91f6ae0b08dc11a8af526562a42b43c2d10f695976310937aab131ad4306456d82d615b298cc2c707a5300e60183bb0eba55746319573151e1a444ed82fb1e8e56243df9319060246fc1248af302be00bc35982b72e0a304447c968729f25c2430a92f10c3a5972b84c7bf06020812b83c16711495a1e03d83732d0d5c161dd9526a423085c9084c03876a300ca8fc75d229d4bc63a8854f09ea2214456852325e246728f6d47f02e545c6312967123da1b52601c3b52a3e4a3439c8c032a4e15a4b828c2d173a2d2c60884f705ce153c3a895f915e60e948b89360ae0b300ca9396ef185a2e745a58c631822317417386252c8623ac8ce570395e657e611c82c7281d300ea8f875d2a4e5bbc8e095650232300c27b873918c6304462a854f0ea24cec31695f8980730a46018c2709ea153c3a8862d0a4a22248ce56ff8d1a232aa8fd51f076a549cb7f8569251a1ce46168b9d16962bcc60884f705ce0e949b0854f0ea245c66c89170ae0303c4a0556ffaa3e0ed4a93875d0d964dacb1a96ff2d02080c8a284b108420aa415983d1079a09141a9926b2cbd5bfe39c928d185a2a3c5ce8b4b1822317427b8235073a0b9cb2496fd90924d3ab7dc845269d57de0bb817d011a05a2a3dc1e528f657da410c3a510415be6a3d96a90101547eb78951eadef0394b7ac21f05c5547e1b682f30eba0ed41a99663022a547cab256f38e3617648cd832eade30ed4a9356ef8eba0ed4aae565f85fa597ab76c0dd25855116a228407088e1bf2b75c68708de11c4a60802e92ef1df47a387330bba177c636897729055ba60e1802eadcf1a1c2c156e58efa13fc3b1931eadc700f401d8334a63f1d14a21514f8b3e4c7a7adc6b5229d3a467ef8f5b030a3a42b70c6990d4e2a2c54493d924ea596ab6fc6bf09aa1bf232fc7730cbd5b7635c93a4adb71d8492c5167843a08126b5c62d285e144c3b44ce183961a542f5430daaf21de48b383011ad6057c0f5950f1dde3384785830d11bd5b6626a95872d7e5b5e24896d5815e28c49694d6b9ad6145446f8f0305ca5b4ea3f8354a8a30cdc136465f8cbe1c5446f92251202514232fc6670cbd5b4687f90f30a2e3c5aa9fc6c12a7d5b3e2248572ad9b02c40bc56cb82ce4582b64c59f2c695b1e8168ec5030a3e0a8dbc59f236d5b16456919ca463046491856c38c821bf2b60d6bf0b3e58cc93c5425915a22142a79424acd311948b18c6d0a0a141cb348688a84b5094b0356bf8d3613549f6542586ba509429256bd9462463e05780ab017e) (ReplayFast.packedGroup 6 0x31c9114ab3847250d2545c62d28aa50ba53dc7392561299e3128608949b1d3490649d38d6248824e7c73909ea5aba4e2c5db0c9a37224e0d19b06ad25de932928a928f1d84b4c48bf856a0d741ed487b946212423efc2e7046a072c1c694a106391c561d494408ccf1aec1bec76125e10c3e168920a860f153c27a873910fa22b4183851a861b0e9c35c823727890c1eb41919c823b0c1c187811d06fa1d34358830d075a55cc17d92af2aee1e34316868d0d62240c18488c3149a2acc15b86d4861b0c342ba866716de0c3c08e837d0e9a199c18386b12caa2c543c683098c5a1a343a6873906110c3e08e837d0e9a199c18386b12af22e544e289c127020eb4ab982fb255e08c433a957722d22a245768789168a1a441d582b70e2e4f648a48903120207bc41288c3115a0d4c14386d50dae5c5c45f80c90c6e18e4924430d823a0df43338307179a0c3418797072ae60bec9578a7b15c20eac15b95d0861f18b45c3830f16e2596c929915111e246745bf430f8c5a1a34358874d0e72595458a878d0613240c480850d24a622b42f383090ed50c36613970717290c1e08e837d0e9a199c38a87df0bc2174427b87730e721fe443d8b99168e4e041d6957305f64abc33a8681048e4e34577878903d61ae41d587170e3a4734826890113a60c1c18788ad061a1db23efd5790ff2314238ac667023a1c54b8387f917311c5608e87f91851199e1be87150cce0ea4316874d0e724f64aea95d1283e240c480850d042e035492988ad05ce50bcb2d8769086a04ec1b1883f0e1f21bc26446678e7204741be870f0fbe1c544bb89cf09ee55e44a3957905ce1ac4367874d0d4a1e2438b871f0cce0e8c1d38aed2d664cac544839d2d6e19346c289d38ee6237c8e2466785ce1d343b993d9120223fc46f88470cce23924e7d579168925de38787df023a59545e689478b162f6a38ac70f0fbe13dc08e837d0e9a1dcc39c95790ff231444e989cf0ba221ec5a382e72be21f3c47f88a90e2a2a2c353897715de0e9c4a34977a6560b1c11c8bdd04de1a4cb454715873a1c524a3c7730ba20b9c46f8849288247346178a8b0d722cdc5ee487b8ff259542c58bdc8e1f0df43a6873910f60e8c4bb93d91206240492988ad14ce1c3c31695d52ba2507c286942f0ed2085c06a82e7006e10d409d8363128e46ba387c97706fa21ec1d193d9023a299cabc83b311fe211c48088ad12061ac43a687730e7227144e08b4515da0b9c5989717288208dc5ed838f0d1e5b840a9815702aa1e2457a871d0e1e2c92533c11d2af22404456837d0e9a1ce49f982f32caa1d149f8836d06e2299c337942b065e5b948cd812506ae1d84606862d25893036605967f189d25de43d83a3023a0df43a6873907661fe457786b9046e1fe4abc8c510ba21dcc8e68903120223fc929884712ee2d1c1738c1311be0e3c5ee84f302a61a4c592d6310b0525de3fc957918a20bccb2a874527e20db45ee868b2d160cba43dc11d06fa21ec4bb8b2516620ea4173811d2af21d343b9873927b2240447f850d108e2f6ca2096e10f121c7460688df09ea45446054c0d8cce0e3c0a994e496630b9cabc86b10e9a45840a9878d11fe143442383a9071e510411b8a8926562bb2592d5790e722d143168c0d164a596c929915111e22cc2606d579168a1d34352846522c20ea4aea95d1283e0d7415a84c107a605b424b487b823a1fe44bb8b4705ce55e462885d106fa1d343b9873918262f741fa869322a221ec6064c2f8ba21dcc46f87cf120222a48e6878f24121ae462c861d27ee2bba609c2e70ff245840a983a90f2223fc4239441071e2a2c11b8b37a6562bba4bbc7f912ee315243dc4f50a9e1f3c454887b11d24d1c28d83172c0d299e348868f14cd2bd69ec8903104a2404358874d0ee6237c9b385d50bae1edc3dc881115ea18e431b81f50f8a02dc1454af5a7b22404456890311861ac43a695d30daa1b4c3b4835f2b5d1f7e1be87df18522bd459b82e7179a309c400850d8c5a17443a687730e72240c4809253115a143446f4bcdaaf2047257ac37d0fbe30a408e874d0e7259541798745179a1a3cabc8c270c5a4b14400c3a927b11f7e3fc811c8e2b0b9c11a874d0ee6174434a81cb10021c54929881d106e48949bd928b04ba0c6c1c386350c6603341b083a725650df63ef811d0e720df41d183ad07662e7c57a8777046e55e462b85d10ff23194316868d26b62d341738c2f182613d42a7875111ba1c543e788eb244a22a43b7945f070d30be3ef837d075a2e7c08e83b315ea4cec8a88c2ea6b71accabc8c572caa4fcc5f18a9126b30fd415b9616a67708dc3bb87f918ca1acc2c58be32caa2d34abc82e718ae4d842e8862d0d1a212c92988c311964dec36984552cee2a421bec7df023a0df45cf82fb2ae64abc9c08a9115ea19d43c487450e862d3462b869522d21ebc6329303856e317e359862d2bfe1b521bec7df023a1ce43bb87f918ca55e462b85d10c5a0df460984f50ea231545a682e72d593156abc82f306da1d149f98331065e5a54601d19b06a10df68a8837c93b32114454497789fe1d8c179874512ed0df63ef811d0ff231943bb8739185e13dc60185691826168c2a7875121f636e4886837d074a237457a8883116e4cec4ec858b0232061c5f1835120521a941e787869807)) (q (ReplayFast.packedGroup 6 0x2e6440048218f561d140d5976d15ea1d1c38b8b810c5a27741b6956503de2e5ca488c4d0b1630049d98121104215948fc4821946e28ec1679251162220845574b999206240492988ad17312ea6346862d17512bd6bb687450e8e1cd438f871d266a1ac4a02962d2c064abc9808af526b22eac5f553598b162ba45429359186d580eb168bab174d5016a0293358f561d14bb687470e3e1c745c08a3b146e2eec346862d255e4c048d5933502be0c040b18b11155e1a1c01786b3056e2ea4b0b874f0ea20fbc6458c252c060fb2a02c71f0e8a1d1cbb687192c3a29342db89031202494c4568b99174e4abc8d586750d0e5b5ca02561d949a240c4809253115a2e645d392af260246ac99a8afd153219f41d582b7214a565cb0e576d8f561d143a3871f19265244624858b17fa5dc45db84d32ed95dc63a284f70d621d1c63d871702b20ea48fa890311fe27749d988bb2d0e07bc8e2870d1122321abb7c237046a2c349958aaaaedb4abc8d586750cfa1a1ca0296bdad7a1242bb4ca310971524638e92a10b224ece0d5871f0e2e27741b69565172e57140be832d04ca598a5d5c62d17562eb415a835d172d2ebe38e859325f92eb63a693b314992eae3a686b117531b54b0b88d50a2622b4a304ba186da2e5e0d583d297031eac63f4b758c4a187c63d463fa92218fa58bcbad162e1a645ba9717172d2c5e5ba8b9717022ebc5d68ba90f625a648ba8bab162e2e848aec30914992e663a68b9896eb2e045d78bab0e9a2dd45d48559149a24044569461174255e45d64b75975a1ebc5ba4b8ba2ba1e425bacb7523aa2eb25bac58d16e92e065d687a72ede2e2cbb48b812eda2e5c2a685690b3e44fabb7d76d0b0e2e5abb6cbad0f4a16545c58bad23aa162c5ba576b8cda5c5abb4d72917595d9e3ae91b6aecb110c213576383fa0904155570d85b65c32b13d58d2c4d5d8607f975f812605a2baec0d52c1154962279524aeb73b240c28f86a5f706ac97d57598f4e4752babc4ff1f4948e61049238aeab072c82c5747a17e3c0428b90aea97b1354248520f89aa1afc907524ba49652f2b99c69b2e8d5bce22c88ca91930ea4464565d8d2a59724e2c5d913895a2639796f2a63f1de498f53478e7a4d1aafcc4372d1146163be9184800b086c002536d8d2e4db2aefc3b32bf14e3e39e938eab131d4cac448cf8d36233a9aac77926a9482639e9208ab930bf4aef537b8d2a4deaa89c4512b9116563d28594837b06f4a8948e782ce0e6438f973311cd5d4e8c18081009212daa06c04528194b1639b92c4aea318743108615191558fe163963eae9f01dc32b52678d2a4dec0e59266ae9b188463c574b852a1862b58c7592d612cde16d8b36ae93139c24b849b27fa118ca9b946cae8f139c37f57458d4a4d92ba1c39d155d5d06604858b17915cfe2cf92a0a3e31ea48f8573d83024e92b9dd14f18115ce6312862116a15aa634f96a8966f47dc33e8b3697b758e43be8bdaae6f19042fe542d8c4229eca169240a62301e49885735880e0fb2b99c6730f115cc62c68c00ae4f1abc3129726ae5f1abc369572d8d3e4d92b95c8ad2481227644e8012ae531e9c9425727a89a49028fcc59723f14eb62e893ad28c15c8e8ea8b2eae371a9cb8bc7b10f0d57063af95c0ae2b0b24acc5687908e478cb43570b8d7e12e2b82c6b10da55c0e2c68a6eadcb1a3c53756c38b1a2fe2b46c4a50d1151762308498a6db1aecb6153458dfa124430e945c92471afc9a248c78efa231a48fc91f1245202e15b88d72afa202c12d80312d1a5542405c03510161032491c92326d950963d99424adc31df423588c70b0605848eb52218f664882b5bc1ab2941161623585930b095ace3bb86b9046e232ab57c7450f055ab63d896998e8a1e12b4ad37f17a15a3e3d791d4ad171c74a7254618e6e5182628c77918a15a1e2bb866911c9584634d84e708a21124b08946cad0708d4522567fa772588c23684baa9431374a5045c58b2e1712b3bc6a726c959a624f82acac7f08e413748c9871230ec4645631a44a241c426889709f247343308576a84b139ca1255ff8d0e0ab2af8c6990f5a49b2ae0c4250a91534634c87af24ad52862c985caa8bf01bc08a960aa7974f2c0a785c8a8ab12b4344543f83560f5aa1ac1ab07b1509634d830ea7971724ad685caa78b097c1338688a71b05acae08080a6b7467c0be534383560f7299dc0f92c09488616d9220a5631aec30c52218d3a49b2905c6450ebe1aec20e8614a3bb0d7415a83dca38b165c9a151af8b2e45c63b486d30a965a3a8add29323be5c6c0174d6b8156119c24b4c558d42477c62a802e98cb059cb354c598d5e45c246dc62511b531561fd849098a31b349aa4c4f84660adc12d4c2f89ea237a5ccc7391ad52dc600e8b70966f1a6c16d8b3717321bea59bc69d05b61becaf6844f016213ac59b88d922b60f72614c11700f607a2613c73907ea2a2a609c7a7181b1a9c3c34bdd8f4e1e1438b91b697b75c2c9004bcd8c5a57a25ccc2db016247dcaed88d90476567a5cac6bb25e12e1eb01861a96ff1b2c8ee4b7180ce045a5b7c22b233d2d1e03a82e2968b1a3c15b847904b52cde1bc8377245a020427586fe9663107c1f64b258ae6151257ac1672dce0e5a175c2eb27b12bbe23293050e3a15f2286c50d27b12bb6120943e95c3) (q (ReplayFast.packedGroup 6 0x71e3a2862b05ea2ff4a3b869307ea50fc5db89f50ee628a451287350e3a1c6c38c858b189211aca9f8aab24b2321c3a986b5239a57b4481890111fe116c22b9253108e17ac9048215038e454461084f52c920bbc3dc883b06ca054c2c14365860a0e2c128836505a20ecc1b6908eabdb1a4c3b985d10f86232c45489032412473430e875327ee321aa3bc745287e0ea45db543f8e8a50fca3b96a1189151de2c58bfca87f090c4fa92ef8e361c64ac342f58e8a0bd4555823504662edc3df8b0c85eb27d43a282f5161a0b249778c490462162c8fb8bfc85eb1d149778c49144e28ac11b8bb70b0e162c63382f517f94bbe3a2943f176e1c7c11892eea87f1d144fa8231046e2c3411a8aab0e361a74463538d901220fa5d5c36d076650fa262c2bb098a1b5a4fac74513ea2eac8e4d707176d2eae5d5874518ce47249b7c58d17f94ade2a68c20a39327d49c692b70e8a289c51586b10c561a3439a871d0e2e458c0a9976f06562aac1d491f5120623fc4128847071657a430e861f190e496458682b7239207bc04849f593ea1d146244bab93ea1d145d58c48a56f1d1464649f593ea1d14a484b818e3e1c5c9b7836d075a22940b5947693eb4e3431587450e6a1c7c38e95ed1456289c646868d06da27d45db8b81190e187c3a983a90b1647345fe890308c2134c92988bb0bce17944488609038a0fbc0f78409065a50e424d83ed022619d405596e897031d144fa8bb70c56323434684f714522894af6938d0ee6174418287350c064964b018b0d18420e9c3aa91cd12062404b5988df08ba117c17682ef0f721eec40887d510aa0e9c8e68903104a20742c582370d1a4adc1d082b711ae4e940fa95510392096a4fac36d0e3e1c5c1d689f52aca27745c096038d8a1d1c38e87170b2e518c212856525c12e06ae28b80abdb4e3435a86b10d72320492c8b06a5371ac48fa51b7a53646daa54c71f0e361c6438b836d13ba0f4c19693c52cc54e369c693518e8a1c749a8973f18914d463a2871726a21eaca48c58718cd51de5c089dc8f3f0ed43cf54058b1a319a8dbd1b718554ece38e973e865702c438e871b0e321c5caed916306564c3a9c6c74519250cae1958447063e0de49c6535786da5414b318356865702c498795db088e4d5c0be832b022a4e36928826ca6af068c0d3938ca30b1b048c252ed8e6a1c7497642f58d520bd292cc36d0766444a8d5c7b32bd9444e38f87172cb124d69c3893522891ba6374868885eb51dc17a4af5808e0114ac449f58e3e1c5c1b683ad114a2774b848b81043e05ac1e949f18f564a6a451c74f25a22382411c2d10df9202e1d487908d9714bc2b4462b8e8e1d1439a871718f6202c08e85590c5631fc1da955d18ee1b2c57e89dd03de080c638874f0c4a4b44b3c46cb8e8e1d144f88c710c5631fc38b8c7b076a557463b86b30d961e8c405811d0ab21c7c2d08c1925e2208c4518af513ea4674b03861d06ba185c0f795652b8a2e045d38237074a0a1415a86d126ae16ba5c0d5732cc52bd608c956493eb23a444096a50b4230624f8c7470e8a31ec405811d0c5631fc38b83b52aba31dc2ac87350e9e18943b488f113ba22ecb5c46cb93e21d1c3a2862b18fe1c5c63d83b52aba31dc33e87990d861b2c8d58c710c9a2bf45d38625074a444a4f8c7470e8a18ac63f891f8e2e4d42315c7450e8e247c57e8c7b0e9a202c08e871726ee240445692410c3a18ac63b862518e24dfc36292f1183118ae3a3874518f6202c08e874d123e2bf49bb8901115a490439a85590eda086c48287f70f820eac4f889f5060a1c7438b8b81075a2e9c9d9862b0b5e2bd421d80d5025a53ca315c74d26ee24044569241043618744fb89f113e627d40ce819f06c620fc3e5862b18e2161c35d9259040230dc978857f0b3a30629d9c7470e8a31ec405811d0e9a247c57e9377120222b492087350ab21db410d835d0c3a24143fb8903104a0eac35c89f113ea0c1438f871d0e2e47249d281ef016e0d5c92c811918e22bd43159359833a53ca99ac83f06c52e063a3874518f6202c08e874d123e2bf49bb8901115a490439a85590eda086c1ae89050fee22141d589f713e227cc4fa83050e3e1c7438b8355023247bc60c812115ea06740cf935706c648b441f84290f952bd60c985870b1a054c61b916317d5247e3a3874518f61d34405811d0ab21cd438b87bf174e0ea43c88901120a22b43e087f724821db430e835d27ee31c43128c770d820b441d9956502324d5c2d78197098202d44f786fc9043036405f480b8e8e1d1438b880b18fe2e0494d480b90420ecc3a387451042202c1d68ba690171d143a38c7b0e9a2bd461b8afd26ee23fc8f18903104a20742c58beb0d7213dc41083a313ea0c1439a871b0e32056495b8237072a15dc17682ef0cb6117c22e84d3276e247c4058c770f661a6c990d7492b0e5b54a1c4af58e8e1d1463d89f313ee47845d3882107461d344f889f5060a1c7c38b8791120624044128885115a0ecc1b68afd0d7208dc8a88c1909ea153cb5285232c0e467408c812d0862086c1ab836303de20fc14294a911dd20864108af497571c747d24af583564c82410c7450e8e20843d98c7690431d1c3a287172eda2bd441086b1175627741b681ef172e0ad41d493d91206209445d967918e2080c8e48afc9757) (ReplayFast.packedGroup 6 0x47431587450e3e1c5c0d582b90c3a18b4310836d07162c245818379231e185cb31862b038e1884316861d15be04740cb87450e2e00ec1948115071624e45848b030f66463c9a18615083648b215cc1c707521d3431582b92412537445442b98752065c15c81c715be0474315838111fe211c1c48b990e8e0cac1d9925917561934875432b8e8a24e449b8ad916122ba419593208703071c56f811d149a143493a83808717071c315862d0e8e1d1492c8bab2c31065e3b783a7046e0ae40e3874d0d72473447f88470716240445688851206209456f811d0c561d141828735032e06040bf88ef274a5a9410580d1179a575495e8c1f2c06320a5e6c137034248541b141978572071c3a683a70d72473447f884715be04740d58237071624143fb871f0e2e0db45e688ef2462065a5e6cffd03163d0c1a48fd104fe3f741e390068edf071c56f811d03560e9c15c82370e9a1ae48e688ff108e0e2c48188250f66423c15a93a50302401a15cc1c715be04740d582b90ede152c3d984dd0b9d1dbe15c81c715be047493a81c715be04740d582b90ede0b443d9874d179a4ddca509146979b24044428903104a071c56f811d03560ae43b782d105b60ad43d987450c560ea43a686bf09ba528489b8bcd016a5b748a3c7450702162c5745137a4a61744339845524b618749048ad914de1a54b594bcd897612e42cb840923725d023b7c1c715be04748a382b887031d145d58ad8857318ac0e382b90aba2e040e382b90aba1d1456f811d075214345e689012c06221460f811b2d490ae63a2862b038e2b7c08e83a90e9a1d1c18287350e3e1c5c1c0876f05720db428689031202494c4428bcd24b2580c5848c1f2d4a13d4291811908120d5c0f788ef016a1b14970861509b2187425c920908c22fe25e6c50d120222b40e3874d0e8e1d1439a96190ed11dbe1c087450c56071c56f811d07521d343a387350e3e1c5cae88a1906da1434481890124a6209445d8885115a2f343268c832c325c4453d86b50c121dbc0f78bf9041a27741ab83b302322c24b5293a5183e02dc8bf859709a644da5e6c7450c56071c56f811d075257442868901110a0db43a6871f0e2e4964b018b09183e08dc8a492312d490e063a2862b038e2b7c08e83a90e9a1d1c38e87170a96153c1c095d1183e143448196031176320cb0c86b50c1210242cb853e8a1b071c3a68745239a4ddc35a8b0924b2320a1c0c1c70a9e1d1439a83050c562b7c08e83a90572307c3a687911206240445d88ad2c06320c95e92ad120a1fdc48192530a9e307c50e8a190ab61d9c8c49209107e2fe43e5945701a2031c622815903290ae63a68a4d0d1a1ac428695d5283e240c1c08217231203545e682b9107e20ac15f4bab8f662eaa9abd4f100254c860d587b30e8e1c7c38e87170d36458ca2b974908b605bc9ab530d846e45228a3c7b3211f0db49a143798f660de22b6c3ab038e1d3438f87172ae60eb4452836d13ba4e040f79663046215b48a44b818e9a29349d1946095bf2b7c2d2878b0e8a1c7c38b858d211e49145c09573075a22941b689dd27021ed4b3186750d0e05ac0b7970ea11f1c7c38e930d02ce26444c7914707312b7e9a28901115a071c2d2874d0f1618ac3a287170ab24904a30861d0c42423c9b8932125e24dfc9fb8adea6431d143c585a5038e1d34456862b0ab2518492086210e8e1c6c38c8717160650742c3858d187e2fcc235869b09aa4c84ac35371a31e2c0c360941ca31f1aec3638b08a11f18ac0e39345120222b43a692410c421564a3085a50f16423c36286bf2839423e13c81c70c564d1448088ad0e9a4904310855928c216943c587470e8a4dc4a0e85870b1a4e5461f8bf308ca1a6c84784d52d7e23b48c753958b0e454461f53718e2e1d140e3934512021d3445692410c3a09e438e968125e2185c30a820103f64dfca7c89a50b0e16346048bc92906458a9a8cb1717661aec978937f17054d160e3874d23961e449b983a9162e1d1492c8acca6431afc16883b30dfa277466782a1097149d6a1287b309ce1a6c3a3871b0e324c82276caf108af0e9c9b843798e8e1c7438d87190e2e1a7416d963907ba0c7c1bb837908ae564c27784ed0df65a0432951d187520e2a8e4c1532c9d301eae0842525f24e5c09191e8944b301c9bf8c3c838f1d140e39351192527d61d8955c88b7139c2e741c78e8a071c58683ab13ea1d145128c490b162ff422d8bb7038e2c3438d86bf23a22aac8e284d508c21afc34d862b0e8e1cd438d871907de28c425c95810dfa18749b992752ccd471626a846121cb1a6c248508f89aa118435f9279096a58cc51888ce9453194c3804a258e8a472422dc745038e116c5128c4913ea1d1c26a86bf08ca1a6cb5e96be944b1d140e38b0d144a30843aa937711fe478c27a89f508b61a6c3a3871b0e3205642bb84552db1289622d8745038e2c348a88c4902b228943ca8c870b0e47146334a258e8a13dc4fa869b0c561cd438d8719120623fc92991e30aee161c32d84550d7e135463393450b2e561222dc74517fa1d1438e858b18923e94a0244578d3a564c37f4365a1ca413217ac0ef02524e520e3c9f5038e1d1417a8c49284a524217ac7450e321c6c0e389f509aa1184ac3869b0d82289c515874705d25afc248816f02da28c425c82a32951))))) (q (q (q (ReplayFast.packedGroup 6 0x308c5468c671d3f5344b57861d26f62d22611cb030d824d546334bafa6562a325d5c3a918d12c0e5788905109a059c5cd96ef18d21ae41d38bab18562ebc58191da9757059c5cd96ef18d20e9c35c890517562ebe38691cc9757059c5cd96ef18d20e9c35c884d23b6054cb778c69120a32146078b998eaa47325cac7af18cd2c0e0b381591735059e0b388a4920f08a40f34167920e059c6154adf8f6a0f724ebce9f1ffa06147b249d59ed606147524907920e31a41c98c6687f70fec24c490798ce057c0b183ad0f1615d448388a913ae2754180802f2ae62a34abc957718a62d2434a81cb0e7e2c0c2f591e90b460fbc9498b30920f241c8a58ade96070c144839573151a314c0f5975495bf47d43c891cb0d721d5462d8af123e6303a483c90718cd29eeb5892e30bde0fb2483c39318d21efc1d58af090f70234017484f8efa59823b7c3b305560b3c090837506a11d1eabc8c530e7a1fe463086b10ee617448e689031202494c46f82e505ce2d2407a965506da2f7c19781c5271d1c4e27a8c0f09ee4544615470b89ee30ac38984f30cd211542c1870b02a60ea41c7470b8e164894483878c8e8b1c4c38583a7109e476a315d145040612c415445e9874a4dac578456d857231a42a68c22838f03d401e803b066503d656f81c70ada153c3a8873501ea1da4474888114f6484a07ac62b038e188430e8adf01ea162c3b785e90f52483a2f4cadf038e18ac31680f50e8e1d14b0c85e910f52b7e56f93b301e92b7e0e3856d0a9e1d4407a862b0e8a2b7c44088e928c25bbc6224adf8ada071c38b80f513e204743a891ef14f7046407a8717116f0ed4ab248ab9cfa06447a5476f8e8a1dbc5f948918c3a18b4b5896188ee33a747b181851ff5163e02292388adb03d41da871701ea071c2b6963d023915b62c3856d0b1e03d43a287172e75163ea9380f48adb0ed407a455dac7612521f9c6a92d690ca627c824382b215da0e4c4a107d906ce3a8920281eb1d1407a81c70366153c612855d0ab6152c3b885a50c560ca4648868d146a28e412187350e3a1c5c2cb94630a7e322c204874f0d5e182445b88b9117622ac46a88f12cb6179c36a86d3257a084cbae41b38ee203d43a2858f189a13dc944862b065232443468a350486071c2e887350ada30943a8919d139e309c54588f111d230041f783f324a622ec461888108c2134c9db94390bce149496b849b155e19b40d9811b081202ac05781c9097258cc8a28c8b0d5e224436a82bd281915b63b88745065203d464881c70c561cd42cb960319161d3c357856d184e2a2c2048c0107de118426994390cda12d23b8c0f50e8a163c53d8c4c8b1f18ac3a2832901ea32443468243038e1cd438e858f0ee21ed415c916322a230942b48751233a2a2c478851907de494c79395db0bce05bc55790ff04ae38da3b8cbaf0b1f1d1407a81c70e3a30042c6858e86531dc407a874518020ca42c58c4c86531dc43a280f5038e090c3158c012412494c478919d184a163408e8adf0e8e28c4b55832895bf071c315824301ea1d143b88c010b1a0474904925311e2467461285910f660fd4892477189aa1dc243fc1bb04951dc63b883ef25de1a1c872477189aa071c58182b9023a2b7c97786870cfa1a6c12180f50c561d1c3a287350e3e1c5c9878aaf2cce22c4929887f11e249043b8870b0e9e0d7428d8c8b0216124451896630c352c0e56f92ef0d0e19f434d824301ea071c31587450e6a139ca2b84970f663094b99919d04c223c455792532ccd2b7e07a8745189a49d453dc1c710f7161c08e485b8e9e519a406c68709211e4e3a892d6848718ac0e386210c5a03d43a387450e2e324464587931462090c08e858d0b0e1dbc626846b0d3652f2121c7170e8a071c315862d01ea324430e862119161ecc40687010d7646aca368c01146e28ec2c5824322a23132406c62b01ea1d140e3862d09ba32423c9c6210c5a324464586bb2ea11dbe07a87451802071c3a287170bd204741da8587229e2f5a2f4c7ab076a1e4a2c7cfa5023915b631094528a1b1afc25a450b874e57421c4c87b2b410e0612e80cd04b10cae19585bd0b7e40c2195d1390b82408a178c3a726190ae62ac811c848706ac35d82df28be13bc97285ce832f494c90440f58c56071c1c0874501ea065c5d987bf0ada2c2207ac1c715be04743a68745071203d43c8878d07461ae415c858b265e090a15cc7450e3a1efc35c8fa515d103d61c4819715be071c3158745060a1cd438e87171206240447f92531176478c19580f5057211cc2c59209187e187435d8b950c2a1094ba042b98e6a0c1431581c715be065c480890324a622ec47f91e301ea22b408e874d0e8a1c5c93a8bf305722e545e4424384862b6207ac8ad0e9a1dcc2e886212e2229ec3b4969f0a16144c32d869511be17a40da93a110062034178885b01ea15dc2c74389832e071c56f811d0e8a0e245bd84e7268a1d140cb838916f618ac0e383810e9a1cd438b89010a1a187431093508a1b2404456890324a61da4b4f85130d2a17a452f81c5071702c4b1d92f48713065c3a281c715be047438e858b1f4a2e42121c4e70d361d1c38d87192b0e58ac2309439048658cc518970a87032e645264379883e12d2195c1672dce4ce2194c71d0e2e50da15cc59725d9065e0cb81c715be) (ReplayFast.packedGroup 6 0xd4c1e395c5192648e42b28d709a1f1a049c08bbb146e361c9428cdb0e461cbc33785db0bbe358c13994b71a1e0dfc6cb83b3040a2c441ab8fd1253303dc04591d69aa71c6c942872f065e439439185d90bbe2abcb4481e706a608941d98d63056e2c425afcd87250a35bc87287230e5e176433785df0bba1c6ca6b87810f622d7c198832f2d12079c1a98d5300fe081c11283c9008a100ca5c8d631a66368c6de80d1026e538c99a4b5fa9ae17642ed8b5716be295c5b48b4d0d1a1abc39b874f2bd223c49205285a1ca176433785db0e360db4a52864d18e6351c9428b6b29ae295c6c3878104a20f346b152858bb6176432690e518e60db4a528d470d0219bc38d93811b0e4e749428789251331fc0e58aaea50b361c340866f29ae09bc13a8a3b17760efca438d9706fe343a93ac31728154966397871b066122c633f866f116132262ef85dd1911495e0688bcca4970db439186810e5e19bc2ed85df06aa4f241d99689232e081290ac7230e5e0d549e483b3242948e63da89c4a46719bca6a52318396351a90ac22323c9484e03c80770ca12a462618a90a40703dc0174c738bb631ca644d48318d931ce639862d0c3e3222639c5d90bb631cc63e51778e461a04397866f0bb6177c8bb51d98e461cbc14c829506a546de11281e6a34334cca6c8d16a31f072c5545177a9b64f228a3c67f0bb219bc2ee9137888e44d624b8404a1d734946528d07019604c492550e58e3619bc3c48c909ffb52241a94d6981fe35a2305c74f0e6e1884968860a9fa352ac6a94f6587660f6a647c44f0f9932365b48b570c422d7a640c40918cd31d622684ef0ae531a6226923298cf472c8ec958898c304740b34c5b8b5616a489a4c5385721db2621d30507fd30ae27f92fc909b11ac4264c238d92118425f47598e9e4682361c6c30eb25a0260ec06700d615ba607d29920652fde35f8673093a1be25efc03d2a392ec63a7942c975f0a7404b4bab87524ddc61d91da96c311742bb4aa58a423e1a50ac04f2a911e86230848b07c212e2389c71317622a946218a17142a4782389c713154a45446214713991a307427a8bab191e1d543bb957918ea174439e871316c20b9c46f89010f411c4e38996550b1a2fda3d0cbab191e0ea43d04bab954a310c5cdc59f172b1b245a4c3b50c9d2bc60a0938484b324044198903103a494c34a823505ce0e7439f81cb26f6096418d8381063a17ac21b821924e52a962c38713991a1c4c5ca8bb107522d240b38af1188613dc3d895cb181a2fdcabd8aa508b20e749534b9582ce4e0433a971719192d260b38af11886054c0ac88a517611c4e0b38c8f076a1c4a3a3c59b0e8d2c1e26c85c6960708ac1714af18b26323447a87b119192a3607a81d72afd1c4e3c5875d0e25247e05f92c32665225e0c08eaa909b1b2425f47a1a3ea1e443c786b90eaa320458391f31839198e27c96312d0e0e3c47f866323991d1e3d587a08e2758f464747098882109a0b3c16718cd090e07a877d0cfe11c4b4b4167848617a40b38b9b0f4e2eaa121c1671736090c61585e90f4e1c4c63487470eaa1c2232fc4f50eaa197a2f4c167173617a46338c0d22ea2a346298695109a2f7c44b94410396212c9299346912f55ec633484da3aa319a385c39d2af517a60b38b9b075217a463444ed840256f2121cc67048631843d7858b1845090e42684ed112e090c63486b118ce059c5cd965516920b9c1ce8a8d26562bc4385937923e9225e0b38b9b046e08d45d78af089db059c5cd8243119231a2121cc6709da1a945ef845904865ca463344ed98ce1e9c276479f8ba25bfa276c79f123e2a32121cc0f09f213b444b816704862e6a48fcc67123e4e0a3cfcb0318ce059c5cd82350f4e4d945a482e7073a2e54b7e8c670f4e059c5cd87770d924a1460784f911be1d2c3cf4c23a3aa2f7a5cacc670ba245d46294b0398ce1cd43d38780916302ac24c484d8b162f7a417d38502ed1f362ed85d90ca51c2e0b383a517351c268a88c0e89db319c6118c691606318448284ed169259545ef87cd239e1c14384870a8f9b308c7b28c6889db308c634884d02ce2e6c2768715151913b65818c2318d23184482816717361d0427685d30e12316c8e783a72bbe2bc2276cc2318d224140b38b9b0e162f7c99584ec8e1722c45818c61184631a43588b9502ce2e6c3bb868f0f9a116461591510e16303c3aa882e916322c40b38b9b046208dc11a8af1151a0b1c353932b04de2f7c0e2938f2af2314a611cb0318c222c40b38b9b0eee1e9c8ea917517be314c34792090ba2187c62d875922ee308c57882370d661f3274fc3b50f4e59dc7fe4b9598ce059c5cd8b9507460b9c5a482e51d3e3f446348ffd8eba03d41b687a713ba0cbc8ba919a9fa32e547b2c16707522e6a74fcb031d3e059c5cd82e7169203d43838c6111623d9463483a72afe470457881c518a6577c2f3861f18b53d960b38b9b05ce2d243d396769d3f3184346868f18ce314ca428bde972b2e546348c670f4e319c5ca8c69160631840b38b9b26d62bc435982370eba0b9c5a487110eee59dc54686910f9a308cb2a8bde984711648db4b958e1a2c0c6308905239d2c0e5ca8b0318a645d46334b0396060b443608b951162308c3398687061e495c63396af1d3e2a349c1826f29ee59a2611cb031162)) (q (ReplayFast.packedGroup 6 0x26ba8bdc5df0bb24e7c875cd41063235e2872cd25191f341c64781811985323e26684a71b4113363f688050066323c6a68045260246f46ad820b25de349409892b304f209fc66194c5099a4bbc6478d4d237a356c105804521ca00cc65292ed21d513368de8d5b191e353401980450fda2014980820b25de34940988d9d21ca4acc13f8cc304f245ec3e48875258601e403a924f099a367c2d28572a56736748bd90e525654bbe8de8d5b0fda20146478d4d26021f4c33f866f266632940b69233092231b428a92ef24894cce04e92ed1a7e029a976c5d90bbe093412993c11a8146f63f68805191e353498087d3237a330c9998ca5010a027c1268d7125da3502999c5df0bb24e7c6a08c8f1a9a1fb440287e31af20c64a64824d2666023468380f1021e04c495f53338cfe19bc2489622a37b1fb44028c8f1a9a4c048de932f809208ac3f687d30bb2177c01e94a503ce4e7c182824d194a4f7ca5d81291a0e35a467c51bd8fda20146478d4d1a8246f465292ed9af2095ca6451bda5da46f46bc53019b3a17642ef80d50192033c6ad8cc3194a4e7c9768d791a8246f612694c8a1cb10a48de4c8f867e33e419d8d8d030e34941e78da48fdb00cc33b86810fda323c110833f06764d1c9a191e519f243946ad82af025203bc08f8da10a3a129c2588d9d1b3603549f787c51b3e0864a9a8da2a57f0f2c692526181de04a408f50e5885246f48728da30862366c2508da0a37b17642ed951124c145ee2ec85db0d9e1b443268da2991f3534408932f067a323c8bd8da3041e46f40f881b11a820db4a5251bd9b1a369413e83cd1ab545ee33b8da50cfe17642ed917b2a22111425a4c8f867a363440885d90bb6323c02e8131026a34946cf953d29ea366c01191bd1b461144a8851bda876181c66181f701b2501a647c33d1b1a204401985d90bbe4ce46478da3237a4d1499981b11a8200f4a52822703ce4c046bc92bf1986031c0619350a57f012c2ed8d691a0e0dfc95f8b16a66750640fa8cc3257f181c2588d9a991f4afc19e8d8d0282012c0228811045e323c6a081b1283207c4661827904fa02fc6ad801501160c9c652842926661f12647c22f0bb2177c01e8081191e10a46ce87c5019e03549a8cca5273e356a99cc20b041e356c99c8da2a57f050402585d90bb601e49a882090416083c6a08d5b1b4648d495f5351818201e402285d90bb61f148de95111b454cbe6a6804500661c8c3978cf906b604a41df8d5b0416368499783c119860614692532f8782349406887c5094e3674258932ea68f08ac19d91e5067e0a546c68cf90322330a9a2c045041e1f129a1c0450086353419f8cf8a67317642ed94c71b494cd61e88da4a667033c0618d9d198601248b9400d801a027a997c42d1b3546f621491bd08624c869258d9aa61b1cbc38d833127854bbe6cf85c11b494bb633f866f09224ee2972c2572741351e6a38d6ea5c703140688cbaa463176c2ec864d0e26321c5558b7524614b46310861f0e254a26944817f030232ca956c5d90bb61ecc326528999e2062c65a52858076177c2ee809301f200ba91dcbbb2e862daa66cccd919d9480e9018d269b4f369c21e843b1b5d369e6d38dbca473094c8be52039a2a181c69951bd886e10f46cf518f9aa634ca8bbcc79231e2d925afc6770cfe48ea0e3cb5f038e1c6c3c149d9a6f62764a204fd188a23f42872c22f191d3f4611687cc9ae317642ef91b69a7f32942408d9c8ac3345c1288d1e838f071c1b68b6b294a2d7c34085d91a7e4e042b04d3f8d0219bc8de4d0f821605f266dcc9d1a2e094c6894ae18446081251ac4510f9915866b88bba838f071c5af872f0e360cbc51a8d9705b615846878a568ac32d7c51a82db0d024e040e385610e36071c397832f16d528d634093810e36071c397832f0cde09bc5578b6b0ac317645dd92891a7d071e66d90e516be1b3c39186770e5e176433785df0bba00f40e393c303d207ac19b9495040e09341a983571ade1bec6b183c91a76361c69992ad026e20a441e8363062a02a49018cec838f2d7c2ec85df24721cbc38d8331007a336c8728b5f0d9e19dc340866f038e35bc37d86fd1ac6361c3d99177042e04f407b91d7146a28e46358c931fa20934139928525a2022c2148dbd199a15845704fd1a1ca1c8c39785d923362abc1a98255076632ac588808b1fa14b5e37a83dca5a31134397871b0662052494252ad842e4a9e06882c4a50b00f4340866f04e607740718080a46b17642ef803d044a48d40f3524b8bb617742988426a473089416d81e6a42b1d9c8d851778bb24f249258336a1cb176463f85db191618846494d978e461cbc2ed85df06aa0a4c9e44d53a93e344a639c58918992d7e8728c73250a17642ef8b5f060a354c6b78d9729ae07ac6a34d97a50a354c6b78b5f060a1c8c39785d91b2e0d4c19b8d479a8e0c4c6c34d97875a2eec51b92851aa635bc5af830519b61c8c39785d90bbe17746c3831506260e746768d47155e0cdc69d83570152480a6a9cd5316bd35c69448aaf1a7f0e7469f4d53860a525494292151a1f51fc66b4b5f8bb2176c3268b5e838f336c39781c70d02176433785df0e360cbca15890723ae02a41394b5fa50a336c391872f0bb6177c38d8b5f146e2dac198832f1aa6077468782c722ee0b64102813d0102) (q (ReplayFast.packedGroup 6 0x85469a8d3f000e21d46528cb10d02176433785df0e360f441e7925919821e2465d91f7197a07ac18a8cb704a2295243acce311f9158e6618006842b34d469f80070bb2177465a953719c634cc6b88d13042a00d4024803f1a5210ec6ce95c31a5a158c68b91a11af2035443a88072b5633c407b91d70116336c19f8d152742366e182947e90eb035443a95c31a5a17642ee85a71b36133a2b1cd9d1a52012401f85df0bba158c0678c9d011600bc07b83cd1b2d158e6b88d131a7634540d880db1b3a570c69685631a6634a421d8215006a012401f85df0bba367c64e808b005e03dc678812f2819367e68a80451a0234cc694843b1a26085401a85d90bba021c6cf87c50fa655042024d9fab8634b409d83cd1a353676ae18cd50a2a34b26bccd1b1a661d9c6ce4d719a6635e468d821b19c634a421d85d90bbe1774ae18d2d02761d9c6ce939f1ae2327412684051462033c2398d27008e45f26cec6770cde468437e87129af3338c2ec85df044e079c6a0c67f25ea329269acd35000e570c0038cc31a8206ac6bc4cdf8bb6337ca664d9b88e610126bcc66f0cee1be46e08db51b92169c6ad4d4199c6001a69fc00719c6001c05a86771a4b19fc43c84b891fb05c447e4ca3831e0f146514cad87a232b2683c6770cfe12e237ac5d90bb61bd267cc42f2b39338e22394928deb1bd492f4cc38bb21774a9b4ca58bb2177420248fd8cfe176433785dd226921e62ec8a30810704fc9c2400791fa350404188fd1a82349400387db8cfe19dc25d40838b663692003c08319f201240038ce3250a341a041ccc31b3a01240038ce311fa35042d2803b01ee475c041808b194a34fc06780a10fb621e4a8c8d9b1adb110c9254d258b7a3692683cd071ada05fc69248fd91fa330e6a08da10b6e369247ecd9f1ada34946a085a5000e338c6ce843901a623f4683856302de330c6528d3f2a8e554247ecd6d1a4a35e40038ce3007623f26bcc15302f235b60d58d409a9b2f5c0ac8b7a91fb23f40c08cf91986012c94c4d41800e338c6a080f7027a35346bc8d8d007632246b64d8d8e461cb4025804f0a8935e66a68da10a5e350667c8d41000e338c33f872d02d6160c525c67f0cde1c6c5254d6d807619bc8eb811711624fc49224d6998ba161c61f4d5b90f6059a6a6c00719c6571467c8d4d18da05ac6a04d4d800e338c33f866f0e3635346928a4b82e2292a6a6c00719c6571447e8cf89a8323f46924a4b89321e249224a4980924cfa487c44d0ae123f60038ce302fe06146838563198521ee2ec85db29451fae07b94f48e131bc4326456380924a12160c5db0bba1c220a5c2b90ac5001e003814b1ada042c10b82131ab64c346a0400791fa36740a58d6d0266001c67c80ef121e043c16080d51b2e356a160c0ef008636740a58d6d026600cc2ed85dd0fc21f9c3f587cb085210b46cd84270a3a047a003c8fd1b3a052c6b681330066012c5248a4b0fce35e40038cc300821f1440282c11a820c5ca7d810f1a0e03b400781cd10f645ec652487b8bbe177401c887a858323f46ce8d791492052c0038cc302161cbc38d83310296042c9868d5b008235b409980330bb2177c19b949503d635346d1824d0581001e52587e70096052c6b68133000e350401e8d691a0e03c4875810e800f292c3f38d8d1ab623f46ce8d791492012c0a58d6d026600cc18b94fb021e341c003800f1ad21f1401c8805194a094c0e64d8d829635b4085930d1a8253ec68391d92b2d35e606a80d31ab64cd46924a4b91fa36744048a4b01aa03249808d5b1986353469dc21f052a4792525c03311fa3674524814b1ada04cc3e580411986011c6cd84b11b4129262148439085a4c846cf48fd91fa341c5248d2503024392524d3351ab623f468380f1029635b4099890f021e1fa4420814b1ada04cc8c4490f829643ac6b648fd829635b4875814b021619fc397866f0bbe177438d88fd194a36346a083331af234ec12b890f121a520c24c8a4b0b1629226c6c8fd0296042c34085d90cde177c98692b304e607aa47ec8fd02da349247ec8fd018a439247ec14b1ada363447e90eb862a35e26c6c5d90bb6081c10d82171b46356c37a844f0ca123f68758d8d249e215441488fd257e0f1c6d252bf9a82356c6bc8251074123f60a5810b0bb2177c9868d5b256607ac19b824d11fa353415f827904fe4b0c66152b38296042c92c524f829635b441e813306c546f64758768899b04cc109831706c5052e266814b1a4a36941e18d8d21d70624872cda1094e330a3f6c085013d052e8728d5b029613343f687d30cfe1cb4337871b02da35e465284990f120954066809f010a330c253857d248a170c6d250e582961fb43f185d90bbe43946528039011a4e7c6a08d79063205b46928131021e03b407791d7009633e2872c7ed0fa643ac8728cc3010a027c1268d7122f63502872d0eb21ca1fb49978d410796349409893df22f7095c6bc50eb81964afa872c305294a43aa647c2992585052e6478d250fda1f4c683814b194a43941e58d5aa1cb033497694ba8297341c872917b1ab6052c6bc80f10fda1f8c0878305063252946a0414b8296133407180390fda201409a81291b3e33e4226918b135e35341138d411af20944a64517b899a00e407887ed0fc608ac8bd810f026a04a46cf8cf9089a) (ReplayFast.packedGroup 6 0xfc3508bc292ef4dec1ce8976978719542fe48b18ec603d4179884e90eb0fd447d472d858e58e237ac7432d511a0607a82f32dc5194611c86a72981158602680490d0e19ec159454381b65bd225ec223088a18443284399843e0f141a842c1842e495a0cfc3171e2904260cf80070582042467881710a32334a084c2c1033e030400383ef0cfe1a04397866f0e3604240b8816f1a021e2468f8399097a150c6948491019211f465a8b7b06fe302c6914543833e0b040848171097a05bc68092890bbe17649cf800707de05c437a918f0cde1c6c3c485db1a76128c9018c70897b0b04084816f033e05c4397872d0cfe160c00387230bb2345c06380d5196a34a425e81130a2634b42a1866f0e361e24340826f1a26158460a941a8a8752b419b835682130b040cf8007021205b428c8cd482130b040cf872d0e5e042425e85430e5a1cbc0848a49058200e4060867f2466160c5e180c9018e21d42df844d191e1bd4665800707de176c6b492451162475c0278cc119b1323e0c58d029787001c25e8519196129260038c8f0a3233a243ac18b1a11150e9448d00897b00e42ef85dd14910b0643a80cd0a860b046478d5e8583365c43a80c3033e0b0469d83cb19690b066cb8bc30dea150ca4d82c1033e015c02d8059000e325c1e58d2d1a2a480c69383df0a42104425e8871001e53b264bcd97033e0f2c6784bc390ea0334067819f1a5235741e88db48a8721d406785431b6a033c0cf8d29019a0f446ae4543993621d406680c31976128c5e1814d089a150c64b4c9b97860f2c6cb4c978e461cb425385490ad52f0e43a80c3033e32d4253819f1a5d150e43a819f0a862f0c2df8c158b6234ba5e1c0cf033e34a42e08db48a871c8c3968bc30b2e150a5e1c875019a030c0cf8007182a325c64d8513000e176c6968cc91abe16e437a8d3b19f635442418bc29937001c1f78c998cfe19bc24c4c9790ea033c6d78c8f8a26001a60ac8750186033c1608cc7096236c243ac8751982326243ac875194e035464f819f195a327243ac19f193a21d464b80c7193e05ac6518c9a833f067c06580c5192e52cc43ac4a71951200e4399506833f323c06980c1033e21d4024808b1a7635fc6a78803182a342465581831b1d30562ef85d9273e350c00383ef0cfe19bca438ce72992093424880b29817022c655480381a6067c2ef8c8f0bb24e7c6a188751a76353c0d8808b00b20304a04880290d706c402c94ec833f03146528cc3191e177c2ec939f196e00e433b867f097e067ca858039194a177c64785d9273e031465b8cc3033e012c66280070dea33340608cc9181621ac65c821f010204f428b8cb090d7001c2f1950710d6201420683050a2e51fc6584c0b89b2136c0628ca51992323c37a8ccd0b52356a0cfc0c5198a001c64786f5199a178c391872d0bb232cc60a844d09b233242a28521033e302a60ac0c51966001c64786f5199a178c06085d90bb6336c664949b0a4230544cd86071972087c28b8d970102051c6584cdb818a001c64780590182332c65c95070c0e21c440a93ce999701349178d969987031465284a1199532966528049290e129c6758cc18a32001a652c08b094e3292655c299017d329664780c1194a342a37ac44f0de932960c180bf0532364a647c0d125c6034c6ae84a71ac11c262ec85db0e11224606881a090f710b43e541c788621f2a003c0072b86071a411c0db191d1e8e117921a8bd317642ed862d0c4a279a0e3c0070bb21774a9b81c6842b10bc92441c7800e338c33b80071a4a1e8c10a949702ce08542f4819b0e46171c411887b038d208e91987a30bb6321c00391cb120633049298cab009248cc3d1803f11221cbc33785df0bba1c6c4118ca51ad600bcadf8aab0e7a33845b34ca5994a001a660cd41000d208e91985d918f51e8e10a87a3000e17a41ae949703361c8c2ec85dd080a04742e39233104621ec0e391cb120222b4b0392bd23f2306243dc79b2c79208e2ec85db18e20d7443d87b3104521ee39c862d175a1eac0e348238bb6572c64145e9a92e066c33b866f0b9e17a437c887b1b911e8e3d18822912319fc2ec85df0bba079c97a840490f3081c8f28d3890eb034ca6f48238bb219fc00386772ed11e8e3d18007194a1cbc38d85df0bb2524c03f867f25ea079c19991472c66335c41188fd1b7a145467648238cee19bc41147a3800e524c03f867f0bb2177420292f5198651fc9e487230e5e176c2ef8205054a0d522b1cdbd29c236aa10ac0071a6a08542b18875079e21e402480d9198205140b88cdb0cde1c6c3c486770bb2176c2ef8cc303d60f440d583c90f46351ca4984470dfa1ed466f96191122591266fc5d9246231ea66dc03f0cfe1a042ec866f0bba09cc13a8225226e0202661c72f0bb2177c38d8cc3065d1e8e66081710d02176433785df07a209cc3d18cc383ce32ae03f94928f470f440d587232b861c6c3378cc10f1205c433b872f0bb217741978cab088e129c20087a32d7e1ed2655c6770cde369c37e88fd1b7a35bc6c38dab1b66358c655813b042e011c06a8255090245f2660c049007e19dc33f872f0bb219bc2ef871b194a524c03f844725ea35ac0f391d7066a03b41e883cf0dfa335c47e8d6f1ac633b465ec21728152d66045809302f523f62ed94cd19be4b443168b5890eb)))) (q (q (ReplayFast.packedGroup 6 0x195c340830b056e194448683ad075618b439b874d007a00fcaea83650626416a285c071003201cc28886f50cae1d34340830b007600f42ae850b056a0adcb1c86511222243439b862d074e0c34ae98313062a3bd22aec74d00320c2c01d803912ca25341d382e7272623fc42391db02a605ea285c071003201cc28886f50cae1a0418586b90a161a9ca6082310cfa157464b83a727b2240c4808825115a5c5c14289c303de323c4f287610c2d1576038801900e6144437a86570e9a0c2c35c803b0e6e1a3431695d10daa513c1d388d5127a226c0cf85e68a170064185811d00da01c4171855d0ca2142c488455d80e2006403985110dea195c185855d192e25241d382ea8abb00f431695d120860e9c0e5893c8a2318042888019143604740368039007a01c4513855d05c637cc48588d1229629322aeca270c02006450d830b0d7200e401e803f122624a49ec89f312061a8c46185fd0c3a1b5436c868f098215744c746018032286c300830a8a23006450d830b0a22180615a87c28a23144401c8a270c023844b1c8921125b095c85046018032286c185811d00da01c41718601125227ca300c06d0032047403882e30e9a286c185803d007e1a8c98986010bfa255c39a861d2ae624b2288c01914360c2c08e806d007600f401f80710a220ad417183cd065a255c513874d0e7624a44f986a30bfa530430e823d125b25ac1d3830d0626574a494d5d112270e9cab9896a8a23006450d830b0a221f0e15b89128a2314441858a270e9a242c3e188d0921724a400c8a1b06161ae436a890b195124a600c8a1b0d22244eb1c892092171b5436b861d131612044c748cf890242aa288c01914360c2c288803b007200f41368921056e375470183191961144601d8039007a0f3419689570a2237641898dd68a230c6418b8e12803314444678019121601bc01c8073144e244c1298e210f6615cc15c8e1e9227144418588cf0d02255c513874d061a25ac01e83ad07564132467c5110032242c185825104aa32c401c803d073a25ac1d683ab1bed144600c890b00721ebc28888cf04a63882467c90b00321ebc288803d20a9144601c803d253d11ee18983151ded00663fc8cb10032242c01c803f073a25ac93581ab13b6233c4c785892e0e26e200cc30b023a006401e803f00e21a04288895708f627cc5138697122617f43a6873b0c02081430e87170e3e0c344b583ad06a60d743b588e90f87452c9bb430d85ce0c3223dc5110d02255c185890b04661ae43b9869503964a2c3e1881b113611ec47d4495875640f223dc455007200f401f9055207637d437b86ed08f612544c745118d02242c01d803d007e1bd43d787831b12415478b90f30e6a0c440e583f523aa24fa188c773129227b418b83110e9a145c28893ae92171fe401c803d11b22482185c681023a24dc18587f9125d0c2e08e8929023a24dc37a892d0d1a1ac4367873f007600e401e807100e632cc485826d056a24cc32b830b0e9a18b4a27819f8626067a659c11d126e1bd449681cb0617047449b86f5125a1a34367873f0ba21dcc01d803d007e01c403989330cae1d3431694310bce3bd482f88a90a220c2a4c5c03d007e59ba4c3d14b253526063a6876c92f700e401e88d892c708f4a6049138d2e00f401f97368ca3248437a891684e31ac436a411d84e20474659865112261efc4bd803b0072005c00a816902f509c608e8cb3007200f44c7892104721aa41638270823b258c5138cb3131e04743df896a823b1a044ab811d130223fc4238714930300e401f8a4d119e286a4bdc6a5007200fc232849892c732cc4c386f50d0225244bd87bf12c60e74ae586f513da01bc03880730ae60ae487f87af0cae27a487e86251301261e4c58987196a1ec48ea8681127d32d608e806f007a01cc2b982b917021a0465a894d0f5e419a4c3c1cb13160474037803d00e61efc8ae87f9130e2594ae5839d0ae60ae48294cb583960474037803900e615cc15c8b81129a1ebc1688e3704a642fa4c5c98b2caa253c0e59655129e32d41ce8967260a1c7c9574cb5807600f401f904f0a323bb2659ccad182b00ec01c8c1499631a044ab4cad8b1a3182654c9f30c5a286a652c0432555328e01c803f1c76449c23f913a993f47f417d91f304061d8447c4c9d8ba2490a505c255208127fe2a987510ed925c60c58f4c8e5b3f0c18c8fec870b3e4473b8f44823b1efc08e8971070a00ec01c817d0e5a01bc01f80730a2a146487890ef11d716d42b9472d80de00ec01c803f00e63c346ec8f130906144c4ca8f11093616c42b943858d021cb44ad839d124d04763df811d002e0054b648168823b4dac08e87a7144d04763d487bf00de01cc5058965077a1eac2b9811d05720e1437a8a1a870b1ddc39c803b007e01c4039865713d24fdc2e889ff0e9e18849208f2522463ee488788eb0a220e1446e4a0b94161eac08e4a0b80e201cc50586570dea5b242c389b8941701bc03985a50ae6156401d803f141618b464dcf250a32448a5e1c2571219282e3bd803d007e4fdc505868b0d1e1a442fe897b122e27cca6b93fa94171e9c0388073141627cc3a797271786130c4c74c9792c61bd44b54c8f8e9e1894920498180e201cc30e862d27ee27945e18980982b06ac0be47c38ba21f0c40c928a98171ec43c24bc3807a) (ReplayFast.packedGroup 6 0x43a4b3c0f129a5259606d8caa8a870a542a143b98772327a4b1c2092a9913f627e8b60916f1d7445b495f85e63a7a4adc501166121362cf884c91cf0edc473495785fe5a721b8c0f506e1253e07a931a929b03d491b494981ea55fa4a0c0f529d524fe07a942a866b03d419a433181ea0cc23a4c0f50e9124f607a93e492771c6438d871d0e2e543a334c669168924de07a92c4872b0e941ca49338e9e5c9a498c6a117b524be34d9748925b1d54973492b8cea4b4a494c73b2ca1249e39f926692431cdc54547df8e7e1f7a48dc6732dd5244e3a695d2800704bc00148e784722dfa471c01508a208b491e410f81de043a43dc7050f2b184494b470581ea53da356c0d310f519ee818911503123b2224bc35b06a6040caf343af8092013c25b867b1236168c23584b92b421afc362849712622674a0e83ab0f2a24044568a1f2af2285c1d789ea892f19ec48d804f009212dc2d1846b09721b14ad0890d092e1ab449589cd13be238c48192530e0a55e44e347058c3e50a41f78491241225e2356c04f009212dc48d85a311ce4c3c0278049096e246c2d1846b121a239c248867b2b4212e435687052396240c4808885118620943a9802100d6100ca4289a7127224941d5916f0d220adc49088d691cf0124027890d0cf612dc48d85a308d612e433e86ad092e1c143a985d30b1a25cc4c888e727e213d44af92c912811c1648d804f009212dc2d1846b09721b14507804f009212dc48d85a308d612e4362890d004201ac2c689131309125e48d804f009212dc2d1846b09721b144868735092e1e245074497809e0124486849713be1cd43c44497809e012448684970e6a1e242fdc58d1321125e382804f009212dc33d920d1206230c40e87351236168c23584b90d5a56844868497013a4c149878939124a1a4411982b704b61b540e2861d0c3e17ec4fb491b924e246c49491510b1a25d2494c587124f246c4bc91510b1626aa490c6070da9246e6309151123624762c389bc92370124027890d004201ac2308913a7361e2233dca3b122619ec024804f121a246c4cc8491004201ac9cd8c42923716344f049178b1226fa489c049009e12e4230846b1332162c4df491180ce013c025806b0e2e1c74592490d8cda19cc25c490b831206447a448f3827204dc3b648e98312061c72b48d1809a012402583b306a20f3415448818b4e408a3e1d1d514751c0e26992a5096e530c9fe46f5868a1cca35dc4b328a90cce07a83328d0303d4a3f46518282539c9ed4617802a5492300c0db2586118414e431f844e1ccc18f93e50be2195ca8886bb09d915c611383250e061fd22aec1492d9d14460a688ea8a174d342d1449586a24d8c1aa44678e9a1d4c61e432f84ae0292188c43308764462185c0f5065d067e07f808328e6024c3df915102d10476353807384da09cc0dd81e880e30d54149835680df0054025924c80db009c2338d6b13a2126200ac681002900f6336867d04e900e673882831f9d0066740827f1fad005601c8019146e00f400a82b5007204743e18936807b00f401c8a1a802f06240c88f3e802b00e408e806f002e0054039893700da0d741da9527134a0494513875d06aa27c48a782fb13b615c44dc816912d6154c0ac936880db00e401e8a1b00e200e400a811d00da02fc49b86b30d922e542cd859f0b42276c4dc89a509f2289c39d85530ea21db447888e911e6209446188810f8216249d88525131e102423084b909821b5c2d7865d030a061cabe40718072255a01fc75d0776495201ec03900325bbc51b4039807a4d4c01c403d8f4e00e201dc73f269500e637a801913f200e451787370f5e2884316868d023a24ec359807100e6195c01d868112b600f44939639056a0f3436a88d51136179c0cf90cb06323c1a01ec11d00da00f4038824d056e072c17190428073006401c91d5132900e600c830b12b628bc37a89f9007a00fc2398311144225ec49381cb00724182188c473182a1bd4036807100e61b3c316865709e2328a185c019145e305437a89f900da01c403996af2e8a195c2788a21132a18b4651403980320fd44ca40198a221bd400c830b0d7200e418886a72c72530438989ed056a08f43468967074e1254502861f284e1e3a24ac511062200e4340894f0d4e530411e896705ce0c2c1d386f513da1cfc2e880190e261a3433e82312c720ad435c8773092a473c48189012662237c3af84f513411256288831100721a9ca6086f5003219f4039874b0eaa4b8421289a0862300e448e830b00320c4401c82b70e250c4634080390622253a1b2d045125a3842188c039123a0c2c00c851100720c44036811d00e20b8c01d803d03964114775903b062a40e41e1849486231bd44f640398a22142c01c86a712c500e61b2850b00e20064185811d00da00f417183ad092a142c288830b0d721a043a68071003201cc37a865706ca01b408e82e30aba18044a4873b122e00ec01f80391dfa355c188909a807300ec01c825706323752300c039007a1cdc346862d2086513c707909f06262f0a2aec06d0032047403882e30a221a0437a830b007a27a44a6891b075a072c24a43658a22142c038801900e61bd432b8681061600e401e803f056a58e42ae89e9129a246c1d681cb07560d9412a8df68abb144415a96390a1601c400c80730dea)) (q (ReplayFast.packedGroup 6 0x28826a7d09321ae1b448704d47a0163aa40c28f6e92d71d7c2a249278c5a276245fc2e7073a25ac45f89269a873ccc7c881851cc535066a0818f030606347214d41870a06040bf8e4c8deb14a437a49719a7e25c40bf8e569a7f3e644b88e7e9a7334e4240847d1c5934e688f84831c6534d610982172089262e28c8f7686cb0d9494f898a9a5f111c2784d2d81c22c0a694c0f50bb61d84a214d278472176435186889a4b111ca004d238376079268fc6790d0612e268bc023017d345601994b0899310ccb3984c89a2706e4307804d089617cc8cd93c513425452685d41528d115ae0a6856a92e306044b84b4780f62d1a684ce5f1f1606147974d0383964a2c932938e9a03404c2418dea99f739ec7e9827f1fc533ae33787809913036c0404c2f8be6511a5abc4610d8a12e255dc04b009a0d4254dc04d0446020254cc52906ad137e06d83d889b3137c26c8080952f19cc3368049009e12fa54ac73d0e822d5a505ca0b04a2095c7064a0b941637f2457d403227100ee01d88af11f52a4e12b85e30c112a2603c807f05c529f61298e1e92bb187c4ec494b92962bd44ae4a739e7606147354a6992021e3a52dc2a3093e1a22527c3ab156129061d28aba87070e0c46f46098c1229041d68a5a94832a6430483b314822a4c5398a4f151259542c68a6894e733ac54d860907462a4c5448c2f152a4a6c47f884712022214173936123b629f40a99161152e29a43a684c308d632142c18a7314ea13cc496956e985f1fe454c4a9395321fe454a8c2f120232245398a97153233ac54d87732d5a293c173873b18165c5c38b866d09ea4bc49b38a9299132a64644975714f932262c58a690b2e3222617c609074633ac94d8a9a9233413486283171e15182654c8ceb153624646178a692caa4c14527871d152e1d3467d8a890b0e29f44f6916314b6054c17383a917561e4452087f912022a544568609248133ee61795cb14d130be617858b14f930be67d8a970e7233ac54d874d0ee624644f68a5b1a021ec4b4c88f51b32293c2c882e70f2229cc61789009a0324644f68a5b19d60ea454d4cfb8b1a2a2267cc2f703cd33ae9a987a7153122e610b9248848711bc12146098c3a18949fb8a928a3f1d4445c88ad26ce182428f876899d351340d94aeb95d62d361d6957695d72bac1c99707168633a43d88587169933a61c98aeb2e465c1c1c98aeb0b162d0a629c73918a5339e39b889b115a179c3b581c506ba0c2a548caa9152229c2575d57915d5315e33a938095d755cc575970707262a1c62b8ce314e1315e1c997070b162a1a575caeb19ce315c3d883ad22d1315e1c98bed2e0e30e42c48c5699cf0e4cb838c3919c7572c66d4ce18f62161c0b34aeb95d60eb466fd1690f62336e2c38c6095d71a543fc97070726311c625862d26f6226c46a970707261fe462387bf12c22baa66cc6952605197e3a082e70cbd33562c9857e99a701f498e4ccb8d1e130cb974a07ad02281a664c2e719392d4e39e874116a52c0635a86b11601331e11d9570998b112c661c3e5080533062c180fd022d32ee0789274997303bca694cb7806203343e54293928e0a4a23cc68f118611e44654cb5aa4e0492659c04d037215fa658c2f3061532ae019813101a21ef2654c1492a59328e1d39392993f1a643c34c97a7164a6c3894c8f81ea4c7c33787889913583c518870298eb1d744f84c69827653ca621d279298a5afa5bfc10b06ba0cc2508c21d2cf5282615b896a9407023c05946dd889e13c213bc7610d8a5a048f3842526fe080411180150e52274423692f9097e113c06e8095012e1b743508276802b4dfc8f38223040210943b086c52d022dfc29f95c10246050c4d28015097d193e364864e936346ec25c4961856e58324a1c7752de5245601a8031136237d448a8961073a250a4fec031006e38ac70a87671c4d278e3488c42939341ac8318607206d26c601880351bf237ec2908ddc92ff03841714909abfe5682443c4f5110d03ee07d960490031d0c605459598d226c4504880114221654bac89c90b1a25fa400ca0918d226c43fc89fd006e55e44f18a03285e22a48a5890913da200458b4c699412161c2c589c92b9625fa62ac035006e1cfc2f54c4f863a49c412e4c43806200d46274c15a9920c6440487e7021d301e1058bdb862a502a00ac01518d12f0e00a8c88970f005463a4243802a090a50ac01514291dbe00a876e96ff00546034b61802a5d4a5a2c0152dc1248e00a8922966f005459b4b31802a456a592c015170d2a2e00a8c54946f0054b2f4a2f802a5782513c0152e39288600a929485d300541744a1b802a582a271c01509c515fe00a857e89df00542774a17802a575a4d7c015135d078e00a81e2940b0054a3c49f9802a48ba4f9c015240127b600a91e093d30054a4149e5802a45ca1cdc0150735276e00a938893a3005494942cf802a0b3a4e1c015252126fe00a9250937300548af49ab802a48b24d2c01523d1268600a91de932b00548c5498f802a460a017c015005d020600a8080919f263c24188ce931f382423e8e0693173884129905492f70054226922692ef4a3c0c881891e9d25d603f848b2a12077c20346ad808e1ab2495c04719f1198e3aa86628b1f00d42c746858d0a24aa4b5c23512ed1d1635c87448fbf0e743ef410f8252) (q (ReplayFast.packedGroup 6 0x277a827cd3719fe061466850498d4a37d2716d1a31c59411ea0b81bf2aa93ace579858715d13abe75984311d5d234e230961309690abe36682ae8bcf234c2f35043854246525f8d2eb2b72466c3934be597ca2fc2153c3ef000e0a9c1518486a083473c718d1d304e1385e70b848109064342714d0411c5211f471850418902120c88d4ad38cda19d41554a6594ca0adc569502fa8fa4ba41a95023a05e3f9c36890229bd337a4680503b946e5a6a81cd03901a6034485b50399fce03548114e819d023fca80ec39d16f5404e1128fdc9ff300cc9394fe3a8461b5a7f0c68d0d2218227eeccf903d93f6e8188fbd02fe3e1a5f8cbf117d13f5e80c84831bdd3f4e0b78e0c9f8300ac2014de59bca3f047f08fdd15263fa27e7c0c901aa3a5a7e2c1ab0ad136866d0902e953f2a7c3044a5b94b6025a7e1c0cd019e42ea6d3c213041a40da0d4cda703513ee609881371e113bae226849a9bd3120423e8de89dab095c6f849d593aa401a6efceeb1da90cd650283349b9f377c0c28dce9b47368c8194fb59eba061c8534f95818a032c6e84f138b122ba277dc5792be5381e7039026962b2c549a94ddd9bba430a775cf131df60c4c7754da781a2369a7a4c6a904e5399e09581371ec5394e7c48f5d0da23df26eed0710c0e42ca6a0cd411bb93696b4c8c0d1b4a045a6ebcf491ca606046eb4e539cce05fc7294f9193be26442c489bc9f171624542439589f20e5273cce791f363d3c0c690109cf339e47d981871e7939e60c192da975f12b45d74e5d83023ab2727ce791cba06040bf8e4e9f0b3c0479fc519215d383679f8e0c9e8b3d147384f6f889a13c279fcf3f1cda061479e4f3f830205fc72d4d099a123cfc0c0817f1c8d3cfe738818b1e7d3d267a48e7b03163e52720ce411f413d1679f818b1f153ce68c08fea9c97061c0c48e4a9e6b12c414a861a980f03bc6034f33a0123d240c68f949d8f00cc9244da19b423b1a797c08d01653cb6337867f092133e667c83309e3b0d1c1594cf999f20cb278aca0506612c563d5856896272c4c2618b149e273b5418c8315207136ae0218daa9e1f3a4c28c90191fc21b4480943e388920f8a785c07f1e153c3603c80750add3c2e03d856e95ef577477346278c5e189c57b4d07a91e341a783c4612bb139be13e82811cdd3c1633993229dfb19b4b924e158e7623748de4be58c5a18945f24e039c06385277ac1bb03d53bce3468edb8e6e5164a304327aa360c9c0b44ed9934a12e276ad03b211a0c5c77e426b87764e42131c26b04c52d3e36797390c5a2d3a157c2af0d0e12e2768c4370862445a396c72d1daa3b641898eda96eb2dd47688f0f062e41425baced1062a0c4c7794ab78d225b92247cb75091e31c2529cab7056e18243168a52956f2ad43168ab69da341247828319218d3a2e023804500823a2a766c0251da10c466378311225610ac88e4ea7830e06147534dab808e36aa70ace151d9a04b476c4eed934a12d2314c62918de1f226e9c033006a00c46e94ee7804e58a2716ce2d1fb53b86221929c9a87118425c4311885a0c42637c62f0c6e189c63743859a860e1276bc24b1da300a40b44e9f806600dc78e4e65938601dc0f6480d8cea203272ece65030a3cd2485ce5312163db26cec0d3087649226a0c0d11b390e161c28d411cba06447964e939d263b826eecddd1b3939de0bf81871f61380e0988e029bbb03546ee4e2d9bca3f8479f8fe91c5a39c4018812d086e39da709ce9f1c253b3e76790ad085642c2767c437086242a274fc433087642b2749ced70da23b9a740cfdb0da23fe21dec3bd06a139de3e480850faa545a731d4091071397e40281d09c5b010c7164e57809a087c040472d8e5a0c5418b8fc49ca312c48594e4d9d2e3e840c58f5c9c873fac74b81851eb939067f5817f1eb925de4bb8ead202206147b94e3b8896195a719c675048208e49a04e2d8082390a6cbc21b1b2d389e79c81871f5d387e8129013203a541c7e94dcd81a6373270ac133026204a47a046298c7218c43148c6e991301246444e13a17210dc8554d439a82350c0c481871c81383e0ee8377065937ae112822b065906a60d48e71018637926e5ce0f1b9637aa704ce091cf5372e06780c91b9537ae6f580c31cf5383e06580d3018a373a706cf9b1d06062c7a74e0992164022703cebf030a3df2701c13702563b3a6fec04901ae02026e6c0c51d7d36769d593a91d251b6e2d490b48db3111c6ce41a9819603146e641a5834a06a404046598db6196436c4df98b5642ea6cec0e31b39249634889249beb51742784df39f6a409c0bf8f7c9b1f0f740a68d8e9bbb031c73d4dd98caa1b0c04046ab8d56280a21fc04f087e02026ebc1851e6d3756108917c9b9309540534db58b5616a48994a9f8c5a187c54f4daf84a6029a6d5c0411ca1369e06380cd1b95369601180b29b473e240c28eca9b4306147c24d9f830a3b426cec3272aad0cce2ef866f0e5e4d0419941c7808e071a6ccc0dd1a5d365e21e94be9b27038c2784d8f834e02026c3c77b0efa168a6bfc6790d0612d237ad47f01ea1bd26bcc0f506461cca6b8c2652c4535be6b78d710432082c83a4d719ade41b410790949adf083410d821720dd358e83b820b212d358618a8319208d357e344857b2c4d35760a18a149ab7086cb424a2185f6) (ReplayFast.packedGroup 6 0x65e35f846b0d3a26e2075c0eb03aa065c1b686bf110215ec62d81650efa06cc16886ed0d120b7443f830a83671afc440857b02c23bec0b287f90efa0f4c1d983a3196234a40e2887f0d121a5c0d987071802324c6458bb118fd06ce48192530d161a5c0d98259055e1cf49a442af8b1a2faa12ccbf3271e31c20d9cbfd271e31ea0cbc1d518b63ffc07581610ff2446491d8197079a0f0c1ae86bf02a606cc12c88c70dfa090411789e906860abc1548409084207bc633913086874ee405e935a84b327bc56993b9017a08849ad41b38f220e3c0d9419781d607540b088810af605943be819705a20ecc1e941979ffe1fe491d88811df6316c0a987f90f221c1c0d986bf032e286c37683c72b8a1a248ca8350832f187488c86bf0ff20f4c37e86970e92101c0cb96db0ec20d0c3994197a50244c493e9283032e042c12c87390c4241b20cbc90311762bd4480888502fa39949dc8ef10972065c204916f18310756075816109c20752443ce3522424194549913c89c3136c27089c30dc3051c8cf8377022d09665db8c7b16ce1f7c55541d5a8ea0ecc07584e11386136c23586e102ca05843be92c303aa0964aee90d10afe427c2be8f31037e1c94aaa46e18de24b5a12cd5c509c24b0c2508dab1e5e136c4a3825883ab0dc465889ab01020f740ea824b1e610966ae287f9022e01ecb9894750746054c3fc913103661c1c93e928104b20f748629471053e348c8e389c914ea16a476a42598ba61bac798824b1a4600b448a83ff0bfa065c63d873920d9065e3108bb716ce096455540eb82c21df434e82db032e221c4408efb0af642dca9f86bf04761bf44f486e10962111418380ad01d5221e0cb84db09c20c1e1ba83730101065e16d869d02c21fe43be83d307460c1c4408efb0af642dca9f86bf046208ec37e89e90c3a065c9b686e10812306c2b68c8b1622309435b888698371c1c9d38901190e5b1460d46e185b61a7435f86fd09720fb4a6293bb11b1065e16d869d0d7e1bf430e81530ff251141f684090842111432982292c4a449c38393a712062fcc0cb8c70860f0b6c1ee86f107a60e8c0b081530ff21df423590eb09b608c411d857f13d23bec25083ed128e101c18397310e0e23fc42391d10b1a2dea183c2db07ba1bc499b83d32a7e08ec11886e107461a7412681530ff21b3c70188d902fa077c2fb810b022e46640938d6f2e621c1c940890111fe22b4423912310aa20f489d92a317060c1c5db4e03a66e09340a9826302de4f3438b871f2e620e8c3839281120223fc45688472246215442b883d1056380c4178349024e35bc8a34e0386ae380c1028207228f44ec6ef92a70e5944ee5b3836318a506ce3c881b30e0d1e461d48790a26b10b4a79438f8c3a1bf434b838e8f230eac566438f8e0e24041c788ad174e2e0c5db87370eaa4cf2383c79127161d54610438f920223fc4568847071e44dc383870d166a4cf42a341b3920223fc456884703661c1c1c78b1d0e762eda0d9d135226e2e0c0d98bb6a26f0b9c1c75135966a06cc5b3438fa3b65a0c1c75131962e2a845ae8f8d190d44ae39b876aa24f1afc5888b6b192630945dd8c7f074a0b9c39f838f109222b40d9861d0c421bf464584a1128d41b65d38afd20da2d52891c39f25460e82664c7771991447e2048792a23b40342d4910ca237484c36e511980f201f488bc117138520beae2882ea21f09048c244eb8d7e11ac3be84d50d361244b5182a70f41139627584e50101438637090e0a1e306ec11293409fff3ffc2d485ab21ed43be2d48f67030a3a82872c23b005d316e62d902d0b4e409a440d0e5110240a2875c77d240d43962d485ab2261438637590d781c6280a868d0310b5244fa7ffd0010b4e3ffa863d0030b5243ea862d0ff0b52401a85cce7f03223d32798c6e11e6142de34e91eaa16b2cb47c68b7aa1631d348a4506f875241ba84dce3f04fe3be2514d09b1451329e003848308fa329a857c5870b1a2f52856c00707de02c464c4f8d87523adea208c3b27153abe757843708563ada798c6eb0d113c4e7898ad89cc33cc473081851f1942ae228844d0df942a672d827f1eb1427e35f84bea137114422687009dd711247754979938e0fd44bc50958b1a2f4a849c1dd01014236912957485f3012402784b685a7080401742cd859a0b4c04042dd85ee0be4125892285af0b5c16e8080a0ef1dcc3a992c723952f465e883f5186141d634d96dea0df0eac564506d8e8a4b22835c3a917652c2e5da83a51615418e2c38c449ee72d9463c8bb513b22aa279ec18322290a6e89c85ab20610a3e147829b0d110a0693f827d05023a3a69fcd3f1e7a06340c78e5a9e7b39b40c88f3c9a7f3ab47b9818b1f6529ce4b88a731a7d34c6688817f19fd289eb898a269a1b34346985061856e2982821c6832085417ebad9030a0a328dc1aa504397864912036c0ab00d9125e39884969ed33da48014daf819a36ba4b8c15312e12586348896087330dcc1cc4d0784124f3a04ac09520851f6e68387da9da310ec768426b8eba09aa748c2092b4d118e231971892b711a44ad4e718d664cc26cac737275919a6330866893e71a8c4f94b258ebe2c92686cd9503063432723cfd91eb2061474740179d22005c72381871ce133ae0fc83568d071c6c67546798cf21a0c25f491d923a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1344016817d02c2100c08b95db168e49a4af14293800612842bc81a9018e27b404789e90392118c244829289d316a40eb429388ca12943be8689094205f4ae282b502ca1304ad984e923aa0f5c1d1828f0526431412595bd278a32c42c085fd0ada0b748a045fd871e240c461848f0cb11606a0e871327fe16a495a44e982fa57141e384e18f6a4c14157c7172ac506a6063816502c2000c4f6808f0efa272c0b781c9005a3c5419a848d0162272c26084a509420d6412081bb037e562c5a385fd0c32049405882b502a606a48ea83d70746431491d8b01071e240c46182af1fc21b5a157d23b09c20e3a0d4c3c706a1031e001808f066a000c26b84d1018e119404781a909321a943da82ae89c323fc4238b63226e2eca0d4c4a50006135c26880c702fa06a40b08465011e1df4244868909c21b841ee44e182fa058437083d3053e05f4ae287b5260a1c5c38f835686870d0c7058257207d0d0e12a82511bf5031e001808f018e0cd657782c38f6a43420e1c5a90a2a3b920a8cf230a324482063c003091a023c0b780af139606a40b2815308ca11cc26089ed0efa15e425284a107da13440e48359048221fc0df81c1066a070c183812700f606bc1e9815102320d3427687330e6a19541e983a30bfa031c2b68b0123ea24143fb85a90325031e6b78ef1018e13842748ecf1d5e0d0c13f81f1101e209c1618c6f193513a66b78e8b1de21f143de8861101e182c0f889c129e6377c2c084e88c1741f4842907f206a0f7cafc4581856e507435b857f0c164b4413f8ec28aff090c63c44e98f9220a430482bf24461acc7f08a9f283e179c86e92471e49031e06380d1018a3a52063cfe5018e39f2270cd6f1d1613847678343139207c44078839104e0da4161862721b913868d8806321a6437486a880320e50d0e83e84372109070e05782af02c204940e142af860e0f720e1c3070385075e0c381891ca9070e1ab8717260a1ed20d4c16123ee576c05889310476111c0be826d09ae30a408a90928007023c2358cd3000605dc0bc85812b8a33044e58d9301c61294253807f089e06a40eb9623004a38341e681c283af09a44dc41a98b06141c38e817902ee023c3be81a9016600940eb969907ba1aac3fa85fe83af571415781c383aa1ed4abc81e6835305dcae293f30f6a3832001c08f19a6058400181a921a2129c09289768353000c0478cd302c2049423581a9094e12a406e857f0afa34bc36e92c30e3a1cc439281c3079a0d520e1c241218e0aac0dc85ff068600645058a75110d06a6001808f19a605840928165035234941e681c90386138417482f70d9a090418581b90565070e016846b0efa08ec0e181b91962045c0be82690d1212942be872520a1070e11d846b0efa13a408b817d04ca09a40e186890e6212942be41a98006023c0b083d303520db427041c988d615fc4f48579039106a600183d3011e058423581a91396364c22781d7088215fc2be84bf0e3a1c94336959312a24bfc19b849683af023c0b0800307a606a44e5846b0efa15e425284a107da27a411d86890d4e1ed20d4c17d0fea09b2001c08f03ae0ecc001419d8276365a00cc0e31e5d000e0b084e119a6049423582e905e60db4658833107ba05bc00c84a7000500662be8cb30e4a0d5a001c2e9035232c417980f5060a0e8c0a9877d0af21284694873306961ed4abc911b1ade000c2b680192d7624540ce89fd145924565878adb160a2ec457f419d9b5627044e494f3026e04b47a540199d1a3d5c0c28fd480070ba488d84c1003201fc223800280330ba488d84c109e2101c03b800383ce06bc48a8003006e00c42ca8e250c0e38aa001c38f120a1f046b78dab0352000c38381f10b5e2044407819d21de214c41c87bd07420d8c76782551c31000e1c789050fee1f046b78dab035227244f785a91c5a064c001801893df16bc9ac89c093933b3c13f8eae93833a6413f9090922b0e3c48287c11206209427585af1d1a06147ab44eb89d61c1e2ac854d15b913ae53a88d70ab21c4a270ccd32232045c6c9817c86874d543da41d783ae0d0a1c7cb0123e9075e23591c106da32c450b81d70af212844f481972e690d0e0478cd302c2045c0be8d9308d60d0c868857d0f6a1c74984434382ca11ac3be8579094a065c13189e9146e08ec0e1868906761a9c1348ade85d32a24a0042dd991a0b7417481851fea0c4c7e442e99d0e0c4c74c42dd9ebe0c4c7a94003887a04bc00187cb1fe220fc002424397461c4c75b8b5083674b442878b1717022a7c1ce8b5a811f27b40474197888e11041f640eb8ab21ce428d408f832e2204075869b2d4602bc9878d6b03660ba434d96a308ca1df404741b381d6065c987869b2d4602bc4408d6b08ca12443be808f05a2443c83a89e9089613ac18383d2811f561c35f869b09225314047824b0d0a1e8447691911462190482387172a9d065e26a80eb81d605e40bb81b3032d075618587270e62090c2c1408f8d12023c43f419798b6065cae293b903aa0abe1e1838484b3441c2d5900a83ab1afc0cb846b277212e4a9785830e62571412c830b03a909662c187250e621c743be8259088a21ec1ab4259ae4227020ead3b92b8a3ffc3fc923b2e064dbc6eb8e4f08fa42d20d9c0eb02f2038c3be846b0d7e160c28381971406438437784e107b9) (ReplayFast.packedGroup 6 0x53145ab864d058a005c27486d11c11031e0018c5b011e1ed4abc808f0006316c0558af10f6a031c440857b18a2316c1e18fff13da0dd41b683732bde1934162811d0e2650740d4ca9d25a25ce41ce8ba2818f316c1e1825915e227b41478c5b07860f34440857b06ea0db41b980c7023b058408b911902fa195c6fe82c5065a1d840e440c7a6121a9c08e87170e3e5314056835b01020cdcac9826f0972106c8cc40ab8006316c0478243018e02ac00188810af6023c3be81a903fe1a94300838883ff023c00187b518b506ce1d48a5e8353316c1e3930f168e4e1427040c78006316c047824307a60ecc00180ab13da023c1e983a3261e22042bd81531ffe316c3da9655260a1a9438b871f2d4612440b794c507de28c45ab864d058a06a406381b3191a0e745dc8625162d06ce32682c5018e3ffc1c78903120a20943fb81b303de0d5c08c882f032601ec36d81ed052506ce27588d703662b1455a82eb15f506a638981a9153a1a542bf40ab8006316c04782430006316c05583c704b222042bc857b02ca3ffc4f6808f0f6a0b7436682c70596286cb1195c504563f84120945f059e0acc2b6833503fe106c79a8bf10e961c9c71d861d038a118c5f68edb17fd118e2618de9030e3dea19ac64d06220b12159cfe11436571436682b5110215ec358833503fe106c79a8bf10e961874a13920c84830b1c50d95c518b60f1c4408335058e1b342bd8161223256c40ff84b12e9507fe36695a1084227a412081ff05650dde1018350866b1934162832d052a0d42115c77d066a2aa45da839d16ca34a4115433586a207bc2a182032b423204a0e42dd84b222042bc857b02ca05843be9597051e0b749f98a1b15125714ad882c51a520cb612c8be509d2130c70442dd84b20b74ae28117168e0abc98442dd851e05f450d8d7104d2098434486c50c9a0b145f282dd09862dd464642dd97ca0ea42618b75149d0a3e8378b0a84b309642d385a9201102ae001808f051e02aa156cd2305590a3e62d8243aaf21ed20cac0f5288502ae05583d30006023c1d98c5b0f6a05bc440857902c21df417b81950ec234a488c811700f6195c0e4c2dd128d06560b0816f18b61ed41e983a32b8a0bdc44085790af63ffc326824327e20bcc647874b0392031c0ca856d122a0adc36d8fe4832b19340a9838f1206241446187f7051e02d41888db503290c462c68be4851f19b4486952f051e36d47eb896123262b52147cbe50986340446782551b9d031e53a80c683931a2c32688811ffe1c4ca0e822b2716072458089031202209414780b509620c441198287051609541968db51bdd0cb638986210c0e305c2a68e2e8623182454e8ce6851f1c4c9c58901110a19b44869193081218848b78c16848719340b0816f18b61ed44f683d30746571417b88810af63ffc88c8117080e01ec03a81ed2586090c1478a750e0e0adc36d8de4851f0d0c063ca9f018d090e3268713051e5074115938b0cda240c3c488bb0e2e1c7c1ab81ef2e22090c30442f7a2d609b49f9823b18510b166da90250b4e40aa0d4c713283a06a4454914b27165d347b941a98e2606a42bf873725a2599a0d4c609153a4b52055c00318b6023c3da80ab065a4fcc7ee8077138502ae001808f07a627b405589c300ea4e141d989c300f2220462d87b5080e01dc32b8e6502fa4ee41d1857b058a1c4c147866d0d8a1e24a0e822b0e2e1c7c8e58357120607bc45d88e12e2206a2147c4b9051e1d8416ec421012208044f4428f851e08aa162cf0f1b6a1b6c149ca530da22dd2147d41d0e26464c31081a984862a72055c00318b6023c3da817d07a60e8c440857b02a63ffc3be824d2612314405687170e3e4b0c6a080ab04c60cdc36284af06ae1934417807d00f6049c2038ce5035e06a42b6822b05263a7c894908129de44ca0d4c64d1ade3a2c6a0838f11fe211c0d48311051e130c5f28db51d26146480c428f9d3e018c3e488731052215470f9123073e1b6c11b82be83530e3c47f8847120622ec3268e8b1a82507438981c9051e06a48918237073d06a642b81a91056552c01982c51dfd0a3e7458e9f19f636d436d8ed12939072656b8bb115f106a642a8857105606a2055c3d313da22042bd8c5b0f6a31440be80ad25863504984871f0e2e1a9c12683a302a63ffcac9826f097208c411d84092a5e27a4210864d015620bc1a481271ade07242b6822b051e0a4e2618be5018d0a3e5ba8c8d226508aea0e871317f62ec463c41c98c9a3bc41c7890311fe22ec423912310aa215c429882b0352072426184c717ca1f148c98982839320f45ba894b06c618a486c41a9a83a0b1457a8e130f9102ae326835703de02ac2b682dd018f36d481540ab8c9a0e3c63388ff0a1e2c5c4238f0f254636d45a78b5a8007023c00180c722c605dc0bc8507015e02ac0a3811706ee134404040aba2c6141c0bc80ab0a0a00bc24680af02ee1194b66877d03520f741eb828f15122d1c17b8116835345843da40c78006023c06384a70669031e001808f0efa031c07481a9079a08ac86884a509a2467c0be89cb01620d640e482411a5906a60638003035205f4ae2829321a24bf41e387312acd0a4e0d4817d018e03a40b08003011e1294268829305ee118c232877d0d4227cc344811704822d1a17bc2f7022a0c2c112808088c7)) (q (ReplayFast.packedGroup 6 0x27165ab89c48dff27ac7e886fe93d727ac3d985db0bb219345008b578bb2176c4434a01800e144c6de49eb96ae001a2b1cd8d0f9a013c02585d90bb626744f58a0125a2158a5d8c0e9089a27e25adc3cf07920d5237fc6770bb219bc2ed864d255a1bfa4bcc0070bb217ec4bc4b578a2637025a8c0070bb225cc1fa899a969f01140218cf292131b344844b4580d601942784b338ad2000a587d1a719620d443b09166939b10f4ad549c782ce271c31089cc8f9b01ac03487cc96172c2c68d812d19e12c2e095813719e92c1634d84ad0d7e129cac186fe8dd3442c2d691108dbf1b7c3744aff85be139257dc12d026e3d3a56ecd8715b92be634b91b695eb1df48c347bd8f7a358a20dc41b0312060c7364aef9da6061471f4adf95aa087c1a84adda40a168a56bce6115ae39cc0c58f4095af06040bf8e48905f20bc1aa4ad586a245541024ab5a1fe169c87c41bd8e3e25440de4a9f805a0ffa270c4e122212a76213868495271d8c1ab4a7d85461aea53ac74d28921db2529cb7717f60e9c56b4a4f841e071a516c76320a1285e7ca87271be1282e54182b715cd27f68308ace93e71ae414342818502429c83882831d2d18463088ae093df17bca8844958ec61252267c6d1099d27268108767204927067f287671fd109de2ed8276932b3e3c2d68fa89307358477783131e05253e06a92b8929708ec4e840738d5201ca48ac1cb0d2a097245fc8bf13b1231611988c48a3f189428f88d51995179e34685e6921b0124027909e91bf136477642d38ec2251c048842105a5233e493862d117f0e8c45f47818d321eb43c048af8c5a3bca455c5d320ed225e2a78c26910f123cb0d48618f660c3a42bc2e71c29214e27a8cc889f7175427d88de905f58041ad45618c5a4dea237c47108de1584017466385ce198a415c1491dc120a60649608812b30ec04a438997ee5c2a161c2c307124032413cabb20a1200e019931512cd1ef6106821720e11c9e7ca80c31d051c860dd893c8e0f156495b46e1844e0d4236ec2170432432a36dc22703c91ade2c6854d0d6d026604c8ed6871f0e3c79946b78ab22f1a355c5590a9a2cca1a1c3431f2e402c0c68f4a8c97253c7738f148c53349c11c948a855b1b3469185ed0d760ab2313c8af2061182e1148fdc8b03192c324808085ef0bdc2c0900a8c033cf481845fd888e4bda2c0c2f71f2e063c73e457f810e02246e8449f893e1bbc3729582891303c4244457b932a55522b8c08b298a07f401742ada8fa0ab2161c389058515b68868f7f031a3eda275c4b50fe212da274c7250e6233aa270c5a72215131e2258a9a851b0bcc19841bf837e0a3412541d783ae22aa244c31519790d6600d801f0162092c1ac44418882060c44b44419f620624735438987121102231c2d12b2d110673b8f3a88373e6c741818f20210e3e1c7818302fe3db21c7cfad030e3cda137c6e504dd0e260c1817f1ee10d0e9948e2685ef0bdc7d781811d510bde0c181891cd10b1688a81871f0d0ace6cf8e3c80070acc00180070b46144c6dd42b39786000a121ceab1ee20614806422b8c5a24da0f6c3a905d5075639b862d0d6229345d6890306ba230ca1e83d283870db46018cb083271224b46415196962a3c1ce8b9c823b09941e9400380063182063d5690325000e001811d018e05e40bb88810ff243440a883c7223a070c0ea965528fe0aca0e1c1770ef21a9c13083432a020e120a8c17711021fe44e590c72af2090c0a881d52caa51fc0e18117005207ac1158fb7205205fc7bf41c3848601f403d865703da070c115c5a914ea09447e541c3858a070c30441d5a7ae038c6698d93277202cc22084bf004619b49f8811682a305dc44087f901624c249f98cd31b26045c03f8441005233949fa959318a2531425f4003823a031c001815102fa03e444090d10ff2075411580f9078e03a41c481172caa4fcc9f8957728020ba433982f6871301f48248cd285ef1104baf916c858b448489e85e320c907564409579088e101cb2a817d28fe03e435290d10ef208ac1e3860103a908ae11590c70ff255e4121825505ee29d430485870589054608e80c70ff222044e5816f02a10d0e9f8947e866b0994809432d84364fe20e4c1c907a50b761a1905314fa4272162ca8115062e0454342b385660b0e7cc818d1e990ace0c185a91f6d0a4e390872b06a909be37782db21ad090e85e85a91fcd070e85e825120c905460e1815084831ed41ec422b9bda16a471a41ff9f1629ba0ead11d09d242e2063c0c70006168c16140c78006031c2d18880818f1354063411d8006168a063c003248902561d391da811f111c24c40038006316c047817702f207fc8b08095079a0f0c06393b9023907261b68116823b57141c240c7828e55e49f9857127ea330204ac08f03fe4584abc817902ee02541e980c72772588c012939f03aa51fc1c240c7ad164c2204ac08f03fe05e40bb8003012902ae03c974e812b4584abc94e52b8a1c74398872526121e249dc890d012a0b146678356812b316c1e394e50e4a1cc4a7e95c51ffe0d5c8cd80ab012a182412886db1e8902ae6eb85a70b563f2204ac5e31c9d023e001888118b627b404781650af615e40558af1079a0f0c063930f0f6a55e498286a50e2e1c7cb518491146204745a295a1012a0d6a08ec259051e) (q (ReplayFast.packedGroup 6 0x425ca8694f51f4203dc1a481811e0241c43de8e97008a2f9425384b1217642cc216880321412f9606984a721752f265e3833d214d2f1e0c18fa12a1a43025e2cd65027204dc0958131217e425c7ae8f01127703dcae28341067224ec29487329783162c61b4bbd94061a5cadb4b6d845e263a590d14302cd2b4611982b71ce12a660ca82f31531298e2a68c62895712ac50046278c4e3182529c6250c3e2e924c4cb91150a0e745a04935889a16f42b9485781ea28849c0485380964a1a397d5c50bb51c9e0ac84f72d0d0e1e3c587f90e4e26241c38ad116510e1eabc87f90e4e25cc397854f09ea1d543c58773070e318442b88530b0e298a42bc9012716161c1d48a62870f55e43fc8be70ba21ec4b8b8c0b181a19d438f8a6b27022ddc42b8cc905ce08d41ce862110920e1c87f8bef074624d4529472792e61cbcabc8a4d120222b48ce872717c9263636292f08e5f25ccabc87f90f1626343898be915a21cbc5bc9707075a337c5ea4ad1aaf2176cb4c96ad27e62ccc1e495c503851cbe27a875516563324480872e94c72ddc4c489ed17a50b4e4a3804f05a5214e4298be692e725cc5e487b10613298c3df830894c731445e58bc916da2f1cb4c8b21181a298c1d48c5117962f241758bbc86132b446368bc518de2c846288bcb17922f1c3a6957917820c249bb4c6fad322f22636c7f9179131463328bc8977f1d3411593d892e72f243328bc912e62ef63fc8bc492e72f244b99579178125ce5e5897316da0ea45e38bbf0c5a30ea4b9cbbf12e627b42c38bbc98771d349c58c27a746490260dc68d126517a63a785e8983336443cd8db8961f0db45874c17879a0f2c4bb40918ec20242601cfcf019e53147084bf795fa2c245868b8116212fc611f90e4807339bc01c4bd1969e3c725e1c5650ace26aa300c6011f792d5e5ab8fda97631c7c1a94baf934a0de401745c589ba17125afd10d220a145c78c44ed8d8a4be4a31842509da140c4d24711846e4d84388894296af4b0c82f4af5adda417a003c00715e929f60038a7c8dbf001c36f4add800e2b72582c00716092d4600396a686b3001c1ac42ad800e0ab25a7c0072a41127e003849e9617001c6bc4193800e064a533c007221d09be003826e94b7001c8754195800e0652525c0072a4529260038a5a946b001c5d74263800e098a37ac0070de928b60038d5e944f001c6854a07800e344a501c007140503ee00380fa8ca3001c3284487800e121a35dc0070d75280600393c4863f001c18f48b1800e22c24fbc0072b05213e003884e9247001c49149eb800e56324f3c0072b01231e00388c6938f001cac3494d800e253214ec0070539271600393e8930b001ca80497d800e543a4bcc0072ac123f6003947090f7001ca404879800e4f9a43bc00722c9025e00380968fb7001c8d647cd800e4692344c0070d111cce00387328f0308dc951476b91e64922397c3a9239d0ee6526937323960ee457347278d8a0df2391c6b10d6a320a38dc6c12e291c2643b955a8dff001c96c95228df74e3426646f9a5b20d42341c2d11ec90ee61dc8c3c8cff38c48e542b385663b9233bc6af14cd19be98b90288bd3174c31288568bc74fdc58b45dfac961c4a2eec74d0ed511062ee84411f32063c73f45dd888240322edc36d0519106e1d1841a899f10ec26745d9957628b21c4c389096d15c602485708ac71cc451344cb813a1c9a24bc725092d0cce222887a85af2aec81d42cd9e262bca084c2131975001e337871b0f120b5c1668109000e0fbc4bc891d193205b463642d785ae48cc19942d782120b5c0a682cd299d0cce5e182cd000e0fbc796924485af29245e182cd0212001c1f78a4a859b06ac084c00707de17642ed85df059a01a4026804f0f9a04249018d3313ce354c0f394d7141d042616687cd00ce01a40358109000e0fbc2ec866f0bb6177c19989c70b520b5c85693410ae61f34027804d000e17642ed8d451aa2178c4f342d7859a176c08485d90666271c2c682d686670b343e6804b19fa01240c28ccc859b042400383ef059a132c796844d2972132c00383ef215a0b34796844d021219bc2ef8563264e15cc30e9341029e0ccc66b91c511f9158e0039327146a146467644cb8212132c16681090e3615a49889327146a34cc2b18db31ede45443c192448ac716ac63042cd8212001c1f7866f0e360b3463085631932161c524948718da1e242ec85db189235a43108c368ac7042416684cb98c2163400385d90bb6161c2658bc317a1132e5e190ae859b280400383ef0bb2176c32691c502120b343849042859b0424a468c608213132c08482cd0cee013c33f80490b6212fa166c0070bb21c6c2b184e7059a0fd43c089f68ac71f34027804d000e1c8c33b8563140217a42898d51140d132e5af810885af17642ed898d130a18844be42cd809e1f346c68b51009a176c4c689850a9e3542084c1090f621a0a084c2cd021227ac16b85bd0cde19dc37d8bb1089a26ac391872f0bb6177c0a1807085af16f44e242cd8212176c2ec864d0cde27ac2de8fd124d904264f585db0bba1bfc37c948f2eca110c6b68567000e0fbc79687db021200dc33b866f1b8a2d5c36786fd05ae48d41668d3b01b659fc43c8b4f13f2329c58584cb1b612f465e88621179d1be6a5786ff0cee19bc4f585b30df2) (ReplayFast.packedGroup 6 0x134747804b1cb6019c03484071c7e121c7ca80d11b9a009c2858e89182a0934265450b80ce01a413284cb8db212b2243c3050096396c2038e3f021e1f9c019812b009e3ae40268e8f0042293c76584871d124fac256c5191d69121e182804b1cb6101c71f810f0fce2024019812b009e3ae40268e8f00ce01a41f4820903624b940e886ad0f9637442f08ebf0856564475a4407860a012c72d812b05ea3a740278eb9009a3a3c010806b064a3a2420384871ba2095c972858f100e10ac3ea8eb50dce029a243c04b03363f4a203c19b1f2a05bc0258e0c85eb012c72d84870a16101c17a8e3e880f012c72d840702e205bc741817f1cd9101e6e88031090e013c75c8021095a132c2fb843108563b2c75a93eb2a6e3a242f084068bef142c026804b1d1e083472d812d07d253ca256c50b090e012c72d812d02d639b4079811f0fe621048c484ac8a770f14013450b8a1638fc18a8ea48a170c145b844ad831a009c1e28eac890f012c72d804f1d721484762851d1839114e5b88e3e880f013474782090096396c09684071c7e2dc418294cb0819101e18b82f585ea49821bfc20d19490c6618c810e861f10e409d87c683771afc4e540bb864a51f202ac68102e5009e0138feb01760c3c72690c1094e01543ea87ef037501561878fa1004e3fac02a81711c22021c20390ba83770c3c7d080271fd601540b88e11010e00c405d8e4d01b205147ae818d214e0f0484b812d2182012402184a7096242ec7e190b30a7612049de80a1217e1f543e48d5b040e06ea02ac0271fd602ec1878e4d1eba3e840c690a70782425c0798f0100aa3844a6290a1054a0c543de940a80ab3c040138feb01760c3c7ae8fa1031a429c1e0909701e6428418a81a328163c040138feb01760c3c7268f5d1f42063485383c1212e428465c87e70fae036402482070f7a34d410d805501020a94861824d10da190c305430f804e3fac0d18487061e42fc0b596cf1f090c3e0138feb02d6145478042638292571407b947f235214a40ca41bb8102114486140bb817642ec07382631e0204fc0dd80ff02da067c7088e9701860c3c8508e11009602041838207212e0f540998629062a0d2441c883b281641c440793df001e14541b281f5217e08a49ee8ddc8377098c05d90bb0376425c1bf830f889a0c3a1bfc0bb2176039c0258306861f111cba341bb9f4202ec85d81bb0fd22104187844d089e42fc00290c2861f04fc02580bb2176039c0408fa103761fa442082631e020c3c85f8109000a411411490c2861f04fc24385728377098c7808967214102ee0dd82631e02066c45a9097214202ec7d089670fd2210431441bb84c602ec09f8f012142176c45283d5067e0dcc7d090a7034e0c3c4ab804b060e10a48388045098200cc6b290c1031e53d4aaf86511d2e42fc09a81bb208a0c6410496750fc21f9c40784ad0f9506ee1bf8025037602fc56986ba86ff24f46d485f708a50c3e7d090a706fe13042438125092e43040c7850b1d2e458c68b936b15a60c3c4638787047248ec691906b208a0c6458940bb82da38441318f01033e3a5c85095530faa20f405d90970c5304cc31440bb833e3a5c0b68e112aa61f443ee8085019e0cfc05d91788c530d7418a83d50ca60d8a05dd071050602ea150c26d1dfa3c1431442638e42425c6b280f7027e1fc4a3491a902e21bd41a48e11217e41c43de804505423a5c131887b1f86129c8604263887210bc13190ba854304ec0618803217621ec15090c090f704ec0188d9b29e5200e061803124c6554a3f8c3d50e4303dc09f833d067e46a44ee947e8e1f113c54d44ada0e2359402c8c031f9e09e456984b112c607dc35d90450e4237720e3c21b038d121e0d580271fd5101e7e1952884c7128c85940278336009c72190c1094e42ec29d8be5178a37e413181a11c221ffc240870e85474fac016959e84c7009c860819b1c863ed47208d6501ae530ca62816f095a0a941518f0120e2101c104904504c63cbc2438f3e880f009c7ae819b1c82390c6b2816f1e02430406b84ad298a530c3f884a7217614ec5f28043178a582428a8f8508e642fc22484071a4e270a3f8c03300623c040b78e108a7710b47284027a182200c85f819b004e16b485d84a71d2e0624853833d07b9009e40190bf004e14d429d853921661fc47808033179210bc0238bc510f649225e4c0d3018a42ec2538e9690f7009c29a8bc91aca2f9c84b87bd043634d48618705024221ea5f3c19b067a0f623f8cd65032a51fa329c3490f79009e01390bb094e200c85f802721760a84ae28bc9024a050484b8f0100662f141f48e97018a062485383490f7a53cc18a90a0854310bc25090b2804f57145e481250282200c85f8bc50b5a10e43f8802705420fa474b8189214e0d243de8be6854342fc21c85ad01a6050484b95c51e0200cc03a807b00fa2f146b280bf096242cc8a2804717d20a8435d8be7043634d486185ed0ca52fa68598047228a09e485f843900f601f483887bd0f8e45fc40a86cf03ee19546ee47f19792049403a804b17d2429c0c181891f423a5c04987f125865d8c0174be9900642fc21c85ad179204940a095c5178a0d2483887bd008a2f9e0698ec71e012f2640190bf033603fc7d081811d2e129c85d85ad178f173c6304803978a2f1c5e490c1214e)))) (q (q (ReplayFast.packedGroup 6 0x274213fc01b059d020600d89be80d7006c4dc4069803626aa033c01b1349019600d89a0809f006c8cf402f803600ba026c01b010101262d485a71cf5008635786250cee5194369401f8d222b4200ec6bd0d11006e13f801d003e006c26e8a1e8037006c032875504fe1304010804b056a0122010c021003e1a3c492932b13210126010804d00920ecc154404b8d623f8a010c01f003624e435c80650eaa0eac8e688ff00d225bc4238903003a09fc26e8a1f09a6264434781ab009e019c0108049009601ac38889bd0b260ffc2b784ca80d3007413f84d3003e319417c4065809e269c00fc01d03561ec437a401d98c2007c00e85871369007600d806700ca01a4035891d0b0e00743fc89452af226cc8ae89ac803f013c63086e90036007c4d189a70ff255e44ce8b811335007e63082830bf6006c3c58283009e1d5463086e900ce09fc48784c10092012c26a87b5003e3e0c0c28191171616ba141c27f050612943be8065004201ac3fc957909e2100c35296cb23aa37d446883588507013c63086e900ce09fc4878049009619bc89f8f7f1d820f240c8910c809f012c141827f00920c9c0d5804f20bd0c9e8a8891d04fe019403583268507165c1d7828312224c12141c2830b2e0ec400d878b0f690a0e2cb828322a224721d8c27f09aa0ebe2cb827f168a167492287af05050c9e4888783260a13c2141c27f23aa24443c18b44809f16f42db8852803b09fcb4c965527e21bac5a2401b803a006c269827e803b09fc193801b0b7a170c2db80210092012c03583ff0995006e141801b04fe013c0248679152e56541d784d5231a007450943af8506006c4f0827f168a2664486846b122d0a0e00d832704fe0194027804d00d201ac1418a13075e13c425286190cae52143da43af809e013437892b08507006c193801d0f5e28ea00ec01b14662784193827f0982288c3da9579183627ea00dc327009e007400d804900960a0c3d587a90d7621343cd8169070a0f3c55d4327864e0ebc0d5804f003a006c024804b0b361d1c42683b102d229ca1d7c3af0dea28ea1d7c32704fe16fc2dc88531352013c02583af154a44ba1d7c32704fe16e42df913e864f0c9c13f8065009e0124035884d075e13c4bac891c875f013c024884d04fe13543fc8f9086ff04b41bf432793c209fc19384d50b1a2662193c27f00ca01ac3e184f084ff1b0c1d7804b009209fc0d5905f0b26012413f804b035625dc034806700d6383403283ad064d1bd60338065003a5a648ea8c0d222d1b0e13f935285071d741dd828285f326442c589bc85070bec7a3427f84fe0be43c4875f075e1ea44ef806700ca0134024806900d6287c3da86c30f361e646ec8a0f0e42189475e908322120a0c37a47bd949a1d34613478994561d7e13f87a7075d1c8602780490986350c4c8427f84fe1ec43d98a1e84ff1c8417c859700d21d7c301878900d61b3c32a91cb120222b448188c3117616cc46d96790c4a09fcb0f868d233a269cabc899a84ff013c0268049056a24243de87d104fe1ec449c47d18092012c72c85211d851ef63d889a68f130be42cd87bc8ebf1e243af47bd8f6228ea3c4c04f009a1b14ade475f8f62283a390c7b114551bd646889388dd30ae42a689a283ab1a340ea456782f24cec0be45038e9a516c9ec4015a6fe479c111875f0d8a5a049cb801504ee140c2b388de89db4dfc8f3822310a6048426c84ec8dcf038c05946d581ea281439946c781623c1a35dc049009e0be46118b448ca71aa4344823f129518a65d98b63073a2a9a2fbc7412d25163e35c8b988a8f1c14399450b96ce142c2a387868a17142c59f858723f6059a2bfc77b11ce08e435d96348a172d9c3d7871312a627b458d85470f4e2da43c4871d0a160ea44c3450b9f4a059c235889f0f16151c4a991510b06142c2bf858d165515fe9f684c10d564564599450b8f16254c0b68b32899719bc28984ada02e3ac40c28f74890f0d3437a95c488a704dc06888b8880f3824753890a8803085c10d86d4871f1ba4808432fa02239747d94319875e3b6217ac5a7071d09de8f9827683cb1d8c90c8203228a1b1c576824508462c9451b8123270d029e2f98cc5161502962e785cb0f9a54d200fcea506323a0c00f816d05ea3a7402583c11a7d007e00f8b711ba20c64741801f014a3ad4241816b1cda15fc17a8e9d009a3a3c1828325065e3a22052c3191d06007c0b58e6d0afe374417a8e9d009a3a3c010806b014e0c141928e8907fe095c23980a4814f2dc400fcdd106323a0c17a8e9d009a3a3c0258e5b003e01a471f8129080e3a2425680a703ca3e4c126848708a5029e0258e5b009a3a3c71f84071d120c6474182f51d3a007c010806900d60c1408787e70fae132c0f38401049a11cc0538487819a121a265ce3f0096396c182810f0fce013474784071d120bd474e812906323a0c0278eb907d217cc765820f086232dc243c3cb004d101e12b8c148633066c203831916e205f2229c04f1d72013474783e90be63b2c107843122fa11cc2434319880e0c647448069003e07940588453095a121e010806b07fd0c66203804b1cb604ac0278eb9009a3a3c0338069006a08242438eb509962dc471f8c15063209343f386d90d5a3afa265c04d1d1e101c0258e5b1ba2095c60a8452890f146471f8b71080f) (ReplayFast.packedGroup 6 0x56c35393b703ef161c63541b788ba117c3db415b82b6162c23a415b88ce0a1439f85d10eea14fc27b858b132e264c5388b7d0d2a072c173839d046a158418d928b0702097410c815d047a028408687d5063a1f7c40988351062056c92988450f9e17aca2083f10f7606dc13e81f686370e7417381cb09ee1cfc40d883319920c6c3b28bfe82bb08d41ce82e703961a5427b873f0f921f540ae859904ba206c4198cc906361d947fc41f78c0a07da2ccc23d0141057611a839d05ce072c34a873f0fbe313c0ae80a08ac318cc5ff423d873a021c11e453f8b162bac60044678b160a1423388a926f629c423ac6a71801119e2c582850aea119c5be801f1801119e42284f70e7e17443ba82e70f9e2ffc3a7875117ea2f2c8f9936115b50ee62c38be2850b162c597423d846a0b9c3ef838d1096494c28c88fa8093012475d85ab1cf907ae1a892d906a5007e23a801f0b0e1efc0f5828515d5007e2c387bf15d607ac358801f0f1a240c46188250479007e57581eb0e96161c23387bf077255cc8df8ae712062a0c1d5801e892359548574393980a4dfc61841eb8ff211d42c384750e26156439c8aeb0b4a1a9c1c98a81075a1efc37f830115ca55e459e81eb0d720eac6198a751876072c968835d20b2415ca0e91550a5e168a23acc570a7d0e5e1248163072d0a163a69573237e4e045a684750cea55e47f082850c5a09c446a88ad28c25c5c15c4475aae646fc5a69579050a18b41d6874d056a11d4478946122560d741ea87b1057111d6ab991bf169a55e4142862d0e6e3f849c086870cea08c4358877324a6230c3cf85e52e0a11d41f784c109222992142cfe10e9a2b8c30483ab26ee0adc481904124a61894142876115a10a1653f8b3b0ac230c211ec6b115ce4e041d58231047a282c5419579050a258461a81ef0c3a187c0488c3c86fb1c541d4908c802b0df4560801517362b3a1bec015159e2b34bac858b157900562cc81f91586005455f8acb0aa62e045629579159907e656681f901ea2b2c00a8abf0ea21ec4b57972d25522b245628897157907e60fc87b1159907e655881f91596166c567837d120229342cccac90ff22b321bec599162e1b1400a8abf06fa2b2a2ccc89b15962b343539175147e597456241f983f22b3222bc3b523e107e600a86a70ff206ac2e493cb0ace3c2c4bf83dc802b2b3400a8acf0eb6115c56187a50b325dac3ce4015959a07e400a8ac308af45442c38ac0802b1a64af887ad24b608b48ba85c5002a52620fcc1f9159a5d5c560858b2b962af20fccacb15922b0c0fc86250f7907e65618acb15921474563861d0f7907660ec8cc72b9207e48a94095812a115a3f8d1d50fe245443f9d30522c21c8438b871f079e020c1aa47f1a3aa45441e487208fcf08ec7fb46a78d4e4fc4ab9828f851e304c3f986a70a7e1fc42c687e717b11fc660986a726121c7c38b8c0d2e2e1fc2403c58d165d1fc68a8846b0e4255b45ad47e78d4e55e403680b126121c7c38b8c0d0fc20f3c1e483d128a20d4a3f0d63702f10a3e3f387e10d4e0a3c3f88b8e851f1f8428587e72e36336c63082e7051e1a9c1d4929b120623fc423858d17aa02c4a429305265630d457385d10d1a476cb59815308aa05e40bd92f50932068c0d38447128201323f3cc0d26121c7c38e87170f161a9cb8b87e70d4e14fc2c687d08fc31a9c29f858d0e9a1f8435397170a7e0ae43e8878b051e4c3c8a884c10e42066cab747e1900e1fcc3a6828f0d4e5c5c29f8a4d22ba16343de89010c3a18944568c5306ba20240589485260a47549958b8915c61c5c38f82e71756054c3f04809ad2a0e1a403c7f30d4e5c5c29f82b9051e16345c08b23290a2ce23f9c6a70fe3161c29f428f8d4e0a3c29fd71718c101c638f87172cae01c220ac71d0e2e105429f46e1843a1b823f4c2b104da08741a84275a332284413a47dd8b4614e4b85428f8ff20a3a1b7c36f03ba32c23ebc76303290a3e2d285870fae5954058930523aa55cc38b871d0e3e1cd438987dd26560a3c3f3d16302c24544390946916b50a3e14785a5188e2cf45c68ae505721d3417386b9175629d40a9835d0fc305e40bd83c92da51f76bac87d78cca161c2c68bfb17a61f468a883868c8f037452445cd86da27741a887632b8906963d9920b26fe191c0d2801509ba17321d7c1a3075d1f0e346862d0e9a0bcc49b8a4c8f471efc37fc0f50efe4e0445283ad0f460dc412386ff161d150639788b689db1d744ee4425884a165c00a84ed0a8100562cb842500291b560a186d28037006c36a46538036194a0f2c01b03c91e8e00d88568f33006c5f8478980362eba3c1c01b17851dbe00d8afe8ebf006c76c472180362cca2c0c01b0b01192e00d864a8e23006c5b740038036000a272c01b09c90c1e00d83068ac7006c2b146f5803657d20d2c01b03491bc600d8d8e89b3006c26c46eb80363352374c01b0f451b4e00d897a8d87006ca9c46bd8036238a30bc01b0c2d1aee00d8b868d13006c3b746798036248a33bc01b166d195e00d89308c33006c59845fb80362a2a2e1c01b2df113c600d8a3689df006c48d44e3803628ba265c01b1441129600d84e28807006c27741e38036078a1d8c01b13f10ebe00d95028737006c4f4435980362792193c01b07350be600d921a859f006c4ed42838036)) (q (ReplayFast.packedGroup 6 0x50419e8d75024e35dc0298207041e082c6c28d5705f2039406d81951a39014e09a8cdd0066049c6bb8131028201646a4804500a6360402885d70baa174c0fa8817102a21cc044822701ba355c0378d7d08721f1c060843f00b901be22380e900dd03760988089044e175c2e980591a9207d4407813519ba00cc0938d77067a35d402280531b020144ad78d7d088e26bc0378d1d01ba06560c48cbe8113175c2e980591a9207d44088805024e35dc098814100a636042e88d3d1d2209340448439087a35f46c28359045e355c36c8253194102262eb85d300b235240fa8811100a174469e8e91026204d440b88c1102a337401981271aee050402280510f8e03043748d850c760af40444135826201646a485d70ba6174407b947f0fea0c1469e820927a504c60298d810262337409a85171aed04d66b380591a9208342eb85d303ea2044402813119ba04d469e828d00a6360440b88c101420a8c6c241358bae174418b81d08263014c6c08d670bae174c02c8d49041a07d440b88c10142361464a81271aee51fc053c44b1962029c11485f32a75049e02980c98a263602050c5d30ba21d9c10d843d0c7901762078d7a80b30cfc6b380531b0201442e985d100b236143b3821b087a18f4460884306d1016619f8d67069e0d1c64a85d70ba201640ca834f068e325438e80c9026202846ab805904460cfc6b380531b020144023842f024e35f406a805d1aee0f949f58cb11a7a51fc01a8cdd062e4842093c0531b0210bc0238051089e26bc68e80d100ba35dcb1783e527d611cc2458d3d24723282064c0a11aae0164111833f1ace014c6c080510baa174c28e85371af6011c217841110e221a44209189060a51fc66e8033195656bc68e8d7d089e26ba050c127024604841ac8d7d026a14dc2808d7b014203240678cbf0ae2328209ac12700b20cfc6b3834f068e32542eb85d10fae04d4399412780b20cfc6b3834f068e32542eb85d1024e06563998195026b1c14a3f8d3d19ba0c5c37d81d0824f0d3c1a38c950e3a040c09380a1026335ec2228794824f0d3c64a81271afa034c5138d1c824f088c22789af1a3a032c0628ca1197e0a54a6240a180a63604217804700b20cfc6b38051192a175c2e8805d1aee281c6588d3d28fe00d466e87c5062e397a02ec0531b0210bc02380510baa174c01b94e300c620fc43984110a9e145c1b38d9b19b90166111833f1ace0d3c1a380531b02325402c80a10426085c0818d3d1aae06e4503860f1aee04c4199812711ee079c09e835900ba19242a1875e826314d46c14127940213bc284405d8baa17441ac804d1afa03940708d1d194216b423f84c880a7050c029805d1a920cfc6b380a1043614a4a998d8480bb014c64a820d0412083c02e8d671a7a36143b185290a620ce4228831e80bb08341078d672a6a3612029c5d70ba601746a481f5102e21cc2ea80530a3a14c42098d7a80a7014c66e81430a32571c6bb405d80a633740938d1d00ba04c4224856b0b82362202ec1271a3a0cfc6b3834f068e014c66e8c950a521ccc02e81318a3235da02ec143089201746c282230bde56ec96f86c32d561704497405d8066050c02e813110e20304420804d099a087469e41318a6235ec023805100ba10c4aa1412782860d246ba812703064e1468241278a5e360a050cc95041a086c1098d491b0a34f41a3834f0a8d02266ab83cd1b1101762ea85d30a3a14c46bd84310821015e105820f1aae1af46c24053992a098a028c5d70ba601740288d1d026204dc0958cdd1ace33dc19f947f1a924f442eb85d10111014602b805d0bae174c0288d81026a04bc09d8cdd19ee359c0b580f7067e0d046828d4903ea20443e9805281130c14192812680a732540b88ca1010e0284a8b8473090235dc6be85fd12f90146029805100ba175c2ea85d3011233dc0948cdd04f235240fa881102d608f213cc08919ee04b46b3812919ba0cec6ba816b031a341211ecd0501e61ee4043822b82e232820f9c16b1a09049e0e88d3c8113014c028805d0bae17542e981f3197e049c07680ff01ee341466e808902661ee46b38811067e07d46a4412780be01740938c950bae17542e9946927ba46a428e85291af606542088871102a07d411e41f380be01740938c950baa174c06c81f328d24f748d4851d0a5235ec0ca841110e22054115823d9a920cfc6b3947f026633720f9c05f00ba049c2eb85d50ba600ac0918d1701ee09e466e81331ace0cfc1a08d4903e6205c439840f1af6110c5b6857a8457175c2e981f4832711943be930f2bb61e640c941f79bc237440c28df082bb1a34115415b8bc2056c086869b19b6139c230962b287228c4b85886129890436142823d03ee04340ae8bbb2ae6324c5888cd9155d0a1611e81f7021a15d4142801f17690a16353868d15d62b3c5dc8a6113fa317a11ec575047a007c0ad823d0d4a07dc08686a714c2072c5da87790bc25c5c5dc82b9115e1d3c1d98b1704bb4fdc3b095ef06ee47ccb2991130fb6049211ec10d0f7e2eea0fbc10d163e2bac5b5410d82b604346718b6a821b04340aec25d1921043611e815b02ba572c0ad837b0bc22a5491d8aaf05ce11cc11a96fb0219057612e81f6821b08d40e5868d05ce22a440c883118aa4dec1c0831d147218bc318810d02b90976671815a847b) (q (ReplayFast.packedGroup 6 0x5ac7d580a31c42011c7b590ff0a3a062c0c68ea521da165c01b80a50062011c7b5812f0086052c1e283c1111e129c7e1806f00c5029621c80ba814705c401bd007006e3eac023817f1ed500de01b90ff2202011c7b590070256010c07c85a902de388401880cb030e275487684a7104643e401384390902114c86687f520aa0d946ea4037a00e011c7b580d5006e43cc2249101014605240b788cd0ace15bc88080f9008e14b42c8894d2ebe275201bd007008e3dac06e9101014616c487c847d086600dc803808b0b4a011c7b5812b0086362c71081790ace03e407a818713aa43b4411802708a6433419080a50fea440c1b2821922f9028e6308149200e16ac05140dd82de03560bf8faa81a343fc28990f28117034c04590f88147533c87c408b81a2032c06290a11c423a94269808a808f440402380a30b6a1b2a05dc4a721f1028e87f8047027e539c6c5805d0143028cae2405d8a2a3c5a023d007008e01742d490fe80bb011c2d286ca808f035480380df008e43d4258804721ea02ec87f80a1200e035402e83e92b8a037205dc04721ea54347d59007030212c47524047a00e362c02380f3028654347d587eb1e2e00cc05d90cd0302060ca7a94e71d4a43b4014802302020d343998965004e114c160843124de24f488140bb81e654347d580bb200d03ce06a95c521fe10bc803804701aa017406e80df95e23eac05dc1830175037678b8033200e43fc09c96d1249201be866821300de415206ac52f21fe401c2d480c98b2e318205dc33d21d9028e3eb947e814310e425090f881174ee46c5826104d22612044c4a7220101be8668d8b041a085c10d9079214203548814061896243d202ec0d3018a43e402bc4a71d49014e13385ed120d014622784d70099013e245844701c606ec5de89ca805b00b466e804f0a2a3602027c0571aee0174223808b014500b6016814901be0172016cd81009e00b4650404f80a633dc0b8816f00c23472016c05d00ae35dc04e80891a7a00b411380c8805b022469e80571aee32546b380dd009e36149f585f3005a029c614404f8176013c028806f014216a445e81271a39037602780571aee014c67b80430bae175401580ed01f24fac6828d85010e227405040d5a7d600ac50340c9828e1fd407c953102f1022602b8d7700ba111c04482110426355c6b380e90e21022606485a901123472064c0bb00ba01440648d85087a01bc6b380d5111a052c6c485b71b05035602780571aee0174223805319ee010c02887cb196e03043888d568193013c02e80571aee014c67b80430bae17542e980c91a3a039c0a2816b098e34146a480f3010e59b468340c981160172044c1f300ba014c67b818b011102ee02e805319ee14846c184a11af5013e02b8d7700ba00cc66e80351a7a00c465080bb1b02038c24585d30b2a111c0298cf72b1e25d42fe93bb1af6013c4b58d850a42359c3b3899e8177038c223814912ea013202ec0bb01aa032468e805319ee061c6ba88231aae01746c08d8301ba32846be80510b5612040988cdd01f2581444880f500ba36040a48d7d019234740698c950ff61ffc3e9886f1b5e133c69e8d8506461f34a9941318192343a06ec0d50176024c0648d1d00ba360402b8d7700a633dc64a80d7030e02fc6ba8d83054e29f479786a32d5502ee0648d1d00a602ec67b40d581923474029806119ed032602b8d7700ba36040a6844911d6360a02ecd7d00ba347406480d5026210e402885a71b06049c44580dd029504c6019803104563372064c05d1a3a014c67b80c9197e062c682816b01ab145466e40c9826a360a02ecd7d0872035466e8d830066014c67b818500ba32fc43980c9026103566be805319ee05fc682816f01aa328209ac05319ee1484098c4b11af503562d680d3087200c4240954500b903262ea85d30a42104202bc0570191028e68e814d0269015e02b851919b901860bf8d0480af015c2ea85d1029201846c2843707ee037c05140618292015c01b85d50ba2114403083f701aa35f41ac8d570262359c0a081351a3905060298cf700860144068858d117104c606a8d7d0baa174402b806107ee052430b80e30906328206fc9351b1103562e885d500ae018423e83f6814711f46be40618292175c2e88061086610ac6be8d7b06b2355c0458d1d0262039c4088bdf100a34f40e782530455022e0298cf7030a02260458cbe80af015c68e80a3086610ac6be80891af502ee0c28cbe8113014c67b81850111028e02b8d1d10ce00dc02ec05319ee010c028817f030a061c6828cbf1aea208c6ab80d100c6085c1058d670676352202bc85f006e015c6c08517024e337202bc865102a04c443187d510ce217c01b805319ee010c02885d70baa05046be805d0182039406c80df00c6355c65f8ca100ae085c10880a3010a35246b38d3d049a1edc05d80ef19b901760a08d7d029a219440a813110be21a401b85d50ba60174433886500a633dc02180510ba6110c50a820700c603546ab8e57044a35244358d3c8283053422681358b7e15ca098c5d3086a10cc21b842b1b0235f46c28d7b029a039c3878bdf1a92341c69e412780a633dc02185d70baa05c40b58ca11a0a021c07987b681bb16ec6c4408b894e360a044c4a3197d01be3b3843d0e12028202cc08b12c9014e02c8d490262) (ReplayFast.packedGroup 6 0x3a220a0c2fd2e3d04d6623815b18f104c615494c3055504be1e78036825708e41398671054104a604996ed06f200ba093c1472c8104768029000823731ac6398c008037046c0a4806908920b7c36982e1142a0b6c0438569023a1b8c37684b7243a347cb85895b0a5a149c501846d0036159a08ec14905be1b4c034845105c228541c4411b829201a422882df0da60b8450a87b3071100763bd801c8207565c0bc41018f6a00da04bc6bf012d03f60778bda81e70e8c052406581620192053c0a7051903c61d4872681cb1d8c54c40df877e305a05dc4b30175037639b875881b31ca432940d5876a13b2067c73916a5029605283d48177036c51a40a5810e0f5a051cc7f02b63132043c3d126a6028c0528087073203940d1804d078a0f2c0448351055e0f4401b81ab017605b43c280cf05a20b1c0fe947d2476054406a8587131103560b0839b08de141493d819709c203740d940cf87a20f2c04383c5055e0e6407281a3009a029405180bb0f0a05b4214808906a200dca3980cf28fa035491d40cf87a20f141e58087073203940d1804d014a028c05d9473055e1e140b683510356033c0dc83371422099c32185f925960fe41cd9244819f0abc3c28089007a58ec030924502ca058406784950ad23184b9886b701a24442067c3510ec208041aa88270e62065c20b875e81770d4469f8295298a05ea051c0a503460f141e5808707320d4414982af07a205ac08b80fd01464f1a052c3c5010e0f2c1a883d10bb6469c4a4816b0ec2028c508408bae0e007a044c3010f7e2b52043c13f01ca0f2c1e280d9010e24fc4a4828d28d208942e6804d01120b8c9058a10811304fc07283cb010e2524112804d035624fca3488b1078a0a342e680d90112022cacd924481170f1404383cb051a173414b8295129206e409f80e5044a06ac49f8359131e0c62043c0d9014a021c07281ab027e0f4401b808901760f2c1e282b52476033c3c883a905960b4483580df005203dc08195b50116048c07885a30c3a263c8b19145156e19fc58b40f1820648ec09193f70b462c5c8b18753156e012c2618b13203a296206fc13f01ca0ad48d4902f2bc6045c045955f228a2c5c8e589031176230c06f8625176d037e470827103de1a2c7f080630b85033ea3f8fb3219e3c6c06780f1062a502ca3e820d20f5036609f8081035602241e580d9127e2524546946904ca0194458924481b30b1c04383d1006e022405d83cb078a036405d947f01bd03665dd8b6b01b2433c18a947f1e35037e16383cb078a0f440bd826501a2033a043c1ab027e022405d8087010203fc04180df22a23b3206fc16d00ca454492240658d52019404792f481b30e9458840c781a2290458f4087827e05ac2ed816d033e4b64041815307a200dc04480bb02320f2c1e2923b01b2018c1a982fd2b6a031c3c880d51e36021c83d905d1c4657ac0d893e0818f0f4401b81ab02a20f2c1e2819b05a209fc06e80c72b52107430d40ddabd641ac1d48b1d176e45743de858d174e1874965901c81b30f4401b8089017603940d5813f02d6176c91d816d033e03fc0a9811907960f140cd82b503de395ca3e842901aa0b44af18203052e0374af5906b07521a4406c40dda476031e06381b3010d036658b875318ce012c20484c10631031e5288a4723960ea406340d59ba60fa43c88f1b219e021c82e95eb1d5a04cc1098a3d016e53ca05dc13f01ca0f2c1e28301114a1efcae682fb01064b641a9821f1cae5bdc905820481130f441e580bb03560f140448c6081a30ea41d58014819f3c6c867905d02123eca045cfbd1e52438c084906881134754353808b22ea45a43c28787193e1a2c39a803700c607bc10f96f70406022406780d1100e0e742c68b7c81a32a8c54889331551033e2858bb9073a2ab2044c2b5019e022438986b107522de45d28b1714a65852067c64d019e0c443a682712e562352067c50f03523cac28a88a2817704fc1e880f72d32045a045cdeb0115028e14a8d3e811745d4b3b8cf88113404c67c850b010f260c48c40638e2e2ec2030c0b104da0e2c1f98447010101764a4836d0239015e2548646808f11441148b60806f011c87f803700b9011e0318089200e022c2d280471ed600dc78b81290066010c4ea817f030e3eac8768823004e021c9248089008e015c87c910113aa10b403040898356018a043c20b042e41e419d90cc80df27140b4406380c643e4023803700de275404380d702f9021e0238f6b200e061c87689d502fe3eac4118027220200dc78b812900664b0c25882a521ea41e410586ad0ffe16ac448406f829a00dc78b85192d9e43ca031c44d0ae6053402bc0470112275201bc03700de018c87c80471ed6062c02b910080c700dc03180d91d4a028c7d5804703163daa031c0bb01463eac2608063006e44042da817119523884879849b1a72021c06784332a560c243e9803702e238840188145008e3dac021811b031a1f148768207078a0f04026802708a21b7205dc4c1156a00dc052c1ab18c1018e052806301a1029603190f3014a110c87a83df089a43e4214803702d63eac28e81711c42021ca09952a814b00dc288910080c700dc03180a50b6a4402052c55d00c7018c88040a382d600da037c16b1f55018e0238f6b006e05ac7d58063156a062c02b4063806e))))) (q (q (q (ReplayFast.packedGroup 6 0xa8e00f8b548393007c5d341bb803e31c20d9c01f0e91035e0bc8d0d08820b0ca6280d705464ee40bb80f7027a57140e481b3059632240dd841929fd0a8e11c82c702620cfc1e942a1a36605ca129c33d2b8a0a320d4c3eb0a0e06a20f6c2fd2cf9073e2e486d30b95067e093817c821b04340cf8e0504a237da0cfc25704aa40f2086d04d2132094c70e40cf82d6160a055c9951f4d022e1f3802e80e32c5c2128b82803f007c045403ba1be1454784401f803e162c03887b1259a2004b5680cf021a01c43d8854b0356172cae583870a5a1594295803b2e2e1fe42b3866d033e01dc07080ab07b21bc430a83a306ba29d41d98b00833f1ec48ea86a70542270a00fc6a700e2073c40087b1007606acb4c85cf0a96007c08687f9033e18245c48b3903da30ca0cfcb81171a2cf40cf8a8080e35c6c0e7801f054616e43d896990ef21fe4ae58c0b0e2e1c741528ecd00321f840be802328fe59044be807b00ea01c2152cc0b0e3a1c5c3d895cb0ff25c6c15185b92d321de40bb817928fe1b9c0718025004636944be807b00e30f7403882e285471ec4b4c86a72b9606ac2e485670032038c0bb82a18292369208ec11d1fd907e630e862503f10a760488b1683f3178c0fc4297aa5e0ffc2fe807909d5097612e90150a2a3b7a14ac75509ea0a42094c7bf270222948df83010d0e09240af8129005e107c25f42918e824b22147c3a9050b0564331427f92b600ba0adc36d02b509e63a884f92c9a0ca2139c75104c109be298835684d30db4179876107665962131c26512fd098639d82e70729041639882fd020a138a11dc6a9016205e40bd81a3010e069c03096651e0a1264223804d03ba077ca7441d984760bf40ec425d8a261464771422b99361454115423d858a40c2115c5131e3d089e3b1884e844727247f942218d66131210cc36f2c421aa405884a50fce1bd2108c36d060e192419b41b3a98a0a4416481b284170524040420990760daa0f9c265044a4f5c4bf826f11fa1bbc24590f08377123424280b1053a0b8a0d9c9c7277104d629487d68017002c9ea408b811631842c3813500760434630878b03760a3c0f983a91876187410487f90a1e4fdc10581b30b1a1fc459441b3821a00ec7c68a4303661634535420b967a3e3454042098ff2043401d95790c421ad430194a706fa18220f9c7f9021a318401d8135057206ec0f980d12716240c929878b051e2c6452e8b8d2af22e8c43a87f116ed07ce3bc83b303e62c5c3fc957904b907ce01d810d0e9a472c48088ad2482037430e94d12af22e8a0ddccad021a00ec15c8c610e9a48343de8b81120222144568c5306ba06ecabc803b0c4a1874086878b07261fc43e841bb80760ae4086874d0f16147427a8525070e04648ea93050e420f24157413598c2043401d81bb03e61f0c2c3858d2caa04d45e741f38376595463085872d5e42520ddc6a712920db4146810d0f1622c4abc919b0e425a641e485cc8367043435c803b0e9a0e9c11b91cd11fe458442381532545056e1d980a4821b06ec3328aeb036655e408681f30b1a31843d8815b0b1630e20f9c10d0b1a31840e7c7b10b2623d20ddc6a70cca2bac0d9957900761ce40e7810d14c2295c30481bb0eee0b9c2e8858d2cb6318445487b111ea164453c87512731073e0d98665021a2bac01d87390ff22ed4abc8b650d4e2aa41ce823505ce31e48bb8875115222cc422881f106e0e3448a91c90639056e0ad8b43033e2e4a0ddc60902b62a1a0d9c10d2d5a32b209ac69f27e10436575810d026a5d644af87a70d4e45d459381b316e504d608681352af22fb209ac10d19c61a94b8b93050e861fc461c410d95d604d43328b7d021a5a3c5da410d95d606ec5c986cf2caa04320ddcaeb0ff22ed40dd9151170906eeae5803b0ea22bacb2a8b1f173e154c457892103960fbc3638a60826b178401d86a7037619940e781f32d1e5954982813502b618b45a18a870572249c1ce81cb141222bc1d189290e9e0d74620806283e706ec3328bd90772073e33287f9039d06ee5ee87f90376073e353803b2b9606ac3d8969914e22fec4678b2e837706ec3f8915112e506ee35385e10a3a06ecb4c93f10ce61c841e4956d038506ee01d87510ff21ddc15c84f503762fec59782e71b2906ee28e872123aa0f243f9403b80761e9c0dd81f3039e2ffa0f9c03b0f6216340b341bb8376454401d87b102ce073c2c68386839f00ec0dd87b10f4e1fc20ddc1bb03e608241d481ce83e700ec3d881670f4e07ca0ddc03b0f4e1ec40b381bb03e7312c0f9858917fd07ce01d87a72caa55e40ad8c7c837700ec3d7871303e608240e78bd50d4e595454195790a1630d41ce895d13b2197c0dd420999c200ea0f9c58b00761ebc38987b102ce073c3538a83253623fc42394410922142a0e7c01f171d06ee30e8a248077073c01d816703e61a9c01b870b0b0e2a0a01dc03b0d4e06ec0f9403b839e45d401d858b186900ee0e786a70076162c541403b87ea07ccabd82e7035608d43858d0323ba00ea0f9c08b23aa2de40e7858b171d073e3c2871d039e3e9463041bba3aa06ec53641cf8f0e19cc3c2871d0afa47542c6859d2ece0e1c5ff41bb8e1600da0d9c19f0c1106a6238802e833f0e7401b41958efe19e4124802e8297088410e830a828f106c1974145830a) (ReplayFast.packedGroup 6 0x3f3204ec3bf078e027470d80871ff613b487180591d3a06047d1950d078e0efc04e8e1b02de00ea04ec3bf078e021c04e813909da438c07b8087078e0efc29740f7aa1a03dc0b9452f9ff616a486f40f7868a35cc09e80f721c61a044bc4139877e0f1c043813909db3d8c7fd877102fe208c7d14139878e0efc0438ffb019604e40d087fb0fa602740be8c61077e0f1c01b80871ff6032c276825720960894ae28d73027a073c29a80a0827335cc09c8fb91cce121c86f44eda976027c7d1808510463a72131c22504c512965778ee8889b16e4741439d89ba16d21b2c7991e910c0e367847e85f3035cacb83d306da53142bd42cd8b02136c38d42a9812603fc1808789270a01d43df92c2828f25dca86814683ff3fec816819d2065046e16681ff02360eac0864281819a3722117c095064107f67008ddb1bc2301c70d41bd88360be41ce8338829b445476481911f0d039e0d5814d037a039c2269327009906f62b481bd034e0c1a0dec36d06e607f404383cf045e0f042a580790892110c8a88685270206f4a3f852f096e2d6405f41bd8e024dfc3b182a906b61c7c3958731037a129414094c504da0d9424a4281aa4e0a0427642a9ac0221b47668d3e837b06f497441fd845e0f3c04383c106da0dcc0d38307089207f4154830328fa0d942e0d15109290c0e224808715a617041b29151060607fa154c08702e205b44ab85c305522b4c90e93b88b870cfc69f895b0ae107f62248087025608e40b8816d015204c44ab81fd04fd170671995fc8597132c8ab41ff83fe0b2a117c22f034e145a267c7610c29109e2678c6086ef17641bb84268b6b165c2e545b18ee617dc534432b82d6000a17fc32b0b6616c42da902683cf5044af2940f04060bfc1228b2482970bcc0d5894913ba078403681b90296079a2dfc6c5065d16ee76e900a83c718d4318871280db078c35480b100da1f822dccec50b5a3afa2cdc8f31b3916661068bcc8b1f100c430456184a60d5a010c74f0041153e2a7960709ea2dfc28d404b8096113a2a8c6cf007d040ea628102887f3f1c7a881851d090f5eacb867a8097158402583d4841f0e7421b404b87a208cc15b86cf0756166421f858f120620944f980b512022214461881d0d221d548209149041e07bc30e804b08761304359809107ae13847ad860708aa1544285837d086e0eb417d9381114a23e433a867d0e2e26c42fc455193c625240e291b922de19a42a8851c8b330eac35982b70d221b3c2cc843706fa142c45883ff02b2161c2c5809502ce1114212870d208207842704599875608cc35982b70d224e04452867d0d0e0924123815f005e4dcc4818825118627cc36b80b509824df22c8c597025115863ae83b50e8e059c2c3914f07fd0eee63a816684d71d744fa803e840b1d744fa403f8f7e0eec17d93070ef6470c9c088a5237e2d2418086870492057c01785910ac20f345a38a8904d600fc4bc94e72abe087c53d82048b234e044528675237e1e8c3bd94c516a215ee96180750b2115862b091c305f64e048df83bb060222940af875d06b620bc135837306ea15ec1e78249005e1a1c3d1930729f212e400c8591ac8205f22bdc249005e1a1ca7c84b900a20b4a2b2c249099618640d94561914a057c1dd856106ea32d22b0c8a502be0eec2b044bf897e31822b0c3d3027e32d225fc4bf056e13322aecaf51fb5151e33a86730ce24fdc36f940e894b1ccc4a892e90bfd02b6056970c83c31a842ed83711292044c0ed81e1094a35ac2fd4123879200da015c02b0046048c413453f898e0f9a13bc42504ed14b638882db1385108e211896a8a5732a4001452782921b4a28ec0411051145e228814f009901c62c98b06803f007c0384101803e0402289c01f247d028e00f80a28a23007c314450f803e298a284c01f178113be00f898889db007c5fb44eb803e1c8a271c01f0bbd138600f8886899f007c38344cd803e418a264c01f2d8507fe00f81fe898f007cb984241803e09020a8c01f02a1131600f901c897f007c75942cd803e0b3208dc01f0235123e00f848e8967007c91d44a9803e3532251c01f2e05126e00f9244892b007ca0d4491803e4a02246c01f2519122e00f8954890b007c4ac447f803e1ed223ac01f141911c600f89ba88df007c4db446d803e2862233c01f18fd117e00f8ae888bb007c55c444f803e2aaa222c01f17f910fe00f8c20886f007c5db4435803e318a20ec01f1859106e00f8b82882f007c58e4413803e25b2207c01f12d10ffe00f8c4887f3007c5c843f7803e30221fac01f187d0fce00f8b6287e3007c5a543eb803e31721f3c01f18d50f9600f8b9c87bf007c60843d7803e321a1eac01f16190f4600f8c928797007c5f043c5803e2bca1dcc01f16210e6600f8c24872b007c5dd4393803e322a1c6c01f183d0e2e00f8c768713007c5844387803e30021c0c01f19210dee00f8aae86f3007c5d9436f803e31321b5c01f18890d9e00f8c82869f007c50e4347803e2daa19cc01f16690cde00f8b408667007c52a432f803e2d72191c01f17f10c8600f8ad8863f007c5eb431d803e2cb218dc01f16f50c6600f8bf2862f007c5374311803e2912184c01f15090be600f8a768597007c54742c9803e297a162c01f15410b0600f8aa68557007c61b42a7803e2bf2152c01f17d5)) (q (ReplayFast.packedGroup 6 0xb8c01e8f7d093a23f202dc0db05c602fc04b802515f1014e00083c707662844a3e8305075a021c2ed834b00063d3c0048de1019600c404e8afb00a6086c1b18bcd107e16940e38f7900b60fa482f819d10563e0a02dc0db09622d5a029d19b1f12014c320854280070ecc000809d078e021c001805b0436017c508919b06960eb40bf80531046150c3208fbe80a751f407a81b91b46417c706904f00a6183c14f8a2c80bf027402d820d078e021c72383c7013a016c10683b30436422c0008225010e036c17195a500bd016e04383c7013a2bec00080b724d20c141b18841236e00941df90130006010c1d98009044a061406082e3017e006c02d8a1703ee3b143778031061e381a060c0870182036c0748bcd018716ac70340b78006010c1d98009010e0f1c04e8afb0002089405b8b4715120b8c64480c101d206140fb8e070062030c2d581a081872bec3fe87ff1ab6552c6d185f31d6902de34b805a80bf355404b8e4680b7000c02183b30012021c1e3809d15f600dc07e805b142e017c5e6818503ee1294018801b29e63b14226843d2b16368a02fc2e10766000411283c7076a0efc04383052b6a348ca3e92e9075a2a4c5ab8e0d094a2b74766801b0b9e1b94003405b85c20f1c411817f1a22025a001c3b30012021c1e3809d15f600041128d3700b6036c171800300be1a5c04b405f81b6021c934919b236e0c147ec8025035e398c1b14003841a000c8cd8fd880b7021c1e38df1006234dc000809d077e285c02d805f043608348198fd9037251f41a586110c1e0a3443c875e80bf021c1e38df10062285c02d90271d0602140218001013a00dc07e8ee900be40cc05b842d0866407c80d83e127d502de01887c529e61f4c182952b185e406a02fc087078e409c6f88e83010a285c0188001013a0efc30e843b1ab646c4a7987d5256a0c14aa8952b003656d4239901b15122a7a02dc0430002089404e83c7006e0efc04380e92b160b8c819821b01fa3ba400d902d256a10f48d8403d885210e421d8433009a3e0c6d18f77029217cc3054009876601640008263001202741e38037007a016c046816f00be562c02a95570e325c8202fc0871b9a512c50884a51c0e391c2d583150b31016e0438e0c80ab562c0f9403d878e0efc0439269202646dc00d80251ae2116c08a8c610ede316a004c087078e3d3c1d980591fa60004131809d078e00dc1df80871dd20cd40778bdb0007086c10690331fb219045084001813a0f1c01b808700063f3418980551dd200f4004805b00be00046f880e10852084c1d6836301ee502c41d8f2f01da003c07788052bee07447a785150a321784816901b29ea330c97e4055810e000c1e3809d0012016c02f80011be201540b7805928fe383202ac3bf196100067e68213006e0c4c00094b480130efc6588008806b1b3c4bf4009813a021c1e380031f9a084c01b8313006a00f41d9800904ae37c402c83e91d060154a7980b708b901560998afb28fe3ba2004c0371f9a0c4c1994003813a036410983c7006e0c4c09b803d076a021c1d983ad12920d8c259883b0fc6000c060805b01a6032c062800916ae015470681f71cb605bc08784a480ab208c2538df2801304dc109831306c620e440783a3056a0d24004824f018606c44b181f513e646d48e54003813a04dc10983c7006e0c4c1b1883b100a20e4407883f076600d41d18087179a0004096834900aa0fa43e5842903a6000c7cf81b1081a07d43118c0f045a4efa001c0e1075a03fc0468f2f02d21194001950d2a0a14a42be40038b4a0ed404391510005074e6e88e391c0206040d8840d1bc607d4a868623274e10bc71b4055868a036c41180591a2e01540b98e39195e04f44bc412d813a0f1c01b812d104601646f0817f1bc504b609b836310761f8c0438e0d03ee02340b784a5197216ac4c595571c0d000640287d30626095c000809e81b30f1c09683c7006e252404380d9013a0d246d39037008a074c74481ff904601648f641d3830241a47ce950d20ce0734a3f8ef6839b04dc0a2c033062a53cc2ab8bcc8273083c28540d9818a036402c8e88825b3d540c2817f1d12208c7ce40d99f9a032c6ff4009826e00d41898363107620140e693a1001253cc06280cb01873a3c02c8e00807b093404e83c7006e021c23d8823027200f47a78fcd025a00d4189821306c620ec3f1880503a64e842f08fd9018632e425240c390460f1c0438e8307d20364061816f1be1036616d809d078e0efc04394f3085202040a4902d03fe10bc25e901e807b04e423d882305b6093404e83c7006e0ed40438137028a03e44a4816f022e5814b1d803d1f2a01f406c81a10ff61ff43e9883d09da0c4c109836289db3a243f68dfe81b316948688c5b00065004250876301b215120a2c13908f6208c126809d078e00dc0438137028a0c4c1098363107620140e6800f281612920a2c1451ea904e61e3847b10460fa4126809d006e0efc0438949069251fc6d384ed026e04e47448ef7018a00cc18a94f3179a10a42ab80810286419a09cc31306c620ec3f18805027113b67e68fd91dd21cb437d93a088f72524163824d013a0f1c01b808708f63834a62817888f751fc1a480f7026e11ec6d3836310761f8c40281391dee259c7ce4139839a4e8400794d31df103de7748f9b0212) (q (ReplayFast.packedGroup 6 0x404380331e5e565c0be801b01a20962019c001010e035c012849b05b60b84043877d00661b8c3768a0302f100ce018802518c2003c1688001010e03441c7859d0ad100c601884db00d100c6000808728ea0b8403e852c801f008c0128001001e14fa006c08705b6286c62d801b27720032011c023004b13743d982db05a2021c50d85cf0206006a011c0870ad21c8463082e10002021c3d480a518b6136c29640118f061712007c7a925750036231817880170b7c17080010a2e1bcc0524009a6ee240c41286b905ce5cf45d540058272113a001cf61062a0aca000c0050006259402c882300020d24112809d078e00dc0438009001634dc6aa8d111b8e370c1068011094e33bc6db95c50b5a0322005c087077e0f1c000822500060014411805912ca0a641a28009069a036c005825306622c2c09094e7001a015c24f95a2801b173c313400b810e000c0ff80048013008c06d86d502863574a7a95fb1afe04d415040058002000c1a48225013a0f1c01b83bf010e0fa4004800b000a1b541a284870662003407f950d27ba12da006c0030002089436a800f2b6a003401494f5096d003e000808704ca05ca002c09d010e0f1c0028003069200dc1f480090016003c8184011862a5c02007c003010e0f1c816851500223ba2002c087078e00dc04e800300020d241f4800900160efc09b80c5000a00cc0858315001e05140ce820d1f3e422484580ff075a57dc2bc817d169e17c419a400f818a0274000800306920f1c843820d227e00dc18a810b006604dc11283bf010e0a34a0594f3179a0d8c007842918b620e425080e9101e44b402681f50242102c19c40058012027404383c7006e000c1a483e9001600940028f27002244fa012c087078e00dc04e800306920fa4004800b041a3be40089088800b002406283c707d2009404e813700020f1c1df828d000a16a40d040058ffa1ffc41e94e3000a3c847958c2f05b64f8a012c0090302027409b8087078e00dc001800106920fa40058225077e04f40128fbd02de38e486881cf10062c841ac9138804b000c008c13d29ce0282005c77f0efa34dc6aa8137018a06041068d111b8e03fc0b4950d011a370c6578145006233bcae285391b5a16a410a40098766021c1e380011d0633440048011013a000c1a48e8f041a04dc1f48225006e002c24386d5001a38fc75f8eb900660c5489a400b810e3a0c6688011041a04dc1f482251d8a073471f813d004a3744018804501d2562c171804d00163b2c36784291d72181c05340459d8a3a0c1f48ebf089a10e49244025810e334402a8049178d004650b80551b99003629893dd0e5e00a4ada4009813a0f1c0438e83026e0fa40018001044a00dc12682d904ca285c6e883491d1e08340048eb91aba3b140058e3f062a34549ef855b0411002e66895c50a6e0282004c09d078e000400183491d1e08341328dd1010e285c16d824d1d0604dc01b80091c7e0c541f48d15086210ac76593e31d6900261e3800104ca37440188087142e093404e8e83026e33441f48003090e04f41a48ec51d1e10bc106800d24923b2c1ac844c80070004112809d078e00dc0438afb0006093416382d904ca099c12f800900862d5c0088185004a02ec0058a171c1a07dc6d18031043601140dc8a1101fa129407c80531d7210c48d894f30ece0c14b028ec480a7184c04d808a808b086c018804315f6391c07e84a5001a3ae401e8ec5087a485201ec14914290036018832d29de1f54006402599a2208c698400b801200440c283c7010e000c16c82c716ae000412f826704ca093404e8afb006e02ec50b8e0d03ee0094723820d01fa129401e80451d8a3ae41068031008610bc290837f0f92002a012c1b906961c1430783ad145900461e3808700060b641638b57001200041338265049a027457d8225006e34dc6f880bb0062285c7418085013e1f5442e87e50fde32e47748025206600f48168053023e0044022901f085e24ac208820d0c0628447ec40539a6e4b3c022c4af095500f6228820a804b010c10d8d5b139a409c293902c80130f1c0438f4f0002000c1328de1019600c467f826705b20b1c126809d15f600dc5ab80bb07d2396c042809f0faa1f4c41e87fb034200240dc8f59041a00f2004c3c7006e027404380010006099c67f82d9058e2d5c05d8e0d04ca37841268f4f0196396c042809f0faa1f940228025001200bc2348a00808b03b407c94d31da5002604383c7013a2bec7a78001000609946f080cb049a099c67f82d9058e2d5c05d8e5b010a027c3e987fb03421f5441e83e90062002401b4025810e0f1c04e8afb1e9e000400182651bc2032c126826719fe0b641638b570176396c042809f0fa61fec0d087d5107a38341f48031006e00944f58009801200f63e4842901020d8c1b483150abe3b4c0a48f828013086c1068f890c1e3d62001c001044a0f1c1d9800319fe016c04e83c70006014c7ac820d008a021c7a780091bc2032c0188cff07662bec0008e5b20be383401e87c524921f4c2d2955108e6017c04b40a78ece18fa04bc0c31e9d017e17486ef0dca12744f588fd072221fa01ec003076600041e383bf010e017c7be958b1f1200f421e8f82807b017c7be82250a4e00f41468d2280bf33fc21d84331f123ddc0538c2e807b03a482f8cff044a) (ReplayFast.packedGroup 6 0x2a22087c6cf28f5041e35d8008820b5c840044103a356002207bd733001103beae7800881db4db400440e18cee002206dd6ef00110366b5f800881ab100c00440d3938e0022065d599001103263679512818b49b400440c391b20022060d277001102fe915800881731b3c32a40b78c8a002205ac6c10011029e35f8008813f1a74004409d8d36002204dc6970011026626a8008812f1374004408d8f660022045c6fd00110216380800881030c242c5831680d3049c4e1801b1e19017e003805e80cf0ee41ea81d5054d017e3d9943480b7118426987030926531425d86c52376584a02ccc61092a0b742d38b750d55015e17a8342807300e40c3818904fa391202ac16b0a55014e35181d880a31a3c110402b8ec600aa024c501084501160828562807f08a415640338e3e2f42012c7770bd1004e1b6801280470f7400080a4803b591c2e34013927e0862007c47f028e19ea004c009086a003c26640098012004c3d583810e2600743b183790e9a003c1b581ab00460e8c1d983c3192e0e2447f815917561d148f182e505ce15dc1f9845912920c8c2cb8277142247e413787028047003c1b584f700261eac1c0801d06f200242cb83a904ee0d9c3c788ff001e0dac0ac93750ec65a1c2bb82e708b20fcc0a58322803b002400dc3ad0b21004e0048597001e0dac2c592fb064500461d982c7004604aa007d1510013003c1c4801107021ae41c687550756473447f88471202002400d83ad06960de400981530f020fcc4a48a11131a1c4a009c00f07120e3400883810eaa00240f7801b075a0de447780b9016a0bc41a4833b002610d40d586b90756473447f884723c62404442846d069e2b5c53982170b260dac27c9361051e056427e922905da0bbc9ab401b802610d40d5838d00220e04007838907561d5400481ef003a22941bc88ef003602d40ac84410b260daa00ec00f071200441c086b9071a1d541d591cd11fe478c4818825002610d400481ef02a6006c1bc957327025c1c37f815f02c60b04a3e82310cfa091c1b59149051600bca3782b5016a116408683230f42134c406401b8d72473447f884705e21e0415a8ba107e5004e1c6801107021d5400481ef001e0e24009836b2e0e0de48378ca3046e23bc48088ff110a211c00d83f325460e041c68755031647ba00dc0110702003c1c4838d0eaa004c1b5970706f2328c4808885001207bc47780b50efa176c4a48115142206e410e916f1a5210240d489470d8a12e402884c8802715d42664011801e0e241c687130ea22e6c1b5803f06f209842a083f2801300241c083b50e8e0e34287871301aa0fcc3ae800f0712004439d838d0ea21d1c21a875d00260bec1308378802713e43a8835b06a604641ae8525111227fa004c009071a1d543c5800f0712004c37f82f306da176c4a48379127e042c65184f509c61c4c480873910fa2214456851b0a4a148c1f7811908120d5c392801d03b6006c033816b07da1c841cd81e106d6162c191401d8e2603741c5401b86da24fc4a481db00ce160c1b584cd0b1610d40f08322802700241c687550ee6003c1c483f30036004c1bc401b803a002430183ad2ae622949c0801b0cea091c38b947b00f60dcc37c401d87e60024301800f07120e341c5801d06f20eb4ab99381058213843268ef50756072c82d401d8eaa1dcc009cca305ce17dc480400986ce1d8400482f306da15844ee400987e60024000800f07120eac1c683670ec2006c1bc828506d61d54186851105ce2eac0a993771202221435c877309ea0a4464e838b0cae0c8c009858d086a16140bb84e30a0e58144968d2a80273f140d583c9084e36fa004c3670ec2006c1bc838d0eaa003c1c482e71756055c0aa83ab26ee240435c877308da0d3c27a8741052213ec2eb8d4b002620549da80091ab2021c690401b875a0bec47c88a4801f0e341d9800f07e6006c1c08755003a0de41d4802500660d9caef82c125e61c52019c3a907e61e3c47f88470e2a0b0411c82c7006304c4095402580360e0400e8379071a003c1f9820306ce13ac2e98294804705b4120401da42e0e3400d8381001e0fcc1b5828f0f7e0de200dc3b30e8e10d4b6484cc8023453c1b5400f801e15041c0400f86da0ecc3c5800f08fe0292007c26909d60e341b387570f460de41d491cd120222b443e836d05e60ecc38981ab0bb60dc44a48b970e5e173411282c70386150c0f087390a9e1364191847d080d00368018ea3031243a2005c0ff020e0a4c1a882af278d001e00587b318c21bdc1e6800f001a1a6c16882e10002021c3908d6b017e001c6158881003605dc3b1802b02d20c049c084cb0bf606ca003c2d105c2003434d800b0dee35ac05f800f010e1ecc39086e3079a0004003846127da47143ee87a10bb1001e006869b00161bdc6b5800f010e1ecc39086e3079a0b6c168800128425c1c00381bf04960704031822680170034043801118c2002c26a8c5a80170034005920e8023004400682e10002021c052801d09ce173cb0883b0803b00cc007c00d05b60b44000808708ae5b0434d8461003a1dec3d4925d0e2e02943288b05040a02641c2400d8046000400783010efe00c40128c6105b60b441708087123e003437186ed140605e40af8195083e1d7a019c0870e41003e018802518c2003c16d82d105c2)))) (q (q (ReplayFast.packedGroup 6 0xd4181800702be0eb41cb8301005e4e0433a91bf05f64abcb8383d30072013e17c81e28073168c024813d258100d69c0867500160eb43bf8035047a0f6405d8976806b002c1d680a506ea0bec957815f072e5c1c1358821001e168c0a64019875a0d4410f8088801703fc005813f0106003e0b68087075a06acb838397034e4e04180802f05061a1c1d682fb255e1e8cab98009001e065c18381eb28fa043424a400f883e1a12005c0ff075a0becab987bf00160c049c080690d0e09243b18283005e065c007801901c615941838070801f0eb41809381049255cc3df80690506013a005c7bf075a55cc3bf839727020c048df80690d0e0a0c005853909720284a62817c80170eb40944009a702092434391bf114a0e8c18082fb001600243df826b007200d40f180fb06ea0dccb83815f0b4600bc20f80490972003c083403580ea0e8c18093810492229407f802f07c200d203ac3a30f7e002cab988a500d20c0407f9381049209fa034c0c715e201a201ad381007200d4aca4069800e0f4a027c77f00d100d61d183012702092445280ff005e00e434391bf2ae6002c004826b0efe00d4b8385a3083e12e44ad804f00d302840be4039a70209243438675237e22941d1830105f6002c00487bf04d61dfc4f392c32dda0f4c0a2807900ea022c01c80ff05520cfc017897929ce557cade89ef07d900e69c087bf001600241d1826b114a4b0c180824905f6043cb83815f0b4600bc9888048806b0c9c29a85a280371b6cada83d280171e8cab9800b114a05b43df82fb079e021c00483a304d65c1c0d1801b060607aca3e81950235006eb83826b00120e8c005830127020924452815f005e168c4ad81a70f7e107c3428447079e0b2c03182af135e0874ab9816d010e03dc08d400b80121efc1d1826b001603cc18088a527021a1c1249707034e057c2d18307005e106414181970d09002e3df83a301e6039c1808397034e20840a682fb114a0d04183815f01060b3c20a802e801306ac00480390f7e0e8c06b800b0b8e5bb40f195730036031a005c3a30072035c004800b0f7e01a407480c9006901a603483a30072078c3df82f880d355cc2de83a30072035c00587bf01fe541417d85330f4614a443b81b30602058c03885fb00d103a61d1867b07465bb40a195971e72061c729400987460022005c3a30602002c01c87bf01d20f3c06b8163021e078c57880ff067e46fc592410f87460be2074c0390f7e0e8c074891f035a137a074c1ab0cf500d61eb83da801706ac1d1800b05f65a6a005c3a3014a0234ab987bf07a6046408f803903f6395c4528035001603a43d181d10b8d01c67fe83d28073006c01c40498ec60124417403987460c041cb88a502be00bc9c08687237e01c404687a32ae616dc0d587bf018e03ec01c84210972019ea62819e807306ac1d187bf00e20234ab982fb114a031c07d8373079a09ac9c0867506021e8cb84882f0e2e043c09383a302fa531400b803900cd03ee1d183010f7e2b7c1e940c795e24e1408f83d280e30e8c004957303561efc1d188a5286a565c011807101d206e2038c1470b9d014e3d58b150b9100362c9846b2cd631943758fa5243e058439289f100a606ac03895c515e2541409281410bb6171c03a805b258617f4006825d16be06240e780c680e306ac0298fa50b265774b35816108d6487c0f187250e62125c1aa95650ae2067a029cfa50e4a1cc438e85932bba59ac0b2816108d6487c37581c10356000410183c30766016c14b820500e25714a82812502fa171c00c805302e60b4c247822a80e3164c2358fa52bba59ac90f805b052e1c9439886eb09d20d5c0f6820100e205f4a6284ad0a320aca038cfa50e4a1c740e0966b0b261df40b780fb04da171c03896ed017219bc7b08da10ece012a102c25303da0c2a101c1ab08d6487c2c993cb0045059e0b3841d07be0f1413983f083ef07fc3a381f7076e012a0fbc1ff276e07da0ffc1670b0e0ffa0fbc44507fe16241dd41f58b160ffa0bfc0070109050e0a193852dda51ccacb85290a62193c0fa976108d63e940a2817e83eb050c094938483af075c6a341e383c6090a0f9c3ff0b1611120f1c8e92171076eb788b1483b30f0c1e083b30ab9074e39d841683a358140be41cd93ae392c0e641cf9d360c5471e40b7953602dc57041cda8d63d0a0e5c79b006d070e1bd82b7077104de04d80c480670ed4a93864f0d921d743bd91450c56080c2588421079a0ef424b83530066091416b40ef8c3a04da05fc6cd0812106430681ef0d1102f605f80bd013e001c1e980ef0396068c0e141cb858e0f4c1d7935e829708e40a541c1811a0702098c23915a604c49af4031847200c207bc09909a60c0a02fc007014e023407b400980be0022007c6cf001d00463678010838f0e7400441a5834a00220e1c2cd00110706b5b8008800f001c00441bf8d9e078a0dcc6cf160506c62a38008835f163c00440ad815a00220d4c6cf097d0686108800882031b3c080419da4420022029c6cf00a5065662180088317199c00441858d0600220bfc50d001105ce367965282af1b3c6cc415594ce00220a5ca5b001105262728008828b1b3c120413da156002209cca29001104de83a8008826b1b3c7b741338d9e34ba096d1c5001104863678d24823f1b3c5a341198d9e) (q (ReplayFast.packedGroup 6 0x9401a81cb006a009401b87970b422c542cf81f7025e069c0d185510ef600f486490e700161cbcae29385149651a47888fa900c606cc084818f20a63a84a3e85f50afe345a005c087213a04bc86482170356007400d84a7012605b40b5947321ee01bc325812b0da206cc02c803f001500f60d582b8806b0094091864e804b0ed4a938541173600d4b7880250f1615440198c7507ca4cac0b34025ade200d401285510b0e0fe2012c78b0aa200cc9958b150b0e117c1fb8337074a15343a084f505ce154424681f7004a1d441da83f51b22273c46e861d1106447cb584035ade2015c2a881bd006a00142a980532b8a2e6c9a9803d00ab03fcafb40358aa200d2029c551162a01540a887ab0356014c2e784a72d8d01561da8b1500ae075c2d2805b0b3e015202dd63505f1015e9a983c92a3e15440d5804680ab1544023c1510b0e13ba01ec5510f56054458a83b501ae00f40bb84a72b8a015a01ec42705ed00d663a8150803b439c7b381911d41000e2b48079011a002402a83b30ad201e42de85b300aa00047e29039074616947868f0b010a016c00880330d1e1ac494d89031186000c182894906e2011c8118d4f08022f32001c00d0ace531425b801d1ed200f40018035066d01e67e28085004501562b48f0d010a3f1402a807903c616cc4bb4079801a002403c8ee701264b0c011808908860dda044c6cd0b6616f425a92a507c600447149319016501e616185b31cf101562b48fc5010a541401185b301ad003e58a800d0162003c363807900aa176a042c085011202342b44089810a053ca9a95ad02fd02161b6814f2b5a02142b784492c2614f458a95350a960024267808907320f441a38395072613d40124089829e14f4ad680850ade1124469814f0a7a54d4ad680850ade1124b0984cf09221ac40048eeb016215a41ae854b0b661e3401b8901000a22b439c8980810b15a4004800d06ba152c01981f30e9a293439c932c80f33bac2b5856680eb4edc008407183f20f92035c58d002101a600380ec8067013c01984c6809f00cc02783e680930ecc024404f801a00cc2894049913248941ca834700920dec259930a809306ac44988ad112a230caef83d107261cec62c4039a5ba250a019cb9b076a0044b788c750072130c246875d162a1a3c99280490cc211641fc83f70c9e15040fb83370aa60b9c39d851f07ea33a4019861d08be251c1d284a1220d012600896f118ea00e43ae93250986123458a868f0c9e16241fc83f70a8207dc19b855305ce1cec024803307ea1abc28f404988be1acc1d28237220e3064253914d0cd63aa445092250b5e06043c04039891a0f941ef841d09f2116419493530a82224c0fb816707e21cec01982e72c920faa008c011070e036c0088387076a1d7401c914f063d00e60088387088a09ac18d8039079601244b9855309f24d4c2a0831d004a09cc18c80330641012600896f1070d00e60088c75070d008604b80848023013c18e800906360b9c00884450e7600e401083b300922404456874d000e02d40f38319115613cc35a8763120622ec7c68317013e08e4098935d2c7e02b410e80bd017e068419f8549094e032a01cc04911fe211c004831b06420e9c027831d0f0200840a9803880430124480804f063a0044222800906360b9c4b9802106420e9c2d8818b06310086222874d009e0c7439d80210796154c0248901115a1da430e800906360b9c3b993f70bee0c62024c4450e9a0024405831a8023013c18e8021088a1cec3a6878b06060f2c004831b05ce019c4b9920d120222b40088049014a0d745d696710c3a4dfc18c4011804211141e5878b0606013c18e873b00ce25cc004831b0202131400840678e9a154c4e98901120a22b43e087690eda0d7405280230002066c01386d10b5d013e01083cb0f161dcc3d185db063611143a685870ab21ce418f88b112e615a427a832b009e0c0c0808a4d1b7e3eec1c18900809f00841e584450b0e0c7c458897309ea15642ed810b0f460c6c07a83a9271630ec480861d10fa22b40c580eb06320fbc06e8105054900860338445004225cc5268901110a22b43c9919d08121874312894706310086004804f0642008418e800d06360b9c2548094809f002418d83b300ce165c010831d001a013c3b184a906fa0ea418b91f51f620b1caef812b120624047668445063202a445d88ad0506189439d885a8043165c03487bf06360ea4006831f095213dc033804f26ea47d42bb89030cb6115445d88c3084a1b3418c8021088901a619080670f460c6c1d3800d063e13dc02781ab088a12a43a693d90e724dd448189010aee230c456865b084a165c8b886250631019e00684450e9a001c0468009211e0c6c254831d05ce2eaca1a83b30641013e35886b5034a0c62008c317190a0c74173878b02a60044117404986360ecc254822e8073321425440358b160c7200dcfa91ece0634873401983b60c0a00bc0070115003e23286a900d5002e87e90dd1f0203f47924009914a1dfc0059381237e19d4343800913ee037c00c400980160eb400783010f4655cc0d5801b02be0e5c01793810cea46fc17d92af2e0e00241ec83d3009e16dc2d9804900ce073400b843f0ebe094421088ed0101003e0af9707075a0024135803502d6068c0078fc50b4647fa01ac26b0016) (ReplayFast.packedGroup 6 0x230c209840f0e9a1ac42d2802b00020ecc00a802d0c3a18e4312801f004e00cc1e1865d0dae13042cd90231d0216cc4e0401f8c4a18dc31c861d059200ac1d9801503a6105c5268901115a104c207874d0356169415d86d10ed60bfc01b839f10aa1f2400f83611301007e20784130f92155400f4037806e0f0c08e402d859206ac00c802b0766005400081d3082e293448188c3104a104c207874d0d621dcc2d289130a060d7c1b0803b0576011cb8284c108725564187966510b200441cf802d090211dc6f388cb298a09ec73a40478d1e01d201dc6b12082196432e868f008d00ae0e98417149a240c46188250826103c3a686b10b4a00ac15a82c7002a00ec82089130a06196432e868f06be0d84023c4390a3a0a1a01dc2b5149a240445689031186104c207874d0d6206ac2d2861d0c721894019865d0dae166c80690110b660f3480587671fdd00ce85881ef053900ae5268901115a1d3435881ab0b4a0f4c1ec835d14ea177421e863903f200ac7ef90a50b3616dc851402b8c7206ac2d282bb0da21dac80485b7201900661d180d103aa0b1c09895df03922acc1e981ef162e074c45340038012003c2d2869100060e8c1d483ab00e229344818901118609c4b8282b5115a2e8415e800f0b4a000c1d58009075201c40e9874d0ed2105c2ee835f0826103c06883a3061e20545268903118622ec47f841703a6169403885dd06be1a44358919d083600340f28033162e590cb3c81b503e1000e348874d00121ac400793d91206240447f88c3115a211c39c800300764104b8285dd0a0625848ce8217057a10e42a5802b06ba510400c402b890a122c6344019835616942078413002a106c22983b3201e16ec0f2802b0032045a01dc0030012003c312861d007607e4175845d27ee0cba01dc6250c3a4f6448188250d2208cc15b88d703de0a74175832f0b7e1d8473840038e724f6448088ad1206230c412881d0d221d34358800f0356169401d89e3056e258446b86d70512187431c81ef0982166c1b685db0b9a00047408d1913820394001403b8012003c39c869105e62efc01d82a703c200442c5800d08bd00ee34882f3177e25240e2836d27b224044568903118620743a686b10ee606ac2d283b304d22e5c62c859508ea06ec15a8b1703c21b5c8208235002218e42cd825b1a4211e2019c33706fa0fe2011c58b07f1003e0048033007616740148085001e1254044804706da056c01180a5035214ea01dc03300b65c1c014801b010a021c013819b001e3184213803b009a01240ad804a809b02140ad809280931d34ab786d10f7900ee044808518c200140de806f0e72019a019c08518c200ec71c80330022130c2419139224a0484099844702ae01dc0d3867b20be434419e86f080670124042803b1c72371c026808702d600dc0138f2904aa0174001803280bb003c2e0404d98c2434414d8eeb09ae05f401183b1127607641ec4049810a371c01d8c612d22012402686011fb643442438174809b003c0428087004e38e424a82550111012671c8c610022130c2419139224a05e40d38132807700ec024816d2d22126a024c08518c200ec00884c32272038c09a90d080770214630803b004643440428c610536053c268857280770214043816d02e2009c0448fbd1e5200ec24490e2807705c479480e70067145489f4029995a0042007c013049a11cc058932b2ae64edc014807f00f6081c16a82b100c23bf48fb81df043a08fc019811702fa05ec410816900920f240709151001e020c044802703fa0a0406687d9105a0afc84d90a901fa00ea024c0b1005201ec03f80132ae60b5403081df0066045c1b2817b15ee47dc11f81690dc216749c240338d5202c47828fc1093100a6058803300520124026817d01f205e2026c6a90162069c043804d1e0a0ff424c404983460122014c033005202c4009807303d2021c0308049822205f2019c0b10066021c0bc817d000e4edc009812700f900ce35480b100263c141b283fb00e5004e032801300ca55cc0d58049002225248e0836d038a1424011873d011a00cc358805d0982179c31681f480bb01940d580112ae601241b68023011a00cc35891c10a121a4c4a481c50bb6044c17985a5060a01ac02e83a3177e07d2035c0110d261cf40bc975f1dce372c2028de91c2e2f340df943308010196024849b01621aa43f3806b022a044c03080650dea0c940ee804d0292069c03ec085004501ae35480b11c1e05f40d181a7010e0134b328f05011d012600685db18c2044c8a8846b0ad2006c03e80cf2d2214140c9806a8017002c02440938016070a045c00b0a7d02260058100810b002c181407d80160caa03cc00b014501be00584b280c7002c233405b8016168a02cc00b07a1015e00583b880ab002c1cc405380160e5201fc00b072500f6005837a806b002c1b7402580160d1a00ec77d0e3a1c9427f8a4a80371c84005c00b01b5006603e807b0171002e01280370f5600640128b950f36167c0fb801b172a16842a88025001600643d5879b0b3e07dc01a95c500aa00745ca800b00321eac3cd859f03ee0ae417b401d804a00640058b950aa21eac3cd859f03ee00d4253976118c202ac0c1801c806b006c01a82b91ecd00d60c3801d8572400200dc2b921cd006600d87ab0031006e01280368017))) (q (ReplayFast.packedGroup 5 0x6423581a32ad611ac06794e502da002c0b28001000a0f3c1e483510bb600540078569000e004c27882fd003e51f416e801c803f000400283cf07920d440d381a3000e052c06187e929f202dc4a38a108027000400283cf07920d442ed8015001e15a400383550ec2007c00e809f00261fa413a401f849a23dc16e401d8946318200cc00503460f241e792a1008a005e00e9566802b003c21340138002027c00380310472465c05e400fa2a231842c3800103fe000c6308009000e0fe41d4849b01de30ea002c001000e03040144003800600340458003000a458c005c00122a2003406c816d003500160008003013a1df4283850509fe029c04c80d901a604b400b8d6b015e112c662802f00d2055454e4003806a336c0008007011a423c09b80788003003c2d2800100b2000c004804f00a64cac3bb803d0d2208d41d98005004a01bc39d82e7001a00d40ac934f09ee002c424936704f200fc8f98054800b176c4a481e123361732001c001001e16940019573276e013a001c001000600d402b803d01260024348800100b2003c2d2804f00a60e94002884b104a230c46b89612c3e07bc30e8091007d00161d286b328824d84012870d03c22ea40314001801e002400084370752001494d801911fe0f54423801502b21e04009850a803300149958001000607ca00ac00d07fd00160048001086e0ea4358800f0096113c348823500060ffc464929b000a240c47f88470bb625241d980390b9a00440f0919a800700340074001801e003400f862d0006003c000801300321822000c01f0c4a00541d493d9120a1fdc47f884723c6000c00088c902b2008c013833309160e8419788512bbe11749b0874505da0bbc0db8576804f0ea49ec88ff05ce03c2011c04300820662000c01f0c4a18dc31c801507524f6447f8847120222b448188c300061d3400781ab0b4a0c2419b846f08e20fd439d95df08be1e040a9823b02f205dc00894c500a21daca3f81530c3a06ac706838512e216cc00083c30b6e34243688222803f00541d493d911fe211c48088ad1206230c001874d0d62003c0d5801f0046003439c89130a0604ec8ce8027066e0fdc237847106be156c01581530476004434791ae80574a8c3c0865d04e2253cb824027801e008c2c580748047007c00a8003001e06ac199873b05ce008c006830880470ea49ec88ff108e2404456890311861ac49b088e5062208c432e83b324323164162401f802a0ea49ec80030e9a003c00982f302ba1824006801983c2020200ac0030012003c0d582c9002a003403680230021005600780090006074c0d582c90032293448088ad1206) (q (ReplayFast.packedGroup 3 0x2400186b9001a1dcc0ce80c5038e0ccc345809b06720a8c3aa85d11189003600480050026004422c800d066d003e0d58004800f00040034009800200140048007011a0082004c0050002003c0028001001a025c053861d000e023408181ab018a026c004858b05560c2445f83f88027000402f8004801f017c008400b80020234002c005001e006a002c00b000a0ae40ff40058002004c007800b00b600141e783c90ad2001c87d90db217a3dfc2b6821701fa05ac79140138002003c005805b000a0f3c0d18569000e1cbc9c2947f002a3edc87d90db217a1224791400b800a0f3c1e481a300161cc400b400b801e) (ReplayFast.packedGroup 1 0x1c0058005211e003c002800b000e0004001818507660dd41b981af01aa026c0d881390b9d000e004845d000e0014007800b0002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36092 : (runProg 6 (evenMask 217) (s36092,get4 s36092 0) p36092).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z295 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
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
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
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
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2604 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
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
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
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
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4495 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [1] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 61] [2] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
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
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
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
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6133 := (m.poolC false [9, 30] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [48] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 30] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [6, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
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
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h42 h46 h47 h62 h64 h78 h91 h94 h96 h103 h106 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u39 := (R u103 Z1977 103)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s36092 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3477,(R Z7448 u94 94),(R u1 Z4 1)⟩,⟨(R u91 Z958 91),Z4696,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1761,(R Z5707 u62 62),Z1761,Z1761⟩,⟨Z2611,(R Z6817 u64 64),Z2611,Z2611⟩⟩,⟨⟨(R u68 Z174 68),Z3716,Z7618,(R u68 Z174 68)⟩,⟨Z1137,Z5168,Z1137,Z1137⟩,⟨(R u46 Z1939 46),(R Z5863 u124 124),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u117 Z2748 117),Z6944,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z427 65),Z3883,(R (R (R Z7767 u47 47) u64 64) u94 94),(R u65 Z427 65)⟩,⟨(R u121 Z1279 121),Z5303,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2123 121),Z6234,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2910,(R Z7117 u64 64),Z2910,Z2910⟩⟩,⟨⟨(R u15 Z707 15),Z4494,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1452,Z5554,Z1452,Z1452⟩,⟨(R Z2345 u110 110),(R Z6549 u94 94),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R Z3205 u110 110),Z7285,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3536,Z7474,(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),Z4718,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z1803 103),(R (R Z5814 u62 62) u124 124),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2668,(R (R Z6847 u64 64) u94 94),Z2668,Z2668⟩⟩,⟨⟨(R Z250 u14 14),Z3759,(R (R Z7651 u64 64) u94 94),(R Z250 u14 14)⟩,⟨Z1167,(R Z5185 u62 62),Z1167,Z1167⟩,⟨(R u103 Z2008 103),(R Z5989 u94 94),(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u117 Z2785 117),(R Z6996 u94 94),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4182 u62 62),(R Z7809 u47 47),(R u91 Z529 91)⟩,⟨Z1317,Z5354,Z1317,Z1317⟩,⟨Z2198,Z6313,Z2198,Z2198⟩,⟨(R u121 Z2935 121),(R Z7151 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4610 u124 124),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R (R Z1526 u14 14) u32 32) u62 62),Z5572,(R (R (R Z1526 u14 14) u32 32) u62 62),(R (R (R Z1526 u14 14) u32 32) u62 62)⟩,⟨(R u103 Z2444 103),(R Z6618 u47 47),(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3261,(R Z7342 u64 64),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3586,(R Z7509 u47 47),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1062 117),Z5067,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1851 68),Z5831,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2693,Z6901,Z2693,Z2693⟩⟩,⟨⟨Z334,Z3799,(R (R Z7686 u47 47) u64 64),Z334⟩,⟨Z1205,Z5227,Z1205,Z1205⟩,⟨Z2030,(R Z6062 u94 94),Z2030,Z2030⟩,⟨(R u117 Z2836 117),(R Z7028 u47 47),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u68 Z580 68),Z4268,(R Z7848 u64 64),(R u68 Z580 68)⟩,⟨(R u91 Z1377 91),(R Z5395 u62 62),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2237,Z6370,Z2237,Z2237⟩,⟨(R u57 (R u42 Z2956 42) 57),Z7191,(R u57 (R u42 Z2956 42) 57),(R u57 (R u42 Z2956 42) 57)⟩⟩,⟨⟨(R u65 Z854 65),Z4649,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u96 Z1638 96),Z5674,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2499,(R Z6686 u64 64),Z2499,Z2499⟩,⟨Z3337,Z7399,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3633,(R Z7545 u64 64),(R u4 Z157 4)⟩,⟨Z1105,Z5114,Z1105,Z1105⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z5847 u124 124),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u53 Z2728 53),Z6921,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z372 68),Z3839,(R Z7730 u47 47),(R u68 Z372 68)⟩,⟨(R u96 Z1228 96),Z5285,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u103 Z2066 103),Z6133,(R u103 Z2066 103),(R u103 Z2066 103)⟩,⟨Z2893,Z7076,Z2893,Z2893⟩⟩,⟨⟨(R u78 Z632 78),Z4385,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1410,(R Z5412 u124 124),Z1410,Z1410⟩,⟨Z2261,(R Z6482 u47 47),Z2261,Z2261⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7245 u47 47),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z905,Z4672,Z905,Z905⟩,⟨(R u65 Z1689 65),(R Z5691 u62 62),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,(R Z6763 u64 64),Z2560,Z2560⟩,⟨Z3412,Z7426,Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3493,Z7455,(R u1 Z10 1)⟩,⟨(R u4 Z973 4),(R Z4701 u62 62),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1765,(R Z5794 u62 62),Z1765,Z1765⟩,⟨Z2634,Z6823,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z186 1),Z3722,(R (R Z7631 u47 47) u64 64),(R u1 Z186 1)⟩,⟨Z1154,Z5172,Z1154,Z1154⟩,⟨Z1962,(R Z5867 u124 124),Z1962,Z1962⟩,⟨(R u117 Z2752 117),(R Z6958 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z436,Z3954,Z7785,Z436⟩,⟨Z1290,(R Z5308 u62 62),Z1290,Z1290⟩,⟨(R Z2131 u106 106),Z6270,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z2920 57),(R Z7127 u64 64),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u15 Z713 15),Z4500,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1470,Z5560,Z1470,Z1470⟩,⟨(R u46 Z2350 46),(R (R Z6565 u64 64) u94 94),(R u46 Z2350 46),(R u46 Z2350 46)⟩,⟨(R (R Z3209 u94 94) u110 110),(R Z7292 u64 64),(R (R Z3209 u94 94) u110 110),(R (R Z3209 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3547,(R Z7480 u47 47),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R (R Z4723 u62 62) u124 124),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1818,Z5819,Z1818,Z1818⟩,⟨Z2673,(R Z6860 u47 47),Z2673,Z2673⟩⟩,⟨⟨(R u78 Z262 78),Z3775,Z7660,(R u78 Z262 78)⟩,⟨Z1176,Z5189,Z1176,Z1176⟩,⟨(R u103 Z2013 103),(R Z6018 u47 47),(R u103 Z2013 103),(R u103 Z2013 103)⟩,⟨(R u117 Z2789 117),Z7004,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4190,Z7818,(R u4 Z548 4)⟩,⟨Z1330,Z5359,Z1330,Z1330⟩,⟨Z2219,Z6326,Z2219,Z2219⟩,⟨(R u121 Z2940 121),(R (R Z7171 u47 47) u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z799 78),Z4620,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u15 Z1569 15),Z5577,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u46 Z2467 46),(R Z6642 u47 47),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨(R u96 Z3299 96),(R Z7357 u94 94),(R u96 Z3299 96),(R u96 Z3299 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3593,Z7516,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1069 117),Z5076,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1859 68),(R (R Z5835 u62 62) u124 124),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2704,Z6906,Z2704,Z2704⟩⟩,⟨⟨(R u4 Z341 4),Z3806,(R Z7692 u94 94),(R u4 Z341 4)⟩,⟨Z1212,Z5231,Z1212,Z1212⟩,⟨(R Z2052 u39 39),Z6082,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u117 (R u103 Z2846 103) 117),(R (R Z7035 u47 47) u64 64),(R u117 (R u103 Z2846 103) 117),(R u117 (R u103 Z2846 103) 117)⟩⟩,⟨⟨(R u68 Z587 68),Z4290,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1384 91),(R Z5400 u124 124),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2241,(R Z6409 u94 94),Z2241,Z2241⟩,⟨(R (R Z2998 u106 106) u124 124),Z7196,(R (R Z2998 u106 106) u124 124),(R (R Z2998 u106 106) u124 124)⟩⟩,⟨⟨Z877,Z4653,Z877,Z877⟩,⟨(R u96 Z1642 96),(R Z5678 u62 62),(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨(R Z2503 u110 110),(R Z6710 u64 64),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3353,Z7406,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3642,(R (R Z7565 u47 47) u64 64),(R u68 Z162 68)⟩,⟨Z1118,Z5132,Z1118,Z1118⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z5851 u124 124),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2735 53),Z6927,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3858,(R (R Z7738 u47 47) u94 94),(R u68 Z379 68)⟩,⟨(R u57 Z1244 57),(R Z5290 u62 62),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2071,Z6150,Z2071,Z2071⟩,⟨Z2898,(R Z7081 u64 64),Z2898,Z2898⟩⟩,⟨⟨(R Z651 u79 79),(R Z4413 u62 62),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R (R Z1419 u27 27) u32 32),(R Z5416 u124 124),(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6494 u94 94),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R Z3073 u64 64),(R (R Z7254 u47 47) u94 94),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z914,Z4678,Z914,Z914⟩,⟨(R u65 Z1700 65),(R Z5695 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2584,Z6785,Z2584,Z2584⟩,⟨Z3418,Z7432,Z3418,Z3418⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3500,(R Z7460 u64 64),(R u1 Z16 1)⟩,⟨(R u4 Z982 4),Z4705,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1789,(R Z5800 u62 62),Z1789,Z1789⟩,⟨Z2649,(R Z6828 u64 64),Z2649,Z2649⟩⟩,⟨⟨(R u65 Z208 65),Z3735,Z7638,(R u65 Z208 65)⟩,⟨Z1158,Z5177,Z1158,Z1158⟩,⟨(R Z1971 u110 110),(R Z5871 u62 62),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2757 53),Z6973,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u78 Z467 78),Z4134,(R Z7790 u64 64),(R u78 Z467 78)⟩,⟨Z1296,(R Z5312 u62 62),Z1296,Z1296⟩,⟨(R u42 Z2145 42),(R Z6292 u64 64),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u57 Z2927 57),(R Z7132 u94 94),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4508 u62 62),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1487,(R Z5564 u62 62),Z1487,Z1487⟩,⟨Z2428,Z6581,Z2428,Z2428⟩,⟨(R (R Z3234 u47 47) u64 64),Z7298,(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3563,(R (R Z7487 u47 47) u64 64),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z4727 u124 124),Z1023,Z1023⟩,⟨(R u4 Z1828 4),Z5823,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2679,(R Z6871 u47 47),Z2679,Z2679⟩⟩,⟨⟨(R u78 Z274 78),Z3782,Z7671,(R u78 Z274 78)⟩,⟨Z1180,Z5194,Z1180,Z1180⟩,⟨(R u103 Z2021 103),Z6030,(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u53 Z2808 53),(R Z7013 u47 47),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u4 Z557 4),Z4240,(R Z7834 u47 47),(R u4 Z557 4)⟩,⟨(R Z1337 u94 94),Z5383,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2224,(R Z6340 u47 47),Z2224,Z2224⟩,⟨(R u121 Z2944 121),Z7177,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4629,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u96 Z1583 96),(R Z5581 u124 124),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2485,(R Z6662 u47 47),Z2485,Z2485⟩,⟨(R u96 Z3306 96),(R Z7367 u47 47),(R u96 Z3306 96),(R u96 Z3306 96)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3598,(R Z7525 u94 94),(R u4 Z145 4)⟩,⟨Z1087,Z5083,Z1087,Z1087⟩,⟨(R u68 Z1864 68),Z5839,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2715,Z6910,Z2715,Z2715⟩⟩,⟨⟨(R u4 Z351 4),Z3826,Z7706,(R u4 Z351 4)⟩,⟨(R u96 Z1217 96),Z5249,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u103 Z2057 103),(R Z6100 u64 64),(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2878,(R Z7050 u47 47),Z2878,Z2878⟩⟩,⟨⟨Z595,(R Z4303 u124 124),Z595,Z595⟩,⟨(R u91 Z1388 91),Z5404,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u42 Z2246 42),Z6430,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u57 Z3002 57),Z7206,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z888,Z4658,Z888,Z888⟩,⟨(R u96 Z1652 96),Z5682,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6730 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3372,(R Z7413 u94 94),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3649,(R Z7577 u64 64),(R u68 Z166 68)⟩,⟨Z1125,Z5137,Z1125,Z1125⟩,⟨(R u117 Z1917 117),(R Z5855 u62 62),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2739 117),Z6934,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u1 Z392 1),Z3862,(R (R Z7745 u47 47) u94 94),(R u1 Z392 1)⟩,⟨(R Z1256 u27 27),(R Z5295 u124 124),(R Z1256 u27 27),(R Z1256 u27 27)⟩,⟨Z2082,Z6174,Z2082,Z2082⟩,⟨Z2902,Z7087,Z2902,Z2902⟩⟩,⟨⟨(R u78 Z689 78),Z4418,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u91 Z1423 91),Z5525,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R Z2293 u124 124),(R Z6530 u64 64),(R Z2293 u124 124),(R Z2293 u124 124)⟩,⟨(R Z3078 u64 64),(R Z7262 u47 47),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z938 u27 27),(R Z4685 u62 62),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u42 Z1720 42),(R Z5699 u124 124),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2601,(R Z6792 u64 64),Z2601,Z2601⟩,⟨Z3427,Z7437,Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3527,Z7466,(R u65 Z22 65)⟩,⟨(R u4 Z989 4),(R Z4713 u62 62),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u103 Z1796 103),(R Z5805 u62 62),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨Z2662,Z6834,Z2662,Z2662⟩⟩,⟨⟨(R u65 Z218 65),Z3741,(R Z7643 u94 94),(R u65 Z218 65)⟩,⟨Z1163,(R Z5181 u62 62),Z1163,Z1163⟩,⟨(R Z1975 u110 110),Z5958,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2781 117),Z6987,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z493,Z4168,Z7801,Z493⟩,⟨Z1305,Z5336,Z1305,Z1305⟩,⟨(R u46 (R u42 Z2154 42) 46),Z6304,(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨(R u121 Z2931 121),(R Z7142 u47 47),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4512,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨(R Z1498 u94 94),Z5568,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2433,(R Z6597 u64 64),Z2433,Z2433⟩,⟨Z3245,(R Z7304 u47 47),Z3245,Z3245⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3581,Z7501,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1053 117),(R Z4731 u62 62),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1836 4),Z5827,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2684,(R (R Z6882 u47 47) u64 64),Z2684,Z2684⟩⟩,⟨⟨(R u15 Z295 15),Z3787,Z7676,(R u15 Z295 15)⟩,⟨Z1189,(R Z5206 u62 62),Z1189,Z1189⟩,⟨(R u103 Z2026 103),Z6050,(R u103 Z2026 103),(R u103 Z2026 103)⟩,⟨(R u53 Z2821 53),(R Z7021 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z564 4),(R Z4248 u62 62),(R (R Z7841 u47 47) u64 64),(R u4 Z564 4)⟩,⟨(R u91 Z1370 91),Z5391,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2233,Z6350,Z2233,Z2233⟩,⟨(R u57 (R u42 Z2949 42) 57),Z7183,(R u57 (R u42 Z2949 42) 57),(R u57 (R u42 Z2949 42) 57)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4642 u62 62),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u91 Z1590 91),(R Z5585 u124 124),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2489,(R Z6677 u47 47),Z2489,Z2489⟩,⟨Z3319,Z7390,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3603,(R Z7536 u47 47),(R u4 Z153 4)⟩,⟨Z1098,Z5103,Z1098,Z1098⟩,⟨(R u53 Z1879 53),Z5843,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2721 53),Z6915,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z365 68),Z3830,Z7721,(R u68 Z365 68)⟩,⟨(R u96 Z1222 96),(R Z5256 u62 62),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u103 Z2061 103),Z6118,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨(R Z2884 u64 64),Z7071,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u15 Z615 15),(R Z4307 u62 62),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u91 Z1392 91),Z5408,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u42 Z2254 42),Z6457,(R u42 Z2254 42),(R u42 Z2254 42)⟩,⟨(R u121 Z3036 121),(R Z7226 u64 64),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨Z897,(R Z4665 u62 62),Z897,Z897⟩,⟨(R u96 (R Z1656 u94 94) 96),Z5686,(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6738 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3378,(R Z7422 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3696,(R (R Z7596 u64 64) u94 94),(R u68 Z170 68)⟩,⟨Z1129,Z5164,Z1129,Z1129⟩,⟨Z1928,Z5859,Z1928,Z1928⟩,⟨(R u117 Z2743 117),Z6938,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u65 Z418 65),Z3875,(R (R Z7758 u64 64) u94 94),(R u65 Z418 65)⟩,⟨(R u121 Z1271 121),Z5299,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u57 Z2095 57),Z6202,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2906,(R Z7106 u64 64),Z2906,Z2906⟩⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),Z4488,(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u96 Z1432 96),(R Z5529 u124 124),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2334,(R Z6538 u94 94),Z2334,Z2334⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z7277 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u91 Z945 91),Z4690,(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1741,(R Z5703 u62 62),Z1741,Z1741⟩,⟨Z2607,Z6799,Z2607,Z2607⟩,⟨Z3469,Z7442,Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3488,(R (R Z7450 u47 47) u94 94),(R u1 Z5 1)⟩,⟨(R u91 Z961 91),(R Z4697 u124 124),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨(R Z1762 u106 106),Z5789,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2613,(R Z6819 u94 94),Z2613,Z2613⟩⟩,⟨⟨Z175,Z3718,Z7621,Z175⟩,⟨Z1146,(R Z5169 u124 124),Z1146,Z1146⟩,⟨(R u46 Z1942 46),(R Z5864 u62 62),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u117 Z2749 117),(R Z6945 u64 64),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u65 Z428 65),Z3884,(R (R Z7768 u64 64) u94 94),(R u65 Z428 65)⟩,⟨(R u121 Z1280 121),(R Z5305 u62 62),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2125 121),Z6246,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2911,Z7119,Z2911,Z2911⟩⟩,⟨⟨(R u15 Z708 15),Z4495,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1453,(R Z5557 u62 62),Z1453,Z1453⟩,⟨(R Z2346 u110 110),(R (R Z6557 u47 47) u94 94),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨(R Z3206 u94 94),(R Z7286 u64 64),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3539,(R Z7476 u47 47),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),Z4720,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1805,(R Z5815 u124 124),Z1805,Z1805⟩,⟨Z2669,(R Z6855 u64 64),Z2669,Z2669⟩⟩,⟨⟨Z251,Z3760,Z7654,Z251⟩,⟨Z1169,Z5186,Z1169,Z1169⟩,⟨(R u103 Z2010 103),Z5994,(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u117 Z2786 117),(R (R Z6998 u47 47) u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4183 u62 62),Z7810,(R u91 Z535 91)⟩,⟨Z1322,Z5355,Z1322,Z1322⟩,⟨(R Z2210 u47 47),Z6314,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u121 Z2936 121),(R Z7164 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4612 u124 124),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1553,Z5573,Z1553,Z1553⟩,⟨(R Z2450 u79 79),Z6622,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3263,(R Z7352 u64 64),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3587,Z7510,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u117 Z1064 117),Z5069,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1853 68),(R Z5832 u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2695,Z6902,Z2695,Z2695⟩⟩,⟨⟨(R u4 Z335 4),Z3800,(R Z7687 u64 64),(R u4 Z335 4)⟩,⟨(R Z1207 u32 32),Z5228,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2044,Z6070,Z2044,Z2044⟩,⟨(R u117 Z2843 117),Z7029,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u68 Z581 68),Z4277,(R (R Z7852 u47 47) u64 64),(R u68 Z581 68)⟩,⟨(R u91 Z1378 91),Z5396,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2238,Z6378,Z2238,Z2238⟩,⟨(R u121 Z2977 121),(R Z7192 u94 94),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z859,Z4650,Z859,Z859⟩,⟨(R u96 Z1639 96),Z5675,(R u96 Z1639 96),(R u96 Z1639 96)⟩,⟨Z2500,(R Z6688 u64 64),Z2500,Z2500⟩,⟨Z3341,Z7400,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3635,(R Z7551 u64 64),(R u4 Z158 4)⟩,⟨Z1108,Z5129,Z1108,Z1108⟩,⟨(R u117 Z1903 117),(R Z5848 u62 62),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2729 53),Z6923,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z373 68),Z3840,(R (R Z7731 u47 47) u64 64),(R u68 Z373 68)⟩,⟨Z1231,Z5286,Z1231,Z1231⟩,⟨Z2067,Z6138,Z2067,Z2067⟩,⟨Z2894,Z7077,Z2894,Z2894⟩⟩,⟨⟨(R u78 Z633 78),Z4398,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R Z1415 u27 27) u32 32),(R Z5413 u62 62),(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2267,Z6486,Z2267,Z2267⟩,⟨(R u121 (R u91 Z3041 91) 121),(R Z7247 u64 64),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z908,Z4673,Z908,Z908⟩,⟨(R u65 Z1692 65),Z5692,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2576,(R Z6778 u64 64),Z2576,Z2576⟩,⟨Z3413,Z7428,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3495,Z7456,(R u1 Z12 1)⟩,⟨(R u4 Z976 4),(R Z4702 u62 62),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1773,Z5796,Z1773,Z1773⟩,⟨Z2635,Z6824,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z202 65),Z3725,(R Z7632 u64 64),(R u65 Z202 65)⟩,⟨Z1155,Z5174,Z1155,Z1155⟩,⟨Z1963,(R Z5868 u62 62),Z1963,Z1963⟩,⟨Z2753,Z6964,Z2753,Z2753⟩⟩,⟨⟨Z440,Z4122,(R Z7786 u64 64),Z440⟩,⟨Z1291,Z5309,Z1291,Z1291⟩,⟨(R u46 (R u42 Z2137 42) 46),(R Z6282 u47 47),(R u46 (R u42 Z2137 42) 46),(R u46 (R u42 Z2137 42) 46)⟩,⟨(R u57 Z2921 57),(R Z7128 u94 94),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4502 u124 124),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1471,Z5561,Z1471,Z1471⟩,⟨(R u46 (R u42 Z2353 42) 46),(R (R Z6568 u64 64) u94 94),(R u46 (R u42 Z2353 42) 46),(R u46 (R u42 Z2353 42) 46)⟩,⟨Z3211,Z7295,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3548,Z7481,(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R (R Z4724 u62 62) u124 124),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1822 4),(R Z5820 u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2674,Z6861,Z2674,Z2674⟩⟩,⟨⟨(R u78 Z263 78),Z3776,Z7661,(R u78 Z263 78)⟩,⟨Z1177,(R (R Z5190 u62 62) u124 124),Z1177,Z1177⟩,⟨(R u103 Z2014 103),Z6022,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨Z2805,(R Z7006 u47 47),Z2805,Z2805⟩⟩,⟨⟨(R u4 Z551 4),Z4228,Z7821,(R u4 Z551 4)⟩,⟨Z1334,(R Z5360 u124 124),Z1334,Z1334⟩,⟨Z2220,Z6329,Z2220,Z2220⟩,⟨(R u121 Z2941 121),(R Z7172 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),Z4624,(R u96 (R u78 Z800 78) 96),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u15 Z1573 15),(R Z5578 u124 124),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u46 Z2469 46),Z6646,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨(R u96 Z3300 96),(R (R Z7361 u64 64) u94 94),(R u96 Z3300 96),(R u96 Z3300 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3594,(R Z7521 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1070,Z5080,Z1070,Z1070⟩,⟨(R u68 Z1860 68),(R Z5836 u124 124),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2705,(R Z6907 u94 94),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z345 4),Z3808,(R Z7695 u94 94),(R u4 Z345 4)⟩,⟨(R u96 Z1213 96),(R Z5232 u124 124),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨(R Z2053 u39 39),(R Z6090 u47 47),(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨(R u117 Z2847 117),(R Z7036 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u68 Z589 68),Z4295,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1385 91),(R Z5401 u62 62),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2242,Z6413,Z2242,Z2242⟩,⟨Z2999,Z7197,Z2999,Z2999⟩⟩,⟨⟨Z882,Z4654,Z882,Z882⟩,⟨(R u96 Z1649 96),Z5679,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2504 u110 110),Z6716,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3355,(R Z7408 u47 47),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3644,(R Z7566 u64 64),(R u68 Z163 68)⟩,⟨Z1121,Z5134,Z1121,Z1121⟩,⟨(R u117 (R u103 Z1911 103) 117),(R Z5852 u62 62),(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2736 53),(R Z6929 u47 47),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z384,Z3859,(R Z7739 u94 94),Z384⟩,⟨(R u57 Z1245 57),Z5291,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2072,(R Z6158 u47 47),Z2072,Z2072⟩,⟨Z2899,Z7083,Z2899,Z2899⟩⟩,⟨⟨(R u78 Z679 78),(R Z4414 u62 62),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1420 u32 32),(R Z5417 u62 62),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2290 u106 106),Z6497,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3074 u64 64),(R (R Z7256 u64 64) u94 94),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z915,Z4680,Z915,Z915⟩,⟨(R u65 Z1703 65),(R Z5696 u62 62),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6787,Z2585,Z2585⟩,⟨Z3422,(R Z7433 u64 64),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3501,Z7462,(R u1 Z18 1)⟩,⟨(R u4 Z984 4),Z4708,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1791 u39 39),Z5801,(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨Z2658,(R Z6829 u94 94),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z212 65),Z3737,(R Z7640 u47 47),(R u65 Z212 65)⟩,⟨Z1160,Z5178,Z1160,Z1160⟩,⟨(R Z1972 u110 110),(R (R Z5872 u62 62) u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2759 53),Z6976,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z472 78),Z4142,(R Z7794 u47 47),(R u78 Z472 78)⟩,⟨Z1299,Z5328,Z1299,Z1299⟩,⟨(R u46 (R u42 Z2147 42) 46),Z6294,(R u46 (R u42 Z2147 42) 46),(R u46 (R u42 Z2147 42) 46)⟩,⟨(R u57 Z2928 57),(R (R Z7134 u47 47) u94 94),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4509,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨(R Z1495 u94 94),Z5565,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u103 Z2429 103),(R Z6590 u47 47),(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨(R (R Z3235 u47 47) u64 64),Z7299,(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3566,(R Z7488 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R Z4728 u124 124),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1831 4),Z5824,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2680,(R Z6873 u64 64),Z2680,Z2680⟩⟩,⟨⟨Z277,Z3783,(R Z7672 u64 64),Z277⟩,⟨Z1181,Z5201,Z1181,Z1181⟩,⟨(R u103 Z2023 103),Z6034,(R u103 Z2023 103),(R u103 Z2023 103)⟩,⟨(R u53 Z2810 53),Z7014,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4242 u124 124),Z7835,(R u4 Z560 4)⟩,⟨Z1338,(R Z5387 u124 124),Z1338,Z1338⟩,⟨Z2225,Z6342,Z2225,Z2225⟩,⟨(R u121 Z2945 121),Z7179,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u1 Z819 1),Z4636,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u96 (R u91 Z1584 91) 96),(R Z5582 u62 62),(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨Z2486,Z6666,Z2486,Z2486⟩,⟨(R u96 Z3310 96),(R Z7369 u64 64),(R u96 Z3310 96),(R u96 Z3310 96)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3599,(R Z7526 u94 94),(R u4 Z149 4)⟩,⟨Z1088,(R Z5085 u124 124),Z1088,Z1088⟩,⟨Z1865,(R Z5840 u124 124),Z1865,Z1865⟩,⟨(R Z2716 u124 124),Z6911,(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u4 Z352 4),Z3827,Z7707,(R u4 Z352 4)⟩,⟨Z1218,Z5250,Z1218,Z1218⟩,⟨(R u103 Z2058 103),Z6102,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R Z2880 u64 64),(R Z7052 u64 64),(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z599,(R Z4304 u124 124),Z599,Z599⟩,⟨(R u91 Z1389 91),(R Z5405 u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2248,Z6442,Z2248,Z2248⟩,⟨(R u57 Z3010 57),Z7210,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z890,Z4659,Z890,Z890⟩,⟨(R u96 (R Z1653 u94 94) 96),Z5683,(R u96 (R Z1653 u94 94) 96),(R u96 (R Z1653 u94 94) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6734,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3373,Z7417,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3651,Z7583,(R u68 Z167 68)⟩,⟨(R Z1126 u94 94),Z5159,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1924,Z5856,Z1924,Z1924⟩,⟨(R u117 Z2740 117),Z6935,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3863,(R (R Z7747 u64 64) u94 94),(R u1 Z398 1)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5296 u62 62),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨Z2083,Z6182,Z2083,Z2083⟩,⟨Z2903,Z7089,Z2903,Z2903⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z4480,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5526,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R Z2294 u106 106) u124 124),(R Z6532 u64 64),(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7264 u64 64),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z940,(R Z4686 u62 62),Z940,Z940⟩,⟨(R u42 Z1726 42),(R Z5700 u62 62),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2602,Z6794,Z2602,Z2602⟩,⟨Z3428,Z7438,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3530,(R Z7467 u64 64),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R Z4714 u62 62),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u103 Z1797 103),(R Z5809 u62 62),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2665,(R Z6838 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z219 65),Z3749,(R Z7644 u94 94),(R u65 Z219 65)⟩,⟨Z1164,Z5182,Z1164,Z1164⟩,⟨(R Z1976 u110 110),Z5966,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2782 117),(R Z6989 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u15 Z500 15),Z4174,(R Z7805 u47 47),(R u15 Z500 15)⟩,⟨Z1310,(R Z5337 u124 124),Z1310,Z1310⟩,⟨(R u42 Z2160 42),Z6306,(R u42 Z2160 42),(R u42 Z2160 42)⟩,⟨(R u121 Z2932 121),(R Z7144 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z758,Z4600,Z758,Z758⟩,⟨Z1499,(R Z5569 u124 124),Z1499,Z1499⟩,⟨(R u103 Z2435 103),Z6602,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3247,(R Z7306 u64 64),Z3247,Z3247⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3582,(R Z7502 u94 94),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1056 117),(R Z4732 u62 62),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),Z5828,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2689,(R Z6883 u64 64),Z2689,Z2689⟩⟩,⟨⟨(R Z304 u39 39),Z3789,(R Z7677 u64 64),(R Z304 u39 39)⟩,⟨Z1192,Z5207,Z1192,Z1192⟩,⟨(R u103 Z2027 103),Z6054,(R u103 Z2027 103),(R u103 Z2027 103)⟩,⟨(R u117 Z2833 117),Z7022,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z566 4),Z4250,(R Z7842 u64 64),(R u4 Z566 4)⟩,⟨(R u91 Z1372 91),Z5392,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2234,Z6358,Z2234,Z2234⟩,⟨(R u57 Z2950 57),(R Z7185 u47 47),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4643 u62 62),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u91 Z1592 91),(R Z5586 u62 62),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2490,(R Z6678 u47 47),Z2490,Z2490⟩,⟨Z3321,(R Z7391 u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3613,Z7537,(R u4 Z154 4)⟩,⟨Z1099,Z5109,Z1099,Z1099⟩,⟨(R u53 Z1881 53),(R Z5844 u124 124),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u53 Z2724 53),(R Z6916 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z366 68),Z3833,(R Z7724 u47 47),(R u68 Z366 68)⟩,⟨(R u96 Z1223 96),Z5257,(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u103 Z2062 103),Z6126,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨(R Z2885 u64 64),(R Z7072 u94 94),(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨Z618,Z4310,Z618,Z618⟩,⟨(R u91 Z1393 91),(R Z5409 u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u42 Z2256 42),Z6462,(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u121 Z3037 121),Z7229,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z899,(R Z4666 u62 62),Z899,Z899⟩,⟨(R u96 Z1657 96),Z5687,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6747 u64 64),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3380,Z7423,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3707,(R Z7604 u64 64),(R u68 Z171 68)⟩,⟨Z1132,Z5165,Z1132,Z1132⟩,⟨Z1931,(R (R Z5860 u62 62) u124 124),Z1931,Z1931⟩,⟨(R u117 Z2744 117),Z6940,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u65 Z421 65),Z3880,(R (R Z7760 u47 47) u94 94),(R u65 Z421 65)⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5300 u124 124),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u57 Z2097 57),(R Z6222 u47 47),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2907,Z7107,Z2907,Z2907⟩⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),Z4490,(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1447,(R Z5530 u62 62),Z1447,Z1447⟩,⟨Z2336,(R Z6541 u94 94),Z2336,Z2336⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7278,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u91 Z952 91),Z4692,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1744,Z5704,Z1744,Z1744⟩,⟨Z2608,Z6801,Z2608,Z2608⟩,⟨Z3470,(R Z7443 u64 64),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3489,(R Z7451 u94 94),(R u1 Z7 1)⟩,⟨Z966,(R Z4698 u124 124),Z966,Z966⟩,⟨(R Z1763 u106 106),Z5790,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2622,Z6820,Z2622,Z2622⟩⟩,⟨⟨(R u1 Z176 1),Z3719,Z7625,(R u1 Z176 1)⟩,⟨Z1151,(R Z5170 u62 62),Z1151,Z1151⟩,⟨Z1954,Z5865,Z1954,Z1954⟩,⟨(R u117 Z2750 117),Z6950,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z430 65),Z3885,(R Z7773 u47 47),(R u65 Z430 65)⟩,⟨Z1288,Z5306,Z1288,Z1288⟩,⟨(R u121 Z2126 121),(R Z6253 u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2914 57),Z7122,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4496,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1459,Z5558,Z1459,Z1459⟩,⟨Z2347,(R Z6561 u94 94),Z2347,Z2347⟩,⟨(R (R Z3207 u94 94) u110 110),(R Z7290 u47 47),(R (R Z3207 u94 94) u110 110),(R (R Z3207 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3540,Z7477,(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R Z4721 u62 62) u124 124),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z1808 103),(R Z5816 u62 62),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨Z2671,Z6856,Z2671,Z2671⟩⟩,⟨⟨(R Z253 u14 14),Z3762,(R Z7657 u47 47),(R Z253 u14 14)⟩,⟨Z1172,(R Z5187 u124 124),Z1172,Z1172⟩,⟨(R u103 Z2011 103),Z5998,(R u103 Z2011 103),(R u103 Z2011 103)⟩,⟨(R u117 Z2787 117),(R (R Z7000 u64 64) u94 94),(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4184 u62 62),(R (R Z7816 u47 47) u64 64),(R Z541 u79 79)⟩,⟨Z1328,Z5356,Z1328,Z1328⟩,⟨(R Z2212 u47 47),Z6318,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 Z2937 121),Z7165,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z797 78),(R Z4614 u62 62),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u15 Z1567 15),(R Z5574 u124 124),(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨Z2454,(R Z6626 u64 64),Z2454,Z2454⟩,⟨Z3293,(R Z7353 u94 94),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3589,(R Z7511 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u117 Z1065 117),(R Z5071 u62 62),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1854 68),(R Z5833 u62 62),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2698,Z6904,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z339 4),Z3801,(R Z7688 u94 94),(R u4 Z339 4)⟩,⟨(R Z1208 u32 32),Z5229,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2046,Z6074,Z2046,Z2046⟩,⟨(R u117 (R u103 Z2844 103) 117),(R Z7030 u64 64),(R u117 (R u103 Z2844 103) 117),(R u117 (R u103 Z2844 103) 117)⟩⟩,⟨⟨(R u68 Z583 68),Z4284,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1379 91),Z5397,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2239,Z6382,Z2239,Z2239⟩,⟨(R u121 Z2979 121),Z7193,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z864,Z4651,Z864,Z864⟩,⟨(R u96 Z1640 96),Z5676,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R Z2501 u110 110),(R Z6702 u47 47),(R Z2501 u110 110),(R Z2501 u110 110)⟩,⟨Z3351,(R Z7401 u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3639,(R Z7558 u47 47),(R u68 Z160 68)⟩,⟨Z1114,Z5130,Z1114,Z1114⟩,⟨(R u117 Z1905 117),Z5849,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2731 53),Z6924,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z377 68),Z3841,(R Z7733 u94 94),(R u68 Z377 68)⟩,⟨Z1235,Z5288,Z1235,Z1235⟩,⟨Z2068,Z6142,Z2068,Z2068⟩,⟨Z2895,(R Z7079 u47 47),Z2895,Z2895⟩⟩,⟨⟨(R u78 Z634 78),Z4406,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5414,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨Z2273,(R Z6492 u64 64),Z2273,Z2273⟩,⟨Z3061,(R Z7248 u94 94),Z3061,Z3061⟩⟩,⟨⟨Z911,Z4674,Z911,Z911⟩,⟨(R u65 Z1694 65),Z5693,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,Z6781,Z2581,Z2581⟩,⟨Z3415,Z7429,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3496,(R Z7458 u47 47),(R u1 Z13 1)⟩,⟨(R u4 Z978 4),(R Z4703 u62 62),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R Z1787 u39 39),Z5798,(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2639,(R Z6826 u47 47),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z206 65),Z3729,(R Z7633 u94 94),(R u65 Z206 65)⟩,⟨Z1156,(R Z5175 u124 124),Z1156,Z1156⟩,⟨Z1966,(R (R Z5869 u62 62) u124 124),Z1966,Z1966⟩,⟨(R u53 Z2754 53),Z6966,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u42 Z456 42),Z4126,(R Z7788 u47 47),(R u42 Z456 42)⟩,⟨Z1293,(R (R Z5310 u62 62) u124 124),Z1293,Z1293⟩,⟨(R u42 Z2138 42),(R Z6284 u47 47),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u57 Z2922 57),(R Z7129 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4504 u124 124),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1472,Z5562,Z1472,Z1472⟩,⟨(R u46 (R u42 Z2359 42) 46),Z6570,(R u46 (R u42 Z2359 42) 46),(R u46 (R u42 Z2359 42) 46)⟩,⟨(R (R Z3232 u47 47) u64 64),Z7296,(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R Z7482 u64 64),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R Z4725 u124 124),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1825 4),(R Z5821 u62 62),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2677,(R Z6862 u64 64),Z2677,Z2677⟩⟩,⟨⟨(R u78 Z268 78),Z3778,Z7665,(R u78 Z268 78)⟩,⟨Z1178,(R Z5191 u124 124),Z1178,Z1178⟩,⟨(R u103 Z2018 103),(R Z6026 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨Z2806,(R Z7008 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z554 4),Z4230,(R Z7826 u64 64),(R u4 Z554 4)⟩,⟨(R Z1335 u94 94),(R Z5361 u62 62),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2221,Z6330,Z2221,Z2221⟩,⟨(R u121 Z2942 121),Z7173,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4626,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u96 (R u91 Z1580 91) 96),(R Z5579 u62 62),(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨Z2472,(R Z6652 u64 64),Z2472,Z2472⟩,⟨Z3304,Z7364,Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3595,(R Z7522 u94 94),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1076,Z5081,Z1076,Z1076⟩,⟨(R u68 Z1862 68),(R Z5837 u62 62),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R Z2713 u124 124),Z6908,(R Z2713 u124 124),(R Z2713 u124 124)⟩⟩,⟨⟨(R u4 Z346 4),Z3809,(R (R Z7696 u64 64) u94 94),(R u4 Z346 4)⟩,⟨Z1215,(R Z5233 u62 62),Z1215,Z1215⟩,⟨(R Z2055 u39 39),Z6094,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨(R u117 (R u103 Z2848 103) 117),Z7038,(R u117 (R u103 Z2848 103) 117),(R u117 (R u103 Z2848 103) 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4298,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1386 91),Z5402,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u42 Z2243 42),Z6418,(R u42 Z2243 42),(R u42 Z2243 42)⟩,⟨(R u57 Z3000 57),(R Z7199 u47 47),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z885,Z4656,Z885,Z885⟩,⟨(R u96 Z1650 96),Z5680,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨Z2505,Z6719,Z2505,Z2505⟩,⟨Z3357,(R Z7410 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3645,Z7567,(R u68 Z164 68)⟩,⟨(R Z1123 u94 94),(R Z5135 u124 124),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z5853,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u117 Z2737 117),(R Z6931 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z387,Z3860,(R (R Z7740 u64 64) u94 94),Z387⟩,⟨(R u57 Z1253 57),Z5292,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2073,Z6162,Z2073,Z2073⟩,⟨Z2900,(R Z7085 u94 94),Z2900,Z2900⟩⟩,⟨⟨(R u78 Z680 78),(R Z4415 u62 62),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5523,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R (R Z2291 u106 106) u124 124),Z6502,(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,⟨(R Z3075 u64 64),Z7259,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z916,(R Z4682 u124 124),Z916,Z916⟩,⟨Z1706,Z5697,Z1706,Z1706⟩,⟨Z2599,(R Z6790 u47 47),Z2599,Z2599⟩,⟨Z3424,(R Z7434 u94 94),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3505,Z7463,(R u65 Z20 65)⟩,⟨(R u4 Z986 4),(R Z4710 u124 124),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1793,Z5802,Z1793,Z1793⟩,⟨Z2660,Z6831,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z213 65),Z3738,Z7641,(R u65 Z213 65)⟩,⟨Z1161,Z5179,Z1161,Z1161⟩,⟨Z1973,(R Z5914 u94 94),Z1973,Z1973⟩,⟨(R u53 Z2760 53),Z6977,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z478 78),Z4153,(R (R Z7795 u47 47) u64 64),(R u78 Z478 78)⟩,⟨Z1300,Z5333,Z1300,Z1300⟩,⟨(R u46 (R u42 Z2149 42) 46),Z6298,(R u46 (R u42 Z2149 42) 46),(R u46 (R u42 Z2149 42) 46)⟩,⟨(R u57 Z2929 57),(R Z7135 u94 94),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4510,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨(R Z1496 u94 94),Z5566,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2430,(R Z6592 u47 47),Z2430,Z2430⟩,⟨(R Z3237 u47 47),Z7301,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3568,Z7496,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R Z4729 u62 62),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1833 4),(R Z5825 u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2681,(R Z6875 u47 47),Z2681,Z2681⟩⟩,⟨⟨Z281,Z3784,Z7673,Z281⟩,⟨Z1182,Z5202,Z1182,Z1182⟩,⟨(R u103 Z2024 103),Z6042,(R u103 Z2024 103),(R u103 Z2024 103)⟩,⟨(R u53 Z2817 53),(R Z7015 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4243 u124 124),(R Z7836 u64 64),(R u4 Z561 4)⟩,⟨(R Z1339 u94 94),(R Z5388 u62 62),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2228,(R Z6346 u64 64),Z2228,Z2228⟩,⟨Z2946,Z7180,Z2946,Z2946⟩⟩,⟨⟨(R u1 Z825 1),(R Z4640 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5583,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨Z2487,(R Z6670 u64 64),Z2487,Z2487⟩,⟨(R Z3311 u124 124),(R Z7387 u64 64),(R Z3311 u124 124),(R Z3311 u124 124)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3601,(R (R Z7530 u64 64) u94 94),(R u4 Z150 4)⟩,⟨Z1090,(R Z5086 u62 62),Z1090,Z1090⟩,⟨Z1871,(R Z5841 u62 62),Z1871,Z1871⟩,⟨(R Z2717 u124 124),Z6912,(R Z2717 u124 124),(R Z2717 u124 124)⟩⟩,⟨⟨(R u4 Z353 4),Z3828,Z7713,(R u4 Z353 4)⟩,⟨(R u96 Z1219 96),Z5253,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u103 Z2059 103),Z6110,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨(R Z2881 u64 64),Z7068,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u15 Z611 15),(R Z4305 u62 62),(R u15 Z611 15),(R u15 Z611 15)⟩,⟨(R u91 Z1390 91),(R Z5406 u62 62),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2252,(R Z6448 u64 64),Z2252,Z2252⟩,⟨(R u57 Z3011 57),(R Z7214 u64 64),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z892,(R Z4662 u124 124),Z892,Z892⟩,⟨(R u96 (R Z1654 u94 94) 96),(R Z5684 u124 124),(R u96 (R Z1654 u94 94) 96),(R u96 (R Z1654 u94 94) 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6736,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3375,Z7418,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3691,Z7586,(R u68 Z168 68)⟩,⟨(R Z1127 u94 94),(R Z5162 u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1925,(R Z5857 u124 124),Z1925,Z1925⟩,⟨(R u117 Z2741 117),(R Z6936 u94 94),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u1 Z404 1),Z3866,(R (R Z7753 u64 64) u94 94),(R u1 Z404 1)⟩,⟨(R u121 Z1268 121),Z5297,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z6190,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨Z2904,Z7093,Z2904,Z2904⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4484,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5527,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨Z2295,(R Z6533 u94 94),Z2295,Z2295⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7269 u47 47),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R Z941 u27 27),(R Z4687 u62 62),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u42 Z1729 42),Z5701,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2604,(R Z6796 u94 94),Z2604,Z2604⟩,⟨Z3430,Z7439,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3531,Z7468,(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z4715 u62 62),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1799,(R Z5811 u124 124),Z1799,Z1799⟩,⟨Z2666,(R Z6839 u94 94),Z2666,Z2666⟩⟩,⟨⟨Z228,Z3756,(R Z7647 u94 94),Z228⟩,⟨Z1165,Z5183,Z1165,Z1165⟩,⟨(R u103 Z2005 103),Z5970,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u117 Z2783 117),(R Z6991 u64 64),(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u15 Z506 15),(R Z4178 u124 124),Z7806,(R u15 Z506 15)⟩,⟨Z1313,(R Z5338 u62 62),Z1313,Z1313⟩,⟨Z2189,(R Z6309 u94 94),Z2189,Z2189⟩,⟨(R u121 Z2933 121),Z7146,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u15 Z765 15),Z4608,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1505,(R Z5570 u62 62),Z1505,Z1505⟩,⟨(R u103 Z2438 103),Z6606,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3258,(R Z7319 u64 64),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3583,Z7503,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1058 117),Z5057,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1838 4),(R Z5829 u124 124),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2690,(R Z6898 u47 47),Z2690,Z2690⟩⟩,⟨⟨(R u103 Z317 103),Z3793,(R Z7679 u47 47),(R u103 Z317 103)⟩,⟨Z1198,Z5223,Z1198,Z1198⟩,⟨(R u103 Z2028 103),Z6058,(R u103 Z2028 103),(R u103 Z2028 103)⟩,⟨(R u117 Z2834 117),Z7025,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u68 Z574 68),Z4258,(R Z7846 u47 47),(R u68 Z574 68)⟩,⟨(R u91 Z1373 91),Z5393,(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2235,(R Z6361 u94 94),Z2235,Z2235⟩,⟨(R u57 (R u42 Z2954 42) 57),(R Z7187 u64 64),(R u57 (R u42 Z2954 42) 57),(R u57 (R u42 Z2954 42) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z4644 u62 62),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u91 Z1597 91),Z5672,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2497,Z6682,Z2497,Z2497⟩,⟨Z3325,(R (R Z7396 u47 47) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3620,(R Z7538 u64 64),(R u4 Z155 4)⟩,⟨Z1101,Z5111,Z1101,Z1101⟩,⟨(R u53 Z1888 53),(R Z5845 u62 62),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2725 53),Z6917,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z367 68),Z3835,Z7725,(R u68 Z367 68)⟩,⟨Z1224,(R Z5282 u124 124),Z1224,Z1224⟩,⟨(R u103 Z2064 103),(R Z6129 u94 94),(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2891,Z7073,Z2891,Z2891⟩⟩,⟨⟨Z619,Z4311,Z619,Z619⟩,⟨Z1394,(R Z5410 u62 62),Z1394,Z1394⟩,⟨(R u42 Z2258 42),Z6470,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z7237 u64 64),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨Z901,(R Z4667 u62 62),Z901,Z901⟩,⟨(R u96 (R Z1658 u94 94) 96),Z5689,(R u96 (R Z1658 u94 94) 96),(R u96 (R Z1658 u94 94) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6750,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3382,(R Z7424 u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3710,Z7607,(R u68 Z172 68)⟩,⟨Z1134,Z5166,Z1134,Z1134⟩,⟨(R u46 Z1935 46),(R Z5861 u124 124),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u117 Z2745 117),Z6941,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u65 Z422 65),Z3881,(R Z7761 u94 94),(R u65 Z422 65)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5301 u62 62),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u57 Z2100 57),Z6226,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2908,(R Z7108 u94 94),Z2908,Z2908⟩⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),Z4492,(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨Z1448,Z5531,Z1448,Z1448⟩,⟨(R Z2342 u110 110),(R Z6545 u94 94),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7282 u64 64),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u91 Z954 91),Z4693,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1750,(R (R Z5705 u62 62) u124 124),Z1750,Z1750⟩,⟨Z2609,(R Z6803 u47 47),Z2609,Z2609⟩,⟨Z3471,(R Z7444 u94 94),Z3471,Z3471⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3491,(R (R Z7452 u64 64) u94 94),(R u1 Z9 1)⟩,⟨Z970,(R Z4700 u124 124),Z970,Z970⟩,⟨(R Z1764 u106 106),(R Z5793 u124 124),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2623,Z6821,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z180 1),Z3721,(R Z7626 u64 64),(R u1 Z180 1)⟩,⟨Z1153,Z5171,Z1153,Z1153⟩,⟨Z1957,(R (R Z5866 u62 62) u124 124),Z1957,Z1957⟩,⟨(R u117 Z2751 117),Z6954,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3886,Z7782,(R u65 Z431 65)⟩,⟨Z1289,(R Z5307 u124 124),Z1289,Z1289⟩,⟨(R u121 Z2128 121),Z6262,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2918 57),Z7126,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u15 Z711 15),Z4498,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1469,Z5559,Z1469,Z1469⟩,⟨(R u46 (R u42 Z2349 42) 46),(R Z6562 u94 94),(R u46 (R u42 Z2349 42) 46),(R u46 (R u42 Z2349 42) 46)⟩,⟨(R (R Z3208 u94 94) u110 110),(R (R Z7291 u47 47) u64 64),(R (R Z3208 u94 94) u110 110),(R (R Z3208 u94 94) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3545,(R Z7478 u64 64),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R Z4722 u62 62) u124 124),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1815,Z5817,Z1815,Z1815⟩,⟨Z2672,Z6858,Z2672,Z2672⟩⟩,⟨⟨(R Z254 u14 14),Z3763,(R Z7659 u64 64),(R Z254 u14 14)⟩,⟨Z1175,(R Z5188 u62 62),Z1175,Z1175⟩,⟨(R u103 Z2012 103),Z6006,(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u117 Z2788 117),Z7003,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z546,Z4186,(R Z7817 u64 64),Z546⟩,⟨Z1329,Z5357,Z1329,Z1329⟩,⟨Z2216,Z6322,Z2216,Z2216⟩,⟨(R u121 Z2938 121),(R Z7166 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4616 u62 62),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1568,(R Z5575 u62 62),Z1568,Z1568⟩,⟨(R u46 Z2465 46),Z6634,(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨(R u96 Z3294 96),(R Z7356 u94 94),(R u96 Z3294 96),(R u96 Z3294 96)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3591,Z7513,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1067 117),Z5074,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1857 68),Z5834,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2699,Z6905,Z2699,Z2699⟩⟩,⟨⟨(R u4 Z340 4),Z3803,(R Z7691 u94 94),(R u4 Z340 4)⟩,⟨(R u96 Z1210 96),Z5230,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2047,Z6078,Z2047,Z2047⟩,⟨(R u117 Z2845 117),(R Z7034 u47 47),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u68 Z586 68),Z4287,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1381 91),Z5399,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2240,Z6394,Z2240,Z2240⟩,⟨(R u121 Z2981 121),Z7194,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z871,Z4652,Z871,Z871⟩,⟨(R u96 Z1641 96),(R Z5677 u124 124),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R Z2502 u110 110),(R (R Z6708 u47 47) u64 64),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3352,Z7402,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3641,(R Z7560 u64 64),(R u68 Z161 68)⟩,⟨Z1115,Z5131,Z1115,Z1115⟩,⟨(R u117 Z1907 117),(R (R Z5850 u62 62) u124 124),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),Z6926,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3854,(R Z7736 u94 94),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),(R Z5289 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2070,Z6146,Z2070,Z2070⟩,⟨Z2897,Z7080,Z2897,Z2897⟩⟩,⟨⟨(R u78 Z635 78),(R Z4410 u124 124),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1418 u27 27),(R (R Z5415 u62 62) u124 124),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2275,(R Z6493 u94 94),Z2275,Z2275⟩,⟨Z3072,(R Z7252 u94 94),Z3072,Z3072⟩⟩,⟨⟨Z913,Z4676,Z913,Z913⟩,⟨(R u65 Z1698 65),Z5694,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2582,(R Z6783 u94 94),Z2582,Z2582⟩,⟨Z3417,(R Z7431 u47 47),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3498,Z7459,(R u1 Z15 1)⟩,⟨(R u4 Z980 4),(R Z4704 u62 62),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R Z1788 u39 39),(R Z5799 u124 124),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨Z2646,Z6827,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z207 65),Z3732,Z7634,(R u65 Z207 65)⟩,⟨Z1157,(R Z5176 u62 62),Z1157,Z1157⟩,⟨Z1969,(R Z5870 u124 124),Z1969,Z1969⟩,⟨(R u53 Z2756 53),(R Z6970 u64 64),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R Z461 u14 14),Z4128,Z7789,(R Z461 u14 14)⟩,⟨Z1294,(R Z5311 u124 124),Z1294,Z1294⟩,⟨(R u46 (R u42 Z2141 42) 46),Z6286,(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨(R u57 Z2926 57),(R Z7131 u94 94),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4506 u62 62),(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1473,(R Z5563 u124 124),Z1473,Z1473⟩,⟨(R (R u46 (R Z2372 u14 14) 46) u62 62),Z6578,(R (R u46 (R Z2372 u14 14) 46) u62 62),(R (R u46 (R Z2372 u14 14) 46) u62 62)⟩,⟨(R Z3233 u64 64),(R Z7297 u94 94),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3553,(R Z7486 u47 47),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R Z4726 u124 124),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1827 4),Z5822,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2678,Z6864,Z2678,Z2678⟩⟩,⟨⟨(R u78 Z269 78),Z3780,(R Z7666 u64 64),(R u78 Z269 78)⟩,⟨Z1179,(R Z5192 u62 62),Z1179,Z1179⟩,⟨(R u103 Z2020 103),(R Z6028 u64 64),(R u103 Z2020 103),(R u103 Z2020 103)⟩,⟨(R u53 Z2807 53),Z7009,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z555 4),Z4238,(R (R Z7831 u47 47) u64 64),(R u4 Z555 4)⟩,⟨(R Z1336 u94 94),Z5362,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2222,(R Z6338 u47 47),Z2222,Z2222⟩,⟨(R u121 Z2943 121),Z7176,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z811,Z4628,Z811,Z811⟩,⟨(R u96 Z1581 96),Z5580,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6654,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R u96 Z3305 96),Z7365,(R u96 Z3305 96),(R u96 Z3305 96)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3596,(R Z7523 u94 94),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1081,Z5082,Z1081,Z1081⟩,⟨(R u68 Z1863 68),Z5838,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R Z2714 u124 124),Z6909,(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨(R u4 Z347 4),Z3823,(R Z7704 u64 64),(R u4 Z347 4)⟩,⟨(R u96 Z1216 96),Z5234,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2056,(R Z6098 u64 64),Z2056,Z2056⟩,⟨Z2859,Z7042,Z2859,Z2859⟩⟩,⟨⟨(R u68 Z592 68),(R Z4302 u124 124),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1387 91),Z5403,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u42 Z2245 42),Z6426,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u57 Z3001 57),(R Z7201 u64 64),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z887,Z4657,Z887,Z887⟩,⟨(R u96 Z1651 96),Z5681,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2506 u110 110),Z6725,(R Z2506 u110 110),(R Z2506 u110 110)⟩,⟨Z3359,Z7411,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3647,Z7576,(R u68 Z165 68)⟩,⟨(R Z1124 u94 94),(R Z5136 u62 62),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u117 Z1914 117),(R Z5854 u124 124),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2738 117),Z6933,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u1 Z389 1),Z3861,(R Z7743 u94 94),(R u1 Z389 1)⟩,⟨(R u57 Z1254 57),Z5294,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2076,(R Z6168 u64 64),Z2076,Z2076⟩,⟨Z2901,Z7086,Z2901,Z2901⟩⟩,⟨⟨(R u78 Z683 78),(R Z4416 u62 62),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u91 Z1422 91),Z5524,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R (R Z2292 u106 106) u124 124),Z6526,(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,⟨Z3076,Z7260,Z3076,Z3076⟩⟩,⟨⟨Z917,(R Z4683 u124 124),Z917,Z917⟩,⟨Z1712,Z5698,Z1712,Z1712⟩,⟨Z2600,Z6791,Z2600,Z2600⟩,⟨Z3425,Z7435,Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3506,(R Z7465 u47 47),(R u65 Z21 65)⟩,⟨(R u4 Z987 4),(R Z4712 u124 124),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1794,Z5803,Z1794,Z1794⟩,⟨Z2661,Z6833,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z214 65),Z3739,(R Z7642 u64 64),(R u65 Z214 65)⟩,⟨Z1162,(R Z5180 u124 124),Z1162,Z1162⟩,⟨(R Z1974 u110 110),Z5954,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u117 Z2780 117),(R Z6981 u64 64),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4166,Z7797,(R Z490 u106 106)⟩,⟨Z1302,Z5335,Z1302,Z1302⟩,⟨(R u42 Z2151 42),Z6302,(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u121 Z2930 121),(R (R Z7136 u64 64) u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4511,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R Z1497 u94 94),Z5567,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u103 Z2432 103),Z6594,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3243,Z7302,Z3243,Z3243⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3570,(R Z7500 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R Z4730 u62 62),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1834 4),(R Z5826 u62 62),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2683,(R Z6877 u64 64),Z2683,Z2683⟩⟩,⟨⟨(R u15 Z289 15),Z3786,(R Z7675 u47 47),(R u15 Z289 15)⟩,⟨Z1186,(R Z5205 u124 124),Z1186,Z1186⟩,⟨(R u103 Z2025 103),Z6046,(R u103 Z2025 103),(R u103 Z2025 103)⟩,⟨(R u53 Z2819 53),Z7020,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4246 u62 62),(R Z7840 u47 47),(R u4 Z563 4)⟩,⟨(R Z1340 u94 94),Z5390,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2230,(R Z6348 u64 64),Z2230,Z2230⟩,⟨(R u57 Z2948 57),Z7182,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z833,(R Z4641 u62 62),Z833,Z833⟩,⟨(R u96 Z1588 96),(R (R Z5584 u62 62) u124 124),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2488,(R Z6672 u64 64),Z2488,Z2488⟩,⟨Z3317,(R Z7389 u47 47),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3602,Z7534,(R u4 Z152 4)⟩,⟨Z1093,Z5087,Z1093,Z1093⟩,⟨(R u53 Z1877 53),Z5842,(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R Z2718 u124 124),(R Z6914 u47 47),(R Z2718 u124 124),(R Z2718 u124 124)⟩⟩,⟨⟨(R u68 Z361 68),Z3829,(R Z7720 u47 47),(R u68 Z361 68)⟩,⟨Z1221,Z5254,Z1221,Z1221⟩,⟨(R u103 Z2060 103),Z6114,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R Z2883 u64 64),Z7070,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u15 Z613 15),(R Z4306 u62 62),(R u15 Z613 15),(R u15 Z613 15)⟩,⟨(R u91 Z1391 91),Z5407,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u42 Z2253 42),(R Z6453 u94 94),(R u42 Z2253 42),(R u42 Z2253 42)⟩,⟨(R u57 Z3013 57),Z7222,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z895,(R Z4664 u124 124),Z895,Z895⟩,⟨(R u96 (R Z1655 u94 94) 96),(R Z5685 u62 62),(R u96 (R Z1655 u94 94) 96),(R u96 (R Z1655 u94 94) 96)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6737,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3376,Z7421,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3692,(R Z7587 u64 64),(R u68 Z169 68)⟩,⟨(R Z1128 u94 94),(R Z5163 u62 62),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u46 Z1926 46),(R Z5858 u62 62),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u117 Z2742 117),Z6937,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u65 Z415 65),Z3868,(R Z7754 u94 94),(R u65 Z415 65)⟩,⟨(R u121 Z1270 121),Z5298,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 (R u42 Z2089 42) 57),(R Z6193 u94 94),(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨Z2905,(R Z7094 u64 64),Z2905,Z2905⟩⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),Z4486,(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨(R u96 Z1431 96),Z5528,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R Z2321 u47 47),(R Z6537 u94 94),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7271 u64 64),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R Z942 u27 27),(R Z4688 u62 62),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1735,(R Z5702 u124 124),Z1735,Z1735⟩,⟨Z2606,Z6797,Z2606,Z2606⟩,⟨Z3465,(R Z7441 u47 47),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3534,(R Z7473 u64 64),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R Z4716 u62 62),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z1802 103),(R Z5812 u62 62),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨Z2667,(R Z6843 u94 94),Z2667,Z2667⟩⟩,⟨⟨(R Z249 u14 14),Z3758,(R Z7650 u94 94),(R Z249 u14 14)⟩,⟨Z1166,(R Z5184 u124 124),Z1166,Z1166⟩,⟨(R u103 Z2007 103),Z5982,(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u117 Z2784 117),(R Z6992 u94 94),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4181 u62 62),(R Z7807 u64 64),(R Z517 u27 27)⟩,⟨Z1316,Z5339,Z1316,Z1316⟩,⟨Z2191,(R Z6310 u94 94),Z2191,Z2191⟩,⟨(R u121 Z2934 121),Z7150,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4609 u124 124),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R (R (R Z1524 u14 14) u32 32) u62 62),Z5571,(R (R (R Z1524 u14 14) u32 32) u62 62),(R (R (R Z1524 u14 14) u32 32) u62 62)⟩,⟨(R u103 Z2441 103),Z6610,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3259,(R Z7331 u64 64),Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3585,Z7507,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1059 117),Z5059,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1848 68),(R Z5830 u62 62),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2691,(R Z6900 u64 64),Z2691,Z2691⟩⟩,⟨⟨(R Z328 u79 79),Z3797,(R Z7681 u64 64),(R Z328 u79 79)⟩,⟨(R Z1203 u32 32),Z5226,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u103 Z2029 103),(R Z6061 u94 94),(R u103 Z2029 103),(R u103 Z2029 103)⟩,⟨(R u117 (R u103 Z2835 103) 117),(R Z7026 u64 64),(R u117 (R u103 Z2835 103) 117),(R u117 (R u103 Z2835 103) 117)⟩⟩,⟨⟨(R u68 Z577 68),Z4266,(R (R Z7847 u47 47) u64 64),(R u68 Z577 68)⟩,⟨(R u91 Z1375 91),(R Z5394 u124 124),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2236,(R Z6362 u94 94),Z2236,Z2236⟩,⟨(R u57 Z2955 57),Z7190,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u65 Z849 65),Z4648,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 Z1637 96),Z5673,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2498,(R Z6685 u64 64),Z2498,Z2498⟩,⟨Z3331,(R Z7397 u64 64),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3632,Z7544,(R u4 Z156 4)⟩,⟨Z1103,(R Z5113 u62 62),Z1103,Z1103⟩,⟨(R u53 Z1891 53),Z5846,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u53 Z2726 53),Z6920,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z371 68),Z3837,(R Z7726 u64 64),(R u68 Z371 68)⟩,⟨(R u96 Z1226 96),(R Z5283 u62 62),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u103 Z2065 103),(R Z6130 u94 94),(R u103 Z2065 103),(R u103 Z2065 103)⟩,⟨Z2892,Z7074,Z2892,Z2892⟩⟩,⟨⟨(R u78 Z631 78),Z4376,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1409,Z5411,Z1409,Z1409⟩,⟨Z2259,Z6474,Z2259,Z2259⟩,⟨(R u121 Z3039 121),Z7243,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨Z903,(R Z4668 u62 62),Z903,Z903⟩,⟨(R u1 Z1663 1),(R Z5690 u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6758,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3385,Z7425,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3713,Z7613,(R u68 Z173 68)⟩,⟨Z1135,Z5167,Z1135,Z1135⟩,⟨Z1937,(R Z5862 u62 62),Z1937,Z1937⟩,⟨(R u117 Z2747 117),(R Z6943 u47 47),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u65 Z424 65),Z3882,(R (R Z7762 u64 64) u94 94),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5302,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u121 Z2121 121),(R Z6232 u64 64),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2909,Z7110,Z2909,Z2909⟩⟩,⟨⟨(R u15 Z706 15),Z4493,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1450,Z5552,Z1450,Z1450⟩,⟨(R Z2344 u110 110),(R Z6546 u94 94),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7284 u47 47),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z956,Z4694,Z956,Z956⟩,⟨(R Z1760 u106 106),(R Z5706 u124 124),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2610,(R Z6805 u64 64),Z2610,Z2610⟩,⟨Z3472,(R Z7447 u94 94),Z3472,Z3472⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36092 ok36092)
