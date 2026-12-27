import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s32886 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3424627) (lf 90117) (lf 90117)) (node (lf 127005338427555) (lf 1080959575597105196) (lf 127005338427555) (lf 127005338427555)) (node (lf 15638012103) (lf 1022438071625023508) (lf 15638012103) (lf 15638012103)) (node (lf 16175177957) (lf 7674701301061115166742) (lf 16175177957) (lf 16175177957))) (node (node (lf 1646745) (lf 927837189810274350) (lf 1646745) (lf 1646745)) (node (lf 131404458746023) (lf 1135020367472607278) (lf 131404458746023) (lf 131404458746023)) (node (lf 1728659) (lf 124807858077766) (lf 1728659) (lf 1728659)) (node (lf 8121131109) (lf 96768029491236) (lf 8121131109) (lf 8121131109))) (node (node (lf 12013756563) (lf 1026938371845161046) (lf 12013756563) (lf 12013756563)) (node (lf 4228325399) (lf 1008908577555513402) (lf 4228325399) (lf 4228325399)) (node (lf 14765670554) (lf 108861046964236) (lf 14765670554) (lf 14765670554)) (node (lf 17114775742) (lf 7674701321951836094524) (lf 17114775742) (lf 17114775742))) (node (node (lf 2214764557) (lf 95668115505198) (lf 2214764557) (lf 2214764557)) (node (lf 1144019321196232862) (lf 9371972927815693402198) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 57731273252903) (lf 8117288049742616723476) (lf 57731273252903) (lf 57731273252903)) (lf 3277113))) (node (node (node (lf 1138823) (lf 3383707) (lf 1138823) (lf 1138823)) (node (lf 7046897705) (lf 138550947823660) (lf 7046897705) (lf 7046897705)) (node (lf 129757137731780) (lf 1022408385615937568) (lf 129757137731780) (lf 129757137731780)) (node (lf 7449731119) (lf 7010555466210603302938) (lf 7449731119) (lf 7449731119))) (node (node (lf 79174300680324) (lf 98961684070407) (lf 79174300680324) (lf 79174300680324)) (node (lf 11879702673) (lf 9372026949020989390894) (lf 11879702673) (lf 11879702673)) (node (lf 1761367) (lf 6789041407241773760524) (lf 1761367) (lf 1761367)) (node (lf 8121147479) (lf 6936804525309719674918) (lf 8121147479) (lf 8121147479))) (node (node (lf 118208171548823) (lf 138553498574944) (lf 118208171548823) (lf 118208171548823)) (node (lf 12416622745) (lf 1135033562417643578) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051161) (lf 6125012664882062114830) (lf 53332690051161) (lf 53332690051161)) (node (lf 3211535) (lf 120958896275516) (lf 3211535) (lf 3211535))) (node (node (lf 105014166282391) (lf 927843788423544890) (lf 105014166282391) (lf 105014166282391)) (node (lf 103366442483872) (lf 9372026976508780085344) (lf 103366442483872) (lf 103366442483872)) (node (lf 66527500755045) (lf 96766955749396) (lf 66527500755045) (lf 66527500755045)) (lf 3260743))) (node (node (node (lf 1220741) (lf 10604290132) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 1117018059967332396) (lf 12550791339) (lf 12550791339)) (node (lf 114363102445710) (lf 1022421580024102948) (lf 114363102445710) (lf 114363102445710)) (node (lf 13577312605488510795824) (lf 8560036935707285307424) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7600842271574581174406) (lf 138550948438074) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1482805) (lf 8265105214304626065460) (lf 1482805) (lf 1482805)) (node (lf 118211661586583) (lf 6789095450437302304780) (lf 118211661586583) (lf 118211661586583)) (node (lf 66527500640313) (lf 120957419880486) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 5972959257) (lf 138553901228134) (lf 5972959257) (lf 5972959257)) (node (lf 103916399583387) (lf 1135032464248176718) (lf 103916399583387) (lf 103916399583387)) (node (lf 123709890961569) (lf 96766553096206) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244321) (lf 114362497499206) (lf 3244321) (lf 3244321))) (node (node (lf 123705863954585) (lf 126454441230420) (lf 123705863954585) (lf 123705863954585)) (node (lf 56630687948871) (lf 9372063008604333998182) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803301) (lf 107762072190996) (lf 136905372803301) (lf 136905372803301)) (lf 3227993))) (node (node (node (lf 598033) (lf 98965106622508) (lf 598033) (lf 598033)) (node (lf 1433647) (lf 8264952088618760306734) (lf 1433647) (lf 1433647)) (node (lf 123709085573265) (lf 1022425979681292348) (lf 123709085573265) (lf 123709085573265)) (node (lf 974931) (lf 8560172043696106668064) (lf 974931) (lf 974931))) (node (node (lf 11879456909) (lf 117656804573268) (lf 11879456909) (lf 11879456909)) (node (lf 99517816152213) (lf 9371972909123995729972) (lf 99517816152213) (lf 99517816152213)) (node (lf 103972048137830297584074776) (lf 7010555458514021908492) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1040507) (lf 120958090969136) (lf 1040507) (lf 1040507))) (node (node (lf 102815008776331) (lf 1144050653250650119) (lf 102815008776331) (lf 102815008776331)) (node (lf 138551150198964) (lf 1144037459110920276) (lf 138551150198964) (lf 138551150198964)) (node (lf 57731139018789) (lf 118756785979406) (lf 57731139018789) (lf 57731139018789)) (node (lf 3178801) (lf 127557845188696) (lf 3178801) (lf 3178801))) (node (node (lf 55528894341157) (lf 1117018062517633124) (lf 55528894341157) (lf 55528894341157)) (node (lf 8486466157489772093574) (lf 1022407284896333838) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 892971) (lf 6789122477532624715798) (lf 892971) (lf 892971)) (lf 3408231)))) (node (node (node (node (lf 286727) (lf 3252619) (lf 286727) (lf 286727)) (node (lf 1035923583082487942) (lf 837768490630152236) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14564335817) (lf 1022408384944848918) (lf 14564335817) (lf 14564335817)) (node (lf 1941733) (lf 972859989193064470) (lf 1941733) (lf 1941733))) (node (node (lf 1006739467) (lf 1026916381478387758) (lf 1006739467) (lf 1006739467)) (node (lf 8781505959783715651726) (lf 1135024765519183918) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 51132995625029) (lf 118753900347480) (lf 51132995625029) (lf 51132995625029)) (node (lf 7852564533) (lf 846766896207855652) (lf 7852564533) (lf 7852564533))) (node (node (lf 5704458261) (lf 1117010363385823239) (lf 5704458261) (lf 5704458261)) (node (lf 11437512784544570687526) (lf 8265105217603160948794) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 1810525) (lf 120955675049996) (lf 1810525) (lf 1810525)) (node (lf 3482023) (lf 104466221613116) (lf 3482023) (lf 3482023))) (node (node (lf 6241394701) (lf 1116988375703683118) (lf 6241394701) (lf 6241394701)) (node (lf 12819308721) (lf 1135039061854912598) (lf 12819308721) (lf 12819308721)) (node (lf 131407277777095) (lf 7010501419716539875348) (lf 131407277777095) (lf 131407277777095)) (lf 3440955))) (node (node (node (lf 1204363) (lf 3506559) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 125351037141036) (lf 15637749927) (lf 15637749927)) (node (lf 129757137633420) (lf 1022425977802244128) (lf 129757137633420) (lf 129757137633420)) (node (lf 16175194287) (lf 103364428267546) (lf 16175194287) (lf 16175194287))) (node (node (lf 9961593105863934074886) (lf 138550545121285) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 16174686353) (lf 8264979113515059462196) (lf 16174686353) (lf 16174686353)) (node (lf 48934106488855) (lf 5903624713299868942348) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040503) (lf 7010609516003201613862) (lf 1040503) (lf 1040503))) (node (node (lf 963853893275631750) (lf 1117018060839911524) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16711622825) (lf 1135043458022441018) (lf 16711622825) (lf 16711622825)) (node (lf 53332690018337) (lf 6789122473134578204686) (lf 53332690018337) (lf 53332690018337)) (node (lf 3326223) (lf 891817186132803646) (lf 3326223) (lf 3326223))) (node (node (lf 105014032031887) (lf 1080966175754420282) (lf 105014032031887) (lf 105014032031887)) (node (lf 14161600707) (lf 8855473108646722584676) (lf 14161600707) (lf 14161600707)) (node (lf 62129454243881) (lf 7969822183543728963604) (lf 62129454243881) (lf 62129454243881)) (lf 3260753))) (node (node (node (lf 188423) (lf 125354929872996) (lf 188423) (lf 188423)) (node (lf 837765199679471754) (lf 1117019159478976556) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1712209) (lf 1022425978204897318) (lf 1712209) (lf 1712209)) (node (lf 132507057856721) (lf 7010591498306157215776) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5435957263) (lf 963883579015348302) (lf 5435957263) (lf 5435957263)) (node (lf 31339638464533) (lf 9150548929844295155764) (lf 31339638464533) (lf 31339638464533)) (node (lf 1108004270019068054) (lf 6789122472035066576908) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 136905775456473) (lf 101166881374256) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 12416393367) (lf 1117024657909678192) (lf 12416393367) (lf 12416393367)) (node (lf 855787295844155546) (lf 9150666037728258162766) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1013430876934635680) (lf 101164599672846) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3326247) (lf 990900775981645894) (lf 3326247) (lf 3326247))) (node (node (lf 15100813465) (lf 139648580960340) (lf 15100813465) (lf 15100813465)) (node (lf 98531217821735768226848774) (lf 1144052859924365424) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136904835899561) (lf 114359142055956) (lf 136904835899561) (lf 136904835899561)) (lf 3318163))) (node (node (node (lf 1187975) (lf 117656804573228) (lf 1187975) (lf 1187975)) (node (lf 34637770711055) (lf 9371756733043346669614) (lf 34637770711055) (lf 34637770711055)) (node (lf 16175079633) (lf 1022438074309378108) (lf 16175079633) (lf 16175079633)) (node (lf 2023669) (lf 108862389141536) (lf 2023669) (lf 2023669))) (node (node (lf 14027202705) (lf 126452763508820) (lf 14027202705) (lf 14027202705)) (node (lf 134702591025317) (lf 9371981916323250487348) (lf 134702591025317) (lf 134702591025317)) (node (lf 136903762043081) (lf 7969822179145682452492) (lf 136903762043081) (lf 136903762043081)) (node (lf 139104597409980) (lf 7969840217733447778360) (lf 139104597409980) (lf 139104597409980))) (node (node (lf 12550627467) (lf 139654889267326) (lf 12550627467) (lf 12550627467)) (node (lf 69823216705583) (lf 138553900974164) (lf 69823216705583) (lf 69823216705583)) (node (lf 107598678058756990325784612) (lf 5903633724897170210836) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3309873)) (node (node (lf 125906229436579) (lf 1117019162029260902) (lf 125906229436579) (lf 125906229436579)) (node (lf 5436416071) (lf 1022431474152505358) (lf 5436416071) (lf 5436416071)) (node (lf 109412288176133264657432618) (lf 6936723451720333836310) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3539303)))) (node (node (node (node (lf 548875) (lf 3449251) (lf 548875) (lf 548875)) (node (lf 3288670247) (lf 1008905279020367916) (lf 3288670247) (lf 3288670247)) (node (lf 15906513093) (lf 124804636852246) (lf 15906513093) (lf 15906513093)) (node (lf 8523751535) (lf 10067099670) (lf 8523751535) (lf 8523751535))) (node (node (lf 11476770955) (lf 1116988374160179246) (lf 11476770955) (lf 11476770955)) (node (lf 26941189365801) (lf 9150611976940543574062) (lf 26941189365801) (lf 26941189365801)) (node (lf 48933972254741) (lf 15235481688) (lf 48933972254741) (lf 48933972254741)) (node (lf 16712114357) (lf 114360215797796) (lf 16712114357) (lf 16712114357))) (node (node (lf 83572884127876) (lf 138552827502678) (lf 83572884127876) (lf 83572884127876)) (node (lf 3825639465) (lf 8412724206189379584058) (lf 3825639465) (lf 3825639465)) (node (lf 2072797) (lf 6789068429939049660430) (lf 2072797) (lf 2072797)) (node (lf 3178761) (lf 107764756545596) (lf 3178761) (lf 3178761))) (node (node (lf 6241624085) (lf 98966650388532) (lf 6241624085) (lf 6241624085)) (node (lf 12685090977) (lf 1144052858179534934) (lf 12685090977) (lf 12685090977)) (node (lf 135805189808295) (lf 7010510426915794632724) (lf 135805189808295) (lf 135805189808295)) (lf 3547567))) (node (node (node (lf 1597587) (lf 16912539653) (lf 1597587) (lf 1597587)) (node (lf 12416589993) (lf 1117010363385823276) (lf 12416589993) (lf 12416589993)) (node (lf 44535523106831) (lf 124805307940896) (lf 44535523106831) (lf 44535523106831)) (node (lf 17114718415) (lf 118757591285786) (lf 17114718415) (lf 17114718415))) (node (node (lf 113811198713999) (lf 927843786880041018) (lf 113811198713999) (lf 113811198713999)) (node (lf 3959857203) (lf 8855364995867386429492) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151174) (lf 8117234002149041668108) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 17114800375) (lf 7674701309857208188966) (lf 17114800375) (lf 17114800375))) (node (node (lf 1677910037) (lf 138553767026788) (lf 1677910037) (lf 1677910037)) (node (lf 34638710399003) (lf 1117005965339295822) (lf 34638710399003) (lf 34638710399003)) (node (lf 53332555735073) (lf 8560027918612425900046) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211543) (lf 990896377935134782) (lf 3211543) (lf 3211543))) (node (node (lf 855771900802187406) (lf 113260301549646) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 11953868501719538221060) (lf 9372026978707803340900) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 132506789404901) (lf 7010609506107596963860) (lf 132506789404901) (lf 132506789404901)) (lf 3424597))) (node (node (node (lf 1237127) (lf 16912728069) (lf 1237127) (lf 1237127)) (node (lf 59927477755949) (lf 138554572144684) (lf 59927477755949) (lf 59927477755949)) (node (lf 12396716473473078722576) (lf 1022420481317765168) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 1085498367919587536) (lf 101165807632416) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3288604689) (lf 1117005965339246599) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025198314593337364) (lf 8486511179185817124916) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1777753) (lf 7010501415318493364236) (lf 1777753) (lf 1777753)) (node (lf 136905641107641) (lf 104465416306736) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 14563877013) (lf 138554572144647) (lf 14563877013) (lf 14563877013)) (node (lf 33539064504365) (lf 1144052857642664014) (lf 33539064504365) (lf 33539064504365)) (node (lf 1013430876934635680) (lf 104463134605326) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3457325) (lf 972891875030270032) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 1117010365936238678) (lf 11208532131) (lf 11208532131)) (node (lf 127008023060679) (lf 1022405085738827788) (lf 127008023060679) (lf 127008023060679)) (node (lf 9150666052579048063144) (lf 9932881940) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3490145))) (node (node (node (lf 1187973) (lf 136348502523948) (lf 1187973) (lf 1187973)) (node (lf 97318524510351) (lf 8412553062806469427246) (lf 97318524510351) (lf 97318524510351)) (node (lf 132506252353681) (lf 972881979761164350) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023651) (lf 10738188320) (lf 2023651) (lf 2023651))) (node (node (lf 1812127763) (lf 16912121861) (lf 1812127763) (lf 1812127763)) (node (lf 6936804533563976614036) (lf 1135043457619787828) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1117015867454570696) (lf 7010609501709550452748) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 2089087) (lf 891813887597920312) (lf 2089087) (lf 2089087))) (node (node (lf 4093911067) (lf 10603888684) (lf 4093911067) (lf 4093911067)) (node (lf 17114325179) (lf 1144046255204073556) (lf 17114325179) (lf 17114325179)) (node (lf 128108474179749) (lf 82473304375316) (lf 128108474179749) (lf 128108474179749)) (lf 3473717)) (node (node (lf 8412526037914533249156) (lf 1144046257351671920) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 5973286981) (lf 1022401787740766228) (lf 5973286981) (lf 5973286981)) (node (lf 1958115) (lf 91269531746326) (lf 1958115) (lf 1958115)) (lf 3285391)))) (node (node (node (node (lf 1138821) (lf 3187075) (lf 1138821) (lf 1138821)) (node (lf 3825541157) (lf 138550545121324) (lf 3825541157) (lf 3825541157)) (node (lf 15906513037) (lf 1022420479841370138) (lf 15906513037) (lf 15906513037)) (node (lf 7449927759) (lf 87971265249306) (lf 7449927759) (lf 7449927759))) (node (node (lf 765696608578928779) (lf 1144009971790233646) (lf 765696608578928779) (lf 765696608578928779)) (node (lf 11215841098488869093392) (lf 1135033561612337198) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632852) (lf 15571116136) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1135043461982748852) (lf 6789194543922755797030) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1237015) (lf 1080987064797626464) (lf 1237015) (lf 1237015)) (node (lf 8120639513) (lf 9371954898024021098554) (lf 8120639513) (lf 8120639513)) (node (lf 69825498701903) (lf 81373390077966) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293449) (lf 8117540273311982485564) (lf 3293449) (lf 3293449))) (node (node (lf 88521357615255) (lf 1080962877219536948) (lf 88521357615255) (lf 88521357615255)) (node (lf 104466222612656) (lf 9371972933313251541088) (lf 104466222612656) (lf 104466222612656)) (node (lf 9076843046387410583718) (lf 7010555462912068419604) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342661))) (node (node (node (lf 172037) (lf 98966650789940) (lf 172037) (lf 172037)) (node (lf 3154485291) (lf 138553498271788) (lf 3154485291) (lf 3154485291)) (node (lf 100949364644900102929432590) (lf 1022408385884373028) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 7674584212968361459744) (lf 1974385) (lf 1974385))) (node (node (lf 113811198828687) (lf 1116994970222804997) (lf 113811198828687) (lf 113811198828687)) (node (lf 12148170899) (lf 1035926877187506228) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748119) (lf 7010438364923710062604) (lf 119311441748119) (lf 119311441748119)) (node (lf 17114783959) (lf 7969930279830390702118) (lf 17114783959) (lf 17114783959))) (node (node (lf 2214797333) (lf 1080990363466727526) (lf 2214797333) (lf 2214797333)) (node (lf 94905178115550791936065562) (lf 9150548944137946316878) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12986944728738600452128) (lf 91268994875406) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326231) (lf 114362363281476) (lf 3326231) (lf 3326231))) (node (node (lf 6509830169) (lf 138552290820174) (lf 6509830169) (lf 6509830169)) (node (lf 15369543875) (lf 9150666050922397696102) (lf 15369543875) (lf 15369543875)) (node (lf 132506789404873) (lf 846758100114833428) (lf 132506789404873) (lf 132506789404873)) (lf 3424599))) (node (node (node (lf 204807) (lf 139648581017726) (lf 204807) (lf 204807)) (node (lf 90673421238059478307651620) (lf 139654889193516) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14027448465) (lf 12348842040) (lf 14027448465) (lf 14027448465)) (node (lf 1085498367650955440) (lf 103364830920736) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 10805715087) (lf 138552290631758) (lf 10805715087) (lf 10805715087)) (node (lf 101716973740197) (lf 8486529193584326639668) (lf 101716973740197) (lf 101716973740197)) (node (lf 66526963769429) (lf 7010510422517748121612) (lf 66526963769429) (lf 66526963769429)) (node (lf 1121531563521802424) (lf 8560181059691454447664) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 7969822190145161576596) (lf 138555109081093) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12685107381) (lf 1144031961552699476) (lf 12685107381) (lf 12685107381)) (node (lf 1892579) (lf 8560181040999756775438) (lf 1892579) (lf 1892579)) (node (lf 3408175) (lf 127557308317776) (lf 3408175) (lf 3408175))) (node (node (lf 12013854883) (lf 1080987066475348064) (lf 12013854883) (lf 12013854883)) (node (lf 127008023109831) (lf 1022438071088152588) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052578913616040) (lf 6125012669280108625942) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3424613))) (node (node (node (lf 1253521) (lf 139646903238700) (lf 1253521) (lf 1253521)) (node (lf 105015240155279) (lf 927837186387722286) (lf 105015240155279) (lf 105015240155279)) (node (lf 1761491) (lf 15235268670) (lf 1761491) (lf 1761491)) (node (lf 1859763) (lf 7231871364596804927524) (lf 1859763) (lf 1859763))) (node (node (lf 14161191059) (lf 139647037456468) (lf 14161191059) (lf 14161191059)) (node (lf 9002857884217955877012) (lf 8855364999165921312826) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9150593986187843141784) (lf 855760901323079692) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 14093884496544365527102) (lf 120958627840056) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 6241345557) (lf 16912728108) (lf 6241345557) (lf 6241345557)) (node (lf 105015911243935) (lf 8412724221582542372950) (lf 105015911243935) (lf 105015911243935)) (node (lf 8707908163813707907236) (lf 84672327663636) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3473719)) (node (node (lf 6912548903) (lf 810743593928343596) (lf 6912548903) (lf 6912548903)) (node (lf 7047159881) (lf 1022418280415428628) (lf 7047159881) (lf 7047159881)) (node (lf 1941613) (lf 101165136543766) (lf 1941613) (lf 1941613)) (lf 3457393))))) (node (node (node (node (node (lf 155653) (lf 3473779) (lf 155653) (lf 155653)) (node (lf 783718705347707014) (lf 1116988373152940076) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 14027399365) (lf 124804502634516) (lf 14027399365) (lf 14027399365)) (node (lf 16980517101) (lf 104463671476246) (lf 16980517101) (lf 16980517101))) (node (node (lf 1646761) (lf 95666437783598) (lf 1646761) (lf 1646761)) (node (lf 7010555477762724118670) (lf 9371873826633658515502) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 51133264076883) (lf 15235334214) (lf 51133264076883) (lf 51133264076883)) (node (lf 8121131093) (lf 7010591500505180471332) (lf 8121131093) (lf 8121131093))) (node (node (lf 14161240211) (lf 1035945571099918422) (lf 14161240211) (lf 14161240211)) (node (lf 3825524759) (lf 1080966172667183162) (lf 3825524759) (lf 3825524759)) (node (lf 1802394) (lf 114358605185036) (lf 1802394) (lf 1802394)) (node (lf 17114710206) (lf 7969849227131725791292) (lf 17114710206) (lf 17114710206))) (node (node (lf 4093911061) (lf 963865988372807726) (lf 4093911061) (lf 4093911061)) (node (lf 12819341497) (lf 8855473100950141190230) (lf 12819341497) (lf 12819341497)) (node (lf 108203214782563847118798918) (lf 87970862596116) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309881))) (node (node (node (lf 1204359) (lf 3408255) (lf 1204359) (lf 1204359)) (node (lf 11342766245) (lf 1144016568389681196) (lf 11342766245) (lf 11342766245)) (node (lf 120960239304844) (lf 1022413883174158368) (lf 120960239304844) (lf 120960239304844)) (node (lf 16175194343) (lf 96767358402586) (lf 16175194343) (lf 16175194343))) (node (node (lf 1171471) (lf 1026919677798285319) (lf 1171471) (lf 1171471)) (node (lf 16174686383) (lf 1135043457217134638) (lf 16174686383) (lf 16174686383)) (node (lf 52232775721043) (lf 7010402336126691033100) (lf 52232775721043) (lf 52232775721043)) (node (lf 991351) (lf 7674674288259443916838) (lf 991351) (lf 991351))) (node (node (lf 118208171532435) (lf 138553498591328) (lf 118208171532435) (lf 118208171532435)) (node (lf 16711622837) (lf 9150666026733141884986) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051153) (lf 7010456380421731205134) (lf 53332690051153) (lf 53332690051153)) (node (lf 3244303) (lf 1044938474623057980) (lf 3244303) (lf 3244303))) (node (node (lf 105014166282383) (lf 963872585442574394) (lf 105014166282383) (lf 105014166282383)) (node (lf 4765294659) (lf 1135043460572577888) (lf 4765294659) (lf 4765294659)) (node (lf 57731273498697) (lf 6936804515414115024916) (lf 57731273498697) (lf 57731273498697)) (lf 3342663))) (node (node (node (lf 1351813) (lf 10604306516) (lf 1351813) (lf 1351813)) (node (lf 11745452171) (lf 138553766740012) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074416623758) (lf 1022424878559035428) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 132507192074449) (lf 91270202834976) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1140973581) (lf 138550948454458) (lf 1140973581) (lf 1140973581)) (node (lf 31339638579237) (lf 8412679166894570913844) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116066455) (lf 6936669403027247153164) (lf 135804116066455) (lf 135804116066455)) (node (lf 13872496543863466164312) (lf 11140841510) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 5973155865) (lf 138553901244518) (lf 5973155865) (lf 5973155865)) (node (lf 105015911211163) (lf 8855473096552094679118) (lf 105015911211163) (lf 105015911211163)) (node (lf 123709890896033) (lf 7305739393590442262542) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195173) (lf 972886377472131142) (lf 3195173) (lf 3195173))) (node (node (lf 10805829777) (lf 131951999451220) (lf 10805829777) (lf 10805829777)) (node (lf 98530627489893313900199942) (lf 1144052859253276774) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789388489) (lf 891794096388620308) (lf 132506789388489) (lf 132506789388489)) (lf 3277145))) (node (node (node (lf 598057) (lf 102263641554988) (lf 598057) (lf 598057)) (node (lf 34637904994343) (lf 8412526041208705155118) (lf 34637904994343) (lf 34637904994343)) (node (lf 132505178595473) (lf 1022431477239513148) (lf 132505178595473) (lf 132505178595473)) (node (lf 811059) (lf 107762877497376) (lf 811059) (lf 811059))) (node (node (lf 14026940557) (lf 123154228576340) (lf 14026940557) (lf 14026940557)) (node (lf 103916265447589) (lf 8855473082258443518004) (lf 103916265447589) (lf 103916265447589)) (node (lf 123709622509769) (lf 7674638245168773726220) (lf 123709622509769) (lf 123709622509769)) (node (lf 1007675) (lf 11811930160) (lf 1007675) (lf 1007675))) (node (node (lf 10671579275) (lf 1144050653854679160) (lf 10671579275) (lf 10671579275)) (node (lf 1564735) (lf 138553766740052) (lf 1564735) (lf 1564735)) (node (lf 107598678076773038304280644) (lf 120955809267726) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3211569) (lf 14764720220) (lf 3211569) (lf 3211569))) (node (node (lf 88253503491431971867082756) (lf 138553767215204) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466157489704943750) (lf 1022408384407977998) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909411) (lf 7010483406417541988374) (lf 909411) (lf 909411)) (lf 3424615)))) (node (node (node (node (lf 548871) (lf 3375481) (lf 548871) (lf 548871)) (node (lf 1035923583015338118) (lf 927840484519739436) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15638077641) (lf 1022420479572934678) (lf 15638077641) (lf 15638077641)) (node (lf 2072813) (lf 8560262110191096102934) (lf 2072813) (lf 2072813))) (node (node (lf 1812062219) (lf 1080959577006932014) (lf 1812062219) (lf 1812062219)) (node (lf 8781505959783715618958) (lf 8412724199592309817390) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 46734814781461) (lf 124809066037336) (lf 46734814781461) (lf 46734814781461)) (node (lf 7852433461) (lf 103365099356196) (lf 7852433461) (lf 7852433461))) (node (node (lf 5704687637) (lf 1117010364392734806) (lf 5704687637) (lf 5704687637)) (node (lf 11437512784544570687510) (lf 8855401027962940342330) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 6510321749) (lf 9396011020) (lf 6510321749) (lf 6510321749)) (node (lf 3514795) (lf 7969876248729490063420) (lf 3514795) (lf 3514795))) (node (node (lf 6241624097) (lf 138550143336494) (lf 6241624097) (lf 6241624097)) (node (lf 12819308705) (lf 9372026971011221946454) (lf 12819308705) (lf 12819308705)) (node (lf 135805324288167) (lf 7674584206371291693076) (lf 135805324288167) (lf 135805324288167)) (lf 3473723))) (node (node (node (lf 1335435) (lf 3539327) (lf 1335435) (lf 1335435)) (node (lf 11879653541) (lf 136347495596076) (lf 11879653541) (lf 11879653541)) (node (lf 1695823) (lf 1022431475360464928) (lf 1695823) (lf 1695823)) (node (lf 17114718439) (lf 104463939911706) (lf 17114718439) (lf 17114718439))) (node (node (lf 113809185431691) (lf 138550545784884) (lf 113809185431691) (lf 113809185431691)) (node (lf 1080961229026295952) (lf 8855274923874838855732) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232641470535) (lf 6789068428839538032652) (lf 52232641470535) (lf 52232641470535)) (node (lf 7986798679) (lf 7969840207837843128358) (lf 7986798679) (lf 7986798679))) (node (node (lf 963857191877664902) (lf 1117018059967332359) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 16711622809) (lf 9372062984415078187066) (lf 16711622809) (lf 16711622809)) (node (lf 53332689952801) (lf 7674566188674247294990) (lf 53332689952801) (lf 53332689952801)) (node (lf 3195157) (lf 114361960628286) (lf 3195157) (lf 3195157))) (node (node (lf 105014031999119) (lf 1116994972773449786) (lf 105014031999119) (lf 105014031999119)) (node (lf 1017928977795809475) (lf 1135033565236215908) (lf 1017928977795809475) (lf 1017928977795809475)) (node (lf 66528037642341) (lf 8117396136133673811988) (lf 66528037642341) (lf 66528037642341)) (lf 3342673))) (node (node (node (lf 319495) (lf 131951999623280) (lf 319495) (lf 319495)) (node (lf 33538393350181) (lf 138553900974124) (lf 33538393350181) (lf 33538393350181)) (node (lf 62128917192783) (lf 1022435873809694758) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057856689) (lf 7969822190140798730272) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2214731789) (lf 1035941173053407310) (lf 2214731789) (lf 2214731789)) (node (lf 33538661720085) (lf 1135024765921837108) (lf 33538661720085) (lf 33538661720085)) (node (lf 9076770979996205891734) (lf 6936696424625011425292) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 136905775325369) (lf 7010609521500759752752) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14563877015) (lf 1117024658043895920) (lf 14563877015) (lf 14563877015)) (node (lf 846779546229620890) (lf 1135039061318041678) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709823844512) (lf 8560136005003482988558) (lf 123709823844512) (lf 123709823844512)) (node (lf 3375405) (lf 120959567364166) (lf 3375405) (lf 3375405))) (node (node (lf 15100813457) (lf 1008923974879150166) (lf 15100813457) (lf 15100813457)) (node (lf 118210990497987) (lf 1144052860461236344) (lf 118210990497987) (lf 118210990497987)) (node (lf 136905372803273) (lf 972858889681436692) (lf 136905372803273) (lf 136905372803273)) (lf 3375457))) (node (node (node (lf 1253511) (lf 125353386082348) (lf 1253511) (lf 1253511)) (node (lf 91277957943850287122169894) (lf 7600896323561772761134) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 15101206673) (lf 1044959920737026108) (lf 15101206673) (lf 15101206673)) (node (lf 2007267) (lf 114359947362336) (lf 2007267) (lf 2007267))) (node (node (lf 7674638256168252850316) (lf 126452897726548) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 134702591025301) (lf 9150666023434607001652) (lf 134702591025301) (lf 134702591025301)) (node (lf 136903762043033) (lf 8117396131735627300876) (lf 136903762043033) (lf 136903762043033)) (node (lf 139104597278908) (lf 103366441533496) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 837756402512576650) (lf 95668115193900) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8523341871) (lf 1144040757645852756) (lf 8523341871) (lf 8523341871)) (node (lf 107598678076771388835266596) (lf 6124994653782087483412) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3375413)) (node (node (lf 125906229469349) (lf 138553901432934) (lf 125906229469349) (lf 125906229469349)) (node (lf 5973286983) (lf 1022435872199081998) (lf 5973286983) (lf 5973286983)) (node (lf 1958125) (lf 7305658333195195957270) (lf 1958125) (lf 1958125)) (lf 3228009)))) (node (node (node (node (lf 286739) (lf 3473785) (lf 286739) (lf 286739)) (node (lf 3825541159) (lf 1026919677798285356) (lf 3825541159) (lf 3825541159)) (node (lf 14027366541) (lf 15234940950) (lf 14027366541) (lf 14027366541)) (node (lf 7584211023) (lf 127553416003606) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403045515) (lf 138550142418949) (lf 10403045515) (lf 10403045515)) (node (lf 26941189365777) (lf 1135032462100693038) (lf 26941189365777) (lf 26941189365777)) (node (lf 51132995510293) (lf 14764761180) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980549861) (lf 118758262374436) (lf 16980549861) (lf 16980549861))) (node (node (lf 810731505810817156) (lf 1144031962022789206) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639449) (lf 8486511182484352008250) (lf 3825639449) (lf 3825639449)) (node (lf 16980386013) (lf 7010429358823966933006) (lf 16980386013) (lf 16980386013)) (node (lf 3211529) (lf 8117459208518689669180) (lf 3211529) (lf 3211529))) (node (node (lf 6241624077) (lf 963869286907691060) (lf 6241624077) (lf 6241624077)) (node (lf 12685025441) (lf 8486529217773582450784) (lf 12685025441) (lf 12685025441)) (node (lf 9076870068535266394310) (lf 7231871355800711905300) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3195205))) (node (node (node (lf 1597603) (lf 10604290092) (lf 1597603) (lf 1597603)) (node (lf 15637815465) (lf 138552827101228) (lf 15637815465) (lf 15637815465)) (node (lf 52232238784527) (lf 1044959918857977888) (lf 52232238784527) (lf 52232238784527)) (node (lf 17114718383) (lf 120956614574106) (lf 17114718383) (lf 17114718383))) (node (node (lf 96217938911371) (lf 102263507550266) (lf 96217938911371) (lf 96217938911371)) (node (lf 483379) (lf 1135020367875260468) (lf 483379) (lf 483379)) (node (lf 103367511432038939215151126) (lf 81373255860236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130791) (lf 855775194974240806) (lf 16712130791) (lf 16712130791))) (node (node (lf 2214797335) (lf 1144039658604183652) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124558541550665770) (lf 138552290213966) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332287299617) (lf 90169483231246) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227927) (lf 12751454270) (lf 3227927) (lf 3227927))) (node (node (lf 855771900802154638) (lf 963883580558852174) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 11953940559313576148996) (lf 1135043460841013348) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136904835916005) (lf 7231970434992514236436) (lf 136904835916005) (lf 136904835916005)) (lf 3490133))) (node (node (node (lf 1368199) (lf 16912728197) (lf 1368199) (lf 1368199)) (node (lf 59926672416781) (lf 1144046255204073516) (lf 59926672416781) (lf 59926672416781)) (node (lf 14027448521) (lf 1022421580829409328) (lf 14027448521) (lf 14027448521)) (node (lf 1085498367919587504) (lf 7010609512704666730528) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5436088337) (lf 1117005966346223694) (lf 5436088337) (lf 5436088337)) (node (lf 93091568007182266614972436) (lf 8855446060660679245876) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 53332287348821) (lf 7674584201973245181964) (lf 53332287348821) (lf 53332287348821)) (node (lf 136904835801273) (lf 7305793455477668479024) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12416458905) (lf 138554572333168) (lf 12416458905) (lf 12416458905)) (node (lf 4094124085) (lf 1008923970718318676) (lf 4094124085) (lf 4094124085)) (node (lf 827491) (lf 7305793436785970806798) (lf 827491) (lf 827491)) (node (lf 3506477) (lf 118761215164496) (lf 3506477) (lf 3506477))) (node (node (lf 11476967587) (lf 138552827691094) (lf 11476967587) (lf 11476967587)) (node (lf 118211393151171) (lf 1022407284762116108) (lf 118211393151171) (lf 118211393151171)) (node (lf 8855486620552901755048) (lf 127553281785876) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3514795))) (node (node (node (lf 1253509) (lf 16911794181) (lf 1253509) (lf 1253509)) (node (lf 105015240155303) (lf 9150422825756193669166) (lf 105015240155303) (lf 105015240155303)) (node (lf 8855446076609906933904) (lf 104460249186366) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2023635) (lf 127554087092256) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 16912523348) (lf 10134659219) (lf 10134659219)) (node (lf 9002857885867424759972) (lf 1144052855897833524) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1008925627905540248) (lf 8117414146134136815628) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 14093884496544902529118) (lf 114361557975096) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 6241394715) (lf 123155906297900) (lf 6241394715) (lf 6241394715)) (node (lf 12819226783) (lf 138555109081172) (lf 12819226783) (lf 12819226783)) (node (lf 134705543946405) (lf 5903651739295679725588) (lf 134705543946405) (lf 134705543946405)) (lf 3522869)) (node (node (lf 1026919682161262724) (lf 138555109392504) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 7047028805) (lf 1022405086275698708) (lf 7047028805) (lf 7047028805)) (node (lf 1958059) (lf 96767089967126) (lf 1958059) (lf 1958059)) (lf 3375473)))) (node (node (node (node (lf 1204357) (lf 3219847) (lf 1204357) (lf 1204357)) (node (lf 7046766629) (lf 963872580610506796) (lf 7046766629) (lf 7046766629)) (node (lf 14832672909) (lf 1022438072027676698) (lf 14832672909) (lf 14832672909)) (node (lf 7449927727) (lf 6789149501329412243482) (lf 7449927727) (lf 7449927727))) (node (node (lf 1155085) (lf 1144009971924451374) (lf 1155085) (lf 1155085)) (node (lf 11216124826914795094032) (lf 9371981913024715604014) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102762974708232082422267924) (lf 5903597691702104670220) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2023543) (lf 6936768496512700645414) (lf 2023543) (lf 2023543))) (node (node (lf 5838675991) (lf 1080987064931844192) (lf 5838675991) (lf 5838675991)) (node (lf 66524279119913) (lf 1135032462905999418) (lf 66524279119913) (lf 66524279119913)) (node (lf 69825364418639) (lf 6124994650483552600078) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326217) (lf 972880879913992252) (lf 3326217) (lf 3326217))) (node (node (lf 88521357615247) (lf 1116991674238566452) (lf 88521357615247) (lf 88521357615247)) (node (lf 104466222612640) (lf 8855473106447699329120) (lf 104466222612640) (lf 104466222612640)) (node (lf 9076870067985174806694) (lf 7674638249566820237332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3162439))) (node (node (node (lf 303109) (lf 98966650806324) (lf 303109) (lf 303109)) (node (lf 3959791659) (lf 1144037459110920236) (lf 3959791659) (lf 3959791659)) (node (lf 131405666967751) (lf 1022413883442593828) (lf 131405666967751) (lf 131405666967751)) (node (lf 62129454063665) (lf 90170691190816) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 6420178585566483398790) (lf 1116994970222804999) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 12550824099) (lf 1080962874132299828) (lf 12550824099) (lf 12550824099)) (node (lf 135804250415303) (lf 7969669056758351577100) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577781975) (lf 114360350015526) (lf 16577781975) (lf 16577781975))) (node (node (lf 3825410069) (lf 1117019160351539302) (lf 3825410069) (lf 3825410069)) (node (lf 94905178124557991190806554) (lf 1135024767666667598) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12986944728738332016672) (lf 6936768483318561112078) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3391773) (lf 118760409858116) (lf 3391773) (lf 3391773))) (node (node (lf 6509830161) (lf 1144027565653999694) (lf 6509830161) (lf 6509830161)) (node (lf 15369576645) (lf 1135039062928654438) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404841) (lf 103364025614356) (lf 132506789404841) (lf 132506789404841)) (lf 3473751))) (node (node (node (lf 335879) (lf 139648581034110) (lf 335879) (lf 335879)) (node (lf 90673421184014633310388236) (lf 7600869301964008489006) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 123709085573321) (lf 15235219512) (lf 123709085573321) (lf 123709085573321)) (node (lf 1085497268139327664) (lf 855771896439357472) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 11879456911) (lf 1144027564110495822) (lf 11879456911) (lf 11879456911)) (node (lf 101716973740181) (lf 8855464075059188760628) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769417) (lf 7674593209172499939340) (lf 66526963769417) (lf 66526963769417)) (node (lf 9187586568371679461560) (lf 108863462883376) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 1269787) (lf 138555109187704) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 1035951066443415636) (lf 16980091067) (lf 16980091067)) (node (lf 1859779) (lf 108861181181966) (lf 1859779) (lf 1859779)) (node (lf 3440943) (lf 120960775323736) (lf 3440943) (lf 3440943))) (node (node (lf 12013887651) (lf 138553498779744) (lf 12013887651) (lf 12013887651)) (node (lf 7896134315035445444742) (lf 124803965763596) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909421) (lf 7010456384819777716246) (lf 909421) (lf 909421)) (lf 3457381))) (node (node (node (lf 1384593) (lf 139647037456428) (lf 1384593) (lf 1384593)) (node (lf 131403519221903) (lf 7896134300734210031662) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430134467) (lf 15235317828) (lf 14430134467) (lf 14430134467)) (node (lf 1728691) (lf 7305658340891777351716) (lf 1728691) (lf 1728691))) (node (node (lf 10403111059) (lf 1008923970718318599) (lf 10403111059) (lf 10403111059)) (node (lf 9002857885867424645268) (lf 1135020368277913658) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1117015867454455960) (lf 104463000387596) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 115457101795695841518534718) (lf 12348801080) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 4093861901) (lf 139648580960300) (lf 4093861901) (lf 4093861901)) (node (lf 140200551866543) (lf 1135030265761759318) (lf 140200551866543) (lf 140200551866543)) (node (lf 9003056068993060733092) (lf 6789122476433113088020) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3522871)) (node (node (lf 6912598055) (lf 837765192095219756) (lf 6912598055) (lf 6912598055)) (node (lf 13490512069) (lf 846758100450377748) (lf 13490512069) (lf 13490512069)) (node (lf 7584194661) (lf 7010609507207108591638) (lf 7584194661) (lf 7584194661)) (lf 3482023))))) (node (node (node (node (node (lf 90119) (lf 3506547) (lf 90119) (lf 90119)) (node (lf 8486285992611741450374) (lf 138550142418988) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14564270277) (lf 9932922900) (lf 14564270277) (lf 14564270277)) (node (lf 1974509) (lf 108861718052886) (lf 1974509) (lf 1974509))) (node (node (lf 7379454317793767374980) (lf 95666572001326) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 8781505959783715651750) (lf 1008901980485746734) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 48933972369477) (lf 124808529166416) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121131061) (lf 101166076067876) (lf 8121131061) (lf 8121131061))) (node (node (lf 7748434236364146507923) (lf 1080981567239487574) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228276263) (lf 1116994970223018042) (lf 4228276263) (lf 4228276263)) (node (lf 14765670554) (lf 972854491634925580) (lf 14765670554) (lf 14765670554)) (node (lf 140204243271870) (lf 855787289602146364) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6241394709) (lf 1008901984646594606) (lf 6241394709) (lf 6241394709)) (node (lf 12819341489) (lf 1135033564296691798) (lf 12819341489) (lf 12819341489)) (node (lf 108203214782563847118798886) (lf 6125057704176870785044) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359035))) (node (node (node (lf 1335431) (lf 3441023) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 138552290164780) (lf 11879653543) (lf 11879653543)) (node (lf 129756332327052) (lf 1022420480244023328) (lf 129756332327052) (lf 129756332327052)) (node (lf 17114734831) (lf 8117396139432208695322) (lf 17114734831) (lf 17114734831))) (node (node (lf 9961448974183116652550) (lf 1116991671687872517) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 132503030849681) (lf 9372062977818008420398) (lf 132503030849681) (lf 132503030849681)) (node (lf 52232775721031) (lf 78074720927756) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800679) (lf 8560118003799113007142) (lf 8523800679) (lf 8523800679))) (node (node (lf 711652314142883974) (lf 1035953267547095140) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 136901614280873) (lf 1135039059975864378) (lf 136901614280873) (lf 136901614280873)) (node (lf 53332690051105) (lf 84671925010446) (lf 53332690051105) (lf 53332690051105)) (node (lf 3260687) (lf 12617236540) (lf 3260687) (lf 3260687))) (node (node (lf 87421577519247) (lf 1008908581716361274) (lf 87421577519247) (lf 87421577519247)) (node (lf 13356277955) (lf 9372063005305799114848) (lf 13356277955) (lf 13356277955)) (node (lf 66528037642343) (lf 7010591491709087449108) (lf 66528037642343) (lf 66528037642343)) (lf 3490127))) (node (node (node (lf 1613957) (lf 117658348478550) (lf 1613957) (lf 1613957)) (node (lf 12550758563) (lf 1144039658134208556) (lf 12550758563) (lf 12550758563)) (node (lf 130855844044942) (lf 15235055652) (lf 130855844044942) (lf 130855844044942)) (node (lf 132507192074417) (lf 7674638256163890004000) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2214731791) (lf 1144016568860000314) (lf 2214731791) (lf 2214731791)) (node (lf 33538930286629) (lf 8486466143189543338036) (lf 33538930286629) (lf 33538930286629)) (node (lf 1108004270019068102) (lf 84671790792716) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 13872496543863466164280) (lf 127554489745446) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10268893333) (lf 1144040758115811430) (lf 10268893333) (lf 10268893333)) (node (lf 855787295844221098) (lf 1135033563759820878) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123709622460577) (lf 7674674275065304383502) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227941) (lf 8560262136579375169606) (lf 3227941) (lf 3227941))) (node (node (lf 123705863954577) (lf 136350046027860) (lf 123705863954577) (lf 123705863954577)) (node (lf 98531217785703672605851654) (lf 1135043461646319728) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789388457) (lf 108861583835156) (lf 132506789388457) (lf 132506789388457)) (lf 3342681))) (node (node (node (lf 79791760605869320014184452) (lf 113258757996588) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 26941189316623) (lf 8486313017503677579310) (lf 26941189316623) (lf 26941189316623)) (node (lf 15101206729) (lf 972880880249536572) (lf 15101206729) (lf 15101206729)) (node (lf 679987) (lf 891800693458386976) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 123151745449991) (lf 11879587985) (lf 11879587985)) (node (lf 103916265447573) (lf 9150620987438333214772) (lf 103916265447573) (lf 103916265447573)) (node (lf 136904298930391) (lf 96766418878476) (lf 136904298930391) (lf 136904298930391)) (node (lf 139104664395965) (lf 127555160834096) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550660251) (lf 139654889193477) (lf 12550660251) (lf 12550660251)) (node (lf 4228341807) (lf 1144039658134208596) (lf 4228341807) (lf 4228341807)) (node (lf 107598678076773038304280612) (lf 9530228750) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3244337) (lf 127558113624156) (lf 3244337) (lf 3244337))) (node (node (lf 88255274414891845003001860) (lf 1144039660281905252) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1646665) (lf 1022420479036063758) (lf 1646665) (lf 1646665)) (node (lf 909355) (lf 87970996813846) (lf 909355) (lf 909355)) (lf 3457383)))) (node (node (node (node (lf 155659) (lf 3408249) (lf 155659) (lf 155659)) (node (lf 1384489) (lf 98961684070444) (lf 1384489) (lf 1384489)) (node (lf 15638143177) (lf 1022425977131155478) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 118757322850326) (lf 1957999) (lf 1957999))) (node (node (lf 9597722763) (lf 1116988374025961518) (lf 9597722763) (lf 9597722763)) (node (lf 8781505959233624260750) (lf 1135030263077404718) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076869) (lf 1044959922616074328) (lf 51133264076869) (lf 51133264076869)) (node (lf 16980582645) (lf 7969849213937586257956) (lf 16980582645) (lf 16980582645))) (node (node (lf 83418980840614172431630340) (lf 138552827101189) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512784544167936022) (lf 1135024766324490298) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1843421) (lf 127552744914956) (lf 1843421) (lf 1843421)) (node (lf 3547567) (lf 8117450201319434911804) (lf 3547567) (lf 3547567))) (node (node (lf 4093812749) (lf 1144009973467955246) (lf 4093812749) (lf 4093812749)) (node (lf 12819243169) (lf 1135043459901489238) (lf 12819243169) (lf 12819243169)) (node (lf 128108608413863) (lf 90169885884436) (lf 128108608413863) (lf 128108608413863)) (lf 3522875))) (node (node (node (lf 1597579) (lf 8926167047) (lf 1597579) (lf 1597579)) (node (lf 12416524453) (lf 16912121900) (lf 12416524453) (lf 12416524453)) (node (lf 44535523139599) (lf 1022435873407041568) (lf 44535523139599) (lf 44535523139599)) (node (lf 16040911055) (lf 108861986488346) (lf 16040911055) (lf 16040911055))) (node (node (lf 96217938927759) (lf 1144013269854748677) (lf 96217938927759) (lf 96217938927759)) (node (lf 1466419) (lf 1135009372758818868) (lf 1466419) (lf 1466419)) (node (lf 47834326425623) (lf 6936642381429482881036) (lf 47834326425623) (lf 47834326425623)) (node (lf 974951) (lf 846767995719483430) (lf 974951) (lf 974951))) (node (node (lf 963857191810515078) (lf 138553766739973) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1116994424494424216) (lf 1144052856300486714) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332555800657) (lf 87970459942926) (lf 53332555800657) (lf 53332555800657)) (node (lf 3277077) (lf 972881979425620030) (lf 3277077) (lf 3277077))) (node (node (lf 720663361889681550) (lf 138550948642874) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 1613893) (lf 9371981942711529554020) (lf 1613893) (lf 1613893)) (node (lf 66528037642281) (lf 828743701605318676) (lf 66528037642281) (lf 66528037642281)) (lf 3375445))) (node (node (node (lf 581639) (lf 131951999639664) (lf 581639) (lf 581639)) (node (lf 26941055082509) (lf 1144040757645852716) (lf 26941055082509) (lf 26941055082509)) (node (lf 12396644407632502259728) (lf 124805710594086) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 132507057660081) (lf 828750298675085344) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 3288473613) (lf 1080977169192976462) (lf 3288473613) (lf 3288473613)) (node (lf 93089501971846011145191444) (lf 9371909858729212428340) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1108004270018969750) (lf 8117288045344570212364) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 136905641238745) (lf 846773493277622320) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805780629) (lf 138554572144645) (lf 10805780629) (lf 10805780629)) (node (lf 855786745484361882) (lf 1135043459364618318) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709823778976) (lf 103363622961166) (lf 123709823778976) (lf 123709823778976)) (node (lf 3391789) (lf 13288325190) (lf 3391789) (lf 3391789))) (node (node (lf 1008894837821472912) (lf 1035945572643422294) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 118211393167559) (lf 1022398488668962828) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803241) (lf 118757188632596) (lf 136905372803241) (lf 136905372803241)) (lf 3408225))) (node (node (node (lf 1384583) (lf 126452897726508) (lf 1384583) (lf 1384583)) (node (lf 91277957943849737030778894) (lf 837765193840148526) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16174948497) (lf 12617277500) (lf 16174948497) (lf 16174948497)) (node (lf 2007251) (lf 118757993938976) (lf 2007251) (lf 2007251))) (node (node (lf 1204243) (lf 131950321729620) (lf 1204243) (lf 1204243)) (node (lf 103915996881045) (lf 1135039059573211188) (lf 103915996881045) (lf 103915996881045)) (node (lf 136904298930377) (lf 828739303558807564) (lf 136904298930377) (lf 136904298930377)) (node (lf 139104060407996) (lf 7674701319752812838968) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 2214813717) (lf 98966650126380) (lf 2214813717) (lf 2214813717)) (node (lf 12819325103) (lf 1117024657037197396) (lf 12819325103) (lf 12819325103)) (node (lf 130307766132901) (lf 6789077440436839301140) (lf 130307766132901) (lf 130307766132901)) (lf 3391797)) (node (node (lf 810740302977712260) (lf 1117024659587399792) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 7047028807) (lf 124804099981326) (lf 7047028807) (lf 7047028807)) (node (lf 1941731) (lf 7674593214670058078230) (lf 1941731) (lf 1941731)) (lf 3391851)))) (node (node (node (node (lf 548883) (lf 3506553) (lf 548883) (lf 548883)) (node (lf 7046766631) (lf 1080962874132037676) (lf 7046766631) (lf 7046766631)) (node (lf 15906611409) (lf 1022405086678351898) (lf 15906611409) (lf 15906611409)) (node (lf 7584210991) (lf 6789122479731647971354) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476787339) (lf 138550143131694) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688749) (lf 9371972905825460846638) (lf 62125695688749) (lf 62125695688749)) (node (lf 102762974726248130400632900) (lf 127558583386206) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16980549813) (lf 11006623780) (lf 16980549813) (lf 16980549813))) (node (node (lf 98966046916740) (lf 1144031962157006934) (lf 98966046916740) (lf 98966046916740)) (node (lf 8120639541) (lf 8855446063959214129210) (lf 8120639541) (lf 8120639541)) (node (lf 53332690001999) (lf 666610816484802574) (lf 53332690001999) (lf 53332690001999)) (node (lf 3227913) (lf 108864268189756) (lf 3227913) (lf 3227913))) (node (node (lf 10478164998020239933460) (lf 1008905283181477940) (lf 10478164998020239933460) (lf 10478164998020239933460)) (node (lf 12416589985) (lf 8855464099248444571744) (lf 12416589985) (lf 12416589985)) (node (lf 9076870068535266394278) (lf 8560036929110215540756) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3227973))) (node (node (node (lf 7158066364012550996100) (lf 95668115906606) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637881001) (lf 1026943867054456876) (lf 15637881001) (lf 15637881001)) (node (lf 43435743043599) (lf 10738229280) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040714415) (lf 10335535130) (lf 16040714415) (lf 16040714415))) (node (node (lf 113810124955787) (lf 1008908580172857402) (lf 113810124955787) (lf 113810124955787)) (node (lf 12550840499) (lf 963869282075836468) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038389123694614) (lf 5903633720499123699724) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712130775) (lf 104464745218086) (lf 16712130775) (lf 16712130775))) (node (node (lf 3825410071) (lf 1144039658738401380) (lf 3825410071) (lf 3825410071)) (node (lf 94905178124558541550665754) (lf 1144027563506171982) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12986944728738600517712) (lf 6936723447322287325198) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277079) (lf 127556100358206) (lf 3277079) (lf 3277079))) (node (node (lf 855771350710796430) (lf 1008919576832639054) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 97926681115941660810297348) (lf 9372063007504822370404) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108608659657) (lf 7969840197942238478356) (lf 128108608659657) (lf 128108608659657)) (lf 3359063))) (node (node (node (lf 1630343) (lf 16912728071) (lf 1630343) (lf 1630343)) (node (lf 33538124849165) (lf 138555109081132) (lf 33538124849165) (lf 33538124849165)) (node (lf 15101206735) (lf 15235153968) (lf 15101206735) (lf 15101206735)) (node (lf 8892402629997261095088) (lf 8117414157129253093408) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 5436219409) (lf 138552290164741) (lf 5436219409) (lf 5436219409)) (node (lf 93091568025196665124454420) (lf 1135030263480057908) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 66526426882133) (lf 90169349013516) (lf 66526426882133) (lf 66526426882133)) (node (lf 1121531563521933528) (lf 8560172052492199690288) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 14563942553) (lf 1144046255673950320) (lf 14563942553) (lf 14563942553)) (node (lf 4094124077) (lf 1117010363385823316) (lf 4094124077) (lf 4094124077)) (node (lf 843875) (lf 8560172033800502018062) (lf 843875) (lf 843875)) (node (lf 3522861) (lf 120960238452816) (lf 3522861) (lf 3522861))) (node (node (lf 12013838499) (lf 1026943870946803808) (lf 12013838499) (lf 12013838499)) (node (lf 127007486173379) (lf 1022420478901846028) (lf 127007486173379) (lf 127007486173379)) (node (lf 9150634525732254580904) (lf 5903651740395191353366) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3375461))) (node (node (node (lf 1384581) (lf 16912523308) (lf 1384581) (lf 1384581)) (node (lf 97318524477583) (lf 1135009372356165678) (lf 97318524477583) (lf 97318524477583)) (node (lf 1728595) (lf 1044959920871243838) (lf 1728595) (lf 1728595)) (node (lf 2023603) (lf 6936723459416915230756) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 16912539732) (lf 10403094675) (lf 10403094675)) (node (lf 9002857885867424759956) (lf 7896134307331279798330) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1117015867454570648) (lf 846753702068322316) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 14093884496544902529086) (lf 972878680890736696) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1812111373) (lf 125354929586220) (lf 1812111373) (lf 1812111373)) (node (lf 17114325167) (lf 1144050653250650196) (lf 17114325167) (lf 17114325167)) (node (lf 9003074085041039229124) (lf 6789095454835348815892) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3408183)) (node (node (lf 1026919682362613892) (lf 1144050655398183032) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 5973352521) (lf 1022407285298987028) (lf 5973352521) (lf 5973352521)) (node (lf 1859755) (lf 6936804516513626652694) (lf 1859755) (lf 1859755)) (lf 3408241)))) (node (node (node (node (lf 1335429) (lf 3416479) (lf 1335429) (lf 1335429)) (node (lf 3825606697) (lf 1026922976333217836) (lf 3825606697) (lf 3825606697)) (node (lf 15906414733) (lf 15234973722) (lf 15906414733) (lf 15906414733)) (node (lf 8523735119) (lf 7010510430214329516058) (lf 8523735119) (lf 8523735119))) (node (node (lf 9887652990688889487364) (lf 837768495663366196) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11216124826914660876304) (lf 9150666020136072118318) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762974726246480931749908) (lf 6124958620587021942796) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8523817079) (lf 8560081975002093977638) (lf 8523817079) (lf 8523817079))) (node (node (lf 10256777027746147745798) (lf 1117015860944044039) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11511308765289616048152) (lf 9371972912422530613306) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 1576312652513853518) (lf 7305586271203111387150) (lf 1576312652513853518) (lf 1576312652513853518)) (node (lf 3195149) (lf 118759872987196) (lf 3195149) (lf 3195149))) (node (node (lf 105014166282395) (lf 138550545989684) (lf 105014166282395) (lf 105014166282395)) (node (lf 104466222547104) (lf 1135033564967780448) (lf 104466222547104) (lf 104466222547104)) (node (lf 1908841) (lf 7969786154746709934100) (lf 1908841) (lf 1908841)) (lf 3211591))) (node (node (node (lf 565253) (lf 102265185689658) (lf 565253) (lf 565253)) (node (lf 3959808043) (lf 1035953265466703916) (lf 3959808043) (lf 3959808043)) (node (lf 114912858267791) (lf 1022418281489170468) (lf 114912858267791) (lf 114912858267791)) (node (lf 13577312605488510992464) (lf 6789149504627947126816) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7600770206283894702214) (lf 1116994971229945914) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12550824083) (lf 1116991671688134708) (lf 12550824083) (lf 12550824083)) (node (lf 119311441649815) (lf 82472767504396) (lf 119311441649815) (lf 119311441649815)) (node (lf 1144050661371723990) (lf 8560262118987189125158) (lf 1144050661371723990) (lf 1144050661371723990))) (node (node (lf 5972893717) (lf 1117019160485757030) (lf 5972893717) (lf 5972893717)) (node (lf 105016045559963) (lf 1135030265224888398) (lf 105016045559963) (lf 105016045559963)) (node (lf 12986944727638820388896) (lf 7674638246268285353998) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3473693) (lf 13154107460) (lf 3473693) (lf 3473693))) (node (node (lf 1297089471455625232) (lf 117658348077140) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 1026930679425286276) (lf 9372026979807314968678) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835915977) (lf 855765299369590804) (lf 136904835915977) (lf 136904835915977)) (lf 3490135))) (node (node (node (lf 598023) (lf 95666437472300) (lf 598023) (lf 598023)) (node (lf 90673421238057828838834188) (lf 810743596075876398) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 132505178595529) (lf 855787289937690684) (lf 132505178595529) (lf 132505178595529)) (node (lf 958547) (lf 104464342564896) (lf 958547) (lf 958547))) (node (node (lf 14026940559) (lf 117656670355540) (lf 14026940559) (lf 14026940559)) (node (lf 103915996995749) (lf 9150611980239078457396) (lf 103915996995749) (lf 103915996995749)) (node (lf 103971162662587912732344344) (lf 7969741114352389636108) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 1121531562716496056) (lf 114361021104176) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 102815008776339) (lf 138555109204088) (lf 102815008776339) (lf 102815008776339)) (node (lf 139100906021045) (lf 1080987063388209236) (lf 139100906021045) (lf 139100906021045)) (node (lf 1859747) (lf 114358739402766) (lf 1859747) (lf 1859747)) (node (lf 3457327) (lf 1044953867785846872) (lf 3457327) (lf 3457327))) (node (node (lf 8338730055520019054755) (lf 1144037461258649696) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8486430125394151096454) (lf 15234859020) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 893027) (lf 84672461881366) (lf 893027) (lf 893027)) (lf 3539301))) (node (node (node (lf 1646737) (lf 810743599364210734) (lf 1646737) (lf 1646737)) (node (lf 105015105904807) (lf 8265069182209072152622) (lf 105015105904807) (lf 105015105904807)) (node (lf 14430134419) (lf 1022431477910601798) (lf 14430134419) (lf 14430134419)) (node (lf 1108019663920054450) (lf 7969741127546529169444) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 12013723795) (lf 1008923973335646294) (lf 12013723795) (lf 12013723795)) (node (lf 3825623063) (lf 9371873833230728282170) (lf 3825623063) (lf 3825623063)) (node (lf 14832787611) (lf 7305793435686459179020) (lf 14832787611) (lf 14832787611)) (node (lf 17114775790) (lf 127555697705016) (lf 17114775790) (lf 17114775790))) (node (node (lf 6241345549) (lf 810743601041932334) (lf 6241345549) (lf 6241345549)) (node (lf 140200551866527) (lf 9371954913417183887446) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074083391570215076) (lf 6936696429023057936404) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3211577)) (node (node (lf 88859811084653856798556166) (lf 1008901980485435436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027399367) (lf 1022420479438716948) (lf 14027399367) (lf 14027399367)) (node (lf 7584194605) (lf 7969840199041750106134) (lf 7584194605) (lf 7584194605)) (lf 3359091))))) (node (node (node (node (node (lf 155655) (lf 3539315) (lf 155655) (lf 155655)) (node (lf 1035920284480454790) (lf 1144009971319816236) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15638012101) (lf 15234924564) (lf 15638012101) (lf 15638012101)) (node (lf 16980484325) (lf 114359276273686) (lf 16980484325) (lf 16980484325))) (node (node (lf 1138699) (lf 963865986829303854) (lf 1138699) (lf 1138699)) (node (lf 8781442908838841073806) (lf 138550142730286) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 48933972369429) (lf 15235416144) (lf 48933972369429) (lf 48933972369429)) (node (lf 7852564565) (lf 7010609514903689986084) (lf 7852564565) (lf 7852564565))) (node (node (lf 1220629) (lf 1080981567373705302) (lf 1220629) (lf 1220629)) (node (lf 4228177943) (lf 138550948036666) (lf 4228177943) (lf 4228177943)) (node (lf 1720474) (lf 118756651761676) (lf 1720474) (lf 1720474)) (node (lf 3416479) (lf 8560145037491505184828) (lf 3416479) (lf 3416479))) (node (node (lf 4093911053) (lf 1080959578684653614) (lf 4093911053) (lf 4093911053)) (node (lf 12819341473) (lf 9150666042126304673878) (lf 12819341473) (lf 12819341473)) (node (lf 108203214782563297027211302) (lf 6936714443421567451156) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3391803))) (node (node (node (lf 1597575) (lf 3473791) (lf 1597575) (lf 1597575)) (node (lf 12416524455) (lf 117653516222508) (lf 12416524455) (lf 12416524455)) (node (lf 129757137731724) (lf 1022424878290599968) (lf 129757137731724) (lf 129757137731724)) (node (lf 16175194319) (lf 101165404979226) (lf 16175194319) (lf 16175194319))) (node (node (lf 9961593089371192508422) (lf 1116991671687872519) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16174686377) (lf 1144052855495180334) (lf 16174686377) (lf 16174686377)) (node (lf 52232775720983) (lf 5682263784414951669772) (lf 52232775720983) (lf 52232775720983)) (node (lf 8523800663) (lf 101166210285606) (lf 8523800663) (lf 8523800663))) (node (node (lf 7895918115861830975622) (lf 1117018059967332357) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 136901614280857) (lf 9372026955618059157562) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332690018385) (lf 6493974567954688507918) (lf 53332690018385) (lf 53332690018385)) (node (lf 3293455) (lf 127555966140476) (lf 3293455) (lf 3293455))) (node (node (lf 105014032031895) (lf 1026922980225876026) (lf 105014032031895) (lf 105014032031895)) (node (lf 14161584323) (lf 1144052858850623584) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243913) (lf 7674674278363839266836) (lf 62129454243913) (lf 62129454243913)) (lf 3244369))) (node (node (node (lf 122887) (lf 123155906617440) (lf 122887) (lf 122887)) (node (lf 12550758539) (lf 1080990361923141676) (lf 12550758539) (lf 12550758539)) (node (lf 130855776862350) (lf 1022420480646676518) (lf 130855776862350) (lf 130855776862350)) (node (lf 132507191877809) (lf 96767761055776) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 3288473615) (lf 113258623828046) (lf 3288473615) (lf 3288473615)) (node (lf 33538930286613) (lf 8855401024664405458996) (lf 33538930286613) (lf 33538930286613)) (node (lf 972895731106496662) (lf 6493974566855176880140) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 13872496543863466033208) (lf 8560118009296671146032) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10805780631) (lf 1144040758250029158) (lf 10805780631) (lf 10805780631)) (node (lf 855787295844221082) (lf 9371981930616901648462) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123709823844560) (lf 8560117990604973473806) (lf 123709823844560) (lf 123709823844560)) (node (lf 3309863) (lf 118760544075846) (lf 3309863) (lf 3309863))) (node (node (lf 15100813471) (lf 16912728148) (lf 15100813471) (lf 15100813471)) (node (lf 98531217821732469624815622) (lf 9372063014101892137072) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835899593) (lf 936830092662407188) (lf 136904835899593) (lf 136904835899593)) (lf 3277151))) (node (node (node (lf 1106053) (lf 8926167084) (lf 1106053) (lf 1106053)) (node (lf 34637904994319) (lf 1135006073821233198) (lf 34637904994319) (lf 34637904994319)) (node (lf 16174948553) (lf 1022435875286089788) (lf 16174948553) (lf 16174948553)) (node (lf 111830139851395718072385586) (lf 8560181050895361425440) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14027071633) (lf 125351037140999) (lf 14027071633) (lf 14027071633)) (node (lf 101716973625493) (lf 1135033562014990388) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709622509721) (lf 7674674273965792755724) (lf 123709622509721) (lf 123709622509721)) (node (lf 139104597410012) (lf 7010609525898806263864) (lf 139104597410012) (lf 139104597410012))) (node (node (lf 12550627475) (lf 139654889250942) (lf 12550627475) (lf 12550627475)) (node (lf 8523341883) (lf 1080990361923141716) (lf 8523341883) (lf 8523341883)) (node (lf 107598382910851810972958756) (lf 127552879132686) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3260721) (lf 15570108510) (lf 3260721) (lf 3260721))) (node (node (lf 99517145063587) (lf 1080990365010231398) (lf 99517145063587) (lf 99517145063587)) (node (lf 4899528773) (lf 1022425976594284558) (lf 4899528773) (lf 4899528773)) (node (lf 811051) (lf 90170020102166) (lf 811051) (lf 811051)) (lf 3506535)))) (node (node (node (node (lf 286731) (lf 3424633) (lf 286731) (lf 286731)) (node (lf 2751782949) (lf 963869282075574316) (lf 2751782949) (lf 2751782949)) (node (lf 14832771269) (lf 1022435872735952918) (lf 14832771269) (lf 14832771269)) (node (lf 7584211047) (lf 120956346138646) (lf 7584211047) (lf 7584211047))) (node (node (lf 10403029131) (lf 1116988373152940039) (lf 10403029131) (lf 10403029131)) (node (lf 1450033) (lf 9371954891426951331886) (lf 1450033) (lf 1450033)) (node (lf 51133264076821) (lf 14496325720) (lf 51133264076821) (lf 51133264076821)) (node (lf 16712114405) (lf 104464611000356) (lf 16712114405) (lf 16712114405))) (node (node (lf 810731505810817156) (lf 138552827486294) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1515577) (lf 9371909862027747311674) (lf 1515577) (lf 1515577)) (node (lf 16980386013) (lf 6124985643284297842702) (lf 16980386013) (lf 16980386013)) (node (lf 3383707) (lf 882808887366418492) (lf 3383707) (lf 3383707))) (node (node (lf 6241296397) (lf 837768497341087796) (lf 6241296397) (lf 6241296397)) (node (lf 12685090993) (lf 9372062999808240975958) (lf 12685090993) (lf 12685090993)) (node (lf 131407143297191) (lf 6789149498030877360148) (lf 131407143297191) (lf 131407143297191)) (lf 3350935))) (node (node (node (lf 1335443) (lf 136348368306183) (lf 1335443) (lf 1335443)) (node (lf 15637749925) (lf 1026938369496236076) (lf 15637749925) (lf 15637749925)) (node (lf 52232238784583) (lf 1022438072430329888) (lf 52232238784583) (lf 52232238784583)) (node (lf 16040911023) (lf 114359544709146) (lf 16040911023) (lf 16040911023))) (node (node (lf 113810124972175) (lf 1144013270325116980) (lf 113810124972175) (lf 113810124972175)) (node (lf 434227) (lf 8265069185507607035956) (lf 434227) (lf 434227)) (node (lf 52232641372183) (lf 7231790286609372577804) (lf 52232641372183) (lf 52232641372183)) (node (lf 974935) (lf 103365233573926) (lf 974935) (lf 974935))) (node (node (lf 1253401) (lf 138553767010404) (lf 1253401) (lf 1253401)) (node (lf 1531963) (lf 963883575726997582) (lf 1531963) (lf 1531963)) (node (lf 53332555800609) (lf 6125057700878335901710) (lf 53332555800609) (lf 53332555800609)) (node (lf 3162391) (lf 118760007204926) (lf 3162391) (lf 3162391))) (node (node (lf 855771900802187414) (lf 1144016570537721914) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 55531042021443) (lf 1135039062794436708) (lf 55531042021443) (lf 55531042021443)) (node (lf 108807751456828358694338600) (lf 101165002326036) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3391829))) (node (node (node (lf 1171591) (lf 136350046150776) (lf 1171591) (lf 1171591)) (node (lf 33538393350157) (lf 1117024657037197356) (lf 33538393350157) (lf 33538393350157)) (node (lf 12396716465226540187664) (lf 15235072038) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132506789224625) (lf 8560118000500578123808) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 5435957261) (lf 1080977169327194190) (lf 5435957261) (lf 5435957261)) (node (lf 93091568025198314593337380) (lf 8412724202890844700724) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1108003719927611542) (lf 87970325725196) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 136905641238713) (lf 103365904662576) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 12416393365) (lf 138554572316784) (lf 12416393365) (lf 12416393365)) (node (lf 1548349) (lf 9372062995410194464846) (lf 1548349) (lf 1548349)) (node (lf 123709555343520) (lf 8560145012202737745934) (lf 123709555343520) (lf 123709555343520)) (node (lf 3440941) (lf 127556637229126) (lf 3440941) (lf 3440941))) (node (node (lf 2617548835) (lf 1080981568917209174) (lf 2617548835) (lf 2617548835)) (node (lf 127007486189767) (lf 1022401787203895308) (lf 127007486189767) (lf 127007486189767)) (node (lf 9150666052579048063176) (lf 120956211920916) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3440993))) (node (node (node (lf 1646727) (lf 136347495268357) (lf 1646727) (lf 1646727)) (node (lf 97318524510375) (lf 8264979110216524578862) (lf 97318524510375) (lf 97318524510375)) (node (lf 132506252353737) (lf 15235252284) (lf 132506252353737) (lf 132506252353737)) (node (lf 2007219) (lf 120957017227296) (lf 2007219) (lf 2007219))) (node (node (lf 1543675923) (lf 136347495596039) (lf 1543675923) (lf 1543675923)) (node (lf 134702322458773) (lf 9372026952319524274228) (lf 134702322458773) (lf 134702322458773)) (node (lf 136904298930329) (lf 101164465455116) (lf 136904298930329) (lf 136904298930329)) (node (lf 1139544861982818492) (lf 104465953177656) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 2214813709) (lf 102265185058860) (lf 2214813709) (lf 2214813709)) (node (lf 12819325087) (lf 138554572144724) (lf 12819325087) (lf 12819325087)) (node (lf 134705812644037) (lf 7010438369321756573716) (lf 134705812644037) (lf 134705812644037)) (lf 3424565)) (node (node (lf 1026913085091496068) (lf 138554572521584) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5436416069) (lf 15234875406) (lf 5436416069) (lf 5436416069)) (node (lf 1941675) (lf 747680007824130070) (lf 1941675) (lf 1941675)) (lf 3457387)))) (node (node (node (node (lf 548899) (lf 3539321) (lf 548899) (lf 548899)) (node (lf 3288670245) (lf 1116991671687872556) (lf 3288670245) (lf 3288670245)) (node (lf 14832771213) (lf 1022407285701640218) (lf 14832771213) (lf 14832771213)) (node (lf 8523735143) (lf 6936696432321592819738) (lf 8523735143) (lf 8523735143))) (node (node (lf 11476885643) (lf 138550143148078) (lf 11476885643) (lf 11476885643)) (node (lf 62125695672361) (lf 8855473078959908634670) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762089264516544363790356) (lf 1859678) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16443547829) (lf 127554355527716) (lf 16443547829) (lf 16443547829))) (node (node (lf 98966248267908) (lf 1026943867054456839) (lf 98966248267908) (lf 98966248267908)) (node (lf 8120639529) (lf 1135030263882711098) (lf 8120639529) (lf 8120639529)) (node (lf 69825498701911) (lf 8559955861018387841038) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260681) (lf 114361826410556) (lf 3260681) (lf 3260681))) (node (node (lf 10478164998019837231116) (lf 1026919681690992692) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 855787295642878112) (lf 1135032465456136288) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 8781695141208057757862) (lf 91269397528596) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3260741))) (node (node (node (lf 106501) (lf 95668115922990) (lf 106501) (lf 106501)) (node (lf 1400875) (lf 1080987063388209196) (lf 1400875) (lf 1400875)) (node (lf 52232104501263) (lf 15235022880) (lf 52232104501263) (lf 52232104501263)) (node (lf 9372026984762097385646) (lf 127553684439066) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113811198697611) (lf 1026922978548154426) (lf 113811198697611) (lf 113811198697611)) (node (lf 12148170915) (lf 1026919677798547508) (lf 12148170915) (lf 12148170915)) (node (lf 119311441748167) (lf 6124994649384040972300) (lf 119311441748167) (lf 119311441748167)) (node (lf 17114783975) (lf 7969876236634862157862) (lf 17114783975) (lf 17114783975))) (node (node (lf 5972893719) (lf 1080990363332509798) (lf 5972893719) (lf 5972893719)) (node (lf 94905178124558541550600218) (lf 8265105228598277226574) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12986944728738600517664) (lf 8560036925811680657422) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293463) (lf 108864805060676) (lf 3293463) (lf 3293463))) (node (node (lf 1318945) (lf 1080977170870698062) (lf 1318945) (lf 1318945)) (node (lf 13490495683) (lf 1144052859119059044) (lf 13490495683) (lf 13490495683)) (node (lf 136905372803303) (lf 8117414150532183326740) (lf 136905372803303) (lf 136905372803303)) (lf 3408215))) (node (node (node (lf 139271) (lf 16912728199) (lf 139271) (lf 139271)) (node (lf 90671650296583557193433100) (lf 1144050653250650156) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 16174948559) (lf 1022420481854636088) (lf 16174948559) (lf 16174948559)) (node (lf 1085498367919390896) (lf 846764697184600096) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 9731956877) (lf 138552290615374) (lf 9731956877) (lf 9731956877)) (node (lf 103916265447603) (lf 9371954894725486215220) (lf 103916265447603) (lf 103916265447603)) (node (lf 66526963769431) (lf 6936723446222775697420) (lf 66526963769431) (lf 66526963769431)) (node (lf 1121531563521933496) (lf 107763951239216) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14564139161) (lf 1144046255808168048) (lf 14564139161) (lf 14564139161)) (node (lf 4094074925) (lf 138552827101268) (lf 4094074925) (lf 4094074925)) (node (lf 1876195) (lf 107761669537806) (lf 1876195) (lf 1876195)) (node (lf 3359023) (lf 13959413840) (lf 3359023) (lf 3359023))) (node (node (lf 11476983971) (lf 1035951070201561184) (lf 11476983971) (lf 11476983971)) (node (lf 127008023044291) (lf 1022421578413490188) (lf 127008023044291) (lf 127008023044291)) (node (lf 9150666052579047833768) (lf 6051225692985136201750) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3391845))) (node (node (node (lf 1646725) (lf 16912539692) (lf 1646725) (lf 1646725)) (node (lf 131403519221927) (lf 9371783754641110941742) (lf 131403519221927) (lf 131403519221927)) (node (lf 5839167571) (lf 12751495230) (lf 5839167571) (lf 5839167571)) (node (lf 1859795) (lf 7010510435711887654948) (lf 1859795) (lf 1859795))) (node (node (lf 12013707411) (lf 139646903238740) (lf 12013707411) (lf 12013707411)) (node (lf 9002839869819446395028) (lf 8265069188806141919290) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1117012018962432152) (lf 103363488743436) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 14093884496544902398014) (lf 118759604551736) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 4093861909) (lf 136350046027820) (lf 4093861909) (lf 4093861909)) (node (lf 17114325151) (lf 139654889193556) (lf 17114325151) (lf 17114325151)) (node (lf 9003074085041039229092) (lf 6936669407425293664276) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3424567)) (node (node (lf 1368103) (lf 139654889455742) (lf 1368103) (lf 1368103)) (node (lf 7047094345) (lf 1022408384810631188) (lf 7047094345) (lf 7047094345)) (node (lf 130857723248810) (lf 7674674279463350894614) (lf 130857723248810) (lf 130857723248810)) (lf 3441009)))) (node (node (node (node (lf 1597573) (lf 3359103) (lf 1597573) (lf 1597573)) (node (lf 7046832169) (lf 1080966172666970156) (lf 7046832169) (lf 7046832169)) (node (lf 15906611341) (lf 1022407286104293408) (lf 15906611341) (lf 15906611341)) (node (lf 8523735087) (lf 91269800181786) (lf 8523735087) (lf 8523735087))) (node (node (lf 9731940491) (lf 837768495797583924) (lf 9731940491) (lf 9731940491)) (node (lf 11879702697) (lf 1135039059170557998) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400518164) (lf 6493893502061884063756) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 8121147495) (lf 96768163708966) (lf 8121147495) (lf 8121147495))) (node (node (lf 118207768879251) (lf 138553498271749) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416622761) (lf 8855473085556978401338) (lf 12416622761) (lf 12416622761)) (node (lf 1843297) (lf 82472901722126) (lf 1843297) (lf 1843297)) (node (lf 3162383) (lf 990895278423507004) (lf 3162383) (lf 3162383))) (node (node (lf 88521357582479) (lf 1144013272002838580) (lf 88521357582479) (lf 88521357582479)) (node (lf 104465954111648) (lf 1135039062526001248) (lf 104465954111648) (lf 104465954111648)) (node (lf 62129454243941) (lf 792714904586289172) (lf 62129454243941) (lf 62129454243941)) (lf 3227975))) (node (node (node (lf 1155205) (lf 113260301967438) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 1080989262411497516) (lf 11745452195) (lf 11745452195)) (node (lf 130855844044998) (lf 1022420480512458788) (lf 130855844044998) (lf 130855844044998)) (node (lf 13577312605488510992432) (lf 7010510433512864399392) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7600842263877932630150) (lf 138550947823621) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 837768498751226002) (lf 138550545383476) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 135804250415255) (lf 5903651734897633214476) (lf 135804250415255) (lf 135804250415255)) (node (lf 2039929) (lf 118758396592166) (lf 2039929) (lf 2039929))) (node (node (lf 3825475609) (lf 138553900974085) (lf 3825475609) (lf 3825475609)) (node (lf 103916399648923) (lf 9371954909019137376334) (lf 103916399648923) (lf 103916399648923)) (node (lf 123709890961617) (lf 8560081961807954444302) (lf 123709890961617) (lf 123709890961617)) (node (lf 3490077) (lf 127556503011396) (lf 3490077) (lf 3490077))) (node (node (lf 10805829785) (lf 123155906297940) (lf 10805829785) (lf 10805829785)) (node (lf 1630279) (lf 1135043460975231078) (lf 1630279) (lf 1630279)) (node (lf 136904835915945) (lf 104463537258516) (lf 136904835915945) (lf 136904835915945)) (lf 3178841))) (node (node (node (lf 204817) (lf 95666571690028) (lf 204817) (lf 204817)) (node (lf 90673421238059478307602444) (lf 7896017207143898185774) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 132506252353743) (lf 1022421581634715708) (lf 132506252353743) (lf 132506252353743)) (node (lf 974947) (lf 7305793446681575456800) (lf 974947) (lf 974947))) (node (node (lf 10805715085) (lf 117653516222471) (lf 10805715085) (lf 10805715085)) (node (lf 103915996995733) (lf 1135032462503346228) (lf 103915996995733) (lf 103915996995733)) (node (lf 103972048106303450790821912) (lf 91268860657676) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 1121530463204868280) (lf 118759067680816) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10671579283) (lf 1144050653720461432) (lf 10671579283) (lf 10671579283)) (node (lf 16980091061) (lf 138553498271828) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 972855591146553358) (lf 1876069) (lf 1876069)) (node (lf 3522863) (lf 14496284760) (lf 3522863) (lf 3522863))) (node (node (lf 1351717) (lf 1035953269224816740) (lf 1351717) (lf 1351717)) (node (lf 8486466154191170060422) (lf 1022399588314824718) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1007725) (lf 6125039690877872898070) (lf 1007725) (lf 1007725)) (lf 3359079))) (node (node (node (lf 1384601) (lf 837765197128482862) (lf 1384601) (lf 1384601)) (node (lf 105015105872015) (lf 9150512897748741242926) (lf 105015105872015) (lf 105015105872015)) (node (lf 1728707) (lf 1022435875957178438) (lf 1728707) (lf 1728707)) (node (lf 2007157) (lf 91270471270436) (lf 2007157) (lf 2007157))) (node (node (lf 14161207443) (lf 1026938369496236039) (lf 14161207443) (lf 14161207443)) (node (lf 4228325415) (lf 963872580610719802) (lf 4228325415) (lf 4228325415)) (node (lf 1802450) (lf 107761535320076) (lf 1802450) (lf 1802450)) (node (lf 140204243271870) (lf 7231979464182001549372) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6241624091) (lf 837765198806204462) (lf 6241624091) (lf 6241624091)) (node (lf 140200551768223) (lf 1135032464785047638) (lf 140200551768223) (lf 140200551768223)) (node (lf 1892455) (lf 7969714097152671875092) (lf 1892455) (lf 1892455)) (lf 3227961)) (node (node (lf 96218610196643) (lf 1026916379263352876) (lf 96218610196643) (lf 96218610196643)) (node (lf 14564270279) (lf 846758102060990484) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 103364159832086) (lf 7315693613) (lf 7315693613)) (lf 3391859))))))
set_option maxRecDepth 524288 in
private def p32886 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41ac2705079a0ca418c36c48198f7e1cbe40c872ea0ef13bc042506382a6418a3ffc81d0ffe199a834d0690e651cae40d872a8e4f1da43e48726a0eb03bc08e507382960492838c471010941be1b58a748eef20443bb506d8d12200640888010ccd1db640e876c8f8320243e0471f90321c7a835c7c120d320243a050678fca1e2a38ec81b0e3941960aa906381ca0212830c4090da9417e0738084a0bb1eb424c505b9f021dd282bd0570e2941663e0905790121e9a82ac38f0ca524d6027828c8e8b20243a24933926624d4042505381ba0212828c1570109413e15482a7010941363148288a09711e41d483daa09319cc27f50478d6e411631586fe8fa31b8c1b387d0a04f409c37f47b990221ee23d2c7d30f49410e0ab8231208303a4042503f8f221e3281ec7790fcb1fec3f24fe78dc60d9c7f3503b8a0e19cc3824f9f86b63e7a81cc3c119053fa62aa8fe8a06f1a9430b86f2a06b036c05e50338cee1412818c3c10b053eae7d58344a05f180c374502d88ae110a7b6c40701093da67b48f6c9f3f1bac376866f1f3d1c5e38b80649ed309141238f688eff20243bf47838f921e0a1bdc37b0e0540ae2c685d4a053181432850278cea0d12812c6110de51fbe31486568bd31fbc2f450238c4a1bf2810c66d09fd407e35c86fca03b123c796501b84820db41a45019848217da80bc0b9088940560b48fa920291be637086f8a02b091c0b4834aa02701f404081cca023187437c500f8c4a1c0a3e8c6a90ded1c2e38587d09faf01947eb831ca01b03ec096500b9d860c0c70844f589a612ca278c4f1010213d2804c6b9099b0dc438041ff83fe0a32263c4cd0ce6131a37ac61f0dc21aa41b586f4a00f1b8435286170de9161e2aa8586a00b156431683d90d76166a801c229044615da800c59f0b093ffe3f188249ffb156c2ae80349ff70dbc1a64ff98d4e146c3794ff78a263fd630586ec8fe73dbc3f947578bfa3fac31f875710421fca7f9c6111fe31b8437a47ed9cba36fc0c08cfa8f0f0764105475f817209041bc82888eb3090414447078aaa17a43f687070eb21f84411826d0b0e10dc37d47098aaa1e1c3c587070e121d643f087ef04da161c21a85e88e1b1c343af4fef8eb61f8e40887e29fdb08f41354feb84720a541354fe98782161a7edc6fb1fb609aa7f3c2b306653f9611e82b306753f8e23b84b08de71b843794fe1889218f27efc479099d3f763fd875c9fb71d743fd88269fb3080c31782069faf1e0438bc7f10e2d3f561d283dc9fa7010c11181d103e10bc6178866f05f5140623c850081ef03e407b867c9fa30ad41a24fcf848617da7e6c0410d22045a7e5c6750cf613127e0c041029e0212733c58d08023f02730c1d103dd397e72f8e6707ce398272fc3ed07e6397a7e4c27d0686075c1244fc787f60ff42104fc58c5a17da7e0c0531f811d8e02982270109043e07a810e801f03d40a7810e8003085c00780010496078c3b182989f8701f403d80691f83081c01983de9f7f015420080849f7b39cc31d8e6a9f77040c01f81109f73156435b867c9f6f0cf40b540a1807e02823b1c7630e87206c3a14fb380a63eca7dac22300a60744103427384e63ec27d9c207003a02127d8c053044a0822002c011000a000403283c30e221e6e40c879a9f5f1ac47d14fad88ca02127d1c63306ea1bfa7d0c6070d261ba27cac329065602125c1c40b010917762ee85e10cce2d9e1998b1f900220443c44a9781e60452523c07909e5279e23b84d309611c3e4f38bbd0dc21c3c1b186a916ce2e0c28b86f710461c1c3c3836f163e0acc1b98a97148e08f41aa833296cf2ef44f38b670e1d2ea631a844696cf11e41b1836f06e62c7c54b861f047a3dac5a1c15b0a0d24e60af81630069207e41087848e1f279c5de8939126e1c3c0ad815f02c6059458f8b43103e2d9c28b8b8317522a5c7c4c3690c3e08f47b5c6e105661aa419d8f830de92ea605c8635088a111c1e980350aba08fc20a85f696cf1c3c0b28b1f02b61b8415986a906ce1bdc41187070f0e3e2419a481f9ed6207a5a1c70f168614445dd4b43968614640b28b1f103f2d9c28583671e611ed67c585348e1f3e8c5d4870f0f6a207c2838fa10dc211d423c8b6717061a9c26986f30966187430f811916862a5c05c81b497533eb458f8bbb0f5a1dac7d78a4706aa14447ca835f15c62d9c158868b02160b4416a830f03be07845d485570c0e15f41d6849d093e11dc26884d917062ee435a86d89f5f2eec40587ad0ed619fc34686950d262ee45718ba916ce1a7426c83530562042c361849f0ac20b527d6cbbb06b60d241a385ef1f5719bc3744fa98cf6141a7d3c34d1f4b091412385d18ba2141a7d1c50b16cd3e8628b8f7717053df62a986890bfe3df27cfc5ef06893e7615a82f89f3706bc13c81ac9f33155c2ba46ef8bde1bba7cbc1df051e09627cac60b0dde3e4e33685049f230d5c0f0810b1b0d3e3e19182f49f1b101436a4f8b9ede1f2a7c4c355148d3e1e1dc80349f0b11e427f4f8390463e0640e87869eff0ac41994f7d83c215aa7bdc4070bad3de60b28f7788f2141a7bac6e10c3e08e437a85e9104620743f64f7386ee1c0a7b8c3a507f61a3c1de4f6f9042207a7b6c5050cf60d2a7b5c51709fe11e45c14f698a0a174623f84810069173e2e780830ba1) (ReplayFast.packedGroup 6 0x1448395035809e40d2843c559210d432e22b8dc2a13f181484f504b80aa412a864c63306f51e1e02987869fb3014c7ec50c781c20282801c55720053f5602a8fd48ebf18d43af500d80a240327fcc61d1ff139861118e609f93025c7e4400f8082003a733c2291ccd043e020810ea17f023c050420380a6080a102c0530409081e02982068417014c10543df80aa0f7a1f1c05507c50f7602a83dc87b701541ed43e180aa0f82104c053041107be02181ee83bb15740ee43ab8ab60eaa08ac041022904460208110817f013c05f459b8ab2166a54bc041152d049e028812682530144094412d80a204b2095c0510255030602780c08177013c05d40bd809e02f2089c041022504960288124822f010408b45778aae15da2bdc5570af516662ac85988b2f15642cb45958ab216522c9c5590b2507b602181ec83eb010c0fa41f1808607c20f9c04303e50ef602283bc8af3155c2bc457d8aae15f2841c60121053dc60228f70849f093c1258cd49bab02ec04a85f687530f7c2ad83a90cf932d665a8d6902ea3752082c67d020a42fa862c5f5048e091433e90c388f611f401a50c19cb23c5c2998f1ca17f17d404c8ffca17b185c2c250bb8cd619c436a50b9809e014c14350b79372146c4e950b58d1e170436a50b38bfe078412c46df8dbe42c602a84c6a15f154c2aa8baaa15b35441328eb49f1b3e3428c851716753e3659e851b16f515d63478f8d0ae942ae71190a982de3392853cdaf02da389a852c6b5099219b436c50a38c3e185c54c46df8d6a131c26483a907b91b7636e86690dbd42861ff8405075541de27690769b8f052c0a486d89b87189c2224d159b8e34542188dc2a13f189c22b8656a13b0c8c178508984760d9c7f3878d0f22422284cc5550c361ab484c509b838e0e7a84cc1fb0b09425e33684b90db142567f7826aa127154c3ea876b0aca0b3c2ce830f0dad39fe2ac8e7ea1231ac438347518ff61d42847ce8b1b760b24775508b82ea30527d9c6270ca53dfe11e8f7e9dff360c0ba8cce9cff16dc35990869c37386c6c7816d1c7939de147826a9ceb333c0ba8e189c2f07847454dd78c4e117c32b4cd18b6e330e31186528fb73c1c2b08efe8f0b0bec66581751c2d0bee0b681811985019e25b867c803f007c2db89410b3a0114841892f00e601c4020803f008601d403b8e7500ce18a443a82a31f5e195c4b3908b0f0a22ac348832305f60bdc7d98359070e19d414588c10db20d9c2a28e771b12334474181cd02ea0c0c0cd819f1bad1e1630b86a50dc217fc2a986890aca1f543ec87db104220443fd87850fbe1d3c3b88e7f0b0a07dc1428237048223041588351211d422e4a08faf12ce185c35286e100e601c4020804300ea01dc84581e111561a4419182f105ee3ecc1a783590cea0a1414588c10db208dc7f383670a8a1e3449081cd0f2202e441588d70a321bea847c33904ba05d416a508d8dc608f41b28332a1170e2c0208043070e0bc443a81e11155422641590069ceb007c2db89410b3a0114841892f0aa6019c31488750bfe0a8c7d789670d4a185c73a88ab0d1207842b287d50fb620843fd87850fbe1dc42c281f71cfe0e741cf8285069e0c3c12082cf0566230273fc36d118239e611d83511fcd39d6191839f06e6214a6cac2cf1b0b1f6c3fd877080cf361403a8067003e16dc00e8205112a250402181fb1cfd364e3ec88110e9d361600f85b71282225430d859d008a420c49785530082010c6c988ab0d220c8c17882f7069e0d6415686ad03f621d4460858504721b8c1b28d849b270114841892f03c221d26c2d06706652c7e2f98656921f3f743c5475d963e199a00fc01f0086311400f8045210624bc63d856119311c1e31286fe803f243c3348067003a01d43ae8921003e250431190870ca60a8c101401f8cd2007c8118966803f1a444558045210624bc038807500e601dc2bf8fb30032019c00f80431cf622546c2865108be1c1a6c2c89500e201d403980770afe3ecc00c8067003e010c313870791ae0f7405f8875047217fc0f087068ebb243c34888ab11e619fc3348045210624bc033801d00ea39ec101908712821d744294d2f83c239d23aec75d12ce2d9e31283770dfd1d7673d889503f6019c03a801d04060abc37086a90c3e0dac5b383090ef21dec3fd87910eba20ac69786f30ca6146431388d696cf0104021804516ce39e41648d9296cf154c02080431b2a39dc6c2836f058e122c4608667047a2d9a6cac56105923652843c6230b29243e48789670d62189436b865307121bfa697c617051e39ec44a887506d607ec11c826a921f243c46b862708ae1942487cd2f0a32146c490890f210b1ad427286d49a5f34bc73dc6290546194a697c045210624bc033801d00ea21d469789410d66188c10185949a5f17fc00c842b00ce01c405f8895003a01d42bf82051a5e01dc00f842b00ce15fc1ee86a504721874370803f00860dac0fd87071fb6092c1268cd69a5f01d4033801d0afe081403b801f08560f7435285ff112a08e400c8071017e18743708043069e0dac0fd87070e1207847f388ab06b22302383c6a50c3a1b841b581fb1a5e39ec21a8706a107155c34785c10ae942063fd87da814f011c053507f8c2e160a38ac8090e2a019282bd05700c941f60a48084a0f712f40d9506b837a)) (q (ReplayFast.packedGroup 6 0x485611986dca42710041f052118c621112518c63306fe1c0a515c5eb084d289e51584d909ae289a515ca2b09a628c2907c4af1c1948360aa84f8a41718ec7b35209810601ec23952078b3e0eca902c0fb20e5480e8e5811109f61a4407b520187da1c521cbc31f072d47fe21e80bea3fb1f943fe51fb8ae20ef28fcc1010cf947de0ea81f0a3eb088c10151f3897a04a28f8c4a109e547be07a8110a3db1b4c19651eb874a3dfc2d983bca3d3023406b80bc8cbf197c33191e79fe23e0c19951e5845607c28f1c22d03dd3db60228f6ca3c311e426451df8f5e20328eec7c90d89476e38d880aa3b3031c0628e44a3af022c05351d581a6032469351d3a18613228e8c6a5200e3ffc3fd51cf8cea19ec2644f7f87f63dfa8e6c7c9104914e637c8f8b0a71472e0a88116a3930554279807d0399471e2a99112a38b134c08584770931470e0a3812aa383036406051bf8e561cc28dec61f0df546ee34a835d056a1ba42f7834aa3730abc8dbc10b05a146d6157916ea367086c38b51b1868e0d2433a91af8be61bfa8d6c69d0ded2db626b84d316d946ae07d8126a35317cc1a6512b89a244aa8d3c10b032d207630f881ca34b18b435d83d90b25468e0f086890ac946861578800a33f1a54374515186e20d6c8a791510dd1467607281cca3371a541af86e8859f078416750c5856a43147e85199867e19f28cbc7af1045402e8058efaa32b13948c1514d8e021c0c33a914ca3271aec33e519188aa44de3169136a31f18248c6c6971f3116663478598a317167484c47b78f5e1eda8c4c6b10e01461e1b883590e0617cc7e851858d6645ea8b2c36d22c9460e35a917aa3031aa43518bc6a2ff1ac48bd517d89aa12ca8bdc69106461b628bcc5f3226945de0a28124a2eb0ad41a551739ffe42628b8c6ad03f6426481ed03d061145be2aa86ad100145b615a8346a2d70bf44004fdb8c423f6a8b4c2470691459e2ce8594a2cb090489a5163810601fc27d516183ee166a27ac47709e93e3e3488f8ea2bf0acc19a515d829604aa8adc0df084945663b98666a2af089c104515580f601fc0e651538b3a15da8a8c5eb0bde409a8a7c6690cde1bfc8a6c5f30689452e15a82f4a293051c09251478c120ef28a2c23b066d450e31a85f6a2831a9c26986f71f1614da82bc2b50cf9113e82b844ea27f0244050513d82a6021289dc455227314342a645998d66166289bc3d9087d44d61ac8fd0a26716cc36a51318d6e18ac37e50fb86da43ea897c3230dad44b63c887a6a257167436a51238b3a0efc2c945998b66164c2cc85eb0c5e400c8918202a253134436151278c5e164a892c1d503d9448e0e88576a2430e941ed50ed8a2643b288fc4ed0b7a1b5288ec22904051e3e1d8878f00c9446e30386930dcd446640d86c3222f1f4c40545758b8e15d288ac60907763e62889c7ff104543c630390f0a223024c05d510f81f644360a48124a21711842a7510980620f72883c15709f544160e58f94a20708d42e951018d02168436250ff85120a2c11f8206a1fb053c08950fb84820d1287cce731cda1b0472847698e321da414d50f78a26153287ac2210426203a879c72f0e2143c63498f98a0ff1ad403f84eb0dba41fc36c50ef8d26181c28786e6a1db182c3735035812640d2875c093017943a607d816aa1cf115421f50e58d621bf2871c2a1053e0212870c37521bf18cc38150dd8c16144437350db8d723e8a86cc60b0dd1435e318901ea1ab135c7af50d381ce0732868c50d09fd433e34686d6a19b08cc2e950bd8062049284bc0fb0249424e34184d90d850a7638c8769053911f626384c508fa049283fc68f0ba541d611e833aa0c708ac0f650318466175a7f5c6b11ed53f9606d80c09fb708e42f44fb79df61b047af4f7f874a0f7a7b5c6310df9375626a86c290431a2484947098c421c2240ec6e11fb51d5e0278dd48bbf0a543ab45dd8bbe17722bac5570ae9206e355903090230d9c7b5480f8aaa42f2404c673212d0bee0c182fa900f1b8c7bf4805809241d23fdc55520fd1fe611890628fe318547f541ff847e07fa3f5c3651fc91f7e0478fb6866f1b8c19b45638aa6158a2c1c5550b05079601d81e483c700ec0f143b3807a0eca1d8c03d07610ed601e83b4813b00dc04e411d80920472086c0390219029602380a48153011c05441fd809607f21e2c04d07890f1e02683c6878701341e143c9809a0f2237bc6e10ded16162aa85848e9b20743a6473b903a1cea3d7c81d0f5d1f5e40e87d68e37208438d47d390421f7a3cbc7f10f2d1d9e3f887668e4b1fc439247a98fe21ea23d0c7f10f411e7e40487ea8f2b20243ca473390121cca3c8c8090f3d1dee3c8877a8ee71e443b947558f221d523dec7d30f791ece3e987b28e7f1f4c39f45e98ff617a23ecc7fb0ff11f26408880e8edf20443b747b190221ec23ccc8110fb11e3e3c787988f8b1e3c3e247ab8f1e1eaa3d1c78f0f451da63e487688e8f1f243a3479390361e4a333c8070ccd200e40286668ffb200c333471b8ffa199a032c71b00c91c6638c80648e271c4c03247118e2201923c6c78d0f2220ac37d50018c1e155480050118dc24042199c6e306650cee371833a866b1b8c19a43398dc60ce237dc6e10df515962a985648ad3154c2b445678aa6159a2b5c5530ad542862ad90a0a0e7) (ReplayFast.packedGroup 6 0x3a4239405b8c221a747f840078092001c68f40598bd617bc1444057829647ca003c057009a356c02d84bd1ac216441778d19000e355c7b883a50f3e1a5c2b785731acd001e1778d190b2201346ad805b097a35846b284a100ae012c69c8491105a001c4508059076a157c7e98d330ac20b246b38d490d9e1d2202cc0510a52149c6968d5d028e039c0428763044635241648d32800f1244005800700b20174160810d0e5a1e5c1d842ef8b2201346ad805b097a358402b804b1a722a5c17782eb0d221a5c6998d490f3e355c4178d67045240aa417c6c10ac224aa3cfc3a5077916460268d5b00b612f46b08d650942015c0258d3901060f4420083fd07f63ed41038d671aba355c699802f0a4e15841da84911a322a5c91286970a9e245a1dac00b00b2017426e83b50b1f1e5c3e1405b80ae012c69c804d1ab6399c6b3805b1ac21644040808307f604ac0948d57005e03ec07982071a4a34642c7849111de237c26b88e5038e05b4696459180b635840268d5b009634e47338d670b2204a40a38145029234646a486dd0d8223bc4848491091e134c6ab8d63123a103c2a7459180ae01346ad8031005e03cc1ef8d190b1e15cc34b83bd1aae124447788e70d8215846a482e91a6515ce02b804b1a721d246a486c111de229c24882c91aae34cc2b983bc8b1f01346ad804b1a72163c33486911ee21a3c95d8d571a6612442b088e680b701346ad804b1a72399c6b3805702960ffc09484f701e61a447b886d10d1e34646ab8d491fa634cc16485611145015e0258d39009a356c5f78057029612f41ff8129006248cc2c883de80af012c69c805b044e08a436e8d491ac2359c360822517de01346ad80571a5a20bc6a881470f3e130c9198d650e0204944b081c706ce0dac48e88bb111e14643af88d08f3f012c69c805b044e08a436e8d491ac2359c36088ef00ae34b40a3812b1212071c26988fa80b72fbc0268d5b009634e402b8d2d028e1e7c6a4805b025200bc9198591040d016e0258d39028e01346ad8bef0986016c91981d9024a081c0cc92bf1a4a1d241c882db1a9a05dc68c482f828e0684095812501fa016a3cfc0571a5a051c0258d39009a356c5f7879f105e130c91981c3024920be0948fc30b2248ca3cfc0571a5a051c0258d39009a356c5f7879f040e00bc0ec805b02511e7e6b0804b1a7201346ad805117de16342c892bf1ace48cc3608129105e0f44042405b8982130c33e4057836e012c69c804d1ab62fbc02d84c1098619f491981d900ae081c105807f044a089c0928373073d015e0268d5b17de130c260867d0942358495e804b1a72163495f8d6700ae1b046a4874905ae0b6c6a681831a31015e02b805900ba41aa2bfc7c10b5d016e6b0804b1a7201346ad88ff0afe16342c892bf00b6359a2d7c7410379016e5f79233257a012c69c804d1ab6015c02c805d00b64b146a486c111de04a404081451a3206f424887411aae1e7c1d285af0abe0ef2962c1490e9204a415c80ff0cf923fe6b0804b1a7201346ad8f7f1aae4b147da8e671a6615ec6b3856111ce23fc26a892aa58b399c96281490db94b160948e67005e1b74961c227040d23ee6b0804b1a7201346ad88fb11ca135448e92bf1efe355c2488d19258303cc0a28128a57f16342c886d4a57b14a46b24ecd83a207b274dc2691d353ab675682631d994aee0f88fd3045e165295cc2bb048a0d1295bc14d02254ad62cd911d0b254ace2be822f1f314ac60928f7902514abe30483b90af94ab60b49168a557054408752498d024922939c6b124e54aa607380e9073933d667a8e89049a3b328adc0e722b53e2e302846d01be109a1dbc60508ce0edc212453789b21a747c58536a54f036488852a58c9a191c2fb52a380a2013c0da52a186de4a7e0b28fa91f4d4a7628685029f4f05947d3529b86e2403a94cc659072a1b7294bcf95010a173436e52958d523fc2949c457226d4a4611681f4a51f1aec862528d8c4616dc328528b8c4a49ca8cfc35d233d196e82786598cb617ac32c52898c0a11a4328481b8aaa206a943c68d205d4a1635c8700a50700bc10152818d1a437288cc6130aaa169488c527f80f2049293ec371231149ee23c84c4a4f30f6435d84c4a4ef16ac361527582ca0d1a7e2c5591f8949ce1b886fea4e340fc4158ff0a4df056c7bb526da48e1592935d2470d8549a63b6880c8bcb3fc42f28332a4cf1dbc3e4880105a2121c36352658f921fda931c1c109ce153a930c625203d442e0e2910aa4bf08bc0fa525d855e1c6a92dc77702320c2a92cc35f0dd5495e11d8332a4ab182c8cd525388aa1082928c67321a1493e33a82f2a4970ad4925524d82ce492e7ce82f3029e04428eed1dd104949262d58562a48f1f5c40652458fb218fa7c5cf8b0de5490e0ad833aa48311e433e4a6d86ce29b291fc70f173548f62e6801f010948ee07385450399474e36686c90cf9047e0178029023e474a91cc0f7244948de1ef8fc507b548d6094923381fe03f433e5231811a035c050522f87861ca63d18728a45b1244915c0ef021948a62f58424a44f107c2fb5225829a04423a4c149044e0cb21e4c58103fa0f243d18748a44700dc06787108c9314441b046438c92190c2fb52218d2e15f290fc7a30e7148762998f5ea43701fc27c521980f213e290bc0e308e5))) (q (q (ReplayFast.packedGroup 6 0x1a3c2bb506b81b641ac2fb533b8a4e10cc22653398442050c38a43b1a5fe0442005c00b07614cde07090bea66b036c88853258be6111a177c2ef07b24c92999c37305054cc601383bca61705449858110a65f1ad4267532d81ba02fa5c1c23317054cae04b85f6a65303a4119864f05554c9e2c4843b07b94c963279030a6470adc01a5321806607ba8fac1d123e94c6e31392198c0a17da8a3c5d121ab059c01a505f828e417a82dc2b3061a416c199458f8b1e0ec21bfc63306fe1bfa3abc605219609c406d8756a08b1a34876501d8cda19cc36c4809898e1ad440484c49f8f156c2ac86770ce213147d3c3fd07b916be06285ae851701f490c4283851617cc14146ef9fa21a5437747058e0a07fc4ed4f51856a0d647c74f45890213fa782d147084d3ab67fe8f71074a19f415d80348e0b142c3824e0b81b243aa68ac14d022247bc07c85048e0b07fc4e3453b81be42fa0ffc53b03fd09ee33d8fa683ff14240e38b5f09fe19dc339866d247211fc240867b1f0a2dec98d8923124206fc0e185031f4e056c0cd819902c62c5c01a8ead0e0a02143578d15173e07fc7058ba704f646248228b3d17462e7426a86832231382e1b38d5f1f1a382c2224d158e0e34545d383671abf40746de41ff973e11cc13d8ba71c1618440ff8d5e9c17183431a8d5f951a08f44084d158e0e432c7c68ba68e0b19b40e38b7b0e0a102c23383fd263a44545cf8ba3172e16ac26a8e0b1eba12bc7a24705810619cc0e38b7b124606fc0e185090e0a3f1c210844107763db459e8b97263a1a1c5d184d50d4234547c68ba7208a1c1c5ce9119173d34566af8f5108623d0a382c5090bd61c1422280a1174e2cf42118f8d07f634540c7848f1a0914ee0e381bf0386142428588f311ea4c6c7c28b5709fe19b433d86730cee120423f92390a063e9c0b180350a763ab62798409080a0284211453b833619cc33d866d0a1623d447981bf038614ec599827b16ee145c782931d1d5a02147df8fb788161102782cb770a2e43545b9453b8a16142428a853b263a2dcc26b8dcb1eba064478d83911f6d14ee28a8b070ce619ec33688f511e606fc0e18ead010a3db429d840b16ee10842f587049d5b2c1c1198235045e08a417b81dd157e08fc1a98a8706c23ab4782453b8d4e1b8423a88f5037e070c041853b16de1814233842107763db45b1931d0aa62dcc3408ff9104a4c7e15988008a77187435381b7204a112c41388290fca1c2c29d84d716e64c742ce85bd10362da298ec6730cda1b5298dc19d0a054b9e1f783a3085e4b9a98cc7170f86138298bc4411efe18b422253158c0215da989c3db259e0f7a8fcc10323f14c463048576a5e70e8c979451d8a461472987c3f30e2d4c3601e83ef0e2d4c2e011801b02a21024042530987fe0212983c62f0bed4b1e04592c6a60b1b2c36880f6a60715040aa84faa60315c42ea52ff805202822c7c58f09b947b60ab91eca5fb16341035069921241a40de52fb88020f7a97cc1570da6103427b52f781be028297ac40509e54bce1f483c2a5e308d404251ab833246aa977c0890186029a976c5c10c02194a975c3ff07b54ba607d8128a5cf12bc1e152e5845e3efa42dc85b10b20212971c6310e054b86204854509f14b7e07a8a46a403013490052dd8036008c04252db803200840424fcd9f9a0442174c0f702210b6617482d90cf94b661f4842f08994b5e03c807d09f54b563ff87e10b0d3f367e680f6a5a71ad435983de85d701341d1878e85b7044c16d82eb0cf94b462309076a59f18b42ca52cd85ca003a965c0910bed4b2621980a6a3f7101c8fd4ecd84463b32963c431014d4b160d49110a57f00fc06f8084a57b0f9c1d183c307621e4c3ce427b8c621c12138c27104f617da95dc4a9023947ce126809c84bf01fc040858d0bad095e12b85e104bd479601680be948f054408841e580fa291a0e7c20f039e0792417c0d1105d41ae04a8271017d2e0e0748b82994f0bac45142fb85f6329c0b88cac97ab2f540c38171179d32562b287d70fc132366468529192930f60498ffc97f32fd461e8c5705962fe2830c5570ab22b7656c8add0b4a2b6a815c0d7011a02ea5eacc1902de2f52645c7170d821e0418e4c438aae15748f24bfd82a213ea572c14501e604424b0c96115c92fd66218bfd058a2fd2621c2c7059230fa616c03d0076310a615cc2b030605c45f84c2b97fa05b460c4c0198022f540c08bfc9803060c64548d18ce219dc26285f1087e2fcc6158c29185a23446008c309f870b9c3964d338cd61ba2692c08d017d322e0c38bcc984f1cd408e4c118c9e440a600c42f094a2cba5ecc14d022d2e6e08e881909b92bae07a811492c3167c575492b81861c5a48ec71f01491cb62ab855d0e59245e48b8b930b562e6a48bc5a10b4a2e52484c13302390a76068829c91ff19c433b84c891f7326464886c118b523be057844491cf15642ae820691cb155c2ae822f03e1237e63d8491192123466138491185922ee2ab855b0779229e6488c870a6630da451c14f022d22862ab855900de01b42e9488f911e2f640c08c00911f06140c48bcc905f1c542d7482d8b9619423cbc6710cd6102c83047638a3626d23a4c16302be3ff2396c22d03e116466408c8b095230422b9c5570ab20ed6040807f0ba50bbe205864f00bb) (ReplayFast.packedGroup 6 0xa5431f42c38b5617ec34e8683104e20949f090810f92159416186c4a7c316ac2a9869d0dc21a0c413882521021f249f08800a89f180c376544d903e1f52a25c5b10ca551261518282a88f02e40d954458c023e62a21cd250361510626a8f2ea87f4e7ca1ec3b90755161e30b8586a877458c2644b938b562e4a9c6c5091f09448e35084d508ee1ee43e484b122463752632c68308ee13543508c651001400e0f69003271950e611282aaa86f1f643fe54359e3a3c9c3608eeaa867059428054318d7219f2a17c2dd0cf950b6021804105f14df60a2937ca85702e4141540d90020acca06542982ca4e0aa13c1fb0b0d508e37094228cc71b8c7c08662a84b187c7f847638ec6272a53ec61f14f950863c49420a847197c3338801207e508641285e48cbf179c32f51018b42440488b880e816702cc04c541f836606bc04980be94fb187453e50198c524062a0ecf1d1e2212446dd541b8112030c04e5419880a13eaa0bc401098d505626484c708f60f723abc757213d504e0b481671ff94f4e99593d2a8233be44518dcea81f39bc6e781811a11395672a8ad4a81b3954554503b86fa059481d540b868217da331c6630ffd50262d88654a80f1adc843540588ae10928a9c1df0d26454aa01d0f3023932fe0c68cbea8034e7c95a53c9a6a210349e4525d8d4649729ffc5fd04b14ff635091db1ba94fee35c837ea7f30114021857ca2fb11dc8be53f783ee421a7cbc6010caa3e5c2bb53f589aa4fce6ea93f1a7ca12528d0c427234210a298cc3f926314fbe0b2929ca78b11dc9e246638bce198c19951e18d6a47829f6c68f27114fae1fb8714a7d3042c45753e78c6a11129f2c59d075a3e629f1c6b30b254f86361848524914f7e02980550b35499e35182af24cd4f760fd87f0a7b7183c2d2869f0b094f663048f98893b00e401e849ca7af07dc2ef53c58aaa4f129eac0f702294f4e8fc816aa7a31ecc401522180660ee49c44dd58d0637526d5c6831b55477e91083ad23bd4f3e3d392d8a79b115431a843ea3bf1a0c2bb82f70b3a041c8ef4dd58d4237529e5c081279301fc2ec51dfa3be126a9e3cae5035d4f1635588009fdf09ac7f78584a787046426751679fba1f64135863f03ee459a9e0c62b0d6e1652933c68324cd4efe10081dca77b00b4018816aa2fb1a848be51a188ca0ef272ac6a32341388635d90869b3348c40d84ce19b3238840ba8ce099e736dc67981811ca94eee0c6818f1ca94ee60a791eea76f115422253b59f4a3ea41a54f878d2e3e1a9d9cbaf0b422eea9d8c5ab177d40ee1a685f320754ebe3398506a75b27ac0fd898a883b10742fb53ab8bd610829d4c40507794e9e3059252a74b1acc2ca4f878c123e647c38576a7474b2c863531180ca1eac2264e258d1e16cc9884dab8d4213543634ceb9b5638940ba8ceaa7430544089539f80aa0f5c01a539d810613da9cdc0e3217d4e662cf8bc2a1d70a14141863521d54de69bc84fea72f42fc21353958b4a2eb29c9c051009e06ca8efd1df0d854e462208405033615229c7c67b067e14127e5cfcb20e6133a9c6c5d70aed4ace95985d71f31400e9c48083080e07b42bb4f7ba00615dc7bd857ca7173e947d4834c8f7b1abc2aa83c125aa200c18387bd09693e1e0f48f86a71315f495981eca70f1f942c353858c0a189c865843f24621e7c21250178c6a405a9c1c24106f20d328f1c2b5270603d47ce91e305e94e0e15a924b03de01fc116811105e94e0611e82b30ef307ec184826b1fba1de2927ce8f04aa33ea0a4c669249d049e0a48126a6ff09047e840af815e11029bec0f3024d4dee23f84fea6f319dc2fb4fad88d63eb28eec5ab23ba016a84ac1fb212a4db29bbc6b10dfd40f60fd903d26eb168484c53738d1216ac9b3537188f243429b7c5eb0cd21bfa923c5ff0d1216ac9b39247234532562fd859f192a4db2838c46f20e14db62cf9098a6d7071c1b9839ca4af0ac41a89256a6d30c3c1cc5367862a1a8c36252d58aaa4b5291ec5cb2479163e1f8858e85d70f9c17542db829e0b6a1e4c3ed079144663559118a283145c8a043a980aa0ea2938c6a924e14d9603c91eea6770fd499d533987f24ce2177c3fd05dd047e039811ea2ef03cc8bb465f8bc6197a83fc08120fd177e30a85dea6b70acc9ad53638c224a5299fc3eb267d417e028905ea58f032496351f3819a47ca964c0c925914aee09b92baa477053491d522d826e48b28f5c40723d5447e359911ea2031a7c8805301845e4c02993c401264d1bbe1ae86eea5c3055497051ed846a47b297ec22925f949262fd92489037186440d5361845607ba8ecc0c923b1475606a91d4a1eb1a9487a480f8d4a203a402c13110091fee35287fa8fd71b8c3f5491d818e0a6c3b0c91d0ec14d0e06b9342a6bf05348f74007808e001a3cfc3fb0f3d349606b8d24a6bb101445d512187f644827eac3fb1fa939860218e60a4e30d9c9388fe6a6b708ec1b38332a6470ae499153598d62408a9abc5c322294d5634990dca04f0dc481353538bb617848f35351881a13ea9a7c6730a094d365928365153d41461189050a69708cc2ec53498ffe1dd41845345829e4d129a3c40909ed4c062039300a68b329c1745343811a47a431a80baa68306949a0863522214d060d290eaa67f129421783c2a31b07b48c681eea67b)) (q (ReplayFast.packedGroup 6 0xd8c5378aa9207a0c541578b1327ee0c222f1ca7d0c061bc405983811cf616748cd86e10d460d8c72a8ff10bc62abc58493fd05662692584cac1291e2c22568d0210dcd2abe0598363200e2abc589948f15a12abe05983630d463fc430e89a528c2523c5574e5594fa180c8cd8683104a208c3e48f8126ce52345544a7d8166395453e80b306c62c5c5cf805b10463e04a448a3894fb02cc53e8e5586de276a53eca7d1f2218143518b17151a39545cb82b3047a187ca1291e715aa2044412869724de05dc6ea8b7a94fb1bc435180b30d063e4453e8380a0070c54168c10b06a60b427d5c23d05661a8c341847710021e243f5833302fe05dc82e4a7d9f5611d453e4fab8dc23eaca128a8c9f57154c412880105662c5a53ec50706c6056c0d490cb14fa3fc44118f81151a1fac58b4f9181660dcc4ed4e55a91e2c5a6c3c6270ead31c69d78f6a97ff188ca254b9581660d8c4ec93e113a92a2e4128c8f1001205e34b880a84f7188c89140b3a70e02cc8a8827b06b22b5418a8683055e0d3c08582d10ee6205c6d5928516f5248618a91b884f74e1c05991b1270e05949c380b322a2276a059c92104f62b5c1578315270e02cc1ad86831476518c085835717fe0b445fd876b24ba11dc5be8f7913b928de03c82aa93fb0ad49264921816609ec49049238b2e131c35e4921a70e0d6c7d0938712420d6ca318b95270e4ae40f98923146e29844fe9247151528de351836b284a0b0c5678a3714692e569c3835b1242406c0b2949a946f042c1ab8db092472b4c51b8f91172924861ad92b90c0640bc7d08fab0cde07cc1238241068e2bac490836b1e123a3c6df82cb1422493c12590c71da1248653089fd1516042c6c3427ba70e467c059416787a60eaa059c921270e182405981650a0e19b49fc892304f502ce0b3834f016631c4a418ba682cf02cc6388ba7270e39549c38167022a528ca528ad49cab05947d4834682cf0af40b3834681674e1c4909019048231c42ab86bf0c1217dc317900313b60594a14866f057a0aec9c793891caa106c05950038aae090430485f70c5e4ae4956901b21f6059c3378e558c124fe4801922100da00d2638d38706b23f442f791651242462ca208ba6924324845d3949f270e3954638949a9cab4e1ca4b834f12422e9ca4f8e551ef2520aa4bc921174e527ca4b94a1293552960858dbea9470dac4c254a1a70e31c60b28f7718e1525ea4b8e54a93f4e1c80c949b02ca3ea4a14549d82a6073280cc2a32031526e4ec89d512e6491c4ca4921a70e0d6415a834702ca27744909441a70e4594546836b288124869c383591241520e3518683130a50944128ad5062a0abca41549989f6132a8c5d3871ef227749c383590d2e0ad41a381670aae464c7bc92ad0d461a5c9fc8985284a209c3f28923173a462c7c34e55a93231c637086a30d062a341b5942518e220945bd84771ca952669c38359056a0d1c0b286bf09e24e144c2876306d63cb426a8b7aa0331814120862921720a1480c855d0ab219e4103834d00ea504aa4bc6050d464e1c341949729322a341b59425104e20943f287770f922e5c56a9375062a0abc9b38b9d061216749fbc6bb27ed526687d86792031525e9c38921a55a4ae47bc86a322ca0ad47e883470be6059c8f18669130a509441387e5124250045cb9375173950961b5942490171354341880aa92b1c0433486e90bd61c0aa49c2b71f520f5c49c519388f2464aa48c10b28a93fd62888ff4a91f0d4c933c31506ce0acc34e86e32842197c933548da9122842a42c6932909522e1aa9270a9130d549ad548795a64f84567548586be43629f0d3e100b5520e3b791b6a90308ec938547f83f61e243bb8308a487490c2834c718d7e13c42a98c7109aa2de2a3ec8250df551ee09081bf283d4f6e2d286a30fc61f249ed82ff0d8951ce05c9472a8f3052c9a85387a70e5196288902121b940f6301919b15520abc18a86a30d0607ec81e830916221dd47d0876d069e46daa30c47928c23dda9c3d465162e51e49c386e30566403c5cf8b7b208e2e74a38c55528e11ef630c87bca8f30d9c5d354778c0216c473d547583be09729c3c36706ca276c5d393fb151940a622b9028825b48cc09647bba70e1eeaa39c3d91751514e314855928d20f5c31492191eee025c11f9452a8d31aec23c84cf098a164c0909350a8cb51949429440a8cb510458b8ba728ca2e7430b926f102208ec51c546598f20acca348b9f00b6184441193e11f022e5c304926f28ca1fac3178a8ca8e316949fe546f8b4a1faca36d067213151ae0ad8500a8cb17dc9379464a8d3188c2ac9219046e49bc408861d25262cf2a33c283045243faa25c6012895519611b8810a8831afc5bd84f1288149ae24492498b5649ac924546395d6045415e8346a33f0d747e885ef233d518635d83d924f24814267545f84520822a2ec1fb27b5516e34e90249b0f0d1c95c8aeb1b0d4e1622b9384a7fb1a0c23b93fca8b314447c254578ab2173c64c53f588ee4fd29f9c30f073d202e38d87ad10164fcaa2ac1e1234636166c282d49b0f07cc0f083571b0d4f9615187ee9bab135423b86830f621f246ea849aa3cf0da430f823d23cd37569f28dd4a8a7057c01a5451a65605aa82ec68308ee135438d905c858716ac2fd8611104e0b0c3ec8a1114c2) (q (ReplayFast.packedGroup 6 0x177c5af8b6f16c6154c34084690c0a14349f284ff150e11d48899424a26f1a149b350298d0249da6afc4a31fe92a2e05984d90d061a8c35f82b30dc6128428b847709e22a2c3e84c359e122aee67d818d1b7d14de30e85190a6d2976159833b0fd608ec5024a1586aa0d4c50a46639f063f9a251c4a314ba198c51644a38cc62974251834f047649c430b861d26b640fc41587d11666145c306851f0d7e2da45ab89c715730f64a344ab786e6426a532c46924b91b0e1b9828489472974331834f16be128c5b7861124e208ec51644a394ba198c1a786a30566479c543836728421f241518a2d04764d6c938903f0c2e18744158b6916661f445ff845f16c61964340859d226e508c36184a316ad29761a786a30566479c331835f14ca1a043428ab7141a297411d92710c22185c55d9477157129961a786a306ce0acca1184750a2213fa505d2cb014127e61ec84ce8cc70d3c34183670de21a8c1598c3501661364a1087c90d8616744fc8663141629947bb91a502b60cd481f882b00b6401c91f4a658d7e27e461a8663069e1a8c3418367056602cca11847723ce13642788d5f15120dcc7974a0b8d460d9c5328c8910463e045054c8980b63fc430e8b4a94cb1a0c1b386a31911198e4fc8c3501661a8c34184d9069e0d9c15994210f921b0c2ce8663141f189c81446638d060d9c35188d710463e043318a0ba4de457a46bc3670d461afc7f887d1200e18745be8f8d168a236446b9453137127e661a80b30d461a0c26c834f06ce0acca1087c90d861674a11847724ce479c1af89f914b6282c53288231f02457c9ad815b1eee283a532c6f100b6401c56391a50e1d282e93384d906ce1a8c532882310523e04385935b142a282c2858ab18a32112c29a4a6580b63fc430e8ab094b7180c73d49f993f2297c11d92710c2e187453291a514b5454e11d9354986b30d4801cad321b9264e5fd8992986b1a0c1a783670d464dc461a8d5f18ca3226644805b17122d2c798c61d0a361bea6afc683069e0d9c35189ef00b63226331882298cb071c89d4c35986a071c5884c3598ca1a8c1a7868326e2198c1b3909f186931961c98b10986b208c35190b70df618744dc466386ce0acc7c0866326b611dc5194bfb8d060acc8014b7d8c3e46e22f3c373035d178e0d384ce8bbf02cc61a92470bce177c2f18b118a1a2df22efc3670d7e2c440e381c917b2177c1c5832d010608d427b865908be150c85b8d5f1e61177e37891530bbe467a588c36705661b8435186830d7e0e8418788a316224dac9c493870a12117c29f8c6506a6042c1688bfb0ed6417440f8807151131961b386e114ce2b2c5598fab09aa146c6444b1187421afc9c4938708be14fc1b382b30dc21a8c85b899d13a626e430e86fb104a31941a889788bcf0d9c15986a301661a0c2f381c7162211dca1183531339179e1b382b30d46523c3418aed159611dc2f35389a49a055c2a545e3838e2f641ca85e2a6ab184493845e38bc62672956c35314cd40f635d862f0b29317603d8079065930d605986bf248e31740e38a60946f01fc51b45e78dc2016ca118825104620047c085e7186a05c419d4a618a1a4344926854b0cda19ec5304c5d8de240f41c0897906ce1b844e9898b1f560d5462e503d8d7e40f495681c706e60e6c190850d24994ab6151836713de016c8108978a07b4dac4bc936b207a27bc9aa8321063e4ab49b5885310ae41c49c3c50d0cb24be42a85355a6d640f44f785df874207249b582b30dc21afc956808309ee274ca4483550bbd4ab60e4885310ae41c492ec60527c949362a593470a99491e9b880b2a3fb05ec66751b98c3a2a028cfd36b12f1462e11d948aa2a70e841cc81c7070140f69b5897906ce016c810c8231f02522280cc4690cb1165e31185969f2315548fe90989cab498c2a784e3209d2e562dc86bb0c460f442c94b7d88d21532589c39b05460e02588d48f15952c26861943f00690ee630483b900692b4e33690d0959f1aec2644aaf88f21aec508949309892aa603c947a94fb182434b892094c30c840a882f487730ee421049218d064fd22f1c31502160d4c6d145df98ca1e22161c5a503f6177a059c0b326aa178a059c0b30c16178a059c5e301660d6c28886ec8167178c16180b306c624841bb837316322a3c5cc86e30aa63eaca2c8b7c9243178c490898513aa02cc1b18553134a1b8c7d594591395248616180b306ea27722f1c0b30586276c1bb8ba6858729f43058a7d0bc60d6c7d089210586178c059836f17290b0e49085e301660db41b182af14c22b4c56782c300b529868cd8a7c942315648c9492194fa178c1ad8511289d178e53e860b12420acc2f18a7d0d4602cc1b1919b15520dcca47948714c228448f34aa994fa466c49085e315523e841a7926713292aa61598b949243178c53e80b306c62c5402d88250ede182c5578683069e0d7c4908aa8955f02cc1b185e3162a016c41287c90ede29f43418aaf15520c54157937326ce042c169915316212abe53e869521b128461a78fa08bc729f4301919b0d4602cc2f18373155e2844a124aaf94de523c5304a1194fa180c8cd86e10d461a0c35f8825142213c4584847709aa323ca064a11816629f430185e31caa16744118f81104a1ddc1b9919b155e5224a478a10955f180c8cd86a30166) (ReplayFast.packedGroup 6 0x32248518b7e90170acc34186e30d461ffc406848713264ff46d583151016205c52dd13115ce169457686251ee6267240bc6e305661a8c24386830ffe4ff44068dab062a205c2ce929315b2296c531905d86ca3eaa56ccadb15b218ac7b98996902f167426a86830abe1684898928914f9202e15986830dc61a8c4c987ff101a36ac187905d020e4ff42438ac726e6202c3128f73102e278a405c6e305661a8c24386830ffe264c9fe871b0f5a135424a859d20ba041c4068dab061e0eb4563937327461a5c405857b0bd64d547b9919ea747135435182b30dc64e3e92e862b1ee6278a9b9c59d09aa157c898928924b92b1e34a835f23360bd42f586750df9297e11583a09327121c15986830dc61a8c38d876b16124e8c9c7899317f643bc56149939612121c37182b30d061a8c9c7871b0ed6297c56386251ee6264a52fc6e30d460acc34187ff101a20043c48b0926e63fdc876834f0cd242347d18a5e958f2fec56353a38dc61a8c15987ff0fc2274c1bb8f731462411c3128a89170a51745c4538f86be3fda9c4cfd3280d4a263129288971718045c548178c02205a9b3c6a305661b8c56583150d8e203464787fea6ab18ac35b85951f4647d292ec683276651c46448baa95b716942d08ada94fb2b646448ae292432b1c6448ac2890f016c5848a7d08ee248492e8b9109b2121c301919b01662b342878315282129f69b3935514fa2484584805b0d461afc159926715e64e2405984f1191e181434186e310021c6c9fe87cf0f5a167424a83ad271e10949d18bc30b42205c5db53a38ab2188c9d18654a71f112422b85350a2a2d429c4c05b12421b8c5328aa706ca14346498faaa6cf29f458486bf26ce13c49c3c5111eb54d9e490860523361a0c02d86a305661b8c5328ff70a260d3c64988010e361e243b5908d17f629a29aaca7d124249763028b0900b6499c566919b172129f626c84d524ba02ca490cb0900b629f405984d9124211dc9338acd24aa2e42983c1751a0d24864908a7d0166136435f8b0909e2323a490ca7d01661364341805b0d460acc37187ff101a1b1c18a892117922bcc6448bb7214718245c5c6972145248615986830dc61a8c38d87ad0ffe20345c58a7d0166182c983869312414c1e26c86830d462034363831500b60acc37192551abd2e2e53e80b309b22c2402d86a305662e2c9338acd17221b8c34184d9191252145c050a389b21a0c3ff90a2a5271a4c303880a94fb29f493bc47521a1499688d8ae124b31a5492c4a7d8a1a324c92e84d50d06016c35182b30dc61ffc38d880d0f5a36ac18a926517922bcc6448a7d176d499628692552236357a92ec50d16121a0c02d86a305661b8c5c8925519262b3438d876b17f52c265849261161244c4a2c925d16121ae47d18f7702b627bc4f5946f131549768af8b08a48f419c3f54e218c0e4fe2584d45900b60cbc584836115e60c541a9810b1dd6228c6dd4b09a8b2016c52c8355047625a44b386a305664dc40598b09176e27dc7bb815b02c6057c19c8f87248e1e22584d45900b62c2435182b313ee25a44b38f7702b6058c0af874906721e243e490930b3a16845e186230d76164c710921903ae4e7a924c5b10af12c2602d945913ee016ca2c9371016613649338f7702c6057c9248bc924ba155c4b3896915e6464c584525d80b61a8c5e1860f0b4a445c8498aa710261f943ec8583077e49ac5a8925d0bfa2962924d37128b202cc35f805b0d4649245e48a5d24ca2eda52ec62d14b949269b894591eee02cc26c86bf00b61a8c15986e30b9e2f243418bb70b5632249248f6109164b7c6e9526b81722ea28c9c697056e464a932c4d90bf616ac814926516a149a62fd85ab20524996932925ca4cf1a0c351831517f649a4363525d8c26112c31e52478b3a1f2484952438d0649ac64451db86ee411a88bc6a30b4a517488b9092a33f27ac2d289eea2bf1ae4889c3770e013e462d28f90a11b0acc84650a38e3620343d693f12125357e5778ae11913154c8ed9028957308f419949f98d7627e252ecab928c1128e0598b5e8677135c5ab405b8946357c1b386a30676297402d8ff10fa250945be90a30a2e2a7c9498a8894bb0cec2518d5f0d46208c7c0948906ce29741598a0523ce05c40bf915f22824972545c5171ebd235e225864086771a8c1b38d5f0946147c19d87d10a2e2a2c15190070c0a235c22b9385202e2e6c4f54a8ba00e016c6448bbb13de51cc5c4433b8946357c1b386a30566209441187c91f020cec54582370476457c9f09093248e16843148a4b0ab24862545c6e30566209419d85530d461a04400847510463e041b392428677208c7c088250f92128c6af86a30676424c8af433b90463e046af859d151618a415186050caa115c8cf84a31abe0d9c159833b1fce457ca448a2502fe05c429b4a8b90463e046af83670566491c2d28a8b067608dc11d911314852a2e6af88231f02128c28f915f1516522492ec15b1eee28ca923d48914a146e6308863ca33f08dc11d92190aae290a889c5570c124c1c5254b9b8c4650222efc1371735128e8898d5f09460cbc2ef836700b6208c7c0915fa91228b2889d1131abe128c19785df16be357c5b78601233e357c35182b306aa11a48f3915ea33f357c516515fa7ca2a1a889cd5f09461a8c15986e3065e))))) (q (q (q (ReplayFast.packedGroup 6 0x1faa937c6f510463e0493787eaa7871a54348866d27ea2d348688ba30a324ff49e19010a7fb208c7c086950d22459459493f9a91229529fac6910d2a18f422b901713e54fc623b87fca7871a54348916506ce2ca29cec6910d2a4e7459483590d2a1a449ce8b290cde08dc1a5816513e54e7634a8691047629523ddc30d077e4f0a25ac7bb09691d7637082b30eba3f9a896d2f3225a4b6293ac59f13d118f693a86910d2a19b431e90d1174518f649886910d2a2f142fd939d0cda147c28b851913e62e345a6850714ba4fc40b28bbf165218f4413934186ce401a31ec6110cda19a43f287d90ff618f41df8449087e133c22080af268149d634886950cde4fd4594835924ea27ca9fbc4d317194fd69ce93f506ce1844336850702b61a4434a86f91e66208c7c089f306e61fac55153f58d221a545e24a5d8d2229729f8c59d0b3e46945df53e18c221be29ced39d27771a5434889f2a747134c76f539d8d221a54334911317954ad61ea92b4a72f19a4889538f8c5248629c4c401045e17629c3c64b0bed49d61b79274a6e70f4c26751af86e246bc89a536786b20d1a8a7c37106b2453a37fc6330dfd4d5656980b297670dbc1ac927492631a5c348869517662d8c9aa86950d2e278c498892f25414d5619c8b1aa677262c14a8978a5e30ce458e52938c26185454152898b4a167c5d952678d1e499a93bc5c10cb1499e31286b10ae94996318843ea1d3024c874525d887e410e1ff83de8aeb18042e092ed216a15d432890430dad490e20592f09643519459052338c623dca910c5170d4e4092848c3772121477e1bb9188a3471a7437950a3a8b22c8282ec23f2285408e157868b0ffd400e0aa808507fe3eae20484409f23102c8814f319ede1bd2756c0b912720f4c5d4426f844a075c1378202814b02240524dd589fa19f26cac12b024a1ad49194d5f8da212e433e4c939dbe36842488ed6991f398c73684911b05322615e834c98ef0d5c5624c598482450a2eec6050bb92fee2ab9456973706049dd4b8b8c1248825c0c0c92675047e035811e96ff18045cd4b098d4e3cc22c3c6a50b0d2b6e302940495b317fc8d14ad18c06466a566cfbf010a013c2204ac780aa3ab2241c31f09052b162ff91a303c23652561c6050ca529f62d08bb094c72a2454c83c115012986a0f80db0365296e846906728b9265e159947f2119264e2878ad10bd6412437e492186ee5252406c129005202fa405c377201d1f3e23484268bbb11a432b449583f61c22243c457087d120e11782f08673121c19c81eb16121a0c35186bf05661b8c241847709aa125418a8dab101a1ffc62c8c8f02ae4e741964495890612540f586e321a244c4870866d0ce643743808ae714ce0d8c2aa8faa890707ac2438b090d061a8c2ee831506a6042c933929d09062bac60282b30dc6199c3b991b68bbb400c5654495890e0ce42ee84d5092a177426a9267090e142488d85dd09aa11dc0f5868300b61a8c15986e324ca357c2a98a6520ba29a22eec1eb1612016c56684870a121a0c35182b30dc62fec9338b910ed6120c88d871b0aa62e0224ac1eb00b6499c579448186a229620f5c48703d60ce628580b283d71254243850924b22c2434186a305661b8c197929d26f644c4868815b0cda11d4339848120461bf438085eb0c660d8c1bb816b0032008404791a10f9e13540f5834f066a17743c4833922de292a3e7c6a305661b8c5c28a891f222e2224ac48700b6495428580b316122e4426a847712d2259c28486a30566434494e866d02b6202c5db860912422f243e781eb8c12434433d929d0d7e298424a81c9039607ac7d693969243182440bd29d162211a40e5939690172c2402d8b9109aa11dc24386830d460acc3718553248620045e4878914ca1fac55347cf869e29642fe8338892b1a5c8ef93b905f10ce611d850b0166434494e867b02b60ce43c587890ea21f246ea8dab020e063c187947505ed121e24a847716121f3c05984d9090e202c35f8b090f9e13c405984d9270d202e9338aca890f1f3c05984d90d7e2c24278849508ee121c6489255226243844058b8515122e240fd862524323afc0eb820a901744c48708b85222e2a223e7d277092912661aa8a32892b2c2435f849510161f3c24a8555090e2c2440b849909aa44c49338ae6902f12542878c92901702cc27884d9191d1f3e24a8555090e438489887cf15320d9463b837713d51f3e2aa855306be3e846368355147912668988b84892b121c58486830d461afc15986e30ffe1c6c40687ad101602cc27884d921261b1c24a831509321f3c52d86830ffe2034849859d0e361eb426c8495252644c440b86250c06194c15381f51d261c0c2b08377132d205e56d8a7c8f9f0eb42ce86a305661b8c9b390f1158624842d08561158a4e24749449985661a0c37186a30e361eb440580b309b212643ff880d2126167435f8b0909e220043e78487102e18947ad86050ca2112420b853d0302341a40bc6a3090e1b8c15986830ffe2c2440580b309b2203436390930e361eb424c8107102e264c53190a3271d298e26c86830dc6157c644925d23b627ba4c9c30f158d205e34186e30e361eb426c84950ffe2034849859d0d7e13c492a8817171218945c58c9116fe158490c86051d26074c32982a703dd205e34186e309b2) (ReplayFast.packedGroup 6 0x38bc0ba8dc895f34a0427d49cf8c3a468a4dbc62b0d6e4f7a4aad37b1272140a48dc5b727c5246602192e4920f0ffc02b84bd00620f6a482c9b715f2409c4aa8905129e254c95089ee920b0d6c81d890502ca273a482c5030a1e246428b8905120e4ed248cc91912364ed24aac95513e140ee1ad8ff692ab255c4aa92a0a04f3e147bc851113dd3f2e7bc89ee919f014402a84ce919b233c4668034939f273c28b89d8970f19d47e54af995f22c92585d09916412be64db8b27170e143c9bd90271616146c4d48af92076140a88dd231262d40ee88d93a70f3e0ef422a9390a04f4dc45c3c9b7164e2c5428b945916151eee35281fb0dea0dac41388250fca1ddc3dd8586936f26dc1bb89a906e226de5c389b6978f042438a49b7a50a26dc5e389d9200f49443804bc78a2a273a4dbd2e3136d2e1e5e291130d722e1c5858bc7178a14548688b14978f19cc8894bc582ca3ea481d4b878e021c0c33986310a0e26dc0b28af8964712942548e1093db0154984494b824a52624a4c2b526cd08de11b8b231296252495089ec96db042c6e84a9d86b643643378344853b087414e4237978a516411b8b870a3e13c411b8b6d153a2a2c5e34f0d82e245025dcc1a724092d2623c83d928c12a764f6837722622ee45188a9d03f64a143808703170e19cc31885071692056c92388ee9cf30d548a24a4f9e1a36dc2488f188c0f208c7c08e78846f08dc5d1426b8c3609aa11bc50d13da140c9bd894b1292059449c8b2302b6409c5e38f8923020d9c54e823f09fe19ec3398a4f207e20ac8038ff1178a2ee430693bf26f2181c11b4a4fa912293a813c99317893fb631884469fd30d941598fed211a0c24147834f26d12e8ea328ba29fc30ff41ef48ef8d5623ba7d1c4770d4e508a7bac6a50df5265e35689969e17495c6dacf8316112ece2ac85570ba9243e1b393628bcb1aa42f2426b86ca42340fd890f04d52e9611781ee934707ac925493183c23102477c6191fd11d9615a8bb28e8b1a2c08582d48d4318948134695811e00d2330c6650cc20da43c690748c7b4d545d284d3171d17a622c88ee8b2b07ac15a942d251d164e19c89a2846f39842cd93890b2907ae0f582370eca1a543348f6b137107ae2f48f750eca1a542c9863d03d626b2249cdb509263c2a31ec63d046d164e2f48f750cda164c49885e91eea1d1426a86a10eca1a5493489ee8ecb4e5c11b47459f461d147ba82370bd21a543349261235e44c438083630eca0ce459082c314413e8e34a85e91eea3f840f1476586722c923a2cf75046e17a434a86691f460ce48a78a7483c70ce45864009842e0a643b287450e2a00240f14f75846e19a48898f749f4b0d0c7d24fe1a29e08de11b86951fc22dda8b0c40107b944a63028657084a02448634fe18d2a08dc7f089f6a147074c1244fe18d2a08dc2f4866f06722ecc5964e0b86b20dbc1cd4a5d86722c9a462c339118927e673681871a0d260e19c8b2c8fef066c70543d98c5a0f644fc81a5088d08de11b89828d23146457d42378d2219bc5d99129046e17a434a866d22c2297457d469780b62c82348c5e900b619bc5d99129046e17a449886910d2a19fc3368697164a17ec30885ab27862c348c88b2121460dac9ed8a750fee3f8480b51d18a2e2c328c8d1a524f24644a3c89f894bb14642c949cd86d2262a4c1c9cd130644a411b85e90d2a19b486880b30a3229744dc49cd8d2a274c89482370bd219b49e14983a25208dc2f489310cda47444c1869d139a168480388250f92424c2c94983a3a244a411b85e90cda260a4e6d3c31399260e02d836b13064f0e28b8592a3a317a434a91d100b60dac21651d18d2a27ac851c5e91262168434e867f0cda19a485151298bd21a54337805b160e2ecc4e3512380b62c02851d1d1200e0efc41284c50f9244a2843c627087d2b4e12e80cd04b1164e86880b284f724e47bb423784f608dc2f486950cde448a13dc59304f608dc2f486950cde2ecc34b93ba84f7164c11b85e90d3a24c434a866f0cd2187456980b326aa1bcc41288290f921c2c849859d0b422ecc843805b161a09ec59050878cde08dc5d985e91f0a142429a8449210e016c85150878c0a19ac3348623210e486413786548b2708dc2f489310d2a19bc56993550b262ecc8e651239766448a9ddc05b15f54e7602d8af8a6ab136405951cd80b62c9211bc5e9046e4d547ba4983934645944c1512380b62c1a7bac695138d164e34e945b239a40a211bd1610d2a08dc37a842d935a45944c54237a2c217a434e89310aa61a543358669104e20944148fdd0f921c2c4e384d9212640a42ce85a1135a27bc4f591650c46421c4c591230b2607dc30f836b13a60f644dc9219046e25e4285826d0bfe3dd42168534a2c3016c2f44b438a1a1082539c36714e51f363d787cc8c7b19a494545e98d221a5431e85e91796202c4f945e98d221a549e18aa306d617a234bc697270917a631e8697270a1a4434a8b4316524f0c551861f273a1b845b9863d1262154c3348b4d27764fbc7bc8ba3171a3e3452a84d30d4e11dc58485ff104e20942f48fdd0f7212c41df83c1086a2efc136862322c11f6e3ed8e86a4df19b433484ce96871a5434893c315462d0c9378b8c96870acc35486950d224f0c55186e116e624c42a9867f0cda11dc40087891686)) (q (ReplayFast.packedGroup 6 0x2ba452681f3126123fe4a382b30ab223fc1a78ab90f161f9484c8bc30bda466c55048ff8ce219ac10788ff0dae1b64206832f0ab21574130820b0bda1ba456b83a1073205541c081a30386260c0fd8bc2930717c44c18be3189a010c48c822f1892111c042843711b52b5e33585ed0dd2083c4a385590aba098410586790aae50141798aa103f650a461c4aa18aae15645d68a4d289a2ba247fc559154209845e0833911fd2a862ac855d04c22a6e1058c4e930730e410786790aae19ac1799428928f15642ae82610416313c338866b041e167436b82610ab22f0419c8b64922b2c840fd8a768e5b260c5bb420f841e32645fb820f0be2155c2f6855915ae245454d865314fa2ef419181fb0e5a251c61c4a9b922a2b5c54d830f0bea19e42ac828f07120d145508b99177a2c9c356861b06ca4e025ccc2311732055c1968a9b0cd617b4374820f0be2194400f840912d2413a550c23115362e640ab820f0be219e42ab85ed0ab219ac191942d14fa19441548409209e512c499491595362e640ab820f0be219e42f6866b154208c448a8323285a29f43288e7b0552102444d8084922b19e454d85f507120d1433585ed0dd2310c48a4aa18cd617b454d86e9041e17c43298aa095af19ac2f68a9b0dd22b5a54dc20f19322fdc6148383071e083c82a8a9b189e518463c4aa195ae2f2254dc5570ab22a6c550859f15292e6610786710cd61b545cc8c2097832f040fd8aa4985317c42fa838f07060a125ccc55d0aae083c2f685f10ca60a9c0f7867920aa17d41c483450cd6194433886d5188a3264a298b6518de09545ee8b9908262512610ca7d1931304633590ec981330246144a7da72a155c2ac823714fa2ef2604cc210b0230ca5b5cb6b19312fde2ac855d25852ec65d3850b16ed2e669788bb496cb155c2ac944116c92dae627858119052bbe44c938294a717d433c85570aba19ac5294ad78aae15649cc4a53a3c60d2a4a2cc9918f61584622489982ba05847fe420f8ab2251410786d30aae2264881840b15ae0e442a74945841e0c8c47285ed0cd61ba44a249479762294c57749458aae318a48ac55715e650fc5964899841e1b4c2f6866b1132304448a832b0552518c9fe49158ce217c433b855900a2013c02a89470886132c46d9039122923fe0fd8b6a9133083c56b86d30ab2157411a82070bda375c8b08b99113215640288947113623fc0fd8915189630242548c489133083c1918b990b962b5c2f885ed0cae11c42ac855d046a081c7e08f95128a226447b81fb27d22fda5cccad70be217b4107865708e215642ae8235040e17d433590b9050a0cac1c193fc95af3e441b1855718ce2e6461f820f0b3a0c8c1b68ad71632513451d4f918be230fc2fa85590aba08d4103828518ce17b4335838f0dd22e9a608c5570ab23042633cc67187d30462058c1098cf083c36985590aba08d410385f10bea155c2f6866b0656319c1c48383071642e414386e9114e0374205923d2205319e2ac855d046a081c2f885f50aae0a1463382a31f2151861318c54a7fb1ba491e4c3f841e0c8c47293fd041e0c8c47285590aba08d41038557189e31140fd8c3f15294ff62ab8559175a2ba49fe8a4ca8b708d433885570ab219ac881907928c1319e107832311ca1b4c2ab85ed0cd6229c1c886e918c750a46224c3f94d20784503420f8ab2155c2e78235274e17540409463065a2b4420683e50c72516c2ae82070be217d433c85ed0cae2e941ca8389114e0d141078c2d94b21eae1aa8b2c841f30b46128c6718c630fc623814101a6012c10780650f5611423aac75504b9513656c944d24ad51c696d80a0a117422c5f8c18102de2fc2a37c235274d51a61198bb2a8a7155c2ac94531489518e2f885ed071e195a82ac5f10bda4152a14d42915e5516e2ab8559046a516aa30c5f10bda195aa2dc4070ba9237e46f8c0698472f44611824d183d422e8458bf2a8af19c433586d8a8a7295c2d08a4ca897251c2d08962a8832dac2d08b74a7334e645db543fa85229641a88c3ea8532edca12c1e114b12d1e2ab855915c2167c574460f8c1e184c5a35421988a31541268bdca823311462d82c9180d041633886770cf219ac0d0819d020950362ab8559281301f403d85d2a2c315642ad9160a72b15649ca85ab0b3e2f029cac5570ab24e545da54078c763152a02c5570aba4d82529c1e114a54ff60f08c44a7eb1b6420690cc987b03ec61e53db881a174a9e1d2d7277f10242394b6196c22e8a9d3c40b17654e5e2f785f30ca543160f5942d21892d860598b60a7234e4470c817d199d4e460b9818919894da69b48d83031232ca9b4c18526d1414e204907109f540de20490528b0f40dc7ff8586a71338ec667824d1c8d4de60598ba2a6d3063c66753678a3240da984ce6f1eaa14ac7b152e59cde3d6c2998f54a543042c0f08d8ca51f17ac222527997ba301c0c08c3699ab010401f80431b1a33540c08e3aa4d3071ca0f525186ae22aa879c3f321e5492e298852f1ea5491e9aa86c6a35f172c2e68084a30319a433688ce916b230c8c088b5208a01ac03784f723024dc445a51a39aba10dc7a04d659eae3d342188d64a303147c035805500a201bc8c08479099e464635a84faa303147c8a7c06b00de13ca8a2c6b908f2233a816c62700aa013c81650279a06) (q (ReplayFast.packedGroup 6 0x135626a8b491181238e41387d92371231634585ff2921135626a895f169223144a7475f83d644ba26ac8e312be135443a868d21b1135626a875f121d238e1a788e311d32d2443a48e3a2a6135246ec043008a18242be48c78c2218fa433c041008623da3e8c045125e420c4a7437986f223cc822895e87b305bc0b68cb286f313541ec88410fa222cc1208379153a23ca3e8c8670ebf408426a43d98d520f643e886f3204a22cc420861d11da1d7c46343d991c6146428b88c711ba210423c8f7702ca0f64459934111d1257e5a4895e8ebb1aa43ae4b498c16144401f80450851257e479895b12be459442c807500e60cb44558041021636ba4e7cb491eed1d7e151875e926714644e749258b4a249247bc35f213921e62a9906c89ab13547d78879183e23dc26a88af00e601c4020801d0086011403a8077254224cc30493ec983f1354020804306460bc41af8966918b181400f44d589aa43844624c1b995a35f40b78d76983304fc6d44c179c624c1c6e64c1187823f8a4afc339118122de45b86931181244e34f85a52125135686484d490b322ac18a895a89ab257c47b8073008201d403b9165065a22bc18a8859122613dc26a93e91b5121664af88f722ca22bc18a807500e60cb41b6824110b250cc6088041007e4fa46558c170692368c0cc81871af530468b2807500e60cb403b8c11182f0d6c4b34c1186da43ec33a867b09924c0c1cd48c591ee23144af4c0f847642ca606c3dd099d1a4e3498e2098170e8c03287a323e20f0a5fcc0db28712fde11484010b1a174a5fac0dd07fa10f48f283dc925700dc023892a85d3472c0f582e891bf22ec1d688de97c32f842674be591760eb42f6842497c705340e64bc1a43e242202fc05f00c22f025f0c43d17af15642ad8fa6963b102c58e4bc1978204725e9c3a307852f0639a87a107852ed6106821f04362ed25dec3ed0e2d2ed62ab855d03de30ea13cc0db04f12e66236940c96cb08d47b64ae395c605cc0b88c6895c7306c0c58c1892c30fd4226905909b9083e2ac906112c2083c2d58ae2954303c42ef48bb98f622ec9ae86710be219dc2ab879f098a10fc6418c871922325c2178aa092c315644b09060922f245c5d148bb917631ea5a3c08912392c9e5b58902963b155c2ac864f21992bbe47d823715d33264a038c86954312942938aa095c319dc2834ad78be2155c2f685590b9e51a432b4a4d949a32142188c8095432cdc6088b3a8b23164455084a5094e3032550cc7f095e303a54dc147235529f602880fb0d2922ee20188ba94ef2fcc617818f17a129a60aa81cc94af037c0e64a5383320732526c433086e31f24f2c6710cee260e02880550995251e2048bfc926b054420484f8922f155c2ac891691ff013c47f48e78ab2156c7f048e589ba4d5427047ab8be217d42ac855d11ce45540ce819b0512082a34ac55d0ab600fc34a46c38aae15745d2427984f24b122d1c1a522210a3614686c3051109fe11493a6841f16842cf823683e3083c62d81f105fe15642ae8a9b03e20d8c10787ab193217c42fa85570ab2168c14282a3115a173a0f8c1f104fe0e1463c48ad8ce2155c2ac866b27ea1b5a361c5590aba089410343118622014c2f885f506f224d4188c67915dd09fe456831104fe07c41a7855917862bcc3569165165a2964159823b06661e2c3f288e5246227dc2ac83730d86314c5eb8fb5049a3102472c557176e15645e185f10bea17b414381f70b46194c8008bc8915b0c4447288ad06e60db44d748e586221eac47248ff808215742ad809301ea00d2472c5f10bea0a142d18c74915b0b04197827f06c207c23d5c20f0ce217b4335859d1cf61b5c53e431191fe2a9c13fc1f106be09fc1078c5a84ff31e40f8835b03e223fc13f82af062a1eac1a78385070e0dcc18847ab841e19c42ab8a9514ee281c552944d0b3a433a188c55d0aae07cc2f885f507020c442ce85a3050e48c44bd855718461eac58e86890bfe0784a2a818117a51eae2ab944d13c9168e2ac855d0452081a188c20f0ce2155c2f6866b0dae39ec5958bb514ae29f4a26427f91fe0c420f8c8ff128e1eac62f820f0cee19e4335827f181607c417a9177034e141a0f8c1f1062329a41b9899e84ff07c41078c570cf2155c2ac855d0cd601241818135188e081c105827f04e63ed4106822917ca31441798c6b018e22b45708b470b461da20f8c20f18ae15642ae82c1062207c46238207041609fc1398fb500fe08a45f28c5117f231ac472810f183123962ab808b123a167c1b989e483e3083c62b82c10aae15741818c0b11ca260c03f814503e22fd2472c2c1041e315c2ab85590aba156c07980fb17ea23940f88c6b010616046308f7707bd260e09281a7034230940898c2a8f571eac47f8679122a2a9c87d848092630d4c5964481965a120457947ab91fe19ac2f687ab06aa1ba452c47ab8f56294c53b47ab8cd619e42f690fb14461ba43d546c38be217d436149158bda34ca47fc5590aba09841058c4f122a23fc2ab85590aba07ec5d68931128e0cf41ac838715d207cc52681e11876307c60b826502de2f849188bd2928f15642f6866b128d245647f82610bda1564335891503f624c41c289478dd22f0a48ac5590aba2a6a47fc8ff0ab21574130820b122a313a498c5590aae2eb42fa855d226a) (ReplayFast.packedGroup 6 0x25e04b8866929f051c52946618c3e19824a0c365132d0b4634582d0916f1a0445b493b87ce2f4a00ec3ff003924de13a8bf882cf11ec0b3492f8c224a4a052c0c3014924a60f5914a924b07ac82b42f383d60bca17cc1eb05f10bd60f582f48d3307ac34c490f83364a9a47bc14f02a21b72479c1eb23c51f3e30287ce91d31a2456248dd83d627f2168c2b105a1230634591b6916f1a748ee42eb807a0baa1e4c215079122ce2ae9192915f0064206823320c922ae09880ef095e0044613403f8a4e00fa44ed35f1b7d225634591c4888717ac221488d80aa0144445c479265d2226868929d26e2448482583fd07fe108c29d854890eb11548738441268628aa433c019048a435242cca0f08ae189c2ad855911764bec1d6844324622b6a3abc019141e427c11984570c4e432c21f875701b610047df866b0cee19c45d984eb1b8e1322429c15117fa214c35a84f290a70544901484b81f649fc88842f783d60bda420c84126aa2e8c26989d0908326fc4de84d7138920e63028e7f0ab23344946826f254903062dd8cc2817b00647ca4095818202f42398095271d20d600c92429067404c27c477999de34343608d0680231c943d080a700220f0a32ec07d00f6175a2ecc0190ce61b5480e8235227915ee01c803719510ba60a882e8893f0064a099240892f17f411c829504b10de61578315059d090e6dd818119ed081606e91fe83ab006433a867b119e059c01a40b793ba0d9c4d24099807646ca03bc1eb05720be203ac137023901ce12180b7013101c624f865d092d011600c808520a208cc36b4043803203a45c190510dad010630085c1267900fe09e84a711ca2064402401f8032014483e401d897a015c01883de803707ac1c482f105ea08ac0ea81ee80332d2400c81eb11ba006c4a7860512be230400f895b067223ca00dcb4906f222544338b49125e18e403a8077003617645a48379112a185401f89670032007403a895f1182080c11e8365278242544a0401b8c720de4038807505562d2401f8967125e18e403a80770036174c315937706ee214a00dcb4900ea0de400e8203112a00fc4b393c11282167c0fd8e9c803322245a48379106a01cc020801b00322252020c043008a15ec9b78578803301cc00e807506f2222441a9047040a010400c4073911220d48238073003a011403a80770ba6175c9bb85eb27d9010679a82691d89006e4448835208e20cc0398779003624ec2cf8928803720d48c48888803320d400c807106f2006c05f8d4f003a01d41bc8889106a411c102801900e2006c05f88410082010c69b8d311a2e098c16582c91a7e352c1c78d46906b22241bb8b4910a520ce0398b49129d006e444801b178a0de441a884b10720a54419401ba466006c00c816b18e1212e0399233109520e641c8b491fd6216241ccb4900e6253c5a48379112a1854318870306c60dc446088392262250241cc6ad2701208692b81e1103e2082039cb49007e259c94d807316920d82039c03f00e621d445786b1107121d65a4801f0bd600fc445896710ea49cc1a888c0911701d41bc801d040639fc022908300862d2444a8875125e25040fd8d2e80e72d244ad807310832d24455407380ea01cc444832d0c4a3dcc44583150082368c085884091172d24928887491132d2401f896690732d9c41c487f9d9e339412a8e8084d708f413547798ef22492167c689059d21f60fd88ee8ef316ac2d089368d27189c22f843e807f2d24349803f0ef20de4038804300ea0aac74046938ef2253c4338692807f1de44a78693007e219e14a887490bb05d4711403f8d26010401f88671b42339443a823904aa3b3c42e88ab05923b2444488f290bb2174349486780e21de41bc807505551f460f58f9c8ef3010401f88e90ef221f43e88867115621fc12688f3021632ca43fc87d0fa2219c45580410086363408588f28fa31de43e888e890fb1de44748693008200fc56887d110fa093467b8cb306b621fc0f082c9116e33bc1b4838319f521fe349861f2902227243ec8e90ef21f44568869300863a2c1ad887d113a33541b483871d1d21f60218e8b06b6010c0208d8d0d2633541c38e8f06d2042c45947d1807e010c12747798ef221f41a787d1250e2b44039807511160cb443f488b8082010c16282c71b1921fe02080431d0a0b2c6d7487d8ef21f44568869311d200fc021887d113a0dac927836f107121f63bc835511d11f463bc834f0082010c3e888ab03d60bc47ce83231182016c4ad47d18ef223a416092508ef31a4c47482390c7221f45a4887f0fa224bc47b877912812226020810b071e3682441c2b123cd1de64ad869d1156187c42c836b055e1de243fcb4910fa22ac474804303c221fc740839319a921fe0218e8a90fb2b44433c69311d208e442ec61f12be49c4460469386f222543498ad10d26219c1bc88951116184442e887f06ba21f243fc3790d262174445861110ce07ac02080431f3a21f6a40887e90cf07ac1bc88950082010c1a78f9d10fe016c433888c8d270de4441837910fa0de442e8379112a1a4c48788889237188c48d48f78c0223da4afc041008607ac1ac8f9c91ef010c022924891db0abc43c44d5a5620d821bcc4d511da21d48b288ab11ee24bc1bc890f8082010c95048f792be1a3c46e48ed89aa257c346835b21b1)))) (q (q (ReplayFast.packedGroup 6 0x290c3aa8a4500b6411452047ad837e070c63f42c99d0e3b9c1648db08ee71dcc5214799856e07ba3b9d2810eaa2914520805b143a21ac62f89748957287443584ab12e91db60e581c90eda31fc27685450cb51db60e581c9188e31fc23792988ec3076c2fb47558eaa29048c4837712e91d563aa929b143a0ce451447558d7e43844ff9131147a07ec51f85cf0b4a517476287e522ae082c730881303b244dc509918705e628741a78a5a866f08f41b483368ea7167c56c415d857a05741a3474f8c36509a363c683248d1b1634087990f92159436281df061e0bca2d8c3150d461b1a221c22f046a0bda152c463054a02c42218656880f16c4a22424b880e0e9c1de40018496031c10b8267053200043b0474d85e60adc101473f826e138440c80748ccf155c347867c8ccb0d644b345f982a24bd21bec37d229917861b491bc8bb70e642c5c22b05e515ae120836d0511159e1b686b321f619bc36b839b073216fc2de8c388a271acc2d9849d8d1e1b5a24bc357155511d630b8f7488c31e7c43a445b8c06195a16ac58b1f6909760e181bf010907161b8917924e501c6332825725020d3c01d803900e20d6448f88a910e60714157825d125a15ac3448d8484bb21cc12e894d00760b544b28faf06e249cc4498631092e07ec46a874f0fc623bc942890c85ab22a4157803b0072116c16a882488b748844868f7910a109764188037007631e42e0860112ca39ec449823904ba3cc43a541c590620d3c2f085f90bb617fc2fe892d129a11d463c8a0f1cf6259435688f111aa224c34581c50a320daca3e407180e2199216ac76f0ffa0b520cbc8670d16116a038d281069e00dc01d803d0072247c45f8873047611844a685fd04ba1d3c3a987b10e7e065c0ad8f7711e22434269807088c31184844896488eb00dc01d803d0b3a170449685ff0ace364c12e44618d622d9c428445b88ee4f42182c08f02d5071601d8039093907060e081c501090b3640d8fff1ff1095e289875504ae25948ef885084af1d543328513060a24b42aa86a50fba243412b82cd0b3a172436988311876072c478847709da13bc26886a50dc2155401e803908b622a44288e0b117e0d9c23087e10fc61ebc41280711612142446a8c490a991186418881b213223542308892859b23c423b84d10dc21a3c01e8039059a1b5c22d88a910e611d43d680710a12412224dc0e1055511d640f8851038e382ca4488be88b723c4157868b0e361eb423a42cd864622a4157868b0cce1dcc24d42578eaa19942898305125a095c36e832b0d1e1f74486883110a2071c16688d5078215a4449837308b602f462080ad00b20a0c7da933c88b724b42a78037007a100c1fe8cfd08323e62166c1c72216116c2a742578fba243401b803b0b3a171c1668851038e1db446a881b0ad21f84449874d156e0dcc147839b10e60d3c12b476d838e1f52230c635010a11840588444859b20c41878323065602f44548851055e20c401d80392216235440d85690fc2224c3b68c41059a0d3c9b547dd8d1e20c427286b5210a1b642e385c9065630fc3ee47fd8d1623c23eec83118ae153a3eac4550a9d1f4e07b93a088b7116c05e456986d62e1a255c36f18bd126e01d8039061e0c8c45288a888eb00f401c84d109ca126c23b890c860b1994289875508ea3ebc4b28a65129a167c2fd893f0faa1f4c3fd83bf0d4a40043ee87731ede420430b86e10aaa0c1437d84ab1152465448683c1279a2352255c3bf007600e434482af0ffa0b4c255830f121a13944044305807600e4182836705fe22fc8b288a90d120b4a23ac89326e2243445c896510a24fbc0e388bf227611d41b48b0911a911d641287b1104e420401d803d00724344478866d08ea19cc343849b225615a245cc03b26b223c44a686871929229615782d290df13442a5475592b2144e01b803b007a411487789270a2649647fb88a5069e0d6c4378f7d117217fc3ee823b0ea924fe01d803d0b3e159a332d465127d15ae01d803d0d1215aa24ec7b10ede127433282d4990b0824105808300660f7200cc019206d30f600c8c3c86230064188489980322262082c0190209320e00c945a990300648294c7f803246ba4f6c01913d931f600c938a92ab00644aa427b803209ea63dc0191f4931e600c926698ef00647564575803215d232dc0190cb531d600c9002959b00645664c6b80325002557c019155d31a600c8e54877300641dc4c6780324ed249cc0191271318e00c939e98c300647c34c5f80324a7a62bc0191f59314e00c907098a3006482f4c4d80324c8a625c019228d312600c92d0958f00645634b8380322e0a623c019252d1d2600c8748988700648614c418032438a61fc019220930ee00c90769873006483c4c33803241923fcc0190ff130a600c904e984f00647b445d180321742611c0191f7d00d600c8034810b00640424c2183d60e1c1c5935f1f1e0bc433a82b70dae17045d24b8783f62e1a60fc211043a3a8a5fcc3e718152f4e67b824d1d1529ce1b58a72970f23bc7ff8b08969308248ab82290db92b162728546953b154c34482af0ffd04b633b86730cda04b2529c47f08f20f8a4fec019081241024e2c5f32251265e35a8d5e807f0fd401f483382aa20ca4b3c2b52189257e33d8b8692b702cc89148958d1231da433c50b1129) (ReplayFast.packedGroup 6 0x390a786c027187539d631d8f38963339d458c8dcf02e635e2782c63b1acd3b660b681831c513a76098813b1bf10dfe068837e9aef2c646bb8e9c9ceb2c640b681851c652c6658c8e18946b28d476c8e749ddb05d40bb8cf69db328d40b68ed583023312769c133027e37e2763ce131be618ec7034da38c763cd2214c5eb085134ae6d18d2a9d633ad475383011be13ab67018df105fe37e2752c32305e53a8e1638eee9d430dd41554e9d9e4205c47194e9981c20112747cce51a1a18ec6814e8380de01ac27c4e5b9b42374c31d8dc89cab07ac17286d69c9f3d54770863b1ec9390631c85590aae4f6c5744e3d81b6011271cc5131f6928be5178e6a9b63391c6d3cda102da388a6cdcfbd1c8d362e6be82fa9aef06140c581731aed360616e91249afb44fc91347d3924a1f4a6b9c423080a108c0168f04840f3ed410382f6979f2f3c3c24cf38bda10823ccc79905e9312695c815d18911e663cc82f0851b17d41464ce7989a0bd264dc0491935332e0418cca99c70adc17b4cd380fa01e427b4ccd881a175c665c07f09ed32fe6d3818119cd32c667181811b35306e9df84248f0b055c19642fb85f61e1460d8cbf1ae52fc666081811ae92f3e041921a979b422c5e88bf1179a05b45e74c2f985e30940bf8c14995b04fc7eb4ca99b1638e40c08cd2973732b46658b9b1952064c6c04cad995a061c0c1818b196132b66798185031232b25cdc19117363332665cccb173635f24f0cdb113c138de0a592349bef0ffc1f04df581d64b6a6f6d2e903652eb62a9855517591a062fd868124da40a2307c6110c1d371e6fa8ee7060e3a826b4c99b13560d444bb4d3182964ba2697d28927622eaa657c039007a00dc65741ed83da47dc6e34c9b809a326a4f0cd2f1ad204d46bd49df841a082469840bf817e27842d289de8f5f37b43d78eec9bdb38dc6fb82ff1bd938de18083071d45035e18083071c7902fe2d59274811b035c04680bf23d1017e25780f100bd011e02480469c43076401a4d1b8092346a6d1c0d11b45380617f8dde9a5734ac6d14d4581a603146a24db1827236c2695c0d51a5537ae0f6803303a24c4a6ebcdd71daa0f9c76c4dd787e60fb47694dc78aba19f268dc04d009637aa023c04b008e346a4acc053044a0212452c8a512b1322e1108c8a9833299460c4d5f9abe31025c9cb93174534be09d81390262378268bcd2f1a2d315662a867c9b7b014c0424d3d9a7a3d641f68f409a7b0fdc1f48f4e9a4f030c0678d3c998f08ac11882f0993f327c69380c3198d079e0f382f69b6304fc0998d6c9b53013c06b80849b4747648ea8d3c972716945c94d93845608c417b4c9f8196031464f4d87912e3e244b44d85856e0ae46268c630755357e31793de9a57031c6954d5b80aa0fec0424a498b56167c5244d1d849a12aa64dc0471a390dfe06380cd193502fe1bf80be977b01345de400b807a0c743be87810f26002c38b4c8b87f2322a687c26304ce343a6a7c68f1f31352e73d82a300b1351e0a584f88f1f00f43c74d3f82aa4bd22edc31f0bb534de21892c70e5224ea699c1a722ed0b860f582e10cf934c66988d33043e08447524d339a623a6410a8ec69a63084c110821d1d3934be10a82211c79345e72082131c9d33f616382cb1d0533e60508609259533d611093ea99ab27b42069126998708941014c49a2d200d217dc785030e0bea3eec31503f61f7260dc17702f632a23c2c785183522ae21b88aa9483290471a4c4787d210bc4554bd39aca10cc2178d5a90ff21fc1278bd290bb21746724c3f824228f261cc6750cde1b5c2e385c901092f06191839a970f0eac01a4b679cde064c6674b199cde05e46c14ab789ca153a2bac68f0ae92a7654e8822903f054c07388348bcb207c7b782b306ce17923cac1eb285d1e468b986f48033013c00c43c587461e443ca920707892aae0e981ec954303c41fa8aa126aa1cfa537c221007204ec9004a65827a05040a18d7a948b12a45e0933e948715c4730412781f6049a4eac15509e521ae26992210a2e1ed2401c86b10052656287850290d71ecc43346eb8dd621aa103c1d9040d0ea64ca89a512e651344ea42bf87520afc1ef4a419c5e14ac70c4a238a6638ba435c86b144528fe14a826a947b06fc0ac4a359b0635e40b78cb2945f38bc0b68dc89453394477b85331de528762b8925e9427036406d839e93ff0efc2cc49fb80a608a404249b39ba205b47384975a2b21d124b3c1f524be0ca436e482185620d4441049658bd6013c02a844692b348747ab493f82f6342a2b2c6870ac924b6191814905e20ba48bd492784aa15862b084aa923f061c662490d80fa020c15548f1894e1cfa46accf5049e3b8a45fce231c5e18ec71b48b980fa253c28348a986ce2cfa449c6b51125229629585291ea5224ea0b86d490e70dac4be486b86d627ea375c3670dd5216642c8b1906ca2a3a42cc36706d629ba3fec81906ca1ff240cc97f10130d9c4c647fd86d626ba3eec6a906111f5615983328f5f3ac41818e008ee7396c6de818119f11d8e3b185190a2e26ca3abc02d0066092215fc03100660afa3aac08300fe13ca375c365140d1a363ab88591b0d12ae255877306c61d54522897514860dcc4ff86a900b60acc7c491e71482056c1a7868d0dd61ebc2848a3514523ddc7868a2e8f5f)) (q (ReplayFast.packedGroup 6 0x4c6cd8de5082e103c04cc57b0092333c6c18e731c8e398c0988805043e0334879401381323e1420b86b51caa0854009809d9f223682009c415081e353c35a8e550942105c0098fbd1a19004e06881330092105c2078caf043e3a046598dc107e61c6438987110e8e1c743c9872f023a00340098015013a47cc1d982951b1a167c73081fd1b2d3a060998049100a060439a930f19fd085672a8d3e81331ad472a8e5b00723b1c09980490942201439a872f1dfa3b7477280d307ee1c4404c821504423a0474f8ec905c63b3277ecec709423e1435a8e551cb6201439a8039026603442148ec700923a5e83c8f590836107c6a78f3f261a087410b8efd1d2e0b8c9485079843e1c5c1f9841b1ce9395672a91ca9837306c6cd5077a0f61102838c9f7135a454c4bc506da5ae42fa832c0df14d11f7e3ef839ea0c32e8c05989be80370e1400d41058346041263bcc771eed3e768ab8f9c983304e460c480986ca2022038c6bf00e10a9631482a491131434444505f826248aa7b4c1011ed10a362f8828ca0af053452b44878c4e121a425c1a51095415633982e8987b013c61e50538c2a459a021c4090085002601d8008a0a305447e64c6b8d7631aa557c1eb155d3a56685824d1d29413e19e839e9b47368c79550498da241162758d94a08339a495e8e628e4f1c9c0d6447ba7521e7c23d84ce9f57039c2394b6183520e7a4adc44b086621646a84727824212f47d584fa85332e8c4ad8b608153031c054872705313b0677c8e0f06063b0281cc1a7073d40de7688df320530c0476450258b1a3212810c0dd277d3ffe2f884449ffb12fc0d94fd7867e226433e4fad900a1cc439a871d0e4a506c14a80a49ceb3cfc73a8ed69f4b48dc0eb93129aab099466c4d539aaa0fb46a94b2b9dba10bc76d4aa59eae482c7714a8f9c223bec1808f32947728ec14a8a8e94e737440c78d0a918f29cc46383651655231e5398aa48fe73fcc3f988c68bd7156c2ac85f124b90a162f585ef05093e768fa820b056e0bca7a2c22b03e93c3699b8b9a9c4310645054d6580aa4b3c1ea8e20999b17ec2fe84aa99630d544bc4ca982ba252408941f58f3207d2524c02b01410a2e89f834883574e447378d0902de38ca00ec639035629240d5801d02a20a2c66983b0851706ac00e8151268e18e48988ccd1d1e0a2c6cd92df183705bc45f428b835600740a88639226233349a38ae909e215049af934f05d1071620692b30b9d06ae87285f10d620ba400e408d86460e8200ed131011a0714971915d003a06ac7f641c5811a45740e2808d051602340a58051153604a401780290ba10a2e1bb90df22ba34c4a21408d85160234658428b838a0234654828b217e32a458c408d9fd60714358808d226237dc60d8d65082e4a0476acbd313713a7604f8e37989a0d826b2c1c52312306c1b88503011e332e7a2816a995332a41c69189183620cc1c687010ce63ffa654c1c50a7618e46659131199a4b8460d88330a8232a2665d0e50bd618e40e28feb1c6e037c0aa8c1b039a1504276842119960284a38802d0b924ea2665c155038a037c60d81cd0c723fac71b90e50a824624358838b0bd6108489886bf04ae37dc870902b193613b428f8e5b0dae34f474e8cdb0d1e332c1de820d1e192f4e5e991a31ac9306e0e28c1b06ee28c49718d250365393e7278fa51b05393e0c28f9c9837477c60d4e378812151490b4d278192311a66dcd3d1aba3d047038f571dba031c4554ccb97a64c4465fc0c901aa3502145c28b01c61532654ce5b1c9e05e445f41c599520714658c50d09e132a60e28f9502aa4b847eb84f6983f00b41de4c1b838e13c2524d0e11996334c1554a2b9d1e396c0c78e4e8efb292425540cf819a033c76e41cf839e1c023a1c0cd1a4d157e1218e5888533eb46cd43a787b23b546bc41cf8e0619d48d441c594560c8c8728a2b03d607143588feb226218e417886d7045e10342e985710851071635890e50be228ac7f5863908520c8c1d382f70cf643448988feb1f5e462451582c10d6243942f881eb1c6e18e460d842925020c8c0e28377070a0e9c17b82b7041607949df867b0a0e1d0c15c816b010e1b5c20287550ba6157c4f081cf1e711d0e4dc844b13b50e9e3ca83a70939073e35f8cb1195232fc60f831d0efa1c743a191f3039e336a66fc18119be0c0c6774d3f997a06046b84a2b9fd634fc8c483890c72439421484050bd63ebc3588a2b00ba103c9bd91a1093a1a3c9948576945734fc31c90e51f5e28ac286875503ca0aaa69fc6391fd64394214840518363ff41d0815709e646241bb83711a7e11ac2868a2a9a7f10140ab84f306524b7496d816b2539327e9408360893b4ea48fd849c885317ac21484250a7e34fa1bfc37f193d34fe0f293be983717ac81081e51a7e306a810c5410a8a28aa801c187030632ca800c36107413cde1f983ed1e6d3ffe2a084fe9ffb4a047fe4bf197e205bc0b68caa9ffb46241b883609c8b38cc6e781751a1132c66588e449fc31d8433e4ebb9c0e3aec1818ef295572aac2fb4fd7880a108a7dfcd0d1ce63ef60c08dd29f5b3a3c0c08e5a9f4b062c6dd4f9d83223962652c0c5019632927cad369281d3e460c08ce49f0f0aec01a4f75a66e0e7a7b4c08f067e05aa7b2ce6b1eab340c0c08dc89e733944798cde50606) (q (ReplayFast.packedGroup 6 0x52c57c8005029610247bb80fb01d213ec0a58051097e01140f584d4838b20241b5897e800b001420f81c515d23e1420b85570ab21574940835f03e63264a10877c883f3e140028671038a2ba4204841f082e155c2ac866b19322f742b78d2f0af630da2b7c181180d107e72a8bfc838b18e4002935d0cd617b42ac81c50ae61034a0688a1010a19c433c92811eee4b7c221849f06c107f683387fa802742b413182671a7100167c28013000a05549a88f770d6a1b3482886d3081a0d3c25083870e0207f423c924123f246642b78a57015600ac6ca895f25fa0a0c81b841f1d62098c375898d22a625fa2b7c6b508f246648fc888d24820e1c3808639094206640e18163099e27ec61c80850f3e0a0c2b78a8f1d763ac44ad90bf069e48a42229037083e098c3758a8322a629aa2bec3011da115be20a87472411107e6df8d511c063eb467d427b9b7e33ec0ba8e2a813321746d0401380263ddc836809881d7361450840999eee0014009935102ae0e7c19e8639081a01fc2eb86bb02964f24304809908f2273c26793c30b1210942b793d281333e140098005081a3ddc31c935100fe175c0ab839f27920cf40a586bb1fbe057c0b18c6311661922009c0990026001436990391eed004e7c280131eee001404c86cd09d6103431c872703660cf4075841f08361ad4940915f06e63f7c920888d04f615f43a180850ba60f5c74e474380f616fc31b8a0a81d73ddc04c872703660cf47c28013082e106c04780050d9a1ad40b3844100aa12dc33e8c4d193d004e00280991eee1d0c96f84a101d6004a3a1c6d316c103ae7c280eb000a1b4c7bb92df01321b3469f840f082a1ad41cf83731fbe057c0b192410e8e40943a1474788761d840ea4713830233ba075c0050da602647bb92df09421c4c002840d09d61b4c7bb92df0e4e03ac4fd8d3f0e87337c6d787298606365a393c0051eee1b4c5b080988e27391c6c18ccf1bca0e7c7d681a91a590a5e7318d371cd109ee1178d808133001436686b5081a3e1431c809904f6105439385d30e2602ac9958589052d1c4e13d8f85082e1c4a393cf850d6a0014366827b082a18e49048f7701564cac21d8297a40a222a13dc0050d9a13ac35a840d052e09ec7bb47138d6a414451a4297800a1b3482280050d6a1b3414b8f77011e02aa14bc6b5000a1b3482885bf0132103414b8a35015611ec0169229088a0e9a14bc6b5000a1b348288a35012602aa13dc0ab011e09ea04cc6b5000a1b3404c85c9081a13aca38809f01563dda04cc0050d9a411400286cd081a16cc04c82970d6a28d4055802d074f0f747ef42978d6a414213dc0ab012637d2055d1f902d60cfc9204099800a1724275809908b2308c4454099800a17247bb86cd09d61ad42068acd23f201a407580ab02d60cfc24f40139c8e360c6678de51f5a34b2002c0131f0a0a5c2048bfd0c72105c25093c3260613ec0a5840f0e260e9c39381b3067a1ca404c94590c72102420b930306fe4f0c2078167082a13ec035842b17fa128434c800508f209ec25d843b1fc11ca6878918f06c10e9e00982970e263e14204840f09f6052c0ab930317fa105c2508b61074d026604c8de4874f0e9c04c8cb48e273e1414b86390812004c27d814b00fe4f0c9818bfd082e02fe2078415234a02fc8c7857927b219a47ef843b155502fe05f8fbe852f004c14b871325ae12e485f85068e271c4c14b8ae508521c860cc8f768e270a5c0098ae525ae29a42144297852e004c389471da46242fc0da4713a5ae0f1685f8f76852f004c1e28f851d1e3b1c250829726060ffc2028f7725be066c72d874317a6201466d87290e6a18ec39292ef1a810a5e14b8e8e878b3a3c96b8a69052f306c96f8428842b467c4f940139f0a1ad42758013042a434c1c883870dae07ac8c08c5f0c91085600983c50972085483281990a0d08561e284bd002607f45e98d3d08821ad472a8e5b1d1e08547728d41097a3b6c0678bd325de2174391819914de41247644215819e001c10a803925de1c8c39081750e3a22fca0d8199052e2f1c4d843c5878a004c35a84cf0cda15ee1c886d6878b3b1c7c2801303fa1ad472a8e5b09d613a42508055154a04c40248039078a3b747728d41086632fc1fb88050e6a1c9438b92ef041a4afc74743c58262012401c8215018e3eb44028e8f1d2e1cd210acf051ab907f627580d9039a04260cd8f76802713ac35a84e91f0a128400984bd03fa39546cd8417081e08541bf8e5f0af6360c7398e471ce239a47318d2d043e10dc1e28109208108566cd8019041a18e4810842b0af6333c6c18e471cd2398c82080cd021208521e2c04d0e2601943c987a3078908560268bf8800b1ca40028ce51db63b5c10a8d408e5334347a78f3f042a359a002ccaf1e6e087c1d98005027232cc6e08d19042b24ec0448729014d00160038715000a1c44391879b014e24ec6ab41fd9f0a07f420b80130d6a395410a83a6878f33fc0c08dc0878b0e8c90383c6876737140c08d00842b12e435a82150da2265c8cc82d70c9108565dc839e83fb004c25e8f850d6a395427584e9094234f472d813900722a94214841b1cea07f476e8b2b1dca3b6c069852b078a4f3a0fecaa501a207f47ac8f4f0a5610bc89641fd9a7a087c31d8f41009a302c9188bd280273e1435a8e550942) (ReplayFast.packedGroup 6 0x265e8bd86751f1d263620183fd07552606231845d017a1b7432783a08e5b1cb45e5496b850e0e024adc9cd135924be54a8a7100b62a42460cb291f122a8a459d2ad14e91fee3fd89f2915b1a24a1148a982ca309a3e6c7cd0a6918f631e8b591133135c2698b748a5b14b4972452f8a5e22621d3c327074d228663f86d488cf11b42338084913339bc7ad85291ec5222e10f87168a5b492c736852d1cd514be4458e710a5e3d7a2b9c5cb0ae5222e29085251cd9217652e8b70908f27d44d783391391079e18f81e681d707ac23c80ea9057016c19c8b709043260419c897e8ff7016c4d647f5922e2fea3c9c5f50cf222647fd477d954e0d9459647619ba2342c0c08e7083cf0adc0f347479c6a342c0ba8dd08e872e8402d8b148e4f1c9c3a1826304ce32723a1cd5519451c9e39381750e86098c1338d208e87348c1328e1c8e4f343c6c882651a251c4e1b781ae8e1317c42f68ad70ca11b9692b8f832359025606e80948d87354c1f983e71ab116067a68f670b023b0a24fc1512831107e20684090cb1011694080450cf219ac20f86b5111a127c7bb441f86c20c8c02286790cd61ad47bb92df03fb0bdc36186d6808b4a0402281fd09d613a420f86e5108e30a2372c41f008a00144ec441f808a07f427584e9000a107c5cf4663809e01542204045808a07f427584e9111a30a22b7d2290ca1011602286b508f224947bc8005065e241417489c316da2662199cab9066608ec4b54045808a07f41c29284808b4a0402281fd09d613a42b78857185115be02281fd09d613a420fc393070a4e4c6144045a502001402289ee867f26a41b48986808b07f444684eb09d200141c28c41067e2f24022841e867f0e141c9856f067d107e5a585191e650cfe9c984eb0d6a13a419f841f20ed198658b8f891519175e3028fb2874f0c9404241fd83fa40248af90d70d6a13a47bb928522624ef45dc83a6892b099c5a341fd89d213ac2eb81fd092a196423686b508f23de486986610da20e7c19e85068cc34a0436b8857017912560fe86cd0d6a11e48cc850683fb175c35a86e503fa327c0f583230dae17043028cd1213e1b84940834f145a2c1c5998b6916c61c4c11d86a50bfe11b49f28a8706ce1c2223dcf830bc107f62eb860519a2427c372928109d61ad41a7836103d60c8c36b81fd1442292c51c8877144a1a9463f851908da4f94502823d0cc617820fec5d70d6a4a041b081eb06461b5c2e0859d0c0a3344372834f0e2611b49f281fd16362eac549946d26b507f6302846d27ca1ad436b85c109d607f46ca8381073e11ec8ad41fd8d0e17fc3028cd108da4f9403492810b8242bc2ce909f0d6a1eb41cf83630dc23ddc0ad81a71fbe0efc0fe8661162e2a345ce823b1cf21aa424a466183fa146439387e50ff62c8454c823b0cc21d720fecafb168a07f473c47278a32209c808471389d61c4a384c1fb0e124d6a372d2810dca3de44fb4713911a31fa372c5d725020d3c5968c9f14b208ec4fb92810d6a07ac19186d70b6e2f0c2ce89690f5a0e7c159836306e60ccca368aa68baf1b942eb470f855e2302372c00525023f2a2ebcc9f0bae4a0427584e9000a0d3c52886e513de4a044a98b9f164a1ad419181eb0dae16740e18085051a16fc9ad923f0f1640fc3f2882b0ff6426423a83bf153e14649358b4a8dcb4a040028c9f14a22c9435a832303d61b5c2ce85d7069e0e7c4f79281173e0dcc54f86a926b61e2c81f87e5105642642f0870f0a32273c5a545d7a50200145e4457b8bfe20822b9c5c1266231fa146c367164901165928369153d001600280450c720e3c1c98385115a0a342ab85590c7230dc5fd8c87172614ac64b428d8c7222b420486710cee13ec0a5857317c20a3226ac7131b5d02ae4548af6808b0114002839306be472c05580450dca437219fc04f1c7902ae0558f94866f14c47aa40bf860236ba055d337163101160028337017e011419f838f070a284c7bb933501260a7c31a8271087e182425d89ed015613ac34c433f808a0cdc05f93e7000a435c31c84791eee11142209337245212f425d847b09aa0cfc3338572808b0cdc002838507260e3c05f863920ee4e4c80b8a131ef201142b9c90d146e13ea022c4e90d6a13ac022856f83d60d8219bc005070a02fc19b92850ae613a4002857b000a0e3c1c983851eee4cdc0d292df0add15ce00283370ae615ee81a8f768ae7001405f838f07260e1419b92851426013c7bb9337034a4b7ca0f8c4109d615be0b282991eca14c47288e5d06023792298c52b1ba206046854523a612148c73585251ead148e29185311ce10cde05f833709d210141ff806f000a0e141c98f77266e11e485084250c121a6476a8ffd02c6059471b9240866f0cdc0028393070a06cc4dc800507260e140d980bf1eee4cdc96f839313b6112c7b244d5869e41c219bc005070a0e3c05f828f00a212e425f814b097a31047bb84fb212e3ddc0ad9285125e01441a7816302ca0d840f586d70cfa1674626943d199a2f4c31f87f51f022a045a8833715f5107e35a84eb008502fea2c841f000a3ddc20483850726135403f815109d63e1499b863900ba273c2eb80bf01d206cc05c82aa89ab3e1420484fb1eee18e40028409082a107c1c2805d21ae0e4c1a786b51fbe10f483d843b0bee0d04838441f8812)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11ae341851b08d61dac1aa8a4a8ed71a0c7fc88231f02146c1b3908d1e660dcc54c46838d060d5451246838c1e5204512465f8a3611ae1e081c71e9a0f8e6fb83e307c2294c4c6854e85fb096417e8b91161a016c5c68911038e434428691390a9611942358c3b017a16fc57c463f80b62d5217ec2fd04b112ce5a8850d11124a747a58f63095e10dc70781a51ac50cd69dd8b4c85fb0cd417e872d03d625a40e386b30646461436b84ef0b7e315c89c42fd866a2cb417e8373154e1b8c159836315e624c440387890e5a2bcc3578b77124211dc43c8bb6866b0bf41b98363066a18fc57d8b09104a1f243dc88271fba146c53a8b2509662ca4583917d1b560c0c3f88a2089671ee457d851b0d4e1b8419191850a2613445838b1b08ee154c34384b322d63bea31fcaad15f62c2441287c90c7e2ca418a8a5a8c7f2bec583892108ee1daa19ac33516fa1a9c7f888231f02016c0e3863f11822d34551851b211a05c4738463fa91207ac2ac86b3230a447c27782e9140a42347c4834f02b62d9c046433596fa1a9c0e38ff110463e0419a863f06a605c4559851b1ce118fe15986a70dc2479c32f8a67150e11dc811433585663e24459833485fb18fc39686af0dc22a1457d861d0a361bcc41287c90f722ca43578b0708ee1a0c8be8dab05fa0c046398800950b016c1b38b4d1612208c7c093f894b736ac58348ad86722cd223dc35308f51c6e286854a8c7f18fc23b8b77160e2a14599463f8c7e144c19189208c7f1abc35981c70e3607ac5e08323230a447c36b834f073e13bc2ce828f1abe18fc5968b1b164a29d42fd836b0fe518fe37182b3115a296c5db8bc916ee154c2fd86130c7e1a1ca1b4a5b856618741b391e729024d4c3f98a00915b2d448f38a808e371abc456876b0dc60acc38d835315e62afc56f8ff90d0e471a3b5cb2d0dc2296a38dc6af115a1b8c1598a85176e2bcc5bb85530d121c6c3b594250e892a1628d83671e65296e3578b2d1636296c55648ad96a22bec5598b4106ce0acc1a988ac94b72a747fc49218d661a3c2cc85b31c4a144c88f84a3845a37aa12cc2590946454412c880b167a128c12c8b7b174602cc5808a31016624841a78b5d150a296c5ad4b7ba502128a59ed1db04b12c4e3c5862b20a5128e12c84a323be2e8a54ac62d27492a3633a86d886230c44120938e84b3096450ac36f11df0594589474b9e3a37fc2538f2484b32a5412c45e58b4a0b322ebc2a311de206c0fb859d050a39ea12ccb1717262dec5d386a716be4de41b382b31526479c2f28fa326a62a343a5867f0d0e18a45cb8557008217040ef8a39290208ec7cb861d04b2285459e828f0bad2fc631482a325d91d0e3a18ba297272a4c5d38b9f162e18445c94be1a812174c6118fb696db2fc45b6441d942a489c20e8bdb8c0a10821ecc3d91dfd2f1e1b9944697570dbc4a44ba18d5e4c7a5cecc2b18492e6e6dd8e5902da38a25c9d48114710a267ec828888f70da423d8806971f42ac7234b758cea48d2538c1330379284e67b8a711e4117862f08f8314252dc66188c0303022f6a4d9c9b31c691d2633b874896db35ec66481751c29274672789d11e412d9e17d8cc716c70384a3846618cc22e9a45fc8bf1b3605bc7474b619bda06c25acc24505760772598cd31283d1d263a485069657107c4ea48e78be2239c2234b159dce37ec1818ea896274a8c63e4b0f83d60bd4582c6750dad2bfe2838af98cda19cc36b45c58b8a3b2a56dce031dde2b5e1818eb48fdf01643f74ad588122752527ca4f20992b366d18ed0959310344ea47278e4e3382560cb2f09b22ce2454ce6d115238c255ecca5018634b212fc40104be27ea19dc33b09b24fda19dc33b16e52ad659884d7165d288e040807908e5262658284d715fd229645284d909a62b22452cab509ae2af2410c82113111f6e45287da9303288c70c48a5914a26023edc8a51cd9175e2eb848723d62b6a2e2c7db1d0e347467845c38b8a170c04241d383a64d82548ce190a5238d252ec3511339295e06680c71945293e2f785f30ca9260673885271cd5255655f84d3159522a60b78d0686a325e41a889ac892714bc249928120c222a414c4493892614bc52b44938926140a408cfa905e9124e297881112aa057c24982b714ba13fc5488298892714bc5498aeb159a2d7c24989812242293c78c8db71e2612940858ac0949f3e345d8498195d62e6c9cd911a9023056c29789811021124e2498a4e930314bc4c0906106462c4c04649818a5e287c4c08ab9159b3c7c72b8aeb030a36e24c0c52f26f6189c27f866d0ce641844c0843f0daa16dc97d4ab98ec6277254ad28105312a4e51c8355162d2a46339901d22f60cac0894a7183123962537c1411c19204651c8b1704762c5c5d38b9f0c22204252ecf8f0531295e45489da943f2b5451c8351162d124e249848d091e36ca50ac0e31c41117622e84631f81284e1b490749423142c4e3445988b2114c05e4a0b96ce061c0c58d0893a3393c73781831b9d125e50a8497143d217642e8236935f142c5b748e391c64f820e2c365038a26ba19fc33f13e127366748cbb060633724e4cee91d560c0c6fe49bd961e2d6419c8b8e8b2726f42c989d093872ddc2698b909363050c64546c39bae099436141dba14609240ed82f293330284209802b2319) (ReplayFast.packedGroup 6 0x37ba401c21d100522b626384c90d760f7244cca9705f5222654b8aeb035920be01a8c4326e5108e21193ab24624eda40bc6690cda132240ac43323ad201e675880702fa05e465548079982063c6ba460781ba069430340678976019a303c607098d197606e86068b1b458c3c2425f84be163432e48038422386a3f3cca11a22060469447b3983229943d947cd889611ae2358afc8f6f28245068339142d181e21e86068f67392c09d813f1afd13861fa844d20b213823d2c4eb09d202123b5ce011bc11b6e5ea8c24858b33f46c482c51b491aae1338d348d3f162431b4685950e0ce453a46819c9a0604676411f822e04548e5811e89c30fd4270460787fa11ca2ebd16313d916c674d8d3a8b4b03846be45779b5e389c0ba8cee8aeb12cc714451b828e48d225ad25f045e182455544b39dda36ea21cc15709e50f063558c108623134c55a42bfa8ca10e4565843906220afc3de91db15662b9c1e0851506ee202c8c48aed15e2007426b85a51e86484c7ae4439862210e48ef8bc503c510e6188843923be476c25987bd0a2a202c5dd86ab07821a045b744b38f7a145422584b30a16134c36d44b38f7a2dcc34284d722322da221cc311057e1ef41bb8bc5208e462457d8b45169a1b8c15885550d3e1daa188c31115960c4450a8aad15e612d418882bf0f7a2acc5798ff910521c2c41287b90a2e1a9c21c8aed096618145598955157e14d44f3844907824a34573443986221ef421c84b38a162afa21cc2bf06222acc3de8af31ff220a4385895515610c4615f843906221ef459d8b91171a24cc41287c9171a1a1419d85b088f70d841cc4311857e1ef423d843906220cd47fc88250f62219c2598b0686230afc3de847b08720c447fc88250f62219c5b986851ff220943e4857686231ef43db8b4b0a2e1a9c1888b7d16661bcc8cb886688f710e45e587bd09ae1a145bb88670f6620542d84439857e1ef428f8a150aea10e47c68b3b161a0d9c28d901088730afc3de8a150aea145c35386e10f9a187440182b108f6181c41c860508721a040cb8a6317e242ba21ccb69150e0f042eb8373054618a473d93e50fce519c22487a50871181e303880314a20a3478546078f7a181c4014439814610e2303d221104a1ec443386071459200e3de85170d4e200c592881716420f04403481792360efc403c681160d200e3de9221104a1ec44338b068f9b0afc3de8a150aea145c35386e115f60ac423d8a810f6e2d2c151862925da2d042a9876b832e2cca2bac5751721175e1b985d68aeb285424087bd0ed615d45e18555100515d64b486b30c4639fc2ba8fd3176e0d8470b8a588ed70afc5a887bd1792112c28a876a8f6f488441287b110ce2cca3b5c51f17622ddc4e186db8f9a219a340c8670f6e279a2f4cb2914aa08dc5518a3f177d0afe91982be8b931a142d842bfa8ca0afa22cc05b14350afe50a8361057e116434087bd0a3e13c419d8f1c88b3519422c85c88bb30fa4227445988b21ef22e4c2bf0f7a285444c94650a3e13c43b583611e3916fe0c68f1a8933126453a457789ae16c215fc2bf0c0a115c8168dc3090e4e1405a85570d1e4d5c5c585c105fa4b4c7d242bf857e15dc9408a150d0228cc5869153171115de94087bd057e116628b8a1506c23c941e7c3cf0aee2ab21e7c35706a6288215fd28117224a0450a848106c21ef428f82bf02c62bac1e78969100e172422c85bf0742431c2af44598a3e0ca4195845904ba1b6a1e7c51f0c5a0f3c35993df0bd242fc05e855f0b7f06744ea825d242a0e6215fc7bd0a3e4a0450a848106c207c428385030cda19cc9ea85bf12d2201c15f85c9065611642ec86db89e643022e4c68f0b910afe15f85c98b8e445215fd28106c20afc2e482fb2462105c22045c993aa09742e486da8b7f19cc31683cf27be17a405e8d8b0ce619b44ea825d0b7e1b6a2ecc66d038627542ec480396ee2f0c23b86ab1005201e403847716ed201e5d686af10072cb45798b770dc60ac434588028fff01f40504775a462432a186c1fb06d6185c2aa82af0d4e201c3ff92d50eea12bc18648078c3e0dac157916f28f9183e34583570c1d200699486dc8f7b285412b476b95e60d5c52c468195960d5c519465f9f2a4aac0d545ab8b561a02307c55303c225d212bd46504ad179672c8cf702de38a20f1cb8d03c62d5a2d4cd091e4206346e745a7a5f611022c3c3670ef915de1a9835514310f3e31683cf0b7a4f8a17ec9390ba1095e12c8c6504ae0bf412c451b8c0e28ca25ac05b15e112ce02d8b728933016c551446b915a2d3a1f1c8db00b6234a17ec6050a1a205a12bc25904ae477c0e38f7306ee444c16686330ce6334c5988506859b071c38d425784ae2e4412b8b0d09322c3459d861d290228ca12bc25705fa09645a88bc30782071c1f184b31cd214240b981890a9a38b49cd8d0084af0bf412b82591696197c5dd425785fa0964235825715f62c842f28b2884af096417e846b066a12d40e383c10a361a9c7fc82cd0b0e209c412859d1a5e16942d485a700961d443dc825721a21434444860916e619b47328f490aee3f8c52a818b028220bc0ef823b27fd12d602d8bbe88d7183c2358afb16420f0428d86a70dc2071c1f18b070ad211dc53a83731e521a0c55683231de20c0417f84b48d0711dc157868b0f79)) (q (ReplayFast.packedGroup 6 0x237e2ae855b02d2312a00fcfc717ae007c2c8866b0ce21b6405e88df11c12ace33b90d0955b17c42f68657281a0282555cb9d185630540bb8bf28db72f5436d8bd102f63052554c6710cd64b7c9dc86d8953b03ec18245d98192176253bc02314ed0a161428a9986aa26b24c4d35513112a1e06f83b0950b2514a1084aa94b717c42f68a5b0ca52a06037806d176529de035811094cb17c42f68653073e296ea378656943747d467182029433383479783011ded176621885d8942f38ac72e816f19f5284e79585331e5d27c68df905e930319149c34933854e119a498cead060222aa3fdc7fb13ed23568fa8ce32239234e0178110917f07ac5ba4899855217cc2f78c290b8619442019444911f119c4e14767a146338c124429b8f021d9c14d431186222b02423c8bb075a4e6c679474386ae2672389ccbd1bba05d46b846618cc20c0417f8cb71bb205bc6ef46618cc20c0c66c8e3f02de3872373c0e5055519866f18cb902de376a32fcc0117a230940c68bf28c93223c53b45e79416284a2ebc5d71c9117964c08e308baf0c0c71f45d59736175c50d8d828b8b0204041832c8b633e4c373458d8a7606422bad2d714d1125e32b86590c46175223dc4f109250f16002801c867f03945f142bf8c921792142c96f12f6016c4bb420f83e6083a131c00f067e125c2e2420b90420dac423411f846e27c402d89a8801f0afc007811f038611ec1948f851eee06645128932823f047c50a82bf001e11ec1c8838b072a054c1968083044e082c451822d022e457c43f86eb1869082e1428283033e1ba208fca15023d05866248161006906ee13185b0823f11ec0078153065a08b41138235022e020c1ca838b07220afc8af83cf10fe3c24375942b207a0a0c469819b0ae9045e15f800f01be0f12007c20b001e197c08b820b001e11ec08a811f246224c40dd420b822e143c08b800f08f6047e940858c822f045c23d82bf11aa003c272804509d21b4435a8157111a047c74c8486823f003c08b82bf09ca23540228487057e003c08b84e5008a0e741b9847b09d228547bb888d017a457c0ad80e3079e396478b86610a563c9208bc2bf26e211ec2c6800f942a0afca2c820b022e11ec0078a86822f0afc105811f146a2a5c2f38116823f082c15f87130d6a047a389c20b146a082c44c82bf22be11ec54b90fd029e06bc263871300520cb41c48373046a081445f86590fb61d0a44cc47b036206b41c1889884170afc23d820b217e4cdc62e8f85250224cc0d38a1506c20e720ddc1bb036124ce35a893283770e0c6bb41b9837606e4a0146e98dda1ba49818816878f0f1c731411f857e047c51a4931a73643da48fc5271de522ae1838ea68c9319248fe8e188c9305c448f45a99ca2389c0b78cee89ab192499b84d483273944775818b1df106462d48931032606446594889911222ac0bf81911af124c667b818f1b7522267148dbb02f23c8226ac4d51ca119268538e508c6f105c243460792622c52107cbfb2822083a2ebced902ee386223dc47b26e20afa243ca850abd045e54b81171112472c08f92630c6e131a23dca15090e11ec1c981c3037e0afc10581990c0e4a042eb90d88c0f121c105819917b211ec1c9838d150230d41e78a5a8baf205c2eb926e890f0afc23d848714ca3ddc30381a707363dd47ca81650c91181e15f8f7702ca11ec15f848714ca2a04542855f070a06cc50b87611eee457c14c8607000a2862303c6070fb52a1e54283610abd2a168018ccf031a360a540c2bf08f64cdc7bb4a679cb23c942958f1694cb2a5c08b8aeb1f3628da531cca5157a333a52dceeb060237fa529cf171a0605ec7174a4b9e663cbc2938f2a947f0ff43ed4a3d8302373250dc1711af111eea32847a943308dc415890492eb06747bb463b8a4e18ec7b048ab9b9e38cc0bb8f208f4b282476e47098fb6105c2974699882e2c62349cda1030b391c0c28ee0852f386414b8d2c8c6f1aec5fa443b887618da2b7c3031d7d121e50c820b090e06641cd946502ca0d82243ca1b090d12de02a81c3037e308c12e83fd0cb1121e50c820b057e15bc2438055097612dc1ff8975054e0a8c1548c2918661e94554839b0366189c21e83610e12502c7eb86010d31121e50c897505460aa4243869324d1121e4ba820b05462864455819b090e2982455ca19036615bc4ba839304164cdc95581bf057e11e450a84cf079e1ad47928d4d1bfe36ec67b8f1509f6030c1f288aa92eb28641cf82bf073225d42b7909b037e107c27d401380263b4474f82691a8115be15f8a19098e082c5758a3d147e070c02a860508f60a9c6ad8c2308ce14ec2b7447b8416059450c847a947f01541cf82a314c20f346144a2da5ae1f6a50cca191437516415f4a1986de28641e7820b266e0e140ce8a1b0abd289644687a494372bac1054a1984160dbc0ce9000942f01148524a0d9e72402c2958eba94133b6c6a08ed71a6e388a060c0c10405270e2f78b1e92eb071c35a8045203a132c36e80550f592556313928f0cad082e7bb82be81830304105493389fa1322498cdc706020bfc6f449218e6601d208ac117022a01e497f4495843a125224cc499154d235635a811e91a72a5c8e592b72212131a460cd6d1b1e0c1c6d246818d0236b2355cf231d123c3c46a856084c7098c35548b385fe) (ReplayFast.packedGroup 6 0x155e4dc89d3131615a44f5443f9f8a169a060ccc30181108e22a8422875b0cbc2c3433f8a3e18f20fec2af03f9026e04d8abc822f020408b410589d2041213fc03d1815083e1b78ca883fb0dac3ee41f3838e31a20f8cf0d1aed07b633a8d64822f020c66a4105902e224a00fc67709fe007c3388677020a01bc08b81ed0a82233c9064117820a045c0f841ed820a279400f8a8100aa014c028855903d907c600f8a8100aa014c02886710cee155c2ac88cf1d06164448588fd1202240c2d08c8d1811045e00f81051502015402980510ce219dc2ac88cf022e14fc0f6c591164d045e08286770ce2233c035806f003e13dc2a74105822e041428681f1041e07b40f981050a1a007c13f841711be07f213fc5f10bda239a107c1170726045c1c781ed03e6143400f81fd91f625145d141ed83e6045c082850d003e17c458e9469080210fc0f688a703e31d2419f41ed8ce219dc26285f10dfa07c412c88e0822f041408b814d03d907ce082850d003e19c433b84f117fa0ffc57284ce83db23440824117822e0414286801f0be217b43298649186e251c64b8c99192214a448b41178aae045c00f81fc822f007c2ac85570b9e299408b83590e92007c2f885590aae173c2f6865704fe19c437e85f5020a19dc28388ff12d5045e00f85590aae173c08285f10bda195c9d3807f0cee043c2834105822e07b43fa8105280a0e4c32f41ed8fea04142ab855d26c2105c1c981170be217b432883ac822f1fd4082850d003e51a43a49012820b045c48a8117020a07cc2f885ed0ca60eb2082c1170bda07b42ab801f0ab2173c3fa850d0be2195c52d93a722aa04141cc41ed882e07b42f685f10caa007c2ab855915d208dc9d98c9883db105c42341178fea143400f85f10aae17b42ae85eb022e19ac32981ed2336083a335c50d0fea007c42393a70e92455208bc5ed0722037c20b86db14d2466c08b45eb8fea143450f85eb003e22ec01e86710be219dc33c85ed0cd61bf432981ed03e2325c62a8c0719322f7462d83f3176a245c06681750276146428b8c1d0f56313c02587150e2e1c8c39a92ef100a2fbc61e8c128bd71fd4286801f0aae15642e7884714b64e9c11791550f2617aa50fc50d0722037c20b86db0e9229a23fac7f524f1251664b8c370a523242473c6510c911fd63fa8677266e141a3fac50d0fea105c93c47f58be217b432b8649803e1fd464b8c870a5630da1d6cc99003e22ec1d686790aae15644a282f90c922b720fec5590b9e296c1d041f38cf2155c2ae81fd03e517ae33c85ea91bf3f0c32f48d18cee228e8f78506908f007c2f885570bda156432b85ce83fb07f417a46db803e17c42ab85ed0ab2195c2e78aee8cbf22ec2ab8c6f19322f744938c448c9331bc60382cb188917ae17b8360808b1394022455b808a1d52192c89704d6250a0f6c1ed11760eb42ab8a8484c70c8c50f41ed8ce219dc2ab866b045a0b8c0f641fd91760eb42f6855d045a463200fcab3003e07f40aa826321a6003c33c855b06463e3c338866b0bd61b5c3d680232449098e2ad81fd156619c433c85570aba19ac1928263067e0e5400786d7174a0bca131c5ed0be2195c13183230bd7156c00f86710cf2155c2ac866b11a21b5a131c32503fa2acc007905704c50c962ad801f03fa05545598679064a03942f543258cf22acc00f81fd0ab6192445d83ad0bda157413182f505f21b4c192918c84c7156c2f885ed0cae07f400f8ab311760eb433885f50cf2155c2ac855d0cd6003c0f9915514d24f6c72080d90dae0e2c87f834526ee098a324c15501be17ae0e68f8f001d156e00f81fd1566011456a801f156601140fe86710cd6156c56486d68ab717c40fe86710bda007c55983930cae1bf402285590ab6410c2ae86d325862ba45b5923e83fb007c0fe86490bd64b7c36d45eb8bd6192420b88470cbe4cdc324808c908f2b8c617465f803e472c0fe4649803e07f40a885eb08122acc02284f283fb07f432f85eb27362aaa0fec6492502211c5b88bcd0bd617c487281f1003e2acc02281fd04b21d2428b8519009e239c46441fd8be243940f885590ab6007c55980452086102433886790cd61d8c223804f01ba237c1b083a703f9211e20b85eb908e19c433585eb0dae0c8c4514847908e003c2f586710cd644ba423c01f156619c433b85590ab6211c02284e90cbe2aac53e84cf07ba48c47ff4847803e2acc2f890e5148a07c22f5c5eb0cee2aa428345eb803e1b4c2f886790aae17b42ac8847003e17c487281f11566293432f8b71008a17ac3b14a4d803e17c487281f1081a2acc33886770cd6291402288cf09d62aac74c808f155929162f588e18ec6325a468c2f3045e4f6a451d1cb003d211e007844305ee4f6ca0286568f2f08bc179401f803e515a34ac58720dd007e00f83231145007e338866b0db2007c34a807d00d2039c64190ba8d2b2acc338866b0db245ec007949c892307bc17b401f8cee007c27f43af8a2e1464464401f8aae19c433586d50ab21b641d78797220608d458e909f1732007a1d7cbe515c22acc33886770ab2156c20b8a7d114e132412c83af25f642ea1d7c6770ce229f426488a711760eb42f8855711a210fc2c891e916f223f45a98b37075e1a5452680ed17d22fb45f38bdf148a2faa086c4910219192632488472065))) (q (q (ReplayFast.packedGroup 6 0x95a2bfc96b02d515e68bb9231013915ce9188d4082ff3b84711817f0aa33b3c26ec391070e40da23ed0291da111c611a8c2288df13c43ed44699a16333c2948d0688bf072c0e480848753193c2a8424b89ca1ad412590850cda260c36e83a90cb211bc23880bc8753139412586dd04621ad4842866d13060cac2868c530751092e28684e50496172c2e685b7158a152c62886de8497117c2a341c188d211f42e685cb049613742728ab7137e070226ec5eb04971434302846904962d0c26e855101be11f40e485728497137423e85c108d2181427284ef1686143412585731f16141433e80e11ed2296a2a6c6b100861c1a26ec50d0f9d11f623e876d203214343e7806b00da01bc5b1447da03211a428687cf0aa213bc276847d00da2d8a23ed01908d214342a884ed0f9e181421080e1187608ac99e83bd005a431a1d4c6dd072a1542199c57f11c90b0e24784dc84e73ed40e88fd927c504ae20684830109010e2fa837706ea0dc4139804310420ccc42084f102564ca41d491311f6104ae1bb80430666418413984f110820dd41b888210bea0e241c2838d218228a4161874d02560ea2161cd6906720c544c8412b86ee17d40218363051e0dd41b8882104e6164c357823d0b3a0b0c23e812b0a9a166a161c61b03f63fba095c37700860ccc1398375071a0d8c51b890d02560b0a1d4d3c112ee11f2095c37704e60dd451b812b121a0ea4021833309e221041b888210bea0e241c280e92652105c7508959139a103c20a822b278227242bc847d03f639f475e89271d6d0ea61bb80430666418413984f1071a14ba199c04304e60e34199850d0752054492643a9871a0e1428681f086670e3438d40438eb60e3402182730bea1d6c1c4838506ee0dd41b8838d06c60ea43aa81e506663a821d4d2810d6225c436c86dd22fe1a3c2ce8a5d21820ea2199d28105660a3c15482a718f21d2452e83330f161d444f18979181e2672139d2610eae09ca23ec9e906722702139c375121a28dc86b85f5070a0ddc1b8838d00ba09cc940896f20c213ec1aa90c084e7435c1ba890d00ba28dc2fa8389070a0ddc1b8838d051e44c480f827308fa18c452e81eb11be28344ed463194ce18c223ed06109f611f2161d13109f224f43ed89d9130a25cc16189d68c63261413589d68a9b18c4424844480871ac4286871b0a9a13fc277866d008511f686b86b90c56189423e87da927b08dc5d1801d0fb521261bb837504f231c47f24757a2621d6c1bb83710d72435c7bb8479071a1c6c2718bb913ea303223eca2308f91d2663c86b1127917d61c4838506ee0dd41b8838d10924a043ab85f5134a14344d387491351269e4b88550934b24347f5805d1352269452e8f17089626823a4c4e5003917d642483890d6207ac36b875706ea28dc2ce8377070a0dc41c687490036144c59092810bea426453a45f58fd21c3453a81fb0be91d2635887488beb186c2fa493d83d645fc3cc86d702a231fa3abd3591091166e35b86252782166c2dc83db0eae251a3a6c2250e9923ae3ed889191222e8a424c371109244c4590489181660a62424c37706ea0dc44bf837706e226ac30d81fb07120e141bb8371071a26b47d089a726ea1fa438685f58bea2a123adc37706e220f41c4838506ee0dd41c689b7151a21243ad888591220ce44424849927a0ce4475475b847a07ec30d8a850eb61f8c42b884f1f424dd44244a8da502215a4f8c9f11009211e35a884721492a161cd83a106c639da4dfc05121610a6614c8b01137e05944df829916022a065d5800e94fb0d6ca274299865e29f414c928116bd29fe00e917e94fb26fc8af825891c31ad447045498a1a152253cc35510ed1d368fa874c886307ac35a832322f61b5c2758c7e80230324218801094d7270c1434a65888a1104316904294b7196497c83a092ef07ec75f447d88fa0ff47d390bd282925c640083a086fb0d741be45a78b4e08da4b7c96f12e20ce4940897691e73e8447991ba949b024c9964a4586e2073a50fc9ad13e60ce44e349f5a77a19224f2c0fb212e443483f49818d6a07ac36c82d711c125ae82783a08c870d641ce401f803e190a4a3c01f130122fe00f88be896b007c25a4945803e502a033c01f00cd169600f85a48a37007c28d47d3803e1f4a20ec01f08390b8600f82e0925b007c82e4925803e4e3a48bc01f28a1245600f92348f2b007c3ca490b803e33e2480c01f1f9d23fe00f892c91fb007c62c4095803e025247dc01f2861239e00f905490a7007c42942e9803e0ba2470c01f2481237e00f8d9491a3007c6ea48cf803e4caa45dc01f2285229e00f92189127007c8354847803e4d1240bc01f26351fd600f89248fbb007c9654271803e09c23d5c01f23f10b6600f82d885b7007c16d4793803e4c123a4c01f1f991d0e00f92a48dfb007c91c46db803e48da34bc01f244d19f600f91d281ef007c07b45f7803e17da33cc01f0cf919de18f832118a519c65358a7f067229e2335c1e10e89197e2f785f30ca119563a189788c9300b401985d08c7b0d6449445f5847a08e44b74161a57205822f8cb2906aa29522abc55713ed17b634b8bc28bd7147c3de45a790562c0a2d0c5ef2319164603f91ee8b0f08a41034569933e0c544fa443f8a0e1114947847f0be610fa2aed015057607522acc66f1519) (ReplayFast.packedGroup 6 0x1f042d7403f807e388c0678df31dc6069c7688051001e07ac00c8e470312028c00a8ae51b4202740c184171d9e3b74295843304b212fc25c928520ee3f5c05540cf801e07ac00c8e47031200fc71180c5002a033c76485f5082e3b740868edf25be36840c18ecf05ae3b8c623852b11a23b6c25d8258821b00647238189019e3b242fa84171dba04cc06280150a660fd412c84a10665033e01f8e23007b0c3c08c800f0032391c0c4803d060640dc74f80cf013a286c13e82810d2d033e77180191c8e005496f8edf0a5209644238ba326aa0a6201fc019007e056c05181ac807f2b940ad8db100333b8c04c8df3007a005401f8edf02aa033c6a0804f01b200640d189ed010a3b747688edb080a12bc76b92e70f461ce418088051d9236841839225194e3a7c017879301ee4b0c35d84f0819f00fc76f80991be6005406784a1095e3b6c1ff89d4819f028c086803f1dbe033c204840507fe1e92067c03d04ba043404c80a3036a37cc71180f100aa3b6c21b81370e6a033c1c58ec8826f1c943d092ef258e24ec672827f1db904362c7819b1a82043476e8cbf007e3b7c04c8df3007a311c76d805507fe0972086c19d1da200fc76f8155013237cc01e80e7081236f41838e9e807f02646f984a7026e00f400a803f1c4603c403a87390f8a06fc2be8edd01ce0f0c08683910b210f0e7648015013237cc01f8e230afa3b7407384a7037e03c403a87390f8a04dc01e810d078616462908ecf1dc2105c0bd8ce48afb129c2938aa0878702646f983870af9062e0e892fc807f186c764815326be00fa086c4d104b223944df83e5010900fe0ce8ed10336350404c8df3094e134401e80151b4203bc01f8edd01ce04340428dbd137e3a7c1418269110d00f61e1830f007a062c04c9036831700f49f983c2807b16446d0818b1dbe00f47118015033a069c7238df31dc6062402fc03f00bd164601e85911c45062e0c5803d0c62388a0c5c07f0106005427d803d1c46391c96f8da1031601140c18ece8317391c01e8e231dc6062496f801504b214ac02fcedd082e027201ec3c3002a017c0c58e47013237cc09a80f10d260964250811d0e721f1401e8edf1542239476e83f104fd00f60c58e4701320054349825900be056c382803c8d27062c723809900be056c01e86931dc61b7c76f870589761c141c38ecf02ee0ba46d04705a46206d2349c05f0d263b7c77186df8a42149c77084171db91a4e00a87548317017c0c584170311062e0c58edd0a563b8a0c5c15b002a3ddc12c405f99ca0f0c8548e47013237cc1808ed102f6017a067c0991be604d408e84af1dc500f601e818b019d09fe2098ed6831702640c540cf807a062c1e1830f019e09fc71140cf807a3b840ad80150e0a182c2d8405f870e3b3a01ecedb009a0f0c106803d19ca00dc02f8e47013237cc09a86931dba033c1f487110c621c7c71192c70dbd1a4e1e1805f1c8e02646f98135007a339401b8edb081e3b5c3188e2301e21a4c06186df9a82068c2be469387ce013410680150e2e1cd495d811d1dbe12843aa46318786186e04c830f04ff067481b405f807a339403f816f1c4647bc04e403d9db60f0c20b841b1dba3b5c02f8e47027e034c13f803c80bf3b6c1d183c3013237cc09a861b007a32fc0cd8ee300be388a30dcedb04ff10bc771403d809a0fbc01e820d0e221e6c175807f01060054979931104fe4e8a1e1c3c31d9117d66728e47013a2e3c0c392cd1d9d166e5728da087870c7c00740998b26166c76e80e7002a253c7118da102f2026420b8ee0821b36841f2840908060ff476f8ed71db604f41d18437094a0f0c3ce872b021a17ae160800e8b9b011427d459b8b2636842cd83911d9204ec1c38ed108a2388c01c814700a200542e681cd033e3b8c0038d41197e10cc8eb872319ea3b942f5822905fe3a7a2f5c0851eda308c2068a091db6129476f45cd8b26114406f80988b5b05dc711459b8b2636842288e2302ee3b3a2c9c0f32449061625f84b905b50056286818b0a1a00546f98593030a06642804185830a3b7c00a8df30b364814711459b8b261434a354593802a37cc2868ee11536388c2c981791b41164e00a92c11be506160c28da10b2600546f981c722ed164e286886e88fb102c4fd41858a1a3b840bc8e23030a00542288df2830b14340c2445181f606648a44015802a14340c5417f84ae4ef453292ea802b147c00a8edd08fa388c078817f0a823b8c76f84a707ea177c2288da1192605d420d8ce488a305fc2a08edf1dc6129c23e8e2301e201d439a87250a3e005476e814d0b263394067845101b220546a0445187ea04dc02484a700ea1cbc91187350f521cfc10692d908a23b6c2d68c231dc9164e0a68a8682ff11f408c817e88fb11f42c7d35f1b4111f623e935f1b42005476e851f0a823b8c76f84a70b1e350440287350f522e022c7cee326be368476e92310fee339421580cf07ea129c077844d12421e9a23ecee1031e14ec67240158a3e15142a18ee31dbe3b8409b84a708fa3b5c24683f10bbe00542c7447d8a863b8423e8da10826063c672447d8a863b849af8e2302fa104c672418b9c8e062677081b70d26062c0b981891d9e388c67292cd01ea1f7c0db869308fa2b946f9447d836e1a4c77081731c46062c76792cd08fa0cf477185251f0a)) (q (ReplayFast.packedGroup 6 0x842ca4353804231ea17dc02118ed0a4e010865a84d7008463a424980422aba0f9c02103e5070601083b8836f00846334183804224e2089c02118c1035e0108c52819f008462640bd8042312a042c021170501be0108c4280db0084620406b804230ea034c0211865015601087f880a70084614405180421742027c0211f8100d60108034804f00840424025804202f2011c7af004a14ac0114025804a035c2eb40258ed6378a011c7730d020c04459402180d226dc035804f00aa0144220805300460084012802700da20fc46688cb001e28c41be88811162219414a835504d501a6027805500a21104034806f17a62322037c04f00aa0144220806d107e236c027805500a21104034806f05f6453c2d6406f801e01ac03480250a3e095c1ae88f280d7013c02a8051088201b446c406980d201ac41f806d80a20a4a035c0510cc501a60078051009e015422089bf0eca451444688b517a60f8a028c0cf28b201ac0c180cf00a2008c01080691f3e05aa034c069132a033a035c0690a1e033a034c0cf0a22060c029806900de033c0db8845109a01ac036811310b60a1c91088250f620144377883b10ce210a0dbc18300d601a40e68023004205ac12485028307033c92a800e8227033c029806900aa013c03789931fda11ca067c857019e01441a992a2819f01a4037805308e6033c0c188c310ae014402a804f17524a8c0ad8d86819f033c1ac81c0819f014c034806f08e60144067811306b5033e035806900aa013c0e680cf001d044e028806b00aa008c0278113019f4c9489a40518892014c034806f036e11cc067805086b718dc4e840cf8306003c067925500a6254c143896911ea142c435891080a30144011802102d60cf47fa885686a7147c0b28352836f147c0db836f06a74dc412b41b780a2008c010816b2076215a028c35300a206dc2a1860b070e1bb20dbc05106a6014c035806900de07347d5800f12ca466a028c353036e0d8c224805300d601a402a802300420094027806f00a207347d5838b001e0ddc1b9932512ca0e341c384471f8a005430685030a12103c1ad8375137e075452382f486eb014c14392950a72209c28b8fdd1206221c5c493dd10d10d6e02985330aa2255a028c35300aa014428f8545098e1ef442b4249882e09221a9c06900420284124432594e63d8a17dc3af050d0a4e02a804f17a50a4635e87f4850f0964055424994ee28d2067c06b00aa0144037888d09f6131a029c0690042014c067928106b629f4568902f014219a433682490a1e01b4035832d001e008c089806900aa01bc0e6894b1122453c17d83a10fb60d0c3a14249801e0d6c940806b00d201b4196850f039a0e6a067c053142a215a029c055019e014c35f9281123620c44618897128608f443b8a790382215c160909109ba1ab41d6832512d252242b9905b05260a443c58135063a1f943c0874f177a203a029c05310ae202c2d789688383003c42b405395a2033c029885f0382218c4388861136e0d4c18a894110d9014e568806900420284143835500da01ac1968023001e05ac0898053009e0144124860706ea0e4c1e2872711090f161b2883686eb014c028866116d909265688021004a09240078603070218942fb4287801e20f2067c06b00d2008c010806d06ea0f14151862906e602840b581c1019e230c22d928115a222f4089832d113e0c5451a88070a8607320e0c87b10ee4a042bc40cf86ea033c4b4928112c60ce447c40cf878a0dcc546806b00d20f141b981c1039a013c011802102d60d8c02a85af175216440678ad1109e20ec28c86e48383013c15180530c520a1c2f7802300420f141b9816b038216bc28785b08beb04cc53745af9186016c4ae45ad80aa01442cdcf5f16463d322c8c04f00a206b441f458f8f6a1bca2bcc86300b621c22b9c8c31282250a132c2650029137626e88968aa30a5443d453380d601a4036806f10b60dcc44d44dd83f6250a1e2c053009e51221bac625136e013c03682a306ea43fa1e1c61311ad0a06356874e84ff04047c3816a84fb18246a741a3a67627ba0c4c9290ecd06160f58c4d0cf1060e02780551fd905ee34593c482db003c4cd41378c6a15aa093ca131cb901ce3ee8072823301144c0410d928a245a067d281112102ae448928113b502761ac82b51d4902668bb812500bf0ae417a403d81e606140944019a5ae01140f24015807a391c04c8551007a391c00a801900be36845f1905719ca05ec9b28e2280bf017c767809d031a339204ec03d1c8e017c76780df217e16b202fc03d1c8e026426e403d80be388c01e8edf003200540c492df1b4202740c1841724623b3c7718edd1a8210cc29589b512aa11044ec8005078a05fc4ee833d27ce528c768405f807a3b7c0db801502b62e3c02f8da68147127c02285f880bf291c01487ff10a500fe91791d6807b06dc00c8ee3007a12842538df326fa36c404e812712d62a7201ec0151dc614a400c89cb09a200f46f9803f108e224201fc189002a017c6d0403d8312006400a857922ee350404e841701463b7200cc03f0032391c8558019007e02ac6f985f5007a3b2201fc03f0ae502ae2cd803f1a820694711801902da391a01fc0191c8e00540c480cf1be63b8c01f8edf0a52096425080a31dba105c572809c814714a40a083f511ca) (q (ReplayFast.packedGroup 6 0xd6c2a78286814f004472c8f250a523c742958f17081200f428f80c4802f034c00b8f16807f00f40088d310cd900f60088e591e4a03fc01e8f1d0a52029c78a84c3098200fc05780b3283a2a5c5d180f303d60b6c36c40af9e4a004472c803d1e3a14a407f8298807f3c940088e59007a3c7429480ff094200fc057814101a6258405984e0814f004472c803d1e3a0504792852901fe128401f83eb11ca1efc3cd893b1e22029c057cf170826103c2f340a7894200fc01e8f1d07d6004472c814101fe3c9429488e50f861ea4069844c807b12f478a84b9097e052c07f80111cb23c9409c80a7015e14ac2928f171e42102427d80c7020a00f41f3840f1e2100f635f804d0296004472c803d1e4e1b4c0428eeb002a08742f58cac807b052c00881251dd600f41ad41258b3a0c3c36b81eb001d0416065866519ed031e25c92050a0d02be008866d015e3c5c0088e59018e3c8496f8417048502be07f80ab01fe0a640598ba3007e12f478a84bf097204e40088e5901a604941068a25089202bc336800f020a069c3fa8b3f1e120d9c57b4139807200ec1708dba824b0fa4026931081ff00fc0088e590a3e03fc78b854f01a612f478a804d07d204946dd803902724c4400880ff0a9e138c0a5820d004e04ec00880ff0a9e4814336413b802204943368487034e03841ce412581fe00442a784bf05d103fe008871b0a7e3c84063c0110296396432d835a814f052c0088e59027e04e4775803d1b75005e22a8016807f0044572835b002200fc2158f251e2e153c21780fe807f00fc0538259007e004472c8f250a5614a478b8f1d081203160a584f2814f2b940088e591e4a02ac295835b1e2d00fe0088e591e4a00fc0538f1d0a5202aa053c03f08563c9425e8f15085e10dc78b8d4d0812025201fc0111cb23c9401f85291e3a12e413a8d4d034a141a01fc01115ca0a640598ba3007e09d46a681a50ba900fe35a8dbb08563c74a0e848f1e4200fc3cf8fd51ee244ca01fcf251e2a10bc2078f16802f034406580c51d9e33dc6a68d25083209c2008c593002e1c8401f8f171e4a004478e8527015600fc78b8f25014e35342198011018e151a053cdbb2462029a091ceed1c51031e0088f1d1b7604f401f8f171e4a149c00b84a11a9a03240638cf7083650744b040c79b7605d433b40a79dda19da01fc017018e38a4092803f024648940458dba807f029c01f4125818e140400b40df887a3c52063c0a701ce253a053c6770a8651ac00bc017238500fe0a390d2802f2a6c71480111e3a3c940d092c11b76222400b803f1e2e022e20b8eec80cb103ca0e403f8a4e096200bc51f001e45b412b40118022071c8bb91490022150407d88888023051c06f8011002e048c86940178022102462884511c52037c25e84a1028e3c94092819f034235347848275002e48946dd40179a9a039c2048f15020e00fc00a80c7002e0fb4793812b001d00fe11889591dd60bfc757401780723534045820d009a029c01f8723002e1c5409d8eeb046a08c41138f2703760f24757401188a238a406f84bd1e2a12847928f1707d210bc032819f0246353469b80111e221f1c28e8f21244a106c25940659e4a037c25e8f151e2e10bc1f48451009a12e425f84a1028e41cc8bb803101fa36ec01c84f9071a005406a86671e2224ec3d1838b1dd6088409d80648ccf10149d4866709f513e67928f151e2e10bc7849285068e1a0427c84408d0326ec1b389a081bf051c06f812889f3036453440df953638a406f80f3096509d6792842b086e03fe4838f1481bf03fc83280df01e603f400782f5117213e2110ceeb0426087411082190cc23abc7678f271d1609d4788467788a238a2330ceeb0432198474542e19d160b8454b466d95ca1752334c3011e11199606292311a99198e292852b1e42105c78b46619dd6084c1108eaf14863c9a32dc17323de38a22b6c2b905e512a62b68ba484eb09d432d83951dd509d61dc8f1d01ca08ac0a680f301ea24640428dff1c524a0c78a8f1704ea12a469b8d4c8cb70c3c01480310a723b32324c31f14be0bca27cc157074e13e22b8c22f0ae24c848fd45cd8c6e15140aa85cc80d308ac0344637881215144ea4631803e4c5227bc6b30d7613da30dd19109e5104625087c111c9075e1d2932708224bf40eb85f687bb0894034403f886e00fa082c89121ae457c7bb935908f21ae4898927d0b622794267810507b9184e2ce93d682c305a401a40f181e223c20aec15d02c116fe7928dd1031a342a231cd050b7e372a152c37d08c602c41528e6714d51836306925514e91836007897e8c17516453a40bd82d202f22ebc62d256911864e18579272d108e154837c84ff118421140f781ee43f2010c02104fd0616010818482570084095445f8042117a2e8c0210cc910c601084308b87008433b45b1804227d22d7c0210c91058601081608b5b008444c45958042223a2c8c021126515e6010881e88f7008423d4573804220ba17ec02105f90976010825c8acf00842e1445d80421172075c02101d5154601088a0874f00841d344938042124a233c02108cd14e60108ce68a6700845c3450f80421db226ec0210f59116e010856687c700845b240978042025a1e2c02113f90ee601088ae875f008441a43ad804232021bec02118fd0dd60108c7c86bb) (ReplayFast.packedGroup 6 0x37e2091ccc31f624ae482387fc823b0e4c006829f04c20e4c1ca838d023a0bd43cc8675290a1bfc098842c823b041407c8395023a0b2c7428ecd20c63a9c0178307229237e208ec393072a0e3409186f1023a25b495c901b20c614ec742825519dd048e870899e820b03e41c98395071a0c040828069058e048c092863d2572406c831853b12da379c12a8cbc824b0414870810500d203e416383950726048c18081250a76063465e413186ce27da092c395072603e403482c7023a041414f879902460c0409283311bb90496a4289ac824711448e1805f2036436c08ec98f06ce267a082c0f9020a0b1c034410585fe0c041c98395071a041431e92b910e6330c4cf91b108a237c2082c393072a0e3408e83651012411c4be8fb1020904761c98395071a263c3a6810580be3ab207cc0f9020a0e5417f8dae81f3365c07c806107260e54072814712b208940e6800f0e9a0bd410386750cf622fc1e88117098902fe05f8d70820b0e346df40f9871a03e46df40ff9f424a047e980c481f335c41ca80be81e723040798d91060635ba079c30105fe35aa078c3cf00d103b699b8aba81bf44fc20e406181be01841c98ff70129037e0e3839300c240ec32a800c81ab0e4c81786e681972b5c70140c99dde3cbc3608f34818f14ec14540c5816605b2061c347057a4522059c2c5059102561e7800c80eb38ac0bb8dbe80c301d40e481c7072603941ca838d00be02548f7806112520bd433a87010165025604a838d12920e541c981c700be01d40e4851f01ca030c35f8061022215b4115845f00d60f943fe8e031c563ccc0788f2e8187017c059c74d04162b6a057c1eb0dfa204204ac38d275e1c0202fd17700be4522045c4ed012901d60e4806d00ea0a7c1ca839300ca022c232860907761082045c075053e0e541c981c900ca022c1c6937f00da071c2a090df00d2025414240a7953225e204ac5c70db9022e03a829f03920e4c1ca8fa100c901d61c98ff7038e1954034c393001901963cc8111005e4d842b6406389560d5458d4061932e2c3c241806a80ab48c47228d15035500fe35a80450db100e620689fa801b003400881051cb1004600680391a9a030c67b80c91e2e018400b8f1d002237fc01f8dbb01de04c4792874b00ea1ce43e28055082e3c8202ac521058500e6918800d19ee033476780111bfe0e54775838d0cd1003600b8f1d00c600340538f16801b00346a680630a3e005c78e80111bfe00fc6dd80ef02623c943a585290a4201d472c8f210e6a1ce40738065082e1f144f88cf700aa137c160892b0636003ca4e8eea801b018c28f80171e3a3c942938f17011600341f283eb01be0252006c0171e3a018c79285271e2e022c06e85291cb200443a58dff007e36ec077813100720124057842b087a3c54059893b1e2201a400640b3802e00443a58f1d1bfe00fc6dd80ef0f461ce403a40af807e36ec3fb91e90245022e00b8f1d00c63c942938f1701ba14a472c80110e9637fc01f8dbb01de04c401c804900ea1cc439a872b00aa1c5c0348f110bd648b2034c403041a19840a9802680c7004403180170e95018e00b8f1d002237fc01f8dbb01de01542ef8055002e3c740088dff007e36ec077848f1e421cfc286935480ab005c78e803f07ea0fc41fc83eb1e2e3c447938f1506b615e477580111bfe0c0c0eb8eae802f005c0578f14802f0154034803f1e4a0d6c78b808b00c6396400b851f002237fc6dd80ef026210bc257811d0e6a1ea422640af807e01a42ea855f266e022c00a8211043e085c7578f2703163a2a045c05500d2396400b851f002237fc01f8dbb026200e4024835b1e2e022c38a874114e1022e1f78f1100d200fc2af841b13a101a602a8541007e16344444055811600446ff803f1b76015420283ff1e2a01a440284af1e4901a67888f17002237fc39a87a125ce3c9202ac08b1e2e00446ff803f1b7603bc09880af02aa275427d84a10d7e047439b87350f060154775806906063abc1ee8015043a0c7202ac0111bfe00fc6dd81310072012402a86d3002a3c9c06a83f7111501a616080111bfe00fc6dd813100720124775908f00d2005406a821d0e2e4c341fb8f11143a3c9a057c08b1e2e396406980111bfe00fc6dd80ef0262157c7928663050e1284834408b815e38a401f8dbb01162222057c409007e0d6c0aa80e7004e07340ce800f198e0c7c1cc40a78a4e3c9201fc00326be00f691280f90a0d0036388872f00e9000e72c8f250006147c29585291e2e3c742048852800700340558003053202cc5d182590d6a0ba2006c00302a200446ff8e591e4a0034250811125be0ba40768e29097624240b98f150e6a3c8415f87a10a7e106c78b8f11085e4bca006c003001a3c92018c649004d00360a880111bfe396408892df05d200c4076800d1e2a12bc32d82bf12123c8420b873508363c5c3d092e71e2100361ff84f72085000e38d80110e963c746ff8e591e4a04cc0558259098e000c0068f17081e105c7888cf707e2032c199400d802237fc78e874b0266034c1fa83328007396478e80111bfe04cc02485e7007a104c1fd8f1701a60fd447287bf0f861c7c39780750006003438b92c9041a19846a6814f1b5100f67908f1d1e22123414c4011802200f4053803f015e4df438d8258815f00fc053803d0022))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c1c2900f00960a9c0088891004604e409940238ece431c50d80fb1122057c3a1802282730d641c290c705460aa4008816b0272205ca0f4139809613c423c814b097e014c1db818482671d0c3ed413180960e7a01dcf77023200ea097c50d08d202aa092c4e5059900ee8af86b502c6057c23c818522f61d7c1918033148e13a424180e505e209740d38373011a133c2b98189007612a434f85f6824701bc26540e38392072c00885670cb102561b08094818b0c8c02580c507420394610850f26b2098407183810c7a0ad40a6834b21a6270a071c0c50646039402583a11842137457f40c58646031457c90d10646012c06286dd083e046407188f709e5038e0258323024603140f586dd02321b5c35980a305821afc17b8125210609848fa89df083e196484f860507c204bc3aa80e2825f427c20f865904c2186c3aa812f029607bc68d802b265a0dfc65781310d861c643c1831d04ca1f9a098cea7063a1e0438b8f371d8904960258323018a196457c840f09fd048e191804b018a196436e841f0b9903161ac834f26b24a0406285b7024503161ac8125250226b41a78359024a098408c804b06464d641c0839f0a1e4a041b480c5015504962db8359069e4d649408123250204643de804b064613741cf836306b20d3c062c5b70d52187c2ce8125213203145c2908d0a2e1e32092c61f0fc21f8c7c08825211a474437c41238b3a048c3f090991785048e7c0908d1659047602583590119035623f83aa818b16742db8b0a80971534025800f054600ec41c868d2502155a05bc7db0155028e3378b0480eb1a543be404b83d6035402582a30c0a028c03a86472652103c36b90830bee19d40e982f680eb0a9c02580a30c7a01d401d80110552031434682a31072082405b804b014618f409140b787022be436e915d0a0e42fc0118ab9016e1dca011c3810045028e02580750076004415482a7018a0a8c08e80a32616200208ec5f90dba40742e085cb0ae2141c1de809d2779028e30282a9138a10944a388f7076101d600882a9054e012c0628075023a1814092885301460544985882d076248a2092c0d500760044153804b023a20e470581eb0246283c57c86d70cea0bdc0928743081e09f40e941258cea0bdc6fb860503d619440928f9903d250f420d8183146904960f7803300564ea4863922882470a8c32785c10b96251c4e28c1f0ecd047600882a9054e012c062803b04b21b7432787da822f1b8c5d041059eee10fa080c011096d03fe007865480e7233c03940fd8066175a07cc22304e503c647387d281db0694874407d80fa045a072c39900220e6a071c0e31331037e370830c81870ed45f040758076012c00882a9054e031406180e511fe01d436e85c103a6251a03ac1510bf201d2061c04b00220e6c1b780c281ab037c15482a701aa004402580c5007603b40a885f900ea472a076c0df002207c2072c7990b822c3a06fc0e500223e541c280110552012c7ba80df0c8a2be428240e581aa012c0a8842315f24b7c28240d58022012c36e864f0a5a0aa415380c500760a1a062c06b0a1a0ea436e404b855200942e5804b0cbe0cac1c4838f018a4ae41a283490cde19d433d81010aa242840b040c586460e3c061404b8656164201dc2a705521ad451280c5004a172c98e803b07fa131201dc6b505520a9c51280c50656154433782a3004a2e547d885cb263a0e241c790b50862259c12584a12502004432f834501aa00ec2f2812721821204198836b0c1500ee35f885904c63c047298f031d0e3aa4783814101a600ec10d804b26310356007910f0991031615382a9144a10c400886dd0c8a192c06280d50736251464f839a81ab4a0400880c507360aa4218836106ea031615482a7144a1b741be82a3214a04841c08353128d030e9408094816724fc71a40659c723982030ca93185a17c402d8690802300440a691ef072601840728011029a07341078065016603c205dc5db004d01960f580e5002205341c98395071a044457286fd0ada017c11582d512b2445403240b3802205341c98395071a3e845ec811100ca0ae42ed4075a1060192034c085078a1b7202fc93115b5004607c8393072a0e34008806900be24c422881771c3e0bfc713405f80be03e407281bf12b208941c98011072a003c0c6874d05ea0bc449480fd040e09dc33a8e61022e3e842da890b0ef217c2034c39300220e34076839300220e3403a405f87260e541c680bb00be01a40088adb04de0d2429d8aba80d31144061405f80be0a8c05d8061072603941c681cd202602cc06280690d7e4f2c818862f0022242c55d40c587263e84940934a80d30e4c03480fd012902ce072806114d2017c14f80bb07260e541c686dd019202cc7d080698be201a2059cf450f32031202fc0bb01f201841c980e5072a0e3402f8fa125020734809915514d2051c06a81eb112202cc9e580c901fe05b4751860681674a041c98fa1072a0e34a278f45016605b406487b70c0619142d286e919f6229478182551d19017e05d8395071a017c77740cb8bda2efa02fc393001a0f3c05d8393072a0e343a6805f019503f61c98395161e0ee44cb40bb872603941ca838d020a0474091800d024a11448a4802901fa02ec1a38ea71c4e352419882690c1904961c683950726041408e81231156) (ReplayFast.packedGroup 6 0xd82113d46513390896a328a0484435194519421ba8ca25e210bd46514710846a328a20841f5194528420ba8ca278a102d46516dd080ea328b32806b0af401a4201a8ca271a0fac01503ea519487081a283eb18942ee41f3a8ca1fea0c7d4652759008e1ac802282db05b46bc818f198907c602c915483df14a451e41e98cea1b2c17a41dd9e5e3ccc2948e5c83b70a6c18e41d98296245208bc4770d0e045a0ebc05301c903f635980fc83a7112c47141d1a00a184c8d241c196722cbc19c8af483770ecc73441b7904e17f492241ab873e06a4049857e83433eec03c90be833f4dc4055417fa8ca27ca0a0c45526e21434281814110ea05fc2a3418ba39a2f220aeca11015504d60f788d303e9048e20580e7004d042693d83d308f23ddc083c1630309031e171915703b902ee0f582d70cf102963848a3480e718b4496926b00e60f5417e409786d629b2044c00509e101fe02c825680eb08dc2d3885d0a1614dc9ce405980ea01644ba80e480b304241c5830f011201d4006915f00de00440df81c3001e07ac18f8053014a031c04b80d70506016403f8c2d0be2016c05d92c31fb21aec1e8807d1202048a05dc1f704020744590887f1ef644042554097801e003405d8013040647d401781d9012d031e03a806f0ba2057433983cb2142131a05dc00f22be12643068fa115a20d544978a011406281c37588b6814b003c18f81090716022403a915f0022070c06392f700564954052828300261262052c0bb040502264ba807501ca0c8c00740759eee062c0cd8387001e070c03781c702321c741608391094200440df8015000e01d4130828301ae02240838cbd1a3e37e401b80cd092a02940028723098e383499c825f1c25041e1808d4919de02943918733100a4d7c6d74089800e35447778cfb1c06295c04480a5043a00dc09a8723123a1dfc38a8005063a136c79740759eee0e1c007806f038e04641af835907224a1402f8075113a47d408382f71436063633a867b2875035e14180d71a95062e0e3800f0232224208ec5170a3229ea06bc47d0fdd02ee524913f0511025e08882f880ff4a048cd832c80df003c0cc81eb0a0e3ddc339851a80630d5c8d340238036008c08e854911d5008e001811d056a006c4e1834b0cb24b7c17a815716224d4200dc765056a006c17a835b00220e2c2308fd08037006c03f91ef036d006e00d814d01ae434a00dc18d0e36115c00d81eb0062067c0c68493036e13f420b8291081e008c203864307420d4c173801f00de1aac09781871ce101be3b1887f12f5014e190831f004d00c615a837125161a848b680e50bb64aa43398321004e263404b401b803600c402980e7056a0d2c8f7835a80a70ad4018834b00a60c7c324935f1251014e00d82b500620d2c7e8836f212e063401383fd098d00c600d82b503d6091c122806f006203a40c585ad004e07bc4c682f305f200d41c480f522d900c615a85f30bde006c02980bb0062039c1c580270f2e4e5a018c5f3003617bc05d846700f600c205dc40b0ca500c615a801b0061014e00d80bb01ae014c869839c8177014c00d807b072e07342e180e480a70dbc123824500de05744c682b50036014c07380ba80a70dbc123824500de05744c6801b00a60e7200dc18d064218f40a6801b0741067e0cf83271252053408e419f8646067c0c6837d0db9067e073811c831b0ad40c68f8f056a063417a815705f208b41d6418d82a2067c1d682b5031a48ec324419f831a48ec08e418d86de05948b6418b8462162a0c4c71b0fb609620b0c37d0cb1054e0a9816082fb18d408641798fea16c40c24177a6e21434304929d21a2494c43a8455084e4dec047810307761b6c0e09317047e40aa0bac639144505ce2f589f082db05f40bc8cb282c305841c880ff001905861c8800f25020cb47fb9154828b0e4400641418126332a09cc2031fb215aa099cef7123e3bea027c6050849000e00d8003009e239c27f404f809e000c0088f94809f4cdc00185028047006c00182a7002207c40a88053078a10145ed401b8006012c008854b0a5e2242001c01b0006004451a804f001e000c0b181330272147c0114139809e058c151804b142a000c0078133071e1d9c3a1825703e62242099c0110036000c243404f854600440a38511009e143405580030036121c3b083850fda4cd44fb895b0a320d044dc87431b85013e00d8003002228d200dc0110096105c99b801b0a1a3ddc23780aa8037106c154913f24624cdc0018011001e06c40f5801b128e5112001c511002204cc07f804f000602541c283748267013c008804b0266143405581390282051420b88411151051e021900e828b00443ed4141809e3dda09dc8e70a0d04ce286804f17562b44025813302733ddc2784133809e00440998417027104ce0278011026604e69e38011070a0afa099c2a900960044918913f0362251c3ed838507122e8c5499434809f004496f804b05460aa409c85a304f24cd40498a61201e003c31381eb09fa013c07282df0cf204ec3ed8133265208141378922827714340258890809f004428682a70552013c22e87db210e0f3414341398a1a012c44893b900224b7c3ed864d0c8e03d409c839b021a06cc0a28590827300443ed864d0c8e233c151838502660d0c0ed800f122d008e1c782a306b2)) (q (ReplayFast.packedGroup 6 0x2741b1819f04ea07d4144836706d609dc1548241069a086c87581f713f6203c04587e104161f5c3a941498646054c38d409d833e09d40fa82890dc2027436e8323044e0abc0a98149059205ec28b871b0155052604e86dd263a052488785068293027435a931d0991027614985cb04de171c10585fb0b3a07d4144819f04ea1a942aa86e1013a077c1008687054a159464a822721020b848c182b327e20b2204ec2010526171c105819f04ea15540fa82890d0e0a94113832322f6460c04e8149059209dc1a784770eba08ec10d42a58526171c105859d03ea0a240cf82750d4a1b8415782b1054a0b2423b860f04350ac6157830f112a086a149c1f50512067c13a82930dba40742ce82a5056211d441388230fca3e0484c82d1044e0b84a44821a85a30a4c15282c903ea0a2437082af033e09d480e82b102f705ec23a42b1859207d4144851721a202aa152c6dd0b3a07d4144819f04ea185c35286b523061b64113868f04160dc47f84293833e09d418783230656009411382af05261674367917105520a9419588df23c10a96036859d03ea0a240cf82750c2e1a9416482b10df23fcc1a1826f0c4e0a92158c82710461f947c0881b057202c416842938646089c15781f50512067c13a86a50dc20ac434786d50d6a0b24149826f1fe605ee412817b04010b4609b821b24ae09da158c323044e0abc18781f50512067c13a86170d4a1b84105868905620b24149826f1fe6167c41388250fca1ddc8da8583095a0c2a149c02506560a4a158d31d0646089c157802506560c3c0cf827503ea0a2435a82b104de0a4e236829285631a947f9882524b613220cfc1f50512461411382b10dba0c3c10086a9033e09dc1b3837b08ee0b248d29371057202ac30e85190df620943b782d0833f086c8c2822705620abc0fa82890d521acc36a868f04160804370819f059211dc30742d3a1f60aa20cfc21b05621b7498e81f50512469415c861d159e0b341698519033d0b360fa828906c60dac166824105510b4e8c282270d660ac436a868f0416078415781f505121aa410086dd061e19fc1bd86fb104e2094840876f1efa122c169437b8d660ac436a868f0416154c8c28227055e07d414486a90dba0c3c33f86e111da4d2441281f71fe639fc13742b1a30a089c0fa82890b3a16dc2d9826f04161aa41588ff306e3209c8408ad904350ac68c2822705620abc2d9820b0b7a16740fa828906c60dac154862f06e20c3c195802500da1d6406c839d04360d3c4744371856207d4144836b0552461411382af0b66082c2ce845b04020d3c462821a83a714640e942b1a30a089c13b82b10b66082c34485b704de17ec2ce81f505121b8435483671fe6209c4128829210221e43858563040211dc242848905924dc44e780ab15620ae20fac1f50fca3f741be826f06f60aa430a913104ea063c356945d26da1614140817f041616741df86b124fa46247f5868f0dae09dc1b182b922ae08f413684370b010d7e0d1801483eb0dc4055835f03e90dc61b8878b014e0dec154908d04ed0dc6409837d04de08041b8927d208e05fc489827486f718cc1bd8faf064d0df694d9359064d0da62ad916286cb147c9b887bc861b000c15541178aa6045a153c3671b6a3f9a09acbf1064645ec08c843109d601ec09a88fe85330a9c0bf8299052a09ca14cc30d06c20a640078359118e18e400a8a37071e00441b28d99142d0d967ba91ef0fd90d861c28014861b003450a833285330a64197863906c21adc1aa830c86c30a641aa8299065e09cc11c82950bfa18e4186836516261f5214cc299178a05fa12bc36f04ad0d7e0219006868b01b41cf42cda21e322488641cf86e2073c870820925c61adc35886b9068a0b340e391871a62507c62e835e868b08241a2801103e90d1610486b9201a19d435b86b106c244d41a2835f259a317485f850d1f290d862f9870284131ac4104889086930e744878012841329141a4835906e22f1435c900d04120da4870836086d3403c35886b9179e31742e292e308e61f6a1b0cbc506921ae4806820906e21adc1afc35f12d508261b886b722aa0e44864820886bf3ec402f42098412017a09dd2df02750d5e473814d11450d4e19180e486a311049478fc520850d2e172815282db05b4722434986e245320abc40d02ae009a1a3c2b30485062ea32818a82bb51940ae4343a8ca42da065d46501950256a32809481ff519407f433ba8ca30b2031d46500c50186a328060814f519405341a3a8ca068a19ad46519610ccea3285f08663519419a432da8ca4732193d465143d0c76a3286848637519424c41e3a8ca078a186d4650bd10c1ea328a5c8607519419d42ffa8ca1cb217ed465135d0bd6a328a92851b51941464215a8ca0852174d46506a10b86a32842c85bf51949a641ffa8ca07fa16dd46510a90b5ea328850859751944a642c9a8ca274a163d46515110b16a328afa8587519459d42b9a8ca26e2154d46513150a9ea328a54853751945c64299a8ca2ca2148d465173d0a2ea328b0c851351944fb4285a8ca2c5a13bd465135909d6a3289ea84e75194551426fa8ca27ba134d465154d0996a328b9084c751945c4425fa8ca2eba12ad4651695092ea328a9e848f51945e44245a8ca2962121d465164908fea328bba846351944a8422da8ca) (q (ReplayFast.packedGroup 6 0x8b45ac80bc80f7457c0a38a3716c100b601c8059005a01142ba4039805a13c4058809d06ae01ec00781c300de022c01c806b005a096400881550336462414187550c6e27b454780bf802604745e98a82813b01ec0e1802d013a02c603d802d001e141c4ea8673081a1d7a04ec19b0eaa09aa04cc19d070e2042045c06b02aa0e1c0958b0e807301ac0aa8039011603e411189ec8117028c17b407ba39200b601681c70a82151494e90d1020605ac1828d72805b4dc42a08357005a0c942a080110a8a0d5c016816d26f60cbc045807b0179022e32c8a2b120901ee0e58155081a27ec22f822f16b100b60e381cb0a8a4bdc918913f005a0d44975809880d701ac2a081cb038e0e2c1c88153063e014c0ab840506ae01ec89a92b90b421f4203dc88903220c1408190d080d7055403580e70812009c194806b08124834073815503e2009a035c08b00d60104419406b82a601ec1c8815501164674035838b013a02fc058904721ae455c8e080128163071405840bf86ba45b48ab8348816305548ce8659159a09ba04ec659250a02745668986813b07ac40c916d1fa20ad4033890f264a02665e982b880f702641c88155011646741c5809d00f603641418095257204e204ec09902aa0274041832909f5027651287848133055404581cd06464b5a045c059008213c203ec1b51a4a1092035c40d02aa1b4c27d406983ea0a22025c3031121010619181528047008c1ac801b01c500960208025055207d4144836b002e07cc10d817f0d3a3fc4412876f0eee01a411380ff03fa0de40254069802a07d4144801702fe1a741ac82b50036003432c82510b3a1e44362804b84ea2ffc10540418006009615481f505120dac00b81f3043608e40bf869d04de068c7f985fd002a209c4128011146e1d447ee87d90f921fc432081f7089200941138359056a0034324849b00820e2472e818719f5010600680991e720bcc0ef818704b5009618a85c909a215240558a290712049a00bc1f5051201a4035836300fa02ac04582c1013a086c012826f0c2217f400b830706da0aa40d186a926c608e400a87f3104e0e24008859d1fba1f6454283c303ee063c54a82b8804b086c045807d00d60d8c0fa828900961aa405882a90c3e08e402086fb104e009440e81f71cfe063a020c1f501560a2428c909f0571009604582c101fe1f947ee821b00d6022c05882a9047207d4144861f0096027416083630dc231b4012820b0b822ffc93b86012106010413a818f1f66104c766828104da0ae466b843504a63f6a012c09d2102086c04580690096107c03e8ad90b3a1964236802481630abc31c821b06c607d414482d705b609841b68bf104ee0ba4105823b26b651340f085ff0f161e2484087510ede3df48598ad3059e0fcc10f83130ed100960128a6907410276045807d00d601a402282c1015602741b6822c813b07d414482c90a2e1a9c1b182a90c3e1bec41287b110ce0802045c06b044e022c15480c5013a068c1b0409d844e02c404e808c8163089c04582a9018a00441af409d851e01f40fa808b0552031413780ab00d60d8c0348289043628dc48685fd09e6186c3af859d0fe6074c35282b903a209d2045c20103ea0a2413082e104360cd4a4491530f1209bc5f8820b022e0b2435a813480fb07d4144806909ca0b2403e8277066a086c11d851f054e050415c407d843601ac1b682a900d2139427684ef00fa022c11383230c7a2be4451408b84360b24100847703ea0a2435386e105820abc345860f01be082c13a85991c4a1acc251851280fb01ac1b682a900d21394164820108ee07d414486a70dc21b2436686d301e23d4411382af0d16183c06f820b0a2609d2035c06903ea0a24370809d0d5203dc164915d0116089c157806b0d921b34369840d01e2086c03e84ef040211dc085860f01e6082c114851308be0d14a2f407d813a01a4045822700d6086c206859d01ee0b2403e80ab03ea0a24147804b04de18440db922081170c8c1ac80e480fb10e44ea839e80d701a4100806b0582472ca52406b813a0cbc0fa828906d60b8411382af0552090403480f722ba0b242688137016201ac051834d255602fc085820080d707d414483290d9601ac01280ab00fa022a09bc2af03ea0a2416486a90dc20ae41a18ff90402209423b86830f7221e4258827513fe082a058c2a1016204da07bc1f50512027403486b50ba213ac02284e9044e080407286d101ee52941b582a900da054c1ce409d83ea0a2413b86a9013a0c8c113814905520c1c4414149813a0c8c11380690d961b4413b821b060e07d4144836722a615ec1378bf10415027613b81f5051201a4072834f008a027410d915304de012c5958130813b09dc0728069008a07d414483670a3e3ccc0a0834280d301a435a81490db21a3c105809d06c603941a782010dba16748c1822704360abc4624149813a07d4144836704ee0b348f0806983ea0a240a48323044e0abc03480ab0592067c045c2750d4a1554370808a829302741b180e502f6089c16481f5051201a4055819f04ea1a942aa86e1055e022e0cb820080d302741b181f50512052436e855901ca05ec113808b073e1524119806906ce0dac13b82a904820d348068aeb02b105ee04e81f505120d641b382768117143c13781c90396004436e859d0ab2) (ReplayFast.packedGroup 6 0x40608080b082ab18e432e41538c723eaa0a8c7750161052680780b0818718e40614147924a02c20a0c467016104fe20f80b0827318e410a413789ba02c209ad277016104be9cb80b0825b2b0c058412b901602c2093c5970161047e5bf80b0823b4f94058411b8c724aca08bc8170161045686580b0821f427c058410d8b7602c2081c5b9016103ee2db80b081f318a405840f78c4602c207ac605016103ce31c847281e3115c05840e98c72173a071c6570161038632880b081bf19640584035857600d206dc1cf0999020608c8080811b000c046401b86b2006a06cc0032031034e11a8156819304fc14e4049809206e2026c04d0bb102060408043011902f615e86b508f2257c80a8ac70ab902de286817704fd029e05383a0816309bc05b80b1001e07ac05e82470eca0a3419686a904860d1c11b8f7711c2056c15b85e104960bec12a861d0df6208c7c08e79041d02f6058847903d602dc5e286b927f63ddc47d8243068e1eac12582df02b6058c15b90750f161f9405e862b18d502f612580b1047e1e1c0fd82811d660efc2f140b7920a02c405b93fb049608f491982550c420cbc7bb815b05be1fac3c58fdd0fca476c11f81fb050210dc13640b7920a0cbc0588479048e0d94148851904aa3ddc7c2816302be003c0f5818b046e1ad44708185056e07541e982fb0ae6103c4258440816302c450a826e816309bc3de80b1048e098c0c5823704860d1c17e82050d5e145c1b386f710521c2c41287b90eee209c3f282cb0462134c08b84f513ce450429a825f02360efc06983e90b3208fc1e0844f21ea07e418440b184de0ddc823823f04de48cc12a826306ee090c0588a31049502c630c86af10fa07ec3f087e91f021c343bd8fe880ef19ec868800b00860394007867b0cea010c19182d90e0201da053c0e500870e1400880b10baa0afc05380430229029e1c2801101620afc05b8003001a02f480d80a6816f0e1400880b1057e000c1b9800f017a010e1c2804311fe01da058c011070a02c438d92df0a1a2742058c0b1070a004406c80c9001a02dc2f381a109fd02de8bb92df016e105c09789f9030e379473884a70591032606c80c9070a00341c4801106e6003c12c81a70e9a036c2f3939b0a45036e12c801125be062420b8469030e3cc206cc003070a004496f80d901d2036c06f8373001e069c8e786490555037e1c280a70019036e0088389070a4cdc06c800d14164b7c1b78d33214a131c097817f05de061c87c40d9a5be02dc007918311d503261c2800d0712004472884d5032605c40c38e2719de09e4699841725be3b4c5148ef30a92351477b81bd050e0fd42088740817b08ac24d40b18022002c24393370ba9026e31a82aa80ef004404d80771f0a11ea03bc09b1122004405880e1082e106c03b813b11d501de17882f900ee1754029867b056e023c29983ff0fb5026e04d8365064d02c624382bf001a2b949dc92df13f20bcc28691cf0095026e4d188dd0ada0e244a4408b81ca002c1cf408182320d4a03dc9c30c46229a039c83907c10176132800f044201743b2828a80bb0b1c30f918a807f19bc1cf8559007e00e2005c3850022002c942814721c24b8c02e8a6100f628dc06d880c80bb1c041049189064d002e005805d00e604b4806850680e7002c045805d071e0e1454780690a2e0b22005c011070a002c0d9838f000624dc02f402988d207bc3b0400b80ba022c1c78385002200a499b81a5000634c429787db001e0b040f580730d7e1b742ac86d915ca0bdc16a840f0f6611a43b084d5078e026c0f78e6d191e390c1f88213001501ce698852f001e0b043ed81a5266e11a4003803701362d849608081146e288c3b0841503de01d4039903081073d842948f6680eb394473689b11ce500a60458385002206c4014814b0fb601d4323864d1126022c00887db0c9e283a03ac075144500a602e8129258200a40088082811701741434075817228da036c359001d017623c850700ba01b404e405d88f213fc03a801100ba022c7bb80f508f20e1496f84c7159e1f6c5fa81b3000610ec20a810c811701741c28011011606bc055408b81162e8c03a805d071e0e1400880ab03663de406d8859061a4b7c11980c880eb0e140088f77266e01d40558f7910b21fb2041d0c7146901d602e808b0022020c04e830d031a364a036c05d266e022c1c78011054602f40368159000a224411b882b016101b602e801101160a8c05e82a1053e0d6499b806d1122036400289ed078a047c935833700e9036651f84c6817b022c02e80f5022203d4151801102a2224429787db144610545e3817c813b017499b808b045a0cbc50a809d01562bac058c2a3071e00443b08905000a1f6c0ac84c707fa01b204ec22d142a0cbc99b838f0022000c51b810f0ec213544828569010b1844012408381d228b202ec4790a0e000c5728f85266e022c448838f070a004404e80ed045a001c05887db08d2103c04d81f30fb603a40908249010a020c013805d1b2619d408440838fb6020c1f283fd040e1ecc2348761078e06ec0f783a3191e345c3c740b188f248147fe814b09f64284083409d81f600441a08a15256248140408a370fb6017420a88ba811711e41c78385002204c408c86b5008a00fc26286dd0d1e100411985d317ee16241eb8f77096a)))) (q (q (ReplayFast.packedGroup 6 0x141c0f2843925d62be40318105016a00f200cc13b0892006c00b8021001e00640f48027083603542ea805d89fa041a013c13b0036121c00cc13b0892006c00b8021001e00641b4805d083610141d380270296018c033850680ef10a406f4067801e046412c8531011606a40dd87611a5a37946938d8280c719ec339847f093a0bda02ec0170892006c010800f023209641b48019027607ac06a804f0ce613f452083230dae1034013814b035a48c41ec403d8042003c191803c809f0064007850702c60614365803d8142022c018804e8043003c0f588910fb613c409d92d708f23ddc7bc81630042441c0698405214244540c280cf0d3600f4044838f027d00f63ed84d105f2299c0ef833300c642fc2d5804e804322443ed84f11eee058c23c813b001e008401e85390756106c243403d89e23ddc23c92d722c604ec007808901ea00f4a0c8121099e19d435d82f72602038406f80f9061900f685f804e804322443ed84f11eee058c007847922c607ac25d83ff00ce061405380770f2a022495780f502ed006e00b81bf003647bc01e401b8022112402e801b0042005c06f810f00f6484c0df81c301ea04740b0800f0eca096435e807d02720434081407d81ea070c0df806f001e0e2c1f1804f00fa035404784fd030904e63b2806f0072026479980971e5a38241808ef4821b145428c89bc815f02bc283405d8042005c12c844b001e1d9401c801b0892043402e811f01ca010418887cd1516070208fc031001d0176224801b0042005c12c844b021a003c01c80310892405c0078765038606fc037801100360394006801500ba047c0cd844108e2049631d8aa4823f1bac055410d801e1d940e1806f04b200e41c383910e3a042c80b810d0a0e02ac80e80971431043680b935f02c6066c3b38441088a4a3c7e28f7f2451042e1c8838700de096401c810b06222862085c391070e01bc0078039203a461436e850726be161c02f4103866211aa05ec3330676305c26b84d9012718fc4c4402180b2005a00dc01b0d72024a00dc0cd0892008405e850700362244225801701b6070400e8a31031244c43388a9b0fee00440ce8023190a004a05ec6730127444c00b40218206484408580cd003a499491980db0a0e4ef40498095004202f40f58fb90d620f7c44890130fb5042e91980db0d723ddc23c80930179040e3398f6a80d700b403540ff942a005a036c06d002d008e011859b1c0a129c7a340f786ca005a035c06b01c9038e19c820281b30434081802681a30c7413940cd8256005a057c673015e025205ec179012902de10e81da81633cbc7998f2b1c5615f470140ab802e02ac02188ef012a141c0f586730dfa02c4795841704f502c605882591e66149c79740b1802e016402140ab8086005c0da805583fe015200dc17114fe006a04ec00f002d025e4639355012e0cfa042c0cd01a2333a034cde51c2214a47064043835e005a01ac8ad07b500c600b83730086009401a803106ca28ec00a403186de1844034803105ea0214a408284810b085c09287bc80d30dbc1b98043002a0a6418d829500b6084201ac01706de0dcc0218025009a005414c803500b6183414a821080bb0a541aa860c809b0c8c00b836f06e6010c0128363002a00ec02680a7001a00e4037833b230a2d24805851700b901361a78035009a0a548a9860c809b4d8c4118f81042242341124035848a0a541344031824a095a012c377002d008e1df8b23241e166a00dc0db0129005e00d8017064d006e19780690d52009400b817f006220943e482010046089c00d82e080470c5489b86c70b3a036200dc0250062209c3f2801702fe03d4001801b004600d41054023804a006c1ac806906d6187c1308201006220943e488270fca3f7400b817f00061aa416b8023023e086c05593550d8e09d47ce818f0472424c187831706320a04136859d0c7a01348c7849f1d7100d69ba827501ee038a018c0690dea0aa41208146804b0cbc0348035040202c405585170a320b2415c89cf04ea009411381eb056a0b84470911702fd0096018803500d202c405585170592146415c89cf0402184401282c1055e042c575808502fe04e49aa83151ba636bc8f68dcc810b11e44e7827500d21ad405e87bb05a500c601a8069016202ac28b82c902ba1844012815b040207d41a78359013a2bac002821b044e0abc08580850e7a1dc401881950e8a09342948d9c810b0d64113821b006a01a405880ab0a2e0b2428c82b9139e09d484080850ea623f4304820a81634dc405b8342806b01a430886a90dc21bcc41180b1006a0d6411380ff26e20b241008aeb08ee042c602902281ff0d6410d88230e7620943b7800b044e0abc1a7815b04020574575810b0e8a00c41268d9e806b01a430886a90de602c40b488250ede086c042916521f6089c07f866f055a00d45c582010cd6082a058c0b120360216042806881630804412876f069e0d64113870f062a005c0bf402586ea0db4012409b8c72026a011c023016101ce03980b080f701ec058417b949e02c20bbc4970161006e00d80b0809f013c0584131826202c206bc0d7016105860b080b082e34d64058416d8c6202c2062c0c50161036606c80b082d7370c058408d811a02c2001c0030161007e00f80b082b316540584157938602c2060c0c10161) (ReplayFast.packedGroup 6 0x540068001003a00640048b188033142400680150002000c20b80df01f601c4007832300120084098837311aa00ec06281eb058248c435f80190836045c90980230cea19ec2ac8045075606144f0809f003628ba011c001002a003c01d8003082e037c09a832300120034010923105ee2e94015802f014201e409481ac8043000400ec391005a001200ac015001a00241c88387003a005c2bb827b00de0c04389401d8042005607b8015003a48c400080030012005c0a881ad1122037c05289b3145e14ac2068d470296241ca0c84a1052d005600e80090d31003607b8017003202748ba80090002005402c803904b2008c4cb80cd017a0032011c0150043005c04e800900de070c38e838b013100760048a348033005c0078019037e0004001800902ae04bc0918fa9088500660008003002e003c00c8321063e056200cc017001e002451a8017175648c404881b106e61d9a00ac5d5001303dc00b8001001e04ec00482e505ce00641ca8bab00820c7c095838b00de070c02c8101002a0034011871d049e0ccc22c833a8033003c00483231122015c007800900020c7c0a781408023135c14540098022003c5d580af0011004609d8009001e2eac000800500fe01640e1806f0256000c1c380ab1432025c0a6800f03d6000407c801101b21af437e4011800204b2004c00906e6022a004c00f1756004435f80010256140c18d86bf112214247bb830305fe078c351801900110046000812b001e2eac281813b0a123ddc572850704b20064021867306e645ec14d830301a20bfc35780098c3e145c2c74005826e1b72000c0f7000a00940004005800200fc00290df053100160008005007e000406d88910012005c008851522be078a008c03f0002005c8af801d00963d7a004c00101b6038c1624005a466005a000c005001214ec00b8165007e00049af8011001a00842df845300c1004600280090062005c9af803f002200540df853b0002057c0b1825925c2066c0ce819901ce003c1c8805f08fa044c73082f70cf6033c27f898d081e054c12e80d5085608340f6878704c200d4025804d9a0e09347494035944e02a46b04031802e01640024009807e00244488001002e003c0f580050a063ddc283841725c219cc37e8747182e0cfc28b829b00da024a000c03f000a005c000806f001e00c40e1871d036a00244488059007202c4026803500aa0064086810b14a500d605a8034809b38440598301001a0e4409940358a06014400c802f244a409a004ca81002d000600b8005033606740cc800f007e224402680090022016400a8a4b006a381c6ae8f571ea6019c6e4800106020d2c099400185820034072800105ce3a4201ac015089600d42008124809b005c002819d00d5002600b800503360664010800917a6131c01ac02300c9008600b8005033a003c0e181d6801300fc4488017000a06740cc839102660024825803526f6004412e805d0452002e00c8eba801300fc4488017000a066c947819d0332003c0f5803f088a0044316800908fe0f4c1d286bd023602ec074805d02650026002801700b20f7a002c017142a002401f8891009a001402b8019145d00160048017007e224404a804d081e105c15f8a3505da00141728469115216a4548814302de39c47318e3b043200840aa8e69094a01b4175808500160052036c4d91eee0a6a010c0310361002600b8095007e224400481a900da00843ed80dd149a022c229805280db002451880b9015a0084076803f112201343ed841702aa105407984c70046103c138840b05360b0c00a8085021a39c47af8f671e7a3d342fa9355043e0baa004c06d009a00fc44880210fb60024207815f012a34cc960824900e604240b386750986060c9358447264a022c18f80c7073a4aa404d406d80da0252004c095001201b601881b28013008401f804d11221f6c20b80291a5a298c0d381dd1cda360c09e80951122018c160840f078e0fc4005808b002a0b8c1338e3b27120022033c4a705364d540b94021a5be008401f8089090d0086026803f082e0082026c04d007e3e14278404d8a5e224401fc067002e003c01f867300da0964191804d005a45ea036c479007f00fc283404d809a022a022c675008a0762032c441058500fe033803f067a00c404a403f802e003c19180672312002c036803b007e0e7c12c82f7005a06640e181bf0336019436e891905062a3c2218123088202fa036c06700da019c04a800b26be4b34018839e80e705d4088406780ce029c191809c80cf005c08f804101c90016002893480c70d6c3ed405d81be3b1c1808acc80af04ec3ed404f9122012600b809500923ce419b81630ece007a024c1ad002d00f604a828f00ee00c40a0800f0102128461f84e7271a3b042078f39112232bc10e83c71a7e1ca40c080ef1a1a0fcc0244033897e12f406a805c804f029c09f9106803711240018d2b193602840438361100602dc48e876907d2350a00cc01b0892005c00780210032460c0c440198892006c00b8021001e00641ff8027007a0e94019803b07fe10e4053403da5a60172019c3ff001e046421c836902be13f409d804f006600f4051827d092100f6007805707fe07ac33e82dd255e00f40d98063202e03f4061816a80c700c4039403d8352022a013c3ff027600840078f770b5e)) (q (ReplayFast.packedGroup 4 0xe0c1b981a91f9214bc3ed91f5082e007c0b6837f06c211a4003803700ea00a400a8083081e14a479d8e93009a1582006c019012a0004006831f06420502006c0050019006600287db0035004e00480050036004404a801301da000400480170352003c0af80030a5e1f6c0d584fd01ba0c8405d8053075e0ff400c401b802e03dc00880951122046412c4013800a005c008800900364e6c0098383034e011c79c80690052007400a40138002000c00b9333004200040018012804300140008095001e0c6a00ec5290ade3bda00dc0050fb50046002800900224ee4053401181ee00040028095011a2244001802700c5001600b800908a200040018095033a070c0df819b01ea00141c880d702be489402f8a1b03ce0302002c00926be000404a805900720014004819d0292066c0df81c3038e1144001801d05e20044303800123ea088c0a0801a8023002429d819b0002045412c833b0666018402d801108c50076004853b0336000408a81c7012a016401c8005033a05240a280610b7d001619180048037000407c817b01b2519a00cc001098e049c35e4015812a0bb400492cd00020d8402b852f08d23d7c77d8e95081e00dc06483f11e79003e1918130801b03dc0454009802e003c00a800100760c8c0048039000900260048a35002e) (q (ReplayFast.packedGroup 3 0x34009800501ee002400392df00161024008939b002e058c04a801b00020da42789107081e022c075837303520d841038cef009200f2009c013000a03dc004800725be002c20480112736005c0b1809500020da42789107081e03ac103808b06e606a41b08daf009e00f2009c0f7001214240058449002e058c00384d1012a006c00081810a7a1f2c7b780f1081e13c407580cb05fe4d9c198400d8296351ca0c8032801700340048005002e025400d80f70002000c02b80df0116148c0d3837311aa002a006c007012a03dc000800306460c849a880de800f0254002801b002e0044000800303d60b040048013001a) (ReplayFast.packedGroup 2 0x1fe000406680050012001c005939b000604ec7ca400380220024005939b000a005c0b18007012a000400182c125be003435f800f064603140d38373035227843b3837f003e1d7c35989df06c202dc6a48b4719dd0036003800b0812005c07b80950012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32886 : (runProg 6 (evenMask 217) (s32886,get4 s32886 0) p32886).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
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
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 59] [1] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4543 := (m.poolC true [38, 59] [2] 0 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [2] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4611 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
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
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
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
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 29] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h15 h27 h62 h64 h78 h86 h91 h96 h102 h106 h109 h111 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u32 := (R u96 Z1606 96)
  have u38 := (R u102 Z1924 102)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u101 := (R u117 (R u109 (R u102 Z1905 102) 109) 117)
  have good : Claims4 f s32886 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3837,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z956,(R Z5069 u86 86),Z956,Z956⟩,⟨(R u68 Z1854 68),Z6154,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2780 117),Z7259,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z172 68),Z4212,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1173,(R Z5266 u62 62),Z1173,Z1173⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z6642 u111 111),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u57 Z2948 57),(R (R Z7511 u64 64) u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4600,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u27 Z1347 27),(R Z5544 u106 106),(R u27 Z1347 27),(R u27 Z1347 27)⟩,⟨(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R Z6868 u64 64) u128 128),(R (R (R u109 Z2344 109) u111 111) u125 125),(R (R (R u109 Z2344 109) u111 111) u125 125)⟩,⟨(R (R (R Z3260 u111 111) u125 125) u128 128),Z7735,(R (R (R Z3260 u111 111) u125 125) u128 128),(R (R (R Z3260 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z663 14),(R (R Z4927 u15 15) u106 106),(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R Z1605 u91 91),Z5806,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨Z2623,Z7078,Z2623,Z2623⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3881,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u4 Z990 4),(R (R Z5113 u62 62) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u102 (R Z1971 u101 101) 102),Z6298,(R u102 (R Z1971 u101 101) 102),(R u102 (R Z1971 u101 101) 102)⟩,⟨(R u53 Z2822 53),Z7334,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4275 u106 106),(R (R Z275 u78 78) u86 86),(R (R Z275 u78 78) u86 86)⟩,⟨(R u96 Z1216 96),Z5309,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2189,Z6720,Z2189,Z2189⟩,⟨(R u57 Z3002 57),Z7578,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z526,(R Z4666 u62 62),Z526,Z526⟩,⟨(R u96 Z1432 96),(R Z5579 u62 62),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨Z2455,Z6919,Z2455,Z2455⟩,⟨Z3384,(R (R Z7765 u64 64) u128 128),Z3384,Z3384⟩⟩,⟨⟨Z737,(R Z4968 u15 15),Z737,Z737⟩,⟨(R (R u96 Z1658 96) u128 128),Z5849,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2668,(R (R Z7117 u64 64) u128 128),Z2668,Z2668⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4082 u15 15) u106 106),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u117 Z1064 117),(R Z5180 u86 86),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R (R Z2025 u101 101) u111 111),Z6366,(R (R Z2025 u101 101) u111 111),(R (R Z2025 u101 101) u111 111)⟩,⟨(R Z2883 u64 64),Z7421,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨Z332,(R Z4414 u62 62),Z332,Z332⟩,⟨Z1288,Z5383,Z1288,Z1288⟩,⟨Z2230,Z6768,Z2230,Z2230⟩,⟨Z3072,(R (R Z7629 u64 64) u128 128),Z3072,Z3072⟩⟩,⟨⟨(R u4 Z564 4),(R Z4702 u62 62),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1481,(R Z5741 u62 62),Z1481,Z1481⟩,⟨Z2493,(R (R Z6981 u64 64) u128 128),Z2493,Z2493⟩,⟨Z3471,(R (R Z7822 u64 64) u128 128),Z3471,Z3471⟩⟩,⟨⟨Z791,(R (R Z5016 u15 15) u106 106),Z791,Z791⟩,⟨Z1782,Z5867,Z1782,Z1782⟩,⟨Z2703,(R (R Z7151 u64 64) u128 128),Z2703,Z2703⟩,Z3727⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4128 u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1129,Z5201,Z1129,Z1129⟩,⟨Z2065,Z6542,Z2065,Z2065⟩,⟨(R u57 Z2921 57),Z7466,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4556 u106 106),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1322,Z5407,Z1322,Z1322⟩,⟨Z2267,Z6820,Z2267,Z2267⟩,⟨(R u57 (R u53 Z3116 53) 57),(R (R Z7684 u64 64) u128 128),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z639,Z4727,Z639,Z639⟩,⟨(R (R Z1551 u78 78) u86 86),(R Z5773 u106 106),(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨Z2576,(R (R Z7030 u64 64) u128 128),Z2576,Z2576⟩,⟨Z3545,(R (R Z7848 u64 64) u128 128),Z3545,Z3545⟩⟩,⟨⟨Z882,(R Z5044 u15 15),Z882,Z882⟩,⟨Z1816,Z6046,Z1816,Z1816⟩,⟨(R u53 Z2725 53),Z7191,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3854,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z968 u91 91),(R Z5074 u86 86),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u68 Z1862 68),Z6182,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 (R u102 Z2785 102) 117),(R Z7284 u111 111),(R u117 (R u102 Z2785 102) 117),(R u117 (R u102 Z2785 102) 117)⟩⟩,⟨⟨(R u1 Z176 1),Z4230,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1179,(R Z5283 u62 62),Z1179,Z1179⟩,⟨Z2141,(R Z6677 u111 111),Z2141,Z2141⟩,⟨(R u57 Z2955 57),(R Z7528 u111 111),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u14 Z453 14),Z4611,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨(R u27 Z1363 27),Z5552,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2348,(R (R Z6880 u64 64) u128 128),Z2348,Z2348⟩,⟨Z3335,(R (R Z7740 u64 64) u128 128),Z3335,Z3335⟩⟩,⟨⟨(R u14 Z667 14),(R Z4934 u15 15),(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u96 Z1637 96),(R Z5812 u62 62),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2645,Z7086,Z2645,Z2645⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3885,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u68 Z1006 68),(R (R Z5151 u86 86) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z6322,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨(R u117 Z2836 117),(R (R Z7361 u64 64) u128 128),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4305 u62 62),(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R u96 Z1228 96),Z5333,(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2198,Z6733,Z2198,Z2198⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7588,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z543 u91 91),Z4682,(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u96 Z1438 96),(R Z5584 u62 62),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2461,Z6935,Z2461,Z2461⟩,⟨Z3390,(R Z7779 u111 111),Z3390,Z3390⟩⟩,⟨⟨Z745,(R Z4975 u15 15),Z745,Z745⟩,⟨(R u65 Z1700 65),Z5853,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2673,Z7123,Z2673,Z2673⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4100 u15 15),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1070 u86 86),(R Z5184 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2030,Z6422,Z2030,Z2030⟩,⟨Z2897,Z7435,Z2897,Z2897⟩⟩,⟨⟨(R u4 Z341 4),Z4520,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1302,Z5387,Z1302,Z1302⟩,⟨(R Z2238 u111 111),Z6782,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨Z3086,(R (R Z7642 u64 64) u128 128),Z3086,Z3086⟩⟩,⟨⟨(R u68 Z580 68),Z4710,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R Z1497 u125 125),Z5747,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R Z2502 u111 111),(R (R Z6991 u64 64) u128 128),(R Z2502 u111 111),(R Z2502 u111 111)⟩,⟨Z3506,(R Z7827 u111 111),Z3506,Z3506⟩⟩,⟨⟨(R u96 Z803 96),(R (R Z5020 u15 15) u106 106),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨Z1790,(R Z5871 u62 62),Z1790,Z1790⟩,⟨Z2707,(R (R Z7162 u64 64) u128 128),Z2707,Z2707⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4156 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1146,Z5207,Z1146,Z1146⟩,⟨(R u102 Z2070 102),Z6554,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u121 Z2930 121),(R (R Z7473 u64 64) u128 128),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u68 Z379 68),(R Z4570 u106 106),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1329,Z5411,Z1329,Z1329⟩,⟨Z2276,Z6834,Z2276,Z2276⟩,⟨(R (R Z3206 u125 125) u128 128),Z7692,(R (R Z3206 u125 125) u128 128),(R (R Z3206 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z645 109),(R Z4732 u62 62),(R u109 Z645 109),(R u109 Z645 109)⟩,⟨Z1568,(R (R Z5781 u62 62) u106 106),Z1568,Z1568⟩,⟨Z2584,Z7038,Z2584,Z2584⟩,Z3550⟩,⟨⟨Z899,(R Z5048 u15 15),Z899,Z899⟩,⟨(R u4 Z1825 4),Z6078,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2736 53),Z7217,(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3792⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3861,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u4 Z976 4),(R Z5081 u86 86),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u102 Z1962 102),(R Z6222 u111 111),(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u53 Z2808 53),(R (R (R Z7291 u64 64) u111 111) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z207 65),Z4244,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1183,Z5300,Z1183,Z1183⟩,⟨Z2151,(R (R Z6686 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u121 Z2976 121),(R (R Z7556 u64 64) u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z4616 u62 62),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u27 Z1396 27),Z5566,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u109 (R u102 Z2382 102) 109),Z6890,(R u109 (R u102 Z2382 102) 109),(R u109 (R u102 Z2382 102) 109)⟩,⟨Z3351,(R (R Z7747 u64 64) u128 128),Z3351,Z3351⟩⟩,⟨⟨(R u14 Z671 14),(R (R Z4942 u15 15) u106 106),(R u14 Z671 14),(R u14 Z671 14)⟩,⟨(R u96 Z1644 96),(R Z5816 u62 62),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2659,Z7098,Z2659,Z2659⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3966 u62 62),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u68 Z1013 68),(R Z5162 u86 86),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1984,(R Z6338 u111 111),Z1984,Z1984⟩,⟨(R u117 Z2846 117),(R (R Z7391 u64 64) u128 128),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z317,Z4380,Z317,Z317⟩,⟨(R u57 Z1242 57),Z5369,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2210,Z6744,Z2210,Z2210⟩,⟨(R u121 Z3026 121),Z7599,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4688 u62 62),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1450,(R Z5714 u106 106),Z1450,Z1450⟩,⟨Z2469,Z6957,Z2469,Z2469⟩,⟨Z3424,(R Z7791 u111 111),Z3424,Z3424⟩⟩,⟨⟨(R Z755 u111 111),(R (R Z5002 u15 15) u106 106),(R Z755 u111 111),(R Z755 u111 111)⟩,⟨(R Z1734 u38 38),Z5859,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2693,Z7128,Z2693,Z2693⟩,Z3710⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z4113 u15 15) u62 62),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1091,(R (R Z5188 u62 62) u86 86),Z1091,Z1091⟩,⟨(R Z2056 u38 38),Z6454,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R Z2906 u128 128),(R (R Z7443 u64 64) u128 128),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z351 4),Z4543,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1311,Z5398,Z1311,Z1311⟩,⟨Z2242,Z6797,Z2242,Z2242⟩,⟨Z3094,(R (R Z7659 u64 64) u128 128),Z3094,Z3094⟩⟩,⟨⟨(R u68 Z587 68),(R Z4715 u62 62),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1505,(R Z5752 u62 62),Z1505,Z1505⟩,⟨(R Z2506 u128 128),(R (R Z7008 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3531,(R Z7834 u111 111),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),(R Z5026 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1799,Z5970,Z1799,Z1799⟩,⟨Z2714,(R (R (R Z7171 u64 64) u111 111) u128 128),Z2714,Z2714⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4180 u86 86),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1158,Z5229,Z1158,Z1158⟩,⟨Z2076,Z6581,Z2076,Z2076⟩,⟨(R u121 Z2936 121),(R (R (R Z7487 u64 64) u111 111) u128 128),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4581 u62 62) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1335,(R Z5415 u62 62),Z1335,Z1335⟩,⟨(R Z2289 u106 106),Z6839,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3211,(R Z7715 u111 111),Z3211,Z3211⟩⟩,⟨⟨(R u14 Z655 14),(R (R (R Z4911 u15 15) u86 86) u106 106),(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R u96 Z1583 96),(R Z5785 u106 106),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2602,(R (R Z7052 u64 64) u128 128),Z2602,Z2602⟩,Z3568⟩,⟨⟨Z914,(R Z5053 u15 15),Z914,Z914⟩,⟨(R u4 Z1833 4),Z6106,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u117 Z2742 117),(R (R Z7226 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3866,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u4 Z984 4),(R (R Z5086 u62 62) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u102 Z1966 102),Z6254,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u53 Z2818 53),(R (R Z7306 u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z225 u101 101),Z4250,(R Z225 u101 101),(R Z225 u101 101)⟩,⟨(R Z1203 u32 32),(R Z5305 u62 62),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2159,(R (R Z6710 u64 64) u128 128),Z2159,Z2159⟩,⟨(R Z2998 u106 106),Z7567,(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩,⟨⟨Z493,Z4658,Z493,Z493⟩,⟨(R u27 Z1404 27),Z5571,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2409,(R (R Z6900 u64 64) u128 128),Z2409,Z2409⟩,⟨Z3357,Z7759,Z3357,Z3357⟩⟩,⟨⟨Z732,(R Z4948 u15 15),Z732,Z732⟩,⟨(R (R u96 Z1654 96) u128 128),Z5842,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2663,Z7109,Z2663,Z2663⟩,Z3641⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4058 u15 15),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u53 Z1027 53),(R (R Z5176 u62 62) u86 86),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2002,Z6350,Z2002,Z2002⟩,⟨Z2859,Z7405,Z2859,Z2859⟩⟩,⟨⟨Z327,Z4409,Z327,Z327⟩,⟨(R u121 Z1271 121),(R Z5377 u106 106),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2219,Z6755,Z2219,Z2219⟩,⟨(R u121 Z3037 121),Z7618,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u4 Z557 4),Z4696,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1472,Z5722,Z1472,Z1472⟩,⟨(R Z2478 u64 64),(R (R Z6970 u64 64) u128 128),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3430,(R (R Z7807 u64 64) u128 128),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z771 14),(R (R Z5010 u15 15) u62 62),(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u102 Z1744 102),Z5863,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2698,(R Z7134 u111 111),Z2698,Z2698⟩,Z3719⟩⟩,⟨⟨⟨(R u4 Z145 4),(R Z4118 u15 15),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1098,(R (R Z5192 u62 62) u86 86),Z1098,Z1098⟩,⟨(R u102 Z2060 102),(R (R Z6529 u64 64) u128 128),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2910 u128 128),(R (R Z7452 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4548 u62 62),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1316,Z5403,Z1316,Z1316⟩,⟨Z2254,Z6809,Z2254,Z2254⟩,⟨(R Z3101 u128 128),Z7671,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z595,(R Z4721 u62 62),Z595,Z595⟩,⟨(R u96 Z1527 96),(R Z5760 u106 106),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7020,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3538,(R (R Z7842 u64 64) u128 128),Z3538,Z3538⟩⟩,⟨⟨(R u65 Z851 65),(R Z5038 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1808,Z6014,Z1808,Z1808⟩,⟨Z2718,Z7175,Z2718,Z2718⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4186 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1163,(R Z5258 u106 106),Z1163,Z1163⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z6598 u64 64) u128 128),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2943 121),Z7493,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4588 u106 106),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1339,Z5538,Z1339,Z1339⟩,⟨Z2293,(R Z6853 u111 111),Z2293,Z2293⟩,⟨(R Z3235 u64 64),(R (R Z7729 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u14 Z659 14),(R (R (R Z4919 u15 15) u62 62) u86 86),(R u14 Z659 14),(R u14 Z659 14)⟩,⟨Z1593,Z5796,Z1593,Z1593⟩,⟨Z2609,(R (R Z7067 u64 64) u128 128),Z2609,Z2609⟩,Z3577⟩,⟨⟨(R u27 Z926 27),(R Z5057 u86 86),(R u27 Z926 27),(R u27 Z926 27)⟩,⟨(R u4 Z1838 4),Z6126,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2753,(R (R Z7247 u64 64) u128 128),Z2753,Z2753⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3839,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z964 u91 91),(R Z5070 u86 86),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u68 Z1857 68),(R Z6158 u111 111),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2781 117),(R (R Z7264 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4214 u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1176,Z5267,Z1176,Z1176⟩,⟨Z2137,(R (R Z6650 u64 64) u128 128),Z2137,Z2137⟩,⟨(R u57 Z2949 57),Z7513,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4604,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u27 Z1349 27),(R Z5547 u106 106),(R u27 Z1349 27),(R u27 Z1349 27)⟩,⟨(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R (R Z6873 u64 64) u128 128),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2345 u101 101) 109) u111 111) u125 125)⟩,⟨(R (R (R Z3261 u111 111) u125 125) u128 128),Z7736,(R (R (R Z3261 u111 111) u125 125) u128 128),(R (R (R Z3261 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z664 14),(R Z4928 u15 15),(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u96 Z1633 96),Z5807,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2634,(R (R Z7081 u64 64) u128 128),Z2634,Z2634⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3882,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z999 68),(R Z5114 u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u102 (R Z1972 u101 101) 102),Z6302,(R u102 (R Z1972 u101 101) 102),(R u102 (R Z1972 u101 101) 102)⟩,⟨(R u117 Z2833 117),(R (R Z7342 u64 64) u128 128),(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z281,Z4291,Z281,Z281⟩,⟨(R u96 Z1217 96),(R Z5310 u62 62),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2190,Z6722,Z2190,Z2190⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7582,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z532,(R Z4668 u62 62),Z532,Z532⟩,⟨(R u96 Z1433 96),Z5581,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2456,Z6923,Z2456,Z2456⟩,⟨Z3385,(R Z7766 u111 111),Z3385,Z3385⟩⟩,⟨⟨Z739,(R Z4970 u15 15),Z739,Z739⟩,⟨(R u1 Z1663 1),(R Z5850 u62 62),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2669,Z7118,Z2669,Z2669⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z4084 u15 15) u106 106),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u117 Z1065 117),(R (R Z5181 u62 62) u86 86),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z2026 u101 101),Z6370,(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨Z2891,(R (R Z7422 u64 64) u128 128),Z2891,Z2891⟩⟩,⟨⟨(R u4 Z335 4),(R Z4416 u62 62),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1290,Z5384,Z1290,Z1290⟩,⟨Z2235,Z6769,Z2235,Z2235⟩,⟨(R Z3073 u64 64),(R (R (R Z7631 u64 64) u111 111) u128 128),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4704 u62 62),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1487,Z5743,Z1487,Z1487⟩,⟨Z2495,Z6985,Z2495,Z2495⟩,⟨Z3489,(R Z7824 u111 111),Z3489,Z3489⟩⟩,⟨⟨(R u96 Z792 96),(R (R Z5017 u15 15) u106 106),(R u96 Z792 96),(R u96 Z792 96)⟩,⟨Z1787,(R Z5868 u62 62),Z1787,Z1787⟩,⟨Z2704,(R Z7155 u111 111),Z2704,Z2704⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4136 u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1134,Z5202,Z1134,Z1134⟩,⟨Z2066,Z6546,Z2066,Z2066⟩,⟨(R u57 Z2927 57),(R (R Z7467 u64 64) u128 128),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z373 68),(R Z4562 u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1325,Z5408,Z1325,Z1325⟩,⟨Z2273,Z6823,Z2273,Z2273⟩,⟨(R u57 (R u53 Z3123 53) 57),(R (R (R Z7686 u64 64) u111 111) u128 128),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u109 Z640 109),Z4728,(R u109 Z640 109),(R u109 Z640 109)⟩,⟨Z1553,(R (R Z5777 u62 62) u106 106),Z1553,Z1553⟩,⟨Z2581,(R (R Z7033 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3546,(R (R (R Z7850 u64 64) u111 111) u128 128),Z3546,Z3546⟩⟩,⟨⟨Z885,(R (R Z5045 u15 15) u62 62),Z885,Z885⟩,⟨Z1817,Z6050,Z1817,Z1817⟩,⟨(R u53 Z2726 53),Z7193,(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3858,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R Z969 u91 91),(R Z5077 u86 86),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u68 Z1863 68),Z6194,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 (R u102 Z2787 102) 117),Z7285,(R u117 (R u102 Z2787 102) 117),(R u117 (R u102 Z2787 102) 117)⟩⟩,⟨⟨(R u1 Z186 1),Z4238,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1180,Z5292,Z1180,Z1180⟩,⟨Z2145,(R Z6678 u111 111),Z2145,Z2145⟩,⟨(R u57 Z2956 57),(R (R Z7530 u64 64) u128 128),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u14 Z459 14),Z4612,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨(R u27 Z1364 27),Z5555,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u14 Z2361 14),(R (R (R Z6882 u64 64) u111 111) u128 128),(R u14 Z2361 14),(R u14 Z2361 14)⟩,⟨Z3337,Z7743,Z3337,Z3337⟩⟩,⟨⟨(R u14 Z668 14),(R (R Z4935 u15 15) u62 62),(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u96 Z1638 96),Z5813,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2648,Z7089,Z2648,Z2648⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3886,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u68 Z1008 68),(R (R Z5154 u86 86) u106 106),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1977,Z6326,Z1977,Z1977⟩,⟨(R u117 Z2843 117),(R (R Z7369 u64 64) u128 128),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z311,(R Z4306 u62 62),Z311,Z311⟩,⟨(R Z1231 u86 86),Z5336,(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨Z2200,Z6737,Z2200,Z2200⟩,⟨(R u57 Z3013 57),Z7592,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R Z544 u91 91),Z4683,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u96 Z1439 96),Z5585,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2463,Z6940,Z2463,Z2463⟩,⟨Z3413,(R (R Z7786 u64 64) u128 128),Z3413,Z3413⟩⟩,⟨⟨Z748,(R Z4976 u15 15),Z748,Z748⟩,⟨(R Z1706 u101 101),(R Z5855 u62 62),(R Z1706 u101 101),(R Z1706 u101 101)⟩,⟨Z2677,Z7124,Z2677,Z2677⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4106 u15 15),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1087,(R (R Z5185 u62 62) u86 86),Z1087,Z1087⟩,⟨Z2038,Z6430,Z2038,Z2038⟩,⟨Z2898,Z7439,Z2898,Z2898⟩⟩,⟨⟨(R u4 Z345 4),Z4536,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1305,(R Z5388 u62 62),Z1305,Z1305⟩,⟨Z2239,Z6783,Z2239,Z2239⟩,⟨Z3088,Z7643,Z3088,Z3088⟩⟩,⟨⟨(R u68 Z581 68),Z4712,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R Z1498 u125 125),(R Z5748 u62 62),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2503 u111 111) u128 128),Z6999,(R (R Z2503 u111 111) u128 128),(R (R Z2503 u111 111) u128 128)⟩,⟨Z3527,(R (R Z7829 u64 64) u128 128),Z3527,Z3527⟩⟩,⟨⟨(R u96 Z804 96),(R Z5022 u15 15),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1793,(R Z5872 u62 62),Z1793,Z1793⟩,⟨Z2709,(R Z7164 u111 111),Z2709,Z2709⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4168 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1151,Z5224,Z1151,Z1151⟩,⟨(R u102 Z2071 102),Z6562,(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z2932 121),(R (R Z7478 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z384,(R Z4572 u106 106),Z384,Z384⟩,⟨Z1330,Z5412,Z1330,Z1330⟩,⟨Z2278,Z6835,Z2278,Z2278⟩,⟨(R (R Z3207 u125 125) u128 128),(R (R Z7696 u64 64) u128 128),(R (R Z3207 u125 125) u128 128),(R (R Z3207 u125 125) u128 128)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4904 u15 15) u86 86),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u27 Z1571 27),(R Z5782 u106 106),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2585,Z7040,Z2585,Z2585⟩,Z3563⟩,⟨⟨Z905,(R (R Z5049 u15 15) u62 62),Z905,Z905⟩,⟨(R u4 Z1827 4),Z6082,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u117 Z2737 117),Z7220,(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3862,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u4 Z978 4),(R Z5082 u86 86),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u102 Z1963 102),(R (R Z6230 u64 64) u128 128),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u53 Z2809 53),(R (R Z7292 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4245 u62 62),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1185,(R Z5301 u62 62),Z1185,Z1185⟩,⟨Z2154,(R (R Z6697 u64 64) u128 128),Z2154,Z2154⟩,⟨(R u121 Z2977 121),(R (R Z7560 u64 64) u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z490 u106 106),Z4618,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u27 Z1397 27),Z5567,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u102 Z2388 102),Z6892,(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨Z3352,Z7750,Z3352,Z3352⟩⟩,⟨⟨(R u14 Z672 14),(R Z4943 u15 15),(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u96 Z1646 96),Z5838,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2660,Z7099,Z2660,Z2660⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4050 u15 15) u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u68 Z1015 68),(R (R Z5163 u62 62) u86 86),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1986,Z6342,Z1986,Z1986⟩,⟨(R u117 Z2847 117),(R (R Z7394 u64 64) u128 128),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z321,(R Z4382 u106 106),Z321,Z321⟩,⟨(R u57 (R u27 Z1248 27) 57),(R Z5371 u62 62),(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2212,(R (R Z6747 u64 64) u128 128),Z2212,Z2212⟩,⟨(R u121 Z3027 121),(R Z7602 u111 111),(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u4 Z551 4),Z4690,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1469,(R (R Z5715 u62 62) u106 106),Z1469,Z1469⟩,⟨Z2472,(R (R Z6958 u64 64) u128 128),Z2472,Z2472⟩,⟨Z3425,(R (R (R Z7795 u64 64) u111 111) u128 128),Z3425,Z3425⟩⟩,⟨⟨(R Z756 u111 111),(R Z5003 u15 15),(R Z756 u111 111),(R Z756 u111 111)⟩,⟨(R Z1735 u38 38),(R Z5860 u62 62),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2694,Z7129,Z2694,Z2694⟩,Z3713⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4114 u15 15) u62 62),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1092,(R Z5189 u86 86),Z1092,Z1092⟩,⟨(R u102 Z2057 102),Z6458,(R u102 Z2057 102),(R u102 Z2057 102)⟩,⟨(R Z2907 u128 128),Z7444,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z352 4),Z4544,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1312,Z5399,Z1312,Z1312⟩,⟨Z2243,Z6800,Z2243,Z2243⟩,⟨Z3098,Z7660,Z3098,Z3098⟩⟩,⟨⟨(R u68 Z589 68),(R Z4716 u62 62),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u14 Z1506 14),(R Z5754 u106 106),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7009,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3533,(R (R Z7836 u64 64) u128 128),Z3533,Z3533⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5027 u15 15) u62 62),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1802,Z5974,Z1802,Z1802⟩,⟨Z2715,(R (R Z7172 u64 64) u128 128),Z2715,Z2715⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4181 u62 62) u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1160,Z5232,Z1160,Z1160⟩,⟨Z2081,(R Z6589 u111 111),Z2081,Z2081⟩,⟨(R u121 Z2937 121),(R (R Z7488 u64 64) u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4582 u62 62) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1336,(R Z5417 u62 62),Z1336,Z1336⟩,⟨(R Z2290 u106 106),Z6844,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R Z3232 u64 64),(R (R Z7722 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u14 Z656 14),(R (R Z4914 u15 15) u86 86),(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R u96 Z1587 96),(R (R Z5786 u62 62) u106 106),(R u96 Z1587 96),(R u96 Z1587 96)⟩,⟨Z2606,Z7053,Z2606,Z2606⟩,Z3570⟩,⟨⟨(R Z915 u86 86),(R (R Z5054 u15 15) u62 62),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u4 Z1834 4),Z6110,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2745 117),(R (R Z7237 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3868,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u4 Z986 4),(R Z5106 u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u102 Z1968 102),Z6278,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u53 Z2819 53),Z7321,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z228,Z4252,Z228,Z228⟩,⟨(R Z1207 u32 32),Z5306,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2160,Z6716,Z2160,Z2160⟩,⟨Z2999,Z7568,Z2999,Z2999⟩⟩,⟨⟨(R u27 Z503 27),Z4660,(R u27 Z503 27),(R u27 Z503 27)⟩,⟨Z1409,(R Z5575 u62 62),Z1409,Z1409⟩,⟨Z2418,Z6904,Z2418,Z2418⟩,⟨Z3359,(R Z7760 u111 111),Z3359,Z3359⟩⟩,⟨⟨Z733,(R Z4949 u15 15),Z733,Z733⟩,⟨(R (R u96 Z1655 96) u128 128),Z5843,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2665,Z7112,Z2665,Z2665⟩,Z3642⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4060 u15 15),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u53 Z1032 53),(R Z5177 u86 86),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2009,Z6354,Z2009,Z2009⟩,⟨Z2878,(R (R Z7410 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z328,Z4411,Z328,Z328⟩,⟨(R u121 Z1279 121),(R Z5378 u106 106),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2223,Z6759,Z2223,Z2223⟩,⟨(R u121 Z3039 121),(R (R Z7622 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u4 Z560 4),Z4698,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1473,(R Z5723 u62 62),Z1473,Z1473⟩,⟨(R Z2479 u64 64),Z6972,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3452,(R (R Z7811 u64 64) u128 128),Z3452,Z3452⟩⟩,⟨⟨(R u14 Z773 14),(R Z5011 u15 15),(R u14 Z773 14),(R u14 Z773 14)⟩,⟨(R u102 Z1750 102),(R Z5864 u62 62),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2699,(R (R Z7136 u64 64) u128 128),Z2699,Z2699⟩,Z3721⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4120 u15 15),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1099,Z5197,Z1099,Z1099⟩,⟨Z2061,(R (R Z6530 u64 64) u128 128),Z2061,Z2061⟩,⟨(R Z2911 u128 128),(R Z7458 u111 111),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u68 Z366 68),Z4552,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1317,Z5404,Z1317,Z1317⟩,⟨Z2259,Z6812,Z2259,Z2259⟩,⟨Z3102,(R (R Z7672 u64 64) u128 128),Z3102,Z3102⟩⟩,⟨⟨Z599,(R Z4722 u62 62),Z599,Z599⟩,⟨(R u96 Z1530 96),(R Z5769 u106 106),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7021 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3539,(R (R Z7845 u64 64) u128 128),Z3539,Z3539⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5040 u15 15) u62 62),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1813,(R Z6018 u111 111),Z1813,Z1813⟩,⟨(R u53 Z2721 53),Z7179,(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4188 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1165,Z5259,Z1165,Z1165⟩,⟨(R u121 Z2123 121),(R (R Z6626 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2944 121),Z7494,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u65 Z424 65),Z4595,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1340,(R Z5540 u62 62),Z1340,Z1340⟩,⟨(R Z2294 u106 106),(R (R Z6855 u64 64) u128 128),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3237,(R (R (R Z7731 u64 64) u111 111) u128 128),Z3237,Z3237⟩⟩,⟨⟨(R u14 Z660 14),(R (R Z4920 u15 15) u86 86),(R u14 Z660 14),(R u14 Z660 14)⟩,⟨Z1594,(R Z5800 u62 62),Z1594,Z1594⟩,⟨Z2610,Z7071,Z2610,Z2610⟩,Z3579⟩,⟨⟨(R u27 Z935 27),(R Z5059 u86 86),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R u68 Z1848 68),Z6129,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2754 53),Z7248,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3840,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z966,(R (R Z5071 u62 62) u86 86),Z966,Z966⟩,⟨(R u68 Z1859 68),(R (R Z6165 u64 64) u128 128),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 (R u102 Z2782 102) 117),(R (R Z7277 u64 64) u128 128),(R u117 (R u102 Z2782 102) 117),(R u117 (R u102 Z2782 102) 117)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4216 u106 106),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1177,(R Z5270 u106 106),Z1177,Z1177⟩,⟨Z2138,(R Z6662 u111 111),Z2138,Z2138⟩,⟨(R u57 Z2950 57),(R (R Z7521 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z436,Z4606,Z436,Z436⟩,⟨(R u27 Z1352 27),(R Z5548 u106 106),(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨(R (R u109 (R Z2346 u101 101) 109) u125 125),(R Z6875 u111 111),(R (R u109 (R Z2346 u101 101) 109) u125 125),(R (R u109 (R Z2346 u101 101) 109) u125 125)⟩,⟨(R (R Z3263 u111 111) u125 125),(R Z7738 u111 111),(R (R Z3263 u111 111) u125 125),(R (R Z3263 u111 111) u125 125)⟩⟩,⟨⟨(R u14 Z665 14),(R Z4930 u15 15),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u96 Z1634 96),(R Z5809 u62 62),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2635,Z7082,Z2635,Z2635⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3883,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1002 68),(R (R Z5146 u62 62) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u102 (R Z1973 u101 101) 102),Z6310,(R u102 (R Z1973 u101 101) 102),(R u102 (R Z1973 u101 101) 102)⟩,⟨(R u117 Z2834 117),Z7349,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z302 u15 15),Z4301,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1218,Z5311,Z1218,Z1218⟩,⟨Z2194,(R (R Z6730 u64 64) u128 128),Z2194,Z2194⟩,⟨(R u57 Z3010 57),Z7586,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R Z540 u91 91),Z4674,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1435,(R Z5582 u62 62),Z1435,Z1435⟩,⟨Z2458,(R (R Z6931 u64 64) u128 128),Z2458,Z2458⟩,⟨Z3386,(R (R (R Z7767 u64 64) u111 111) u128 128),Z3386,Z3386⟩⟩,⟨⟨Z742,(R Z4972 u15 15),Z742,Z742⟩,⟨(R u65 Z1689 65),Z5851,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2671,Z7119,Z2671,Z2671⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4088 u15 15),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u117 Z1067 117),(R Z5182 u86 86),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2027 u101 101) u111 111),(R (R Z6398 u64 64) u128 128),(R (R Z2027 u101 101) u111 111),(R (R Z2027 u101 101) u111 111)⟩,⟨Z2892,Z7428,Z2892,Z2892⟩⟩,⟨⟨(R u4 Z339 4),Z4418,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1299,Z5385,Z1299,Z1299⟩,⟨(R Z2236 u111 111),(R (R Z6778 u64 64) u128 128),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R Z3074 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u68 Z574 68),Z4706,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1495 u125 125),(R Z5745 u62 62),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2498,Z6986,Z2498,Z2498⟩,⟨Z3491,Z7825,Z3491,Z3491⟩⟩,⟨⟨Z793,(R (R Z5018 u15 15) u106 106),Z793,Z793⟩,⟨Z1788,(R Z5869 u62 62),Z1788,Z1788⟩,⟨Z2705,(R (R Z7157 u64 64) u128 128),Z2705,Z2705⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4148 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1135,Z5203,Z1135,Z1135⟩,⟨(R u102 Z2067 102),Z6549,(R u102 Z2067 102),(R u102 Z2067 102)⟩,⟨(R u57 Z2928 57),(R Z7471 u111 111),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z377 68),(R Z4563 u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1326,Z5409,Z1326,Z1326⟩,⟨Z2274,(R (R Z6828 u64 64) u128 128),Z2274,Z2274⟩,⟨Z3203,(R (R Z7687 u64 64) u128 128),Z3203,Z3203⟩⟩,⟨⟨(R u109 Z641 109),(R Z4729 u62 62),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨(R u27 Z1564 27),(R Z5778 u106 106),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2582,(R (R (R Z7035 u64 64) u111 111) u128 128),Z2582,Z2582⟩,⟨Z3547,(R (R Z7851 u64 64) u128 128),Z3547,Z3547⟩⟩,⟨⟨Z888,(R Z5046 u15 15),Z888,Z888⟩,⟨Z1818,Z6062,Z1818,Z1818⟩,⟨(R u53 Z2729 53),(R (R Z7201 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3859,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z970,(R (R Z5078 u86 86) u106 106),Z970,Z970⟩,⟨(R u68 Z1864 68),Z6206,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,(R (R Z7286 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z202 65),Z4242,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1181,(R Z5296 u62 62),Z1181,Z1181⟩,⟨Z2147,Z6682,Z2147,Z2147⟩,⟨(R u121 Z2973 121),Z7534,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z464,(R Z4613 u62 62),Z464,Z464⟩,⟨(R u27 Z1367 27),(R Z5557 u62 62),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u109 (R u102 Z2376 102) 109),(R (R Z6883 u64 64) u128 128),(R u109 (R u102 Z2376 102) 109),(R u109 (R u102 Z2376 102) 109)⟩,⟨Z3339,Z7744,Z3339,Z3339⟩⟩,⟨⟨(R u14 Z669 14),(R Z4936 u15 15),(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 Z1640 96),(R Z5814 u62 62),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2649,(R (R Z7094 u64 64) u128 128),Z2649,Z2649⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z3935 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u68 Z1010 68),(R (R (R Z5155 u62 62) u86 86) u106 106),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1981,Z6330,Z1981,Z1981⟩,⟨(R u117 Z2844 117),(R (R Z7382 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z315,Z4309,Z315,Z315⟩,⟨Z1235,(R Z5338 u62 62),Z1235,Z1235⟩,⟨Z2204,Z6738,Z2204,Z2204⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7594 u111 111),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4685 u62 62),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R Z1444 u91 91),(R Z5586 u62 62),(R Z1444 u91 91),(R Z1444 u91 91)⟩,⟨Z2465,(R (R Z6945 u64 64) u128 128),Z2465,Z2465⟩,⟨Z3417,(R Z7788 u111 111),Z3417,Z3417⟩⟩,⟨⟨(R Z753 u111 111),(R (R Z4977 u15 15) u62 62),(R Z753 u111 111),(R Z753 u111 111)⟩,⟨Z1712,Z5856,Z1712,Z1712⟩,⟨Z2684,(R Z7125 u111 111),Z2684,Z2684⟩,Z3707⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4108 u15 15),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1088,(R Z5186 u86 86),Z1088,Z1088⟩,⟨(R Z2052 u38 38),(R Z6438 u111 111),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2901,(R Z7441 u111 111),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z346 4),Z4538,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1309,Z5389,Z1309,Z1309⟩,⟨(R Z2240 u111 111),Z6789,(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨Z3092,(R Z7649 u111 111),Z3092,Z3092⟩⟩,⟨⟨(R u68 Z583 68),(R Z4713 u62 62),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1499 u125 125),(R Z5750 u62 62),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R Z2504 u111 111) u128 128),(R (R Z7000 u64 64) u128 128),(R (R Z2504 u111 111) u128 128),(R (R Z2504 u111 111) u128 128)⟩,⟨Z3528,(R (R (R Z7831 u64 64) u111 111) u128 128),Z3528,Z3528⟩⟩,⟨⟨(R Z806 u78 78),(R Z5024 u15 15),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1796,Z5958,Z1796,Z1796⟩,⟨Z2710,(R (R Z7166 u64 64) u128 128),Z2710,Z2710⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4172 u86 86),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1155,(R Z5225 u106 106),Z1155,Z1155⟩,⟨(R u102 Z2072 102),(R (R Z6565 u64 64) u128 128),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z2933 121),(R (R Z7482 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z387,(R Z4574 u106 106),Z387,Z387⟩,⟨Z1331,(R Z5413 u62 62),Z1331,Z1331⟩,⟨Z2285,(R Z6836 u111 111),Z2285,Z2285⟩,⟨(R (R Z3208 u125 125) u128 128),Z7699,(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z653 14),(R (R Z4905 u15 15) u86 86),(R u14 Z653 14),(R u14 Z653 14)⟩,⟨(R u96 Z1581 96),(R Z5783 u106 106),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨Z2599,Z7042,Z2599,Z2599⟩,Z3564⟩,⟨⟨(R Z911 u86 86),(R Z5051 u15 15),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u4 Z1828 4),(R Z6090 u111 111),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u117 Z2738 117),Z7221,(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3863,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u4 Z980 4),(R Z5084 u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u102 Z1964 102),Z6234,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u53 Z2810 53),Z7296,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4246 u62 62),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1186,Z5302,Z1186,Z1186⟩,⟨Z2157,(R Z6702 u111 111),Z2157,Z2157⟩,⟨(R u121 Z2979 121),(R (R (R Z7565 u64 64) u111 111) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4620,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u27 Z1398 27),Z5568,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2406,(R Z6898 u111 111),Z2406,Z2406⟩,⟨Z3353,(R (R Z7753 u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u14 Z675 14),(R Z4945 u15 15),(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u96 Z1649 96),Z5839,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2661,Z7105,Z2661,Z2661⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4054 u15 15),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u68 Z1016 68),(R Z5172 u86 86),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1990,(R (R Z6345 u64 64) u128 128),Z1990,Z1990⟩,⟨(R u117 Z2848 117),(R (R (R Z7396 u64 64) u111 111) u128 128),(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z322,Z4396,Z322,Z322⟩,⟨(R u121 Z1268 121),(R Z5373 u106 106),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2215,Z6749,Z2215,Z2215⟩,⟨(R u121 Z3028 121),(R (R Z7604 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u4 Z554 4),Z4692,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1470,(R Z5716 u106 106),Z1470,Z1470⟩,⟨(R Z2475 u64 64),Z6961,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3427,(R (R Z7796 u64 64) u128 128),Z3427,Z3427⟩⟩,⟨⟨(R Z757 u111 111),(R Z5005 u15 15),(R Z757 u111 111),(R Z757 u111 111)⟩,⟨Z1736,Z5861,Z1736,Z1736⟩,⟨Z2695,Z7132,Z2695,Z2695⟩,Z3716⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4115 u15 15) u62 62),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1093,(R (R Z5190 u62 62) u86 86),Z1093,Z1093⟩,⟨(R u102 Z2058 102),(R (R Z6490 u64 64) u128 128),(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨Z2908,Z7449,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z353 4),(R Z4545 u62 62),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1313,(R Z5401 u62 62),Z1313,Z1313⟩,⟨Z2245,(R (R Z6805 u64 64) u128 128),Z2245,Z2245⟩,⟨(R Z3099 u128 128),Z7665,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R u68 Z590 68),Z4718,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u14 Z1508 14),(R Z5758 u106 106),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7014,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3534,(R (R Z7839 u64 64) u128 128),Z3534,Z3534⟩⟩,⟨⟨(R u65 Z845 65),(R Z5036 u15 15),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1803,Z5990,Z1803,Z1803⟩,⟨Z2716,Z7173,Z2716,Z2716⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4182 u62 62) u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1161,(R Z5233 u62 62),Z1161,Z1161⟩,⟨Z2083,Z6594,Z2083,Z2083⟩,⟨(R u121 Z2938 121),Z7491,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4584 u62 62) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1337,Z5533,Z1337,Z1337⟩,⟨(R Z2291 u106 106),(R Z6845 u111 111),(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R Z3233 u64 64),(R Z7724 u111 111),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u14 Z657 14),(R (R Z4915 u15 15) u86 86),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u96 Z1588 96),(R Z5787 u106 106),(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2607,Z7057,Z2607,Z2607⟩,Z3574⟩,⟨⟨(R Z916 u86 86),(R Z5055 u15 15),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨(R u4 Z1836 4),Z6114,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2748 117),Z7238,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3875,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u4 Z987 4),(R Z5109 u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u102 Z1969 102),(R (R Z6290 u64 64) u128 128),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u53 Z2820 53),Z7323,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R Z251 u38 38),Z4258,(R Z251 u38 38),(R Z251 u38 38)⟩,⟨(R Z1208 u32 32),Z5307,(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2161,Z6718,Z2161,Z2161⟩,⟨(R u57 Z3000 57),Z7576,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R Z515 u15 15),Z4663,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1420 u32 32),Z5576,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R (R Z2423 u15 15) u45 45),Z6910,(R (R Z2423 u15 15) u45 45),(R (R Z2423 u15 15) u45 45)⟩,⟨Z3373,(R (R Z7762 u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z734,(R (R Z4950 u15 15) u62 62),Z734,Z734⟩,⟨(R (R u96 Z1656 96) u128 128),(R Z5845 u62 62),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2666,Z7113,Z2666,Z2666⟩,Z3644⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4068 u15 15),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u53 Z1038 53),(R Z5178 u86 86),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2010,Z6358,Z2010,Z2010⟩,⟨(R Z2880 u64 64),Z7412,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z329,Z4412,Z329,Z329⟩,⟨(R u121 Z1280 121),(R Z5379 u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2224,(R (R Z6763 u64 64) u128 128),Z2224,Z2224⟩,⟨(R Z3050 u91 91),Z7625,(R Z3050 u91 91),(R Z3050 u91 91)⟩⟩,⟨⟨(R u4 Z561 4),Z4700,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1476,(R Z5736 u62 62),Z1476,Z1476⟩,⟨(R Z2480 u64 64),Z6976,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3455,(R (R (R Z7816 u64 64) u111 111) u128 128),Z3455,Z3455⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R Z5012 u15 15) u106 106),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨(R Z1762 u106 106),Z5865,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2700,(R Z7142 u111 111),Z2700,Z2700⟩,Z3722⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z4122 u86 86),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨Z1101,(R Z5198 u106 106),Z1101,Z1101⟩,⟨Z2062,Z6533,Z2062,Z2062⟩,⟨(R u57 Z2917 57),(R (R Z7460 u64 64) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z367 68),(R Z4554 u106 106),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1319,Z5405,Z1319,Z1319⟩,⟨Z2264,Z6813,Z2264,Z2264⟩,⟨(R Z3103 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z637,(R Z4724 u62 62),Z637,Z637⟩,⟨Z1533,(R Z5770 u106 106),Z1533,Z1533⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7026 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3540,(R Z7846 u111 111),Z3540,Z3540⟩⟩,⟨⟨Z859,(R Z5041 u15 15),Z859,Z859⟩,⟨Z1814,(R (R Z6026 u64 64) u128 128),Z1814,Z1814⟩,⟨(R u53 Z2722 53),(R (R Z7187 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3783⟩⟩,⟨⟨⟨(R u68 Z170 68),Z4190,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1166,Z5261,Z1166,Z1166⟩,⟨(R u121 Z2125 121),Z6630,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R u121 Z2945 121) u125 125),Z7496,(R (R u121 Z2945 121) u125 125),(R (R u121 Z2945 121) u125 125)⟩⟩,⟨⟨(R u65 Z427 65),Z4596,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u27 Z1344 27),Z5541,(R u27 Z1344 27),(R u27 Z1344 27)⟩,⟨(R u109 Z2328 109),Z6856,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R Z7732 u64 64) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128),(R (R (R Z3258 u111 111) u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z661 14),(R Z4921 u15 15),(R u14 Z661 14),(R u14 Z661 14)⟩,⟨Z1595,Z5801,Z1595,Z1595⟩,⟨Z2611,Z7072,Z2611,Z2611⟩,Z3582⟩,⟨⟨Z940,(R Z5066 u86 86),Z940,Z940⟩,⟨(R u68 Z1851 68),Z6130,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2757 53),Z7252,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3841,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z967 u91 91),(R Z5072 u86 86),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u68 Z1860 68),(R (R Z6166 u64 64) u128 128),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2784 117),(R (R Z7282 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z175,Z4220,Z175,Z175⟩,⟨Z1178,(R (R Z5275 u62 62) u106 106),Z1178,Z1178⟩,⟨Z2140,(R (R Z6670 u64 64) u128 128),Z2140,Z2140⟩,⟨(R u57 Z2954 57),Z7522,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z440,Z4608,Z440,Z440⟩,⟨(R u27 Z1358 27),(R (R Z5549 u62 62) u106 106),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R (R Z6877 u64 64) u128 128),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2347 u101 101) 109) u111 111) u125 125)⟩,⟨Z3331,Z7739,Z3331,Z3331⟩⟩,⟨⟨(R u14 Z666 14),(R Z4933 u15 15),(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1635 96),Z5811,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2639,Z7085,Z2639,Z2639⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3884,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u68 Z1004 68),(R (R Z5148 u86 86) u106 106),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u102 (R Z1974 u101 101) 102),Z6318,(R u102 (R Z1974 u101 101) 102),(R u102 (R Z1974 u101 101) 102)⟩,⟨(R u117 Z2835 117),(R (R Z7352 u64 64) u128 128),(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R Z303 u15 15),Z4303,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 Z1226 96),(R Z5312 u62 62),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2196,Z6732,Z2196,Z2196⟩,⟨(R u57 Z3011 57),(R (R Z7587 u64 64) u128 128),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z541,Z4681,Z541,Z541⟩,⟨Z1436,Z5583,Z1436,Z1436⟩,⟨Z2459,Z6934,Z2459,Z2459⟩,⟨Z3388,(R (R Z7768 u64 64) u128 128),Z3388,Z3388⟩⟩,⟨⟨Z743,(R Z4973 u15 15),Z743,Z743⟩,⟨(R u65 Z1694 65),(R Z5852 u62 62),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2672,Z7122,Z2672,Z2672⟩,Z3691⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4096 u15 15),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u117 Z1069 117),(R Z5183 u86 86),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R (R Z2029 u101 101) u111 111),Z6410,(R (R Z2029 u101 101) u111 111),(R (R Z2029 u101 101) u111 111)⟩,⟨Z2895,(R (R Z7433 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u4 Z340 4),(R Z4514 u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1300,Z5386,Z1300,Z1300⟩,⟨(R Z2237 u111 111),Z6781,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R Z3075 u64 64),Z7641,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u68 Z577 68),Z4708,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R Z1496 u125 125),Z5746,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R (R Z2501 u111 111) u128 128),Z6990,(R (R Z2501 u111 111) u128 128),(R (R Z2501 u111 111) u128 128)⟩,⟨Z3505,(R (R Z7826 u64 64) u128 128),Z3505,Z3505⟩⟩,⟨⟨(R u96 Z794 96),(R (R (R Z5019 u15 15) u62 62) u106 106),(R u96 Z794 96),(R u96 Z794 96)⟩,⟨Z1789,Z5870,Z1789,Z1789⟩,⟨Z2706,(R Z7160 u111 111),Z2706,Z2706⟩,Z3754⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R Z4150 u86 86) u106 106),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1137,(R Z5206 u62 62),Z1137,Z1137⟩,⟨(R u102 Z2068 102),Z6550,(R u102 Z2068 102),(R u102 Z2068 102)⟩,⟨(R u57 Z2929 57),Z7472,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4567 u106 106),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1328,(R Z5410 u62 62),Z1328,Z1328⟩,⟨Z2275,Z6833,Z2275,Z2275⟩,⟨(R (R Z3205 u125 125) u128 128),Z7688,(R (R Z3205 u125 125) u128 128),(R (R Z3205 u125 125) u128 128)⟩⟩,⟨⟨(R u109 Z644 109),(R Z4730 u62 62),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u27 Z1566 27),(R Z5779 u106 106),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2583,(R (R Z7036 u64 64) u128 128),Z2583,Z2583⟩,⟨Z3548,(R (R (R Z7852 u64 64) u111 111) u128 128),Z3548,Z3548⟩⟩,⟨⟨Z892,(R Z5047 u15 15),Z892,Z892⟩,⟨(R u4 Z1822 4),Z6074,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2732 53),(R (R Z7214 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3860,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u4 Z973 4),(R Z5079 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u102 Z1961 102),Z6214,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u53 Z2807 53),(R (R Z7289 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z206 65),Z4243,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1182,Z5297,Z1182,Z1182⟩,⟨Z2149,(R (R Z6685 u64 64) u128 128),Z2149,Z2149⟩,⟨(R u121 Z2974 121),(R (R Z7538 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4614 u62 62),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1394,Z5558,Z1394,Z1394⟩,⟨(R u109 Z2377 109),Z6888,(R u109 Z2377 109),(R u109 Z2377 109)⟩,⟨Z3341,(R Z7745 u111 111),Z3341,Z3341⟩⟩,⟨⟨(R u14 Z670 14),(R Z4938 u15 15),(R u14 Z670 14),(R u14 Z670 14)⟩,⟨(R u96 Z1643 96),Z5815,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2658,Z7096,Z2658,Z2658⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3963,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u68 Z1012 68),(R Z5159 u86 86),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1982,Z6334,Z1982,Z1982⟩,⟨(R u117 Z2845 117),(R (R Z7387 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z316,Z4310,Z316,Z316⟩,⟨(R u57 (R u27 Z1239 27) 57),Z5366,(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2207,Z6740,Z2207,Z2207⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7596 u64 64) u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z546,(R Z4686 u62 62),Z546,Z546⟩,⟨Z1447,(R Z5708 u106 106),Z1447,Z1447⟩,⟨Z2467,Z6946,Z2467,Z2467⟩,⟨Z3422,(R (R Z7790 u64 64) u128 128),Z3422,Z3422⟩⟩,⟨⟨(R Z754 u111 111),(R Z4978 u15 15),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1720,(R Z5858 u62 62),Z1720,Z1720⟩,⟨Z2690,(R (R Z7127 u64 64) u128 128),Z2690,Z2690⟩,Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4112 u15 15),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1090,(R Z5187 u86 86),Z1090,Z1090⟩,⟨(R Z2053 u38 38),(R (R Z6446 u64 64) u128 128),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2904,Z7442,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z347 4),Z4540,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1310,Z5397,Z1310,Z1310⟩,⟨(R Z2241 u111 111),(R (R Z6792 u64 64) u128 128),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨Z3093,(R (R Z7651 u64 64) u128 128),Z3093,Z3093⟩⟩,⟨⟨(R u68 Z586 68),(R Z4714 u62 62),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1500,Z5751,Z1500,Z1500⟩,⟨(R (R Z2505 u111 111) u128 128),Z7007,(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,⟨Z3530,(R (R Z7832 u64 64) u128 128),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z814 1),(R Z5025 u15 15),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1797,Z5966,Z1797,Z1797⟩,⟨Z2713,(R (R Z7169 u64 64) u128 128),Z2713,Z2713⟩,Z3760⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4177 u86 86),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1156,Z5228,Z1156,Z1156⟩,⟨Z2073,(R (R Z6566 u64 64) u128 128),Z2073,Z2073⟩,⟨(R u121 Z2934 121),(R (R Z7485 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4579 u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1334,Z5414,Z1334,Z1334⟩,⟨Z2287,(R (R Z6838 u64 64) u128 128),Z2287,Z2287⟩,⟨(R Z3209 u125 125),(R (R Z7704 u64 64) u128 128),(R Z3209 u125 125),(R Z3209 u125 125)⟩⟩,⟨⟨(R u14 Z654 14),(R (R Z4907 u15 15) u86 86),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R u96 Z1582 96),(R (R Z5784 u62 62) u106 106),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2600,Z7044,Z2600,Z2600⟩,Z3566⟩,⟨⟨(R Z913 u86 86),(R (R Z5052 u15 15) u62 62),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u4 Z1831 4),(R (R Z6098 u64 64) u128 128),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u117 Z2741 117),(R Z7224 u111 111),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3864,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u4 Z982 4),(R Z5085 u86 86),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u102 Z1965 102),Z6238,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u53 Z2817 53),Z7297,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z218 65),(R Z4248 u62 62),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1195,Z5303,Z1195,Z1195⟩,⟨Z2158,(R (R (R Z6706 u64 64) u111 111) u128 128),Z2158,Z2158⟩,⟨(R u121 Z2981 121),(R (R Z7566 u64 64) u128 128),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4651,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R u27 Z1403 27),(R Z5570 u62 62),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2407,Z6899,Z2407,Z2407⟩,⟨Z3355,(R (R Z7758 u64 64) u128 128),Z3355,Z3355⟩⟩,⟨⟨(R u14 Z677 14),(R Z4946 u15 15),(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R u96 Z1653 96),(R Z5841 u62 62),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2662,(R (R Z7106 u64 64) u128 128),Z2662,Z2662⟩,Z3637⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4056 u15 15),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1023,(R Z5174 u86 86),Z1023,Z1023⟩,⟨Z1995,(R (R Z6346 u64 64) u128 128),Z1995,Z1995⟩,⟨Z2857,(R (R Z7397 u64 64) u128 128),Z2857,Z2857⟩⟩,⟨⟨Z323,Z4398,Z323,Z323⟩,⟨(R u121 Z1270 121),(R Z5376 u106 106),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2217,Z6751,Z2217,Z2217⟩,⟨(R u121 Z3036 121),Z7607,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u4 Z555 4),Z4694,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1471,Z5718,Z1471,Z1471⟩,⟨(R Z2477 u64 64),Z6969,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3428,(R (R Z7802 u64 64) u128 128),Z3428,Z3428⟩⟩,⟨⟨Z758,(R Z5008 u15 15),Z758,Z758⟩,⟨(R u102 Z1739 102),(R Z5862 u62 62),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2697,Z7133,Z2697,Z2697⟩,Z3718⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4116 u15 15) u62 62),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1097,(R Z5191 u86 86),Z1097,Z1097⟩,⟨(R u102 Z2059 102),Z6494,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R Z2909 u128 128),(R Z7450 u111 111),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u68 Z361 68),(R Z4546 u62 62),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1315,Z5402,Z1315,Z1315⟩,⟨Z2248,Z6808,Z2248,Z2248⟩,⟨(R Z3100 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z592 68),Z4720,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u14 Z1517 14),(R (R Z5759 u62 62) u106 106),(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7015 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3536,(R (R (R Z7841 u64 64) u111 111) u128 128),Z3536,Z3536⟩⟩,⟨⟨(R u65 Z849 65),(R Z5037 u15 15),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1805,Z5994,Z1805,Z1805⟩,⟨Z2717,Z7174,Z2717,Z2717⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4184 u62 62) u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1162,Z5234,Z1162,Z1162⟩,⟨(R u57 Z2086 57),(R (R Z6597 u64 64) u128 128),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2942 121),Z7492,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4586 u106 106),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1338,Z5535,Z1338,Z1338⟩,⟨(R Z2292 u106 106),(R (R Z6847 u64 64) u128 128),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3234 u64 64),(R (R Z7726 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u14 Z658 14),(R (R Z4918 u15 15) u86 86),(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R u96 Z1589 96),(R (R Z5788 u62 62) u106 106),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2608,Z7058,Z2608,Z2608⟩,Z3575⟩,⟨⟨Z917,(R (R Z5056 u15 15) u62 62),Z917,Z917⟩,⟨(R u4 Z1837 4),Z6118,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R (R u117 (R Z2752 u101 101) 117) u125 125),Z7242,(R (R u117 (R Z2752 u101 101) 117) u125 125),(R (R u117 (R Z2752 u101 101) 117) u125 125)⟩,Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3880,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u4 Z989 4),(R Z5111 u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u102 Z1970 102),Z6294,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u53 Z2821 53),(R (R Z7331 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u102 Z258 102),Z4260,(R u102 Z258 102),(R u102 Z258 102)⟩,⟨(R u96 Z1213 96),(R Z5308 u62 62),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2162,Z6719,Z2162,Z2162⟩,⟨(R u57 Z3001 57),(R (R Z7577 u64 64) u128 128),(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z523,(R Z4665 u62 62),Z523,Z523⟩,⟨(R u96 Z1431 96),Z5577,(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨Z2454,(R (R Z6916 u64 64) u128 128),Z2454,Z2454⟩,⟨Z3382,(R Z7763 u111 111),Z3382,Z3382⟩⟩,⟨⟨Z736,(R Z4951 u15 15),Z736,Z736⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5848 u62 62),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2667,(R Z7115 u111 111),Z2667,Z2667⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4080 u15 15),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u117 Z1062 117),(R Z5179 u86 86),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2024 u101 101) u111 111),Z6362,(R (R Z2024 u101 101) u111 111),(R (R Z2024 u101 101) u111 111)⟩,⟨(R Z2881 u64 64),Z7414,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z330,(R Z4413 u62 62),Z330,Z330⟩,⟨(R Z1282 u91 91),(R (R Z5380 u62 62) u106 106),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2225,Z6764,Z2225,Z2225⟩,⟨Z3052,(R (R Z7626 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u4 Z563 4),(R Z4701 u62 62),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1479,Z5737,Z1479,Z1479⟩,⟨Z2491,Z6980,Z2491,Z2491⟩,⟨Z3456,(R (R Z7817 u64 64) u128 128),Z3456,Z3456⟩⟩,⟨⟨(R u96 Z790 96),(R (R Z5014 u15 15) u106 106),(R u96 Z790 96),(R u96 Z790 96)⟩,⟨Z1765,(R Z5866 u62 62),Z1765,Z1765⟩,⟨Z2701,(R (R Z7144 u64 64) u128 128),Z2701,Z2701⟩,Z3725⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4124 u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1102,Z5199,Z1102,Z1102⟩,⟨Z2064,Z6534,Z2064,Z2064⟩,⟨(R u57 Z2920 57),Z7461,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z371 68),(R Z4555 u106 106),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1320,(R Z5406 u62 62),Z1320,Z1320⟩,⟨Z2266,(R (R Z6817 u64 64) u128 128),Z2266,Z2266⟩,⟨(R Z3104 u128 128),(R (R Z7681 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R u109 Z638 109),Z4726,(R u109 Z638 109),(R u109 Z638 109)⟩,⟨(R u96 Z1539 96),(R (R Z5772 u62 62) u106 106),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2560,(R Z7028 u111 111),Z2560,Z2560⟩,⟨Z3543,(R (R (R Z7847 u64 64) u111 111) u128 128),Z3543,Z3543⟩⟩,⟨⟨Z864,(R Z5042 u15 15),Z864,Z864⟩,⟨Z1815,Z6034,Z1815,Z1815⟩,⟨(R u53 Z2723 53),Z7189,(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3784⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4198,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1172,Z5265,Z1172,Z1172⟩,⟨(R u121 (R u109 Z2126 109) 121),Z6634,(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨Z2946,(R (R Z7500 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u65 Z428 65),Z4599,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u27 Z1346 27),(R Z5542 u106 106),(R u27 Z1346 27),(R u27 Z1346 27)⟩,⟨(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R Z6862 u64 64) u128 128),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125),(R (R (R u109 (R Z2342 u101 101) 109) u111 111) u125 125)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7733,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u14 Z662 14),(R Z4923 u15 15),(R u14 Z662 14),(R u14 Z662 14)⟩,⟨Z1599,(R Z5805 u62 62),Z1599,Z1599⟩,⟨Z2613,Z7077,Z2613,Z2613⟩,Z3583⟩,⟨⟨Z944,(R Z5067 u86 86),Z944,Z944⟩,⟨(R u68 Z1853 68),Z6131,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2760 53),(R (R Z7256 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3835⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32886 ok32886)
