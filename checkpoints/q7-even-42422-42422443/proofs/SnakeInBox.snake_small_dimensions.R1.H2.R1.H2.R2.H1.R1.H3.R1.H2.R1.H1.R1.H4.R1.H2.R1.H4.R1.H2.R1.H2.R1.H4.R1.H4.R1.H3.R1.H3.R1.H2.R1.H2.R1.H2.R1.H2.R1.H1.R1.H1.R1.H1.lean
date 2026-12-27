import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s24646 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 131953475846196) (lf 155659) (lf 155659)) (node (lf 8781442908838841073806) (lf 1022431476434206768) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 132506252353737) (lf 1044923081460252704) (lf 132506252353737) (lf 132506252353737)) (lf 958547)) (node (node (lf 10805715085) (lf 8043600170231632674868) (lf 10805715085) (lf 10805715085)) (node (lf 105015642742935) (lf 7231916387398939181068) (lf 105015642742935) (lf 105015642742935)) (node (lf 1126021967331868874) (lf 8191246182614638837816) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 14020088513050675347548)) (node (node (lf 12550627475) (lf 131956428636256) (lf 12550627475) (lf 12550627475)) (node (lf 4094042145) (lf 855766402504769556) (lf 4094042145) (lf 4094042145)) (lf 843875) (lf 3211543)) (node (node (lf 125356406538405) (lf 1022435872601735188) (lf 125356406538405) (lf 125356406538405)) (node (lf 13758980291) (lf 6493974574551758274586) (lf 13758980291) (lf 13758980291)) (lf 1958059) (lf 3408225))) (node (node (node (lf 598057) (lf 123158993305676) (lf 598057) (lf 598057)) (node (lf 3959857203) (lf 140754334187576) (lf 3959857203) (lf 3959857203)) (node (lf 52232641372183) (lf 1153018272770555942) (lf 52232641372183) (lf 52232641372183)) (lf 2056419)) (node (node (lf 10403111059) (lf 9371927873127721943092) (lf 10403111059) (lf 10403111059)) (node (lf 3825639465) (lf 5534689832924518449166) (lf 3825639465) (lf 3825639465)) (node (lf 6510338135) (lf 999902477678247996) (lf 6510338135) (lf 6510338135)) (lf 1720444884832141406)) (node (node (lf 12684894349) (lf 8486529217773582450784) (lf 12684894349) (lf 12684894349)) (node (lf 11953940561512800755778) (lf 1153024868632461332) (lf 11953940561512800755778) (lf 11953940561512800755778)) (lf 9003056068993060733092) (lf 3424565)) (node (node (lf 1384489) (lf 1022439171270885398) (lf 1384489) (lf 1384489)) (node (lf 112713566560397) (lf 140750240301082) (lf 112713566560397) (lf 112713566560397)) (lf 16175177933) (lf 3408241))) (node (node (node (lf 10403045515) (lf 123159932829786) (lf 10403045515) (lf 10403045515)) (node (lf 31339638464533) (lf 1022431477776384068) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804653068487) (lf 936853187909517360) (lf 135804653068487) (lf 135804653068487)) (lf 16443547829)) (node (node (lf 5838921751) (lf 119859250413626) (lf 5838921751) (lf 5838921751)) (node (lf 11585104749883086422042) (lf 855768601125404686) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1144037465621479638) (lf 140750776664134) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 141304359002353)) (node (node (lf 6375563279) (lf 1022431474018287628) (lf 6375563279) (lf 6375563279)) (node (lf 13490512067) (lf 855771900197208086) (lf 13490512067) (lf 13490512067)) (lf 7047258153) (lf 3522881)) (node (node (lf 12416524453) (lf 1022420480244023328) (lf 12416524453) (lf 12416524453)) (node (lf 14027382927) (lf 1153018272367902752) (lf 14027382927) (lf 14027382927)) (lf 17114718439) (lf 3187075))) (node (node (node (lf 95667176464522) (lf 112161863598126) (lf 95667176464522) (lf 95667176464522)) (node (lf 9002857884217955877012) (lf 140752723771472) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 123159866687688) (lf 1044931877553274928) (lf 123159866687688) (lf 123159866687688)) (lf 16577650871)) (node (node (lf 5972893717) (lf 8855464088253328293964) (lf 5972893717) (lf 5972893717)) (node (lf 1423205656064114740) (lf 8191183109130111352846) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 123710025179345) (lf 1153049062854688862) (lf 123710025179345) (lf 123710025179345)) (lf 3260681)) (node (node (lf 11476967587) (lf 1022425976594284558) (lf 11476967587) (lf 11476967587)) (node (lf 7047094345) (lf 855787293360226326) (lf 7047094345) (lf 7047094345)) (lf 893003) (lf 3424599)) (node (node (lf 11142328842871013457958) (lf 1022425978070679588) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 62127843418129) (lf 140750240350240) (lf 62127843418129) (lf 62127843418129)) (lf 132507057856721) (lf 98967723868206)))) (node (node (node (node (lf 548883) (lf 119858981978166) (lf 548883) (lf 548883)) (node (lf 7583703087) (lf 1044959919931719728) (lf 7583703087) (lf 7583703087)) (node (lf 6107619411) (lf 1153049058693939232) (lf 6107619411) (lf 6107619411)) (lf 974899)) (node (node (lf 14027071633) (lf 8043699249423435006004) (lf 14027071633) (lf 14027071633)) (node (lf 7010591510958326464662) (lf 855785093665849356) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 9224371956382669815962) (lf 1153040264211398712) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 114852565098911132447113276)) (node (node (lf 14698373275) (lf 138553766936676) (lf 14698373275) (lf 14698373275)) (node (lf 175925887369248) (lf 855771900062990356) (lf 175925887369248) (lf 175925887369248)) (lf 1859747) (lf 3195173)) (node (node (lf 10847144907794660253730) (lf 1022401787874983958) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1794251) (lf 8191075029336124031002) (lf 1794251) (lf 1794251)) (lf 2056363) (lf 3375461))) (node (node (node (lf 1646737) (lf 1785946) (lf 1646737) (lf 1646737)) (node (lf 12148170915) (lf 1022435875286089788) (lf 12148170915) (lf 12148170915)) (node (lf 103367511432038389123694614) (lf 1153022670817132582) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (lf 1859763)) (node (node (lf 14161240211) (lf 102266795671606) (lf 14161240211) (lf 14161240211)) (node (lf 101717107974313) (lf 5682272792713718054926) (lf 101717107974313) (lf 101717107974313)) (node (lf 8523604059) (lf 999917877283504216) (lf 8523604059) (lf 8523604059)) (lf 141304358953183)) (node (node (lf 103364831690900) (lf 1022395190134030348) (lf 103364831690900) (lf 103364831690900)) (node (lf 125907840344261) (lf 1153049057888632852) (lf 125907840344261) (lf 125907840344261)) (lf 108203214782563847118798918) (lf 3359035)) (node (node (lf 7046766631) (lf 1022418280818081818) (lf 7046766631) (lf 7046766631)) (node (lf 130305886822541) (lf 8560289133987883630618) (lf 130305886822541) (lf 130305886822541)) (lf 1135039063399366860) (lf 3359091))) (node (node (node (lf 13624369291) (lf 139652607492186) (lf 13624369291) (lf 13624369291)) (node (lf 101716973740197) (lf 1044959921273897028) (lf 101716973740197) (lf 101716973740197)) (node (lf 8191327264458147414166) (lf 1044939578966605872) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 974935)) (node (node (lf 100065759912082) (lf 8855419042361449857082) (lf 100065759912082) (lf 100065759912082)) (node (lf 105015911276699) (lf 6493974567954688507918) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332690051105) (lf 8191327260602071187536) (lf 53332690051105) (lf 53332690051105)) (lf 141304291885296)) (node (node (lf 1318945) (lf 1044959917515800588) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 8560009908611962896406) (lf 127008023044291) (lf 127008023044291)) (lf 132506789404841) (lf 3260741)) (node (node (lf 15637881001) (lf 1022431475360464928) (lf 15637881001) (lf 15637881001)) (node (lf 13624729743) (lf 8560118000500578123808) (lf 13624729743) (lf 13624729743)) (lf 17114718383) (lf 3416479))) (node (node (node (lf 3288473615) (lf 126455514972206) (lf 3288473615) (lf 3288473615)) (node (lf 11437512781245968695334) (lf 140752723837016) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 1008925627905540248) (lf 855787295641927736) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 1693418338862694456)) (node (node (lf 10268893333) (lf 125358687682646) (lf 10268893333) (lf 10268893333)) (node (lf 16980091061) (lf 1153024868229808142) (lf 16980091061) (lf 16980091061)) (lf 123710025113761) (lf 3244301)) (node (node (lf 1351717) (lf 1022439170734014478) (lf 1351717) (lf 1351717)) (node (lf 14564270279) (lf 999903580947988502) (lf 14564270279) (lf 14564270279)) (lf 909355) (lf 3277145)) (node (node (lf 105015240155307) (lf 1044959919126413348) (lf 105015240155307) (lf 105015240155307)) (node (lf 101553901350691461164236816) (lf 1153029267484344352) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 141303419314385) (lf 117659421818926)))) (node (node (node (node (lf 1335443) (lf 117660227125306) (lf 1335443) (lf 1335443)) (node (lf 132503030849705) (lf 104465953480760) (lf 132503030849705) (lf 132503030849705)) (node (lf 14698569923) (lf 7674674287159932289060) (lf 14698569923) (lf 14698569923)) (lf 2023669)) (node (node (lf 1812111379) (lf 119858847760436) (lf 1812111379) (lf 1812111379)) (node (lf 9076653869361651826838) (lf 8191237151226128269324) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725987057741) (lf 1153049060304551992) (lf 68725987057741) (lf 68725987057741)) (lf 1153060609606975724)) (node (node (lf 10805797013) (lf 8265123247394833252438) (lf 10805797013) (lf 10805797013)) (node (lf 13356277955) (lf 1153009475469443092) (lf 13356277955) (lf 13356277955)) (lf 107598678076773038304280612) (lf 3162407)) (node (node (lf 127005338427555) (lf 1022418280549646358) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679437) (lf 8191147086930162090010) (lf 1679437) (lf 1679437)) (lf 7584194661) (lf 3359079))) (node (node (node (lf 109962438312080) (lf 1966192) (lf 109962438312080) (lf 109962438312080)) (node (lf 12282388627) (lf 140752723607612) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881991) (lf 140748629180454) (lf 122610110881991) (lf 122610110881991)) (lf 1024117)) (node (node (lf 151734215417874) (lf 126456051843126) (lf 151734215417874) (lf 151734215417874)) (node (lf 101717040857240) (lf 6936651389728249266190) (lf 101717040857240) (lf 101717040857240)) (node (lf 140202833862875) (lf 1153035866970128452) (lf 140202833862875) (lf 140202833862875)) (lf 141304358756543)) (node (node (lf 2214813719) (lf 1022405085738827788) (lf 2214813719) (lf 2214813719)) (node (lf 125358017388738) (lf 855768601662275606) (lf 125358017388738) (lf 125358017388738)) (lf 9076870068535266394310) (lf 3506491)) (node (node (lf 3825606697) (lf 1022431474957811738) (lf 3825606697) (lf 3825606697)) (node (lf 1062963875027697804) (lf 1153012774809681952) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 7584210991) (lf 3252619))) (node (node (node (lf 147339658502154) (lf 139653010145376) (lf 147339658502154) (lf 147339658502154)) (node (lf 101716973625493) (lf 124807858061382) (lf 101716973625493) (lf 101716973625493)) (node (lf 9076798001593970114710) (lf 1153029268558086192) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 8523800631)) (node (node (lf 117659959222418) (lf 125358016593996) (lf 117659959222418) (lf 117659959222418)) (node (lf 9224227824150619963546) (lf 8191075022739054264334) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 53332555800657) (lf 1153043564356943952) (lf 53332555800657) (lf 53332555800657)) (lf 141304157569248)) (node (node (lf 794657) (lf 1022401787338113038) (lf 794657) (lf 794657)) (node (lf 4899528773) (lf 8191147084731138834454) (lf 4899528773) (lf 4899528773)) (lf 1080992019110461608) (lf 3227975)) (node (node (lf 11745452195) (lf 1044959918857977888) (lf 11745452195) (lf 11745452195)) (node (lf 1071978771065159878) (lf 846764697050382368) (lf 1071978771065159878) (lf 1071978771065159878)) (lf 13577312605488510992464) (lf 3539325))) (node (node (node (lf 5435957261) (lf 8486484154289517969454) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 1044959923018727518) (lf 105015777091751) (lf 105015777091751)) (node (lf 104576584825608357357961290) (lf 1153024871048380472) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 1007675)) (node (node (lf 10805780629) (lf 139652339056726) (lf 10805780629) (lf 10805780629)) (node (lf 140200551866543) (lf 1153035863346249742) (lf 140200551866543) (lf 140200551866543)) (lf 141302345441441) (lf 3162383)) (node (node (lf 10773348927599102173218) (lf 1022407285298987028) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 15638012101) (lf 1153035863883120662) (lf 15638012101) (lf 15638012101)) (lf 109412288176133264657432618) (lf 3440987)) (node (node (lf 105015240155279) (lf 1022431475763118118) (lf 105015240155279) (lf 105015240155279)) (node (lf 16174948553) (lf 936836689597956128) (lf 16174948553) (lf 16174948553)) (lf 9445818464107210014928) (lf 138550143057966)))) (node (node (node (node (lf 204817) (lf 131953878499386) (lf 204817) (lf 204817)) (node (lf 131953275027600) (lf 1022435875017654328) (lf 131953275027600) (lf 131953275027600)) (node (lf 48934106587159) (lf 140748494962724) (lf 48934106587159) (lf 48934106587159)) (lf 2007219)) (node (node (lf 10134659219) (lf 131953475846196) (lf 10134659219) (lf 10134659219)) (node (lf 3825655861) (lf 1153040261258608652) (lf 3825655861) (lf 3825655861)) (node (lf 53332690034775) (lf 1153035866433257532) (lf 53332690034775) (lf 53332690034775)) (lf 1139548161054703804)) (node (node (lf 12684845205) (lf 8486529212276024311894) (lf 12684845205) (lf 12684845205)) (node (lf 14161633475) (lf 7674674278363839266836) (lf 14161633475) (lf 14161633475)) (lf 134705812644005) (lf 3408175)) (node (node (lf 1035923583082487970) (lf 1022425977131155478) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 51132458639373) (lf 8191183115727181119514) (lf 51132458639373) (lf 51132458639373)) (lf 7315693645) (lf 3391851))) (node (node (node (lf 9597722763) (lf 123159664394326) (lf 9597722763) (lf 9597722763)) (node (lf 1482805) (lf 124808529952848) (lf 1482805) (lf 1482805)) (node (lf 119311441649815) (lf 8560118009296671146032) (lf 119311441649815) (lf 119311441649815)) (lf 8389566517)) (node (node (lf 12147957909) (lf 7896125300132025040954) (lf 12147957909) (lf 12147957909)) (node (lf 11585104750433446281258) (lf 1153003977508569102) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 14967070935) (lf 1153043563551637572) (lf 14967070935) (lf 14967070935)) (lf 9445881521099734106302)) (node (node (lf 6375612439) (lf 1022418279878557708) (lf 6375612439) (lf 6375612439)) (node (lf 1468220762355195970) (lf 8559982887014198624278) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 7047274597) (lf 3375425)) (node (node (lf 11879653543) (lf 1022407286104293408) (lf 11879653543) (lf 11879653543)) (node (lf 14966989003) (lf 7969786161343779700768) (lf 14966989003) (lf 14966989003)) (lf 16175194343) (lf 3449251))) (node (node (node (lf 112159850864778) (lf 98967723868206) (lf 112159850864778) (lf 112159850864778)) (node (lf 6936804533563976614036) (lf 1022435876628267088) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 6510288921) (lf 972874282710007856) (lf 6510288921) (lf 6510288921)) (lf 17114783959)) (node (node (lf 3825410071) (lf 139651667968076) (lf 3825410071) (lf 3825410071)) (node (lf 4094124085) (lf 8191147080333092323342) (lf 4094124085) (lf 4094124085)) (node (lf 12986944728738600517712) (lf 1153043564893814872) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3383707)) (node (node (lf 1335331) (lf 1022413881966198798) (lf 1335331) (lf 1335331)) (node (lf 5436416069) (lf 7969822184643240591382) (lf 5436416069) (lf 5436416069)) (lf 1080992018976014504) (lf 3211601)) (node (node (lf 12550758539) (lf 1022413883442593828) (lf 12550758539) (lf 12550758539)) (node (lf 1071978771065127054) (lf 972881983854805024) (lf 1071978771065127054) (lf 1071978771065127054)) (lf 132507192074449) (lf 3441023))) (node (node (node (lf 9731956877) (lf 8855473078959908634670) (lf 9731956877) (lf 9731956877)) (node (lf 135802102669463) (lf 7674566187574735667212) (lf 135802102669463) (lf 135802102669463)) (node (lf 104576584825607806998102042) (lf 999903583229689912) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 2056379)) (node (node (lf 14563942553) (lf 131956025983066) (lf 14563942553) (lf 14563942553)) (node (lf 139650796044462) (lf 1153049057485979662) (lf 139650796044462) (lf 139650796044462)) (lf 1153045214564909216) (lf 3277077)) (node (node (lf 98967322140834) (lf 1022420479438716948) (lf 98967322140834) (lf 98967322140834)) (node (lf 8560262142083443769540) (lf 140747555438614) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 1941707) (lf 3277149)) (node (node (lf 96218744414351) (lf 1022418282294476848) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709085556937) (lf 972865486616985632) (lf 123709085556937) (lf 123709085556937)) (lf 9445818464106941382832) (lf 117659824472116))))) (node (node (node (node (node (lf 286731) (lf 102266795671606) (lf 286731) (lf 286731)) (node (lf 8781505959783715651726) (lf 1022435874480783408) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 132506252353681) (lf 140748226527264) (lf 132506252353681) (lf 132506252353681)) (lf 958515)) (node (node (lf 11879456909) (lf 9297978767246163886132) (lf 11879456909) (lf 11879456909)) (node (lf 135802505322663) (lf 7674638245168773726220) (lf 135802505322663) (lf 135802505322663)) (node (lf 1126021967331868826) (lf 1153035866164822072) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 14020088513050675347516)) (node (node (lf 14698111123) (lf 138553498501216) (lf 14698111123) (lf 14698111123)) (node (lf 3825606689) (lf 5903651739295679725588) (lf 3825606689) (lf 3825606689)) (lf 1876195) (lf 3326231)) (node (node (lf 1368103) (lf 124804502618132) (lf 1368103) (lf 1368103)) (node (lf 14698520779) (lf 6789122479731647971354) (lf 14698520779) (lf 14698520779)) (lf 1859787) (lf 3440993))) (node (node (node (lf 1188989886728962064) (lf 131955086458956) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 3959873587) (lf 124807321976892) (lf 3959873587) (lf 3959873587)) (node (lf 103367511432038939215151174) (lf 855785095410679846) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2056403)) (node (node (lf 12013723795) (lf 8486529193584326639668) (lf 12013723795) (lf 12013723795)) (node (lf 466997) (lf 5682263785514463297550) (lf 466997) (lf 466997)) (node (lf 8523620447) (lf 140750105575484) (lf 8523620447) (lf 8523620447)) (lf 1720444884832075870)) (node (node (lf 12684796045) (lf 8855464099248444571744) (lf 12684796045) (lf 12684796045)) (node (lf 1459221259681833026) (lf 1153035863748902932) (lf 1459221259681833026) (lf 1459221259681833026)) (lf 9003074083391570215076) (lf 3359031)) (node (node (lf 2751782949) (lf 1044959918186889238) (lf 2751782949) (lf 2751782949)) (node (lf 130306155323589) (lf 8191291202118238208026) (lf 130306155323589) (lf 130306155323589)) (lf 16980484325) (lf 3441009))) (node (node (node (lf 11476787339) (lf 126458467762266) (lf 11476787339) (lf 11476787339)) (node (lf 33538661720085) (lf 1022435875822960708) (lf 33538661720085) (lf 33538661720085)) (node (lf 122609976533143) (lf 972881984928546864) (lf 122609976533143) (lf 122609976533143)) (lf 2023543)) (node (node (lf 10256777044238889312274) (lf 131953878499386) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 105016045559979) (lf 693632414114856974) (lf 105016045559979) (lf 105016045559979)) (node (lf 1843297) (lf 1153043563685855302) (lf 1843297) (lf 1843297)) (lf 141304359002337)) (node (node (lf 6375530511) (lf 1022435872064864268) (lf 6375530511) (lf 6375530511)) (node (lf 14430052551) (lf 7674566193072293806102) (lf 14430052551) (lf 14430052551)) (lf 7584161865) (lf 3547567)) (node (node (lf 15637749925) (lf 124807321747488) (lf 15637749925) (lf 15637749925)) (node (lf 14966988943) (lf 855785095008026656) (lf 14966988943) (lf 14966988943)) (lf 1958119) (lf 3219847))) (node (node (node (lf 1187857) (lf 117659421818926) (lf 1187857) (lf 1187857)) (node (lf 9002857885867424645268) (lf 124809066020952) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 1008925627905540248) (lf 140749300269104) (lf 1008925627905540248) (lf 1008925627905540248)) (lf 7047159865)) (node (node (lf 3825475609) (lf 8855473095452583051340) (lf 3825475609) (lf 3825475609)) (node (lf 12685107381) (lf 1153022669206519822) (lf 12685107381) (lf 12685107381)) (lf 141302345490649) (lf 3293449)) (node (node (lf 12013838499) (lf 1022431474152505358) (lf 12013838499) (lf 12013838499)) (node (lf 7047159881) (lf 8191201127926667378710) (lf 7047159881) (lf 7047159881)) (lf 892971) (lf 3178841)) (node (node (lf 11142328842871013457934) (lf 1022431475628900388) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 12396644407632368042000) (lf 7674728328156437577760) (lf 12396644407632368042000) (lf 12396644407632368042000)) (lf 132507057856689) (lf 102266258800686)))) (node (node (node (node (lf 1204363) (lf 131953610063926) (lf 1204363) (lf 1204363)) (node (lf 7583703081) (lf 140752723509296) (lf 7583703081) (lf 7583703081)) (node (lf 14698602707) (lf 855780697229885476) (lf 14698602707) (lf 14698602707)) (lf 811059)) (node (node (lf 14027202705) (lf 8265060178308352278580) (lf 14027202705) (lf 14027202705)) (node (lf 9076653869361651925158) (lf 1153022669072302092) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332555817037) (lf 999900278654992440) (lf 53332555817037) (lf 53332555817037)) (lf 141304224719037)) (node (node (lf 120409073868947) (lf 131956831289446) (lf 120409073868947) (lf 120409073868947)) (node (lf 175925618933792) (lf 7674566191972782178324) (lf 175925618933792) (lf 175925618933792)) (lf 1876069) (lf 3227941)) (node (node (lf 10847144912192706764834) (lf 1022405086409916438) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 1663115) (lf 1153009475872096282) (lf 1663115) (lf 1663115)) (lf 1663147) (lf 3391845))) (node (node (node (lf 1384601) (lf 1835104) (lf 1384601) (lf 1384601)) (node (lf 12148170899) (lf 124807186972732) (lf 12148170899) (lf 12148170899)) (node (lf 122610110882003) (lf 1153024869840420902) (lf 122610110882003) (lf 122610110882003)) (lf 1728691)) (node (node (lf 7748434236364146507923) (lf 119858981978166) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 5903633721598635327502) (lf 101717107974297) (lf 101717107974297)) (node (lf 8523604055) (lf 140753059168360) (lf 8523604055) (lf 8523604055)) (lf 141304358953151)) (node (node (lf 103364831690892) (lf 1022398488668962828) (lf 103364831690892) (lf 103364831690892)) (node (lf 112163609419970) (lf 5903651740395191353366) (lf 112163609419970) (lf 112163609419970)) (lf 108203214782563847118798886) (lf 3391803)) (node (node (lf 3288670245) (lf 1022420479841370138) (lf 3288670245) (lf 3288670245)) (node (lf 1062963875027697860) (lf 1153043560733065242) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1957999) (lf 3391859))) (node (node (node (lf 1155085) (lf 126458870415456) (lf 1155085) (lf 1155085)) (node (lf 101716973740181) (lf 140752723673156) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 140750240481328) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 974903)) (node (node (lf 117657945956498) (lf 117661435084876) (lf 117657945956498) (lf 117657945956498)) (node (lf 105015911211163) (lf 6789122473134578204686) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332690018385) (lf 1153040265822011472) (lf 53332690018385) (lf 53332690018385)) (lf 141304291885280)) (node (node (lf 270361) (lf 140752723214348) (lf 270361) (lf 270361)) (node (lf 15503909063) (lf 1153009475603660822) (lf 15503909063) (lf 15503909063)) (lf 132506789388489) (lf 3342661)) (node (node (lf 1400875) (lf 1022435873407041568) (lf 1400875) (lf 1400875)) (node (lf 14966939791) (lf 1153022670414479392) (lf 14966939791) (lf 14966939791)) (lf 1958063) (lf 3441021))) (node (node (node (lf 5435957263) (lf 131953073193006) (lf 5435957263) (lf 5435957263)) (node (lf 11437512781245968695318) (lf 124809468690524) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 123159866572952) (lf 7674692312553558081592) (lf 123159866572952) (lf 123159866572952)) (lf 1024123)) (node (node (lf 10805780631) (lf 126458199326806) (lf 10805780631) (lf 10805780631)) (node (lf 138551150198964) (lf 104463134851086) (lf 138551150198964) (lf 138551150198964)) (lf 141302345490593) (lf 3260685)) (node (node (lf 55528894308389) (lf 1044959917650018318) (lf 55528894308389) (lf 55528894308389)) (node (lf 15638012103) (lf 140750240268310) (lf 15638012103) (lf 15638012103)) (lf 811083) (lf 3342681)) (node (node (lf 97318524510351) (lf 1022413883576811558) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206733) (lf 8560181050895361425440) (lf 15101206733) (lf 15101206733)) (lf 141303419314353) (lf 119858445107246)))) (node (node (node (node (lf 1597587) (lf 119859250413626) (lf 1597587) (lf 1597587)) (node (lf 132503030849681) (lf 124807321944120) (lf 132503030849681) (lf 132503030849681)) (node (lf 14698569875) (lf 7674692301558441803812) (lf 14698569875) (lf 14698569875)) (lf 2056437)) (node (node (lf 5570207763) (lf 123157382692916) (lf 5570207763) (lf 5570207763)) (node (lf 9076653868811560468630) (lf 1153029266142167052) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1567305453124927564) (lf 140750240579644) (lf 1567305453124927564) (lf 1567305453124927564)) (lf 9445872513900345131196)) (node (node (lf 10805797005) (lf 9371927891819419615318) (lf 10805797005) (lf 10805797005)) (node (lf 13624713411) (lf 7674584206371291693076) (lf 13624713411) (lf 13624713411)) (lf 107598678076771388835266596) (lf 3211559)) (node (node (lf 127005875298467) (lf 1022420479572934678) (lf 127005875298467) (lf 127005875298467)) (node (lf 51132727140421) (lf 1153018271965249562) (lf 51132727140421) (lf 51132727140421)) (lf 8389533805) (lf 3424615))) (node (node (node (lf 1138699) (lf 2064508) (lf 1138699) (lf 1138699)) (node (lf 12550824099) (lf 140754334220348) (lf 12550824099) (lf 12550824099)) (node (lf 135804653084887) (lf 855785096081768496) (lf 135804653084887) (lf 135804653084887)) (lf 958565)) (node (node (lf 1243022086067363858) (lf 131953610063926) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 101717040758936) (lf 855766402102116366) (lf 101717040758936) (lf 101717040758936)) (node (lf 15101321431) (lf 8560262135479863541828) (lf 15101321431) (lf 15101321431)) (lf 140204310388927)) (node (node (lf 2214813711) (lf 1022407284762116108) (lf 2214813711) (lf 2214813711)) (node (lf 125358017413317) (lf 7674539171474529533974) (lf 125358017413317) (lf 125358017413317)) (lf 9076870068535266394278) (lf 3522875)) (node (node (lf 7046832169) (lf 1022435873004388378) (lf 7046832169) (lf 7046832169)) (node (lf 1062962225558880396) (lf 6789194540624220913696) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 8523735143) (lf 3375481))) (node (node (node (lf 147339658526733) (lf 131956697071716) (lf 147339658526733) (lf 147339658526733)) (node (lf 134702591025317) (lf 1022439174492110918) (lf 134702591025317) (lf 134702591025317)) (node (lf 1777753) (lf 1153030368069730352) (lf 1777753) (lf 1777753)) (lf 7986798647)) (node (node (lf 1253401) (lf 126457528238156) (lf 1253401) (lf 1253401)) (node (lf 9224218816401005428890) (lf 1153009475066789902) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332555800609) (lf 1153049061915164752) (lf 53332555800609) (lf 53332555800609)) (lf 3416479)) (node (node (lf 15100813465) (lf 1022405085873045518) (lf 15100813465) (lf 15100813465)) (node (lf 5436416071) (lf 1153018271696814102) (lf 5436416071) (lf 5436416071)) (lf 8855486620552901755048) (lf 3293511)) (node (node (lf 12550791339) (lf 140752723378208) (lf 12550791339) (lf 12550791339)) (node (lf 999913480043151502) (lf 8191201133424225517600) (lf 999913480043151502) (lf 999913480043151502)) (lf 13577312605488510992432) (lf 3359103))) (node (node (node (lf 3288604689) (lf 8855419035764380090414) (lf 3288604689) (lf 3288604689)) (node (lf 105015777091735) (lf 140752723886174) (lf 105015777091735) (lf 105015777091735)) (node (lf 104576584825608357357961242) (lf 936853188446388280) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 2072827)) (node (node (lf 12416393365) (lf 123159932829786) (lf 12416393365) (lf 12416393365)) (node (lf 140200551833775) (lf 999877188910809102) (lf 140200551833775) (lf 140200551833775)) (lf 141302345375905) (lf 3178773)) (node (node (lf 99517145063587) (lf 1022408384810631188) (lf 99517145063587) (lf 99517145063587)) (node (lf 14564335817) (lf 972859989058846742) (lf 14564335817) (lf 14564335817)) (lf 1958125) (lf 3490139)) (node (node (lf 131404458762415) (lf 1022435873809694758) (lf 131404458762415) (lf 131404458762415)) (node (lf 16175079633) (lf 8191291205416773091360) (lf 16175079633) (lf 16175079633)) (lf 9445818464107210014896) (lf 100067638165556)))) (node (node (node (node (lf 335889) (lf 1671244) (lf 335889) (lf 335889)) (node (lf 1080961229026295952) (lf 124806918537272) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 52232775721031) (lf 1153043561404153892) (lf 52232775721031) (lf 52232775721031)) (lf 2023651)) (node (node (lf 10403094675) (lf 138550545711156) (lf 10403094675) (lf 10403094675)) (node (lf 466999) (lf 999876089399181324) (lf 466999) (lf 466999)) (node (lf 69825498701915) (lf 972880879779774524) (lf 69825498701915) (lf 69825498701915)) (lf 2089087)) (node (node (lf 12684845197) (lf 8855473100950141190230) (lf 12684845197) (lf 12684845197)) (node (lf 8338874188302428700867) (lf 1153022669609173012) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 128108474179749) (lf 3457327)) (node (node (lf 1035927981128999074) (lf 1022431474689376278) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 100344827939109294114947084) (lf 1153022670011826202) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8389501005) (lf 3457387))) (node (node (node (lf 10403029131) (lf 126458199326806) (lf 10403029131) (lf 10403029131)) (node (lf 33538661834789) (lf 124809066823768) (lf 33538661834789) (lf 33538661834789)) (node (lf 135804250415255) (lf 1153022671488221232) (lf 135804250415255) (lf 135804250415255)) (lf 7852564533)) (node (node (lf 98966248267922) (lf 8043699252721969889338) (lf 98966248267922) (lf 98966248267922)) (node (lf 11585104750433446281242) (lf 5903651735997144842254) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 140202699612375) (lf 1153035867104346182) (lf 140202699612375) (lf 140202699612375)) (lf 9445881521099733975230)) (node (node (lf 6375612431) (lf 124807321583628) (lf 6375612431) (lf 6375612431)) (node (lf 1468229558448218178) (lf 1153006177068728342) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 7584161895) (lf 3408193)) (node (node (lf 12416524455) (lf 1022408385615937568) (lf 12416524455) (lf 12416524455)) (node (lf 14027415695) (lf 792721501521838112) (lf 14027415695) (lf 14027415695)) (lf 17114734831) (lf 3473785))) (node (node (node (lf 1171471) (lf 8855247898978539700270) (lf 1171471) (lf 1171471)) (node (lf 9002857885867424759972) (lf 124808529150032) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691792317210438467608) (lf 8191327243009885143088) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 17114783927)) (node (node (lf 5972893719) (lf 8486466156383682871372) (lf 5972893719) (lf 5972893719)) (node (lf 8389107771) (lf 1153018271159943182) (lf 8389107771) (lf 8389107771)) (node (lf 12986944728738600517664) (lf 1044957166320730204) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178761)) (node (node (lf 2617548835) (lf 1022418280012775438) (lf 2617548835) (lf 2617548835)) (node (lf 5973286981) (lf 828744800982728726) (lf 5973286981) (lf 5973286981)) (lf 909421) (lf 3244369)) (node (node (lf 837765199679471754) (lf 1022418281489170468) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1071978770662473870) (lf 104464342810656) (lf 1071978770662473870) (lf 1071978770662473870)) (lf 132507192074417) (lf 3473791))) (node (node (node (lf 10805715087) (lf 9298239972726016966702) (lf 10805715087) (lf 10805715087)) (node (lf 105015642841255) (lf 7969714092754625363980) (lf 105015642841255) (lf 105015642841255)) (node (lf 122610245066907) (lf 1044939579503476792) (lf 122610245066907) (lf 122610245066907)) (lf 2072701)) (node (node (lf 14564139161) (lf 138553095848026) (lf 14564139161) (lf 14564139161)) (node (lf 139650796011694) (lf 5682272796012252938260) (lf 139650796011694) (lf 139650796011694)) (lf 1153045214564843680) (lf 3293461)) (node (node (lf 125355601207458) (lf 1022424877485293588) (lf 125355601207458) (lf 125355601207458)) (node (lf 1663051) (lf 8560289131788860375062) (lf 1663051) (lf 1663051)) (lf 1941675) (lf 3342685)) (node (node (lf 105015105904783) (lf 1022420481317765168) (lf 105015105904783) (lf 105015105904783)) (node (lf 132505178579145) (lf 8191327234213792120864) (lf 132505178579145) (lf 132505178579145)) (lf 9445818463007429755056) (lf 119858847760436))))) (node (node (node (node (node (lf 548875) (lf 1490998) (lf 548875) (lf 548875)) (node (lf 8781505959233624260750) (lf 124806381666352) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8855446076609772716176) (lf 8560289137286418513952) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 974947)) (node (node (lf 14026940557) (lf 102266661453876) (lf 14026940557) (lf 14026940557)) (node (lf 135802505322647) (lf 792710506405560332) (lf 135802505322647) (lf 135802505322647)) (node (lf 1126021967331803290) (lf 972878680756518968) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 14020088513050675216444)) (node (node (lf 12550627467) (lf 126459138850916) (lf 12550627467) (lf 12550627467)) (node (lf 175925887434800) (lf 6493974571253223391252) (lf 175925887434800) (lf 175925887434800)) (lf 1892579) (lf 3490079)) (node (node (lf 56628540203047) (lf 1022439171136667668) (lf 56628540203047) (lf 56628540203047)) (node (lf 13758980235) (lf 855771900465643546) (lf 13758980235) (lf 13758980235)) (lf 1859755) (lf 3490145))) (node (node (node (lf 1253521) (lf 138552156323916) (lf 1253521) (lf 1253521)) (node (lf 12282405043) (lf 1022424880169648188) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151126) (lf 828753597075750950) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2056371)) (node (node (lf 14161207443) (lf 8855464075059188760628) (lf 14161207443) (lf 14161207443)) (node (lf 466985) (lf 5903624714399380570126) (lf 466985) (lf 466985)) (node (lf 69825364451415) (lf 1153043563014766652) (lf 69825364451415) (lf 69825364451415)) (lf 14093884496544902529118)) (node (node (lf 846764701211852940) (lf 8855473106447699329120) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 1459221259950293061) (lf 140747421220884) (lf 1459221259950293061) (lf 1459221259950293061)) (lf 1892455) (lf 3408183)) (node (node (lf 3288670247) (lf 1022405086678351898) (lf 3288670247) (lf 3288670247)) (node (lf 114912724033677) (lf 1153035864151556122) (lf 114912724033677) (lf 114912724033677)) (lf 15906676941) (lf 3457393))) (node (node (node (lf 13624270987) (lf 131956025983066) (lf 13624270987) (lf 13624270987)) (node (lf 93091568025198314593337380) (lf 124807723843652) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 135804653068439) (lf 104465416552496) (lf 135804653068439) (lf 135804653068439)) (lf 1040503)) (node (node (lf 118209782161559) (lf 138550948364346) (lf 118209782161559) (lf 118209782161559)) (node (lf 105016045559963) (lf 8191048001141289992206) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690051161) (lf 1153049061244076102) (lf 53332690051161) (lf 53332690051161)) (lf 141304358904033)) (node (node (lf 1288081172622163990) (lf 124803965747212) (lf 1288081172622163990) (lf 1288081172622163990)) (node (lf 14430036163) (lf 720658409925640214) (lf 14430036163) (lf 14430036163)) (lf 7584161833) (lf 3195205)) (node (node (lf 12416589993) (lf 1022424878290599968) (lf 12416589993) (lf 12416589993)) (node (lf 16040730767) (lf 7969822190140798730272) (lf 16040730767) (lf 16040730767)) (lf 16040911023) (lf 3375485))) (node (node (node (lf 1140973581) (lf 119858445107246) (lf 1140973581) (lf 1140973581)) (node (lf 1499191) (lf 1022439175700070488) (lf 1499191) (lf 1499191)) (node (lf 123159866687640) (lf 1153043562209460272) (lf 123159866687640) (lf 123159866687640)) (lf 1693418338862825560)) (node (node (lf 5972959257) (lf 119861129461846) (lf 5972959257) (lf 5972959257)) (node (lf 139100906021045) (lf 855787292823355406) (lf 139100906021045) (lf 139100906021045)) (lf 123710025179297) (lf 3326217)) (node (node (lf 11476983971) (lf 1022435872199081998) (lf 11476983971) (lf 11476983971)) (node (lf 13490512069) (lf 1153024868766679062) (lf 13490512069) (lf 13490512069)) (lf 909411) (lf 3211609)) (node (node (lf 11142328842320922066958) (lf 1022435873675477028) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 12396716465226405969936) (lf 7969876233336327274528) (lf 12396716465226405969936) (lf 12396716465226405969936)) (lf 141303419347153) (lf 112161863598126)))) (node (node (node (node (lf 1335435) (lf 112162668904506) (lf 1335435) (lf 1335435)) (node (lf 7583703057) (lf 140754334122032) (lf 7583703057) (lf 7583703057)) (node (lf 14430134467) (lf 792723700545093668) (lf 14430134467) (lf 14430134467)) (lf 679987)) (node (node (lf 1204243) (lf 9298077846437966217268) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651925142) (lf 1153024868095590412) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68725987057755) (lf 140749837140024) (lf 68725987057755) (lf 68725987057755)) (lf 141304224653501)) (node (node (lf 120409073868939) (lf 138553901154406) (lf 120409073868939) (lf 120409073868939)) (node (lf 1597507) (lf 8191075026037589147668) (lf 1597507) (lf 1597507)) (lf 57731139018789) (lf 3260709)) (node (node (lf 10847144912193109426215) (lf 1022407285433204758) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 14698504387) (lf 6789194537325686030362) (lf 14698504387) (lf 14698504387)) (lf 9224444023323630321834) (lf 3424613))) (node (node (node (lf 1646745) (lf 1867876) (lf 1646745) (lf 1646745)) (node (lf 12550856883) (lf 1022439173821022268) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748167) (lf 104464745463846) (lf 119311441748167) (lf 119311441748167)) (lf 9224480056518695862450)) (node (node (lf 1220629) (lf 123157516910646) (lf 1220629) (lf 1220629)) (node (lf 833265998702641304) (lf 6493929531958414721038) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 123710025195735) (lf 1153030369411907652) (lf 123710025195735) (lf 123710025195735)) (lf 141304358887647)) (node (node (lf 103364428988556) (lf 1022399588180606988) (lf 103364428988556) (lf 103364428988556)) (node (lf 1026932878649893058) (lf 6493947550754970746902) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 131407277777063) (lf 3440955)) (node (node (lf 3825541157) (lf 124807321698330) (lf 3825541157) (lf 3825541157)) (node (lf 936861435992506508) (lf 1153049058291286042) (lf 936861435992506508) (lf 936861435992506508)) (lf 7584211047) (lf 3424627))) (node (node (node (lf 147335631970314) (lf 131956428636256) (lf 147335631970314) (lf 147335631970314)) (node (lf 103915996995749) (lf 1022431477910601798) (lf 103915996995749) (lf 103915996995749)) (node (lf 9076770979996205891734) (lf 7674728336952530599984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 8523800679)) (node (node (lf 963870386017198226) (lf 119860458373196) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 9224227824150620029098) (lf 855771899660337166) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332690018337) (lf 999913472794525776) (lf 53332690018337) (lf 53332690018337)) (lf 1157564759124345056)) (node (node (lf 6509830169) (lf 1022398488803180558) (lf 6509830169) (lf 6509830169)) (node (lf 1035945575462789314) (lf 6789194535126662774806) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 132506789388457) (lf 3162439)) (node (node (lf 3959808043) (lf 124805307924512) (lf 3959808043) (lf 3959808043)) (node (lf 14966907023) (lf 855787294031314976) (lf 14966907023) (lf 14966907023)) (lf 1974385) (lf 3473789))) (node (node (node (lf 2214731789) (lf 138550143057966) (lf 2214731789) (lf 2214731789)) (node (lf 105015777091763) (lf 127558583386204) (lf 105015777091763) (lf 105015777091763)) (node (lf 1794139) (lf 7969840217733447778360) (lf 1794139) (lf 1794139)) (lf 1040507)) (node (node (lf 12416393367) (lf 131955757547606) (lf 12416393367) (lf 12416393367)) (node (lf 105015911309487) (lf 999903580411117582) (lf 105015911309487) (lf 105015911309487)) (lf 141302345441489) (lf 3293453)) (node (node (lf 1315079681179164706) (lf 1022399588717477908) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 14027399365) (lf 891795195766030358) (lf 14027399365) (lf 14027399365)) (lf 811051) (lf 3359067)) (node (node (lf 105015240155303) (lf 1022418281623388198) (lf 105015240155303) (lf 105015240155303)) (node (lf 16174948557) (lf 1153030366995988512) (lf 16174948557) (lf 16174948557)) (lf 132506789224625) (lf 123156980039726)))) (node (node (node (node (lf 1597603) (lf 123157785346106) (lf 1597603) (lf 1597603)) (node (lf 97318457376912) (lf 1022424879901212728) (lf 97318457376912) (lf 97318457376912)) (node (lf 981902380672499858) (lf 1153024869706203172) (lf 981902380672499858) (lf 981902380672499858)) (lf 2007267)) (node (node (lf 1812127763) (lf 125356405981236) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 8191291194421656813580) (lf 1515577) (lf 1515577)) (node (lf 1567320846489067596) (lf 1153029269363392572) (lf 1567320846489067596) (lf 1567320846489067596)) (lf 1153060609606975676)) (node (node (lf 12684894363) (lf 8412724221582542372950) (lf 12684894363) (lf 12684894363)) (node (lf 14161584323) (lf 855780696156143636) (lf 14161584323) (lf 14161584323)) (lf 130307766132933) (lf 3309863)) (node (node (lf 127005875364007) (lf 124807321665558) (lf 127005875364007) (lf 127005875364007)) (node (lf 44535388872717) (lf 855785094605373466) (lf 44535388872717) (lf 44535388872717)) (lf 7584194637) (lf 3457383))) (node (node (node (lf 1006739467) (lf 2080894) (lf 1006739467) (lf 1006739467)) (node (lf 12550824083) (lf 124807724646468) (lf 12550824083) (lf 12550824083)) (node (lf 122610110881943) (lf 828759094633889840) (lf 122610110881943) (lf 122610110881943)) (lf 958517)) (node (node (lf 151736094490645) (lf 138550679928886) (lf 151736094490645) (lf 151736094490645)) (node (lf 101716906541208) (lf 675618015605342222) (lf 101716906541208) (lf 101716906541208)) (node (lf 140202833862871) (lf 999906875724759108) (lf 140202833862871) (lf 140202833862871)) (lf 140204310257855)) (node (node (lf 6375612443) (lf 1022408384273760268) (lf 6375612443) (lf 6375612443)) (node (lf 1630279) (lf 693636812161368086) (lf 1630279) (lf 1630279)) (lf 9076870067985174806694) (lf 3309885)) (node (node (lf 7046897705) (lf 124804905271322) (lf 7046897705) (lf 7046897705)) (node (lf 1062963875027648652) (lf 855780696961450016) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 7449927727) (lf 3408249))) (node (node (node (lf 13758472331) (lf 131956831289446) (lf 13758472331) (lf 13758472331)) (node (lf 134702591025301) (lf 1044959921408114758) (lf 134702591025301) (lf 134702591025301)) (node (lf 6510288983) (lf 936845485690978352) (lf 6510288983) (lf 6510288983)) (lf 7986667575)) (node (node (lf 1677910037) (lf 131955086458956) (lf 1677910037) (lf 1677910037)) (node (lf 9224227823600260169882) (lf 6789194530728616263694) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555735073) (lf 999917870841036888) (lf 53332555735073) (lf 53332555735073)) (lf 3514795)) (node (node (lf 15100813457) (lf 1022407284896333838) (lf 15100813457) (lf 15100813457)) (node (lf 5973286983) (lf 855785094336938006) (lf 5973286983) (lf 5973286983)) (lf 1049465172316979368) (lf 3342663)) (node (node (lf 11745452171) (lf 140754333990944) (lf 11745452171) (lf 11745452171)) (node (lf 1071971074081079438) (lf 1153024869437767712) (lf 1071971074081079438) (lf 1071971074081079438)) (lf 13577312605488510795824) (lf 3383707))) (node (node (node (lf 5436088337) (lf 8486529190285791756334) (lf 5436088337) (lf 5436088337)) (node (lf 135802505339063) (lf 140753059471464) (lf 135802505339063) (lf 135802505339063)) (node (lf 104576584825608357357895706) (lf 972881985465417784) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 2089211)) (node (node (lf 14563877013) (lf 125358956118106) (lf 14563877013) (lf 14563877013)) (node (lf 105015844192430) (lf 140747018567694) (lf 105015844192430) (lf 105015844192430)) (lf 1153045214564909264) (lf 3195157)) (node (node (lf 125906229436579) (lf 1022413882368851988) (lf 125906229436579) (lf 125906229436579)) (node (lf 15638077641) (lf 8191327228716233981974) (lf 15638077641) (lf 15638077641)) (lf 1941731) (lf 3539291)) (node (node (lf 131403519221903) (lf 124805710577702) (lf 131403519221903) (lf 131403519221903)) (node (lf 15101206673) (lf 8560226086891635212320) (lf 15101206673) (lf 15101206673)) (lf 8892402629997261095088) (lf 102266661453876)))) (node (node (node (node (lf 598033) (lf 117661435084876) (lf 598033) (lf 598033)) (node (lf 131953274978448) (lf 1044959920468590648) (lf 131953274978448) (lf 131953274978448)) (node (lf 52232775720983) (lf 6789194543922755797030) (lf 52232775720983) (lf 52232775720983)) (lf 2023635)) (node (node (lf 12013707411) (lf 8043744285419708792884) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 140746884349964) (lf 3825655849) (lf 3825655849)) (node (lf 6510338139) (lf 8191327249606954909756) (lf 6510338139) (lf 6510338139)) (lf 14093884496544902529118)) (node (node (lf 10805747853) (lf 9371954915616207143002) (lf 10805747853) (lf 10805747853)) (node (lf 1613893) (lf 7674692292762348781588) (lf 1613893) (lf 1613893)) (lf 9003074085041039229124) (lf 3309873)) (node (node (lf 1035927981531660455) (lf 1022435872735952918) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 114912724082885) (lf 1153024869035114522) (lf 114912724082885) (lf 114912724082885)) (lf 16175177957) (lf 3285391))) (node (node (node (lf 11476770955) (lf 131955757547606) (lf 11476770955) (lf 11476770955)) (node (lf 33538930286629) (lf 124809469476958) (lf 33538930286629) (lf 33538930286629)) (node (lf 122609976631495) (lf 855787295105056816) (lf 122609976631495) (lf 122609976631495)) (lf 16980549861)) (node (node (lf 1237015) (lf 9298077849736501100602) (lf 1237015) (lf 1237015)) (node (lf 11585104750433446215706) (lf 6493947546356924235790) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 17114587355) (lf 972886377337913414) (lf 17114587355) (lf 17114587355)) (lf 9445881521099197104318)) (node (node (lf 1812127759) (lf 1022424876948422668) (lf 1812127759) (lf 1812127759)) (node (lf 12027736550504451858498) (lf 6493974572352735019030) (lf 12027736550504451858498) (lf 12027736550504451858498)) (lf 7584161893) (lf 3440961)) (node (node (lf 15637749927) (lf 1022413883174158368) (lf 15637749927) (lf 15637749927)) (node (lf 14966988999) (lf 8191147090228696973344) (lf 14966988999) (lf 14966988999)) (lf 1974511) (lf 3506553))) (node (node (node (lf 1215997189231337482) (lf 100067235512366) (lf 1215997189231337482) (lf 1215997189231337482)) (node (lf 9002857885867424759956) (lf 1022439175163199568) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 123709622509769) (lf 1153040263674527792) (lf 123709622509769) (lf 123709622509769)) (lf 16577781975)) (node (node (lf 2214797333) (lf 9298140910026889052236) (lf 2214797333) (lf 2214797333)) (node (lf 68723570860085) (lf 855785093800067086) (lf 68723570860085) (lf 68723570860085)) (node (lf 12986944728738600452128) (lf 140752387293276) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3211529)) (node (node (lf 3422855203) (lf 1022420479036063758) (lf 3422855203) (lf 3422855203)) (node (lf 7047028805) (lf 8191183113528157863958) (lf 7047028805) (lf 7047028805)) (lf 893027) (lf 3260753)) (node (node (lf 1433647) (lf 1022420480512458788) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 999903581619077152) (lf 1712209) (lf 1712209)) (lf 141303419363537) (lf 3506559))) (node (node (node (lf 11879456911) (lf 100067638165556) (lf 11879456911) (lf 11879456911)) (node (lf 105015642841239) (lf 8560009903114404757516) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 140750240546872) (lf 122610245001371) (lf 122610245001371)) (lf 68727329366109)) (node (node (lf 1269787) (lf 125359358771296) (lf 1269787) (lf 1269787)) (node (lf 4094107697) (lf 5903633724897170210836) (lf 4094107697) (lf 4094107697)) (lf 1153045214162190496) (lf 3326229)) (node (node (lf 1026919682362613922) (lf 1022425976996937748) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 6107537483) (lf 1153043560464629782) (lf 6107537483) (lf 6107537483)) (lf 1958115) (lf 3318163)) (node (node (lf 105015105872015) (lf 1022424879364341808) (lf 105015105872015) (lf 105015105872015)) (node (lf 132506252353741) (lf 1153040262600785952) (lf 132506252353741) (lf 132506252353741)) (lf 974965) (lf 123157382692916))))) (node (node (node (node (node (lf 286739) (lf 117659958689846) (lf 286739) (lf 286739)) (node (lf 1450033) (lf 1022439173015715888) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 1153043561135718432) (lf 1728595) (lf 1728595)) (lf 974931)) (node (node (lf 11879587985) (lf 112162266251316) (lf 11879587985) (lf 11879587985)) (node (lf 135801968320663) (lf 1153018271025725452) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126020317460381850) (lf 8191327247407931654200) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 14020088513050138345532)) (node (node (lf 14698111115) (lf 131956697071716) (lf 14698111115) (lf 14698111115)) (node (lf 175925887434784) (lf 6789122476433113088020) (lf 175925887434784) (lf 175925887434784)) (lf 1859779) (lf 3178789)) (node (node (lf 10846928735012546469922) (lf 1044959918052671508) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1663171) (lf 720660608948895770) (lf 1663171) (lf 1663171)) (lf 2056395) (lf 3514795))) (node (node (node (lf 1384593) (lf 1753174) (lf 1384593) (lf 1384593)) (node (lf 12550840499) (lf 1022425979681292348) (lf 12550840499) (lf 12550840499)) (node (lf 103367511432038939215052822) (lf 8560118003799113007142) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1859795)) (node (node (lf 12013756563) (lf 8855473082258443518004) (lf 12013756563) (lf 12013756563)) (node (lf 466969) (lf 855765302590472206) (lf 466969) (lf 466969)) (node (lf 6376087639) (lf 1153049060572987452) (lf 6376087639) (lf 6376087639)) (lf 141304358953199)) (node (node (lf 87971266199692) (lf 9298194966416557129828) (lf 87971266199692) (lf 87971266199692)) (node (lf 125907840311491) (lf 1153043560330412052) (lf 125907840311491) (lf 125907840311491)) (lf 57731273252903) (lf 3424567)) (node (node (lf 3825541159) (lf 1022413882771505178) (lf 3825541159) (lf 3825541159)) (node (lf 130306155323533) (lf 140747823874074) (lf 130306155323533) (lf 130306155323533)) (lf 16980484301) (lf 3482023))) (node (node (node (lf 11476885643) (lf 138553095848026) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 1022439174357893188) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 9076798002144061571270) (lf 999903582692818992) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 974951)) (node (node (lf 118209782145171) (lf 9298122885732774887482) (lf 118209782145171) (lf 118209782145171)) (node (lf 103916399583387) (lf 1153006176531857422) (lf 103916399583387) (lf 103916399583387)) (node (lf 53332690051153) (lf 972891874896052304) (lf 53332690051153) (lf 53332690051153)) (lf 141304224686305)) (node (node (lf 1288081172219478030) (lf 1022439170599796748) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 15503777987) (lf 8191075027137100775446) (lf 15503777987) (lf 15503777987)) (lf 132506789404901) (lf 3227973)) (node (node (lf 15637815465) (lf 1022425977802244128) (lf 15637815465) (lf 15637815465)) (node (lf 14966939847) (lf 8191183119025716002848) (lf 14966939847) (lf 14966939847)) (lf 2089199) (lf 3391869))) (node (node (node (lf 2214731791) (lf 123156980039726) (lf 2214731791) (lf 2214731791)) (node (lf 31339772698647) (lf 1044959922616074328) (lf 31339772698647) (lf 31339772698647)) (node (lf 119311374549144) (lf 1153049059767681072) (lf 119311374549144) (lf 119311374549144)) (lf 1693418338862825528)) (node (node (lf 5973155865) (lf 123159664394326) (lf 5973155865) (lf 5973155865)) (node (lf 16980091067) (lf 8191201123528620867598) (lf 16980091067) (lf 16980091067)) (lf 141302345490641) (lf 3195149)) (node (node (lf 8338730055520019054755) (lf 124804099964942) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399367) (lf 104463671722006) (lf 14027399367) (lf 14027399367)) (lf 909387) (lf 3227993)) (node (node (lf 97318524510375) (lf 124805576359972) (lf 97318524510375) (lf 97318524510375)) (node (lf 12396716473473078722576) (lf 8560172043696106668064) (lf 12396716473473078722576) (lf 12396716473473078722576)) (lf 132507057660081) (lf 1425454)))) (node (node (node (node (lf 1597579) (lf 1523770) (lf 1597579) (lf 1597579)) (node (lf 11216124826914795094032) (lf 1022420481854636088) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134419) (lf 1153018272636338212) (lf 14430134419) (lf 14430134419)) (lf 111830139851395718072385586)) (node (node (lf 1543675923) (lf 117659824472116) (lf 1543675923) (lf 1543675923)) (node (lf 9076626847213796245654) (lf 882809989965053964) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 68725718605901) (lf 1153043562746331192) (lf 68725718605901) (lf 68725718605901)) (lf 139104664527037)) (node (node (lf 981886983751221386) (lf 138554572243056) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 4765294659) (lf 8560009907512451268628) (lf 4765294659) (lf 4765294659)) (lf 107598678076773038304280644) (lf 3309861)) (node (node (lf 100617059360931) (lf 1022413882503069718) (lf 100617059360931) (lf 100617059360931)) (node (lf 14698504331) (lf 855780696558796826) (lf 14698504331) (lf 14698504331)) (lf 1941613) (lf 3457381))) (node (node (node (lf 1646761) (lf 1884262) (lf 1646761) (lf 1646761)) (node (lf 12282388643) (lf 1044959920737026108) (lf 12282388643) (lf 12282388643)) (node (lf 119311441748119) (lf 140750240399398) (lf 119311441748119) (lf 119311441748119)) (lf 2007157)) (node (node (lf 1243022086067363858) (lf 125356540198966) (lf 1243022086067363858) (lf 1243022086067363858)) (node (lf 101717040857256) (lf 6789077437138304417806) (lf 101717040857256) (lf 101717040857256)) (node (lf 15101321435) (lf 8191291225207982391364) (lf 15101321435) (lf 15101321435)) (lf 141304358887615)) (node (node (lf 103364831641740) (lf 1022401787203895308) (lf 103364831641740) (lf 103364831641740)) (node (lf 125357748953282) (lf 6789095455934860443670) (lf 125357748953282) (lf 125357748953282)) (lf 128108608413863) (lf 3473723)) (node (node (lf 7046766629) (lf 1022424877887946778) (lf 7046766629) (lf 7046766629)) (node (lf 8707800064226900869260) (lf 855775199403229216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 8523751535) (lf 3539315))) (node (node (node (lf 1207006482650996746) (lf 138553498501216) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 103916265447573) (lf 1022435875957178438) (lf 103916265447573) (lf 103916265447573)) (node (lf 9076798002144061472918) (lf 882802290162434096) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 8523800663)) (node (node (lf 117659959230615) (lf 123158993305676) (lf 117659959230615) (lf 117659959230615)) (node (lf 9224227824150620029082) (lf 720654011879129102) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 53332689952801) (lf 140751447752784) (lf 53332689952801) (lf 53332689952801)) (lf 141304291786976)) (node (node (lf 6509830161) (lf 1022399588314824718) (lf 6509830161) (lf 6509830161)) (node (lf 1646665) (lf 855780696290361366) (lf 1646665) (lf 1646665)) (lf 1080992019110461640) (lf 3211591)) (node (node (lf 3959775267) (lf 1022439171941974048) (lf 3959775267) (lf 3959775267)) (node (lf 16040845455) (lf 7969840204539308245024) (lf 16040845455) (lf 16040845455)) (lf 62129454063665) (lf 3506557))) (node (node (node (lf 3288473613) (lf 8855401021365870575662) (lf 3288473613) (lf 3288473613)) (node (lf 101717107957911) (lf 17181728860) (lf 101717107957911) (lf 101717107957911)) (node (lf 52233044189211) (lf 8560136028093227171896) (lf 52233044189211) (lf 52233044189211)) (lf 1007707)) (node (node (lf 14563877015) (lf 138552827412566) (lf 14563877015) (lf 14563877015)) (node (lf 140200551866551) (lf 140750240202766) (lf 140200551866551) (lf 140200551866551)) (lf 123709622460577) (lf 3326221)) (node (node (lf 1315106069458231330) (lf 1022405086275698708) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 14564270277) (lf 8191291199919214952470) (lf 14564270277) (lf 14564270277)) (lf 614443) (lf 3391835)) (node (node (lf 97318524477583) (lf 1022424878693253158) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101206729) (lf 7969930276531855818784) (lf 15101206729) (lf 15101206729)) (lf 141303419117745) (lf 131953073193006)))) (node (node (node (node (lf 106663500726410) (lf 126456320278586) (lf 106663500726410) (lf 106663500726410)) (node (lf 131953275027624) (lf 1022431476971077688) (lf 131953275027624) (lf 131953275027624)) (node (lf 1761367) (lf 999889283538714660) (lf 1761367) (lf 1761367)) (lf 2007251)) (node (node (lf 5570256915) (lf 126455917625396) (lf 5570256915) (lf 5570256915)) (node (lf 3825655861) (lf 1153035863212032012) (lf 3825655861) (lf 3825655861)) (node (lf 1826911) (lf 1153030368875036732) (lf 1826911) (lf 1826911)) (lf 1153060609606910140)) (node (node (lf 10403094669) (lf 9371954913417183887446) (lf 10403094669) (lf 10403094669)) (node (lf 14161600707) (lf 1153018271562596372) (lf 14161600707) (lf 14161600707)) (lf 130307766132901) (lf 3326247)) (node (node (lf 819750800968704162) (lf 1022424877619511318) (lf 819750800968704162) (lf 819750800968704162)) (node (lf 51132727140365) (lf 828747000005984282) (lf 51132727140365) (lf 51132727140365)) (lf 8389501029) (lf 3359083))) (node (node (node (lf 1812045835) (lf 119861129461846) (lf 1812045835) (lf 1812045835)) (node (lf 6863008549520194945170) (lf 124807858864198) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415303) (lf 8191183127821809025072) (lf 135804250415303) (lf 135804250415303)) (lf 8389566565)) (node (node (lf 12147925139) (lf 112162668904506) (lf 12147925139) (lf 12147925139)) (node (lf 1531963) (lf 8191029986742780477454) (lf 1531963) (lf 1531963)) (node (lf 17114603743) (lf 140750642446404) (lf 17114603743) (lf 17114603743)) (lf 9445881521099734106334)) (node (node (lf 2214780943) (lf 1022413881831981068) (lf 2214780943) (lf 2214780943)) (node (lf 56630687899719) (lf 8191048005539336503318) (lf 56630687899719) (lf 56630687899719)) (lf 1908841) (lf 3350935)) (node (node (lf 11342766245) (lf 1044959918455324698) (lf 11342766245) (lf 11342766245)) (node (lf 14027415751) (lf 7674638256163890004000) (lf 14027415751) (lf 14027415751)) (lf 8523735087) (lf 3424633))) (node (node (node (lf 13758505101) (lf 138554572243056) (lf 13758505101) (lf 13758505101)) (node (lf 103915996881045) (lf 140752723689542) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288969) (lf 1153035865627951152) (lf 6510288969) (lf 6510288969)) (lf 17114783975)) (node (node (lf 2214797335) (lf 138552156323916) (lf 2214797335) (lf 2214797335)) (node (lf 1548349) (lf 855780695753490446) (lf 1548349) (lf 1548349)) (node (lf 53332287299617) (lf 140751984623704) (lf 53332287299617) (lf 53332287299617)) (lf 3547567)) (node (node (lf 123156108083344) (lf 1022408384407977998) (lf 123156108083344) (lf 123156108083344)) (node (lf 7047028807) (lf 7305739397988488773654) (lf 7047028807) (lf 7047028807)) (lf 1080992019110232232) (lf 3457357)) (node (node (lf 12550758563) (lf 1022408385884373028) (lf 12550758563) (lf 12550758563)) (node (lf 1071978771065159822) (lf 936853186835775520) (lf 1071978771065159822) (lf 1071978771065159822)) (lf 13577312604388730732592) (lf 3408255))) (node (node (node (lf 5436219409) (lf 8855464071760653877294) (lf 5436219409) (lf 5436219409)) (node (lf 101717107859607) (lf 6493974566855176880140) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584816600607743361050) (lf 104465953423416) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 2056411)) (node (node (lf 12416458905) (lf 126458467762266) (lf 12416458905) (lf 12416458905)) (node (lf 139650796044470) (lf 1153043559927758862) (lf 139650796044470) (lf 139650796044470)) (lf 1013431976446263456) (lf 3227925)) (node (node (lf 125906229469349) (lf 1022418280415428628) (lf 125906229469349) (lf 125906229469349)) (node (lf 15638143177) (lf 999881586957320214) (lf 15638143177) (lf 15638143177)) (lf 2056429) (lf 3195229)) (node (node (lf 105015105904807) (lf 1044959919260631078) (lf 105015105904807) (lf 105015105904807)) (node (lf 16174948497) (lf 1153035864554209312) (lf 16174948497) (lf 16174948497)) (lf 9445818464107209818288) (lf 1474612)))) (node (node (node (node (lf 598041) (lf 119860458373196) (lf 598041) (lf 598041)) (node (lf 3691421747) (lf 140752723574840) (lf 3691421747) (lf 3691421747)) (node (lf 48934106488855) (lf 8560081975002093977638) (lf 48934106488855) (lf 48934106488855)) (lf 2023603)) (node (node (lf 14161191059) (lf 8265123228703135580212) (lf 14161191059) (lf 14161191059)) (node (lf 3825655833) (lf 1153049057351761932) (lf 3825655833) (lf 3825655833)) (node (lf 69825498701911) (lf 1153040264479834172) (lf 69825498701911) (lf 69825498701911)) (lf 1720444884832141422)) (node (node (lf 12684894357) (lf 8855473103149164445786) (lf 12684894357) (lf 12684894357)) (node (lf 1459208065542299714) (lf 7969840197942238478356) (lf 1459208065542299714) (lf 1459208065542299714)) (lf 9003074085041039229092) (lf 3375413)) (node (node (lf 1035927981531652258) (lf 124804636835862) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 114912724082829) (lf 999903581216423962) (lf 114912724082829) (lf 114912724082829)) (lf 16980517101) (lf 3375473))) (node (node (node (lf 13624254603) (lf 138552827412566) (lf 13624254603) (lf 13624254603)) (node (lf 33538930286613) (lf 1022425980218163268) (lf 33538930286613) (lf 33538930286613)) (node (lf 122609976631447) (lf 1153024870511509552) (lf 122609976631447) (lf 122609976631447)) (lf 16980549813)) (node (node (lf 5838675991) (lf 117660227125306) (lf 5838675991) (lf 5838675991)) (node (lf 94905178115550791936065562) (lf 6789095451536813932558) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 17114587351) (lf 999907975236386886) (lf 17114587351) (lf 17114587351)) (lf 9408965512754617893054)) (node (node (lf 6375563287) (lf 1022425976460066828) (lf 6375563287) (lf 6375563287)) (node (lf 1468229559387750471) (lf 6789122477532624715798) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 7047258185) (lf 3473729)) (node (node (lf 11879653541) (lf 1022418281220735008) (lf 11879653541) (lf 11879653541)) (node (lf 16040730823) (lf 8560081971703559094304) (lf 16040730823) (lf 16040730823)) (lf 16175194287) (lf 3539321))) (node (node (node (lf 11745239183) (lf 102266258800686) (lf 11745239183) (lf 11745239183)) (node (lf 9002839869819446395028) (lf 1044959922079203408) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 123709622509721) (lf 999895880608481328) (lf 123709622509721) (lf 123709622509721)) (lf 16577781943)) (node (node (lf 3825410069) (lf 8486529206778466173004) (lf 3825410069) (lf 3825410069)) (node (lf 8389107765) (lf 828740402936217614) (lf 8389107765) (lf 8389107765)) (node (lf 12986944728738332016672) (lf 140753058463836) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3227913)) (node (node (lf 11208532131) (lf 1022424877082640398) (lf 11208532131) (lf 11208532131)) (node (lf 5973352521) (lf 1153022669743390742) (lf 5973352521) (lf 5973352521)) (lf 1007725) (lf 3342673)) (node (node (lf 26941189316623) (lf 1022424878559035428) (lf 26941189316623) (lf 26941189316623)) (node (lf 62128917192781) (lf 1044939577892864032) (lf 62128917192781) (lf 62128917192781)) (lf 132507191877809) (lf 3539327))) (node (node (node (lf 14026940559) (lf 7896026217641687826484) (lf 14026940559) (lf 14026940559)) (node (lf 100617327796375) (lf 1153009474932572172) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 7969885253729721565240) (lf 120410684874907) (lf 120410684874907)) (lf 68726792364093)) (node (node (lf 6107389979) (lf 126458870415456) (lf 6107389979) (lf 6107389979)) (node (lf 4094107681) (lf 6789077440436839301140) (lf 4094107681) (lf 4094107681)) (lf 827491) (lf 3162391)) (node (node (lf 125356406513826) (lf 1022431474555158548) (lf 125356406513826) (lf 125356406513826)) (node (lf 1679563) (lf 1153049058022850582) (lf 1679563) (lf 1679563)) (lf 1958091) (lf 3375457)) (node (node (lf 8781505959783715651750) (lf 1022425978875985968) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 132505178579089) (lf 999887084515459104) (lf 132505178579089) (lf 132505178579089)) (lf 958563) (lf 126455917625396))))))
set_option maxRecDepth 524288 in
private def p24646 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x16d432981850a55388631b85970d0719ac3414e1f8e4e1f2a70ec4e502ad386e2de83f307b1308e0c28c228d0b19ac3424cff839a33fa0f0c183040e078270cc5b90be5385e1778e009c2b129434e4e1382a20c1a6c4c66b1b121a0a216c42d0c59384611082449c1f087c14b82689c1b16042fb4e0b8e361cba3d6c7b9080e1eb2704c35f1441381e0d189f6944328840114e0583d607c416a4e03804628840294e018b761ae26ffc5b90a6537f668d87388f1f1e9c3c74dfb8b6614a236fc7b10dbe008a6fcc3e71baf375c0114ddb8046376c0b64df78c6e165c27f825f04ba05a416b85110d0637d63c687b90f9537ce0f681988dff1f0437f4ddf81ee377a3d5c7c90f56183a370c6e1004537c63b286f58f861bd26f7c023009a288637386dc93ab28844ea8a0c9bdb12346f649d5860627526f6c48f119d37ae47d89030916235a6f4c34d07b5100e20180309bcf09ac3ec87278f721c9a6f2c7b90f5b1eb430747678f621d9a378c7c10de11b9e3e186e69bc70be41454de181f2377e04380309bbb02240184ddb8e121b72370c6e101621e7437c4d538046354c3b44dd79bae1b7a6ecc7671baf1ec43ad470b8f621c2a6eac07f006133c667883049ba703ec0184dd181b2039c2124733857a1ccc23c4dcf8cee171c1c486bf0c3a12026c0c235046635ca3a1c6750b923602399c7330e861dd26e6c6750cae170435c4d178ce233b23b6cd170ed9369e0e7816c9ad3021c0ab47979b4e1ae23b0c7b90ec115c62b885d11ad21e5a6e5c7430e651e563d387948d3f19b4327869e9b93346c3e24dc78ba6081c0ff4d638ce2358a692c67101fe33cc15d856f1a493716204849908e1370e33880ff093a11d26e0c08b080a36fe017821c9b7b35bc2c64dbb8b06189c2434db9871216326dbc5cb0b1936d60e282b49b670dfc1d54d7786e200c2675c67919d20b4c6758233046a35da6d8c59f0d9d36be6a9802299d319e42c581d703b233a26d6c409084936ae33c82f10d7936a62d085f09b4f187c1664da58b5e1a723cdc79b0ae1368e2dd86b69b431a5430b84809b3f03045be4d9d8cb21ada6cdc66b0c9e1a826bac6790c5608cc11a8d7509111f1e33c8109090a120c2c5862b05a91b4e36987c69acf19bc1be859b1acd36660e9858c9b2f19e40e982f10b921afc30f82d49b2b19e40e982f10b920b3430f86be9b271f543b64d9182a213723e9c34b19c91e162dd86bc8db336342c644658cd61f4c3eb86d90da61f143b784648dab1b543c2446588ea11cc2b086010d01118605080d0889f118401684648433071c10a42178432009c10b4449889e18742244d8f8cda194434f4d8d87160e1c00b4d8b8cda1a046c4cd571b0f19b432685b30d3d361628285c30696197429a4d838d821ae26c0c2f10d7135fe17986b89afb06f40db851e9af7141428481988ee71b543b94d798f921dba6bbc38f1aeb0e3400b4d73870a0e0400b4d159a2a1dba6b8c049063202a400b47938f261f626b7c5070a12005a351c66d0d451d5e3e687a70ead35b62d386969ad70f741eb479f99de1e7a6b4c7d50f3d359e3eb86d30ede1f4c36c87c5091e1a0430084709acb19b434f4d598a0618f42d1851e9aaf35643e947938f721e4a158c2b10ae11a963528d5703c1358e11182b89ac303bc064469d8cda1a726afc0fb056935760e6820903c1356e3b68d598faa1f1238dc7a70e35079633681cd03ca1a946abc71b0f4e1f6a6aac0990175354e3ce86e09aa308c431680a505190ab60db815f02f9098e13982ac84b3096430c82629a9f06e40f681969a9b09d41594d4b8816120a04ec09f013a18b26a4c2270599351e06486610195339632f8ce49a8b187c3158446979310ac219862c97672f245d981b5177d2f260d881b31791350e054847b08293506079803097cf057c0bd4be397c62f9c1ac8bf497c70d841ae8be29a7f0f1c69f834d077a0c441d54d3f86ca0d9c1d54d3d8b8634ee1bf858c9a73001418f4d37837600c2220c2f50b920bda21ec441087a18b269ac36b006134ce60485cf17ed34c65de86b1178134be28286750cae18b2696c111022a0982695c11d02420982694c3750bd2155a384c7c30e111d360db874c9a4f03dc0ab474d82be066a398c7c10e991ca633587290e621b6436a87c50ee611cc23a86010ac21a22692c60d08ed348e33985a30c7a1a4a690c3750061347e3e286d90e521ea415c856d0c1d15762ae85630c1e0ae43d687b90e59342633b84af1a11347601284629a371f543944d198cda088c32882c11a0a1a7a68bc7d50efd345636987d699cf339c2444d13852e0c1a688c22704c11476281851c9a1f19dc1c184868e831f7c18486d78dae1d02686c327002d342e33b840b097234261c484809a0f19dc20584b907121222680c66d1a0d1cae3368d010db21f1467e872b0da61f5c683c6a10d4617f42ad868299fb0aec3018cfc9a0b1f5c681c7c90e55340633687290fa60aec30486a099ff088415c4cfd857a158c3414cfb86e2155a3ccc5370ccd0ac63e48798855f0ac401582ae99f318c42cd868299ef11543248cf58c6a0a8c3344cf38cde03fc15e4cf18e7233be3ea87d299db19443504ceb890e18ac1694ce9890e339e2088413002d339628285c5032a14d2671c65b0d7d1546012802b0439153e2a7802f0aa1) (q (ReplayFast.packedGroup 6 0x3cc12782b49e6306940c64f2f84e207f417d4f2d86be297a795c99b026e258a794c0f304c127ce52789f30a4e299a793c273019d3c96013802505693c8e13980ed05651ebe3268d870f261eba790c1cd03c53c7e01c80609e3b00b41594ced86ca33b278dc77b0fb13c660ad816c9e2f07c403e8214861705441854eff845a3bfa78ac0eb019d3c4e2e181930a693c4609e8acc9e1f15ec1694f0d845a0a32785c1d31db13c262e386b89e0f08b417782ce9e0b1bac37c4f0384420b6415d4f01804a086a77fc2ed1dfb074c16a4efb8c8a1a8277cc0c10caa3bba3cbc2f10f2d3af607f8ebc9def166c3434ef58142032a779c6070ace11c2778c6d10d713bbe14b821f04d53bb63ee87cf0d461a842ad85fd0d011f5607f87d49d7b0b6c75e46b98cb60bbc35c4eeb8b020b523eac2db0fa93ba60e68cf29dcf08b43164ee58c8a3b42352c5b70d493b8e2e1865d069614c2770c3770ab13b7e16e87b08f73196c2e487b8857f03fc15f4edd8b920bc435f4edb85c6089c74f8ed69db30b8c6a44ed785c63b1a76ac2271c663522689c2df1a253b4e14d86689da31a046abcd570d413b3e71982d29d33170c74c4ecd8c821472765c18504d13b2607480c89baf0d846eb4ec7844e0b3a232c4650d413b160ec82d09d871dec3344ec1805e00ac2354e438c62390a6d6c0c11b593afe11182ba9d7b1ca415d4ebb81de033a6dec1bb03391e5e2e481d30f2d0436086810b059636f275cc0f908d63ade01481569d6b15bc23c4eb39ab611d2758c0f7056532fe20f8cbe8f7b1b543de4eaf804a1012756c22704b93aae07580c89d531bd436e4ea785ca1a62752c10919d53a8e0848d0e9d43089c3164e9f85a6074c17d4dd79bae0f9274ec5970c6e1a0274dc38309013a661a583d09d2f0c541954e958cae170435b4e938ee61f743504e9182a23a3e22a84da9d1b1d443ad4e8b8ab61a72744ccef08e2159c34e4e878f1e143a742c53708a61992741cd570d053a060b181789cff1a0c6e482ba9cfb170432b836906ee14c273dc1bd032d39e60508d469cef35e42384e75863e39ce3a580229ce3168c31e86909cdf38e41ea4e6d8f0e1eca735cbfd17da107c5a54e698b4a0ca428e4e67852a096a732c04100c1398e36987b49cc303b40644e5f81f611aa72ec6330a72199a72dc1c90aad396617182d29caf1b8c38a81869cab074c16646898d1211d267eccfd19c11a266ad86889ca7003c0304e5181861bfc36d4e4f8af21a42726c3eb06fe0f423d3c48b06fa1e9a725c5c91b3939262458dfa9c8f172435e4e4582a2300a721c4911c83166c3404e3f8b36123c7028e299ab61a0270bc38909013816204848f1bf70df42384df78b8e12dc35b4ddf8cb212fc67f4dc582a2136a6d0c1c70aa5362e05080c89b07166c2488d8a9aff1124223840f0191350e22a866499ff171c35b43d38afe0f4a67ecc8f0cc63362676c3110699339e3358df68e6719c439946a58cda1a922afc67719cd15762af855c8fab19ac67e47c98cee36823cbc6750f2d07962db81e48f87140471447c18cea385a3dcc6751afd1ede33c8e048f6319c467f47af8a0237ea3d4c1c51bbd1e9e3378dc484c703b413147a58cea360a3cec66d19d91e6e1ad8d388f2310ac6a142bd8ce20af2287c4ff0a1d14a628085288d4319b4350452b8a0214aa3c5c7c90f151b963ea86e48f0f1f543c847238faa1c8a3a4c79d0e911c363ce870c8dd71e74375475d8f3a1d723a3c7b10e8d1bde3d886f68ea31ec43a847058f0e1c123c6c7a70f351df63d387a48ef71ee43db47218f721c823bbc7b90f191cde39b877a8e971cdc3a5476b8e6e1daa3afc7370ebd1d5639b87548e6b1df439a471d8efa1c7238ac77d0e291c3e3be870e8edf1f0c3bb47458f861d12388c7c10e21183e3d7860e8dcb1ea430740238dca008a371c6e300451b7636e80228db71b6c0114609895203fc15d860d0cda0af42b786090ad21a743eb87c90ede11e215cc67105710b0633882c0857719c415d42bf8ce20afa340c66b0d011a2633586888d0f19ac3434cf98cd633e223ac66f08e911e6337847888e319bc23844738cde11ca23bc66f08ed144627f85108a2713fc2894e018cea38026ffc5051bfd389e1f68e269c47168471147858cea1e126d1c6751b45373e25e8dce9b5717246d54d9d8cea36726bec5031af935b63398d6c9a9719dc6a54d498cf235225f3c1b717cd34a60e48d288d7719d435d46b98cea1ae235ec6750d791ade33a86b68d7f19d435f4ce38cea338a242c6770909120e33b848285ab19e416a44898cee1222240c6770901121e33b84868d2b19cc34a41678a12059a18dc507063514d628285348a3f140c28f45218a061482299c5050a6514c62828530859b19e416642cf8cf20b3a168c67905a10b4e33c82d28a47140c29146998ce61a6234bc6730d2d1a4e33986928d2319cc3484dbb8cee36ea71ec303181138ee1a98df89c73018402180450b1938de57c813317591fc642b82090fe138d61a68507062e18b2719c58503b2075c3168e31881a103c00b4e2f97aa31c41818c3e9c5b04bc0948e2b80760162714c5b30a55336e57781df185d305e66d8c170a1a32d26f4c00f071637a2713c5bd1c4b0dfc1eb4b87970e2d1409e8ace9c4716f41f685f68f1333bc3c446538a02) (ReplayFast.packedGroup 6 0xeec1e2858ca0ff171c35f507d87a60dfc1e88f7f20f7172c78f47b185b21ec283cc6310d0541de25f8edc852f194414b8cf11ac937ae18a833083eb07d46f588f31bdb124446641f59bda37aa0f5c1eb03ea16327acc0911f2d01460288f591e313d6e0488241015d1466015802d1eb50ab628c82aca0eb03bc21a80caa0e70d5c29386e320e31c540c5506f802a05f2836c0911be303840588df108b541ae21f80a5019541a60508d609a3b00a468e41718346056c0b84d218392070428f4a2381163482509c35b1b5d283e5098a2293f7107c4d149f993f227ec1818a0e93f30bfc18089f894270bfc50949db808235ba4bcc97913b6283c1218976a0cf019c4b150658b9e2722831c96f01c2272a482c53b120941861b983d0a0bf08fc06f80aea0bb0dcc23548a58a061414451853b114941160558d6ea087410c524835914bd381e8228e0713d1416e1218f18a0b317ac2a7505781ca03744c0505584ee066a829c0791e3d4146036904f806e0132826c0f508d5412e03b806912c541261218894a08f099c43e4979a08e25e411e8970a08f08fc12089dc9e530abc79482b2a08b06bc0d489d6a0870d841ae8a40a083056c6ed503f80da01d44a04f618dbe1b7437486f51ec140f62be858307a140ee1288924a0733f342e949eb93d628240d289f693d706cc0d489eaa04f0da4813503792fa107c4b65035805a00bc15a479f8b221e7a532c8d30a722342492c5030a122992491c923124214f449249238a7214ec491471f9a361c7a819c50d138940c6281850511d614e4474502f8c36189c22683bd0895287e53a8a690cc6287a811d02d139a408c4e5502da05a135c26a8a62a05b296c2698a58a05715bc23b50298a06141c19750278a0a141c218834ca04b099c4c5502389a22722810c9e9130e090450e501f86da0cba80ec36d010a0e94202501b943a0c0c504501993b6143450a5017939a286c1818a0494cb07040be4a53937e26e4120896e9343294c532841f1341405604d9013807635ba808c6c11b4518f631e8698a01f041c0818016a01b16bc3228d649aa7354c22d500b86220cba804c7490ed1401e0778439200b0da4233500387120f5a800cf9d01913ffe56d830315c53ff60dd819a84ff351c13f80c89aab03a46aa42cd82be05e2119c23303ae0b3273dc5351cf614c27fdc523038614727d8c6331f613fe6041808b075d3fde04083b09feb01ec73245df8bce177c2c64ec3870612126bac62b1ae9157e2c581d703b2157a3cec79d05363b0c3ec4ff385de338a7f8c0c116ed3fbe1bf83ed1d313e9e7d387b28bf7165c29c8e668bf317ec2b985f89fdb03ac0654ce98c5611ec67482d49ab7356c23b4feb86963b8c7f084510a6a35840de8011032d3fa60608b469fcf0cd41ee83d09fcb03b406747878f0e1f127f1c7cd0efa17426bac489071e35d27f0c34b0cba111a70ac64f1c2933ae23d8cea9fbf14f43324d3d8a0a34f2773c6791dcd3f762568d4a9fb71b043494fd9837e08527ebc4ad1d351e2e3c586649fab199473685289fa712746e24fd19aca15a415c4fcf8cce3f363bd87a29c230a8c7084fcb845a0b327e4c5470b7217c26cec5bb1b393f1e78d8d649f8b12dc74a4fc39d2e0cac18884469f8312c435b4fbf86e20cca6fecdfd06093ef633a865b1f7708943164fb98b5e16541ef85d09f6f197c3164fb582be065a3cfc5af0c8a14f43cf8d649f670fac6d94e678fb61f643c7877b0a22199c0b48e669f533ea43ed4f379e6e1f627d8c53d0a1d1e2e3c587b49d0f3a1c3dd4faf81f23eb604481569f5708ac05b825c9f531df42e94fa799de1a727d2c63905ba1a0a76ac6791da91e7e3cf85d09f4709f46b04fa1905620a424688329f3f34f41a64f9d814a028c3164f9b8b8a07fa7cacf950db53d7e0778f5e876b0ed42bc83ac9f3308cc0eb82d29f2f0d4418780b11ef20c7a0c4c52703120cfc3aa87169a770cbc19585a51a753e56388818703ba018228ac51507460cb27c9c57b0b160ec26bbc0f700f635da3cdc79b009d17661ba84050bc217642c64f9184a202ea7c7c6410a453e363aa870287b302b4120825f11290f4e1e983d88e3b170435f420f8dc61c741074f8b863e1d2c3774f839f06155a78ec02f1e393e260a88bfc9f0f022c2024f85805e3e0e01584629e0300ac7804f8181f2055a7bbc65b19fd3ade07c8eb71eed38962e38e249eff15cc2bf83b09efb11544134f7b805a055a7bcc74b0df93dde07c84689eeb346c7b9c739060d3dc62e78ce0843700bc10d4f6f8b2618e416f86829edb197c2e281950a653dae31f869885230e7c1d3858c85130a4430f82889ed30384047841f01853d9e1bf83b09e7301e479c4f65814e18b27b1c08f01611bb628c817c803f007c00e802102da1c3c37d86ed1ec302bc000804c9eab007c00e8003000e3d527afc43901953d7613c826f0c593d6e297855684ff09fc3164f598e1e1bb27abc34f08d53d560268f539e0a02c27a8c51b065d3d3e04880b09e9b1bd40584f4b8002013a7a4c26702b6062a02ec03500b93d1e314861b051d1816302860b1e8b359468282b89e8707040bd4f41843e0a5c1224f3f810e349a79ec35f09ae01d46fc4f3b8a360cca79cc03900b13cde3bd86669e6b102447d483f85b620fa799c55b1ac91b9637287b2849f))) (q (ReplayFast.packedGroup 6 0x220e14d8882986b2e3461b846f186946461f583d6a31f30dc09c8b4c85a30bc40e982d0a31b120c242862b0b160b4a28fc6410a3d462e30e848887430e841d4858c9dfb0bc477e518998d230cc1808bc2a30f1c8c3d9431386260cc28c2c1c50565460e2d38fb29a1b16c42e9451f8b4a1474686851ea1f70bb487d518186260caa74fce9f059d435686a8022a2ff14dc0b4851ea2fb03d405d43498692005a8acc02f08cd3e6e2e581fe9cdf16042c2858b1cdd321e0ca8f9a98ff45642404b59990e2d642108c7ea2f7022c10e4319863210527fdcffb0aae14728bcc46701de03ec1444fcb9f96160467151779ae60ec28bac65b20fd35d61cb825291070a8c441455f8abe35d416a4d0d82ea34328b9c4ab1b3545c625486a09cef385420484a51cee1f5a8b7c1c906d615620f0c5b90bea07846ff516d83a635227e6c63722d23f348b1516b896a392a8b4c53d21f9459e3288cef1a3635942b48d62821b0e0c2d0810c831f07440c78166a2cb165c31b8510a2c714f489851618c8a18c439d87390da633bc7998682a1fb16c487e515f871a403c241848508260e3c00b515d8326059a1c6c411071a1202898c64b22613ace1be848f1d663a728adcf2904b544e600a831722714566313858ca2af164429e878f0efa3ec41c985d0a2ab3ea432282fd22a714f48a8cf3720193ea62d78591201a14f47d4514f8b3e20c26e3c6b90b0244d2329c5390ca517162e28f6d032a14dc6e3514d85b61a0c3e28d1b0ca2358c2b48e828acf12a407f86a30d4215a42b386070e65452e31d853d22853f5e2058fd68d130df42478688a293166440d47c98d2e15e43e44fcf9f9e174a8a3cf1b20193a0e7418d64880710042015145895223e276fcfa51b923b7a482c53d1209450e14c864b0ccd3b3e33c8ece821b19e408640498b0e0122804c35b2011094e0388252a12b0d4484a405183460142839c1a920e5095607982548f3b19143ce4f3d81ca3cf2719c6791c6543f62c990fc846335ec1184f8386ee3e0a302c5650c0944e62e09138a28316bc6c7511f81b6447a7adc0df1eb542161ae9084a18f06f4863505b8346416a89fc0dd016135de0e48d769cbb191c72e513d86de119a892c083224943160e190c4a22f070c88b451586ea14527b5c2e91ed51bb60e186eca13b03e484e427581d209d2845c4e12115430e0de90c2a0ef196483b4f1983463c627d8c5911f613e460798f909f47028c7d14fc98b3a3f22789c65f1e250176032805c9e4f06fc0bd47c381da3c9a326c64d0f8537ce0dc8df28f4b16ec3d24791862a1e423e0c65b0f8141ee03c907a9f6b06dc7da500b86ca402a89dc36f20511c7632b871ca273195c73d40499eca0124087512f85b208248975137826e04e4570513585de3f2a883c22b220d44ce6b98d8102020b4a898c29b0ccd384631a8e109a471b04691512f9bfa1ec2734c54b1cd144b62ad85631e8944ae32f8534a2530ddc2354dd3838a374a893c32d001e0162892c1bf0439353e1388d4ea2071344881512386e6119a890c5a70d311c7e16c871ea18b0dc4862511f883e0254061511d81b61b7a766c1791d9a05ea88dc02f005208542df821ca233172c1ea4f3b86e23cea88bc51b02f9445604880e10161444e07386dea22301f4732510f8b02162c1ed510d83f61632511c1c71445442e02480470b1944260448404a20f08a400b51058b7a0dfc2d0858c8e3f08843d8871f048d042e08580169bbb03ac6ee510386b20e4c804d009063d380632c8e009d4319e47504e6385be0a8c7108e631cb9440608281011add43fe2d0837f1c4e07ae0f5807d1c7143f610485d283c716c40f1463d8b4618f21d6c3ad0762169480545138f9a1e3c28950fb845a395287cc40b09761202851c30f21453d8e06a8f62a1ef110c065425384a6426a87ac0ed04e60322879c3d319da42d41bf85c307ad43c619590b506260f42877c07121b543b637390aea1d71434474418980c207740c450e9a1220d327b2c0a91ec9439e1cb90e3806a438a872c02b004e055a871c065009d43860ad8186a1bf0d646d750dd86d200c286dc03721b3013c86bc6ef21ab1d7c1f150d389d6055a868c4e902ad433e1c8804ea19b00dc0388a212165432e0058058a19317842ac4fb78e620ce27c6c0c31f1a0cf2118c011032e06641188fb6a18f14b40cc85bf0aad431628d8554a013402422d50c38a5e066a860c0fb056542fe1878338a17b0dc419750bb86d60d3285cc0fb216f0ddc233430d80260c340658417067142d618883650655118e1b78462a16701c41ca804ea16301c41cb90af806e013a3a8c659097e41fa129c75b0eb21d44373825306a60ce2856c1c9006142ae07c807b02ad42a67ce80caa14f09f4142862ca14b0e4c18f50a388420ce213ac099019509b613a826d0c5942860e18d34a13f171c35e42b583920ad284ec37309de11a2129c005009d08de0b182368493094c124862ca1370d4c1f150998732013a84bc025005211aa7a5c75b0eb21bdc3738f4b015d42561878e74a12707242aa42558176092c12a862ca123170c299508f87d6113a01fc0dd1e9d00f601e803f0b19423621a9082a1170dcc077843508c53d461b88f50859b06dc16650898502353a843c0e106be1b82842c30f0a4e0cea841c0ef1de942060408030878b) (q (ReplayFast.packedGroup 6 0x192c6b285691d7e1a6c6d8862f0acb472c2b2456d86c6354a04bcea91d7e18f404b86331059025e04b8ea91d7e1a6431e87d90ef620b48b1914e812f1f6439382230c960a6c134826b0fae340c75487df0dae1dec390862f0c7e44c476987f706c606a406d82d91e060c14183856d048e025c941c0730dc1091616c82449d5320cc16d8ea8a503323464184d5179549fe8c98d26a4fb16f41ea47998f323b8a6f6c48d1bd93cce3da87b30da633bc79946d98b7a1b6292fd00d0fb21dec3cf84d11fbd450e486865310d9346631f86948f5b18d48a14565844619c41608d1924be1cb42b287ac9fbf18cc7ef527b8ef6181293cc153071212bc2de83f31a160f4480284f4a4e73ce48cd838b07ad18261f9927289b3115426c45678c1234142b3512d853609aa754c64b225902ce75480b2a25b18c489651f7893639228b3c49f093623948fb88f69d7f0b5c8b382230c960a6c302872704d61ce418381311d7e372c3ef81391df549de1a584509c9f120c24286171c9d49d603b86dca4e712bc27d512d844644b2938d26d01f613e2937c5790afe17ca936c4f9224613ea6b9c09b22f90d267188d730692005a932c055070a0ec2193c5a51ae60c9c00b502b81d20332193c32707551dc6932869088ef088c33780ff0ee211dc815518b897a0e248c59218a4d7028c06852558b7249528d3c6170af2121a2e0c5c10cae469a934c1c51a81499e1a2831aa4cb185c240525f84461204243849701fa497c35047a58c221e92931cf9d01a149562ce9254a4c31d340ff502ba0560b023c5c53d0f163ec292fcd050581497632e834b1fc241a42284771844603fc3b8525b8a7614a26d2c6451b4939b67368e5ca4b314142a78a74a3cf197c8f352578d821f027a2c5b7039a3d12349c63f05d21a4a92ac5470be507562df86770b420752929c59d0a393cce799868086930d24928c32706353f466778d1b1fa10e3e083838f0911493e29c864c9d0b3b8c7428fe0924314f449051f7a3ee44c2926cc9f194e198c638524b80fe3992808cfbf06660db42fa44bb8cb212ec80852498cb218b2923c59f0d821a42126c24d0c59490635d92410d7d49162c58486a48718fc6d852418b761b428cad195176948fe16a861f0d7d36c634a8db10d3148f61778750a477151c77149118956244291cc2af191948de7df833306da17c291ac59f0d2d48ce0e28eb0a43f487c40a514d8b7a0fb42fa456d8cda15b2896d12d229948c63e28cef201948be25588388c1f015c8058e6e8c0b1cb4302456d8ada183c6f28dcb0c0b1f647e8456d8ada1812916c2e321f548ae574813b17a9104e209884ea45316fc6cc522786e240a2912c36f08d5488e6018c8d0606318a910c14115d143fe87f8e22a43f0b6c427521d85ce3a9290dc1091dad43e61c190f8843700a410d5219897a33fa90bc5a7242d371e1718dc6a42f0b9c34b47fd994a2ba40a18b6488270b7c3fe41d58706343c6dd8411082607542c652158b420fb47b35213844e0b8c72a4aeb95d62d9c09b8bdaa4230fb41bf83aea41f0db419947ed84121fb2391c7230e71214e429853910a948367b2910b021d482e8948ee2a4130b9c87d51c3a2520ddc8e14e5585e23952903c5c10a6134361048d0ca40b0dbc199520385b20a8c7ba87b0a4031b5c8e845d584121752897c2a3225d17562d885d4a3ff196422351fd85ce18f28fdcd930efe3f4a8fcc07b1c7147de29b8ee29da7192c7694e5fa06a397a81cc5b1207147d608481d31cb147ce08491c8a3e316fc17d51ef8cc238ca8f6c6f70eb5347e14d9131060a14dc10385f487f30ec41fc83b28cd70b6c33582230caa157468f8682a3d7160c31651e987d613da8f3c5c30a61182e2b6860b057139661138e58a3cb03f48d451d1841216c48ea91d11e41349669287c4a3c7196425a8edc8737166c1be839aa35704248d551e182be0662295c5ad0a76191c29551df85c63a927eec1091fb947761818bdaa3b7024405751d98a76191c33351d785de41fa775c22d05de3bac7f94fcb85de3f2a0c7c22f031d47261c491c883ab07540e88016a3ab073415e51d3881618b2692cd931a36349263fc5cb071212bc8af81d118fd474609983089b73172c6dc4e1185b238428e7c32f076947360ca828aa39703f424251c9895e12128b7cf6d22de33928e3c5a71ed5471601691c3805615622b5cf39024d11de39684770ad637928a5c551230940e62c8853d2072452a803d00707a537f60e682091bfa0ae28e0c5c10cae14ca8dfc5c7232146f60c885328ee319c43b887751bca372c2b682c086570dbc19551bb9916050456f51b98962457a8dbc65720fd46461bf9190a36b0dfc8869190a36707440c88166a3630ed41b283ac99c717241798ce290af1b143618856a35f0eb48d6c05700aa01828d5c4b123530e2424251a7830614ca8d2c3d706f61e321fcc3f9065d468e1f58f66a343004c087519f86022f6a8cec02b004a08528cdc08300b144de5de8b81027e2cf25a2c1c504292ac61808ab095cf028487a4acf959e2d140a18bfe95632b9c5b1813b15612b9e09c813715cd2abe5578bc7167e050c5654aafa26e2d7409d8aaea3332e0c5e3813f167d2d560988b54a32f03240128e64955b04ec556507f896e41fa8cacad7026e2d3a8c9c027004a0aca5a6c13f1699) (ReplayFast.packedGroup 6 0x43f48b1885c8f070c2c0a292b10c7e484c43288f911f63f343688dc711550c2e414830b0a1e1234415430b828a0b8c31f830b12061e0c47388ee8f0712740a886491e6a115474787830f021d846bc8dad08e622d407e8f0691cf051431f88e7247a22d2473c145242618fc958826505363a0c4868e6d2285137674e87cf0daa1274748430b861620ac0a292b11d3a1f3c36a8fd3097e3df2185c1450b76239c9588e9d0fa21b5c3e786d50f961dec2e692130c5e3fcc4158c1710ba05447e9829b2262137422b84590616150494f4c17828a16ec7f98805028a16ec4738ff325623a743e5877b242618bc32991310a6e20bc95881450c8218448a78dff20163ed460b48e7828a484c95886170c22125c7f9849d115a219c32984a711fe3fac4734145828a20d22dac6491a8514a62da85289d0b03f46e44e838c2e184425f8fea9aaf19146ab4de385b63a0a6abd1471fbd343e29c8fd4828b0514687882a828b128c0a24d0f828a4ad42548828918312a425588e490c316f41e8479d8efa4aaa352cd931d11183e8ab8e768b7304249228e58843312cc22541458c8a4ac4287814505b608620a2c145101d109e68488c08433355c71041458c7e20cc21382e31d4a0514414882b256218bc77d87d70da638848aa87d90ef60b8c30a8611091e206c41885a104321f9c0e990fb0b7e481c4029133053644c472e8537237a20ba10ccefb0fae1b4c31792b11c42455441883fd0b42190430a861303ba44143079214828b191434d92b1098605142dc86a5091a124492f863f0d961e740ee886111f2086446648618c2e3a8c40d479d8c7e185c7d091f51d462182352c63f0b724ac432286a524be243c0a284c30d361b2c1718ea503ea08666d492151c46020c10c46a5828a18fc352922d11691a9631f92b10c8a1a843ec877b0c5e1e7414d913108aa397429b88ef1dc624322dcc4270a1f18fc41944278c8a4ac431785971da107963228da51e363f7a0a2c145012e203a0a2cefb0fae1b4c95881451c423a742468e430fb21dec3ed864524be0794213853905b6205a213d2b11df61f6c3ec877b028a1f5c3698e431c423a74246864524be079429b82db0c2e184445488b71182230c68785b91bfe041c08185310583064c1a3801683cb0b5c95885970f1e191431786170cce4594287829502d20c7412c82db116e230446185a10706343c08b83b2828b3bec3ee87050fae340c3ec877b0ec21f6c31f88c5028a378c48685c3039a191431f86110d4a14dc299853103060cd40f28ee311de11542138423027a0b02352c1cd0c7e191431786670cca1154477924f03061a9474284b905fa3ba447d524f8c7e11544778611069614d26f1cefb0fb61f643bd87dd0e0a18fc462814503ba22d43ca869b25621864308924f1cba060c14a8de2828b18fc45a87950c8a4ac431786190c224b044868539249e39743328183052a115414788ef017a05440a280fd01fe341c47d52c18c7e21b445a86450c5e3db429b866508aa1f4c47752bf85b6388295ec4a506963a6478980c71b193af6239860d1d794a9e30892baa43318449539218a5771b146fb4f7b80523dea95cc3ed06fe16841d552b78a9e338295ac6171a1138162538e04858318341604dc985b647546e49078a567358c16d873b1c254ac6320882c9d0b18bc30b8e84a55f0dac0e185588fab1f3c3ea52ad8c2e38a27f5c5c31fd5473630c86112399178e2f1858ca5570bf42e952a98b021afa953d21b0d62186430b82e302120b4c2c58488a54b18446fb52a38b42481a950c435089d4a7e03b820ea4f346746b4460f8c1e3eca304d2790c113cde3228f371b494a76487853d12114a6e308907ea53321ac90988c288f3102407f8478a52f171c1e8529587a239261b4834c9c530e2425e84808bfb166c24586070bfa38a472452938916359c77686a10ee6181c8fb5291810e0872947cf051ec54a36020810ea15b0dd4856528b95ee04dc5be5289854618d4333528784120c22942c165051d3a4e7498474a4ef06e40b281e7032d45fe0d19040a0e7056c8394e879cba14e47434f418c6a1c843bd8f4122fe1eb292cc13f16b502ce0708091016538fe2538e3e9b530fb42de8da89b6f074c6db4df5a2ca37d474e4a219442414291dc08f0dc1358e16d8d62a45318c476987b51ac7340c3698d630ac61a0a908c50324b1481e33c92289b7319dc6dc51cb8b4248428aec22f22b91dc6361877087b30a541ec45fb8c6e17ea733c6331ccd06260d48188a2cf03743704fc1812e20d23b8c4b122ce1a443b886110afe3f028b3c4b10ae615e47e0861d0901453e32b9206a28b0fb41e850018d6e110435d4ebf87d613ea68cc2e91a311e1e3618e708ca73a743c386529a8b19d432c862d08a2351407790009a2f1b1468b4ea9896647a2372c4ff0dca3f7a68bc4b51b3915960e682b8894b197493b40978aca3aa404b8d17201a3afc25291450b57167c3638696894b159432580971aca16ac6c38d17201a088c14d914f22ce23fc47984a511ce48ec32e834b1dc623f429a85370c66060c8e59130a2cf192c24d849f11ee239491d865d069623d429a86330306459c8e5d18704d1453e47c849b1201159675480971a2e125c3258d650ad2403475f8389229e1f2431e85650d8e18cc483514f87123aa404b8d17092e)))) (q (q (ReplayFast.packedGroup 6 0x77c19b8f30a4eb4b5493a895f026e27127b4c0d5011e030c20b861b0c5218842828615005a03ec71a8a431ed228fa96dc61b0c52188428286150052018c03f8e3525be1b7296ad275138a01cc36e83c314820f3496e5275a4ea055a956c4170a0a141c20e84211486392451f527589ca13a45218a4106be49d292fc1c524be3c5c4af525f826e050c4e28a4701ee021c0ab84eb1495395e0d486dc8e0f4b2496a8a490cc64ab452145eb949617ac06980e301ce271452184f11ad117ae383925f0bd6069c83289df02b6395a92fd25f04ca099c5ba89968bd7140c282834f149617ac96d89971492410c970c357147e0ef41e08a470286257a96fca4125bb0d4c51f525fa0ca0a6c92f52db8a0614141a792d90bd6292296cc34f25320d5c96bd169147d497e4bd80df034e060c4ef815b0482061c38987110e12497c38392c90db614fc52452d5a592292433192cd948613c452552c98a06141482c8a4a8e0f069c96689df02b61c1c388829b030d1c1e38392c8a5a707c42f78216a5934b3496452d183e23c7a967c3eb1e714b3683289fd00e601bc17e89c5127a4b2e0908a24a5930a8c78c89dea58f01c449e92c700d6257a963c5830aea0eac79c45eb838e17ac2a952c5860627f2961ce35147d4b060d38267030d4afe3a08d86a56f15d430a8698a56b019c0398958a5574aac0988133129d4ac64bb830312e94abe28285090372066a956c0f91ad1409681289bea557262c09e8952a54f142428380410136005a94fc5050a1206f40cd5025a04a26ea94ed29d138d3cb6796836306c22962796cf2d14cd4a764dd852713a14a6e1c883309d3b00b481445138b2e18dc2898e9ca5330d741b18a42a4bf277c0b889ee9ffb14142848ffca4bb28fc28689e0a49f0e647015245a066274291ec20105f548c61bb9129005622d2916c5750c2a1a42914c37724313ba60e48ee8a433071c45a51ff927a0e5c52051f5934604c44db51578c5216148ab49a9934e26a418189a49cc7191c73149899312254409b89a4a3e706f40cc51eb86ee22d28ebc1b91af5474e0148027116947362be85750be613cc2fa51bd89de3eba8b4c5050a0e10e41a649d793ae14344f7516589221a1a8b1c36d2051455e88082d29e8f186c31485050a120a346f98f46a06740cc4dc51478132451601c8d6e91cf160c2ba88e6a27f1424283913ea28715d430a81210d3144fe8078dbaa267406c4e8512b8b9e282a87ec61b0c5207c40f7828a93f327e44e089bf05fa26f2832c5030a123c9a830c9d120ca26f27efc9e70a1a29127eac5830a0615d4283836d07620cc2510c9c5127a26bc03680dd14410006000913e93b702844ed4fcf88720f427e6c3770aa53cd62be8583005a0fc4065834307a93c6e2e1834b22553ba61ba88b49dab15ec2c085f29d93051476a4ec5810e2d12201c373080611aa6eac3731ba93af66018ccf099e3372748cc0319ae135c6674ccb89aa134c6654e8986e243c223ac49d08e93a0e16d86869cdb0fac1e94e4195ea2de409b8c02981338dc6044dff86d241823cecdc70c62164c2d78645201a45443ce87da9b8f164c91890789b5b1984117862c9a1b343440c4d43a31611ec6844d0d9a1a12840848d07107934368f9884c982f106c20f8b7c96eb02647644b6188164972576c44f16e92b960a88d129217123c720490380c23994762479382662bb2326cd870f261932302c7210c0924061b3834c891319dc8f5848888f7187423d86b691f7064c89548f38712121a473c055076522d628285030aa922b62c986829157070c0bd485f95ca2f3409b8b6090bb06ec7944783828a098412e81c11d611d0e5b2813715d1194e3a182168b6b19dc8e945338b4a1562294c1750a1f2f9c29a92af0a6513763d08d0c884f1b146d1430b86fe45120a2c4271056143c95885b5091a3a743e786d50f8a364c3e5877b0f9a1e54185865309ba3f4c45f845306160514958862f0c2e12fc3a88fe123fe205c19a86470a7214a4898885f05e622a2329c49d091a03fc75e464185b648a22dac4270b6a190447945b5828a1e0c329850f0c824ac431782db02a238843e587d10ef61b5c1838295053622ac1798751239a23942da88f68f07194c414850f2562165c0a28617097a0e2424480fd1b921f9a2dac5390b6911ce3da86d3257d0afe07f82bf0c1a11ca320d2ad0289109e32081450c2e18442138df70d8a342447c4427a562143c2cb842705b641e43e6877d22d2190430b87831a1221923c1c145096e4ac42878597084e0b6c83c87cb0ef618bc8b186410c2e338c68488aa884f19041858617084d194e185880e8c830c2c407864101fe4ac42878597028a18bc25b82db1cfe088c3f38ce310091906185880f2562143c2cb80ff1b9118fe74a92b68617051490c814524261f9c31f92b1028a0c2c17786410ca50c2e185929b0289194e4188fcd1009190618592a7028918fe18581450c224aec958863f121e1644320929d028a484c436830b0c5e184468687a30ef6458c8eb88b48617190431f830b0ca6243c94e86d1028a484c31f886d0b624ac42c8862f1b8e22d4325820905363f3a329c7830616051490982b7256218fc31786d11b8e217494c89011016123432984dd121623b425f8e9490bb217474e848d10ce3f34456485d8a7a1f343e5877d0ef6) (q (ReplayFast.packedGroup 6 0x23f44bd4709904a22ec4e28a4100ea290c1af80e5148a130c029897b127a47fc01b804f0e121ba44cb876704ea105c22d48bb948a2094029897b0b06189c2c286290aea0474088811f090e0ecc4d78a25256e0b4c47f91ff117a292c2758a4708de0b6c45d48bd91ba03fc45e48ff9442209247ec7090266265c8a3895e904b014c4bd8825013203a4522913f11fd20964cb88fd148a014c4bd85830c4e04442438204904320946f68820840b160c2ba8615040923fe2ba8d6f0176239c7b581f4840b047408f820491fb1c244e2420587660812389c5ef1f0d1c26029897b026204dc4d792a712bd1c1e28185051245154e04c907484c717a42a742058d3207d2066c5050a0e2402029c0cd00a628540d881ad13fa41944ef40cd819a014c50a80df040a265c0478263015e35fc2a9426380a6285428185090472098a2a9c08f1482014c50a80df0a0a141c37986f90dfe36bc1a7904306a628fc1a6841701860994133929f13dd08160668a4100a6285406f82050aa61be438386dd0e121c4c4ef8241015e001c0b64713819a2904383820500a6285406f88fd12be1b7437385530df214242838713047202bc0468091002e26bc01d893d2466438a47ec5530df2014c50a80df0a06142447e89df13b626bc04880af047205fa47ec5530df203345208707040a014c50a80df048202bc0038dda8e0f014c50a807700ea27f438389c48aa703346bf85528bd706e40f78d7a8aa70334520820500a6285406f8dae840b0d3c1af835325ae290a066c053142a037c05686290c2a033410289af0122154c11c825f015e419437c89fd0bd6257c0348daf06062714525808909e6055c07c80eb1e3d17ae02980ad0c5218542a9825f20ca27f450a85030a1201fc18189c5149613cc0ab802b02f5154e0298a150aa6271496288fd0bd6257a47eca4b25a628d2380c1f1042d17ae2a989c5040a04cc4d7455380a628543838205135e02440298a1501be154c05786f90dd627f42f58701127917ae4fe8053142a04842f547138a0614240bf45eb85fa28922a9c053142a140c2848263848205fc4ef420580a6285410289c504c608fc08a8a2484c7014c05686290c2a098c12f87f684c7140c284817f00a618a4056861504ba2494102c053142a14142848303149628d44fe85ef1be627bc2f581dd042d03362818505034206d40d88a4913fa17b41ba855280a7292c0668205138a014c28185051a5229241318a43148a134c149c8ff0a7223f2131c05304c6265c076905c84c70a4c37a8f62819b292c261826313fa08144e2807301ba014c2828d2909da292452181b3253248ec6a986e1132e105c04680ed0e260332102c26313fa081402982930dce160c31385750c2a0454089893d0766291434c806f009a00d44af83c3090207d4510c4f31495249608a89c4866f07c4732426384c6014a102c2930dce26bc102893d0e020cdc4fe470180de413a19bc337138a014c07b89af05261bd46b484ef222a290a19bc9af040a24f414986e720a1098e0e2808b043a17bc5254205935e081413192cb01220a4c37a80af0472090c49289de84c703dc029808505261c2407080d51486265c1b98d371bba27bc0e089df02423f3a102c9c5135e098c4e289af00a60f0c09a8a4680a70cdc4f78d7f040a27f40d28053138a03746dd81dd03be257c8298ec500a60cdc4f7820513fa06943808a209d8b08144fe833713de35fc0d28053138a037452087011b76077c4af81dd1ed21b7c3ad8e650052009479e83e71486130c2354dbb94823da4380820e84c704cc4af4053852635fc37a86e70b0615d4029893d022626bc8a18a45075636ec88a92cd03e9014e025923300a508161498709066e27bc1028263138a419479889de84c7416c4af8a3524be04cc4cb8ae7135d081682d895f040a046c4d7812102662712102c5090a063c9c4ef905b038a0cdc14986f5015a15f42c286290c2a2894130824324ea00ec4d78091015e037406a89c5132e3b141318204a4eb160c2ba83ab233548ce8ff8a44a0b7071478b8a349e633cc47e7d05b14493cc649e82931afe1b9c08a89af148a47fc8574d7fa58e2902380c34f1afd0a4e14983379ffa09c451a429393de0cdc4cb80d50e023cc436e82931f9e24f4037806d13fa48cc4e24fcf93de0cdc4cb80d50e023cc436e80ad0c4e18a451a925f13fa01cc03489c512be00e408990449e63265c1a78d7f1dd24b845244f1f869e186c31486210a0a18545218355205e4b0a6bfc5030a0a49d219bc3371e6227f219bc57d0b0a081c78f820100be0a4c07685850afa081c78f8201019e4ab44f781a50a0614146bf89c501ba0cda6bfc0ed052616142be82071e3e080406792ad13de069430d815709663f3c5218d7f01c20f0436e835f14813f3e259857d0b0613bc7e752ad8c36018c03b8073148227141e183c102ae13bc6bf4f1fa55a018c0378069127a3c7c4af52ad93de069451a82930a06141495683378dba0d3c19b52ad8b0a0384521906905ea39641575275a126410a7b4c5030a0a17342e7854f14913cc6076918505270a4c389c27314691c060d281a913fa4b245244337a5b2424c524429384ca27bc38987010c3618a431085050c2a265c14980d5011e030c20b925f13fa06949568a471ed249d4014806325b638d436e895f147e) (ReplayFast.packedGroup 6 0xcc2cb85ed12d6143430d86270a06253c484837307de2594226841f029e2452484c067129e00cc18785970bda25ac286801d1212259420f833912d31d3c3a283229213019c4a780330b2e006c031890912ae421429387530e2a374c7a4895a92134abc6e98f468e9300cc2cb85ed00ce0c944b585090a063c9c4aa850d019a0ef44b4850312ce342c3a4870912a211bc47a474992d204e44a74325878215d42cb89a70236185434c8033202a189c2c183c309021c2401c8d6f011a17ac2f685090a063c9c033861b0a0a11444f58749064a25b44c2897112e625f42868527084224623a4c99f027229aa192c019003a00cc28180b10de61be4398874913fa23d4484848f064927f6019831d24ba42144eb49eb934604e44f549ad80660c7492e852713ad269e2cb80390786269c0318135135a27ee0f88060934f165c03189a68bdb0dd42f649a780c207c451e459780e64ad42cb80751402269c09c83c3140d269e4c787090786269c09a8a06934306840d981af134127ae4b583c314e1098e281850504c505f62818509034206ac0be89e680031b9c37a8001009d277e4b0902712d1276678290ae80a30d4c6d74033806644ec02849af8a0614244f58f271c0d2686281850902f6276219bc07d066d248e04886e09203105c20f8275133523e66f8906d011a404c4db48dd86be0f8c6ec845a80a300cc2818507217a00cc8b180508b2f01cc03689368333039406b899c8167248c528405180a202cc0cc902d0b2d1ede25b88348b2f20ac282882f0a060a5441686331d0e165c2c888330e171b1c4184199a05a05242be857509fa17c43838a74816706640598a1e865b06846bd8e0683332684019418980ea419a0adc5830afa0f52059c0510066140c2ba8509227e40a4014802d005e0664480926502f6056c4ed8061029204a42be85850c5215d405987b705aa0b9c17885f50d9102ce059814902520b5c81685030a0a2414149857d0aea13dc25984b7019e20d487e85f51186159c47c40b39e5a299c50e89b714be261c4f4902100ea06b4059415b806615d448092651ade023431486150a12140c814802f02f6097c7ea88dd1e5a014481686270156046c8d68979065a0624533898702b637c2196c0510afa15d42fa81f1141d06660199029005e00a4028902d029215f42c185030aea141c953833107624994091870b22ae35540cc91f5141e01840f885f5065a13dc383432d9aaa186c314828f0d620bda0ccc61b0c5214142848199033607f4146415b94ce27ec52a40518066277c028832d02b5229e27988a58bde1b42385c6290a06142430a825b205200bc0bd432d80f615f42c185031d3a40a4805836d21a60f420c4c505114a14e429e88a682b701444ef80331202056c27588dd1cd9056e74e81570a06141c014832c80a326bc01985030a0e254c85e916313a227f44dc81af0a0a14244e48361144a44ec4e58051137a4184510807702b61c2c88e898b031206ec82a418993763c6411c8d5482b701dc3ad89cd2276272c281850709a24a6c1f44051a276272c4e880510cc626fa028ca250a0e14244e4805100e224c401c80170132262c89d89cb13fa26e42f589bb02b601f44e88361038a35041b289c7083e0622028c9fd137217ac4dd815b00fa289489d89cb254e27444e48361035e14242838051126200e400b80991316036c7ca826504ce26fc079918480a326944e889c906c226e40d785030a0e00dc02886dd0dce433c1984051934a00dc4dd913b1396036c4c589010722355411c8050946b0cdc4e14a25939228d4498807112de27441b089fd137206bc51289db1316035428185072536380a512c93112de269482786e9144a1b7a51ac96f146a28960708a24946b272451a8077137a414c0f889c2946b141c281833113a227f44dc81af13920d8436f875b072244ec4e683610a0614144e584d1120a0fa2512d13b139528864df8a158cc627424fec9d113fa26fc89d8663139527f628185091e85277e4ef89d293df07246a0432d865a160c2ba80891fed277e019913b0066489c01989df205227bc81a8a1e93df40a401785830c52140c2ba85090a0e185419883b102f634aa4efd163006527162be85030aea14142a792190bed26be01991630066016c4d0c57d0b0623741ea49998dd601324cbc0d5247525ee0448141027a251c49684e912bf03ac0ab45ed8a0614142f6493d86aa444a2f6c5ed1b41249613b8ffc9247298c20f899e9203140c283833091ff165c31b8d8891fb29d48958a6091bb140c80548bb89d62982412c9a1104a106c20e8998904b293c210899c8ecf03ac77a47098142404a029c4f314dd00ce029897b0ece26bc0198111138900ce3848a47006604ec4af47098ece26bc019895f0e122094272908d138a04dc4cb47678e1220943b3803312be0504523476789c6292a019c033132e014c4bd92a70ecd00ce45d8a4100a625ec3848a45104a130c04c8d6f006600e449e91ff00e2013c377875f213628fc45ec36922d122ee384882509da292a3b3c9af117604c44e24709917627143b389af0e1204d40998a470786257a3b3c70911762714412805312f64a9c4af813b148e139c5254709948622ec4e28a45104a130c029897b14820d7c03a8709135e4a9c08b895f127a47fc86b90e28e1322ec4e2870900a6))) (q (ReplayFast.packedGroup 6 0x6268a28967024225748a186290a12141c30a8d2b0b31012e00385830c4e18a428185090a0e18540c48f27064a0e6c05583d90242450c6958487009625344b3895d0b33255412188911136005c24780551035012e314800703120c941cd83d90242189c2c184870c2a14242818f271a56450c019806b043217b40258a671302279451485978a1a412210cc13d1361012e28480070a063c9c019804b205e03342f6821912e240dc8758986843300cc18e85030432295451389e124ba412210cc08f083e08621ecc14f075f4aac4d2439b8a12140c7938033063a18540a786290226046c4b789b912a627041308339848601ac44a89c90bda4912192c007029e018c3138629228a02ac0898a348313189c30a80070096053c3148575031226f44e5896f00d201dc047895313920f048a2902f138e02ac081841f02361a6410c4189800e160c31386290226450c24380ab228a06241928965083e0ce2192c41700d601a45008a03019a107c4ff4189803a0c9419c806b00d228048178188867325644b0870320950c9631380070096007430d8335089a0624034894d011e259403b82198032007401985031f2e23a46f888ef11ca122c2cc86330d021d5c1cd4189940625d4502808f1be223bc24688e4800f06240378325075e40bc066800713fe263c501841f00660c742c185750766165c5024007875e0c9481780cd0432053c0318033063a140c28285ed07b2001c13292af1a4e262c4e589d1253a271c20f8338800f0f6410c818900ca053c03180070bd6349c4a9400787b20ebc2f68325205e033410c814f0032007400d80630066209469389cb13764a744e3830f083e0cf47c68753000e41c2412c3d90432053c0318d2713150f661d785ed064a08640a783d910fa20944df487d9e8e4abc2f68615205e03342ba906510fa287c453811f0d31209650a89ca87b33d1c95790251ad23d1c95785ed01e240bc83280cd10fa22bc31485030c2a268c4b6898d132220941ec48af915e27dc1338a1c915f0304818487d8c52185412f85030a0a22bc458887d135a40821d7c219031201bc0328071029e018c31486151392266c4b18a010bd627c46938a171e8e099c0ab80f112fe419412f89e3048221f2192c3af031201c40a789c901f2086419243af80c608647c083ae91b703e4192482580660c7428689d72032099c4c643af831201bc032814f12a626f41e183c1029e17b42f5929d13a2271c4c58033063a186c31385030a0a273c228842106732464832903284330624037806500e2053c019831d0b0615d42828219075e0ce427780cd09c2262c4a989bd138e27344e785ed0bd610841cc929d0766236a19cc071029e0ce21d7c3390c36189c27784e112a60f042284339939213c453042198c36189c10c818900de01940a7803306720ebc495892d122a262c27488250b2e267a496c0330a0a272c4b28a0309d217b42f5882514c627cc1cc88da925700cc18e89298b0615d41d94915898601bc032814f00320074019891512a626f44e385ed0bd60c3c20f929d067a1cc43b1845a922b00cc27484f3104a165c53743af867206240388033063a160c2ba83af1336293452c841f0066296c2cbc39911950ce60c4806500e2141428380cd2176266c4b18a5914be0f3419c8a5c8313062449f8597122a053c498892909e2252a494c947125a186c31385050a0e250c225841d217640c44a44915829e24c427489148e0740bc0664597831224fc2cb89470e06033448a4703831224fc2cb89470e0624b248ac3cd128201ac4944703829e24c4019831d0b0615d430a8703125e04541d989450d321d2668581f48e0704f41e689288b2f062449f892d029e24c4031861b0c4e125c2cb8f810895165e30d86290c4214142838615217638d44a4836912860ce620e9030831324b430d8627066a0624495808f0b2e125c2288749122a0ce40a1892886731084019830f029e24c400c801d00c63fd419c875512761c0c0fe80c3126a099c6938938922b04fc49747498986125c0a789310c3615f42c186270e9213c435b84811213230441a4749884200cc1878019003a250c22d8fb70ec5165e0c48033061e24b40a789310032251c2cb89290e92250403b89370bd624d448a8909098613944a289430726107c8044915925624b4314861501ee419449c8f471266097c12090469213053c19289308e93251c2cb83c31251165e4a3814f1262018c0358069128224dc27481570bda252407b80f91272198c4a14189925a053c49881890842107c4a3894309ca053c49880f1064b018c0ab418980660c3c4968189128201ac49492a7125e0c9409f8946864b053c49880f10032018c0198945220638744a14189829e24c40c48929022225ec4974189829e24c44968063254e24bc078813f21a2251a0a7c06d00ce053c81f8929031224b41e18139128d0626036814f00ce24a44ed806d029e24bc0a7806d00ce24a481f83c3026a251a0a7c075029e165c0c4806325a228e20a7c067064a1d242cb85090a063c9c4aa857d0b060f6c0a7908b064a14242cb85031e4e019c4aa8749029e258401985ed12d6143400e80630c521854484891512ae06e4492803112b603a41ec894c922b00cc187850d12d24212484c3ef07e2019c19289650b2e17b44b5870709a6259a0a7c06712c2) (q (ReplayFast.packedGroup 6 0x2aca13ec42f04f90f661d783d9026204d455b43af95760f641d74abb95762cac0a18b88809b4a3c0264a9d81be1b82549ccb1196e2a741c98a92996f0e541cb8cb69a1f2b6c5c9813d16a532c66588a970732333a683c1ad0362303a002c3590009341625b909e99e703fc6c98d1b1d6a33ca673c2f51b99321e27c84f518ab03dc04490ac8c4b18a4312424d828a0932626c39306b201c41f1875b0eb21d1c3738d392131306600580608a37146c5f34b819f3a3fb2561c1451d4d290e7da81bd148510966e8830701ae039421243d982660f6255ecabd170204dc596491d817a2e1c09881371585245e03e80309223244c4888917094e24725f9c1bd00612eb6217828e82c7058c0bf43f58812209a1f7c3f507de00c2488c4a912212d86286882c966f2e4c5d285cf1759244e25184a1093a244a562cb37026e2b1233ec1fb07761632238c5610c0219f42384af5845205ea555cf751e052a2e6928e82950b2df43e18c8e9503088416c82b88f57087c337840901821eac3928eee8eef18cc3bb877b0a22199c0b4829504b5175e2ca83df0bad29d634a86970c323c3a525c02d1d5d29265f3874d0a8e494a523cd651a0a3c0a522c6610cbe33b2521ca3d04b608a40cb4a41811e417a4e0c065209d255e03890ae8d3b191424d869c846b0b4c7cc8629046a1b6216ec2dd12ad12e62058d070972283c4e0460f86fa16bc70a860f0fb528fe85983951f151a8e24d8a270d421a8c3b98ef2947b089412d4a3981ea118a51ac1bf04b5289e24d87dd1df50aee30682ba944b460c8058946944315cc35b4a1f9c4e414c90a4a1786fa242c2478d5a942b159430188ac940f0b6c50345d9836e478201ec03d00b1064e2e18f1b06963b8c0c981bd141e188c718838b1d320f6c1ba807f008638e42ec85a52191283e7718f1b037a064c1a5865f0b864af422384a5018e03bc6c68dd507b5281e2c9868713ff1f343e287d10e36346c90049fd874a0154193498585c626124fdc09d22f9024e04980b093e727cc43e8c55072a313a43ec39910f927ce5428a8307262a024f8c5bb23e126168ab898493d719d492449e585c6096a4f1c6270c3a188c30b926293c3057c7938ecd0b3a449249cc0f712710006036800093bf03c46b449d789364a4a4b7c64b2259042e2c4896e808f011c0854499891612624e7c6791b6d270e2848dac938312e45b046898c661a224ddc1451a59013e06a804e93730d4485f49ad80fa27ea4d3c1a321c126962069266931b05147564985828a3a824bec1451f5525ee0a28fbc84b7051412d4261828a098212ec14504b91bb60a286ec8c27184c30a86170c2209522fdc1450bf525d60a28e6692e7172c8da4971835641024b7c57b1cdd25b68148d3a92d319747f54965828a339a4b1c1451a55091611082448f1718cc3c54961a3ba31124aec63322a9256e32291508093160c02448af86ee071c6f0404f811e02ba002c3950dbe1ba40278005115d0ab60a282ac92b309dc730405180ea01424abc6d31a0608847d28563057125565bc813d15e9254e0998ab48f1336943c48fb092a3023c06a8f968b47168c7b5494f81ca038c334494d89a22fca4a3c3eb1c9a0f4c83d8f7e8217075c08549439b52388c0e383ed0b7a0dfc1e890ff06d622d213ec27d0c5924fe0509196879f0f3c1e5858c84bf051412f493b886a3aea49ccf2502ad24de0a2893584e60aba499c07b1a4d24c6076906b1eba032406784451f3915262a48e18925f2a2c54f8663153124b61878351064524ae18790a48f5b019436d477f854602d2389c0f5227917061db85de89b300a4013855685330dcc38942698ef61c9c32582990f5a09a429b85c089330f7c3d384991b261dfc26c46258c4a36046cc491997c20c0c63e422b828a08ac1304915822a03ac05080c90ece3fd402090fb1a16043a1c2c00f070a499480f83b2915f0e541ac8e74914f32dc2868c1891470df42458dc290fb0e5c6264825828a34423abc2211e891d4e36988ac8e07074c1768c868d1319148a9468189da11a22dac37f076515be2c98686857f370c2b782be8b33166c34443d9828204f45a343af95a204fc555439b970a3c445a0433989423fa2192c6331a1d08663308145044a16d20c4c65b1bed006625f8fe0800f053c01986270c52140c2848615000e00644c5811d022604844b680ab132645144a780690312263c4d18f27131a34ac2cb4189803201ac034899b0bda263a00cc007029e018c00c811d031208644e4806b12a64b444e14219829e001c00c811d0312045c4d292ab0a12140c7938033063a04742f692450c52045c2c2812305a627042ba86150d3214142f5914507824a7405b881711460b744934189800e006408b814f023a18a42c2812305a615d430a8699137a01a44a99145016e2704025c7f710660b744074019800e053c00c801d0066012c089811b12de023c05886f30e6206244de806900ee254c4e483c10786271c85189ce8313053c4e0896f00660c7431485030a12185479383251372098419c89528097001c0a786270c5202ac8a283af0c4e18a4055804b000e160c8a18487031201ac10c84ef073604f44da439b80660c740fa88e71add06263138583090e00cc8a191450032140c284894d12ce254404781891e4e256482584ef03ea0e447cb813f13bd) (ReplayFast.packedGroup 6 0x2dc412b8ac7026e2cea1d4c5cd0a0a140c7e688fc84af04cc0988ab884a72acc5c9421d966a24744a98b86809334cc5e04045809203d43408c01009203d42e385cd008a026c08c821d200a0f4c1e880411cca0e246ca810e843b31cc25b86d0808b3004639804904ea03d42e385cd18f61b445f5900508ce130c278821d1c9a0f4c1e88e7d06ee0dbc79c80450af204ac17582571f1e24143d6825280930124276844e8093300463983a918f6171c33a85cd0da22fac278821d0a422cb437880411cca338c59c89170d5607f40fd85331c5a2af4024453386fe39346ff8e4921d214cc69e40498de201047328b2d0cea38b4175910704be01248dc8c7f02ea16a2024c5c7251a01240548dff0ab1245e6718b2d0b8e1c746e78e49021e0f44008858b03363e6a378c5c70cea400c1eb8e2516de15e42c186571c5a161e55e920c8a4330042e68c7b07522fac10e8c730da213c484185c70cea3fcc59c85871cca3b741788d9503a63e6c59986110cae2fd40cd811b002a31ac53b832b0a421bc44828be28b0f31ec60085cd075231cc36884f116de1c7432b8edd058a39947128e2c8ab319d43168d2f122d0ea62e68c73075213b436843a9980231ec1d480ef01963aec6718c19200d0ea66008c7b0b8e19d42e68cc509e22fac10e83a906ee42e45fa88b50ab21c7465b919118d616944b990528753334c60085cd198a2fac10e84f118f6171c33a858706fe46446358c1100aa414c5828c490f5a2cf489b844103fa16941d491c1120a34ac3784587998a13c42b58c01198a13c463d858699a730042e68cc517d608742788c7b0b8e19d47f98d97218232dc8c8905318d532de2b5822e808b365c2e38ff3196e0184355800f001a01140cb8dff21d20f422c3c5c70cea0f5c2bc85830b0d331663985cd0da132de35f861b0cea365c91f857b1c7131ee25b844e967b2cf45da47ed8fda1fc424685b48d030dcc3404c738d86113a635c3b51f260dfc1b7896d06220f4255ec14505d508be55e83ae83b70bd40ed822f25092bd62ba85830755096612e8af504b1312631486272089311e883825c916314ec40b890d0c8222c2609c0992055304622784e301f62ce48028b0507a52fae0178bea969346cc5a44c01805200942334bf586ee155c5f5c02b08cd2e465f5821a967303ec8ac90c0966b247459a421b84363c042334b2d871a2ea24b0c96118ed0e6e829839a8f5b1eb459c85cf165a04e40988b9097d707b40f891c116dd2e8e5d183b4922f141c2c18bde838f071c48b4b49a2ba0bd257fd02702b529f6140819a84a7301453e8bf51802094c5f548df8a7a14ec46f4aa595fe2a92599c71d0b92338c9304b1da20e097a446cc4706062f72445cd8d07a922264468889091a222a58cc2ef1e192c4e14d87f2960f08243f04ad5986e2e340a08ad484872f5c620830318e508f611e8243163a0904609423d848608fc11e8b1295fb164c7f18afc924f14ec29e8926924703744914afd8c7222b2121cc111632090c6354a79801a2cca129cb49072e094a490c151124129de53b8a78954b2a9457e80d9160d2f8e624830318f52f7e1a69296976736341e842538842094a53bc07314ed29e653b807700de29e25d4c00f23412dee164862c96732ce4098813516f52ce659c813917512e8e1b9840496df0f4c1b48b0a968749144164b3d97be173c5eb4b338022043a582cce320a51eb65828131026a2dba378c6f10f592aa609d8aa88de32f8c5d986f116852c2e2e383d707a60e1c1a64b05974604e45994abd960a2af23d6c7ad16152cb6596813516a12cbe0988139173d2c3e5ae8135165d2c161818aae95ff037457f416382c605fc284862c8f5b2c142e78b0e8de30f7465b85cf16790a26179828880bb1eb4378805c96872f8c4cb8b42971f01ec4af4b4f971e04f45a74cbb9dea2e4a59fcbc115b604dc5a94ab3978204c45a94aa395de2f8409b8b6a95432a845514aa581be037406a8b3e95432a94099813115412a9657e813d15490e6e1cd8ab2976f2f0461f82ff18751106220910d05e92a0e5418cd306ae32ea541c36106a6331253bca7700da01d45414a7794ee01c45db4bbf88de124a5b8cb8b15a604f45a54b3d976e2efc59e8361132d2b6609b813915b12bc6578813716e12bfe07180d715fd2c0631183c4957b0f6455e49218a762482553cb01154d2b265648b3d02862ef26bdc15302aa00c26b2c4d518ad356e09f8c648b6b08243f54587807a049a202c5b5080915de2bb858707611f9610487e495f7081c57d4ba5973604f45714b03974a2fdc0988b7095f738bc18082fd17952a8e5518b03026e2bea0c3c159030d34ee1b280309a730ba43684d2d8356380a695c07300ee2fd2694c7b91d75030e04780c295f32dfc09b8af8809b00d40264b01826e2c02692c5090aea18a4766825e9a2307f47da4cb7961e265c5a4446381f2118a658c3931eb130e61ac90cc947f0d6451f4c29806e28fe1878a3e984f1ac4365427d84fa032260fc2fd17a530766aa814504f92e265c48c1d036606946134c1d971230740d48c389713069c0da81b1183d2cae61481a518752aee01a8a3e85230a4402c4ab78b1a11f4906492d9ef224b20dcc1b9032d136e11691ee853f3df426d426b853e09ac06d866895672cc45c2813715810e6e1cd81330262))))) (q (q (q (ReplayFast.packedGroup 6 0x1240538033063a2bd40a6d22d167229ba053c04900660c740b185cd06e6029c09089292211029e91680330a0614142e68a0b14de274c90881b3029e1c1c49384c9029a124453990950862295a02ac701153e4a2a024c055086a03bc05381631d7244a4235852100922ac41b784c9045e046c1da8a93119d029e02a80ef20b9015675c8055043a029c0b1912901f61d249114055843a029c02a81631a1614ca10ec0a700aa058c2e68e712386058c1748e5f043a046c79c8af0843b39c490280ab9526206a053ceb90b9a058c05380ab00aa44a48e180f501f61694932821d0236095c5109053085610c41e589cf164e0eac1758f51163908762d28f66815739c48e140a780aa058c053816300923dfc1da8f930aee0dbc23580f5024e342c7b38ee312da169449084411751029e08d86f080ab17341b98faf00aa292c235405586e641342e680a704fa169402a811b080a0dcc0b1909708d62e8c01580fb19f6361405583c31cca07e458084a4814f015408d840506e6058c2e6909708d6342c01580fb043a2e8c2d28349014e0b8c0c088a6814f29e494682eb02f6029c12f43499f42390210ec37308d603ec0b18d0b080a0e8c05583c31f422bea055cddf1a16275455182c505ee0be433085cb0b0d0156202837302c61734093901d073e0e9c02a83871a1608744e78973028a11ac1ab80fb238616a4883825f02ea38c40558348843b414c10e87ed167d0d5e0b185cd06e6049c6858055074e0e7c80e8405072211ac06980fb1442094c21883c310ce30245508b71139e0d5c0d98a83250510161b981630b9a0b9c73885a704fa425c75c8d0b1dc6156408d8ba9065e10122acca2107861562220c2c5195509f62a78ee1037a3612117c049166e1bc409a84351561058e11786270a06186c2e68d390c2a18840b18e5f212e3e04019831d0a0a153c5a18921226508be6858eb90b9a1b3c3a890970b9a1b3c32c86751a721ac43578b030da2397c4fd82e70d1a4834093803d04fa08bc33a8b0506fe110213ec6590cea03bc7ce827c967344fc0fa400580e200121c2c05507090c96323832492d3283c4b442299b7a08a2596ce4b1a510f6607e83d892570d444954aff95fe2cb259ac4b7237d030e06a80c29633196c58c4b2787024942185c5bd06150a662768298934b03ac6b44387870e2692372c6330dc917ee32385fa857f127415f4b1b8cee31fa55ac13902762ad257dcc0319ba04e45bc4867886210d457d821c90cb219c436848d10c92bee3f68bc116362bea55ccb271572323a48cc91918952cce4a88c50965b160c2be83d696071a2c3684adf96b62b7c0a18c8a95f72e4c58b8c531eb23142578c049166e04cc7ff4ab98482306a4ecc07113b12ac66688f7118c92a6e2c581671b192a465488ccd15360e5465a4a95983e2f1a446c88d18f12a465588a9107262a52558c397073232ba0ffc5730af607fa547c2cd1d020a2a340c2090fd1147608484c084533ed40cf822904b50e2e0df81f084b30e4c1cb8a8e8437164441641f184b20602022c5cd008a31ec74a821b01ea09d467f909f0b8e18442278c0117ea448c2338b6f06de37fc2bc838b00c207c428e926d02221a0459b4a2194422e2c5a5813f180d288657d8131026a2df248bca7f07322fa2458c6950d2e18445104681920a338409f8b7e8b530ddc7fd854e88d32bc463043a9922e300a10dc04518f616a4596804518f622c410d83a901062cb40228c7b1d2a17342e3846909f60dcc79c8de900b111a62348680953f04ec09c8ab887530ea4847821b1e7231ec022821b165a2ab4558804518f62cb458143a9808a31ec10d8b2d1d2a173427d8f851f061bc454f8b0502360ea2558c11b15621c02596cb2d043602047c080f918f640144a346819d2a1a0484f4b2d843631ec02280811f0213bc74a8f3916dd2ca617e8c909647046c3bc4ad380d601dc56d43a9a1821de210dc21b008a31ec1d488b19d7e113a380cb4b180e050c56943a98752011463d8e950b9a427c3408beb22f51a063808b6e875317341d484690436011463d8e9508a633fc84f865b17ea49c40978127058a22c43408e71159314f441648b191621a066488e3d18cd19f633e8e3888d30dcc23445a99eee3aea1d4c045043631ec27d844e8437011463d8e950b9a42745fa83a904362e4472343a981f2300423390050b9a011463d8e9517ea2fac75b909d0cea0ea42d4909f0b8e2dbc0c48dff1d7643042bc838b071238e46d581fd17121a04541c08d011e02440878b3a8d031a042d48a8315922b66037807118ad2b264cb8a9d16bd2ab65648ad9155a2d421abc35d06ae32b258dc0dd01c62c6a581c3af07b22bee59d813917552be67058f2095e330345b08c4e8e871d0c5ea4ac78e6e1bf255ec6b516f52a7e0248af9167e173c54f48a79f4220b44538cde956744e420a4a9f95e22fda54bc165032d29de1bf911892ab25546334989a55626224b9c2eb02511fb62e687ec92ab30842938c5292a7099c63e491d9a32432c05d49178602328a47ec2ff1919211e24588468f5b25545d3477995f62eda378c049166e04c458182530b9e2dfa2acc55916e11a065438a9f0b9e2a5a2d4c5a9162d125603a90df07261de424a4469949611a22d4cb290b9e2c8a2acc9211c6d14ce0fa8521999e318c2e78cde84af) (q (ReplayFast.packedGroup 6 0x28b2518d211120b140c282890514612b164c9825c94c304ec4b54a318a0614144294a2f9aa6299a50ec39314c11436281850d112927de5158a1b05fa28122cbc0330c52140c2848f27023a258c4f3859713052776281882c8a1b00cc4ee850d145d27b64fb81b5035227b24fbca1d034e27da516c04b146126f6019831d0a0629b47ef882c86a300cc1a88359149925de06e80e312ed134e53684d314cd264e019831d0aea14240e08ecc9317053c4e48077137916162c2862905a6355402589ab132604fc51641998332262a55ac03306b20d6c52c49cba0ae418a267ca6b14b6133c4e649bf8386096a4c5c9cb01b6262a4c8c59f1fb5178e2f189bf01b2262a2f1c0d701c626422edc5db0bc52ac62bd8165032d23c64788b2a8f4b1e94923433b86a60cec74683e695532f0c1338bae92a730bc4a98b6a9547328c64f84d1193101260248044954319841474a9f8c8a3f1c3344a958b4e468a2a4ccdb1895065e2a48196950715ec7064a79962a30cc1208c0a8a9315240cf4a738a5e47ca534c4d30ad9247e07380df163d21c64388209123d14661518b12885b10dc21644d98a3214bc26c4a5787c60d7c1ac83611965064e28281928ca319446f38d8e90eb14ec29e887490ff0a6c43f4a0b8c8a0a8c1108fd11ee527ee00a834c91030a8c14d88808cbf0fbc5d942c18cbe479c160909093ab300427b49d38b3e1b1c348496f9efe0ed46768e4c8cd718c411186410cd6358c20c872512dd271620e841b16d90c2e8e58ced061509a610f826892eb1dcc3e78ef692db327c5b2841d194925361b090d492833884416493783a60852493c6310812285a490c5790afe17c2489c58b247d1c063808bdc8ca71e4c5c245a98b52131432948f1834e06c4610416182c21bb2034c1b100d22a7228cc36b0a322fca124ca4b1f5907c60f882490301231e0d881b318dd22e622a888e8a9715342a58030914f0584793486786da3a5a428c36d2301213e69b90e8908f01dc0d88e02907f022469346538ca6317a410c37117e52056112825c8e031c043f6cb2f16611e4e09f8b408e57229c5e6470182622da2378c53d12e91b361998331005e41ba329cc5b09a62ef22d4cc5f18b213345dd45599bda211c41044c7811e459a23ec1451f750ffe0428e2a87ab115443143a786da0d9c18d43478c623b921a0c57b040109563228fa70ccd040e081915704aa0d0408186150aea1a642ac4341820618542ba8699068200cc18e92b9020618542ba869904aa07d42d443418d9a075212ad13f020507565378a6909a6274a081c82b06820d1c0ea81030682167c34b8db1158619cc30b8611122613040a8838317f617742f785e9177a30141d38a9503660d8c49b82af1e4a2d1c87d8e3902c62b44080806904aa265c5864383898e1bc21a0cea502070d04081834789821b3c12b410787fe1c02081c1d50682041c2d3857b0ae619cc6d886cf0c2e05141cd810311e5041e36786968207292c083810301760a4409743418682130448981511efa2fea1a0c34711e207546d8861711e6167c31e867302a2128422a8bfb068211f42de83ed242a4ae4882805720160f5408581fb17b10d1e0ea863d0ce605441a383830b7a0fb490a92b9220a015c80583d5021607ec5ed8bd909a22f5a1a3c1d50ce618f42cf8db10c2e23cc0a884a31efa0d065e78bfb17b211f417c85bd03d236e40e890111772403c17e831b178a0ef41a38341212617d20eac82b0f263a940ea86cd0b0e172e41982db101d161e2c38ca28737219c74842578b9624820eac7931d4a194c40a81d50fda194c3c9825710a24794917872a84af194c42741d58ca6205432987ed0f26213c42884970e5603f4095812904ea0e6c0ea8f390d96095a3f6c653243d1c0664d8bd1099a3282329c6530d963912378c6f1124e13342678cc68de32fe45ff84cb17e1194e3c98ea50ca5131e26387008ca720fc3f643ff8de2194a1fdc3ff07f600c241fc6cb0b0e219c1f683f7077a0544716827517fa2d2c5f6841f107e231c24888b88e9317743a4439b85f20e6a493cccd09ae3352490cc0319ae133466e48a7a3120bf45da486799962ff42688bf68fdb1b2c2e547018fda25345fd45cb8b961c02263c4c50992131c5f747ed89a613546644577922215da3c9cfa1122213043658cdc8e93179401ec08500791c1e24688288e03301c2698cd88de313142648bce8ca72f4c2698c9c8b9713142648bfc8b531b2c6018cd7099a15da2c3cc9f09a62f522bbc4c119b9156690f86cb1222130465244318bba10c22a8c5790afe17da0f5c5bd07da07ac711453380660e641c989408a4315f42ba89c50be111c6322822124f633d2220c6d10ca510c62f2858c85230214148442b86ee0dcc2fa44058b7a0f6a1ecc37706e617e21e5c2dd0e76344a1d7c63511350eae2d98de283d707ac1ea43a782a22f72109cd8d07ad0846108821300610e8e34384710d090e7e2d0914c86af268c09c8a7084fb09f41d843498f262e7a024c0490b9a154484b8dbf08d509f61c091ce83e73af40f98bf7099233420f9c4c709aa301a0f4c1e903e6163213dcacf156a2ddc09b8af284bf0504566424d95de2dac09e8ba0846f2d3c56b422f861e0d4419e421d849a08da0fbc27b03ee2a5a0b1c3d9075e2b1409c8aa8814f0dfc94b404982c6) (ReplayFast.packedGroup 6 0x2cc95c89048073001c282850301660a4c01c81238296122c89f88f50a7223da01cc0b3007200cc00385050a060a4c81189cd14c6133453583bd14a20c3c072814f03aa0d7418e89050bde28140d980230e960c8c7ef8993202d02ce01c800713a2134c415403980660c7428185050a9e4ae4003803904c6053201cc007204620aa003c5030a0a1854003922d13a61b0c2a788350072139c276890513a229c45308a710b06189c240861b088e230201cc007245a18544e9803909c6241428285030a9e15f42c189d107a222f41ab403980660c7457a8007245a1b0c41a85050a0618544e9854f0cf6130c27b849715ae24144e88a6714be03941c9849511aa234431982a51e6d001e003803907e613b45184009826e4842003c039098600cc18e857d0aea141428380b30012410c09190271c920da445e845f000e2bfc0ad89d1139224141c983e30bea4194108875b00fa0cb436f8dd30bc5056e019831d15ea2bfc003857d0aea0d5c48285cd0bea4194108807d24e60cb46e985330bc6375c52e8139133504de282850311be238429c88e28247160c2be83d1001215f42ba803909c617c45184009816600cc01c84c30afa160c28185750a0a48a42a783770bee262c2e69093116a138c0d0800913920d6419d875b0dbe178c45e83d0801300e42be85050a06153c2ba92290bee1b1441a80b300660c7457a845300120cd457f8f390a66140c28288d111a616cc192400980720ddc45a81a1005615f428285030a9e15d491485f70d8a20d4271909301660d44313861b08ce11444fc8033063a2bd430d86270a06141400481231aaa14cc4c288d711a2234c45b86470c6245241d54009931600cc4bb92b100461b84491874b001226a418f87090a6502ce01c89cd016629ac81e88bd0272267a059c4e314dd00e61fc83f301662bbc1fc86c5106a00cc18e8af509ee00e4310802d06d604dc0cc833500660c7457a815b029614cc1c98117136223a4098899a82b700cc18e8af50a0a1e7452f41378aea15f427b862106d617d4019831d15ea0f340ad8137033327444e483930295056e31083cd005a110c77a8f35159e049a09bc033063a2bd409b814b07263caa0a5c5030a0a299209bc9a3026e25aa01cc4f700660c7457a80b315de0fe436285cd098615f428185750072056c2fa9065029627444e49033072623420a5c14f00660c742618aef07f2173436280b309ee00e40ad83790aea15f42fa8ab50c36189c0cc80e91aaa0844832898523ae381c13a841705f2052c6a98a3a8333053c019831d06f22ad430d86270332113452b903111ca093c4ce813113650cee1c983e8849f26242f5807d24d227b46fc89011499056e55a80330a06141482c898b0e8a262c29b8ab5106a093c072815b04ea105c19e415ba27e056a127ca0306020c0c514824f1431056e313861b089a066455a883502b600cc18e8af50a0614143b1415b906a262c19e898b092e00cc18e8af5106a140c3d7830f1196240419d898f0c9a38ea01cc033063a2bd405985030a0a00e40ad89d113920e4c532415b807215d42be83f90bea02cc27b888b0066186c313844d02b629644c08a4f133a0e4c4a8415ba27e125c019831d15ea140c2b5815b066e28dc46589948ad715ac4c44039956a02cc1fc85cd15de130c01985030a0a41644c580390e8b271c4e4892b07261d143ac83e880732bbc05983f909ee1b1444580388ec7296450183930602235c46888ff11a50cf6019845b1aa61d8c39887af061e440c19e8a010c9b0694326488b8afa142449280a113b6222a492c033063a2bd40938f3902b500e629b89cb00660c7457a913f092e20d430d86270a061134322803901fa44040ad86a100b64a343ee808d0e0a051c3d788cb14b226041c98f969197107c46547af80660c7457a8505149a1e763d7839311a500e60938c4900722622059c3f907e62734019831d15ea13dc0598621005a1e74578899f11d3026487b479d939a1e741e68967026e267c05090f68c43186c31486210a0a18542598e348167273453180e500660d6c0a78aef07f20c742be857514a202cc47480e916ea35541328239124a29b42fa8379042241948eb89e720e627d2492c14f0a06141482c8a050606286c81d892513ce45fc4fa48e9933e04c44da88e5a54e056a465c131119623a44778eb311c902ce0198a51061e296c18e8af514c60d6c261898301661e744ed870912ce2aec4a2479d939a26d42b5813312cd02ce531803306b6267c0598585811e37c21fccaef098600cc30d86270a0614142a78acd0f3a139c1fc80cd082e112c074890507de274453381a1029e0d6c0728a2e87f32bbc3ce84e715ae2b34019831d0b06140c2ba850715e60fe44738117024635bc05b858495e71414281854f120a1eda52bc033063a410c4e88a5f14aa053c1c9830f063e1d143ac8a56959b1414281854f15de130c01989cb15ae2b344828a670f3a139c5388a6114aa1edc187841b07224022530c3c114c11ede53885830c4e1204533861b088e295420d88cb11ca123c477479d8a0a140c2a78ad7120a00cc18e8af509ee297c1c988d711aa1e743db4af1826204dc4da92a712cd2bbe27e83f314612b5e28285030a9e2b464828a6c959f002c8cd424f8392093a562c6290a061424562817e959b24144e84a2d84ba))) (q (ReplayFast.packedGroup 6 0x1f9a238ccf1201911467328054889b492c02a4005800a176a223c00523f110b6002842c83e300140f8443d800a429a0f5c00503d500f6002803c88630014218442b800a11f21fcc0050e9107a600281e885230014148421d800a08721f4c00521510f96002867c879f001460e43c5800a2ada1d9c00517010ebe0028930875700142e043a1800a0e821cec005079d0de600289ce86bb00149514357800a27aa10cc00504310d460028d44869f001436c4349800a481a19ec00522150cb60029104864b00147b24323800a0f12136c00504d90c8600285de863f00147ce427f800a09fa187c0051dcd0a960028f9e853300144bd4293800a38e204ec005013909ae0028d5084c7001421e425f800a2f22127c0050b1908d6002862c84270b6c54542118b8e084a102c0050cea2af20eacf1d1cb506e613280c108c22d1a0d7c5ad24b5066e29e8df483330a6c40241378e0204dc3f68652832f065c0cc825f1709066609a813b1581065e1a48bdc82ff0a8c43f417d8372065a0adc2d91415053e22985a8829b130c2ac414ba4ee2ac209bc1350f25048e16c8470819b16c46ae40b38c620eba029c39d10a100e6325826a806719543d540098cf208d2003c0dd0efd00160038033063a160c2ba86150012001401c80f900a603340598699228604541d990971d8211ac09190dd08060d3c52f894914aa30a44db40b3800e00e407c800920ba02ca066c039000a00240038033063a15d430a80cd15ea02cc34c922d22861b3c299804911a90336003803901f2002482e40b3a27e00140048033063a2bd40fa4053800e00e407c8009225100e60028009000e00cc18e85830a0615d42848053007203340598137245a3dac8a185ef02fe0ecc091882b14ce27a4504894906b6116403781ab249d04de0668005227e0024019831d257207d2059c005001200cc18e8af5024602ca066c009000e00cc18e85830aea241405980cd22860ecc12440cd9462002436840b380a600e453380050012297c268882a80a744fc0028009000e00cc18e820480731414281854f000a001c0a48033063a160c2ba861500721a649168f6b05ce450c92382d704c60ecc2998835110e282c45b4039800a44fc004800700660c7431485030a1207d457a892911563ba4090896312f2224c44d848d1121001600480050072001c07c857d0aea11ac6b4842a807348c4568400580720024003800514da014c08f89df026e40ec4fb405380120014536803314c60d6c4c18ad70296014c4a2839514b629bc2f78a05134201bc4cb899f000e03ac0048fac80a7001c0908ac51379012e0758fac800b298c00380330a0614142a785cd000a047c088811d136a251401b805314b60e5403890b30dde1d7c02540538bda3ba44fb40058a6e298c01985030aea14144c180e100a62514537826320b2296c5028395000a23440be81ab1ed637d446b4053800e048453785050a0641644fb91d31a4e001a025c03306b60f9201cc033063a4ae456b4009800e00cc2be8575009600e4004803900a602cc02580070066053c0a540b38a6e001c0a986290a061414284811d024224148e68f2712c636d44bc88970a722252029c0390066014c05989490732012c40d40b3807200cc0298a6706b6012c2618007228604744c3814d11f20e4c20b8a5f019a13a43db40538072012c89f80070a06141430a854f13a602cc0ad8199023e04448ab8052833300e430a85050a06153c4e980b3029a056e0038033029f0e6429984f312950536025861b0c4e18a4281850511a6234446b86470c66398c4438965130a0a5445b84730ccd02ce01c804b000e44fc30a85050a06153c4e980330c520474089812122ae014c1c980b309e63ba451640b3800e044c08e85050986141c55a8a5912fe26c483684172176293420d88bb14b9014e45b88d7119a0b6c07f89aa807302cc0258007007229b456b91cd029a014c4a2414d800e04842cb8a2a807300cc531835b0986140c282854f0072173452d814d128a0e5403883e90eb61d643a386e70f350536282803314c60d6c00384c30a0e04740898983136a02446f884172176294420d8a6b09d629ba025c00700660c7457a84f307fa28c2004c4f109de012c2f88a1d001102ce00384f114dd014e003803302960e540298a5a80971414281854f000e13c427783770a4100e60298007800e00cc18e85030aea142401c80b315ea0dcc826804b1d8211ac8f58ecd01f62744692903314a62252025c0b300660c74473803915ea0dcc4948391000e15d42848615029a3b0423585371d9a03ec0778d251892440408d869912f2012c286414d80663b0423591eb01de261c4d1813912a229c48138a54816702cc003814d0247140c2828123052505360598039000e113c76091eb13a2053452f837308d6342c07d81f5245a0a6480d414d80660e4c26a88ce826f00cc18e8fdf13b902ce4e6814f0072001c01985030a0a113c84b8ec1082e47ac5368293016600c486e837314a2296c267830f2542267c06b8137006629b41ae831d072a26e44a287310db606cc0d789af140a27844f34137806629b44e6814f063a15d42848ecd00660d7418e8fdf13ce0c840d78e72816700cc8f58a6d06ba141428480d301ea03ec07789831436267c04781b51ca20994133819b13e900e6019831d0072) (q (ReplayFast.packedGroup 6 0x395c0d18c670dda303a00dcc21141a006c2a58ad303ba07fc1e689a7031a0e74607816112a9047e61d811f222a2e4c00680b5047e045461f417181762d4c2598766823f003461d811f150e198c63386f90e1a02ec5a980eb010206a40f883751bba2fcc0d081c31842303c12081711426142c62883a5224d07c60d480bb16a603ac61d84c30dfa1dac3318c670df2283462b835f08b6105c7f680cf1b5e23c46838281055a0a1c13541a99876047c543808101762d4c0758c6309861bf43b5866318ce1cdc3798711015a114c00e845b082e1d9c5c981a918ae13d456983cd20a6314c7f680cf02420774658801104ca205462891171042303c4d38c208353318c26184e918ca2efc1c88f3902822b6a08fc6630df21c3408f8c6701762d4c0008bc106ea03ac0448ddd17e6070c6108c0f04823c6208fc6fd0ed61be4375845318c602ec5a984c318ae13f41af839701d6116c4ab8417197502ee00684c30176047c63181a918ba07c458b8c5706be2e4c08e8a8715b200dc1cb90d883e3047c5c980950176315c26181a918ba13d41af8df1083e314c1e6813d15b506a608f8b9309ca356a08fc11f030f044458b411f98c602ec62b818715b60354047811e830f02ec62b84c302262a1c0888ad9162e0354047818718a60d4c631839707c647b4058418782260f240c38c5106ca02ec1d690b4830f02ec62b84c302262a1c6268c62823f038c087cf5321cd038e0898a86817713a463280bb02860f0456d40bb89d2319426184ef18ba314c1aa80bb162e037609f8111172502ee20e858480a331445068001178203c40288b5301322dd46a38d550856047c21f840d09ea312c1b68ddd21ea0cbc0bb8a3c80a300045e08111172604fc2598c64801b2f04000c10f150e038c0a4800d04a62cfc5a9813918ca0f0c62b805105da312c06e800118c60e5c70181a101e6026c7c880bb181e05140d18c2104e23cbc0fe819d08f6339c25f8ab3040900060008c6282f309c46884001801a2d4c58b8151021e2a1c0a48b3f027231941e18c5700a20bb41cb80010eb20f8a087c00d16a604e46328149167e312c1298a0d00f241ec8298117079a07ec58b8c531c560e441d08b3281c7052400682530ef2038c08d8a8681c700345a9813918ca052459f825301c61de408c8b17011e318c61d83c318ae014417680dd072e459c1508f4b07c5038e0a4800d167e2d4c09c8c6507863594631405186a60f34629400d81c6003462e8c65099a052427c882a801b05440718c5d001a105c2218c53021e0d5406e80511aa5043e03a806718ae0f0c56d4051801a10fc2228051172605e40878a0d0342061c61d88f1036a341c0af8c67055a09fc11a802d018a431c0d482c903ee0f1410e851703e106a60a48918830f043c50680ed075e25640a28c2103520ad46334179941a061a028c00d0886314c222843f021e28340998adb189643d461d817900a22c5c0c3cb7508563552028c13315b60374028826e82f330ec0d088f1036a341c0af8a7d03fa0a04633852d1cf5014602886f90546476a006c00d18ae0f0c0718c5d001a315c0c38275021e032c0768b1701a22b6c0338c4b050223c40bc418786aa0ef4629417998760374003cdaf0df2001a006c10f019603b406880e318ba03740a4835f001a003c00a818715b604cc5c98c4b050223c40bc418798ba135c03a80ed004a00ac06e814900c20f34672818714fa24620c3cc5319ca077462e835f005600b41328c2111e21b8c71d87150b9a06342ab8954801b312c0718c5d06be01d408780cb01da30ec13a80250056034413280dd02920a0461088f10dc636bc38a86f9001a2b6c0998b9302f32c8c03a86df0dd22a1c8738c62801b2c5c06e8187001a01045c98f5b23b6303c11c8178830f018400b81dd030d043e0718c5d029202845c9813315b60f0c62b84d709fa20aa071c0dd141a03bc071810f189630ec8469075086a24ec8358b93002202641428281085604cc58b88f115b60f0c1e68c5718a6014437c8f5b181e2fac0bc42ed80ea09be1e18c56821f312c07180ef18ca04ec09a8adb172602846c58ef51ebe10bc08790531a160bb4946410f98a6105c632813b15b604d45c9804102922a1c3bc8151058a043c2408c63077635d462b40e398961f0c5738435172604d463240dd941a039407180d701ba317461d8b53162e2dd404c827504f209bc309842f046914362868b588bdb04546ca43498b3e0d222f5c5c31b0a093c6be8a968bc7167c36086928bbf020c7ec45db885608945d6447b8b8e462c23d8e288b830c7c6b045b59bbe12dc02284f88b670b6c4ff88ac854f253c15383068b5316ec7f9459795f2159215dcd1b01fe0aec679458d85d2490a2c1c6450de24032281c0d10146140a2becd030da628522b8ca69060d13fe27f853d0ae115d629d8afc8ad710242538cf28ab309b4157455585462a7a2a5cad300e2414c54345338a6614e429e88788a6721d443b452187d615ec8d18fb300ae402c085450d883e10746404509991e2f2c09c8b5e88a31144510450796ca329409c8bd4851718641454505828a456a281cb751fca0972276d19d1e4e461412d44e78b3a152c2f844e38aaa17c2019c4ff0c7600ca269c2e31319133e2e18e991fc20d2c47d840f1b1912562da884488fb1f9441144738412) (ReplayFast.packedGroup 6 0x414c185425982fa3b742dd86bf130a16a433a9139065a089c0a281d903ae0b0c00b809d04b9090e0be8227028a19d4719832c83d72aa45a0417d821a1aac76c810d0d8a1964415844f07da1aac2d0858b07620e0c0898ed6821b0b8c1138e551c46043470085bb0cb205147678675233a367413186b903d6461429a8a43229d052e0e48eb113de04ba086c2271caa16ec35c85a1021a3e64169817d233a13b42c59185050a096c0df821507f63fe486285f0821b052c11381450b4216ec33a82cb021a093c1c081eb0cae34bc192841483d719d42dd85a10596093c1c0833d044e395435c85a1233a461412e825b013606fc00b821507f605d401484e2829716ec35c87850b4219d41bf81eb06ba0b8c33a832d03ae052c6d4836b1c46168412186571a7d090e11381450cea38d414284ec835f16b429d81af1fce17420fccfe320f106f62dd824e8323336460b8cc282e304ac6b9812e80fb1b0c74a4079a3322c3c09c81311731017e32e85c31b0a12e47718171037a0ddc0c88e4d08be0a1c1f78031084e386c744805f00f201ec03e90c105f6258417d888d0486096446c84a9103d06460c884a501de482a0c8cee3225210bc20786231b0a170c0b8802501f207e41e883d30af236340c8829283f3185c77184b903f23fbc2f485e10d2207d457d41f98c46185c7718d850b864714525837f0b4a0f6c12781f90bd50a1e0b88ee306ee36140de85c31c9a117c77083ef00620f441e98e890af2017c4b48fb50c2e148a0b8cee31b0a06f42e18f13141e05c4207845f0cbd03167718d85037a03141f784ce850b151c8e04085810a01620a7c14f18b2316c2648bb884ff0fac4b741e384120b6c2c986710b6207340f186830bfe180c2cb856500b61cbc3be878d0baa0dec6b541e3839a16c433887cd0f8a1c6c3be8d1b03c61754305805b07ba469213cc2db1bfa0c1430187530e7509de0a29107046909be7c290c084a7461c77c421d9c0a123c4ba4205896e47a20ffc48d01fe127439482bf0ee61f520fdc4a11b3d07de0a8920283e33a7c17b41c3836206d42e941a9825204b40408156834719cc2cf834e83273aac78a8659063d061e2e0843b1d7505c63e9819282c3028475540e389fa13ec12f90b881b324b4058405186020002008c2fd000100361af80e70dc50006028800d00022f0406c80111a1e037603d80f102ad03660068001178200440288d0f16a62e4c6258933187604fc6328b1701b22a1c09083cd20a630fc62981fd1482308437982670dfe447c8558c5c81b32c5c0008bc100222d4c0288b93027e3194687807b001a3e046318c5d222a1be41e186eb2162315a028cc6300022f040088b5300a231940a18adb01ba2c5c047800d189624cc61d8ff503fa308413380d911e207740898a8701621bcc37e86ff0e221cdc061818d082e108425084a70a4a314c2498ced078221f2028cc6300a2038c6298001178200445a9800d02222c5c0b08c5706a605c456d90ab18ba107c2688df082e3318c0008bc100222d4c0888b1702262a1c0b08c5701aa0144087416180022f040898a87022a30fc0888b1700a2038c629801116a600341e191bd107e2b6c62e8c3b00ca0d5420f8a41153a1bcc14e86ff0185014600080511781038e0008bc100a200045e080e318c600045e083cd15b6044458b8001178200445a980d5021e0ef462b411f81023e0205dc0f504ea2dd404c8d551a8e10bc215409595ce1de2031c36b14e614bc4fd405180222d4c04a808f030e2e4a00dcf4d0e9d00460088b1701d600345c78adb1896257c8728fad01023c8c62b8a871876037c0288b931b16318c14088f10036425c62e4051801a2e3c4af8adb01022a1c02886e9138101460088b17189600348728f231876037c37b8f4e8023004461d8a0d013203ac6258fed16ea351c08e83cf05022a1c62e8c6311e2039c028401b80ca006a028c0eb001a257c7d6806300f6315c56d801b9c12439a008c0990035003605d8b53001a004462e80e1162e02640738c3b003743d462540119896003405d8b531f46004413a87c3162e037c61d4011801a02ec5a98a0d087610bc11a81451aaa2c5c06f893518750036006801b18ba13bc27280bb16a6004421c8051172624541e9405181762d4c00d8c5d002210e4629842f08ba10ec20b84e518ca13bc62b8c630986283462581411f462b6c11a807b028a355458b8cb118a235d4543907b20fa43c2008c01b18ba139463284ef18ae02ec5a980ef18c6130c5068767172611bc0288b171fda033c00880a522be312c21e828104e605144788c3b0312047c11f8241187e303c09086ed150e319c1cb8ad91299047e44e84ab1141014605d827516a5006e05d8b5300362c5c13a801b162e00342298417023e130c0b0845b06b601420b0c11118c62e4c632846f09861d943b78493023a2a1c1cc8050823f02ec5a9801b162e00340888b9318c6130c13a84e9082e315c1af811d08b62a1c3b2839715b243b200dc00d023e114c05d8b530986006c63284f5190e319c1b18161082e41b45c98ae7189505866338363011202ec5a984c30ece2e4c836841b18a60d9c0768fed019e004c13c884e803702ec5a9811f01da130c50684e9075e315c1af817117264454048906d0de61bd420b87110f863fb4067801104ca09dc610801b0dc2)))) (q (q (ReplayFast.packedGroup 6 0x23408e8b9d1642024464f8069187e03ac06c8c9900d6198c5748ca706e2071a06cc4e9009501a6590801d00d201dc118408d993e001c0468a8d023a00d45ce8b21012207c463880e704e6325c1aa86e1036206b40728c3f182a32541c5850b01b109ce01a8b9d0122001c04081f118e2039c075831f0dc206840da8d35194d02360f88c71193e039c01a8b9d000e03ac1398c9708860c7c87b8275011a2c841de8c9905da0e5464a80e50dc109ce0f882cd006a09cc5ce42cd806a2e7401b81f118e2001c07581b1036a039461f8ca7059a288c64c4273993e31c449e86e9209d00d60f88c71000e1d9c8468111082e110c48f8c9702262a3448a8ae9006a0194139804b1946327c64c8aa3072e2372139cc9f06aa31c448f84c309d2354c64c80e5059907c60038a33075e18646498f230f8609cc57390e5096a07c2166ca3f1929001e19e82cd0692325c1b28c9f063e2f5419e824d04ea001a1b2c349192e42345ce8bd502660d761e68ae886932f541a4908d173a0d74638813320ea2ba4649800b135a0c0c000435d867a0b321a4c33d04ea327c1aa8bd5067a093400382cd8f86324a003cb21000e327a072cc71035a0b32003cbd518e20c0c61f80e5000e31c40d381ad185630540af908919250b361668c14867b0cf4259882a867b10d42c3431f86be0c461de8c98859b31c40d381b51856146c65342ad879a325a126c07500ce08c664c83c315d107be088813f173906fe1aa835b192e0c4464a409982be02641668c711a9e324a04cc2ad037e28cc04c809b013e08c40f781ed04990b3614a800b0026311c16642ed93b23d3a172c65d08cd059618883bf0a2a430c0b283b7049d09f6237882884ab2a9c58442418c8a18d4151822102b6291c4918246809f12d46a5401f835a09047b0804f003e1be400189988387122c13e40498c6a0bb2019c4a708f1002600482e5006605142cf8698806701244184009809220c4019883505ce070c32288290b560d240e9859f0ce620ac24d837b065a002440d80fd067a3a4a0e1c7e7006620d441482e70b5620ac24d8a270ee6070c3fb91fd0b6e0a8c2aa82551efa20b429b85391dc620ba0e1c62f0c0244848fb881a8067012441482e710621b0492b8d230fee201441680331bbe209a024c04923fa20b2024c1c3106a012441586c3063e0b9c3cb431f8d860bf62e6831e8093070c41a836500920bf41ae88050fee11cc81c87e686cb20a429e86330b2219bc1ef837d0932209c83b84730fce175c2d887a309fe1dec0e59131100a0b9c89a435d8b92206c2d382e70c4a395217ed1c71035070e41482fd03850d3e1bf837885fb130c2d7869b0b9a1b3c34e853d0fb61df47dc92171035070e0e1882883cb0b941138776838718cc17e84a90c1e14f42c885af1b4a07943c48f370fb60d6c073877d08b617440e1876907c2284a197c48b065d09de205838f04ed0cf6245882a86130c24419833d0f7211ec1a784b71056346422a82af082e113c454835d110232221aec455055e122c14d8c84869f0cf43dc90010c223a5420b8e711a32491c2a782af1026206402284a719f90c2633d834b061217246a1430990560c2419e434b918a20a419e86311c7d0cf66ef88be865f47ec3d3430f82a233d43de84de8613390c3e786d5092211542508dc484df3e1413782991abd0be625e8bfa857712341d1428f85f22f82138c27114790a362e682090a6509f61ef849d1b221db445141239132241c09188c284870fc40184237870e005a0edc22d061e0a3c0af8d70818b05a406241578cc210aa024c1570d8601220abc5cd0f720c7a024c82b1036090c32d91c70b9a055c17980491d72439449c9291151e076c49c8eb9188a310c2688c411f5a03c43a88a791171076e106820b0fee203c15182d918d231d4090845708b2380c544404985e620ac0a887f7101e0b645e6804917b206a63a88f7c82af20ac0a882430b9a11cc10b8157176a1ac4698814f093a113c87c882882af085c415865b238e169c339893902ae0b5c3458115024206a413591750d5a111c11b83b301d610fc4e18fad22ed06a60a886b106123b0c39c8829093a30d415d82a31109055e32d91c70b4e19cc890863d0c320e140ab828d0d5e076c1bf824e82af355407581a902ae044c7d6802904f9090e8e385cd0b4e485c173920905de090c361913508e6085c415858b065e24e40898b1900960ec2197c15117690c7e239828685fb206c17e831f064b471c3fb431f854618d44ad853b0a6e20bc1858f6d101e44bc3f3430b812e203a17ed1fd0b4e2b0c41687f70c6614f4176c2a312b501fe03f83e48587383c3918d1285271b043dc416b8c620a4a091c6330c8a0b6411082a302b6048c3ab8fd1018a039439c87b302d60c1494480730a7e083a04bc09710090afe2c982db140e082415a873b0f420c2426a85d4856b0b6c2be42a19506315476a429d85be3be470f8cf8848b0bbc32d85c720fe3bc2062c22105b21814122405f869612cc02f80c508910a4e14d92b280bf12cc02f4287842e000202fc34b00bd0a162c0857b00fe0a4a121c2e71e0d05f62d08675028a04340be86b10d52261467482431dae0c941f68415062a36ca121c2e31d9105f62d085bb0cea16a40be8edd0486464c1498e2684b337d4416424382fa3b7412182591c4e) (q (ReplayFast.packedGroup 6 0x246732924b00522f7a046c16116ea04ba043c6750379020632784090d4a1f14343855b0ac239da03bceed0ee6206c6fd859b0c02181c768407583d2085a038c18905e901b61f6920e80d73efc90785f880d319dc13b40678d0220f2032c20904f1018e33085da80bb02f42864035886e00d2026c675032500de2c4828480472c9411f8c8c804322bc51184f4803f1844145401d8192033c20780a306ad006e27284ef2529001e6168b6704ce31da002c00716ca001400d8bd5049a017200dc01f193e001c5b2801b12da107c64b835d003e327c0038b650036107c64b896d01b2001200dc005000e2d9400d8ae900ca04f40358a8c8037001400e801f193e001c5b280371642023c00d8113151a328c0388c991be20f0c2628ca48037001400e801f193e00dc590800716ca2e7409f8ca507862a8c8364005803e00145518023000e007c64f8b65009a325c20f80371642018c3a18089011e03543708021192a006c4dc404d8046001c02640638046007c64f800706aa325c026c3bd0ff9008e00f8c9f000a008c65284c5194500861b680208047001400f83c3154500860d080e501ee00c2002c005003e327c0038b65006e2c8404780d5146637c4058835f06b60d8c1aa81bf0de6326464a8ca7192e145437f83bf018609940b28c2b04ce324c638807f18aa1d0a002c01f193e001c5b280371642023c4b6841f192e00148438310800b001c5b280371642023c06a80b10df21d7400f8c9f083e325c4b684171466008c5ea802118e249340d881a7187e30ac1e3806309b2079c00240218042068407b804d194e06cc2a28c3f010e3cfc69d84e9192a326419d8ca2809b03dc0038b65006e2c8404780d518aa0dac64c83cd21022ba4546810f1945008e0a4801f193e001c5b2841f192e25b41e68742803f013400f8bd50046001c5b2803716421d0c0988b9d19260cdc0008069098e007c5ea800716ca019c64c8139194a1d0c1a982ac80d306940d881ab185631c40bc8c14803f0134261800716ca00dc59080d501f213bc2728c99194a328c3fe813f00f62e746498ff502260cdc0fe8a8d000230ac0388397189a069486a8c9506a60d8464b8ca71aee4284638801f18290136036806921562ba401b8b21000e2d947c08081009a2a32034cbd500d2326465184d5105501b60348c9900ea236c5ea4069a37a019e5ea800716ca1d0c09c83c3194900de033807700ce00dc64c808901e2001c5b2813f21a2329201bc067000e2d940468b9d006e01ec09e8ae8806f00dc574808d173a001c09e8b64806f01a40468b9d07ba01b4033809109ca047451c8a8d192a0ed4549803700e20d64859881d0dce019c27280f1000e2d9405f86dd034235a4499803100020ddc4634091800e0242034c069193e0d7c546807119460e5c1ee8aa3011a436c5ce406d800e01b4048cca500ce07bc5b2408d8222019a03bc111173901b60338111173a001c5b2813d15d212cc06e806680d7044c5ce4069823a019e0038b6517aa01a40358c9f00ce001c5b28bd501ae026c6518117151a01b43a18c9307860cdc64c800106be0e5c1818c711f2234b460a406b97aa001c5b2806900d632541b7806700ee03d408b879102e2119c033809b000e10cc2568985251a1d0a035cbd5000e2d94035806700ee138464c8ca307260d645ea8023000e2d9406b8a33151a04ac0b881450e86324c19b8001060631c412580e3194e06cc7014077905603d45ea8ca309aa417464c406b822e01a60988b9c80cf001c283405d8272329201ac36905ca3922011c075006a3262003c02317aa001c652922b026a324c5ce8337012900d60368067151a4b3c5744023806a04445ce8023193e017464c835f000e3294265811d19462a341cb90ee806b008c64f8b2101c2017464c835f000e32942658035082e116c3b286e700d22e740898915151a2ba48738ca280d3327c590841719320d7c65284cb20d901760258035004603ac0038ca300ba2e7473c8113151a0fac40d8399192a0db47e1405d800e329401a8ca301fa352c13e4035800e32943b38b9d1fda0294651848304f9008e6518007194a008c3b38b9d08de3fb405284831051008e01184ef1932130c075841708ba10e464b8353006a1ea4000807700ba02048408d37039230ac65385cf0a4e0f9c746833e806b324c6388439192e008c22e8417194613bc64c84c301d628cc05d8b2101be01740899081006a2e7202ecca31aea2a3201ac1a1004e28cc05d8b21196235d464a8a8d006a01dc0358c3f25a22ba201ac3530db643543988391061a0caa011d1bd006a10e464b8c9906a6017420b80eb146635840c38b75028a2c844d2800100ee489464a89b90eaa24e4638809101be008a02ec11f151a01a40968069164200d406380eb122a2ba464990f5050226946388c2b000223c406f81df1eae0172034ca33017500d607580cb0ece2e740038ca5014a488403d8c19165a385c4884007800e07c46388035173a01a427284350aa641d459080df21163264048808d023e2a32048cc71034e06c40da81ad185630fc65380991829023661c8463192901a6003808d00d22a34038809080d302340738069192d039e1e68ae901b301ac188406980d2325400381f118e200d408e8b9d1642327c65180e71962024606c8c9880d3001c0f88c71006a) (ReplayFast.packedGroup 6 0x129c5cc8ae1027a2d72014c2f105de1abc3588109058a0b2401481111fea05843c18519055e1b0c56f9191103620a42478832805319d436286b10d5e0bbc08282cb058a02241788217021203f435586c31052021c4c28407011a414c732924b00da00a4878881b13e601543f8408d842e2ab4045c4731061021e0439053249605c427b4089811a41a414884f6810f0abc28c8aae80db414c925812f040a02f438983b480ab18c450b4047a3762e5a01ecb9724b2322a01ac97d0a3d00c68d890b4803f195c33a82f319ca06547b6916f0512007c8e2826b21ed0056023801507b2089c01885f90aa2051433c803504ba42e412f842d10c100d607a912901ea119c12f84fa802b011c0188227028a19e400a803504be07cc4154035802a113c0234015844e011c33c8145006213ec12f803d00aa026c0438015006a33ac20a4035807a011c1138679028a00c427d825f00aa021c00a80c900da352478b80f5046a022401a927c811303d485b8920810f026c6c68227006203240368d491e2e19e40a2825f01ea300486e927c80db089c33c814504be300449b4055844e03241698937010604aa023c031008d00f6113803d1caa1f04113825d01924674159403d844e098401e82d303a6177c092403d844e098412e80c90062051401e8d4922da467410a88a700523f2415985d909b645e427e8102807b00c401e804789fa0e6c415403d844e097401e8679028a0cdc12f8ae700a900f6113825d04c2032401e90c121f6177c097403d844e097401884fd0a3a2b9c19b80548063014c036803d0062033c08184f9008e33ac2dc406d80a6089c03684011af6032406c82d31daa0a844df406d81123eb469380d680a70fcc01e858d0d95011e1f984c0807b011c029806d0d56042401e406da436014e023865b044e014c3558ec700da04443c1406d808e014c35586a90bde1b140be81451322033c41581f5029e467c083405380a6011c32d861d044e05f4067803d00da026c04386b5077a3524119858b03b2022c76a80170636483c79d80be810f13e406f406d808e196c113825d2326014c0be8e2c807b011c32d8053044e16ec0be867905a615ec0458ed5007a0dd43bc919313de0492029c0470cb6089c3c1811101720b4c7cc8fad01160b3c2bd82a11daa03544df8d7a808f19e40a28227046a014c67584111b46463402385e508fe021a029c17d0cf20514113823510ce00c4029857b0b3a17942f385e105a644d40548415002a0c5c04280d900da1de2042c17b0a0901b6018850302fa0ffc11380cf03820364036800500020c047358917103901b61d4846880a700c40a2867900a601b407683e880db014c0a2899102fa19e42dd83f303ea20fc036924100fe09ea036c053028a26440be83f3107e07d41e183f707e20ee4061808703b2022c042806d0d622baa036c5bb029617ca029c679028a089c11a817d132200c44c6809f082a0c6418b80870116395401b82752576443c0fa8053059e309c3d64053859604444b04031819e089c0a2803102fa0d5c32c8e331d9e44d4029806d131a2dd40478087076e12fc224408f844e0514018835702fa19647678e33226a014c72a806d131a044406385e50ef101b68c981c11e3a3ac46a08e2c80a7089c0a2825b10ba032a018c3f7011e089c01880af0132014c12d8505230a07249374053806202bc04c80cf044e01b4169808f1b16034c6a482fb13e2089c0a28053149208040648242815f089c03682d3011e19e40ab80dd048605cc05740dd8cf2055c11382d31a9209c4065c167015f041471840998cf201b4190822705a6352404780cf13e20bec6c5824f01a6026406580af0a0900c633c806d044e0b4c04783f308621b2c1f880310196037454d8173034501b60a284db03a60bec03640d5805e0dd41b68ecd1a9a096a036c1d903ae3b1c0808017011e051426d8d8b044e38c42c5857b019e19e41d3814501c2098c18d83f7006203540368d2104b503861a2844881b3044406c89ba81bb026c11580d983820972045c2270116032449b40d5806205dc0368386811f089c0a280d51c6619740ec81d709b6074c04780250056036476380d71e522d1476a90c5020208da06cc0d503a6051426d82fa81ab023c012802d044e051433c8d4905a6036406e80d505f6030c330827103b61764190925517cd037e12b882a81ab089c016802501ba035406c82fb1a91037611382d31a922b9c074898c81b3089c047802b019e19e487d8505015e02e42df825d01da034c100832107560ee422440d387860f0422440afa1f635240f6815f0e9a49540bd408f844e035c079826101da03dc012802d018617942f485ef0bba034c11c8679056e0fb41f98ee30d961d3433d83f9024a03640e982cb006e4654057825510be023c1808b40815f095442f80af0df61cd417040d98cf23524191923c81af02e44c640cf844e033c12e80fb04c2070420140d581862a82067c0f506e60fcc23540cb837606dc12d40c9838a28d2063c08b1fb1030e15482ab006102fe2a68504814f0fac25b80a7166a0dfc58291b0817b0fac25b80a7166a0dfc1a19077235d02ee2578a2500773f5c25783890cee16947618e9b1f66251c1f583b1071a00ec0548329054a0c9c87981d120a502c6275892e814b134454c40998ae60d0204acb290001))) (q (q (ReplayFast.packedGroup 6 0x90202ac2e705ae003402a900d0fb61f5c3ef871b1a061b5c02e87f523a21f8202ed00d0fb21dec32282a30c6a4a2423885370412356406287e280ab1a3416b8645201a1f64390877b00aa0a8c31a928923b214dc6ac8f6d02d2384440b40558fea159c58d87fa801b20b410d86330a7a40347d4879f1aae1a243ed87d7041a082c151878f1a061fd4288800d0e1e369c0b6815d0571013e80687df0dae1f643bd87db0f2a1e3c32286330b2214f47d4879f1aae0a9c9448511040e08341af8971160e1c0c29587fe808f14643444043a43a002200fc82d05460b64420815103ee056c18387eb10921cf43bd8e5d108609a44048ce30526007a020c4a900ed00fe36480270da100ce0198d150d3d00e614d8a9e806f019c0004027804e203c01b88050d86130c4198223053618c416d866b0c82358c392873b0f6a00e41828307226206cc039856c806f009c40786c50d8600fc48780370b36010a01bc6c5096e338c01f886b006e01046e4403f806e12dc361803f00ba1b0c25b8037007e011c897889a808f1b0c25b8037007e16c40e686710cea0864414804700be029c486881b0a0214ec2ca837d05621372023c2db0b260ad403287190e761e8414a80cd250e17540c1814907ba018c27b403f99c600fc14c8219080e21b4414863101fe285c021c0a7103500fe6718859007e18e42c9822105b239fc020c0fd01fe013c414403f99c621b201bc4b719c6009c36286c30082010c023805510b220cc0228f6f0f8a346c54081cf0ad20b6431c8593044239fc3e886d70f961c841518e11060a0c1c12381ab029200fc27b86f907ba1c3401b853d02dd015602380551136017631885b280ab1ec46e587d11ede20ca023c4c3008e20cc47680552406226202ac0550b36192431882db029201748ea872d1b961c843bd87d1129e1a1444c822105461574123840901262b1c249405d8c6203f444c82a30e3e02b44b940559dbe2262023c87b10b621bc16d863905460b74324873b0f6a0a9c1828307251233d403981b306c6083a021c0470d8a010c14c8407008212dc671886b014e015440d88290b363a148e44055907a00f607f82db094e15ac3e290790ac600f2023c8570087010425b80270d8a1b0c419859305b60894671865b0b8e41fc05381e31036218c10e8cf90c9220a43e687c5237247241c487950efa346c07e81af057a21a40e5852916910106013880e807b158439940378b2607e2013c0270d8a1b0c1224029852a0b5c17f872a804f00a40218037004e12dc09b4027896e009c28c8029006e010c36286c30ea200f40238e652496275201ec7511b9e03f459a8f0b042e00f4556403780521b14361805d096e00a40208d97008600a433a85810d7e18440c384f7006e065a021c02909d613cc021810102aa04541198d9512060842021c04300f5009e01480551dae009c02a807900db0b8c088806c80f3015401384eb010d015601384eb00aa3bac08a8fca80ab009c275802900aa3aac78a81610146196495482d480ab009c157802909d613c427986c500f2365c2af8043010a160435382d50c56112c02a40858abe365c35f865900a901ee2e3891307ad010e6cb807b00c2171c021923e80f301e42f68ff480f3040408a8233042100f63f88067092a249c23e4027807a00a425b802700f21b143618aaf00bb1d441228460807b009c03c802917862e540998adc804f12dc01e8029004e3bac02e84f70ea23aec09b405d806e01062e3923e804f00a43a880790d861b1401e802900ba2c64020871d00c244449258dcf004e13dc0ce8045101607ac04280c1231e02245ae84a710e102260608c2316ba129c439408590de308c48d405d848a24fa01ed1e3010a12dc67184610d8a00a425b871d1b2a0b5c8f18079007a1b0c04484f707ba0f0402e88eb11da23bc44785ad0ae9017602e8b5916ba106c5ab408999c6478c362804508a61b0c459889911da02cc1298ed2810b478c03c80291dfe3bf49358b9516aa2f0a03cc03d0d8a1b0c12282ae807b00a403c803d044e1b143618085048a27948c98f0b1cc9021625b8079007a089c01486c5010a27940508e61010f0b8c7e54085955e02340e985c90406338c8a54079805246dc3628029007a011c25b8ed90af6160416381d71fe61afc32c846100f20944557803713aa399203cc101044e134c097919303aa07047158ecd13fa0212023c0291e1500f676b80298d620bbc1788029007a011c03c82e3010d01e6157807916ea049c8298089157e2e6409d8b8281130224565813515c102260998141178d01e61578078810f04ac094905316ea058a023c295007a00a417886ab0d6219d40238145044e0b8c4c291df1cb2134c04e812b1d9e10548298317221d011e1778518807b00a417882ef0d5e1ac436286c30cea13cc0aa804720a6111c8e480610af215ec00583d11cb23aac15785190af2085c04387f1092a00f424791b108f9021e5c68b4d186d011e279802905e20bbc35586b10d8a1b0c0438089008e051411382e3130a477c72c87831d9e3e640ec80b7023a005c18a86c51036085c4f98a91092a129c0334047842e0abc56a87f108fa011c24784951fba019c23987f7053a202a044c2ef0a3200a427982950d620b8c7cc897d0421021e35786b1232101b6113878280ab085c56a849500ce) (ReplayFast.packedGroup 6 0x3aec654403780fe00dc32c8838806f1964013803705e2196c32b803f100e20ec41e829b0a7631f40ea8caa807f1964013803705e2391c25884970c3e3bf407e8e5505ae196c01f8807106e18c414d859918fa207408682ae806f187c32186590cae196c01380870d6a00fc403883b0fd200dc0c283f309f6052416187f905c61e0c03984f4810f009c682407f8cb200fc041865900fe18c432d817f0c220214709873d0e761b4c34189410b1e3d043fc408585be1fe2041c65b100901fe32d86570cb2201c01c921300fe20740be8037804600da03fc49124260b8c114815109860a6c042808300fe43947588c24810b484c3f44083830a20ea03fcbaf0d562ec203ec49d1bf501ee2d084b3069e287a03cc6450f961f64745907880ef009c6fb407580ea2dcc4e28b7680eb01d466a8421197901d64e28cbe80e701cc0aa8d1c80e704743898f8109e213bc1da80aa80df013c002405580aa0a1a004c009069501ae004814c80d30024220406780122292032c00910c9018e004888880bf0024209405d8012220a02dc00903e901660048fa080ab00243f8404f80121b2a024c00905d500fe00488ee80730024419402f80de37ba011c009007d007e0138fc4801f0514034834506a100362e580098012007c418800f0bc61fda004c00f0fee008c00691c710560124004881b0386203a00fc02f104e0034415801f056e012441a8673144e1dcc01c91c710360c2c8fb840702ad00de10b8036805f003c017404b85fa20c2017c325103600bc22a832f0093008c41440438e821a82014c72b231200a41818c3c80470034011858d0073003c3fb40239a16003c1c484bd08f638a41c684850d821fdc30e862b001a20ac7be844f238e168c1748deb00460e0c1ff8dc1029e206c083830117f201245f2402385d2471c2e3800d004626ec08887830492143c6718091161500ce16d8d030da615943018684806303042148147066a016c53b402f801a20aa007c00d001e20aa011c00d1ef5003e0a882a3001e342c01c400f806618d401784550c9233dc3dd878f0086008c16b863d043620b429e851104764874007866f08121b92011c0430472008c019804505460544017845505ce00340188bce808700cc1518151005e33dc3df86d7008611542508649061e0f7c1ee880d0b4e36cc18e878b105a18f416b830680870b64183402f805e48740a882a30066008c31a881104420b640fb83070fd21cfc39e873b0efa1dec68191d9057220ec0e585630ad209a440382f30b8900be0a882a3001220dc017881080670a8c0a8803308da00bc004880e8067008c0198829106212ec7be4033804600cc11c800d1272397c157815117fa1b040258043001e47f4464404b82a207dc5ec82f30fdd010e3608d0d05f100ce01180330d8220c2019c1510546008c5e58033106200340258b5f0ce6167c2dd87a5246a01fc08a8ba480730024414802f101d00ce0068c8d2502320c2688eb9191100c649c8c6c8047008c41a402f85b203fc555402382a2056c00fc043101d003e00780091025003e00f800d801e003401c92a513a5003e418800d096e008c00680391a321dc433988b109f2045400786910ae61adc35e861d0cb61564414851900bd003e01c800d116201f400785cd0f0e1dc433986110d1e1adc35d857f0b9201d4023800100ce0a34253863e801f003401c800e8047003401c8045001f45ac17e400d807200346b6881b001a00e4027805d0b56001434a86110d2e15e42b98d6d00c6003c5498031240a0ccc7df853109fa00bc81a9291012a20b429c8ac910a9003e011837d001a00e4027805d0b5635b441a806300aa0554089805914ea003c1988065024616bc25988270066203a032c4a919ba33441c98cb880bf323c5cd846f19190156006806300ba00e427e80551e4a020c3bc4055807235b402f8e2c801b00e4031800d09fa114c17382d7106a0174011864522e2159c3ec877b19ea2212006c121152a206c09082e705ae20d4031805d009e00e4006859f00aa2a4a006c00d0245018e011846d00120fcc02e804f07ba20d4091879f1059008e011882880bf03d448e402189f613d42a8892101f20082024c39914f5008e41a8065009213a401140498072393c08a87c8804702ec40d804f009200e468c805f022a044408987c909ca2a4c00283331f7e1b3481a823d00460e5c058405f8176206c027803900be048403186910af2121c6f58a9280c7185c031848680cb20d42578065009e012401c8d1922be13e4035802b004a117c07780fb03022ae425584510a12063c0bf406b8072342c9364065807212bc72781190f91018e1898a92809300e468c804f243a012430480391a32200202fc695234e1a5a02ec0391a31015691b8333223601aa027c0391ce1011e10b8495000100e601c8027106900e63638831007218f4023900d0fb61e3c416853d0c66086c28881690d120a5415b8049147a025a024c82d12ba0032023c0390c7a20b4024804712ba013c0064049807218f4416853d0436191480687d903ca203a01cc2e905ae009c173870b00aa0abc17b80490fea200c31a82a30b5e19143369141043e0a5c01c87d90fbe284463b895b0ca23794106820b0dae036c20c857080931c2c02a82d7004e3f043f9900d0fb21c842d782a3009211c42a28543041a)) (q (ReplayFast.packedGroup 6 0xd4c42380a4801f002400280011a16209c8b987d70da633e44a0803b1035002e0cc82a308561fda001c0050c3a342400580090616002c0008005001a01bc0248239009e187430880090cee09944798119023604545888be114fe0a3c1368283087a07745528bcb17622d2c05a81a70de61c44960818d00063d5401792be80171874002810911e50026002800d1069001e41c84b9109500164148005106a00040038dc71061001e25480010ace203c0038009091e206c31891611df601e43ed87d70ef61c6c36990791282158c2ad85a107fa19e42de832d257248541a7807b1a3e015c3f38805021633b4522854703c1002625480010ace203c0038081008201ec41340079056001441480590002127400d87d70d4620d2002c001001e001402c8007001220ac0ff880e80130024402882b001e000424e80190dae0a6c7094009801e000417785a91056125c00d878103523f4a003c0070026201441880010ade1f4436b882b0002054457292870fce484c3fb4007801e001c2c98213101d001e000881903fe2132002c0070016009c00780011bbe12dc00f802107ea20c42da8005002e048413f8014800f009c00786750b76345c1fa84b71bee06241f984fb1286190c003880502aa054c00a84e70012123c416863708ed00663ba87d10575005e2cd848f04260c2200ac80d007a2072008c0010b3645943e28cef0051003e414800d801a102c714400d897a003400784a1104d003e0078ce3001a0544008880f0fce005415f8a1f10610056407881b0fce12440198781053d003e008800d0002201425e801702a2003c00a84a103720ce45e98bdd180e49ac4f180490d560514244400f897a102c32c800f100a00340a88011101e0f2c3fb40179a1612f44028011001a000478a8015094203045b181151d8600fc248881a802b05ac4084011821212f48d4400d9056009c23d4001806e20a40008011106900063229171008a0054006801700da201411387dd0e0a03f43eb86d30fb21dec3b08101020a000401b82d70c6244c476984a9005614dc22984651036147c00c8ea90cfe0fac012898d104a0fd44138831232607040188215073d005e0068227002a03f43eb86d30fb21dec0808105000200dc16b8631095200ac232881b0cfe005c2298019131a0a5433385370582147c41785fb105900661f58111022e13f490a8022802f089c08081050cd2199414a853709a600d41608117004a48544294015801a0b5c7cc801521f608b416980170046012a00bc04500020fcc2bd800d05ae43ec34d8037028a136c4848efb1ace206c95c8f670a42015c73489fd018625f200ac69b001a3b6c02240118002002c00640018002206c00a804f000200dc00680450032007400b8e59005a32340e992790021007601b8001002a0a5400c801d1056275c41a401d8b36212442086310c8a0d1c6c18f3312221e64421401980d6123c420401789a604440164015800200dc00682df05ae005400b804700be1fec72187cb0f8a1f3c3938d930daa1e9c042849d003a01f47e985fd01fa101c306845305a23c1c00c87e1100a1ffc14d8eca802f20ac00a800d000e00dc4148491001a2614203807d0ee61f3c7214015903600060068045002a001c0be9213004601a40458000802b00dc02c882b009e00340228227028a00dc33c82d70aee105c00a82650cc2055c26d80dd1d9e10342078169020a005c0ac817502be20b412c8c310336144c2a0853903161c5c3aa822f1982098c66e849d065a211200ac2d71db601b400a8c03005a452c028404780c6123c248889e808b0b7c3fb4037801a0b5c752402d91fa300a015c90b105100a624f8d9a804b160c4164021810e009c038401d86fa11d200dcd790da60aea009c0231e11002e03b80078cb2196c003802700161ad4178801309f23aec27d844d1441004e009800707e6001c0aa801300160bc435a86b3004e195c32c84f500420074729801a803b009c1f98b6f09e9004e00582f100263fd432d86591e2a1ad4003802700da0abc00e8519191e050c571401d855e14645af4013800e46ac005865b0cb23c5417886b5000e009c01b801d008a004c02384a71756064409e8af7078213d200ec80b0182004e5be84a7008d002e04380079056020c32c844f009a00dc32d8659000e1aac25080c103f62a146098fe509a61462003c04d0cb6195c32c861f0c22427c0118007003a0344230802d004a004c0058efd05aa01841a6858b0809001e02687c70056196c32b80550052439493f819d000d00a602a804d213e196c02d83830046014c03382af0051016e3e382e3055e008c1c18a1f00ce016c4b04055809a427c01187c7006e187c33a81d31caa3bf419681150706016c21883b700e9001e3838006809b1aa4015865b0c3a013402a8491091a206c751882880ab0b8c14d9238809b1aa435a865b0cae196430e861f1caa08cc1678461033e254c1379193168a3a94481854900ca0f5466b403f89423fc2015c03f0d521ad432d86590c3e184402a805d009a0074230802b004a0b5449b891880bb015401f86a90d6a196c32b861f12a61d344f2805d18f9015601f86a90cb6187c15791931a4e0b8c72a801500a900fe01b865b0c2200fc355807302a20304603804d16f901ce2508036807f00dc22a80370cb6196425080c115da) (ReplayFast.packedGroup 2 0xe40008151001e20aa000c0050cee0004001800f001a001c0058306800f002400280010e761ce43698cef1a02361c8b984a3000d003600480050816209c8b987d90ec20004007882b0946193c20387df0dae109418387dd0daa010c006806f009e113c7be80111d1e3e2426f84230242))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24646 : (runProg 6 (evenMask 217) (s24646,get4 s24646 0) p24646).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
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
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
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
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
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
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4151 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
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
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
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
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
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
  intro h15 h22 h31 h32 h42 h64 h78 h86 h96 h103 h106 h110 h124
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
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
  have u2 := (R (R (R (R Z4149 u22 22) u42 42) u86 86) u106 106)
  have u66 := (R (R (R (R Z4150 u22 22) u42 42) u86 86) u106 106)
  have u3 := (R (R (R (R Z4151 u22 22) u42 42) u86 86) u106 106)
  have u67 := (R (R (R (R Z4152 u22 22) u42 42) u86 86) u106 106)
  have u60 := (R (R (R (R (R Z5154 u22 22) u42 42) u86 86) u106 106) u124 124)
  have good : Claims4 f s24646 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5084 u22 22) u86 86),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1178,Z6470,Z1178,Z1178⟩,⟨Z2073,(R Z7484 u110 110),Z2073,Z2073⟩,(R u57 Z2917 57)⟩,⟨⟨(R u68 Z371 68),Z5319,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1384,Z6821,Z1384,Z1384⟩,⟨(R Z2342 u110 110),Z7715,(R Z2342 u110 110),(R Z2342 u110 110)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z631 78),(R (R Z5770 u42 42) u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u32 Z1620 32),(R Z7044 u31 31),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u57 (R u53 Z2518 53) 57),Z3424⟩,⟨⟨(R (R Z916 u66 66) u86 86),Z6150,(R (R Z916 u66 66) u86 86),(R (R Z916 u66 66) u86 86)⟩,⟨(R u117 Z1903 117),Z7295,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u117 Z2745 117),Z3759⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R Z5131 u22 22) u86 86),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u57 Z1242 57),(R Z6532 u64 64),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2207,(R Z7577 u64 64),Z2207,Z2207⟩,(R u121 Z2939 121)⟩,⟨⟨(R u65 Z424 65),Z5396,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u32 Z1405 32),Z6884,(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨(R u15 Z2408 15),(R Z7763 u110 110),(R u15 Z2408 15),(R u15 Z2408 15)⟩,(R (R Z3234 u31 31) u64 64)⟩,⟨⟨(R u78 Z692 78),Z5838,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R Z1735 u2 2),(R Z7136 u64 64),(R Z1735 u2 2),(R Z1735 u2 2)⟩,Z2610,Z3566⟩,⟨⟨Z970,Z6222,Z970,Z970⟩,⟨Z1957,(R (R Z7369 u31 31) u64 64),Z1957,Z1957⟩,(R u117 Z2782 117),Z3827⟩⟩,⟨⟨⟨(R u65 Z212 65),(R (R Z5165 u22 22) u86 86),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1302,Z6606,Z1302,Z1302⟩,⟨Z2232,(R Z7654 u31 31),Z2232,Z2232⟩,(R u121 Z2981 121)⟩,⟨⟨(R u15 Z512 15),(R (R Z5543 u42 42) u106 106),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1473 u31 31),(R Z6923 u31 31),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2450 u79 79),(R (R Z7829 u64 64) u110 110),(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3292⟩,⟨⟨(R u15 Z720 15),Z6006,(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u103 Z1792 103),(R Z7193 u31 31),(R u103 Z1792 103),(R u103 Z1792 103)⟩,(R u60 Z2681 60),Z3619⟩,⟨⟨(R u68 Z1010 68),Z6310,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u103 Z2010 103),(R Z7433 u64 64),(R u103 Z2010 103),(R u103 Z2010 103)⟩,(R u117 Z2843 117),Z3866⟩⟩,⟨⟨⟨(R (R Z328 u67 67) u79 79),(R (R Z5248 u42 42) u106 106),(R (R Z328 u67 67) u79 79),(R (R Z328 u67 67) u79 79)⟩,⟨Z1339,(R Z6670 u64 64),Z1339,Z1339⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z7683 u110 110),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z561 4),Z5694,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1525 u14 14) u22 22),Z6989,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2485,(R Z7852 u64 64),Z2485,Z2485⟩,Z3355⟩,⟨⟨(R u65 Z843 65),Z6074,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u4 Z1837 4),(R Z7248 u31 31),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2724 53),Z3719⟩,⟨⟨(R Z1151 u31 31),Z6374,(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2046,(R (R Z7460 u31 31) u64 64),Z2046,Z2046⟩,Z2897,(R (R Z5057 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5094 u22 22) u86 86),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u32 Z1191 32),Z6486,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u57 Z2095 57),(R Z7488 u64 64),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z378 68),Z5355,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1388,(R Z6830 u31 31),Z1388,Z1388⟩,⟨Z2347,(R Z7726 u64 64),Z2347,Z2347⟩,Z3183⟩,⟨⟨(R u78 Z635 78),(R (R Z5777 u42 42) u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R (R u32 (R Z1630 u31 31) 32) u64 64),(R Z7073 u31 31),(R (R u32 (R Z1630 u31 31) 32) u64 64),(R (R u32 (R Z1630 u31 31) 32) u64 64)⟩,(R u121 (R u117 Z2551 117) 121),Z3489⟩,⟨⟨(R Z940 u3 3),Z6170,(R Z940 u3 3),(R Z940 u3 3)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z7304,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,(R u117 Z2750 117),Z3775⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R (R (R Z5149 u22 22) u42 42) u86 86) u106 106),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u121 Z1270 121),Z6550,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2215,(R Z7587 u64 64),Z2215,Z2215⟩,(R u121 Z2943 121)⟩,⟨⟨(R u65 Z431 65),(R (R Z5421 u42 42) u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1422,Z6901,Z1422,Z1422⟩,⟨(R u15 Z2417 15),(R Z7788 u31 31),(R u15 Z2417 15),(R u15 Z2417 15)⟩,Z3243⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z5954,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1750,(R Z7172 u64 64),Z1750,Z1750⟩,Z2634,Z3589⟩,⟨⟨(R u4 Z980 4),Z6250,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1969,Z7395,Z1969,Z1969⟩,(R Z2805 u86 86),Z3833⟩⟩,⟨⟨⟨(R u65 Z219 65),(R (R Z5171 u22 22) u86 86),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1316,Z6622,Z1316,Z1316⟩,⟨Z2237,(R Z7658 u31 31),Z2237,Z2237⟩,(R u60 (R u57 Z3002 57) 60)⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z5562,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1485,Z6934,Z1485,Z1485⟩,⟨Z2458,Z7834,Z2458,Z2458⟩,(R (R Z3312 u96 96) u124 124)⟩,⟨⟨Z758,Z6022,Z758,Z758⟩,⟨Z1805,Z7200,Z1805,Z1805⟩,Z2699,Z3637⟩,⟨⟨(R u68 Z1016 68),Z6326,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u103 Z2016 103),Z7442,(R u103 Z2016 103),(R u103 Z2016 103)⟩,(R u117 Z2847 117),Z3875⟩⟩,⟨⟨⟨(R u4 Z340 4),(R (R Z5272 u42 42) u106 106),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1363 u31 31),(R Z6686 u64 64),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R Z2293 u124 124),(R Z7688 u31 31),(R Z2293 u124 124),(R Z2293 u124 124)⟩,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R u68 Z574 68),(R (R Z5755 u42 42) u106 106),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u78 Z1545 78),(R Z7000 u64 64),(R u78 Z1545 78),(R u78 Z1545 78)⟩,Z2489,Z3375⟩,⟨⟨Z864,Z6090,Z864,Z864⟩,⟨(R u68 Z1853 68),(R Z7262 u31 31),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2729 53),Z3729⟩,⟨⟨Z1157,Z6394,Z1157,Z1157⟩,⟨Z2056,(R Z7467 u64 64),Z2056,Z2056⟩,Z2902,(R (R Z5064 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5106 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1215,(R Z6497 u31 31),Z1215,Z1215⟩,⟨(R u121 Z2126 121),Z7516,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2930 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z5374 u42 42) u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1392,Z6860,Z1392,Z1392⟩,⟨Z2362,(R Z7732 u64 64),Z2362,Z2362⟩,(R Z3205 u110 110)⟩,⟨⟨(R u78 Z679 78),Z5789,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u65 Z1689 65),(R Z7081 u64 64),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2582,Z3498⟩,⟨⟨Z956,Z6190,Z956,Z956⟩,⟨Z1924,Z7340,Z1924,Z1924⟩,(R u53 Z2754 53),Z3784⟩⟩,⟨⟨⟨(R u68 (R (R Z174 u66 66) u67 67) 68),(R (R (R (R Z5153 u22 22) u42 42) u86 86) u106 106),(R u68 (R (R Z174 u66 66) u67 67) 68),(R u68 (R (R Z174 u66 66) u67 67) 68)⟩,⟨(R u121 Z1277 121),(R Z6566 u64 64),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2220,(R (R Z7629 u64 64) u110 110),Z2220,Z2220⟩,(R u60 (R u57 Z2947 57) 60)⟩,⟨⟨(R (R (R Z462 u2 2) u14 14) u42 42),(R (R Z5468 u42 42) u106 106),(R (R (R Z462 u2 2) u14 14) u42 42),(R (R (R Z462 u2 2) u14 14) u42 42)⟩,⟨(R (R Z1443 u96 96) u124 124),Z6907,(R (R Z1443 u96 96) u124 124),(R (R Z1443 u96 96) u124 124)⟩,⟨Z2430,(R Z7807 u64 64),Z2430,Z2430⟩,Z3247⟩,⟨⟨(R u15 Z706 15),Z5970,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1763 u66 66) u106 106),(R Z7179 u31 31),(R (R Z1763 u66 66) u106 106),(R (R Z1763 u66 66) u106 106)⟩,Z2660,Z3595⟩,⟨⟨(R u4 Z987 4),Z6270,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1974 u110 110),(R Z7422 u64 64),(R Z1974 u110 110),(R Z1974 u110 110)⟩,(R u53 Z2810 53),Z3854⟩⟩,⟨⟨⟨(R (R (R Z253 u2 2) u14 14) u22 22),(R (R Z5177 u22 22) u86 86),(R (R (R Z253 u2 2) u14 14) u22 22),(R (R (R Z253 u2 2) u14 14) u22 22)⟩,⟨Z1328,(R Z6638 u110 110),Z1328,Z1328⟩,⟨Z2241,(R Z7666 u64 64),Z2241,Z2241⟩,(R u57 Z3012 57)⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R (R Z5666 u42 42) u106 106),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1497,Z6943,Z1497,Z1497⟩,⟨Z2465,(R Z7841 u64 64),Z2465,Z2465⟩,(R (R Z3316 u96 96) u124 124)⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z6038,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u4 Z1822 4),Z7235,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R Z2714 u124 124),Z3645⟩,⟨⟨(R u117 Z1062 117),Z6342,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u103 Z2024 103),(R Z7449 u110 110),(R u103 Z2024 103),(R u103 Z2024 103)⟩,(R Z2880 u64 64),Z3879⟩⟩,⟨⟨⟨(R u4 Z347 4),Z5287,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1372,Z6702,Z1372,Z1372⟩,⟨Z2316,(R Z7696 u64 64),Z2316,Z2316⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u68 Z583 68),(R (R Z5760 u42 42) u106 106),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1594,(R Z7026 u64 64),Z1594,Z1594⟩,Z2499,Z3382⟩,⟨⟨(R Z888 u2 2),Z6114,(R Z888 u2 2),(R Z888 u2 2)⟩,⟨(R u68 Z1860 68),(R Z7282 u64 64),(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u53 Z2736 53),Z3737⟩,⟨⟨Z1163,Z6426,Z1163,Z1163⟩,⟨(R u103 Z2062 103),(R Z7475 u110 110),(R u103 Z2062 103),(R u103 Z2062 103)⟩,Z2906,(R (R Z5071 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z152 4),(R (R Z5111 u22 22) u86 86),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R (R Z1232 u86 86) u96 96),Z6514,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2193,(R (R Z7563 u64 64) u110 110),Z2193,Z2193⟩,(R u121 Z2934 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z5378 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u60 Z1398 60),(R Z6877 u64 64),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨Z2402,(R Z7758 u64 64),Z2402,Z2402⟩,(R Z3209 u110 110)⟩,⟨⟨(R u78 Z684 78),Z5802,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u65 Z1703 65),Z7122,(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2601,Z3538⟩,⟨⟨(R Z966 u67 67),Z6206,(R Z966 u67 67),(R Z966 u67 67)⟩,⟨Z1942,Z7350,Z1942,Z1942⟩,(R u53 Z2759 53),Z3803⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z5158 u22 22) u86 86),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1288,(R Z6578 u31 31),Z1288,Z1288⟩,⟨Z2224,Z7641,Z2224,Z2224⟩,(R u57 Z2953 57)⟩,⟨⟨(R u78 Z478 78),Z5523,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1469 u31 31),(R Z6916 u64 64),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u103 Z2438 103),(R Z7816 u64 64),(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3259⟩,⟨⟨(R u15 Z712 15),Z5986,(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R (R Z1787 u3 3) u39 39),Z7186,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R u60 Z2668 60),Z3614⟩,⟨⟨(R u68 Z1002 68),Z6294,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u103 Z2005 103),Z7429,(R u103 Z2005 103),(R u103 Z2005 103)⟩,(R u117 Z2833 117),Z3861⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),(R (R Z5198 u42 42) u106 106),(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨Z1335,Z6654,Z1335,Z1335⟩,⟨(R u60 Z2261 60),(R Z7678 u110 110),(R u60 Z2261 60),(R u60 Z2261 60)⟩,(R u121 Z3037 121)⟩,⟨⟨(R u4 Z554 4),(R (R Z5671 u42 42) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1501 32),Z6979,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R Z2475 u64 64),(R Z7847 u64 64),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3341⟩,⟨⟨Z811,Z6054,Z811,Z811⟩,⟨(R u4 Z1831 4),Z7243,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R Z2718 u124 124),Z3690⟩,⟨⟨(R u117 Z1069 117),Z6354,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2028 103),(R Z7456 u31 31),(R u103 Z2028 103),(R u103 Z2028 103)⟩,Z2891,Z3883⟩⟩,⟨⟨⟨(R u68 Z361 68),Z5303,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1377,Z6787,Z1377,Z1377⟩,⟨Z2321,(R Z7702 u31 31),Z2321,Z2321⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u68 Z590 68),(R (R Z5764 u42 42) u106 106),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z7036 u64 64),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R Z2503 u110 110),Z3417⟩,⟨⟨(R (R Z911 u66 66) u86 86),Z6130,(R (R Z911 u66 66) u86 86),(R (R Z911 u66 66) u86 86)⟩,⟨Z1865,(R (R Z7289 u64 64) u110 110),Z1865,Z1865⟩,(R u117 Z2740 117),Z3746⟩,⟨⟨Z1167,Z6450,Z1167,Z1167⟩,⟨Z2067,(R Z7479 u110 110),Z2067,Z2067⟩,Z2910,(R (R Z5079 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5088 u22 22) u86 86),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1179,Z6474,Z1179,Z1179⟩,⟨Z2076,(R (R Z7485 u64 64) u110 110),Z2076,Z2076⟩,(R u57 Z2918 57)⟩,⟨⟨(R u68 Z372 68),Z5325,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1385,Z6823,Z1385,Z1385⟩,⟨(R Z2344 u110 110),(R Z7722 u64 64),(R Z2344 u110 110),(R Z2344 u110 110)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u78 Z632 78),(R (R Z5772 u42 42) u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u32 Z1623 32),Z7053,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3430⟩,⟨⟨Z917,(R Z6154 u110 110),Z917,Z917⟩,⟨(R u117 Z1905 117),Z7296,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u117 Z2747 117),Z3760⟩⟩,⟨⟨⟨(R u4 (R (R Z158 u2 2) u3 3) 4),(R (R Z5134 u22 22) u86 86),(R u4 (R (R Z158 u2 2) u3 3) 4),(R u4 (R (R Z158 u2 2) u3 3) 4)⟩,⟨(R u57 Z1248 57),(R Z6534 u31 31),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2210,(R Z7579 u31 31),Z2210,Z2210⟩,(R u121 Z2940 121)⟩,⟨⟨(R u65 Z427 65),Z5403,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u60 (R u32 Z1407 32) 60),Z6885,(R u60 (R u32 Z1407 32) 60),(R u60 (R u32 Z1407 32) 60)⟩,⟨(R u15 Z2411 15),(R (R Z7765 u64 64) u110 110),(R u15 Z2411 15),(R u15 Z2411 15)⟩,(R (R Z3235 u31 31) u64 64)⟩,⟨⟨(R u78 Z695 78),Z5839,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R (R Z1736 u2 2) u42 42),(R Z7162 u64 64),(R (R Z1736 u2 2) u42 42),(R (R Z1736 u2 2) u42 42)⟩,Z2611,Z3572⟩,⟨⟨(R u4 Z973 4),Z6226,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1962,Z7385,Z1962,Z1962⟩,(R u117 Z2784 117),Z3828⟩⟩,⟨⟨⟨(R u65 Z213 65),(R (R Z5167 u22 22) u86 86),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1305,Z6610,Z1305,Z1305⟩,⟨Z2233,(R Z7655 u31 31),Z2233,Z2233⟩,Z2999⟩,⟨⟨(R Z517 u3 3),(R (R Z5547 u42 42) u106 106),(R Z517 u3 3),(R Z517 u3 3)⟩,⟨Z1475,(R Z6928 u110 110),Z1475,Z1475⟩,⟨Z2454,(R Z7831 u64 64),Z2454,Z2454⟩,Z3293⟩,⟨⟨(R u15 Z723 15),Z6010,(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u103 Z1796 103),Z7196,(R u103 Z1796 103),(R u103 Z1796 103)⟩,(R u60 Z2683 60),Z3620⟩,⟨⟨(R u68 Z1012 68),(R Z6314 u31 31),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u103 Z2012 103),(R Z7435 u31 31),(R u103 Z2012 103),(R u103 Z2012 103)⟩,(R u117 (R u103 Z2844 103) 117),Z3868⟩⟩,⟨⟨⟨Z334,(R (R Z5268 u42 42) u106 106),Z334,Z334⟩,⟨Z1340,(R Z6674 u110 110),Z1340,Z1340⟩,⟨(R Z2290 u106 106),(R (R Z7684 u64 64) u110 110),(R Z2290 u106 106),(R Z2290 u106 106)⟩,(R u60 Z3072 60)⟩,⟨⟨(R u4 Z563 4),Z5698,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u78 Z1532 78),(R Z6991 u64 64),(R u78 Z1532 78),(R u78 Z1532 78)⟩,Z2486,Z3357⟩,⟨⟨(R u65 Z845 65),Z6078,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u4 Z1838 4),Z7254,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2725 53),Z3725⟩,⟨⟨(R Z1153 u31 31),Z6378,(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨(R Z2052 u39 39),Z7462,(R Z2052 u39 39),(R Z2052 u39 39)⟩,Z2898,(R (R Z5059 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5098 u22 22) u86 86),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u32 Z1200 32),(R Z6490 u64 64),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2121 121),(R Z7503 u31 31),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z379 68),Z5356,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1389,(R Z6838 u64 64),Z1389,Z1389⟩,⟨Z2350,(R Z7727 u110 110),Z2350,Z2350⟩,Z3197⟩,⟨⟨Z644,(R (R Z5779 u42 42) u106 106),Z644,Z644⟩,⟨(R (R u32 (R Z1631 u31 31) 32) u64 64),Z7076,(R (R u32 (R Z1631 u31 31) 32) u64 64),(R (R u32 (R Z1631 u31 31) 32) u64 64)⟩,Z2560,Z3491⟩,⟨⟨(R Z941 u3 3),Z6174,(R Z941 u3 3),(R Z941 u3 3)⟩,⟨(R u117 (R u103 Z1913 103) 117),(R Z7306 u64 64),(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,(R u117 Z2751 117),Z3776⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R (R Z5150 u22 22) u42 42) u86 86) u106 106),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u121 Z1271 121),(R Z6554 u110 110),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2216,(R Z7596 u64 64),Z2216,Z2216⟩,(R u121 Z2944 121)⟩,⟨⟨Z436,(R (R Z5465 u42 42) u106 106),Z436,Z436⟩,⟨Z1423,Z6902,Z1423,Z1423⟩,⟨(R u15 Z2420 15),(R (R Z7796 u31 31) u64 64),(R u15 Z2420 15),(R u15 Z2420 15)⟩,Z3244⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z5958,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R (R Z1760 u66 66) u106 106),Z7173,(R (R Z1760 u66 66) u106 106),(R (R Z1760 u66 66) u106 106)⟩,Z2635,Z3591⟩,⟨⟨(R u4 Z982 4),Z6254,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R Z1971 u110 110),(R Z7396 u64 64),(R Z1971 u110 110),(R Z1971 u110 110)⟩,Z2806,Z3835⟩⟩,⟨⟨⟨Z228,(R (R Z5173 u22 22) u86 86),Z228,Z228⟩,⟨Z1317,(R Z6626 u64 64),Z1317,Z1317⟩,⟨Z2238,(R (R Z7659 u31 31) u64 64),Z2238,Z2238⟩,(R u60 (R u57 Z3003 57) 60)⟩,⟨⟨(R (R Z541 u67 67) u79 79),(R (R Z5663 u42 42) u106 106),(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1487,Z6935,Z1487,Z1487⟩,⟨Z2459,(R Z7836 u64 64),Z2459,Z2459⟩,(R (R Z3313 u96 96) u124 124)⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z6026 u64 64),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u103 Z1808 103),(R Z7201 u64 64),(R u103 Z1808 103),(R u103 Z1808 103)⟩,Z2704,Z3641⟩,⟨⟨Z1023,Z6330,Z1023,Z1023⟩,⟨(R u103 Z2018 103),(R Z7443 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,(R u117 (R u103 Z2848 103) 117),Z3876⟩⟩,⟨⟨⟨(R u4 Z341 4),(R (R Z5273 u42 42) u106 106),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1364 u31 31),(R Z6690 u110 110),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R Z2294 u106 106) u124 124),Z7691,(R (R Z2294 u106 106) u124 124),(R (R Z2294 u106 106) u124 124)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z577 68),(R (R Z5756 u42 42) u106 106),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z7005 u31 31) u110 110),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,Z2490,Z3376⟩,⟨⟨Z879,Z6094,Z879,Z879⟩,⟨(R u68 Z1854 68),(R (R Z7264 u31 31) u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2731 53),Z3732⟩,⟨⟨Z1158,Z6402,Z1158,Z1158⟩,⟨(R u103 Z2058 103),Z7472,(R u103 Z2058 103),(R u103 Z2058 103)⟩,Z2903,(R (R Z5065 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5107 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1218,(R Z6498 u31 31),Z1218,Z1218⟩,⟨(R u121 Z2128 121),Z7525,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2931 121)⟩,⟨⟨(R u1 Z396 1),(R (R Z5375 u42 42) u106 106),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1393,(R Z6862 u64 64),Z1393,Z1393⟩,⟨(R (R Z2370 u14 14) u42 42),(R (R Z7740 u31 31) u64 64),(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,Z3206⟩,⟨⟨(R u78 Z680 78),Z5795,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u65 Z1692 65),Z7089,(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2585,Z3500⟩,⟨⟨Z958,Z6194,Z958,Z958⟩,⟨Z1935,(R Z7342 u64 64),Z1935,Z1935⟩,(R u53 Z2755 53),Z3787⟩⟩,⟨⟨⟨Z175,(R (R (R (R Z5155 u22 22) u42 42) u86 86) u106 106),Z175,Z175⟩,⟨(R u121 Z1279 121),(R Z6568 u64 64),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2221,(R Z7634 u31 31),Z2221,Z2221⟩,(R u60 (R u57 Z2948 57) 60)⟩,⟨⟨(R (R Z464 u2 2) u42 42),(R (R Z5469 u42 42) u106 106),(R (R Z464 u2 2) u42 42),(R (R Z464 u2 2) u42 42)⟩,⟨(R (R Z1445 u96 96) u124 124),(R Z6908 u31 31),(R (R Z1445 u96 96) u124 124),(R (R Z1445 u96 96) u124 124)⟩,⟨(R u103 Z2432 103),Z7810,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3255⟩,⟨⟨(R u15 Z707 15),Z5974,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R (R Z1764 u66 66) u106 106),Z7182,(R (R Z1764 u66 66) u106 106),(R (R Z1764 u66 66) u106 106)⟩,Z2661,Z3596⟩,⟨⟨(R u4 Z989 4),Z6274,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1975 u110 110),Z7423,(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u53 Z2817 53),Z3858⟩⟩,⟨⟨⟨(R (R (R Z254 u2 2) u14 14) u22 22),(R (R Z5179 u22 22) u86 86),(R (R (R Z254 u2 2) u14 14) u22 22),(R (R (R Z254 u2 2) u14 14) u22 22)⟩,⟨Z1329,Z6642,Z1329,Z1329⟩,⟨Z2242,(R Z7672 u64 64),Z2242,Z2242⟩,(R u57 Z3014 57)⟩,⟨⟨Z546,(R (R Z5667 u42 42) u106 106),Z546,Z546⟩,⟨Z1498,(R Z6945 u64 64),Z1498,Z1498⟩,⟨Z2467,(R Z7842 u64 64),Z2467,Z2467⟩,Z3331⟩,⟨⟨(R u78 Z797 78),Z6042,(R u78 Z797 78),(R u78 Z797 78)⟩,⟨(R u4 Z1825 4),(R Z7237 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,Z2715,Z3649⟩,⟨⟨(R u117 Z1064 117),(R Z6346 u64 64),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u103 Z2025 103),Z7450,(R u103 Z2025 103),(R u103 Z2025 103)⟩,(R Z2881 u64 64),Z3880⟩⟩,⟨⟨⟨(R u4 Z351 4),Z5288,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1373,(R Z6706 u64 64),Z1373,Z1373⟩,⟨Z2318,(R Z7699 u31 31),Z2318,Z2318⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z586 68),(R (R Z5761 u42 42) u106 106),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1597,(R Z7031 u110 110),Z1597,Z1597⟩,Z2500,Z3412⟩,⟨⟨Z892,Z6118,Z892,Z892⟩,⟨(R u68 Z1862 68),(R Z7283 u110 110),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2737 117),Z3739⟩,⟨⟨Z1164,Z6430,Z1164,Z1164⟩,⟨(R u103 Z2064 103),Z7476,(R u103 Z2064 103),(R u103 Z2064 103)⟩,Z2907,(R (R Z5073 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z153 4),(R (R (R (R Z5128 u22 22) u42 42) u86 86) u106 106),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R Z1233 u96 96),(R Z6518 u110 110),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2194,(R Z7565 u64 64),Z2194,Z2194⟩,(R u121 Z2936 121)⟩,⟨⟨(R u65 Z418 65),(R (R Z5380 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u60 (R u32 Z1401 32) 60),(R Z6878 u110 110),(R u60 (R u32 Z1401 32) 60),(R u60 (R u32 Z1401 32) 60)⟩,⟨Z2404,(R Z7759 u110 110),Z2404,Z2404⟩,Z3211⟩,⟨⟨(R u78 Z686 78),Z5807,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1706,(R Z7127 u64 64),Z1706,Z1706⟩,Z2602,Z3540⟩,⟨⟨(R Z967 u67 67),Z6210,(R Z967 u67 67),(R Z967 u67 67)⟩,⟨Z1948,(R Z7352 u64 64),Z1948,Z1948⟩,(R u53 Z2761 53),Z3806⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z5160 u22 22) u86 86),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1293,(R Z6582 u31 31),Z1293,Z1293⟩,⟨Z2225,(R Z7642 u64 64),Z2225,Z2225⟩,(R u57 Z2955 57)⟩,⟨⟨(R (R Z490 u66 66) u106 106),Z5524,(R (R Z490 u66 66) u106 106),(R (R Z490 u66 66) u106 106)⟩,⟨(R Z1470 u31 31),Z6917,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2439,(R Z7822 u64 64),Z2439,Z2439⟩,Z3260⟩,⟨⟨(R u15 Z714 15),(R Z5994 u31 31),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z7187 u64 64),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R u60 Z2671 60),Z3615⟩,⟨⟨(R u68 Z1004 68),Z6298,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u103 Z2007 103),(R Z7430 u110 110),(R u103 Z2007 103),(R u103 Z2007 103)⟩,(R u117 Z2834 117),Z3862⟩⟩,⟨⟨⟨Z281,Z5204,Z281,Z281⟩,⟨Z1336,(R Z6658 u110 110),Z1336,Z1336⟩,⟨(R Z2264 u42 42),Z7679,(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z555 4),Z5675,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1504 32),(R Z6981 u64 64),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2477 u64 64),(R Z7849 u110 110),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3351⟩,⟨⟨(R u1 Z814 1),Z6058,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u4 Z1833 4),(R Z7244 u110 110),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2721 53),Z3691⟩,⟨⟨(R Z1070 u86 86),Z6358,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u103 Z2029 103),(R (R Z7457 u31 31) u110 110),(R u103 Z2029 103),(R u103 Z2029 103)⟩,Z2892,Z3884⟩⟩,⟨⟨⟨(R u68 Z365 68),Z5308,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1378,Z6788,Z1378,Z1378⟩,⟨Z2334,(R Z7703 u31 31),Z2334,Z2334⟩,Z3158⟩,⟨⟨(R u68 Z592 68),(R (R Z5766 u42 42) u106 106),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R (R Z1604 u79 79) u96 96),Z7037,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,(R Z2504 u110 110),Z3418⟩,⟨⟨(R (R Z913 u66 66) u86 86),Z6138,(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,⟨Z1871,Z7290,Z1871,Z1871⟩,(R u117 Z2741 117),Z3749⟩,⟨⟨Z1169,Z6454,Z1169,Z1169⟩,⟨Z2068,Z7480,Z2068,Z2068⟩,Z2911,(R (R Z5080 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R (R Z5092 u22 22) u42 42) u86 86) u106 106),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1181,(R Z6478 u110 110),Z1181,Z1181⟩,⟨Z2082,Z7486,Z2082,Z2082⟩,(R u57 Z2920 57)⟩,⟨⟨(R u68 Z373 68),(R (R Z5330 u42 42) u106 106),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1386,(R Z6825 u110 110),Z1386,Z1386⟩,⟨(R Z2345 u110 110),(R Z7723 u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u78 Z633 78),(R (R Z5774 u42 42) u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R (R u32 (R Z1628 u31 31) 32) u64 64),Z7070,(R (R u32 (R Z1628 u31 31) 32) u64 64),(R (R u32 (R Z1628 u31 31) 32) u64 64)⟩,(R u121 (R u117 Z2544 117) 121),Z3465⟩,⟨⟨Z935,Z6158,Z935,Z935⟩,⟨(R u117 Z1907 117),(R Z7298 u31 31),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R u117 Z2748 117),Z3762⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z5136 u22 22) u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u121 Z1265 121),Z6538,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2212,(R Z7584 u110 110),Z2212,Z2212⟩,(R u121 Z2941 121)⟩,⟨⟨(R u65 Z428 65),Z5404,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u60 (R u32 Z1412 32) 60),Z6886,(R u60 (R u32 Z1412 32) 60),(R u60 (R u32 Z1412 32) 60)⟩,⟨Z2413,(R Z7767 u64 64),Z2413,Z2413⟩,(R Z3237 u31 31)⟩,⟨⟨(R u78 Z699 78),Z5843,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R (R Z1738 u2 2) u42 42),(R (R Z7169 u64 64) u110 110),(R (R Z1738 u2 2) u42 42),(R (R Z1738 u2 2) u42 42)⟩,Z2613,Z3574⟩,⟨⟨(R u4 Z976 4),Z6234,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1963,(R Z7387 u64 64),Z1963,Z1963⟩,(R u117 Z2785 117),Z3829⟩⟩,⟨⟨⟨(R u65 Z214 65),(R (R Z5168 u22 22) u86 86),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1310,(R Z6614 u110 110),Z1310,Z1310⟩,⟨Z2234,(R (R Z7656 u31 31) u110 110),Z2234,Z2234⟩,(R u60 (R u57 Z3000 57) 60)⟩,⟨⟨Z529,(R (R Z5549 u42 42) u106 106),Z529,Z529⟩,⟨Z1476,Z6929,Z1476,Z1476⟩,⟨Z2455,(R Z7832 u64 64),Z2455,Z2455⟩,Z3298⟩,⟨⟨(R (R u15 Z728 15) u31 31),(R Z6014 u110 110),(R (R u15 Z728 15) u31 31),(R (R u15 Z728 15) u31 31)⟩,⟨(R u103 Z1802 103),(R Z7198 u110 110),(R u103 Z1802 103),(R u103 Z1802 103)⟩,(R u60 Z2684 60),Z3633⟩,⟨⟨(R u68 Z1013 68),Z6318,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u103 Z2013 103),Z7439,(R u103 Z2013 103),(R u103 Z2013 103)⟩,(R u117 Z2845 117),Z3873⟩⟩,⟨⟨⟨(R u4 Z335 4),(R (R Z5269 u42 42) u106 106),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1341,Z6678,Z1341,Z1341⟩,⟨(R (R Z2291 u106 106) u124 124),(R Z7686 u64 64),(R (R Z2291 u106 106) u124 124),(R (R Z2291 u106 106) u124 124)⟩,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨(R u4 Z564 4),(R (R Z5753 u42 42) u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1533,(R Z6992 u31 31),Z1533,Z1533⟩,Z2487,Z3359⟩,⟨⟨(R u65 Z849 65),Z6082,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1848 68),(R Z7256 u64 64),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2726 53),Z3726⟩,⟨⟨(R Z1155 u31 31),Z6382,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨(R Z2053 u39 39),Z7463,(R Z2053 u39 39),(R Z2053 u39 39)⟩,Z2899,(R (R Z5061 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5103 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1202 32),(R Z6492 u64 64),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2123 121),(R Z7508 u110 110),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2928 57)⟩,⟨⟨Z387,Z5361,Z387,Z387⟩,⟨Z1390,(R Z6847 u64 64),Z1390,Z1390⟩,⟨Z2351,(R (R Z7729 u64 64) u110 110),Z2351,Z2351⟩,Z3199⟩,⟨⟨Z645,(R (R Z5781 u42 42) u106 106),Z645,Z645⟩,⟨Z1659,Z7079,Z1659,Z1659⟩,Z2576,Z3493⟩,⟨⟨(R Z942 u3 3),Z6178,(R Z942 u3 3),(R Z942 u3 3)⟩,⟨(R u117 Z1914 117),Z7332,(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u117 Z2752 117),Z3778⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R (R (R Z5151 u22 22) u42 42) u86 86) u106 106),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u121 Z1274 121),Z6558,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2217,(R (R Z7601 u31 31) u110 110),Z2217,Z2217⟩,(R u121 Z2945 121)⟩,⟨⟨Z440,(R (R Z5466 u42 42) u106 106),Z440,Z440⟩,⟨(R Z1441 u96 96),Z6905,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2428,(R Z7802 u64 64),Z2428,Z2428⟩,Z3245⟩,⟨⟨(R (R u78 Z703 78) u110 110),Z5962,(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R Z1761 u66 66),Z7176,(R Z1761 u66 66),(R Z1761 u66 66)⟩,Z2646,Z3593⟩,⟨⟨(R u4 Z984 4),(R Z6258 u31 31),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R Z1972 u110 110),(R Z7397 u64 64),(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R u53 Z2807 53),Z3837⟩⟩,⟨⟨⟨(R (R (R Z249 u2 2) u14 14) u22 22),(R (R Z5174 u22 22) u86 86),(R (R (R Z249 u2 2) u14 14) u22 22),(R (R (R Z249 u2 2) u14 14) u22 22)⟩,⟨Z1319,Z6630,Z1319,Z1319⟩,⟨Z2239,Z7661,Z2239,Z2239⟩,(R u57 Z3010 57)⟩,⟨⟨(R Z543 u67 67),(R (R Z5664 u42 42) u106 106),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1495,(R Z6937 u31 31),Z1495,Z1495⟩,⟨Z2461,(R Z7837 u110 110),Z2461,Z2461⟩,(R Z3314 u96 96)⟩,⟨⟨(R u15 Z765 15),Z6030,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1815 u67 67),Z7227,(R Z1815 u67 67),(R Z1815 u67 67)⟩,Z2705,Z3642⟩,⟨⟨(R u53 Z1038 53),(R Z6334 u110 110),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u103 Z2021 103),(R Z7444 u31 31),(R u103 Z2021 103),(R u103 Z2021 103)⟩,Z2859,Z3877⟩⟩,⟨⟨⟨(R u4 Z345 4),(R (R Z5275 u42 42) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1368,(R Z6694 u110 110),Z1368,Z1368⟩,⟨Z2295,Z7692,Z2295,Z2295⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u68 Z580 68),(R (R Z5757 u42 42) u106 106),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1590,(R Z7006 u31 31),Z1590,Z1590⟩,Z2497,Z3378⟩,⟨⟨(R (R Z885 u2 2) u22 22),Z6102,(R (R Z885 u2 2) u22 22),(R (R Z885 u2 2) u22 22)⟩,⟨(R u68 Z1857 68),(R Z7274 u110 110),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2732 53),Z3733⟩,⟨⟨Z1160,Z6406,Z1160,Z1160⟩,⟨(R u103 Z2059 103),(R Z7473 u64 64),(R u103 Z2059 103),(R u103 Z2059 103)⟩,Z2904,(R (R Z5066 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z5108 u22 22) u86 86),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1229 u86 86) u96 96),Z6502,(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R Z2131 u106 106),(R Z7530 u64 64),(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u121 Z2932 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5376 u42 42) u106 106),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,Z6871,Z1394,Z1394⟩,⟨(R (R Z2374 u14 14) u42 42),(R Z7747 u64 64),(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,(R Z3207 u110 110)⟩,⟨⟨(R u78 Z681 78),Z5796,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u65 Z1694 65),(R Z7109 u31 31),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2598,Z3505⟩,⟨⟨Z961,(R Z6198 u31 31),Z961,Z961⟩,⟨Z1937,(R Z7344 u31 31),Z1937,Z1937⟩,(R u53 Z2756 53),Z3789⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R (R Z5156 u22 22) u42 42) u86 86) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u121 Z1280 121),(R Z6570 u31 31),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2222,(R Z7639 u110 110),Z2222,Z2222⟩,(R u60 (R u57 Z2950 57) 60)⟩,⟨⟨(R (R (R Z466 u2 2) u14 14) u42 42),(R (R Z5471 u42 42) u106 106),(R (R (R Z466 u2 2) u14 14) u42 42),(R (R (R Z466 u2 2) u14 14) u42 42)⟩,⟨(R (R Z1446 u96 96) u124 124),(R Z6913 u110 110),(R (R Z1446 u96 96) u124 124),(R (R Z1446 u96 96) u124 124)⟩,⟨Z2433,(R Z7812 u110 110),Z2433,Z2433⟩,Z3256⟩,⟨⟨(R u15 Z709 15),Z5978,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1765,(R Z7184 u110 110),Z1765,Z1765⟩,Z2665,Z3603⟩,⟨⟨(R u4 Z990 4),(R Z6278 u110 110),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z1976 u110 110),(R Z7425 u31 31),(R Z1976 u110 110),(R Z1976 u110 110)⟩,(R u53 Z2819 53),Z3859⟩⟩,⟨⟨⟨(R u78 Z263 78),(R (R Z5183 u22 22) u86 86),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1330,Z6646,Z1330,Z1330⟩,⟨(R u60 Z2248 60),(R Z7674 u110 110),(R u60 Z2248 60),(R u60 Z2248 60)⟩,(R u57 Z3015 57)⟩,⟨⟨(R u4 Z548 4),(R (R Z5668 u42 42) u106 106),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1499,Z6971,Z1499,Z1499⟩,⟨Z2469,(R Z7843 u110 110),Z2469,Z2469⟩,Z3337⟩,⟨⟨(R u78 Z799 78),Z6046,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u4 Z1827 4),(R Z7239 u31 31),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R Z2716 u124 124),Z3651⟩,⟨⟨(R u117 Z1065 117),(R Z6348 u64 64),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u103 Z2026 103),(R Z7452 u64 64),(R u103 Z2026 103),(R u103 Z2026 103)⟩,(R Z2883 u64 64),Z3881⟩⟩,⟨⟨⟨(R u4 Z352 4),Z5298,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1374,(R Z6710 u64 64),Z1374,Z1374⟩,⟨Z2319,(R Z7700 u31 31),Z2319,Z2319⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R u68 Z587 68),(R (R Z5762 u42 42) u106 106),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R (R Z1600 u79 79) u96 96),(R (R Z7033 u64 64) u110 110),(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,(R Z2501 u110 110),Z3413⟩,⟨⟨Z899,Z6122,Z899,Z899⟩,⟨(R u68 Z1863 68),Z7284,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2738 117),Z3741⟩,⟨⟨Z1165,(R Z6434 u110 110),Z1165,Z1165⟩,⟨(R u103 Z2065 103),Z7477,(R u103 Z2065 103),(R u103 Z2065 103)⟩,Z2908,(R (R Z5074 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z154 4),(R (R Z5129 u22 22) u86 86),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R (R Z1234 u86 86) u96 96),Z6526,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,⟨Z2196,Z7567,Z2196,Z2196⟩,(R u121 Z2937 121)⟩,⟨⟨(R u65 Z421 65),Z5382,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u60 Z1403 60),(R (R Z6880 u64 64) u110 110),(R u60 Z1403 60),(R u60 Z1403 60)⟩,⟨(R u15 Z2405 15),Z7760,(R u15 Z2405 15),(R u15 Z2405 15)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z689 78),Z5822,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1712,Z7131,Z1712,Z1712⟩,Z2607,Z3550⟩,⟨⟨(R Z968 u67 67),Z6214,(R Z968 u67 67),(R Z968 u67 67)⟩,⟨Z1951,(R Z7361 u64 64),Z1951,Z1951⟩,(R u117 Z2780 117),Z3823⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5161 u22 22) u86 86),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1299,(R Z6590 u31 31),Z1299,Z1299⟩,⟨Z2226,(R Z7643 u31 31),Z2226,Z2226⟩,(R u121 Z2977 121)⟩,⟨⟨Z493,Z5530,Z493,Z493⟩,⟨(R Z1471 u31 31),Z6920,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u103 Z2441 103),(R Z7823 u110 110),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3261⟩,⟨⟨(R u15 Z716 15),Z5998,(R u15 Z716 15),(R u15 Z716 15)⟩,⟨(R Z1789 u3 3),Z7190,(R Z1789 u3 3),(R Z1789 u3 3)⟩,(R u60 Z2677 60),Z3616⟩,⟨⟨(R u68 Z1006 68),Z6302,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u103 Z2008 103),Z7431,(R u103 Z2008 103),(R u103 Z2008 103)⟩,(R u117 (R u103 Z2835 103) 117),Z3863⟩⟩,⟨⟨⟨(R (R Z304 u3 3) u39 39),(R (R Z5212 u42 42) u106 106),(R (R Z304 u3 3) u39 39),(R (R Z304 u3 3) u39 39)⟩,⟨Z1337,Z6662,Z1337,Z1337⟩,⟨Z2273,(R Z7681 u64 64),Z2273,Z2273⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z557 4),Z5685,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1507,(R Z6983 u31 31),Z1507,Z1507⟩,⟨(R Z2478 u64 64),(R (R Z7850 u64 64) u110 110),(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3352⟩,⟨⟨(R u1 Z819 1),Z6062,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u4 Z1834 4),Z7245,(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2722 53),Z3692⟩,⟨⟨Z1129,Z6362,Z1129,Z1129⟩,⟨Z2030,(R Z7458 u31 31),Z2030,Z2030⟩,Z2893,Z3885⟩⟩,⟨⟨⟨(R u68 Z366 68),(R (R Z5317 u42 42) u106 106),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1379,Z6791,Z1379,Z1379⟩,⟨Z2336,(R (R Z7704 u31 31) u64 64),Z2336,Z2336⟩,Z3175⟩,⟨⟨Z599,(R (R Z5768 u42 42) u106 106),Z599,Z599⟩,⟨(R u32 Z1617 32),Z7038,(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R Z2506 u110 110),Z3420⟩,⟨⟨(R Z914 u66 66),Z6142,(R Z914 u66 66),(R Z914 u66 66)⟩,⟨(R u53 Z1879 53),(R Z7291 u64 64),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2742 117),Z3756⟩,⟨⟨Z1172,Z6462,Z1172,Z1172⟩,⟨Z2070,(R Z7482 u64 64),Z2070,Z2070⟩,(R u57 Z2914 57),(R (R Z5081 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5093 u22 22) u86 86),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1182,Z6482,Z1182,Z1182⟩,⟨Z2083,(R Z7487 u64 64),Z2083,Z2083⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z377 68),(R (R Z5353 u42 42) u106 106),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1387,(R Z6828 u64 64),Z1387,Z1387⟩,⟨(R Z2346 u110 110),Z7724,(R Z2346 u110 110),(R Z2346 u110 110)⟩,(R Z3182 u64 64)⟩,⟨⟨(R u78 Z634 78),(R (R Z5775 u42 42) u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R (R u32 (R Z1629 u31 31) 32) u64 64),Z7071,(R (R u32 (R Z1629 u31 31) 32) u64 64),(R (R u32 (R Z1629 u31 31) 32) u64 64)⟩,(R u121 (R u117 Z2550 117) 121),Z3488⟩,⟨⟨(R Z938 u3 3),Z6162,(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z7303 u110 110),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,(R u117 Z2749 117),Z3763⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R (R (R Z5148 u22 22) u42 42) u86 86) u106 106),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u121 Z1268 121),Z6542,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2214,Z7586,Z2214,Z2214⟩,(R u121 Z2942 121)⟩,⟨⟨(R u65 Z430 65),Z5408,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u60 (R u32 Z1413 32) 60),(R Z6892 u31 31),(R u60 (R u32 Z1413 32) 60),(R u60 (R u32 Z1413 32) 60)⟩,⟨(R u15 Z2414 15),(R Z7768 u64 64),(R u15 Z2414 15),(R u15 Z2414 15)⟩,Z3242⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z5855,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1744,(R Z7171 u64 64),Z1744,Z1744⟩,Z2623,Z3575⟩,⟨⟨(R u4 Z978 4),Z6246,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1966,(R (R Z7394 u64 64) u110 110),Z1966,Z1966⟩,(R u117 Z2787 117),Z3830⟩⟩,⟨⟨⟨(R u65 Z218 65),(R (R Z5170 u22 22) u86 86),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1311,Z6618,Z1311,Z1311⟩,⟨Z2236,(R Z7657 u31 31),Z2236,Z2236⟩,(R u60 (R u57 Z3001 57) 60)⟩,⟨⟨Z535,Z5557,Z535,Z535⟩,⟨Z1481,(R Z6931 u64 64),Z1481,Z1481⟩,⟨Z2456,(R Z7833 u110 110),Z2456,Z2456⟩,Z3304⟩,⟨⟨(R (R u15 Z731 15) u31 31),Z6018,(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u103 Z1803 103),Z7199,(R u103 Z1803 103),(R u103 Z1803 103)⟩,Z2693,Z3635⟩,⟨⟨(R u68 Z1015 68),Z6322,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u103 Z2014 103),Z7441,(R u103 Z2014 103),(R u103 Z2014 103)⟩,(R u117 (R u103 Z2846 103) 117),Z3874⟩⟩,⟨⟨⟨(R u4 Z339 4),(R (R Z5270 u42 42) u106 106),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1349,Z6682,Z1349,Z1349⟩,⟨(R (R Z2292 u106 106) u124 124),(R Z7687 u64 64),(R (R Z2292 u106 106) u124 124),(R (R Z2292 u106 106) u124 124)⟩,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R u4 Z566 4),(R (R Z5754 u42 42) u106 106),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u78 Z1536 78),Z6998,(R u78 Z1536 78),(R u78 Z1536 78)⟩,Z2488,Z3373⟩,⟨⟨Z859,(R Z6086 u110 110),Z859,Z859⟩,⟨(R u68 Z1851 68),(R (R Z7261 u31 31) u110 110),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2728 53),Z3727⟩,⟨⟨Z1156,(R Z6386 u110 110),Z1156,Z1156⟩,⟨(R Z2055 u39 39),Z7466,(R Z2055 u39 39),(R Z2055 u39 39)⟩,Z2901,(R (R (R (R Z5063 u22 22) u42 42) u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R (R (R Z5105 u22 22) u42 42) u86 86) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1205 u22 22),Z6494,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨(R u121 Z2125 121),(R Z7511 u64 64),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u57 Z2929 57)⟩,⟨⟨(R u1 Z389 1),(R (R Z5373 u42 42) u106 106),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1391,(R Z6848 u31 31),Z1391,Z1391⟩,⟨Z2356,(R Z7731 u64 64),Z2356,Z2356⟩,Z3202⟩,⟨⟨(R Z651 u79 79),(R (R Z5784 u42 42) u106 106),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R u1 Z1663 1),Z7080,(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2581,Z3495⟩,⟨⟨Z954,Z6186,Z954,Z954⟩,⟨(R u117 Z1917 117),(R Z7334 u31 31),(R u117 Z1917 117),(R u117 Z1917 117)⟩,Z2753,Z3780⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R (R (R Z5152 u22 22) u42 42) u86 86) u106 106),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u121 Z1276 121),Z6562,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2219,(R (R Z7604 u31 31) u64 64),Z2219,Z2219⟩,Z2946⟩,⟨⟨(R (R Z461 u2 2) u14 14),(R (R Z5467 u42 42) u106 106),(R (R Z461 u2 2) u14 14),(R (R Z461 u2 2) u14 14)⟩,⟨(R (R Z1442 u96 96) u124 124),Z6906,(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u103 Z2429 103),Z7805,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3246⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z5966,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R (R Z1762 u66 66) u106 106),Z7177,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,Z2649,Z3594⟩,⟨⟨(R u4 Z986 4),Z6262,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1973,(R Z7414 u31 31),Z1973,Z1973⟩,(R u53 Z2808 53),Z3841⟩⟩,⟨⟨⟨(R (R Z250 u2 2) u14 14),(R (R Z5176 u22 22) u86 86),(R (R Z250 u2 2) u14 14),(R (R Z250 u2 2) u14 14)⟩,⟨Z1326,Z6634,Z1326,Z1326⟩,⟨Z2240,(R Z7663 u110 110),Z2240,Z2240⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z544 u67 67) u79 79),(R (R Z5665 u42 42) u106 106),(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1496,(R Z6942 u110 110),Z1496,Z1496⟩,⟨Z2463,(R (R Z7839 u64 64) u110 110),Z2463,Z2463⟩,(R (R Z3315 u96 96) u124 124)⟩,⟨⟨(R u15 Z767 15),Z6034,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1818,(R Z7229 u31 31),Z1818,Z1818⟩,(R Z2713 u124 124),Z3644⟩,⟨⟨(R u53 Z1041 53),Z6338,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u103 Z2023 103),Z7448,(R u103 Z2023 103),(R u103 Z2023 103)⟩,Z2878,Z3878⟩⟩,⟨⟨⟨(R u4 Z346 4),Z5281,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1370,(R (R Z6698 u64 64) u110 110),Z1370,Z1370⟩,⟨Z2299,Z7695,Z2299,Z2299⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u68 Z581 68),(R (R Z5759 u42 42) u106 106),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1592,(R (R Z7008 u31 31) u64 64),Z1592,Z1592⟩,Z2498,Z3380⟩,⟨⟨(R (R Z887 u2 2) u22 22),Z6110,(R (R Z887 u2 2) u22 22),(R (R Z887 u2 2) u22 22)⟩,⟨(R u68 Z1859 68),Z7280,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u53 Z2735 53),Z3735⟩,⟨⟨Z1161,Z6418,Z1161,Z1161⟩,⟨(R u103 Z2061 103),Z7474,(R u103 Z2061 103),(R u103 Z2061 103)⟩,Z2905,(R (R Z5069 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R (R Z5110 u22 22) u86 86),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨(R (R Z1230 u86 86) u96 96),Z6510,(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,⟨Z2189,(R Z7561 u110 110),Z2189,Z2189⟩,(R u121 Z2933 121)⟩,⟨⟨(R u1 Z405 1),(R (R Z5377 u42 42) u106 106),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u32 Z1395 32),(R Z6873 u64 64),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2401,(R Z7753 u64 64),Z2401,Z2401⟩,(R Z3208 u110 110)⟩,⟨⟨(R u78 Z683 78),Z5801,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u65 Z1700 65),(R Z7117 u64 64),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2599,Z3506⟩,⟨⟨(R Z964 u67 67),Z6202,(R Z964 u67 67),(R Z964 u67 67)⟩,⟨Z1939,(R Z7349 u110 110),Z1939,Z1939⟩,(R u53 Z2758 53),Z3801⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z5157 u22 22) u86 86),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1282,(R Z6574 u31 31),Z1282,Z1282⟩,⟨Z2223,Z7640,Z2223,Z2223⟩,(R u57 Z2951 57)⟩,⟨⟨(R u78 Z472 78),(R (R Z5522 u42 42) u106 106),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1447,Z6914,Z1447,Z1447⟩,⟨(R u103 Z2435 103),(R (R Z7814 u64 64) u110 110),(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3258⟩,⟨⟨(R u15 Z710 15),Z5982,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1773,Z7185,Z1773,Z1773⟩,Z2666,Z3613⟩,⟨⟨(R u68 Z999 68),Z6286,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u103 Z2004 103),Z7428,(R u103 Z2004 103),(R u103 Z2004 103)⟩,(R u53 Z2821 53),Z3860⟩⟩,⟨⟨⟨(R u78 Z269 78),(R (R Z5188 u22 22) u86 86),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1331,(R Z6650 u64 64),Z1331,Z1331⟩,⟨(R u60 Z2259 60),(R Z7677 u64 64),(R u60 Z2259 60),(R u60 Z2259 60)⟩,(R u121 Z3036 121)⟩,⟨⟨(R u4 Z551 4),(R (R Z5670 u42 42) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1500,(R Z6973 u31 31),Z1500,Z1500⟩,⟨Z2472,(R (R Z7845 u64 64) u110 110),Z2472,Z2472⟩,Z3339⟩,⟨⟨(R (R Z809 u79 79) u96 96),Z6050,(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨(R u4 Z1828 4),Z7241,(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R Z2717 u124 124),Z3675⟩,⟨⟨(R u117 Z1067 117),Z6350,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2027 103),(R Z7455 u31 31),(R u103 Z2027 103),(R u103 Z2027 103)⟩,(R Z2885 u64 64),Z3882⟩⟩,⟨⟨⟨(R u4 Z353 4),Z5299,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1375,Z6781,Z1375,Z1375⟩,⟨Z2320,(R (R Z7701 u31 31) u110 110),Z2320,Z2320⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u68 Z589 68),(R (R Z5763 u42 42) u106 106),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R (R Z1602 u79 79) u96 96),(R Z7035 u64 64),(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,(R Z2502 u110 110),Z3415⟩,⟨⟨Z905,Z6126,Z905,Z905⟩,⟨(R u68 Z1864 68),(R Z7287 u110 110),(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2739 117),Z3743⟩,⟨⟨Z1166,Z6442,Z1166,Z1166⟩,⟨(R u103 Z2066 103),(R Z7478 u64 64),(R u103 Z2066 103),(R u103 Z2066 103)⟩,Z2909,(R (R (R (R Z5078 u22 22) u42 42) u86 86) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u4 Z156 4),(R (R Z5130 u22 22) u86 86),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u57 Z1239 57),(R Z6530 u64 64),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2198,Z7576,Z2198,Z2198⟩,(R u121 Z2938 121)⟩,⟨⟨(R u65 Z422 65),Z5390,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u60 Z1404 60),(R Z6883 u64 64),(R u60 Z1404 60),(R u60 Z1404 60)⟩,⟨Z2407,(R Z7762 u64 64),Z2407,Z2407⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R u78 Z690 78),Z5828,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R (R Z1734 u2 2) u42 42),Z7132,(R (R Z1734 u2 2) u42 42),(R (R Z1734 u2 2) u42 42)⟩,Z2608,Z3563⟩,⟨⟨(R Z969 u67 67),(R Z6218 u110 110),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨Z1954,(R Z7367 u31 31),Z1954,Z1954⟩,(R u117 Z2781 117),Z3826⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z5163 u22 22) u86 86),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1300,Z6602,Z1300,Z1300⟩,⟨Z2228,(R Z7651 u64 64),Z2228,Z2228⟩,(R u121 Z2979 121)⟩,⟨⟨(R u15 Z500 15),(R (R Z5542 u42 42) u106 106),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1472,Z6921,Z1472,Z1472⟩,⟨(R u103 Z2444 103),(R Z7827 u110 110),(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3263⟩,⟨⟨(R u15 Z718 15),Z6002,(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R (R Z1790 u3 3) u39 39),Z7191,(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,(R u60 Z2680 60),Z3617⟩,⟨⟨(R u68 Z1008 68),Z6306,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u103 Z2009 103),Z7432,(R u103 Z2009 103),(R u103 Z2009 103)⟩,(R u117 Z2836 117),Z3864⟩⟩,⟨⟨⟨(R u103 Z317 103),(R (R Z5225 u42 42) u106 106),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨Z1338,Z6666,Z1338,Z1338⟩,⟨Z2275,(R Z7682 u110 110),Z2275,Z2275⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z560 4),Z5693,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u32 Z1513 32),(R Z6988 u110 110),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R Z2479 u64 64),(R (R Z7851 u64 64) u110 110),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3353⟩,⟨⟨(R u65 Z840 65),Z6070,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u4 Z1836 4),(R Z7247 u64 64),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2723 53),Z3696⟩,⟨⟨Z1135,Z6370,Z1135,Z1135⟩,⟨Z2044,(R Z7459 u31 31),Z2044,Z2044⟩,Z2895,Z3886⟩⟩,⟨⟨⟨(R u68 Z367 68),Z5318,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1381,(R Z6792 u64 64),Z1381,Z1381⟩,⟨Z2339,Z7713,Z2339,Z2339⟩,Z3178⟩,⟨⟨(R u15 Z615 15),(R (R Z5769 u42 42) u106 106),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨(R u32 Z1618 32),Z7042,(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u57 (R u53 Z2512 53) 57),Z3422⟩,⟨⟨(R (R Z915 u66 66) u86 86),Z6146,(R (R Z915 u66 66) u86 86),(R (R Z915 u66 66) u86 86)⟩,⟨(R u117 (R u103 Z1900 103) 117),(R Z7292 u64 64),(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,(R u117 Z2744 117),Z3758⟩,⟨⟨Z1177,Z6466,Z1177,Z1177⟩,⟨Z2072,(R Z7483 u110 110),Z2072,Z2072⟩,(R u57 Z2916 57),(R (R Z5083 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24646 ok24646)
